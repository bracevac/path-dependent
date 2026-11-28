import SubAlloc.Boundary

/-!
# The `let` of a path under subsumptions around it (GDOT-52, new)

**The input**: an ordinary `let` whose bound term is a path, under zero or more subsumptions
around the whole `let`:

```text
dp   : p : T
du   : u : V↑                 under z : T
base = ty_let dp du           : let z = p in u : V
w    : Wraps V U              (GDOT-50)
d    = w.app base             : let z = p in u : U
```

`dp` is the typing of the path that the derivation has, with every comparison inside it.  It
is not asked to be the variable rule.

**The base output** (`letPathOut`): the accepted `gsubst_tm dp du`, a typing of `u[p/z]` at
`V↑[p/z]`, moved to the type `V` by `gretype` along the accepted equation
`Ty.weaken_substPath V p : V↑[p/z] = V`.  That is the one cast, on the type index; the term
index is `u[p/z]` as the substitution gives it (`letPathOut_def`).

**The wrapped output** (`letPathWrapOut`): the wrappers `w`, the same proof terms in the same
order, around the base output; a typing of `u[p/z]` at `U`.  The step changes neither the
store nor the context nor the claims, so the comparisons are not weakened.  No wrapper
(`letPathWrapOut_nil`), one (`letPathWrapOut_one`), one more (`letPathWrapOut_snoc`).

**What the certificate of the input gives** (`let_path_input`): `tmOK d ↔ dclTy dp ∧ tmOK du`,
by `tmOK_wraps_let` (GDOT-51), `tmOK_let` and `tmOK_path` (GDOT-45).  It does not give the row
of the bound type `T` for `dp`.

**The image condition** is `imgOK T dp`, the row that the accepted `tmOK_gsubst_tm` asks of the
substituted typing.  It is a premise of its own.

* `letPathOut_tm`: the base output is certified, from `imgOK T dp` and `tmOK du`, by
  `tmOK_gsubst_tm` and the invariance of the certificate under `gretype` (`tmOK_gretype`).
* `let_path_base_tm`: the same from the certificate of the wrapped input and `imgOK T dp`.
* `imgOK_of_plain`, `let_path_base_tm_plain`: **at a bound type in the row `plain`** the image
  condition is `dclTy dp`, which the certificate of the input gives.
* Nothing here says that the image condition is necessary for a given output.

**The wrapper condition** is `IsPath u → w.dcl`.  It is separate from the image condition.

* `let_path_wrap_iff`: **under the base premises it is necessary and sufficient** for the
  certificate of the wrapped output, by `wraps_out_iff` (GDOT-50), which uses
  `isPath_substPath`: the reduct `u[p/z]` is a path exactly when `u` is.
* `let_path_wrap_tm`: the certificate.  `let_path_wrap_tm_uniform`: with `w.dcl`.
  `let_path_wrap_tm_plain`: at a bound type in the row `plain`, from the certificate of the
  input alone and the wrapper condition.
* `let_path_of_eq`, `let_path_iff_of_eq`, `let_path_plain_of_eq`: for a derivation proved
  equal to the wrapped form; the conclusion is about the output computed from the given `dp`,
  `du` and `w`.

**The pinned step** (`red_let_path_wrap`, `red_let_path_wrap_plain`): any step of
`let z = p in u` in any store is to `u[p/z]` in the same store, and the wrapped output types
it at `U`.  No store typing, no `fnOK`: the step neither looks up nor allocates an entry.
`red_let_path_store`: with a typed store, the same store derivation and its `fnOK` are kept.
-/

namespace PathLet

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl LStep Lookups)
open SealSource
open SelfAlloc (IsPath)
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore
open PreciseSel
open DeclSub
open ClassSubst
open TermClass
open FnStore
open FnAlloc
open DeclCall
open FnCompare
open SubCall
open SubAlloc

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s} {T : Ty s} {u : Tm (s,x)} {V : Ty s}

/-! ## The output -/

/-- **The base output of a `let` of a path**: the accepted substitution of the typing of the
path in the continuation premise, at the type of the `let`. -/
def letPathOut (dp : GTy G Δ (.path p) T) (du : GTy (G.cons T) Δ.lift u V.weaken) :
    GTy G Δ (u.substPath p) V :=
  gretype (Ty.weaken_substPath V p) (gsubst_tm dp du)

/-- It is the accepted substitution, moved along the equation of the weakened type. -/
theorem letPathOut_def (dp : GTy G Δ (.path p) T) (du : GTy (G.cons T) Δ.lift u V.weaken) :
    letPathOut dp du = gretype (Ty.weaken_substPath V p) (gsubst_tm dp du) := rfl

/-- **The wrapped output**: the same wrappers around the base output. -/
def letPathWrapOut (dp : GTy G Δ (.path p) T) (du : GTy (G.cons T) Δ.lift u V.weaken)
    {U : Ty s} (w : Wraps G Δ V U) : GTy G Δ (u.substPath p) U :=
  w.app (letPathOut dp du)

/-- No wrapper: the base output. -/
theorem letPathWrapOut_nil (dp : GTy G Δ (.path p) T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) :
    letPathWrapOut dp du .nil = letPathOut dp du := rfl

/-- **One wrapper**: the subsumption rule with that comparison around the base output. -/
theorem letPathWrapOut_one (dp : GTy G Δ (.path p) T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) {U : Ty s} (c : GSub G Δ V U) :
    letPathWrapOut dp du (.snoc .nil c) = .ty_sub (letPathOut dp du) c := rfl

/-- One more wrapper. -/
theorem letPathWrapOut_snoc (dp : GTy G Δ (.path p) T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) {U U' : Ty s} (w : Wraps G Δ V U)
    (c : GSub G Δ U U') :
    letPathWrapOut dp du (.snoc w c) = .ty_sub (letPathWrapOut dp du w) c := rfl

/-! ## The certificate of the input -/

/-- **What the certificate of the wrapped input gives**: the spine class of the path typing and
the certificate of the continuation premise. -/
theorem let_path_input (dp : GTy G Δ (.path p) T) (du : GTy (G.cons T) Δ.lift u V.weaken)
    {U : Ty s} (w : Wraps G Δ V U) :
    tmOK (w.app (.ty_let dp du)) ↔ dclTy dp ∧ tmOK du :=
  ⟨fun h =>
      ⟨(tmOK_path dp).mp ((tmOK_let dp du).mp ((tmOK_wraps_let w (.ty_let dp du)).mp h)).1,
        ((tmOK_let dp du).mp ((tmOK_wraps_let w (.ty_let dp du)).mp h)).2⟩,
    fun h =>
      (tmOK_wraps_let w (.ty_let dp du)).mpr
        ((tmOK_let dp du).mpr ⟨(tmOK_path dp).mpr h.1, h.2⟩)⟩

/-! ## The image condition and the base output -/

/-- **The base output is certified**, from the row of the bound type for the path typing and
the certificate of the continuation premise. -/
theorem letPathOut_tm (dp : GTy G Δ (.path p) T) (du : GTy (G.cons T) Δ.lift u V.weaken)
    (hI : imgOK T dp) (hu : tmOK du) : tmOK (letPathOut dp du) :=
  (tmOK_gretype (Ty.weaken_substPath V p) (gsubst_tm dp du)).mpr (tmOK_gsubst_tm dp hI du hu)

/-- **From the certificate of the wrapped input and the image condition.** -/
theorem let_path_base_tm (dp : GTy G Δ (.path p) T) (du : GTy (G.cons T) Δ.lift u V.weaken)
    {U : Ty s} (w : Wraps G Δ V U) (hd : tmOK (w.app (.ty_let dp du))) (hI : imgOK T dp) :
    tmOK (letPathOut dp du) :=
  letPathOut_tm dp du hI ((let_path_input dp du w).mp hd).2

/-- **At a type in the row `plain` the image condition is the spine class.** -/
theorem imgOK_of_plain {e : Tm s} {W : Ty s} (d : GTy G Δ e W) (hn : need T = .plain)
    (h : dclTy d) : imgOK T d := by
  unfold imgOK
  rw [hn]
  exact h

/-- **At a bound type in the row `plain`** the certificate of the wrapped input is enough for
the base output. -/
theorem let_path_base_tm_plain (dp : GTy G Δ (.path p) T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) {U : Ty s} (w : Wraps G Δ V U)
    (hd : tmOK (w.app (.ty_let dp du))) (hn : need T = .plain) : tmOK (letPathOut dp du) :=
  let_path_base_tm dp du w hd (imgOK_of_plain dp hn ((let_path_input dp du w).mp hd).1)

/-! ## The wrapper condition and the wrapped output -/

/-- **Under the base premises the wrapper condition is necessary and sufficient** for the
certificate of the wrapped output. -/
theorem let_path_wrap_iff (dp : GTy G Δ (.path p) T) (du : GTy (G.cons T) Δ.lift u V.weaken)
    {U : Ty s} (w : Wraps G Δ V U) (hd : tmOK (w.app (.ty_let dp du))) (hI : imgOK T dp) :
    tmOK (letPathWrapOut dp du w) ↔ (IsPath u → w.dcl) :=
  wraps_out_iff w (letPathOut dp du) (let_path_base_tm dp du w hd hI)

/-- **The wrapped output is certified.** -/
theorem let_path_wrap_tm (dp : GTy G Δ (.path p) T) (du : GTy (G.cons T) Δ.lift u V.weaken)
    {U : Ty s} (w : Wraps G Δ V U) (hd : tmOK (w.app (.ty_let dp du))) (hI : imgOK T dp)
    (hw : IsPath u → w.dcl) : tmOK (letPathWrapOut dp du w) :=
  (let_path_wrap_iff dp du w hd hI).mpr hw

/-- **The uniform corollary**: every comparison around the `let` in the spine class. -/
theorem let_path_wrap_tm_uniform (dp : GTy G Δ (.path p) T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) {U : Ty s} (w : Wraps G Δ V U)
    (hd : tmOK (w.app (.ty_let dp du))) (hI : imgOK T dp) (hw : w.dcl) :
    tmOK (letPathWrapOut dp du w) :=
  let_path_wrap_tm dp du w hd hI (fun _ => hw)

/-- **At a bound type in the row `plain`**: from the certificate of the wrapped input and the
wrapper condition. -/
theorem let_path_wrap_tm_plain (dp : GTy G Δ (.path p) T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) {U : Ty s} (w : Wraps G Δ V U)
    (hd : tmOK (w.app (.ty_let dp du))) (hn : need T = .plain) (hw : IsPath u → w.dcl) :
    tmOK (letPathWrapOut dp du w) :=
  let_path_wrap_tm dp du w hd (imgOK_of_plain dp hn ((let_path_input dp du w).mp hd).1) hw

/-- **The exact condition, for a derivation equal to one of the wrapped form.** -/
theorem let_path_iff_of_eq {U : Ty s} (d : GTy G Δ (.lett (.path p) u) U)
    (dp : GTy G Δ (.path p) T) (du : GTy (G.cons T) Δ.lift u V.weaken) (w : Wraps G Δ V U)
    (he : d = w.app (.ty_let dp du)) (hd : tmOK d) (hI : imgOK T dp) :
    tmOK (letPathWrapOut dp du w) ↔ (IsPath u → w.dcl) := by
  subst he
  exact let_path_wrap_iff dp du w hd hI

/-- **The certificate, for a derivation equal to one of the wrapped form.**  The conclusion is
about the output computed from the given premises and wrappers. -/
theorem let_path_of_eq {U : Ty s} (d : GTy G Δ (.lett (.path p) u) U)
    (dp : GTy G Δ (.path p) T) (du : GTy (G.cons T) Δ.lift u V.weaken) (w : Wraps G Δ V U)
    (he : d = w.app (.ty_let dp du)) (hd : tmOK d) (hI : imgOK T dp)
    (hw : IsPath u → w.dcl) : tmOK (letPathWrapOut dp du w) := by
  subst he
  exact let_path_wrap_tm dp du w hd hI hw

/-- The same at a bound type in the row `plain`. -/
theorem let_path_plain_of_eq {U : Ty s} (d : GTy G Δ (.lett (.path p) u) U)
    (dp : GTy G Δ (.path p) T) (du : GTy (G.cons T) Δ.lift u V.weaken) (w : Wraps G Δ V U)
    (he : d = w.app (.ty_let dp du)) (hd : tmOK d) (hn : need T = .plain)
    (hw : IsPath u → w.dcl) : tmOK (letPathWrapOut dp du w) := by
  subst he
  exact let_path_wrap_tm_plain dp du w hd hn hw

/-! ## The pinned step -/

/-- **The step `red_let_path` under wrappers**: in any store, the configuration it reaches and
the certificate of the wrapped output. -/
theorem red_let_path_wrap {γ : Store s} (dp : GTy G Δ (.path p) T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) {U : Ty s} (w : Wraps G Δ V U)
    (hd : tmOK (w.app (.ty_let dp du))) (hI : imgOK T dp) (hw : IsPath u → w.dcl)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, .lett (.path p) u⟩ c' ρ) :
    c' = ⟨s, γ, u.substPath p⟩ ∧ tmOK (letPathWrapOut dp du w) := by
  cases hr with
  | red_let_path => exact ⟨rfl, let_path_wrap_tm dp du w hd hI hw⟩
  | red_let_tgt h => cases h

/-- The same at a bound type in the row `plain`. -/
theorem red_let_path_wrap_plain {γ : Store s} (dp : GTy G Δ (.path p) T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) {U : Ty s} (w : Wraps G Δ V U)
    (hd : tmOK (w.app (.ty_let dp du))) (hn : need T = .plain) (hw : IsPath u → w.dcl)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, .lett (.path p) u⟩ c' ρ) :
    c' = ⟨s, γ, u.substPath p⟩ ∧ tmOK (letPathWrapOut dp du w) :=
  red_let_path_wrap dp du w hd (imgOK_of_plain dp hn ((let_path_input dp du w).mp hd).1) hw hr

/-- **With a typed store**: the step keeps the store, so the same store derivation and its
certificate of function entries stand after it. -/
theorem red_let_path_store {γ : Store s} (hγ : GStoreTy γ G Δ) (hf : fnOK hγ)
    (dp : GTy G Δ (.path p) T) (du : GTy (G.cons T) Δ.lift u V.weaken) {U : Ty s}
    (w : Wraps G Δ V U) (hd : tmOK (w.app (.ty_let dp du))) (hI : imgOK T dp)
    (hw : IsPath u → w.dcl) {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, .lett (.path p) u⟩ c' ρ) :
    c' = ⟨s, γ, u.substPath p⟩ ∧ fnOK hγ ∧ tmOK (letPathWrapOut dp du w) :=
  ⟨(red_let_path_wrap dp du w hd hI hw hr).1, hf, (red_let_path_wrap dp du w hd hI hw hr).2⟩

end

end PathLet

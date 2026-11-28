import LetInit.Boundary

/-!
# The allocation of a function value inside a `let` initializer (GDOT-54, new)

**The input**: an outer ordinary `let` under subsumptions, whose initializer is a `let` of a
function value in the form of GDOT-51:

```text
W    = ∀(y : S) B
db   : b : B                          under y : S
du₀  : u₀ : R↑                        under h : W
wIn  : Wraps R T                      around the inner let
d₀   = wIn.app (ty_let (ty_all_intro db) du₀)   : let h = λ(y : S). b in u₀ : T

du   : u : V↑                         under z : T
wOut : Wraps V U                      around the outer let
d    = wOut.app (ty_let d₀ du)        : let z = (let h = λ(y : S). b in u₀) in u : U
r    = letVal hγ d₀                   the accepted store extension at d₀
```

`r` is the record of the accepted operation at the actual inner derivation, with its fields
`r.W`, `r.N`, `r.store`, `r.cont`.  The output is stated for the record and its fields; the
equation `letVal_wraps` of GDOT-51 says which record it is.

**The outer continuation, weakened below its binder** (`weakCont`).  The accepted
`gweakenUnder W N du` types `u.rename Rename.succ.lift`, the continuation of the pinned step,
under `z : T↑` in the extended context, at the type `V↑.rename Rename.succ.lift`.  That type is
moved by `gretype` along the accepted `SrcWeaken.weaken_rename V Rename.succ` to `V↑↑`, the
type that the `let` rule asks.  **One cast, on the type index**; the term index is the one
`gweakenUnder` has (`weakCont_def`).  No other typing of the continuation, no narrowing.

**The output** (`letAllocOut`), in the context `G, h : r.W` and the claims `Δ, r.N`:

```text
(weakWraps r.W r.N wOut).app (ty_let r.cont (weakCont r.W r.N du))
    : let z = u₀ in u.rename Rename.succ.lift : U↑
```

* The new initializer typing is `r.cont`, the continuation that the extension returns.  The
  term `u₀` is already under `h`; it is not weakened.  The wrappers `wIn` are inside `r.cont`,
  weakened by the extension (GDOT-51).
* Every comparison of `wOut` is weakened, in order, around the outer `let` (`weakWraps`,
  GDOT-51).  Nothing is composed and no reflexivity is removed.
* The store derivation of the output is `r.store`.
* No outer wrapper (`letAllocOut_nil`), one (`letAllocOut_one`), one more
  (`letAllocOut_snoc`).

**The certificates.**

* `weakCont_tm`: the weakened continuation premise is certified when `du` is, by
  `tmOK_gweakenUnder` (GDOT-45) and the invariance of the certificate under `gretype`.
* `letAllocOut_iff`: for any record, `tmOK (letAllocOut r du wOut) ↔ tmOK r.cont ∧ tmOK du`
  one way by `let_init_input` (GDOT-53); `letAllocOut_cont_iff`: given `tmOK du`, the output is
  certified exactly when `r.cont` is.
* `let_alloc_parts`: the certificate of the input gives those of `d₀` and `du`
  (`let_init_input`).
* `let_alloc_fn`: **`fnOK r.store`**, from `fnOK hγ` and the certificate of the input, by
  `wrap_alloc_fn` (GDOT-51).  No condition on any comparison.
* `let_alloc_out_iff`, `let_alloc_iff`: under the certificate of the input,

  ```text
  tmOK (letAllocOut r du wOut)  ↔  tmOK r.cont  ↔  (IsPath u₀ → (weakWraps W ∅ wIn).dcl)
  ```

  the second by `wrap_alloc_iff` (GDOT-51).  **The result is a `let`, so nothing is asked of
  the weakened `wOut`.**  But its initializer typing is `r.cont`, which the certificate of a
  `let` reads: **the condition on the inner wrappers stays.**
* `let_alloc_tm`: the certificate, from the exact condition.  `let_alloc_tm_orig`: from the
  original inner comparisons, `IsPath u₀ → wIn.dcl`, through `weak_dcl`; one direction only.
  `let_alloc_tm_uniform`: from `wIn.dcl`.  `let_alloc_certified`: store and output together.
* `let_alloc_of_eq`: for derivations proved equal to the displayed forms; the conclusion is
  about `letVal` at the given inner derivation.

**The pinned step** (`let_alloc_step`, `let_alloc_det`, `red_let_alloc`).  The inner step is
`Red.red_let_val`, the outer one `Red.red_let_tgt` of it:

```text
(γ, let z = (let h = λ(y : S). b in u₀) in u)
  ⟼  (γ, h ↦ λ(y : S). b;  let z = u₀ in u.rename Rename.succ.lift)
```

with the renaming `Rename.succ`, the weakening; not the identity.  The continuation is renamed
by its lift: the new variable is below `z`.  No cast: the target is as the rule gives it.  For
an arbitrary step of the outer `let`, the target and the renaming are identified by `Red.det`
against the constructed step, and the store and the output are certified at `U↑`.

Not covered: a function value typed under subsumptions, literals, deeper contexts.
-/

namespace LetAlloc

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
open PathLet
open LetInit

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-! ## The outer continuation below its binder -/

/-- **The continuation premise weakened below its binder**, at the type that the `let` rule
asks in the extended context. -/
def weakCont (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) {T : Ty s}
    {u : Tm (s,x)} {V : Ty s} (du : GTy (G.cons T) Δ.lift u V.weaken) :
    GTy ((G.cons W).cons T.weaken) (Δ.cons N).lift (u.rename (Rename.succ (k := .var)).lift)
      V.weaken.weaken :=
  gretype (SrcWeaken.weaken_rename V Rename.succ) (gweakenUnder W N du)

/-- It is the accepted weakening below a parameter, moved along the equation of the type. -/
theorem weakCont_def (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {T : Ty s} {u : Tm (s,x)} {V : Ty s} (du : GTy (G.cons T) Δ.lift u V.weaken) :
    weakCont W N du
      = gretype (SrcWeaken.weaken_rename V Rename.succ) (gweakenUnder W N du) := rfl

/-- **It is certified when the continuation premise is.** -/
theorem weakCont_tm (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {T : Ty s} {u : Tm (s,x)} {V : Ty s} (du : GTy (G.cons T) Δ.lift u V.weaken)
    (hu : tmOK du) : tmOK (weakCont W N du) :=
  (tmOK_gretype (SrcWeaken.weaken_rename V Rename.succ) (gweakenUnder W N du)).mpr
    (tmOK_gweakenUnder W N du hu)

end

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-! ## The output -/

/-- **The outer output from an allocation record**: in the extended context, the `let` rule
with the continuation of the record and the continuation premise weakened below its binder,
under the weakened outer wrappers. -/
def letAllocOut {v : Val s} {u₀ : Tm (s,x)} {T : Ty s} (r : LetVal γ G Δ v u₀ T)
    {u : Tm (s,x)} {V U : Ty s} (du : GTy (G.cons T) Δ.lift u V.weaken)
    (wOut : Wraps G Δ V U) :
    GTy (G.cons r.W) (Δ.cons r.N) (.lett u₀ (u.rename (Rename.succ (k := .var)).lift))
      U.weaken :=
  (weakWraps r.W r.N wOut).app (.ty_let r.cont (weakCont r.W r.N du))

/-- No outer wrapper: the `let` rule. -/
theorem letAllocOut_nil {v : Val s} {u₀ : Tm (s,x)} {T : Ty s} (r : LetVal γ G Δ v u₀ T)
    {u : Tm (s,x)} {V : Ty s} (du : GTy (G.cons T) Δ.lift u V.weaken) :
    letAllocOut r du .nil = .ty_let r.cont (weakCont r.W r.N du) := rfl

/-- **One outer wrapper**: the weakened comparison around the `let` rule. -/
theorem letAllocOut_one {v : Val s} {u₀ : Tm (s,x)} {T : Ty s} (r : LetVal γ G Δ v u₀ T)
    {u : Tm (s,x)} {V U : Ty s} (du : GTy (G.cons T) Δ.lift u V.weaken) (c : GSub G Δ V U) :
    letAllocOut r du (.snoc .nil c)
      = .ty_sub (.ty_let r.cont (weakCont r.W r.N du)) (gweakenSub r.W r.N c) := rfl

/-- One more outer wrapper. -/
theorem letAllocOut_snoc {v : Val s} {u₀ : Tm (s,x)} {T : Ty s} (r : LetVal γ G Δ v u₀ T)
    {u : Tm (s,x)} {V U U' : Ty s} (du : GTy (G.cons T) Δ.lift u V.weaken)
    (w : Wraps G Δ V U) (c : GSub G Δ U U') :
    letAllocOut r du (.snoc w c) = .ty_sub (letAllocOut r du w) (gweakenSub r.W r.N c) := rfl

/-- **The certificate of the output, for any record**: that of the continuation of the record
and that of the weakened continuation premise.  The weakened outer wrappers are not read. -/
theorem letAllocOut_iff {v : Val s} {u₀ : Tm (s,x)} {T : Ty s} (r : LetVal γ G Δ v u₀ T)
    {u : Tm (s,x)} {V U : Ty s} (du : GTy (G.cons T) Δ.lift u V.weaken)
    (wOut : Wraps G Δ V U) :
    tmOK (letAllocOut r du wOut) ↔ tmOK r.cont ∧ tmOK (weakCont r.W r.N du) :=
  let_init_input r.cont (weakCont r.W r.N du) (weakWraps r.W r.N wOut)

/-- **Given a certified continuation premise, the output is certified exactly when the
continuation of the record is.** -/
theorem letAllocOut_cont_iff {v : Val s} {u₀ : Tm (s,x)} {T : Ty s}
    (r : LetVal γ G Δ v u₀ T) {u : Tm (s,x)} {V U : Ty s}
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U) (hu : tmOK du) :
    tmOK (letAllocOut r du wOut) ↔ tmOK r.cont :=
  ⟨fun h => ((letAllocOut_iff r du wOut).mp h).1,
    fun h => (letAllocOut_iff r du wOut).mpr ⟨h, weakCont_tm r.W r.N du hu⟩⟩

end

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {S : Ty s} {b : Tm (s,x)}
  {B : Ty (s,x)} {u₀ : Tm (s,x)} {R T : Ty s} {u : Tm (s,x)} {V U : Ty s}

/-! ## The certificates at the accepted extension -/

/-- **The certificate of the input gives those of the inner `let` and of the continuation
premise.** -/
theorem let_alloc_parts (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U)
    (hd : tmOK (wOut.app (.ty_let (wIn.app (.ty_let (.ty_all_intro db) du₀)) du))) :
    tmOK (wIn.app (.ty_let (.ty_all_intro db) du₀)) ∧ tmOK du :=
  (let_init_input (wIn.app (.ty_let (.ty_all_intro db) du₀)) du wOut).mp hd

/-- **The function entries of the extended store are certified**, with no condition on any
comparison. -/
theorem let_alloc_fn {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U)
    (hd : tmOK (wOut.app (.ty_let (wIn.app (.ty_let (.ty_all_intro db) du₀)) du))) :
    fnOK (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))).store :=
  wrap_alloc_fn hf db du₀ wIn (let_alloc_parts db du₀ wIn du wOut hd).1

/-- **The output is certified exactly when the continuation that the extension returns is.** -/
theorem let_alloc_out_iff (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U)
    (hd : tmOK (wOut.app (.ty_let (wIn.app (.ty_let (.ty_all_intro db) du₀)) du))) :
    tmOK (letAllocOut (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))) du wOut)
      ↔ tmOK (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))).cont :=
  letAllocOut_cont_iff _ du wOut (let_alloc_parts db du₀ wIn du wOut hd).2

/-- **The exact condition**: when the inner continuation term is a path, every weakened inner
comparison is in the spine class.  Nothing is asked of the outer wrappers. -/
theorem let_alloc_iff (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U)
    (hd : tmOK (wOut.app (.ty_let (wIn.app (.ty_let (.ty_all_intro db) du₀)) du))) :
    tmOK (letAllocOut (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))) du wOut)
      ↔ (IsPath u₀ → (weakWraps (.all S B) (fun _ _ => none) wIn).dcl) :=
  (let_alloc_out_iff hγ db du₀ wIn du wOut hd).trans
    (wrap_alloc_iff hγ db du₀ wIn (let_alloc_parts db du₀ wIn du wOut hd).1)

/-- **The output is certified**, from the exact condition on the weakened inner
comparisons. -/
theorem let_alloc_tm (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U)
    (hd : tmOK (wOut.app (.ty_let (wIn.app (.ty_let (.ty_all_intro db) du₀)) du)))
    (hw : IsPath u₀ → (weakWraps (.all S B) (fun _ _ => none) wIn).dcl) :
    tmOK (letAllocOut (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))) du wOut) :=
  (let_alloc_iff hγ db du₀ wIn du wOut hd).mpr hw

/-- **Sufficient, with the original inner comparisons.**  One direction only. -/
theorem let_alloc_tm_orig (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U)
    (hd : tmOK (wOut.app (.ty_let (wIn.app (.ty_let (.ty_all_intro db) du₀)) du)))
    (hw : IsPath u₀ → wIn.dcl) :
    tmOK (letAllocOut (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))) du wOut) :=
  let_alloc_tm hγ db du₀ wIn du wOut hd (fun hp => weak_dcl _ _ wIn (hw hp))

/-- **The uniform corollary**: every inner comparison in the spine class. -/
theorem let_alloc_tm_uniform (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U)
    (hd : tmOK (wOut.app (.ty_let (wIn.app (.ty_let (.ty_all_intro db) du₀)) du)))
    (hw : wIn.dcl) :
    tmOK (letAllocOut (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))) du wOut) :=
  let_alloc_tm_orig hγ db du₀ wIn du wOut hd (fun _ => hw)

/-- **The store and the output, together.** -/
theorem let_alloc_certified {hγ : GStoreTy γ G Δ} (hf : fnOK hγ)
    (db : GTy (G.cons S) Δ.lift b B) (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken)
    (wIn : Wraps G Δ R T) (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U)
    (hd : tmOK (wOut.app (.ty_let (wIn.app (.ty_let (.ty_all_intro db) du₀)) du)))
    (hw : IsPath u₀ → (weakWraps (.all S B) (fun _ _ => none) wIn).dcl) :
    fnOK (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))).store ∧
      tmOK (letAllocOut (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))) du wOut) :=
  ⟨let_alloc_fn hf db du₀ wIn du wOut hd, let_alloc_tm hγ db du₀ wIn du wOut hd hw⟩

/-- **For derivations equal to the displayed forms.**  The conclusion is about the accepted
extension at the given inner derivation. -/
theorem let_alloc_of_eq {hγ : GStoreTy γ G Δ} (hf : fnOK hγ)
    (d : GTy G Δ (.lett (.lett (.val (.lam S b)) u₀) u) U)
    (d₀ : GTy G Δ (.lett (.val (.lam S b)) u₀) T) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U)
    (he₀ : d₀ = wIn.app (.ty_let (.ty_all_intro db) du₀)) (he : d = wOut.app (.ty_let d₀ du))
    (hd : tmOK d) (hw : IsPath u₀ → (weakWraps (.all S B) (fun _ _ => none) wIn).dcl) :
    fnOK (letVal hγ d₀).store ∧ tmOK (letAllocOut (letVal hγ d₀) du wOut) := by
  subst he₀
  subst he
  exact let_alloc_certified hf db du₀ wIn du wOut hd hw

/-! ## The pinned step -/

/-- **The constructed outer step**: the allocation inside the initializer, with the weakening
renaming; the continuation is renamed by its lift. -/
theorem let_alloc_step (γ : Store s) (v : Val s) (u₀ u : Tm (s,x)) :
    PDot.Source.Red ⟨s, γ, .lett (.lett (.val v) u₀) u⟩
      ⟨(s,x), γ.cons v, .lett u₀ (u.rename (Rename.succ (k := .var)).lift)⟩ Rename.succ :=
  .red_let_tgt .red_let_val

/-- **Any step of the outer `let` has that target and the weakening renaming**, by the
determinism of the pinned reduction. -/
theorem let_alloc_det {γ : Store s} {v : Val s} {u₀ u : Tm (s,x)} {c' : PDot.Source.Conf}
    {ρ : Rename s c'.s} (hr : PDot.Source.Red ⟨s, γ, .lett (.lett (.val v) u₀) u⟩ c' ρ) :
    c' = ⟨(s,x), γ.cons v, .lett u₀ (u.rename (Rename.succ (k := .var)).lift)⟩
      ∧ HEq ρ (Rename.succ : Rename s (s,x)) :=
  PDot.Source.Red.det hr (let_alloc_step γ v u₀ u)

/-- **Any step of the outer `let`**: its target, its renaming, and the certificates of the
store and of the output of the accepted extension, at `U↑`. -/
theorem red_let_alloc {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U)
    (hd : tmOK (wOut.app (.ty_let (wIn.app (.ty_let (.ty_all_intro db) du₀)) du)))
    (hw : IsPath u₀ → (weakWraps (.all S B) (fun _ _ => none) wIn).dcl)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, .lett (.lett (.val (.lam S b)) u₀) u⟩ c' ρ) :
    c' = ⟨(s,x), γ.cons (.lam S b), .lett u₀ (u.rename (Rename.succ (k := .var)).lift)⟩
      ∧ HEq ρ (Rename.succ : Rename s (s,x))
      ∧ fnOK (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))).store
      ∧ tmOK (letAllocOut (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))) du wOut) :=
  ⟨(let_alloc_det hr).1, (let_alloc_det hr).2, let_alloc_fn hf db du₀ wIn du wOut hd,
    let_alloc_tm hγ db du₀ wIn du wOut hd hw⟩

end

end LetAlloc

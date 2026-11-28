import SubCall.Boundary

/-!
# The allocation of a function value under subsumptions around its `let` (GDOT-51, new)

**The input**: an ordinary `let` whose initializer is typed by the introduction rule of
functions, under zero or more subsumptions around the whole `let`:

```text
db   : b : T                         under z : S
du   : u : V↑                        under h : ∀(z : S) T
base = ty_let (ty_all_intro db) du   : let h = λ(z : S). b in u : V
w    : Wraps V U                     (GDOT-50)
d    = w.app base                    : let h = λ(z : S). b in u : U
```

The comparisons of `w` are around the `let`.  None is around the initializer; the typing of
the function value is the introduction rule itself.

**The weakened sequence** (`weakWraps`): the accepted `gweakenSub` applied to each comparison
of `w`, under a new variable with a declaration `W` and claims `N`; the same order, the
weakened intermediate types, the weakened proof terms (`weak_nil`, `weak_one`, `weak_snoc`).

**The accepted extension at the wrapped input** (`letVal_wraps`).  `letVal hγ d` is the
accepted operation, unchanged.  Its value at `d = w.app base` is the record `wrapAlloc`:

```text
W     = ∀(z : S) T                                   the precise function declaration
N     = no claim
store = GStoreTy.lam hγ db                           the entry is the premise of the introduction
cont  = (weakWraps W N w).app (gnarrow subtyp_refl du)
```

* The continuation is the continuation of GDOT-47, the narrowing of `du` by reflexivity at the
  new variable, under every weakened comparison of `w`, in order.  This is what the recursion
  of `OuterStore.LetInv.sub` does at each subsumption; the candidate of the assignment is the
  actual form.
* **The equation is between records and has no cast.**  By induction on `w`.  The four
  components separately: `letVal_wraps_W`, `letVal_wraps_N` are equations; for the store and
  the continuation the two sides have types that mention the declaration and the claims of the
  output, which are the displayed ones only by that induction when `w` is a variable, so those
  two are stated as heterogeneous equalities (`letVal_wraps_store`, `letVal_wraps_cont`).  At a
  given `w` they are definitional.
* No wrapper (`letVal_wraps_nil`, `wrapAlloc_nil_cont`): the output of GDOT-47.  One wrapper
  (`letVal_wraps_one`, `wrapAlloc_one_cont`): the continuation of GDOT-47 under the weakened
  comparison.  One more (`wrapAlloc_snoc_cont`).

**The certificates.**

* `tmOK_wraps_let`: at a `let` the wrappers are not read; the certificate of the wrapped input
  is the certificate of `base` (`wrap_base_tm`).
* `wrap_alloc_fn`: **the function entries of the extended store are certified**, from `fnOK hγ`
  and the certificate of the input, by `alloc_fn` (GDOT-47).  No condition on the comparisons.
* `wrap_base_cont_tm`: the base continuation `gnarrow subtyp_refl du` is certified, by
  `alloc_tm` (GDOT-47).  No certificate of `db`, of `du` or of an output is assumed.
* `wrap_alloc_iff`: **the exact condition**, given the certificate of the input,

  ```text
  tmOK (letVal hγ d).cont  ↔  (IsPath u → (weakWraps W N w).dcl)
  ```

  by `tmOK_wraps_iff` (GDOT-50).  The term whose form is tested is the continuation `u`.  The
  `let` itself is never a path.
* `weak_dcl`: `w.dcl → (weakWraps W N w).dcl`, by the accepted `dclSub_gweakenSub`.  **Forward
  only**: nothing here says that a weakened comparison in the spine class comes from one in
  the spine class.
* `wrap_alloc_tm`: sufficient, with the original comparisons: `IsPath u → w.dcl`.
  `wrap_alloc_tm_uniform`: with `w.dcl`.  `wrap_alloc_certified`: both certificates.
* `wrap_alloc_of_eq`, `wrap_alloc_iff_of_eq`: for a derivation proved equal to the wrapped
  form; the conclusion is about `letVal` at the given derivation.

**The pinned step** (`red_let_val_wrap`, with the exact condition; `red_let_val_wrap_orig`,
with the original comparisons): any step of the `let` is the allocation; the store and the
continuation of the accepted extension are certified, the continuation at `U↑` in the extended
context and claims.

The hypotheses are `GStoreTy`, `fnOK`, the certificate of the wrapped input, and the wrapper
condition.  None of the older `plain`, `rootTrees`, `jtrees`.
-/

namespace SubAlloc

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

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-! ## The weakened sequence -/

/-- **The sequence of comparisons under a new variable**: the accepted weakening of each, in
the same order. -/
def weakWraps (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) {T : Ty s} :
    {U : Ty s} → Wraps G Δ T U → Wraps (G.cons W) (Δ.cons N) T.weaken U.weaken
  | _, .nil => .nil
  | _, .snoc w c => .snoc (weakWraps W N w) (gweakenSub W N c)

theorem weak_nil (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {T : Ty s} : weakWraps W N (Wraps.nil : Wraps G Δ T T) = .nil := rfl

theorem weak_snoc (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {T U V : Ty s} (w : Wraps G Δ T U) (c : GSub G Δ U V) :
    weakWraps W N (.snoc w c) = .snoc (weakWraps W N w) (gweakenSub W N c) := rfl

theorem weak_one (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {T U : Ty s} (c : GSub G Δ T U) :
    weakWraps W N (.snoc .nil c) = .snoc .nil (gweakenSub W N c) := rfl

/-- **Weakening keeps a sequence in the spine class.**  Forward only. -/
theorem weak_dcl (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {T : Ty s} : {U : Ty s} → (w : Wraps G Δ T U) → w.dcl → (weakWraps W N w).dcl
  | _, .nil, _ => trivial
  | _, .snoc w c, h => ⟨weak_dcl W N w h.1, dclSub_gweakenSub W N c h.2⟩

/-- **At a `let` the wrappers are not read.** -/
theorem tmOK_wraps_let {t : Tm s} {u : Tm (s,x)} {T U : Ty s} (w : Wraps G Δ T U)
    (d : GTy G Δ (.lett t u) T) : tmOK (w.app d) ↔ tmOK d :=
  ⟨fun h => ((tmOK_wraps_iff w d).mp h).1,
    fun h => (tmOK_wraps_iff w d).mpr ⟨h, fun hp => False.elim hp⟩⟩

end

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {S : Ty s} {b : Tm (s,x)}
  {T : Ty (s,x)} {u : Tm (s,x)} {V : Ty s}

/-! ## The accepted extension at the wrapped input -/

/-- **The extension at a `let` of a function value under the wrappers `w`**: the precise
function declaration, no claim, the store with the premise of the introduction as entry, and
the continuation of GDOT-47 under the weakened comparisons. -/
def wrapAlloc (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b T)
    (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken) {U : Ty s} (w : Wraps G Δ V U) :
    LetVal γ G Δ (.lam S b) u U :=
  { W := .all S T
    N := fun _ _ => none
    store := .lam hγ db
    cont := (weakWraps (.all S T) (fun _ _ => none) w).app (gnarrow .subtyp_refl du) }

/-- **The accepted `letVal` at the wrapped input is that record.** -/
theorem letVal_wraps (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b T)
    (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken) :
    {U : Ty s} → (w : Wraps G Δ V U) →
      letVal hγ (w.app (.ty_let (.ty_all_intro db) du)) = wrapAlloc hγ db du w
  | _, .nil => rfl
  | _, .snoc w c => by
      show LetInv.sub (e := .lett (.val (.lam S b)) u)
        (letVal hγ (w.app (.ty_let (.ty_all_intro db) du))) c = _
      rw [letVal_wraps hγ db du w]
      rfl

/-- No wrapper: the output of GDOT-47. -/
theorem letVal_wraps_nil (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b T)
    (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken) :
    letVal hγ (.ty_let (.ty_all_intro db) du) = wrapAlloc hγ db du .nil := rfl

/-- One wrapper. -/
theorem letVal_wraps_one (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b T)
    (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken) {U : Ty s} (c : GSub G Δ V U) :
    letVal hγ (.ty_sub (.ty_let (.ty_all_intro db) du) c)
      = wrapAlloc hγ db du (.snoc .nil c) := rfl

/-- **No wrapper**: the continuation of GDOT-47. -/
theorem wrapAlloc_nil_cont (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b T)
    (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken) :
    (wrapAlloc hγ db du .nil).cont = gnarrow .subtyp_refl du := rfl

/-- **One wrapper**: the continuation of GDOT-47 under the weakened comparison. -/
theorem wrapAlloc_one_cont (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b T)
    (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken) {U : Ty s} (c : GSub G Δ V U) :
    (wrapAlloc hγ db du (.snoc .nil c)).cont
      = .ty_sub (gnarrow .subtyp_refl du) (gweakenSub (.all S T) (fun _ _ => none) c) := rfl

/-- **One more wrapper.** -/
theorem wrapAlloc_snoc_cont (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b T)
    (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken) {U U' : Ty s} (w : Wraps G Δ V U)
    (c : GSub G Δ U U') :
    (wrapAlloc hγ db du (.snoc w c)).cont
      = .ty_sub (wrapAlloc hγ db du w).cont (gweakenSub (.all S T) (fun _ _ => none) c) := rfl

/-- The declaration of the new variable. -/
theorem letVal_wraps_W (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b T)
    (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken) {U : Ty s} (w : Wraps G Δ V U) :
    (letVal hγ (w.app (.ty_let (.ty_all_intro db) du))).W = .all S T :=
  congrArg LetVal.W (letVal_wraps hγ db du w)

/-- The new variable has no claim. -/
theorem letVal_wraps_N (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b T)
    (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken) {U : Ty s} (w : Wraps G Δ V U) :
    (letVal hγ (w.app (.ty_let (.ty_all_intro db) du))).N = fun _ _ => none :=
  congrArg LetVal.N (letVal_wraps hγ db du w)

/-- The store: the entry of the new function is the premise of the introduction. -/
theorem letVal_wraps_store (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b T)
    (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken) {U : Ty s} (w : Wraps G Δ V U) :
    HEq (letVal hγ (w.app (.ty_let (.ty_all_intro db) du))).store (GStoreTy.lam hγ db) := by
  rw [letVal_wraps hγ db du w]
  exact HEq.rfl

/-- **The continuation**: the continuation of GDOT-47 under the weakened comparisons. -/
theorem letVal_wraps_cont (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b T)
    (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken) {U : Ty s} (w : Wraps G Δ V U) :
    HEq (letVal hγ (w.app (.ty_let (.ty_all_intro db) du))).cont
      ((weakWraps (.all S T) (fun _ _ => none) w).app (gnarrow .subtyp_refl du)) := by
  rw [letVal_wraps hγ db du w]
  exact HEq.rfl

/-! ## The certificates -/

/-- **The certificate of the wrapped input is the certificate of the `let`.** -/
theorem wrap_base_tm (db : GTy (G.cons S) Δ.lift b T)
    (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken) {U : Ty s} (w : Wraps G Δ V U)
    (hd : tmOK (w.app (.ty_let (.ty_all_intro db) du))) :
    tmOK (.ty_let (.ty_all_intro db) du) :=
  (tmOK_wraps_let w (.ty_let (.ty_all_intro db) du)).mp hd

/-- **The function entries of the extended store are certified**, with no condition on the
comparisons. -/
theorem wrap_alloc_fn {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) (db : GTy (G.cons S) Δ.lift b T)
    (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken) {U : Ty s} (w : Wraps G Δ V U)
    (hd : tmOK (w.app (.ty_let (.ty_all_intro db) du))) :
    fnOK (letVal hγ (w.app (.ty_let (.ty_all_intro db) du))).store := by
  rw [letVal_wraps hγ db du w]
  exact alloc_fn hf db du (wrap_base_tm db du w hd)

/-- **The base continuation is certified**, by GDOT-47. -/
theorem wrap_base_cont_tm (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b T)
    (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken) {U : Ty s} (w : Wraps G Δ V U)
    (hd : tmOK (w.app (.ty_let (.ty_all_intro db) du))) :
    tmOK (gnarrow (.subtyp_refl : GSub G Δ (.all S T) (.all S T)) du) :=
  alloc_tm hγ db du (wrap_base_tm db du w hd)

/-- **The exact condition for the continuation that the extension returns**: when the
continuation term is a path, every weakened comparison is in the spine class. -/
theorem wrap_alloc_iff (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b T)
    (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken) {U : Ty s} (w : Wraps G Δ V U)
    (hd : tmOK (w.app (.ty_let (.ty_all_intro db) du))) :
    tmOK (letVal hγ (w.app (.ty_let (.ty_all_intro db) du))).cont
      ↔ (IsPath u → (weakWraps (.all S T) (fun _ _ => none) w).dcl) := by
  rw [letVal_wraps hγ db du w]
  exact
    ⟨fun h hp =>
        ((tmOK_wraps_iff (weakWraps (.all S T) (fun _ _ => none) w)
          (gnarrow .subtyp_refl du)).mp h).2 hp,
      fun h =>
        (tmOK_wraps_iff (weakWraps (.all S T) (fun _ _ => none) w)
          (gnarrow .subtyp_refl du)).mpr ⟨wrap_base_cont_tm hγ db du w hd, h⟩⟩

/-- **Sufficient, with the original comparisons.** -/
theorem wrap_alloc_tm (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b T)
    (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken) {U : Ty s} (w : Wraps G Δ V U)
    (hd : tmOK (w.app (.ty_let (.ty_all_intro db) du))) (hw : IsPath u → w.dcl) :
    tmOK (letVal hγ (w.app (.ty_let (.ty_all_intro db) du))).cont :=
  (wrap_alloc_iff hγ db du w hd).mpr (fun hp => weak_dcl _ _ w (hw hp))

/-- **The uniform corollary.** -/
theorem wrap_alloc_tm_uniform (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b T)
    (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken) {U : Ty s} (w : Wraps G Δ V U)
    (hd : tmOK (w.app (.ty_let (.ty_all_intro db) du))) (hw : w.dcl) :
    tmOK (letVal hγ (w.app (.ty_let (.ty_all_intro db) du))).cont :=
  wrap_alloc_tm hγ db du w hd (fun _ => hw)

/-- **Both certificates of the output of the accepted extension.** -/
theorem wrap_alloc_certified {hγ : GStoreTy γ G Δ} (hf : fnOK hγ)
    (db : GTy (G.cons S) Δ.lift b T) (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken)
    {U : Ty s} (w : Wraps G Δ V U) (hd : tmOK (w.app (.ty_let (.ty_all_intro db) du)))
    (hw : IsPath u → (weakWraps (.all S T) (fun _ _ => none) w).dcl) :
    fnOK (letVal hγ (w.app (.ty_let (.ty_all_intro db) du))).store ∧
      tmOK (letVal hγ (w.app (.ty_let (.ty_all_intro db) du))).cont :=
  ⟨wrap_alloc_fn hf db du w hd, (wrap_alloc_iff hγ db du w hd).mpr hw⟩

/-- **The exact condition, for a derivation equal to one of the wrapped form.** -/
theorem wrap_alloc_iff_of_eq (hγ : GStoreTy γ G Δ) {U : Ty s}
    (d : GTy G Δ (.lett (.val (.lam S b)) u) U) (db : GTy (G.cons S) Δ.lift b T)
    (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken) (w : Wraps G Δ V U)
    (he : d = w.app (.ty_let (.ty_all_intro db) du)) (hd : tmOK d) :
    tmOK (letVal hγ d).cont ↔ (IsPath u → (weakWraps (.all S T) (fun _ _ => none) w).dcl) := by
  subst he
  exact wrap_alloc_iff hγ db du w hd

/-- **Both certificates, for a derivation equal to one of the wrapped form.**  The conclusion
is about the accepted extension at the given derivation. -/
theorem wrap_alloc_of_eq {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {U : Ty s}
    (d : GTy G Δ (.lett (.val (.lam S b)) u) U) (db : GTy (G.cons S) Δ.lift b T)
    (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken) (w : Wraps G Δ V U)
    (he : d = w.app (.ty_let (.ty_all_intro db) du)) (hd : tmOK d)
    (hw : IsPath u → (weakWraps (.all S T) (fun _ _ => none) w).dcl) :
    fnOK (letVal hγ d).store ∧ tmOK (letVal hγ d).cont := by
  subst he
  exact wrap_alloc_certified hf db du w hd hw

/-! ## The pinned step -/

/-- **The step `red_let_val` at a function value under wrappers**: the configuration it
reaches, and the certificates of the store and of the continuation that the accepted
extension gives for it. -/
theorem red_let_val_wrap {hγ : GStoreTy γ G Δ} (hf : fnOK hγ)
    (db : GTy (G.cons S) Δ.lift b T) (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken)
    {U : Ty s} (w : Wraps G Δ V U) (hd : tmOK (w.app (.ty_let (.ty_all_intro db) du)))
    (hw : IsPath u → (weakWraps (.all S T) (fun _ _ => none) w).dcl)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, .lett (.val (.lam S b)) u⟩ c' ρ) :
    c' = ⟨(s,x), γ.cons (.lam S b), u⟩ ∧
      fnOK (letVal hγ (w.app (.ty_let (.ty_all_intro db) du))).store ∧
      tmOK (letVal hγ (w.app (.ty_let (.ty_all_intro db) du))).cont := by
  cases hr with
  | red_let_val => exact ⟨rfl, wrap_alloc_certified hf db du w hd hw⟩
  | red_let_tgt h => cases h

/-- The same with the condition on the original comparisons. -/
theorem red_let_val_wrap_orig {hγ : GStoreTy γ G Δ} (hf : fnOK hγ)
    (db : GTy (G.cons S) Δ.lift b T) (du : GTy (G.cons (.all S T)) Δ.lift u V.weaken)
    {U : Ty s} (w : Wraps G Δ V U) (hd : tmOK (w.app (.ty_let (.ty_all_intro db) du)))
    (hw : IsPath u → w.dcl) {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, .lett (.val (.lam S b)) u⟩ c' ρ) :
    c' = ⟨(s,x), γ.cons (.lam S b), u⟩ ∧
      fnOK (letVal hγ (w.app (.ty_let (.ty_all_intro db) du))).store ∧
      tmOK (letVal hγ (w.app (.ty_let (.ty_all_intro db) du))).cont :=
  red_let_val_wrap hf db du w hd (fun hp => weak_dcl _ _ w (hw hp)) hr

end

end SubAlloc

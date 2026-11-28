import FnAlloc.Alloc

/-!
# The application step under reflexive wrappers on the function variable (GDOT-47, new)

**The class of function-path typings** (`reflVar`): the variable rule, under any finite number
of subsumptions whose comparison is the constructor `subtyp_refl`.

```text
reflVar (ty_var h)        =  True
reflVar (ty_sub d c)      =  reflVar d  ∧  isRefl c          isRefl c :  c is subtyp_refl
reflVar (any other rule)  =  False
```

* The bare variable rule is in the class (`reflVar_var`), and a wrapper keeps it
  (`reflVar_wrap`).
* **Each wrapper is the reflexivity constructor itself** (`isRefl`).  A comparison between
  equal types that is built otherwise is not admitted.
* `tmOK`, `dclTy`, `dclSub` and `fnOK` are unchanged.  A typing in the class is in `dclTy`
  (`reflVar_dcl`).

**The declared type, from the typing** (`reflVar_lookup`): a typing in the class of the
variable `x` at a type `W` gives the equation `G.lookup x = W`.  The variable rule has that
equation as its premise, and a wrapper by `subtyp_refl` does not change the type.  So the
equation used below is derived from the given derivation `df`; it is not a second typing.

**The application step.**  For `df` in the class at `∀(z : S) T`, an argument typing `d₂` and
a certified `ty_all_elim df d₂`, in a store with certified function entries:

* `spineOut hγ df h d₂`: the output.  It is `FnStore.appOut` (GDOT-46, unchanged) at the
  equation derived from `df`: the accepted `gsubst_tm` applied to `d₂` and to the body that
  `fnBody` extracts from the store derivation.  The argument typing is the given one; it may
  contain reflexive wrappers from earlier allocations.
* `spineOut_tm`: it is certified.  The certificate of the call gives the row of `S` for `d₂`,
  and `appOut_tm` applies.  No body typing or certificate is a hypothesis.
* **Agreement with the bare case** (`spineOut_bare`): at `ty_var hx` it is `appOut hγ hx d₂`.
  **Independence from the wrappers** (`spineOut_wrap`, `spineOut_indep`): a wrapper does not
  change it, and two typings in the class of the same variable at the same type give the same
  output.  The output does not contain the function typing.
* `spineRed`, `spineRed_tm`, `app_spine_certified`: at the body of any given lookup.
* `red_app_spine`: for the pinned `Red.red_app`: the reduct is the body of the entry with the
  argument, in the same store; the output types it in the context and claims of the call at
  the type `T[p/z]` of the call.

**The scope**: `ty_all_elim df d₂` with `df` in the class.  No other subsumption on the
function spine, no selection rule, no lookup through a field or an alias, no subsumption around
the application.  Function subtyping in general, with its obligations at the domain and at the
result, is not addressed.
-/

namespace FnAlloc

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl LStep Lookups)
open SealSource
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore
open PreciseSel
open DeclSub
open ClassSubst
open TermClass
open FnStore

/-! ## The class -/

/-- **The reflexivity constructor.** -/
def isRefl {s : Sig} {G : Ctx s} {Δ : SCl s} {S U : Ty s} : GSub G Δ S U → Prop
  | .subtyp_refl => True
  | _ => False

/-- **The variable rule under finitely many subsumptions by reflexivity.** -/
def reflVar : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    GTy G Δ e U → Prop
  | _, _, _, _, _, .ty_var _ => True
  | _, _, _, _, _, .ty_all_intro _ => False
  | _, _, _, _, _, .ty_all_elim _ _ => False
  | _, _, _, _, _, .ty_new_intro _ => False
  | _, _, _, _, _, .ty_new_elim _ => False
  | _, _, _, _, _, .ty_rcd_intro _ => False
  | _, _, _, _, _, .ty_let _ _ => False
  | _, _, _, _, _, .ty_sngl _ _ => False
  | _, _, _, _, _, .ty_path_elim _ _ => False
  | _, _, _, _, _, .ty_rec_intro _ => False
  | _, _, _, _, _, .ty_rec_elim _ => False
  | _, _, _, _, _, .ty_and_intro _ _ => False
  | _, _, _, _, _, .ty_sub d c => reflVar d ∧ isRefl c
  | _, _, _, _, _, .ty_claim _ => False
  | _, _, _, _, _, .ty_let_tree _ _ _ _ => False

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- The bare variable rule is in the class. -/
theorem reflVar_var {x : BVar s .var} {T : Ty s} (h : G.lookup x = T) :
    reflVar (.ty_var h : GTy G Δ (.path (.var x)) T) :=
  trivial

/-- A wrapper by reflexivity keeps the class. -/
theorem reflVar_wrap {e : Tm s} {T : Ty s} (d : GTy G Δ e T) :
    reflVar (.ty_sub d .subtyp_refl) ↔ reflVar d :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- The reflexivity constructor is between equal types. -/
theorem isRefl_eq {S U : Ty s} (c : GSub G Δ S U) (h : isRefl c) : S = U := by
  cases c with
  | subtyp_refl => rfl
  | _ => exact h.elim

/-- The reflexivity constructor is in the class of comparisons. -/
theorem isRefl_dcl {S U : Ty s} (c : GSub G Δ S U) (h : isRefl c) : dclSub c := by
  cases c with
  | subtyp_refl => trivial
  | _ => exact h.elim

end

/-- **The declared type of the variable, from a typing in the class.** -/
theorem reflVar_lookup : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {W : Ty s} →
    (d : GTy G Δ e W) → reflVar d → (x : BVar s .var) → e = .path (.var x) → G.lookup x = W
  | _, _, _, _, _, .ty_var h, _, _, he => by
      cases he
      exact h
  | _, _, _, _, _, .ty_all_intro _, hd, _, _ => hd.elim
  | _, _, _, _, _, .ty_all_elim _ _, hd, _, _ => hd.elim
  | _, _, _, _, _, .ty_new_intro _, hd, _, _ => hd.elim
  | _, _, _, _, _, .ty_new_elim _, hd, _, _ => hd.elim
  | _, _, _, _, _, .ty_rcd_intro _, hd, _, _ => hd.elim
  | _, _, _, _, _, .ty_let _ _, hd, _, _ => hd.elim
  | _, _, _, _, _, .ty_sngl _ _, hd, _, _ => hd.elim
  | _, _, _, _, _, .ty_path_elim _ _, hd, _, _ => hd.elim
  | _, _, _, _, _, .ty_rec_intro _, hd, _, _ => hd.elim
  | _, _, _, _, _, .ty_rec_elim _, hd, _, _ => hd.elim
  | _, _, _, _, _, .ty_and_intro _ _, hd, _, _ => hd.elim
  | _, _, _, _, _, .ty_sub d c, hd, x, he =>
      (reflVar_lookup d hd.1 x he).trans (isRefl_eq c hd.2)
  | _, _, _, _, _, .ty_claim _, hd, _, _ => hd.elim
  | _, _, _, _, _, .ty_let_tree _ _ _ _, hd, _, _ => hd.elim

/-- **A typing in the class is in the spine class of GDOT-43.** -/
theorem reflVar_dcl : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {W : Ty s} →
    (d : GTy G Δ e W) → reflVar d → dclTy d
  | _, _, _, _, _, .ty_var _, _ => trivial
  | _, _, _, _, _, .ty_all_intro _, _ => trivial
  | _, _, _, _, _, .ty_all_elim _ _, _ => trivial
  | _, _, _, _, _, .ty_new_intro _, _ => trivial
  | _, _, _, _, _, .ty_new_elim _, hd => hd.elim
  | _, _, _, _, _, .ty_rcd_intro _, hd => hd.elim
  | _, _, _, _, _, .ty_let _ _, _ => trivial
  | _, _, _, _, _, .ty_sngl _ _, hd => hd.elim
  | _, _, _, _, _, .ty_path_elim _ _, hd => hd.elim
  | _, _, _, _, _, .ty_rec_intro _, hd => hd.elim
  | _, _, _, _, _, .ty_rec_elim _, hd => hd.elim
  | _, _, _, _, _, .ty_and_intro _ _, hd => hd.elim
  | _, _, _, _, _, .ty_sub d c, hd => ⟨reflVar_dcl d hd.1, isRefl_dcl c hd.2⟩
  | _, _, _, _, _, .ty_claim _, _ => trivial
  | _, _, _, _, _, .ty_let_tree _ _ _ _, _ => trivial

/-! ## The application step -/

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-- **The output of the step**: the construction of GDOT-46 at the declared type that the
function typing gives. -/
def spineOut (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (df : GTy G Δ (.path (.var x)) (.all S T)) (h : reflVar df) {p : Path s}
    (d₂ : GTy G Δ (.path p) S) :
    GTy G Δ ((fnBody hγ x (reflVar_lookup df h x rfl)).body.substPath p) (T.substPath p) :=
  appOut hγ (reflVar_lookup df h x rfl) d₂

/-- **The output is certified.** -/
theorem spineOut_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T)) (h : reflVar df) {p : Path s}
    (d₂ : GTy G Δ (.path p) S) (hc : tmOK (.ty_all_elim df d₂)) :
    tmOK (spineOut hγ df h d₂) :=
  appOut_tm hf (reflVar_lookup df h x rfl) d₂
    ((bare_tm (reflVar_lookup df h x rfl) d₂).mpr ((tmOK_app df d₂).mp hc).2)

/-- **Agreement with the bare case.** -/
theorem spineOut_bare (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (hx : G.lookup x = .all S T) {p : Path s} (d₂ : GTy G Δ (.path p) S) :
    spineOut hγ (.ty_var hx) (reflVar_var hx) d₂ = appOut hγ hx d₂ := rfl

/-- **A wrapper does not change the output.** -/
theorem spineOut_wrap (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (df : GTy G Δ (.path (.var x)) (.all S T)) (h : reflVar df) {p : Path s}
    (d₂ : GTy G Δ (.path p) S) :
    spineOut hγ (.ty_sub df .subtyp_refl) ((reflVar_wrap df).mpr h) d₂ = spineOut hγ df h d₂ :=
  rfl

/-- **The output does not depend on the function typing**: two typings in the class of the
same variable at the same type give the same derivation. -/
theorem spineOut_indep (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (df df' : GTy G Δ (.path (.var x)) (.all S T)) (h : reflVar df) (h' : reflVar df')
    {p : Path s} (d₂ : GTy G Δ (.path p) S) : spineOut hγ df h d₂ = spineOut hγ df' h' d₂ :=
  rfl

/-- **The output at the body of a given lookup.** -/
def spineRed (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (df : GTy G Δ (.path (.var x)) (.all S T)) (h : reflVar df) {p : Path s}
    (d₂ : GTy G Δ (.path p) S) {S₀ : Ty s} {body : Tm (s,x)}
    (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) :
    GTy G Δ (body.substPath p) (T.substPath p) :=
  redOut hγ (reflVar_lookup df h x rfl) d₂ hl

theorem spineRed_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T)) (h : reflVar df) {p : Path s}
    (d₂ : GTy G Δ (.path p) S) (hc : tmOK (.ty_all_elim df d₂)) {S₀ : Ty s} {body : Tm (s,x)}
    (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) :
    tmOK (spineRed hγ df h d₂ hl) :=
  redOut_tm hf (reflVar_lookup df h x rfl) d₂
    ((bare_tm (reflVar_lookup df h x rfl) d₂).mpr ((tmOK_app df d₂).mp hc).2) hl

/-- **One application step, certified**, for a function typing in the class. -/
theorem app_spine_certified (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T)) (h : reflVar df) {p : Path s}
    (d₂ : GTy G Δ (.path p) S) (hc : tmOK (.ty_all_elim df d₂)) {S₀ : Ty s} {body : Tm (s,x)}
    (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) :
    ∃ dout : GTy G Δ (body.substPath p) (T.substPath p),
      dout = spineRed hγ df h d₂ hl ∧ tmOK dout :=
  ⟨_, rfl, spineRed_tm hf df h d₂ hc hl⟩

/-- **The step of the pinned reduction**, for a function typing in the class. -/
theorem red_app_spine (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T)) (h : reflVar df) {p : Path s}
    (d₂ : GTy G Δ (.path p) S) (hc : tmOK (.ty_all_elim df d₂)) {c' : PDot.Source.Conf}
    {ρ : Rename s c'.s} (hr : PDot.Source.Red ⟨s, γ, .app (.var x) p⟩ c' ρ) :
    c' = ⟨s, γ, (fnBody hγ x (reflVar_lookup df h x rfl)).body.substPath p⟩ ∧
      tmOK (spineOut hγ df h d₂) :=
  red_app_certified hγ hf (reflVar_lookup df h x rfl) d₂
    ((bare_tm (reflVar_lookup df h x rfl) d₂).mpr ((tmOK_app df d₂).mp hc).2) hr

end

end FnAlloc

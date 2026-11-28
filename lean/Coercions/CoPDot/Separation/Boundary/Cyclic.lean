import Coercions.CoPDot.Separation.Views.BadBounds

/-!
# The cyclic type member: no view at `{A : ⊤..⊤}`

```text
ν(x : {A : x.A..x.A}) { A = x.A }
```

The literal is typed at its implementation type `μ(x. Tcyc)`, `Tcyc = {A : x.A..x.A}`
(`litC_typed`).  gDOT gives the same object the type `μ(x. {A : ⊤..⊤})` (a paper derivation, not
checked here).  This file proves that the accepted calculus has no view of the self at
`Icyc = {A : ⊤..⊤}`.

**Statements, static.**  For every relation `J` of the empty scope, in the context
`·, x :ˢ Tcyc` at the relation `J↑` that `V-New` uses:

* `no_cyc_evidence`: no path evidence, at any path, has the type `Icyc`;
* `no_cyc_view`: in particular none with the path `x`, at `J = Eq`: the statement of the
  assignment;
* `no_static_top_le_sel`: no coercion has the type `⊤ <: x.A`.

**Statements, over the allocated typed store** `store_c`, whose context is `Γc = x : μ(x. Tcyc)`:

* `no_view_at_sel`: no run-time view has a type whose head is a selection;
* `no_evidence_at_sel`: no path evidence has such a type;
* `no_top_le_sel`: no coercion has a type `⊤ <: q.A`;
* `no_interface_evidence_store`: no path evidence has the type `Icyc`.

**The route, and the passages used.**

1. *Interface to bounds.*  Evidence `E : {A : ⊤..⊤}` gives, by the accepted rule `C-Dn`, the
   coercion `dn E A : ⊤ <: E.path.A`.  So an interface view would supply a coercion from `⊤` to a
   selection.  The two statements are different (the second does not need evidence at the
   interface), and both are proved.
2. *Static self context to allocated store.*  `open_at_root` (probe 7) is probe 4's substitution
   theorem at the root opening `x ↦ unfold (var x)`, whose path substitution is the identity: a
   typing under `·, x :ˢ Tcyc` at `J↑` is a typing under `x : μ(x. Tcyc)` at the lookup relation
   of that context.  The relation inclusion is `lift_nil_le`.  The store is typed because the
   literal is (`store_c`).
3. *Store to views.*  `eval_evidence` (probe 3): over a typed store, typed path evidence
   evaluates to a run-time view at its type.  This uses preservation, progress and termination
   of the evidence evaluator.
4. *No view.*  Every rule of run-time view typing `VwTy` resolves the type of the view to a type
   with a fixed head: a location type, a component of an opened literal, a singleton, `⊤`, the
   target of a wrapper, an intersection, or a field declaration.  In `Γc` the only location is
   `x` (`loc_inv`), and one resolution step from a selection gives `x.A` again (`res_sel`), so
   resolution from a selection only reaches selections (`resStar_sel`).  No rule applies.

Step 4 covers every rule of `VwTy` by case analysis, and steps 2 and 3 cover every rule of the
static judgments by the accepted theorems.  Nothing here is a search.

**What this is and is not.**  It measures the accepted representation and rules: with them, this
object has no view at `{A : ⊤..⊤}`.  It is not a statement about other coercive systems.
-/

namespace CoPDotBoundary

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv Head head)
open PinnedPDot.Ann
open PinnedPDot.Eval (Joinable WF Loc LSteps Res ResStar VwTy View Wrap SubInt Comp eval_evidence)
open PinnedPDot.Store (AStore StoreTy SubTyped)
open CoPDotViews.BadBounds (open_at_root lift_nil_le)

abbrev S1 : Sig := ([] : Sig),x
abbrev LA : Label := .typ 0
/-- The self. -/
abbrev x : Path S1 := .var .here

/-- The implementation type under the self: `{A : x.A..x.A}`. -/
abbrev Tcyc : Ty S1 := .rcd (.typ LA (.sel x LA) (.sel x LA))
/-- The interface: `{A : ⊤..⊤}`. -/
abbrev Icyc : Ty S1 := .rcd (.typ LA .top .top)

/-- `ν(x : {A : x.A..x.A}) {A = x.A}`. -/
abbrev litC : AVal [] := .new Tcyc (.cons .nil (.typ LA (.sel x LA)))

/-- **The implementation is typed**, at every relation. -/
theorem litC_typed (J : PRel []) : VTy J Ctx.nil litC (.mu Tcyc) := .new (.one .typ)

/-- The context of the store that holds the literal. -/
abbrev Γc : Ctx S1 := Ctx.nil.cons (.mu Tcyc)

/-- **The allocated store is typed.** -/
theorem store_c : StoreTy (AStore.nil.cons litC) Γc := .cons .nil (litC_typed _)

/-! ## Locations and resolution in `Γc` -/

/-- The only location of `Γc` is `x`, at the type the context declares. -/
theorem loc_inv {l : Path S1} {D : Ty S1} (h : Loc Γc l D) :
    l = x ∧ D = .mu (Tcyc.rename Rename.succ.lift) := by
  induction h with
  | var y =>
      cases y with
      | here => exact ⟨rfl, rfl⟩
      | there y => exact nomatch y
  | fld _ hc _ ih =>
      obtain ⟨rfl, e⟩ := ih
      injection e with _ e
      subst e
      -- the opened type of `x` is `{A : x.A..x.A}`, which has no field
      change SubInt _ Tcyc at hc
      cases hc

/-- One resolution step from a selection gives a selection: the member read is `A = x.A`. -/
theorem res_sel {p : Path S1} {T M : Ty S1} (hT : ∃ A, head T = .sel A) (h : Res Γc p T M) :
    ∃ A, head M = .sel A := by
  cases h with
  | mu =>
      obtain ⟨A, e⟩ := hT
      cases e
  | sel _ hl hc =>
      obtain ⟨rfl, e⟩ := loc_inv hl
      injection e with _ e
      subst e
      change SubInt _ Tcyc at hc
      cases hc
      exact ⟨LA, rfl⟩

/-- Resolution from a selection reaches only selections. -/
theorem resStar_sel {p : Path S1} {T N : Ty S1} (h : ResStar Γc p T N) :
    (∃ A, head T = .sel A) → ∃ A, head N = .sel A := by
  induction h with
  | refl hc =>
      intro ⟨A, e⟩
      exact ⟨A, by rw [← hc.head_eq]; exact e⟩
  | step hc hr _ ih =>
      intro ⟨A, e⟩
      exact ih (res_sel ⟨A, by rw [← hc.head_eq]; exact e⟩ hr)

/-! ## No view, no evidence, no coercion, over the store -/

/-- **No run-time view has a type whose head is a selection.**  Every rule of `VwTy` is covered:
each resolves the type to a head that is not a selection. -/
theorem no_view_at_sel {w : View S1} {T : Ty S1} (hT : ∃ A, head T = .sel A) :
    ¬ VwTy Γc w T := by
  intro h
  have hJ := Joinable.admissible store_c.wf
  cases h with
  | loc _ hl hr =>
      obtain ⟨_, e⟩ := loc_inv hl
      obtain ⟨A, eN⟩ := resStar_sel hr hT
      subst e
      cases eN
  | comp _ hl hsub hr =>
      obtain ⟨rfl, e⟩ := loc_inv hl
      injection e with _ e
      subst e
      change SubInt _ Tcyc at hsub
      cases hsub
      obtain ⟨A, eN⟩ := resStar_sel hr hT
      cases eN
  | sngl hr _ _ =>
      obtain ⟨A, eN⟩ := resStar_sel hr hT
      cases eN
  | top hr _ _ =>
      obtain ⟨A, eN⟩ := resStar_sel hr hT
      cases eN
  | wrap _ hc hr =>
      obtain ⟨A, eN⟩ := resStar_sel hr hT
      rcases Wrap.head_cases hJ _ hc with h | ⟨B, h⟩ | ⟨a, h⟩ | h <;> rw [h] at eN <;> cases eN
  | both _ _ _ hr =>
      obtain ⟨A, eN⟩ := resStar_sel hr hT
      cases eN
  | fldI _ _ hr =>
      obtain ⟨A, eN⟩ := resStar_sel hr hT
      cases eN

/-- **No path evidence has a type whose head is a selection**: it would evaluate to a view at
that type. -/
theorem no_evidence_at_sel {P : PEv S1} {T : Ty S1} (hT : ∃ A, head T = .sel A) :
    ¬ PTy (Joinable Γc) Γc P T := by
  intro h
  obtain ⟨w, _, hw, _⟩ := eval_evidence store_c.wf h
  exact no_view_at_sel hT hw

/-- **No coercion from `⊤` to a selection**: the variable `x`, cast by `top` and then by such a
coercion, would be evidence at the selection. -/
theorem no_top_le_sel {c : Co S1} {q : Path S1} {A : Label} :
    ¬ CTy (Joinable Γc) Γc c .top (.sel q A) :=
  fun hc => no_evidence_at_sel ⟨A, rfl⟩ (.cast (.cast (.var (y := .here)) .top) hc)

/-- **No path evidence at the interface**, at any path: `dn` on it would be a coercion from `⊤`
to a selection. -/
theorem no_interface_evidence_store {P : PEv S1} : ¬ PTy (Joinable Γc) Γc P Icyc :=
  fun h => no_top_le_sel (.dn h)

/-! ## The static statements -/

/-- A coercion typed under a self binder, opened at the allocated root. -/
theorem open_at_root_co {s : Sig} {J₁ J₂ : PRel (s,x)} (hJ : ∀ p q, J₁ p q → J₂ p q) {Γ : Ctx s}
    {T U₁ U₂ : Ty (s,x)} {c : Co (s,x)} (h : CTy J₁ (Γ.consSelf T) c U₁ U₂) :
    CTy J₂ (Γ.cons (.mu T)) (c.esubst PinnedPDot.Store.ESub.openRoot) U₁ U₂ := by
  have h' := h.esubst (SubTyped.openRoot hJ Γ T)
  rw [PinnedPDot.Store.ESub.openRoot_paths, PinnedPDot.Ann.Ty.subst_id, PinnedPDot.Ann.Ty.subst_id] at h'
  exact h'

/-- **No evidence at the interface under the implementation self**, for every ambient relation
of the empty scope and every path. -/
theorem no_cyc_evidence (J : PRel []) (E : PEv S1) :
    ¬ PTy J.lift (Ctx.nil.consSelf Tcyc) E Icyc :=
  fun hE => no_interface_evidence_store (open_at_root (lift_nil_le J (.mu Tcyc)) hE)

/-- **The boundary claim**: the self of `ν x.{A = x.A}` has no view at `{A : ⊤..⊤}`. -/
theorem no_cyc_view :
    ¬ ∃ E : PEv S1, E.path = .var .here ∧
      PTy (PRel.lift (Eq : PRel [])) (Ctx.nil.consSelf Tcyc) E Icyc :=
  fun ⟨E, _, hE⟩ => no_cyc_evidence _ E hE

/-- **No coercion `⊤ <: x.A` under the implementation self.**  This is the other statement: it
does not mention the interface. -/
theorem no_static_top_le_sel (J : PRel []) (c : Co S1) :
    ¬ CTy J.lift (Ctx.nil.consSelf Tcyc) c .top (.sel x LA) :=
  fun hc => no_top_le_sel (open_at_root_co (lift_nil_le J (.mu Tcyc)) hc)

/-- How the first statement reduces to the second, in the static context: evidence at the
interface with the path `x` gives the coercion by `C-Dn`. -/
theorem view_gives_top_le_sel {J : PRel S1} {E : PEv S1} (hp : E.path = .var .here)
    (hE : PTy J (Ctx.nil.consSelf Tcyc) E Icyc) :
    CTy J (Ctx.nil.consSelf Tcyc) (.dn E LA) .top (.sel x LA) := by
  have h := CTy.dn hE
  rw [hp] at h
  exact h

end CoPDotBoundary

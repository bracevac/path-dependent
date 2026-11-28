import Coercions.CoPDot.Separation.Boundary.Cyclic
import Coercions.CoPDot.Separation.Positive

/-!
# No evidence at the cyclic member, for the object with a method (GDOT-11)

The accepted `CoPDotBoundary/Cyclic.lean` proves, for the object `ν(x){A = x.A}`, that over its
allocated store no run-time view and no path evidence has a type whose head is a selection.
This module proves the same for the object of the candidate, which has a method as well:

```text
T1 = {A : x.A..x.A} ∧ {m : ∀(v : x.A) x.A}          Γ1 = x : μ(x. T1)
```

The context has two locations now, the object `x` and the closure `x.m` (`loc_inv1`).  The
member read by a resolution step from a selection is still `A = x.A` (`res_sel1`), so resolution
from a selection reaches only selections (`resStar_sel1`), and no rule of run-time view typing
applies (`no_view_at_sel1`).  `no_evidence_at_sel1`: **no path evidence, at any path, has a type
whose head is a selection**, over any well-formed store context equal to `Γ1`.

The statements and proofs follow those of the accepted file, extended by the cases of the second
component and of the second location.  They are new theorems, not instances of the accepted
ones.
-/

namespace SourceSeparation

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv Head head)
open PinnedPDot.Ann
open PinnedPDot.Eval (Joinable WF Loc LSteps Res ResStar VwTy View Wrap SubInt Comp eval_evidence)

abbrev S1 : Sig := ([] : Sig),x

/-- The object. -/
abbrev x : Path S1 := .var .here
/-- The path of its method. -/
abbrev xm : Path S1 := x.sel lm
/-- `x.A`. -/
abbrev xA : Ty S1 := .sel x LA

/-- The context of the store that holds the object: `x : μ(z. T1)`. -/
abbrev Γ1 : Ctx S1 := Ctx.nil.cons (.mu T1)

/-- The type of the method at `x`: `∀(v : x.A) x.A`. -/
abbrev MT : Ty S1 := .all xA (.sel (.var (.there .here)) LA)

/-- The locations of `Γ1`: the object, and its method. -/
theorem loc_inv1 {l : Path S1} {D : Ty S1} (h : Loc Γ1 l D) :
    (l = x ∧ D = .mu (T1.rename Rename.succ.lift)) ∨ (l = xm ∧ D = MT) := by
  induction h with
  | var y =>
      cases y with
      | here => exact .inl ⟨rfl, rfl⟩
      | there y => exact nomatch y
  | fld _ hc _ ih =>
      rcases ih with ⟨rfl, e⟩ | ⟨rfl, e⟩
      · injection e with _ e
        subst e
        change SubInt _ (T1 (s := [])) at hc
        cases hc with
        | left h => cases h
        | right h =>
            cases h
            exact .inr ⟨rfl, rfl⟩
      · cases e

/-- One resolution step from a selection gives a selection: the member read is `A = x.A`. -/
theorem res_sel1 {p : Path S1} {T M : Ty S1} (hT : ∃ A, head T = .sel A) (h : Res Γ1 p T M) :
    ∃ A, head M = .sel A := by
  cases h with
  | mu =>
      obtain ⟨A, e⟩ := hT
      cases e
  | sel _ hl hc =>
      rcases loc_inv1 hl with ⟨rfl, e⟩ | ⟨rfl, e⟩
      · injection e with _ e
        subst e
        change SubInt _ (T1 (s := [])) at hc
        cases hc with
        | left h =>
            cases h
            exact ⟨LA, rfl⟩
        | right h => cases h
      · cases e

/-- Resolution from a selection reaches only selections. -/
theorem resStar_sel1 {p : Path S1} {T N : Ty S1} (h : ResStar Γ1 p T N) :
    (∃ A, head T = .sel A) → ∃ A, head N = .sel A := by
  induction h with
  | refl hc =>
      intro ⟨A, e⟩
      exact ⟨A, by rw [← hc.head_eq]; exact e⟩
  | step hc hr _ ih =>
      intro ⟨A, e⟩
      exact ih (res_sel1 ⟨A, by rw [← hc.head_eq]; exact e⟩ hr)

/-- **No run-time view has a type whose head is a selection.** -/
theorem no_view_at_sel1 (hΓ : WF Γ1) {w : View S1} {T : Ty S1} (hT : ∃ A, head T = .sel A) :
    ¬ VwTy Γ1 w T := by
  intro h
  have hJ := Joinable.admissible hΓ
  cases h with
  | loc _ hl hr =>
      obtain ⟨A, eN⟩ := resStar_sel1 hr hT
      rcases loc_inv1 hl with ⟨_, e⟩ | ⟨_, e⟩ <;> subst e <;> cases eN
  | comp _ hl hsub hr =>
      obtain ⟨A, eN⟩ := resStar_sel1 hr hT
      rcases loc_inv1 hl with ⟨rfl, e⟩ | ⟨rfl, e⟩
      · injection e with _ e
        subst e
        change SubInt _ (T1 (s := [])) at hsub
        cases hsub with
        | refl => cases eN
        | left h => cases h; cases eN
        | right h => cases h; cases eN
      · cases e
  | sngl hr _ _ =>
      obtain ⟨A, eN⟩ := resStar_sel1 hr hT
      cases eN
  | top hr _ _ =>
      obtain ⟨A, eN⟩ := resStar_sel1 hr hT
      cases eN
  | wrap _ hc hr =>
      obtain ⟨A, eN⟩ := resStar_sel1 hr hT
      rcases Wrap.head_cases hJ _ hc with h | ⟨B, h⟩ | ⟨a, h⟩ | h <;> rw [h] at eN <;> cases eN
  | both _ _ _ hr =>
      obtain ⟨A, eN⟩ := resStar_sel1 hr hT
      cases eN
  | fldI _ _ hr =>
      obtain ⟨A, eN⟩ := resStar_sel1 hr hT
      cases eN

/-- **No path evidence has a type whose head is a selection**: it would evaluate to a view at
that type. -/
theorem no_evidence_at_sel1 (hΓ : WF Γ1) {P : PEv S1} {T : Ty S1} (hT : ∃ A, head T = .sel A) :
    ¬ PTy (Joinable Γ1) Γ1 P T := by
  intro h
  obtain ⟨w, _, hw, _⟩ := eval_evidence hΓ h
  exact no_view_at_sel1 hΓ hT hw

end SourceSeparation

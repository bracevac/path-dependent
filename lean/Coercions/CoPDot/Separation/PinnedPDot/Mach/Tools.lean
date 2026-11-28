import Coercions.CoPDot.Separation.PinnedPDot.Mach.Erase

/-!
# Tools for the example traces

* `Reach c c'`: some sequence of machine steps from `c` to `c'`, the renaming forgotten; with
  `Reach.adm`, `Reach.real`, `Reach.trans`, `Reach.asteps`.
* `ASteps.ev`, `ASteps.evR`: a sequence of evaluator steps of the head is a sequence of
  administrative steps, in either phase.
* `MSteps.erase`, `Reach.erase`: a machine run from a configuration that satisfies the invariant
  erases to a source run `PDot.Source.Reds`.  This is the forward correspondence for a sequence;
  it is `MStep.erase` repeated and says nothing about lifting a source run.
* `Reach.ok`: the reached configuration satisfies the invariant at some answer type.
-/

namespace PinnedPDot.Mach

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Store Lookups Conf Red Reds)
open PinnedPDot.Ann
open PinnedPDot.Eval
open PinnedPDot.Store (AStore StoreTy LitAt LamAt)

theorem ASteps.trans {s : Sig} {c c' c'' : Cfg s} (h₁ : ASteps c c') (h₂ : ASteps c' c'') :
    ASteps c c'' := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact .step h (ih h₂)

/-- Evaluator steps of the head, in the ordinary phase. -/
theorem ASteps.ev {s : Sig} {σ : AStore s} {K : List (Frame s)} {p q : Path s} {Q : PEv s}
    {e e' : St s} (h : Steps e e') : ASteps ⟨σ, K, .app p e q Q⟩ ⟨σ, K, .app p e' q Q⟩ := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.ev hs) ih

/-- Evaluator steps of the head, in the raw phase. -/
theorem ASteps.evR {s : Sig} {σ : AStore s} {K : List (Frame s)} {p q : Path s} {Q : PEv s}
    {e e' : St s} (h : Steps e e') : ASteps ⟨σ, K, .appR p e q Q⟩ ⟨σ, K, .appR p e' q Q⟩ := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.evR hs) ih

/-- Reachability by machine steps. -/
def Reach {s s' : Sig} (c : Cfg s) (c' : Cfg s') : Prop := ∃ ρ : Rename s s', MSteps c c' ρ

theorem Reach.refl {s : Sig} (c : Cfg s) : Reach c c := ⟨_, .refl⟩

theorem Reach.trans {s s' s'' : Sig} {c : Cfg s} {c' : Cfg s'} {c'' : Cfg s''}
    (h₁ : Reach c c') (h₂ : Reach c' c'') : Reach c c'' := by
  obtain ⟨ρ, h₁⟩ := h₁
  induction h₁ with
  | refl => exact h₂
  | step h _ ih =>
      obtain ⟨ρ₀, h₀⟩ := ih h₂
      exact ⟨_, .step h h₀⟩

theorem Reach.adm {s : Sig} {c c' : Cfg s} (h : AStep c c') : Reach c c' :=
  ⟨_, .step (.adm h) .refl⟩

theorem Reach.real {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {ρ : Rename s s'} (h : RStep c c' ρ) :
    Reach c c' :=
  ⟨_, .step (.real h) .refl⟩

theorem Reach.asteps {s : Sig} {c c' : Cfg s} (h : ASteps c c') : Reach c c' := by
  induction h with
  | refl => exact Reach.refl _
  | step h _ ih => exact (Reach.adm h).trans ih

/-- A machine run erases to a source run. -/
theorem MSteps.erase {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {ρ : Rename s s'}
    (hs : MSteps c c' ρ) : ∀ {A : Ty s}, Ok c A → Reds c.erase c'.erase := by
  induction hs with
  | refl => exact fun _ => .refl
  | step h₁ _ ih =>
      intro A h
      rcases h₁.erase h with e | hr
      · rw [← e]
        exact ih (h₁.preservation h)
      · exact .step ⟨_, hr⟩ (ih (h₁.preservation h))

theorem Reach.erase {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {A : Ty s} (h : Ok c A)
    (hs : Reach c c') : Reds c.erase c'.erase := by
  obtain ⟨ρ, hs⟩ := hs
  exact hs.erase h

theorem Reach.ok {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {A : Ty s} (h : Ok c A)
    (hs : Reach c c') : ∃ A' : Ty s', Ok c' A' := by
  obtain ⟨ρ, hs⟩ := hs
  exact ⟨_, hs.preservation h⟩

end PinnedPDot.Mach

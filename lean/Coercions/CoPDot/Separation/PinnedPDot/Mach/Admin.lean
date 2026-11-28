import Coercions.CoPDot.Separation.PinnedPDot.Mach.Machine

/-!
# Administrative termination

No typing hypothesis is used in the termination argument.

The measure of a configuration is the pair `(phase, weight)`, ordered lexicographically:

```
phase (tm t) = 2      phase (app …) = 1      phase (appR …) = 0
weight = 2 · adm t + casts K        for tm t,   adm counting the casts and lets at the head of t
weight = 2 · m e + casts K          for app p e q Q and appR p e q Q,   m the measure of probe 3
```

`AStep.measure`: every administrative step lowers the phase, or keeps it and lowers the weight.
The step `opn` fetches a coercion of any size from the store, so the weight after it is not
bounded by the weight before; it lowers the phase, and the lexicographic order asks no more.

* `admin_acc`, `admin_wf`: the converse of `AStep` is well-founded, for every configuration,
  typed or not.  `admin_no_infinite`: there is no infinite sequence of administrative steps.
* `admin_progress`: from a configuration that satisfies the invariant, finitely many
  administrative steps reach a configuration, still satisfying it, that is final or takes a
  **real** step.  So safety is not sustained by administrative work alone.

This is about the machine's own steps.  It says nothing about termination of the program:
real steps may go on for ever.
-/

namespace PinnedPDot.Mach

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Lookups)
open PinnedPDot.Ann
open PinnedPDot.Eval

/-- The casts and lets at the head of a term. -/
def adm : ATm s → Nat
  | .cast t _ => adm t + 1
  | .lett t _ => adm t + 1
  | .path _ _ => 0
  | .val _ _ => 0
  | .app _ _ _ _ => 0

/-- The coercion frames of a continuation. -/
def casts : List (Frame s) → Nat
  | [] => 0
  | .co _ :: K => casts K + 1
  | .lett _ :: K => casts K

def Cfg.phase (c : Cfg s) : Nat :=
  match c.r with
  | .tm _ => 2
  | .app _ _ _ _ => 1
  | .appR _ _ _ _ => 0

def Cfg.weight (c : Cfg s) : Nat :=
  match c.r with
  | .tm t => 2 * adm t + casts c.K
  | .app _ e _ _ => 2 * e.m + casts c.K
  | .appR _ e _ _ => 2 * e.m + casts c.K

/-- Every administrative step lowers the phase, or keeps it and lowers the weight. -/
theorem AStep.measure {s : Sig} {c c' : Cfg s} (h : AStep c c') :
    c'.phase < c.phase ∨ (c'.phase = c.phase ∧ c'.weight < c.weight) := by
  cases h with
  | lett => exact .inr ⟨rfl, by simp only [Cfg.weight, adm, casts]; omega⟩
  | cast => exact .inr ⟨rfl, by simp only [Cfg.weight, adm, casts]; omega⟩
  | coPath => exact .inr ⟨rfl, by simp only [Cfg.weight, adm, casts]; omega⟩
  | coVal => exact .inr ⟨rfl, by simp only [Cfg.weight, adm, casts]; omega⟩
  | focus => exact .inl (by simp only [Cfg.phase]; omega)
  | ev hs =>
      have := hs.measure_lt
      exact .inr ⟨rfl, by simp only [Cfg.weight]; omega⟩
  | evR hs =>
      have := hs.measure_lt
      exact .inr ⟨rfl, by simp only [Cfg.weight]; omega⟩
  | peel =>
      exact .inr ⟨rfl, by simp only [Cfg.weight, casts, St.m, View.weight, Wrap.weight]; omega⟩
  | peelR =>
      exact .inr ⟨rfl, by simp only [Cfg.weight, casts, St.m, View.weight, Wrap.weight]; omega⟩
  | opn _ _ => exact .inl (by simp only [Cfg.phase]; omega)

theorem admin_acc_aux {s : Sig} (n : Nat) :
    ∀ (m : Nat) (c : Cfg s), c.phase ≤ n → c.weight ≤ m → Acc (fun c' c => AStep c c') c := by
  induction n with
  | zero =>
      intro m
      induction m with
      | zero =>
          intro c hp hw
          constructor
          intro c' hs
          rcases hs.measure with h | ⟨_, h⟩
          · exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le h hp)).elim
          · exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le h hw)).elim
      | succ m ihm =>
          intro c hp hw
          constructor
          intro c' hs
          rcases hs.measure with h | ⟨h₁, h₂⟩
          · exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le h hp)).elim
          · exact ihm c' (by rw [h₁]; exact hp) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h₂ hw))
  | succ n ihn =>
      intro m
      induction m with
      | zero =>
          intro c hp hw
          constructor
          intro c' hs
          rcases hs.measure with h | ⟨_, h⟩
          · exact ihn c'.weight c' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h hp)) (Nat.le_refl _)
          · exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le h hw)).elim
      | succ m ihm =>
          intro c hp hw
          constructor
          intro c' hs
          rcases hs.measure with h | ⟨h₁, h₂⟩
          · exact ihn c'.weight c' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h hp)) (Nat.le_refl _)
          · exact ihm c' (by rw [h₁]; exact hp) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h₂ hw))

/-- Every configuration is accessible for the converse of `AStep`.  No typing hypothesis. -/
theorem admin_acc {s : Sig} (c : Cfg s) : Acc (fun c' c => AStep c c') c :=
  admin_acc_aux c.phase c.weight c (Nat.le_refl _) (Nat.le_refl _)

theorem admin_wf {s : Sig} : WellFounded (fun (c' c : Cfg s) => AStep c c') := ⟨admin_acc⟩

/-- There is no infinite sequence of administrative steps. -/
theorem admin_no_infinite {s : Sig} (f : Nat → Cfg s) : ¬ ∀ n, AStep (f n) (f (n + 1)) := by
  intro hf
  have key : ∀ c : Cfg s, Acc (fun c' c => AStep c c') c → ∀ n, f n = c → False := by
    intro c hacc
    induction hacc with
    | intro c _ ih =>
        intro n e
        subst e
        exact ih (f (n + 1)) (hf n) (n + 1) rfl
  exact key (f 0) (admin_acc _) 0 rfl

/-- Zero or more administrative steps. -/
inductive ASteps {s : Sig} : Cfg s → Cfg s → Prop where
  | refl {c : Cfg s} : ASteps c c
  | step {c c' c'' : Cfg s} : AStep c c' → ASteps c' c'' → ASteps c c''

theorem ASteps.preservation {s : Sig} {c c' : Cfg s} {A : Ty s} (hs : ASteps c c')
    (h : Ok c A) : Ok c' A := by
  induction hs with
  | refl => exact h
  | step h₁ _ ih => exact ih (h₁.preservation h)

/-- Administrative termination with typed progress: after finitely many administrative steps the
configuration is final or takes a real step. -/
theorem admin_progress {s : Sig} {c : Cfg s} {A : Ty s} (h : Ok c A) :
    ∃ c' : Cfg s, ASteps c c' ∧ Ok c' A ∧
      (Final c' ∨ ∃ (s' : Sig) (c'' : Cfg s') (ρ : Rename s s'), RStep c' c'' ρ) := by
  have hacc := admin_acc c
  induction hacc with
  | intro c _ ih =>
      rcases h.progress with hf | ⟨s', c', ρ, hstep⟩
      · exact ⟨c, .refl, h, .inl hf⟩
      · cases hstep with
        | adm ha =>
            obtain ⟨c₁, hs, hok, hres⟩ := ih _ ha (ha.preservation h)
            exact ⟨c₁, .step ha hs, hok, hres⟩
        | real hr => exact ⟨c, .refl, h, .inr ⟨_, _, _, hr⟩⟩

end PinnedPDot.Mach

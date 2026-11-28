import CoPDotMach.Tools

/-!
# Administrative termination over stores with nested seal metadata (GDOT-7; GDOT-16)

Extended copy of the accepted `probes/guarded-recursive/probe5/CoPDotMach/Admin.lean`.

*Changed for GDOT-16.*  The store is the store with metadata of GDOT-14 (`NestedStore.NStore`),
its typing is `NStoreTy`, and the potential is the one that `NStoreTy.sealedR` derives for the
**collected** table: an entry is at the path of a literal, root or nested, and its charge is
bounded at the level of its allocation root.  The declarations `AStep.measure`, `AStep.measure'`,
`admin_acc_aux`, `admin_acc`, `admin_no_infinite` are restated over these stores; their proofs
are the accepted ones.  The measure, the peeling inequality and the scope of the theorems are
unchanged.  New: `Cfg.Below`, `ASteps.measure_below`, `ASteps.weight_lt`: the measure along a whole
administrative segment, used for the connected segments of the examples.

The accepted theorem was for every configuration, typed or not: the accepted evaluator decreased
a size with no hypothesis.  Since GDOT-4 an evidence step can fetch a seal and force a suspension,
and decreases only a size **plus a charge** paid by a potential of the seal table
(`Step.measure_lt`).  So termination is now a property of configurations whose **store is
admissibly typed**: the potential is derived from the store typing (`NStoreTy.sealedR`), not asked
of the user.  Nothing is claimed for an untyped store.

The measure of a configuration is the pair `(phase, weight φ)`, ordered lexicographically, for a
potential `φ` of the seal table of its store:

```
phase (tm t) = 2      phase (app …) = 1      phase (appR …) = 0
weight φ = 2 · adm t + casts K                 for tm t
weight φ = 2 · (m e + ch φ e) + casts K        for app p e q Q and appR p e q Q
```

`adm` counts the casts and lets at the head of the term; a sealed literal is a value and counts
`0`.  `casts` counts the pending coercion frames: a frame counts `1`, whatever the size of its
coercion.

* `AStep.store`: an administrative step keeps the store.  So the context, the table and the
  potential are fixed along an administrative segment.
* `peel_weight_lt`: **peeling an `all` wrapper** removes the wrapper from the head and pushes one
  frame, the codomain coercion instantiated at the argument.  The head loses at least `2` and the
  frames gain `1`, for every potential, payload, argument and codomain.  The instantiated
  coercion is client evidence of any size and is not measured.  (The inequality was checked
  independently by Codex, `audits/GDOT6AdminBoundary.lean`.)
* `AStep.measure`: over a typed store and a potential of its table, every administrative step
  lowers the phase, or keeps it and lowers the weight.  The evidence steps are runtime steps of
  the store; they are steps of the evidence layer by `SStep.iff_step`, and decrease by
  `Step.measure_lt` with `local_all`.  `opn` fetches a coercion of any size from the store: it
  lowers the phase.
* `admin_acc`: **a configuration whose store is admissibly typed is accessible** for the converse
  of `AStep`.  `Ok.admin_acc`.  `admin_no_infinite`: no infinite sequence of administrative steps
  starts at such a configuration.
  `Ok.admin_no_infinite`: the same from a configuration that satisfies the invariant.  The
  hypothesis is on the store only: the term, the head and the continuation need not be typed.
  Without it the statement is false (`SealBridge/Untyped.lean`).
* `admin_progress`: from a configuration that satisfies the invariant, finitely many
  administrative steps reach a configuration, still satisfying it, that is final or takes a
  **real** step.

This is about the machine's own steps.  It says nothing about termination of the program: real
steps may go on for ever, and so may the lookup of a path.
-/

namespace CoPDotMach

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Lookups)
open CoPDotAnn
open CoPDotEval
open SealStore
open NestedStore

/-- The casts and lets at the head of a term.  A sealed literal is a value. -/
def adm : ATm s → Nat
  | .cast t _ => adm t + 1
  | .lett t _ => adm t + 1
  | .path _ _ => 0
  | .val _ _ => 0
  | .app _ _ _ _ => 0
  | .valS _ _ _ _ => 0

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

/-- The weight, for a potential `φ`: the head of an application is weighed with its charge. -/
def Cfg.weight (φ : Nat → Nat) (c : Cfg s) : Nat :=
  match c.r with
  | .tm t => 2 * adm t + casts c.K
  | .app _ e _ _ => 2 * (e.m + e.ch φ) + casts c.K
  | .appR _ e _ _ => 2 * (e.m + e.ch φ) + casts c.K

/-- An administrative step keeps the store. -/
theorem AStep.store {s : Sig} {c c' : Cfg s} (h : AStep c c') : c'.σ = c.σ := by
  cases h <;> rfl

/-- **Peeling pays for its frame.**  Removing an `all` wrapper from the head and adding one frame
lowers the weight, for every potential, payload and pair of coercions. -/
theorem peel_weight_lt {s : Sig} (φ : Nat → Nat) (w : View s) (c : Co s) (d : Co (s,x))
    (k : Nat) :
    2 * ((St.ret w).m + (St.ret w).ch φ) + (k + 1) <
      2 * ((St.ret (.wrap (.all c d) w)).m + (St.ret (.wrap (.all c d) w)).ch φ) + k := by
  simp only [St.m, St.ch, View.weight, View.ch, Wrap.weight, Wrap.co, coCh]
  omega

/-- **Every administrative step lowers the phase, or keeps it and lowers the weight**, over a
typed store and a potential of its table. -/
theorem AStep.measure {s : Sig} {c c' : Cfg s} {Γ : Ctx s} {φ : Nat → Nat}
    (hσ : NStoreTy c.σ Γ) (hφ : Potential c.σ.seals φ) (h : AStep c c') :
    c'.phase < c.phase ∨ (c'.phase = c.phase ∧ c'.weight φ < c.weight φ) := by
  cases h with
  | lett _ => exact .inr ⟨rfl, by simp only [Cfg.weight, adm, casts]; omega⟩
  | cast => exact .inr ⟨rfl, by simp only [Cfg.weight, adm, casts]; omega⟩
  | coPath => exact .inr ⟨rfl, by simp only [Cfg.weight, adm, casts]; omega⟩
  | coVal => exact .inr ⟨rfl, by simp only [Cfg.weight, adm, casts]; omega⟩
  | coValS => exact .inr ⟨rfl, by simp only [Cfg.weight, adm, casts]; omega⟩
  | focus => exact .inl (by simp only [Cfg.phase]; omega)
  | ev hs =>
      -- a runtime evidence step of the store is a step of the evidence layer at its context
      have := Step.measure_lt (local_all Γ) hφ ((SStep.iff_step hσ).1 hs)
      exact .inr ⟨rfl, by simp only [Cfg.weight]; omega⟩
  | evR hs =>
      have := Step.measure_lt (local_all Γ) hφ ((SStep.iff_step hσ).1 hs)
      exact .inr ⟨rfl, by simp only [Cfg.weight]; omega⟩
  | @peel σ K p q c d w Q =>
      exact .inr ⟨rfl, by
        have := peel_weight_lt φ w c d (casts K)
        simp only [Cfg.weight, casts]
        omega⟩
  | @peelR σ K p q c d w Q =>
      exact .inr ⟨rfl, by
        have := peel_weight_lt φ w c d (casts K)
        simp only [Cfg.weight, casts]
        omega⟩
  | opn _ _ => exact .inl (by simp only [Cfg.phase]; omega)

/-- The same along a fixed store, with the store of the successor. -/
theorem AStep.measure' {s : Sig} {σ₀ : NStore s} {Γ : Ctx s} {φ : Nat → Nat}
    (hσ : NStoreTy σ₀ Γ) (hφ : Potential σ₀.seals φ) {c c' : Cfg s} (e : c.σ = σ₀)
    (h : AStep c c') :
    c'.σ = σ₀ ∧ (c'.phase < c.phase ∨ (c'.phase = c.phase ∧ c'.weight φ < c.weight φ)) := by
  subst e
  exact ⟨h.store, h.measure hσ hφ⟩

theorem admin_acc_aux {s : Sig} {σ₀ : NStore s} {Γ : Ctx s} {φ : Nat → Nat}
    (hσ : NStoreTy σ₀ Γ) (hφ : Potential σ₀.seals φ) (n : Nat) :
    ∀ (m : Nat) (c : Cfg s), c.σ = σ₀ → c.phase ≤ n → c.weight φ ≤ m →
      Acc (fun c' c => AStep c c') c := by
  induction n with
  | zero =>
      intro m
      induction m with
      | zero =>
          intro c e hp hw
          constructor
          intro c' hs
          rcases hs.measure' hσ hφ e with ⟨_, h | ⟨_, h⟩⟩
          · exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le h hp)).elim
          · exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le h hw)).elim
      | succ m ihm =>
          intro c e hp hw
          constructor
          intro c' hs
          rcases hs.measure' hσ hφ e with ⟨e', h | ⟨h₁, h₂⟩⟩
          · exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le h hp)).elim
          · exact ihm c' e' (by rw [h₁]; exact hp)
              (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h₂ hw))
  | succ n ihn =>
      intro m
      induction m with
      | zero =>
          intro c e hp hw
          constructor
          intro c' hs
          rcases hs.measure' hσ hφ e with ⟨e', h | ⟨_, h⟩⟩
          · exact ihn (c'.weight φ) c' e' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h hp))
              (Nat.le_refl _)
          · exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le h hw)).elim
      | succ m ihm =>
          intro c e hp hw
          constructor
          intro c' hs
          rcases hs.measure' hσ hφ e with ⟨e', h | ⟨h₁, h₂⟩⟩
          · exact ihn (c'.weight φ) c' e' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h hp))
              (Nat.le_refl _)
          · exact ihm c' e' (by rw [h₁]; exact hp)
              (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h₂ hw))

/-- **A configuration whose store is admissibly typed is accessible** for the converse of
`AStep`.  The potential is derived from the store typing. -/
theorem admin_acc {s : Sig} {c : Cfg s} {Γ : Ctx s} (hσ : NStoreTy c.σ Γ) :
    Acc (fun c' c => AStep c c') c := by
  obtain ⟨φ, hφ⟩ := hσ.sealedR.pot
  exact admin_acc_aux hσ hφ c.phase (c.weight φ) c rfl (Nat.le_refl _) (Nat.le_refl _)

/-- A configuration that satisfies the invariant is accessible. -/
theorem Ok.admin_acc {s : Sig} {c : Cfg s} {A : Ty s} (h : Ok c A) :
    Acc (fun c' c => AStep c c') c := by
  cases h with
  | intro hσ _ _ _ _ => exact CoPDotMach.admin_acc hσ

/-- No infinite sequence of administrative steps starts at an accessible configuration. -/
theorem no_infinite_of_acc {s : Sig} (f : Nat → Cfg s)
    (hacc : Acc (fun c' c => AStep c c') (f 0)) : ¬ ∀ n, AStep (f n) (f (n + 1)) := by
  intro hf
  have key : ∀ c : Cfg s, Acc (fun c' c => AStep c c') c → ∀ n, f n = c → False := by
    intro c hacc
    induction hacc with
    | intro c _ ih =>
        intro n e
        subst e
        exact ih (f (n + 1)) (hf n) (n + 1) rfl
  exact key (f 0) hacc 0 rfl

/-- **No infinite sequence of administrative steps** starts at a configuration whose store is
admissibly typed. -/
theorem admin_no_infinite {s : Sig} (f : Nat → Cfg s) {Γ : Ctx s} (hσ : NStoreTy (f 0).σ Γ) :
    ¬ ∀ n, AStep (f n) (f (n + 1)) :=
  no_infinite_of_acc f (admin_acc hσ)

/-- **No infinite administrative execution from a configuration that satisfies the invariant.** -/
theorem Ok.admin_no_infinite {s : Sig} {c : Cfg s} {A : Ty s} (h : Ok c A) (f : Nat → Cfg s)
    (e : f 0 = c) : ¬ ∀ n, AStep (f n) (f (n + 1)) :=
  no_infinite_of_acc f (e ▸ h.admin_acc)

/-- **Administrative termination with typed progress**: after finitely many administrative steps
the configuration is final or takes a real step. -/
theorem admin_progress {s : Sig} {c : Cfg s} {A : Ty s} (h : Ok c A) :
    ∃ c' : Cfg s, ASteps c c' ∧ Ok c' A ∧
      (Final c' ∨ ∃ (s' : Sig) (c'' : Cfg s') (ρ : Rename s s'), RStep c' c'' ρ) := by
  have hacc := h.admin_acc
  induction hacc with
  | intro c _ ih =>
      rcases h.progress with hf | ⟨s', c', ρ, hstep⟩
      · exact ⟨c, .refl, h, .inl hf⟩
      · cases hstep with
        | adm ha =>
            obtain ⟨c₁, hs, hok, hres⟩ := ih _ ha (ha.preservation h)
            exact ⟨c₁, .step ha hs, hok, hres⟩
        | real hr => exact ⟨c, .refl, h, .inr ⟨_, _, _, hr⟩⟩

/-! ## The measure along an administrative segment (GDOT-16) -/

/-- The strict order of the measure, for a potential `φ`: the phase is lower, or it is the same
and the weight is lower. -/
def Cfg.Below (φ : Nat → Nat) (c' c : Cfg s) : Prop :=
  c'.phase < c.phase ∨ (c'.phase = c.phase ∧ c'.weight φ < c.weight φ)

theorem Cfg.Below.trans {φ : Nat → Nat} {c₁ c₂ c₃ : Cfg s} (h₁ : Cfg.Below φ c₂ c₁)
    (h₂ : Cfg.Below φ c₃ c₂) : Cfg.Below φ c₃ c₁ := by
  rcases h₁ with h₁ | ⟨e₁, h₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, h₂⟩
  · exact .inl (Nat.lt_trans h₂ h₁)
  · exact .inl (by rw [e₂]; exact h₁)
  · exact .inl (by rw [← e₁]; exact h₂)
  · exact .inr ⟨e₂.trans e₁, Nat.lt_trans h₂ h₁⟩

/-- **A non-empty administrative segment over a typed store lowers the measure**, for every
potential of the collected table of that store.  The store, and with it the context, the table
and the potential, are the same along the segment. -/
theorem ASteps.measure_below {s : Sig} {σ₀ : NStore s} {Γ : Ctx s} {φ : Nat → Nat}
    (hσ : NStoreTy σ₀ Γ) (hφ : Potential σ₀.seals φ) {c c' : Cfg s} (h : ASteps c c') :
    c.σ = σ₀ → c' = c ∨ Cfg.Below φ c' c := by
  induction h with
  | refl => exact fun _ => .inl rfl
  | step h₁ _ ih =>
      intro e
      obtain ⟨e', hlt⟩ := h₁.measure' hσ hφ e
      rcases ih e' with rfl | h₂
      · exact .inr hlt
      · exact .inr (Cfg.Below.trans hlt h₂)

/-- The same for a segment between two different configurations in one phase: the weight is
lower. -/
theorem ASteps.weight_lt {s : Sig} {σ₀ : NStore s} {Γ : Ctx s} {φ : Nat → Nat}
    (hσ : NStoreTy σ₀ Γ) (hφ : Potential σ₀.seals φ) {c c' : Cfg s} (h : ASteps c c')
    (e : c.σ = σ₀) (hne : c' ≠ c) (hp : c'.phase = c.phase) : c'.weight φ < c.weight φ := by
  rcases h.measure_below hσ hφ e with h | h | ⟨_, h⟩
  · exact absurd h hne
  · exact absurd h (by rw [hp]; exact Nat.lt_irrefl _)
  · exact h

end CoPDotMach

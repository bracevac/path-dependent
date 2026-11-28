import Coercions.CoPDot.Core.Rules

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotProbe/Relation.lean` of the frozen GDOT-80 package (sha256 `8e325acb87779399a00baa4cbddc54f5aa6aa607ac13926c613a0b9b2e15fe50`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotProbe.Relation` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe1/CoPDotProbe/Relation.lean` (sha256 `c3bf0f0580fd4e37c507e358edde3268541f9364f521094836bdc0e94049ee8b`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotProbeW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

namespace PRel


/-- The interface of an alias relation: an equivalence that is a congruence for selection. -/
structure Admissible {s : Sig} (J : PRel s) : Prop where
  refl : ∀ p, J p p
  symm : ∀ {p q}, J p q → J q p
  trans : ∀ {p q r}, J p q → J q r → J p r
  sel : ∀ {p q} (a : Label), J p q → J (p.sel a) (q.sel a)


/-- Inversion of `J↑` with both paths general.  `cases` cannot be used on a hypothesis whose first
path is already a weakening. -/
theorem lift_inv {s : Sig} {J : PRel s} {a b : Path (s,x)} (h : J.lift a b) :
    a = b ∨ ∃ p q, a = p.weaken ∧ b = q.weaken ∧ J p q := by
  cases h with
  | refl => exact .inl rfl
  | weaken h => exact .inr ⟨_, _, rfl, rfl, h⟩


/-- Weakening is injective on paths. -/
theorem weaken_inj {s : Sig} {p q : Path s} (h : p.weaken (k := .var) = q.weaken) : p = q :=
  Path.rename_inj p q Rename.succ Rename.succ_injective h


/-- The lift of an admissible relation is admissible. -/
theorem Admissible.lift {s : Sig} {J : PRel s} (hJ : J.Admissible) : J.lift.Admissible where
  refl := .refl
  symm := by
    intro a b h
    cases h with
    | refl => exact .refl _
    | weaken h => exact .weaken (hJ.symm h)
  trans := by
    intro a b c h₁ h₂
    cases h₁ with
    | refl => exact h₂
    | @weaken p q hpq =>
        rcases lift_inv h₂ with he | ⟨p', q', hp, hq, h'⟩
        · subst he
          exact .weaken hpq
        · obtain rfl := weaken_inj hp
          subst hq
          exact .weaken (hJ.trans hpq h')
  sel := by
    intro a b l h
    cases h with
    | refl => exact .refl _
    | @weaken p q hpq => exact .weaken (p := p.sel l) (q := q.sel l) (hJ.sel l hpq)


/-- Clause (S2) under a binder: if a path substitution sends `J₁` into `J₂`, its lift sends `J₁↑`
into `J₂↑`.  No property of the relations is used. -/
theorem lift_subst {s₁ s₂ : Sig} {J₁ : PRel s₁} {J₂ : PRel s₂} {σ : PathSubst s₁ s₂}
    (h : ∀ p q, J₁ p q → J₂ (p.subst σ) (q.subst σ)) :
    ∀ p q, J₁.lift p q → J₂.lift (p.subst σ.lift) (q.subst σ.lift) := by
  intro a b hab
  cases hab with
  | refl => exact .refl _
  | weaken hpq =>
      rw [Path.weaken_subst_lift, Path.weaken_subst_lift]
      exact .weaken (h _ _ hpq)


/-- The same for a renaming. -/
theorem lift_rename {s₁ s₂ : Sig} {J₁ : PRel s₁} {J₂ : PRel s₂} {ρ : Rename s₁ s₂}
    (h : ∀ p q, J₁ p q → J₂ (p.rename ρ) (q.rename ρ)) :
    ∀ p q, J₁.lift p q → J₂.lift (p.rename ρ.lift) (q.rename ρ.lift) := by
  intro a b hab
  cases hab with
  | refl => exact .refl _
  | weaken hpq =>
      rw [Path.weaken_rename, Path.weaken_rename]
      exact .weaken (h _ _ hpq)


/-- Two substitutions whose images are related variable by variable have related images at every
path.  Uses the congruence for selection. -/
theorem pointwise_path {s₁ s₂ : Sig} {J₂ : PRel s₂} (hJ₂ : J₂.Admissible) {σ σ' : PathSubst s₁ s₂}
    (hpt : ∀ x, J₂ (σ.var x) (σ'.var x)) : ∀ q : Path s₁, J₂ (q.subst σ) (q.subst σ') := by
  intro q
  induction q with
  | var x => exact hpt x
  | sel p a ih => exact hJ₂.sel a ih


/-- Pointwise related substitutions have pointwise related lifts. -/
theorem pointwise_lift {s₁ s₂ : Sig} {J₂ : PRel s₂} {σ σ' : PathSubst s₁ s₂}
    (hpt : ∀ x, J₂ (σ.var x) (σ'.var x)) : ∀ x, J₂.lift (σ.lift.var x) (σ'.lift.var x) := by
  intro x
  cases x with
  | here => exact .refl _
  | there y => exact .weaken (hpt y)


end PRel


end CoPDotProbeW

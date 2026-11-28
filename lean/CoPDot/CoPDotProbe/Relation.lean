import Coercions.PDot.Source.Binding

/-!
# Alias relations

An alias relation `J` is a relation on the paths of one scope.  The interface `PRel.Admissible`
asks that it be an equivalence and a congruence for selection.  `J.lift` is the relation under one
more binder: a path is related to itself, and the weakenings of two `J`-related paths are related.
So a path through the new variable is related to itself only.

Results of this file: `PRel.Admissible.lift` (the lift of an admissible relation is admissible),
`PRel.lift_mono`, `PRel.lift_subst` and `PRel.lift_rename` (a map of relations lifts under a
binder), `PRel.pointwise_path` and `PRel.pointwise_lift` (pointwise related substitutions),
`PRel.lift_eq` (the lift of equality is equality), the closure `PRel.closure` of a relation under
the interface, with `PRel.closure_admissible` and `PRel.closure_subst`.

Paths, renamings and path substitutions are the pDOT source's, which takes them from
`Paths.FCdot` (`vendor/`, unchanged).
-/

namespace CoPDotProbe

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

/-- A relation on the paths of one scope. -/
abbrev PRel (s : Sig) : Type := Path s → Path s → Prop

namespace PRel

/-- The interface of an alias relation: an equivalence that is a congruence for selection. -/
structure Admissible {s : Sig} (J : PRel s) : Prop where
  refl : ∀ p, J p p
  symm : ∀ {p q}, J p q → J q p
  trans : ∀ {p q r}, J p q → J q r → J p r
  sel : ∀ {p q} (a : Label), J p q → J (p.sel a) (q.sel a)

/-- `J↑`, the relation under one more binder. -/
inductive lift {s : Sig} (J : PRel s) : PRel (s,x) where
  | refl (p : Path (s,x)) : lift J p p
  | weaken {p q : Path s} : J p q → lift J p.weaken q.weaken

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

/-- `J↑` relates two weakened paths only when `J` relates them, for reflexive `J`. -/
theorem lift_weaken_iff {s : Sig} {J : PRel s} (hJ : ∀ p, J p p) {p q : Path s} :
    J.lift p.weaken q.weaken ↔ J p q := by
  constructor
  · intro h
    rcases lift_inv h with he | ⟨p', q', hp, hq, h'⟩
    · obtain rfl := weaken_inj he
      exact hJ p
    · obtain rfl := weaken_inj hp
      obtain rfl := weaken_inj hq
      exact h'
  · exact .weaken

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

/-- The lift is monotone. -/
theorem lift_mono {s : Sig} {J J' : PRel s} (h : ∀ p q, J p q → J' p q) :
    ∀ p q, J.lift p q → J'.lift p q := by
  intro a b hab
  cases hab with
  | refl => exact .refl _
  | weaken hpq => exact .weaken (h _ _ hpq)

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

/-- Equality is admissible.  It is the relation of the static calculus. -/
theorem eq_admissible {s : Sig} : Admissible (Eq : PRel s) where
  refl := fun _ => rfl
  symm := Eq.symm
  trans := Eq.trans
  sel := fun a h => congrArg (Path.sel · a) h

/-- The lift of a relation inside equality is inside equality. -/
theorem lift_sub_eq {s : Sig} {J : PRel s} (h : ∀ p q, J p q → p = q) :
    ∀ p q, J.lift p q → p = q := by
  intro a b hab
  cases hab with
  | refl => rfl
  | weaken hpq => rw [h _ _ hpq]

/-- The lift of equality is equality. -/
theorem lift_eq {s : Sig} {a b : Path (s,x)} : PRel.lift (Eq : PRel s) a b ↔ a = b :=
  ⟨lift_sub_eq (fun _ _ h => h) a b, fun h => h ▸ .refl a⟩

/-! ## The least admissible relation above a relation -/

/-- The closure of `R` under the interface. -/
inductive closure {s : Sig} (R : PRel s) : PRel s where
  | base {p q : Path s} : R p q → closure R p q
  | refl (p : Path s) : closure R p p
  | symm {p q : Path s} : closure R p q → closure R q p
  | trans {p q r : Path s} : closure R p q → closure R q r → closure R p r
  | sel {p q : Path s} (a : Label) : closure R p q → closure R (p.sel a) (q.sel a)

theorem closure_admissible {s : Sig} (R : PRel s) : (closure R).Admissible where
  refl := .refl
  symm := .symm
  trans := .trans
  sel := .sel

/-- A path substitution that sends the generators into an admissible relation sends the closure
into it.  This is how (S2) is checked for a relation given by generators. -/
theorem closure_subst {s₁ s₂ : Sig} {R : PRel s₁} {J₂ : PRel s₂} (hJ₂ : J₂.Admissible)
    (σ : PathSubst s₁ s₂) (hR : ∀ p q, R p q → J₂ (p.subst σ) (q.subst σ)) :
    ∀ p q, closure R p q → J₂ (p.subst σ) (q.subst σ) := by
  intro p q h
  induction h with
  | base h => exact hR _ _ h
  | refl p => exact hJ₂.refl _
  | symm _ ih => exact hJ₂.symm ih
  | trans _ _ ih₁ ih₂ => exact hJ₂.trans ih₁ ih₂
  | sel a _ ih => exact hJ₂.sel a ih

end PRel

end CoPDotProbe

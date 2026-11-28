import Coercions.CoPDot.Separation.Probe.Relation

/-!
# Structural conversion along an alias relation

`Conv J S T` is `S ≈_J T`: the two types have the same shape and their paths are related by `J`
position by position, at `J↑` under the binder of `μ` and under the binder of `∀`.  Every type
constructor of the pDOT source has its rule; the two declaration forms are the rules `typ` and
`trm`.

Results (required result 1 of the probe):

* `Conv.refl`, `Conv.symm`, `Conv.trans`: an equivalence at an admissible relation;
* `Conv.mono`: monotone in the relation;
* `Conv.eq_iff`: at equality, conversion is equality of types;
* `Conv.subst`: one path substitution that maps `J₁` into `J₂` maps `≈_{J₁}` into `≈_{J₂}`, with
  no property asked of the relations; `Conv.rename` and `Conv.weaken` are instances;
* `Conv.subst₂`: the same for two pointwise related substitutions, at an admissible target;
* `Conv.open`: the opening corollary, `T ≈_{J↑} T'` and `J p q` give `T⟨p⟩ ≈_J T'⟨q⟩`;
* `Conv.head_eq` and the inversions `Conv.*_left`, `Conv.*_right`: conversion preserves the outer
  type constructor, with its labels.
-/

namespace CoPDotProbe

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec)

/-- `S ≈_J T`. -/
inductive Conv : {s : Sig} → PRel s → Ty s → Ty s → Prop where
  | top {s : Sig} {J : PRel s} : Conv J .top .top
  | bot {s : Sig} {J : PRel s} : Conv J .bot .bot
  | typ {s : Sig} {J : PRel s} {A : Label} {S S' U U' : Ty s} :
      Conv J S S' → Conv J U U' → Conv J (.rcd (.typ A S U)) (.rcd (.typ A S' U'))
  | trm {s : Sig} {J : PRel s} {a : Label} {T T' : Ty s} :
      Conv J T T' → Conv J (.rcd (.trm a T)) (.rcd (.trm a T'))
  | and {s : Sig} {J : PRel s} {T T' U U' : Ty s} :
      Conv J T T' → Conv J U U' → Conv J (.and T U) (.and T' U')
  | sel {s : Sig} {J : PRel s} {p q : Path s} {A : Label} :
      J p q → Conv J (.sel p A) (.sel q A)
  | mu {s : Sig} {J : PRel s} {T T' : Ty (s,x)} :
      Conv J.lift T T' → Conv J (.mu T) (.mu T')
  | all {s : Sig} {J : PRel s} {S S' : Ty s} {T T' : Ty (s,x)} :
      Conv J S S' → Conv J.lift T T' → Conv J (.all S T) (.all S' T')
  | sngl {s : Sig} {J : PRel s} {p q : Path s} :
      J p q → Conv J (.sngl p) (.sngl q)

namespace Conv

/-! ## An equivalence -/

mutual
/-- Reflexivity needs the relation reflexive, and nothing else: `J↑` is reflexive by its first
rule. -/
theorem refl_of : ∀ {s : Sig} {J : PRel s}, (∀ p, J p p) → ∀ T : Ty s, Conv J T T
  | _, _, _, .top => .top
  | _, _, _, .bot => .bot
  | _, _, hJ, .rcd D => refl_dec hJ D
  | _, _, hJ, .and T U => .and (refl_of hJ T) (refl_of hJ U)
  | _, _, hJ, .sel p _ => .sel (hJ p)
  | _, _, _, .mu T => .mu (refl_of PRel.lift.refl T)
  | _, _, hJ, .all S T => .all (refl_of hJ S) (refl_of PRel.lift.refl T)
  | _, _, hJ, .sngl p => .sngl (hJ p)
theorem refl_dec : ∀ {s : Sig} {J : PRel s}, (∀ p, J p p) → ∀ D : Dec s, Conv J (.rcd D) (.rcd D)
  | _, _, hJ, .typ _ S U => .typ (refl_of hJ S) (refl_of hJ U)
  | _, _, hJ, .trm _ T => .trm (refl_of hJ T)
end

theorem refl {s : Sig} {J : PRel s} (hJ : J.Admissible) (T : Ty s) : Conv J T T :=
  refl_of hJ.refl T

/-- Under a binder the relation is `J↑`, reflexive whatever `J` is. -/
theorem refl_lift {s : Sig} {J : PRel s} (T : Ty (s,x)) : Conv J.lift T T :=
  refl_of PRel.lift.refl T

theorem symm_aux {s : Sig} {J : PRel s} {S T : Ty s} (h : Conv J S T) :
    J.Admissible → Conv J T S := by
  induction h with
  | top => intro _; exact .top
  | bot => intro _; exact .bot
  | typ _ _ ih₁ ih₂ => intro hJ; exact .typ (ih₁ hJ) (ih₂ hJ)
  | trm _ ih => intro hJ; exact .trm (ih hJ)
  | and _ _ ih₁ ih₂ => intro hJ; exact .and (ih₁ hJ) (ih₂ hJ)
  | sel h => intro hJ; exact .sel (hJ.symm h)
  | mu _ ih => intro hJ; exact .mu (ih hJ.lift)
  | all _ _ ih₁ ih₂ => intro hJ; exact .all (ih₁ hJ) (ih₂ hJ.lift)
  | sngl h => intro hJ; exact .sngl (hJ.symm h)

theorem symm {s : Sig} {J : PRel s} (hJ : J.Admissible) {S T : Ty s} (h : Conv J S T) :
    Conv J T S :=
  symm_aux h hJ

theorem trans_aux {s : Sig} {J : PRel s} {S T : Ty s} (h : Conv J S T) :
    J.Admissible → ∀ {U : Ty s}, Conv J T U → Conv J S U := by
  induction h with
  | top => intro _ U h₂; exact h₂
  | bot => intro _ U h₂; exact h₂
  | typ _ _ ih₁ ih₂ =>
      intro hJ U h₂
      cases h₂ with
      | typ h₂₁ h₂₂ => exact .typ (ih₁ hJ h₂₁) (ih₂ hJ h₂₂)
  | trm _ ih =>
      intro hJ U h₂
      cases h₂ with
      | trm h₂' => exact .trm (ih hJ h₂')
  | and _ _ ih₁ ih₂ =>
      intro hJ U h₂
      cases h₂ with
      | and h₂₁ h₂₂ => exact .and (ih₁ hJ h₂₁) (ih₂ hJ h₂₂)
  | sel h =>
      intro hJ U h₂
      cases h₂ with
      | sel h' => exact .sel (hJ.trans h h')
  | mu _ ih =>
      intro hJ U h₂
      cases h₂ with
      | mu h₂' => exact .mu (ih hJ.lift h₂')
  | all _ _ ih₁ ih₂ =>
      intro hJ U h₂
      cases h₂ with
      | all h₂₁ h₂₂ => exact .all (ih₁ hJ h₂₁) (ih₂ hJ.lift h₂₂)
  | sngl h =>
      intro hJ U h₂
      cases h₂ with
      | sngl h' => exact .sngl (hJ.trans h h')

theorem trans {s : Sig} {J : PRel s} (hJ : J.Admissible) {S T U : Ty s}
    (h₁ : Conv J S T) (h₂ : Conv J T U) : Conv J S U :=
  trans_aux h₁ hJ h₂

/-! ## Monotone in the relation; equality -/

theorem mono_aux {s : Sig} {J : PRel s} {S T : Ty s} (h : Conv J S T) :
    ∀ {J' : PRel s}, (∀ p q, J p q → J' p q) → Conv J' S T := by
  induction h with
  | top => intro _ _; exact .top
  | bot => intro _ _; exact .bot
  | typ _ _ ih₁ ih₂ => intro _ hJ; exact .typ (ih₁ hJ) (ih₂ hJ)
  | trm _ ih => intro _ hJ; exact .trm (ih hJ)
  | and _ _ ih₁ ih₂ => intro _ hJ; exact .and (ih₁ hJ) (ih₂ hJ)
  | sel h => intro _ hJ; exact .sel (hJ _ _ h)
  | mu _ ih => intro _ hJ; exact .mu (ih (PRel.lift_mono hJ))
  | all _ _ ih₁ ih₂ => intro _ hJ; exact .all (ih₁ hJ) (ih₂ (PRel.lift_mono hJ))
  | sngl h => intro _ hJ; exact .sngl (hJ _ _ h)

theorem mono {s : Sig} {J J' : PRel s} (hJ : ∀ p q, J p q → J' p q) {S T : Ty s}
    (h : Conv J S T) : Conv J' S T :=
  mono_aux h hJ

theorem eq_of_sub_eq_aux {s : Sig} {J : PRel s} {S T : Ty s} (h : Conv J S T) :
    (∀ p q, J p q → p = q) → S = T := by
  induction h with
  | top => intro _; rfl
  | bot => intro _; rfl
  | typ _ _ ih₁ ih₂ => intro hJ; rw [ih₁ hJ, ih₂ hJ]
  | trm _ ih => intro hJ; rw [ih hJ]
  | and _ _ ih₁ ih₂ => intro hJ; rw [ih₁ hJ, ih₂ hJ]
  | sel h => intro hJ; rw [hJ _ _ h]
  | mu _ ih => intro hJ; rw [ih (PRel.lift_sub_eq hJ)]
  | all _ _ ih₁ ih₂ => intro hJ; rw [ih₁ hJ, ih₂ (PRel.lift_sub_eq hJ)]
  | sngl h => intro hJ; rw [hJ _ _ h]

/-- At equality, the relation of the static calculus, conversion is equality of types.  So
`P-Conv` and `C-Conv` are vacuous there. -/
theorem eq_iff {s : Sig} {S T : Ty s} : Conv (Eq : PRel s) S T ↔ S = T :=
  ⟨fun h => eq_of_sub_eq_aux h (fun _ _ h => h), fun h => h ▸ refl PRel.eq_admissible S⟩

/-! ## Substitution -/

theorem subst_aux {s₁ : Sig} {J₁ : PRel s₁} {S T : Ty s₁} (h : Conv J₁ S T) :
    ∀ {s₂ : Sig} {J₂ : PRel s₂} (σ : PathSubst s₁ s₂),
      (∀ p q, J₁ p q → J₂ (p.subst σ) (q.subst σ)) → Conv J₂ (S.subst σ) (T.subst σ) := by
  induction h with
  | top => intro _ _ σ _; exact .top
  | bot => intro _ _ σ _; exact .bot
  | typ _ _ ih₁ ih₂ => intro _ _ σ hσ; exact .typ (ih₁ σ hσ) (ih₂ σ hσ)
  | trm _ ih => intro _ _ σ hσ; exact .trm (ih σ hσ)
  | and _ _ ih₁ ih₂ => intro _ _ σ hσ; exact .and (ih₁ σ hσ) (ih₂ σ hσ)
  | sel h => intro _ _ σ hσ; exact .sel (hσ _ _ h)
  | mu _ ih => intro _ _ σ hσ; exact .mu (ih σ.lift (PRel.lift_subst hσ))
  | all _ _ ih₁ ih₂ =>
      intro _ _ σ hσ; exact .all (ih₁ σ hσ) (ih₂ σ.lift (PRel.lift_subst hσ))
  | sngl h => intro _ _ σ hσ; exact .sngl (hσ _ _ h)

/-- Conversion under one substitution.  The hypothesis is clause (S2) of the substitution
contract.  Neither relation is asked to be admissible. -/
theorem subst {s₁ s₂ : Sig} {J₁ : PRel s₁} {J₂ : PRel s₂} (σ : PathSubst s₁ s₂)
    (hσ : ∀ p q, J₁ p q → J₂ (p.subst σ) (q.subst σ)) {S T : Ty s₁} (h : Conv J₁ S T) :
    Conv J₂ (S.subst σ) (T.subst σ) :=
  subst_aux h σ hσ

theorem rename {s₁ s₂ : Sig} {J₁ : PRel s₁} {J₂ : PRel s₂} (ρ : Rename s₁ s₂)
    (hρ : ∀ p q, J₁ p q → J₂ (p.rename ρ) (q.rename ρ)) {S T : Ty s₁} (h : Conv J₁ S T) :
    Conv J₂ (S.rename ρ) (T.rename ρ) := by
  rw [← Ty.subst_ofRename, ← Ty.subst_ofRename]
  refine h.subst (PathSubst.ofRename ρ) ?_
  intro p q hpq
  rw [Path.subst_ofRename, Path.subst_ofRename]
  exact hρ p q hpq

/-- Conversion is closed under weakening, into the lifted relation. -/
theorem weaken {s : Sig} {J : PRel s} {S T : Ty s} (h : Conv J S T) :
    Conv J.lift S.weaken T.weaken :=
  h.rename Rename.succ (fun _ _ hpq => .weaken hpq)

theorem subst₂_aux {s₁ : Sig} {J₁ : PRel s₁} {S T : Ty s₁} (h : Conv J₁ S T) :
    ∀ {s₂ : Sig} {J₂ : PRel s₂} (σ σ' : PathSubst s₁ s₂), J₂.Admissible →
      (∀ x, J₂ (σ.var x) (σ'.var x)) →
      (∀ p q, J₁ p q → J₂ (p.subst σ) (q.subst σ)) →
      Conv J₂ (S.subst σ) (T.subst σ') := by
  induction h with
  | top => intro _ _ σ σ' _ _ _; exact .top
  | bot => intro _ _ σ σ' _ _ _; exact .bot
  | typ _ _ ih₁ ih₂ =>
      intro _ _ σ σ' hJ₂ hpt hσ; exact .typ (ih₁ σ σ' hJ₂ hpt hσ) (ih₂ σ σ' hJ₂ hpt hσ)
  | trm _ ih => intro _ _ σ σ' hJ₂ hpt hσ; exact .trm (ih σ σ' hJ₂ hpt hσ)
  | and _ _ ih₁ ih₂ =>
      intro _ _ σ σ' hJ₂ hpt hσ; exact .and (ih₁ σ σ' hJ₂ hpt hσ) (ih₂ σ σ' hJ₂ hpt hσ)
  | sel h =>
      intro _ _ σ σ' hJ₂ hpt hσ
      exact .sel (hJ₂.trans (hσ _ _ h) (PRel.pointwise_path hJ₂ hpt _))
  | mu _ ih =>
      intro _ _ σ σ' hJ₂ hpt hσ
      exact .mu (ih σ.lift σ'.lift hJ₂.lift (PRel.pointwise_lift hpt) (PRel.lift_subst hσ))
  | all _ _ ih₁ ih₂ =>
      intro _ _ σ σ' hJ₂ hpt hσ
      exact .all (ih₁ σ σ' hJ₂ hpt hσ)
        (ih₂ σ.lift σ'.lift hJ₂.lift (PRel.pointwise_lift hpt) (PRel.lift_subst hσ))
  | sngl h =>
      intro _ _ σ σ' hJ₂ hpt hσ
      exact .sngl (hJ₂.trans (hσ _ _ h) (PRel.pointwise_path hJ₂ hpt _))

/-- Conversion under two pointwise related substitutions (design 5.3, the lemma "conversion under
substitution"): if `σ` and `σ'` have `J₂`-related images at every variable and `σ` maps `J₁` into
`J₂`, then `S ≈_{J₁} T` gives `S σ ≈_{J₂} T σ'`. -/
theorem subst₂ {s₁ s₂ : Sig} {J₁ : PRel s₁} {J₂ : PRel s₂} (hJ₂ : J₂.Admissible)
    {σ σ' : PathSubst s₁ s₂} (hpt : ∀ x, J₂ (σ.var x) (σ'.var x))
    (hσ : ∀ p q, J₁ p q → J₂ (p.subst σ) (q.subst σ)) {S T : Ty s₁} (h : Conv J₁ S T) :
    Conv J₂ (S.subst σ) (T.subst σ') :=
  subst₂_aux h σ σ' hJ₂ hpt hσ

/-- The opening corollary: bodies convertible under the binder, opened at related paths, are
convertible. -/
theorem «open» {s : Sig} {J : PRel s} (hJ : J.Admissible) {T T' : Ty (s,x)} {p q : Path s}
    (h : Conv J.lift T T') (hpq : J p q) : Conv J (T.substPath p) (T'.substPath q) := by
  refine subst₂ hJ (σ := PathSubst.one p) (σ' := PathSubst.one q) ?_ ?_ h
  · intro y
    cases y with
    | here => exact hpq
    | there y => exact hJ.refl _
  · intro a b hab
    cases hab with
    | refl => exact hJ.refl _
    | weaken h' =>
        rw [Path.subst_one, Path.subst_one, Path.weaken_substPath, Path.weaken_substPath]
        exact h'

/-! ## Conversion preserves the outer constructor -/

end Conv

/-- The outer constructor of a type, with the label where it has one. -/
inductive Head : Type where
  | top | bot | typ (A : Label) | trm (a : Label) | and | sel (A : Label) | mu | all | sngl
deriving DecidableEq

def head {s : Sig} : Ty s → Head
  | .top => .top
  | .bot => .bot
  | .rcd (.typ A _ _) => .typ A
  | .rcd (.trm a _) => .trm a
  | .and _ _ => .and
  | .sel _ A => .sel A
  | .mu _ => .mu
  | .all _ _ => .all
  | .sngl _ => .sngl

namespace Conv

/-- Conversion never changes the outer constructor, at any relation. -/
theorem head_eq {s : Sig} {J : PRel s} {S T : Ty s} (h : Conv J S T) : head S = head T := by
  cases h <;> rfl

theorem top_left {s : Sig} {J : PRel s} {U : Ty s} (h : Conv J .top U) : U = .top := by
  cases h; rfl

theorem top_right {s : Sig} {J : PRel s} {U : Ty s} (h : Conv J U .top) : U = .top := by
  cases h; rfl

theorem bot_left {s : Sig} {J : PRel s} {U : Ty s} (h : Conv J .bot U) : U = .bot := by
  cases h; rfl

theorem bot_right {s : Sig} {J : PRel s} {U : Ty s} (h : Conv J U .bot) : U = .bot := by
  cases h; rfl

theorem typ_left {s : Sig} {J : PRel s} {A : Label} {S T U : Ty s}
    (h : Conv J (.rcd (.typ A S T)) U) :
    ∃ S' T', U = .rcd (.typ A S' T') ∧ Conv J S S' ∧ Conv J T T' := by
  cases h with
  | typ h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩

theorem typ_right {s : Sig} {J : PRel s} {A : Label} {S' T' U : Ty s}
    (h : Conv J U (.rcd (.typ A S' T'))) :
    ∃ S T, U = .rcd (.typ A S T) ∧ Conv J S S' ∧ Conv J T T' := by
  cases h with
  | typ h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩

theorem trm_left {s : Sig} {J : PRel s} {a : Label} {T U : Ty s}
    (h : Conv J (.rcd (.trm a T)) U) : ∃ T', U = .rcd (.trm a T') ∧ Conv J T T' := by
  cases h with
  | trm h₁ => exact ⟨_, rfl, h₁⟩

theorem trm_right {s : Sig} {J : PRel s} {a : Label} {T' U : Ty s}
    (h : Conv J U (.rcd (.trm a T'))) : ∃ T, U = .rcd (.trm a T) ∧ Conv J T T' := by
  cases h with
  | trm h₁ => exact ⟨_, rfl, h₁⟩

theorem and_left {s : Sig} {J : PRel s} {T₁ T₂ U : Ty s} (h : Conv J (.and T₁ T₂) U) :
    ∃ T₁' T₂', U = .and T₁' T₂' ∧ Conv J T₁ T₁' ∧ Conv J T₂ T₂' := by
  cases h with
  | and h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩

theorem and_right {s : Sig} {J : PRel s} {T₁' T₂' U : Ty s} (h : Conv J U (.and T₁' T₂')) :
    ∃ T₁ T₂, U = .and T₁ T₂ ∧ Conv J T₁ T₁' ∧ Conv J T₂ T₂' := by
  cases h with
  | and h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩

theorem sel_left {s : Sig} {J : PRel s} {p : Path s} {A : Label} {U : Ty s}
    (h : Conv J (.sel p A) U) : ∃ q, U = .sel q A ∧ J p q := by
  cases h with
  | sel h₁ => exact ⟨_, rfl, h₁⟩

theorem sel_right {s : Sig} {J : PRel s} {q : Path s} {A : Label} {U : Ty s}
    (h : Conv J U (.sel q A)) : ∃ p, U = .sel p A ∧ J p q := by
  cases h with
  | sel h₁ => exact ⟨_, rfl, h₁⟩

theorem mu_left {s : Sig} {J : PRel s} {T : Ty (s,x)} {U : Ty s} (h : Conv J (.mu T) U) :
    ∃ T', U = .mu T' ∧ Conv J.lift T T' := by
  cases h with
  | mu h₁ => exact ⟨_, rfl, h₁⟩

theorem mu_right {s : Sig} {J : PRel s} {T' : Ty (s,x)} {U : Ty s} (h : Conv J U (.mu T')) :
    ∃ T, U = .mu T ∧ Conv J.lift T T' := by
  cases h with
  | mu h₁ => exact ⟨_, rfl, h₁⟩

theorem all_left {s : Sig} {J : PRel s} {S : Ty s} {T : Ty (s,x)} {U : Ty s}
    (h : Conv J (.all S T) U) :
    ∃ S' T', U = .all S' T' ∧ Conv J S S' ∧ Conv J.lift T T' := by
  cases h with
  | all h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩

theorem all_right {s : Sig} {J : PRel s} {S' : Ty s} {T' : Ty (s,x)} {U : Ty s}
    (h : Conv J U (.all S' T')) :
    ∃ S T, U = .all S T ∧ Conv J S S' ∧ Conv J.lift T T' := by
  cases h with
  | all h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩

theorem sngl_left {s : Sig} {J : PRel s} {p : Path s} {U : Ty s} (h : Conv J (.sngl p) U) :
    ∃ q, U = .sngl q ∧ J p q := by
  cases h with
  | sngl h₁ => exact ⟨_, rfl, h₁⟩

theorem sngl_right {s : Sig} {J : PRel s} {q : Path s} {U : Ty s} (h : Conv J U (.sngl q)) :
    ∃ p, U = .sngl p ∧ J p q := by
  cases h with
  | sngl h₁ => exact ⟨_, rfl, h₁⟩

/-- Both endpoints function types: componentwise, the codomains at `J↑`. -/
theorem all_inv {s : Sig} {J : PRel s} {S S' : Ty s} {T T' : Ty (s,x)}
    (h : Conv J (.all S T) (.all S' T')) : Conv J S S' ∧ Conv J.lift T T' := by
  cases h with
  | all h₁ h₂ => exact ⟨h₁, h₂⟩

theorem mu_inv {s : Sig} {J : PRel s} {T T' : Ty (s,x)} (h : Conv J (.mu T) (.mu T')) :
    Conv J.lift T T' := by
  cases h with
  | mu h₁ => exact h₁

theorem sel_inv {s : Sig} {J : PRel s} {p q : Path s} {A B : Label}
    (h : Conv J (.sel p A) (.sel q B)) : A = B ∧ J p q := by
  cases h with
  | sel h₁ => exact ⟨rfl, h₁⟩

theorem sngl_inv {s : Sig} {J : PRel s} {p q : Path s} (h : Conv J (.sngl p) (.sngl q)) :
    J p q := by
  cases h with
  | sngl h₁ => exact h₁

end Conv

end CoPDotProbe

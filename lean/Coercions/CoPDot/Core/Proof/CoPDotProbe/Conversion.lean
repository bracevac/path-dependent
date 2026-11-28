import Coercions.CoPDot.Core.Rules
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Relation

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotProbe/Conversion.lean` of the frozen GDOT-80 package (sha256 `71c790c57fc24390125b33c5a3c9924fe922993b262e1e1455473ec3e61f66e1`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotProbe.Conversion` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe1/CoPDotProbe/Conversion.lean` (sha256 `a6518cbe32959a91d25d5c47c6049669c51b679238d65cdc11ffe5b3f4638893`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotProbeW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec)

namespace Conv


mutual
/-- Reflexivity needs the relation reflexive, and nothing else: `J↑` is reflexive by its first
rule. -/
theorem refl_of : ∀ {s : Sig} {J : PRel s}, (∀ p, J p p) → ∀ T : Ty s, Conv J T T
  | _, _, _, .top => .top
  | _, _, _, .bot => .bot
  | _, _, hJ, .rcd D => refl_dec hJ D
  | _, _, hJ, .and T U => .and (refl_of hJ T) (refl_of hJ U)
  | _, _, hJ, .or T U => .or (refl_of hJ T) (refl_of hJ U)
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
  | or _ _ ih₁ ih₂ => intro hJ; exact .or (ih₁ hJ) (ih₂ hJ)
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
  | or _ _ ih₁ ih₂ =>
      intro hJ U h₂
      cases h₂ with
      | or h₂₁ h₂₂ => exact .or (ih₁ hJ h₂₁) (ih₂ hJ h₂₂)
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


theorem subst_aux {s₁ : Sig} {J₁ : PRel s₁} {S T : Ty s₁} (h : Conv J₁ S T) :
    ∀ {s₂ : Sig} {J₂ : PRel s₂} (σ : PathSubst s₁ s₂),
      (∀ p q, J₁ p q → J₂ (p.subst σ) (q.subst σ)) → Conv J₂ (S.subst σ) (T.subst σ) := by
  induction h with
  | top => intro _ _ σ _; exact .top
  | bot => intro _ _ σ _; exact .bot
  | typ _ _ ih₁ ih₂ => intro _ _ σ hσ; exact .typ (ih₁ σ hσ) (ih₂ σ hσ)
  | trm _ ih => intro _ _ σ hσ; exact .trm (ih σ hσ)
  | and _ _ ih₁ ih₂ => intro _ _ σ hσ; exact .and (ih₁ σ hσ) (ih₂ σ hσ)
  | or _ _ ih₁ ih₂ => intro _ _ σ hσ; exact .or (ih₁ σ hσ) (ih₂ σ hσ)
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
  | or _ _ ih₁ ih₂ =>
      intro _ _ σ σ' hJ₂ hpt hσ; exact .or (ih₁ σ σ' hJ₂ hpt hσ) (ih₂ σ σ' hJ₂ hpt hσ)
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
convertible.  (**GDOT-80**: added by hand; the port missed it, its name is escaped.) -/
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

end Conv


/-- The outer constructor of a type, with the label where it has one. -/
inductive Head : Type where
  | top | bot | typ (A : Label) | trm (a : Label) | and | sel (A : Label) | mu | all | sngl
  /-- **GDOT-80**: the head of a union (the auxiliary change of `option-design.md` 12.7). -/
  | or
deriving DecidableEq


def head {s : Sig} : Ty s → Head
  | .top => .top
  | .bot => .bot
  | .rcd (.typ A _ _) => .typ A
  | .rcd (.trm a _) => .trm a
  | .and _ _ => .and
  | .or _ _ => .or
  | .sel _ A => .sel A
  | .mu _ => .mu
  | .all _ _ => .all
  | .sngl _ => .sngl


namespace Conv


/-- Conversion never changes the outer constructor, at any relation. -/
theorem head_eq {s : Sig} {J : PRel s} {S T : Ty s} (h : Conv J S T) : head S = head T := by
  cases h <;> rfl


theorem typ_left {s : Sig} {J : PRel s} {A : Label} {S T U : Ty s}
    (h : Conv J (.rcd (.typ A S T)) U) :
    ∃ S' T', U = .rcd (.typ A S' T') ∧ Conv J S S' ∧ Conv J T T' := by
  cases h with
  | typ h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩


theorem trm_left {s : Sig} {J : PRel s} {a : Label} {T U : Ty s}
    (h : Conv J (.rcd (.trm a T)) U) : ∃ T', U = .rcd (.trm a T') ∧ Conv J T T' := by
  cases h with
  | trm h₁ => exact ⟨_, rfl, h₁⟩


theorem and_left {s : Sig} {J : PRel s} {T₁ T₂ U : Ty s} (h : Conv J (.and T₁ T₂) U) :
    ∃ T₁' T₂', U = .and T₁' T₂' ∧ Conv J T₁ T₁' ∧ Conv J T₂ T₂' := by
  cases h with
  | and h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩


/-- **GDOT-80**: inversion at a union. -/
theorem or_left {s : Sig} {J : PRel s} {T₁ T₂ U : Ty s} (h : Conv J (.or T₁ T₂) U) :
    ∃ T₁' T₂', U = .or T₁' T₂' ∧ Conv J T₁ T₁' ∧ Conv J T₂ T₂' := by
  cases h with
  | or h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩


theorem sel_left {s : Sig} {J : PRel s} {p : Path s} {A : Label} {U : Ty s}
    (h : Conv J (.sel p A) U) : ∃ q, U = .sel q A ∧ J p q := by
  cases h with
  | sel h₁ => exact ⟨_, rfl, h₁⟩


theorem mu_left {s : Sig} {J : PRel s} {T : Ty (s,x)} {U : Ty s} (h : Conv J (.mu T) U) :
    ∃ T', U = .mu T' ∧ Conv J.lift T T' := by
  cases h with
  | mu h₁ => exact ⟨_, rfl, h₁⟩


theorem all_left {s : Sig} {J : PRel s} {S : Ty s} {T : Ty (s,x)} {U : Ty s}
    (h : Conv J (.all S T) U) :
    ∃ S' T', U = .all S' T' ∧ Conv J S S' ∧ Conv J.lift T T' := by
  cases h with
  | all h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩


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


end CoPDotProbeW

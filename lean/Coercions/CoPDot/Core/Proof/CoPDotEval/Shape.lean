import Coercions.CoPDot.Core.Rules
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Relation
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Conversion
import Coercions.CoPDot.PDot.ReplU
import Coercions.CoPDot.PDot.TypingU
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Evidence
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Terms
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Reskel
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Occurs
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Typing

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotEval/Shape.lean` of the frozen GDOT-80 package (sha256 `fd352ba72d7b75e0f81e460e53a9ddc58634ec7c93215f265bf0322253ed1577`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotEval.Shape` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe3/CoPDotEval/Shape.lean` (sha256 `f4324a67f9823486a5de9366f456ab73931324a1d11889a7f834f501be2fd379`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotEvalW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW (PEv Co ESub PTy CTy TTy VTy DTy DsTy ATm AVal ADef ADefs)

theorem decLabel_subst {s₁ s₂ : Sig} (D : Dec s₁) (σ : PathSubst s₁ s₂) :
    decLabel (D.subst σ) = decLabel D := by
  cases D <;> rfl


theorem recLabels_subst {s₁ s₂ : Sig} : ∀ (T : Ty s₁) (σ : PathSubst s₁ s₂),
    recLabels (T.subst σ) = recLabels T
  | .top, _ => rfl
  | .bot, _ => rfl
  | .rcd D, σ => by simp only [Ty.subst, recLabels, decLabel_subst]
  | .and T U, σ => by
      simp only [Ty.subst, recLabels, recLabels_subst T σ, recLabels_subst U σ]
  | .or T U, σ => by
      simp only [Ty.subst, recLabels, recLabels_subst T σ, recLabels_subst U σ]
  | .sel _ _, _ => rfl
  | .mu _, _ => rfl
  | .all _ _, _ => rfl
  | .sngl _, _ => rfl


theorem SubInt.subst {s₁ s₂ : Sig} {C T : Ty s₁} (σ : PathSubst s₁ s₂) (h : SubInt C T) :
    SubInt (C.subst σ) (T.subst σ) := by
  induction h with
  | refl => exact .refl
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih


theorem SubInt.trans {s : Sig} {A B C : Ty s} (h₁ : SubInt A B) (h₂ : SubInt B C) :
    SubInt A C := by
  induction h₂ with
  | refl => exact h₁
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih


theorem SubInt.and_left {s : Sig} {C₁ C₂ T : Ty s} (h : SubInt (.and C₁ C₂) T) : SubInt C₁ T :=
  SubInt.trans (.left .refl) h


theorem SubInt.and_right {s : Sig} {C₁ C₂ T : Ty s} (h : SubInt (.and C₁ C₂) T) : SubInt C₂ T :=
  SubInt.trans (.right .refl) h


theorem SubInt.shape {s : Sig} {C T : Ty s} (h : SubInt C T) : Shape T → Shape C := by
  induction h with
  | refl => exact id
  | left _ ih =>
      intro hT
      cases hT with
      | and h₁ _ _ => exact ih h₁
  | right _ ih =>
      intro hT
      cases hT with
      | and _ h₂ _ => exact ih h₂


/-- The label of a component is among the labels. -/
theorem SubInt.label_mem {s : Sig} {C T : Ty s} (h : SubInt C T) :
    ∀ {D : Dec s}, C = .rcd D → decLabel D ∈ recLabels T := by
  induction h with
  | refl =>
      intro D hC
      subst hC
      simp [recLabels]
  | left _ ih =>
      intro D hC
      simp only [recLabels, List.mem_append]
      exact .inl (ih hC)
  | right _ ih =>
      intro D hC
      simp only [recLabels, List.mem_append]
      exact .inr (ih hC)


theorem Comp.label_mem {s : Sig} {D : Dec s} {T : Ty s} (h : Comp D T) :
    decLabel D ∈ recLabels T :=
  SubInt.label_mem h rfl


/-- A component of a shape is a declaration of the shape's form. -/
theorem Comp.dshape {s : Sig} {D : Dec s} {T : Ty s} (hT : Shape T) (h : Comp D T) :
    DShape D := by
  have := SubInt.shape h hT
  cases this with
  | one hD => exact hD


theorem Comp.unique_aux {s : Sig} {C T : Ty s} (h₁ : SubInt C T) :
    ∀ {D₁ D₂ : Dec s}, C = .rcd D₁ → Shape T → Comp D₂ T → decLabel D₁ = decLabel D₂ →
      D₁ = D₂ := by
  induction h₁ with
  | refl =>
      intro D₁ D₂ hC _ h₂ _
      subst hC
      cases h₂ with
      | refl => rfl
  | left h ih =>
      intro D₁ D₂ hC hS h₂ hl
      cases hS with
      | and hT hU hd =>
          cases h₂ with
          | left h₂' => exact ih hC hT h₂' hl
          | right h₂' =>
              exact (hd _ (SubInt.label_mem h hC) (hl ▸ Comp.label_mem h₂')).elim
  | right h ih =>
      intro D₁ D₂ hC hS h₂ hl
      cases hS with
      | and hT hU hd =>
          cases h₂ with
          | left h₂' =>
              exact (hd _ (Comp.label_mem h₂') (hl ▸ SubInt.label_mem h hC)).elim
          | right h₂' => exact ih hC hU h₂' hl


/-- In a shape, a label has one declaration. -/
theorem Comp.unique {s : Sig} {T : Ty s} {D₁ D₂ : Dec s} (hT : Shape T) (h₁ : Comp D₁ T)
    (h₂ : Comp D₂ T) (hl : decLabel D₁ = decLabel D₂) : D₁ = D₂ :=
  Comp.unique_aux h₁ rfl hT h₂ hl


mutual
theorem Shape.subst {s₁ s₂ : Sig} {T : Ty s₁} (σ : PathSubst s₁ s₂) (h : Shape T) :
    Shape (T.subst σ) := by
  match h with
  | .top => exact .top
  | .one hD => exact .one (hD.subst σ)
  | .and h₁ h₂ hd =>
      refine .and (h₁.subst σ) (h₂.subst σ) ?_
      intro l hl₁ hl₂
      rw [recLabels_subst] at hl₁ hl₂
      exact hd l hl₁ hl₂
theorem DShape.subst {s₁ s₂ : Sig} {D : Dec s₁} (σ : PathSubst s₁ s₂) (h : DShape D) :
    DShape (D.subst σ) := by
  match h with
  | .typ => exact .typ
  | .sngl => exact .sngl
  | .all => exact .all
  | .mu hT => exact .mu (hT.subst σ.lift)
end

mutual
/-- If a substitution instance of `T` has a shape and `T` is tight, then `T` has a shape.  The
instance alone does not give it: two different bounds can become equal (N5). -/
theorem Shape.of_subst_tight {s₁ s₂ : Sig} : ∀ (T : Ty s₁) (σ : PathSubst s₁ s₂),
    Shape (T.subst σ) → T.tight = true → Shape T
  | .rcd D, σ, h, ht => by
      cases h with
      | one hD => exact .one (DShape.of_subst_tight D σ hD ht)
  | .and T U, σ, h, ht => by
      simp only [Ty.tight, Bool.and_eq_true] at ht
      cases h with
      | and h₁ h₂ hd =>
          refine .and (Shape.of_subst_tight T σ h₁ ht.1) (Shape.of_subst_tight U σ h₂ ht.2) ?_
          intro l hl₁ hl₂
          exact hd l (by rw [recLabels_subst]; exact hl₁) (by rw [recLabels_subst]; exact hl₂)
  | .top, _, _, _ => .top
  | .bot, _, h, _ => by cases h
  | .sel _ _, _, h, _ => by cases h
  | .mu _, _, h, _ => by cases h
  | .all _ _, _, h, _ => by cases h
  | .sngl _, _, h, _ => by cases h
theorem DShape.of_subst_tight {s₁ s₂ : Sig} : ∀ (D : Dec s₁) (σ : PathSubst s₁ s₂),
    DShape (D.subst σ) → D.tight = true → DShape D
  | .typ A S U, σ, _, ht => by
      simp only [Dec.tight, decide_eq_true_eq] at ht
      subst ht
      exact .typ
  | .trm a X, σ, h, ht => by
      cases X with
      | sngl q => exact .sngl
      | all S T => exact .all
      | mu T =>
          cases h with
          | mu hT => exact .mu (Shape.of_subst_tight T σ.lift hT ht)
      | top => cases h
      | bot => cases h
      | rcd D => cases h
      | and T U => cases h
      | or T U => cases h
      | sel p A => cases h
end

mutual
/-- A typed definition has a declaration of a shape's form, with the definition's label. -/
theorem DTy.shape {s : Sig} {J : PRel s} {Γ : Ctx s} {r : Path s} {d : ADef s} {D : Dec s}
    (h : DTy J Γ r d D) : DShape D ∧ decLabel D = d.erase.label := by
  match h with
  | .typ => exact ⟨.typ, rfl⟩
  | .lam _ _ => exact ⟨.all, rfl⟩
  | .new (T := T) ht _ _ hds =>
      -- the opened body gives the shape of `T⟨r.b⟩`; tightness of `μ(w. T)` gives that of `T`
      have hS := (DsTy.shape hds).1
      exact ⟨.mu (Shape.of_subst_tight T _ hS ht), rfl⟩
  | .path _ _ => exact ⟨.sngl, rfl⟩
/-- A typed definition list has a record shape, whose labels are those of the definitions. -/
theorem DsTy.shape {s : Sig} {J : PRel s} {Γ : Ctx s} {r : Path s} {ds : ADefs s} {T : Ty s}
    (h : DsTy J Γ r ds T) :
    Shape T ∧ ∀ l, l ∈ recLabels T → ds.erase.get l ≠ none := by
  match h with
  | .nil => exact ⟨.top, fun l hmem => by simp [recLabels] at hmem⟩
  | .one hd =>
      obtain ⟨hD, hl⟩ := DTy.shape hd
      refine ⟨.one hD, ?_⟩
      intro l hmem
      simp only [recLabels, List.mem_singleton] at hmem
      subst hmem
      simp [ADefs.erase, Defs.get, hl]
  | .cons (ds := ds) (d := d) hds hd hn =>
      obtain ⟨hS, hlab⟩ := DsTy.shape hds
      obtain ⟨hD, hl⟩ := DTy.shape hd
      refine ⟨.and hS (.one hD) ?_, ?_⟩
      · intro l hl₁ hl₂
        simp only [recLabels, List.mem_singleton] at hl₂
        subst hl₂
        rw [hl] at hl₁
        exact hlab _ hl₁ hn
      · intro l hmem
        simp only [recLabels, List.mem_append, List.mem_singleton] at hmem
        simp only [ADefs.erase, Defs.get]
        by_cases hdl : d.erase.label = l
        · simp [hdl]
        · rcases hmem with hm | hm
          · simp only [hdl, if_false]
            exact hlab l hm
          · exact (hdl (hl ▸ hm.symm)).elim
end

/-- A typed value is at a location type: a lambda at a function type, a literal at `μ` of a
record shape.  So a context of the types of typed values satisfies `WF`. -/
theorem VTy.locTy {s : Sig} {J : PRel s} {Γ : Ctx s} {v : AVal s} {V : Ty s}
    (h : VTy J Γ v V) : LocTy V := by
  cases h with
  | lam _ => exact .all
  | new hds => exact .mu (DsTy.shape hds).1


end CoPDotEvalW

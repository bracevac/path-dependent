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
import Coercions.CoPDot.Core.Proof.CoPDotEval.Shape
import Coercions.CoPDot.Core.Proof.CoPDotEval.Lookup
import Coercions.CoPDot.Core.Proof.CoPDotStore.Binding
import Coercions.CoPDot.Core.Proof.CoPDotStore.Renaming
import Coercions.CoPDot.Core.Proof.CoPDotStore.Substitution
import Coercions.CoPDot.Core.Proof.CoPDotStore.Instantiate

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotStore/CtxRename.lean` of the frozen GDOT-80 package (sha256 `756f20f21e40bc733bf6af13c78315a667acf0b0d5d882d75c522ce8af213314`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotStore.CtxRename` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe4/CoPDotStore/CtxRename.lean` (sha256 `625f30de24a231a1180841fb337c423c7c31754d22a4c5044d7b5cb2506f88d0`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs Store)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW (Shape DShape LocHead LocTy WF SubInt Comp Loc LStep LSteps Joinable)

/-- A renaming that carries the lookup of `Γ₁` to that of `Γ₂`. -/
def RenCtx {s₁ s₂ : Sig} (ρ : Rename s₁ s₂) (Γ₁ : Ctx s₁) (Γ₂ : Ctx s₂) : Prop :=
  ∀ y : BVar s₁ .var, Γ₂.lookup (ρ.var y) = (Γ₁.lookup y).rename ρ


theorem RenCtx.succ {s : Sig} (Γ : Ctx s) (V : Ty s) : RenCtx Rename.succ Γ (Γ.cons V) :=
  fun _ => rfl


theorem _root_.CoPDotEvalW.SubInt.rename {s₁ s₂ : Sig} {C T : Ty s₁} (ρ : Rename s₁ s₂)
    (h : SubInt C T) : SubInt (C.rename ρ) (T.rename ρ) := by
  rw [← Ty.subst_ofRename, ← Ty.subst_ofRename]
  exact h.subst _


theorem _root_.CoPDotEvalW.LocHead.rename {s₁ s₂ : Sig} {D : Ty s₁} (h : LocHead D)
    (ρ : Rename s₁ s₂) : LocHead (D.rename ρ) := by
  cases h with
  | mu => simp only [Ty.rename]; exact .mu
  | all => simp only [Ty.rename]; exact .all


theorem _root_.CoPDotEvalW.LocTy.subst {s₁ s₂ : Sig} {D : Ty s₁} (h : LocTy D)
    (σ : PathSubst s₁ s₂) : LocTy (D.subst σ) := by
  cases h with
  | all => simp only [Ty.subst]; exact .all
  | mu hT => simp only [Ty.subst]; exact .mu (hT.subst _)


theorem _root_.CoPDotEvalW.LocTy.weaken {s : Sig} {D : Ty s} (h : LocTy D) :
    LocTy D.weaken := by
  show LocTy (D.rename Rename.succ)
  rw [← Ty.subst_ofRename]
  exact h.subst _


/-- A component of an opened record, renamed. -/
theorem comp_rename {s₁ s₂ : Sig} {b : Label} {D : Ty s₁} {T : Ty (s₁,x)} {l : Path s₁}
    (ρ : Rename s₁ s₂) (h : Comp (.trm b D) (T.substPath l)) :
    Comp (.trm b (D.rename ρ)) ((T.rename ρ.lift).substPath (l.rename ρ)) := by
  have h' := h.rename ρ
  rw [Ty.substPath_rename] at h'
  simp only [Ty.rename, Dec.rename] at h'
  exact h'


theorem _root_.CoPDotEvalW.Loc.rename {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {Γ₁ : Ctx s₁}
    {Γ₂ : Ctx s₂} (hρ : RenCtx ρ Γ₁ Γ₂) {l : Path s₁} {D : Ty s₁} (h : Loc Γ₁ l D) :
    Loc Γ₂ (l.rename ρ) (D.rename ρ) := by
  induction h with
  | var y =>
      rw [← hρ y]
      exact .var _
  | fld _ hc hh ih =>
      simp only [Ty.rename] at ih
      exact .fld ih (comp_rename ρ hc) (hh.rename ρ)


theorem _root_.CoPDotEvalW.LStep.rename {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {Γ₁ : Ctx s₁}
    {Γ₂ : Ctx s₂} (hρ : RenCtx ρ Γ₁ Γ₂) {p q : Path s₁} (h : LStep Γ₁ p q) :
    LStep Γ₂ (p.rename ρ) (q.rename ρ) := by
  induction h with
  | alias hl hc =>
      have hl' := hl.rename hρ
      simp only [Ty.rename] at hl'
      have hc' := comp_rename ρ hc
      simp only [Ty.rename] at hc'
      exact .alias hl' hc'
  | pre a _ ih => exact .pre a ih


theorem _root_.CoPDotEvalW.LSteps.rename {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {Γ₁ : Ctx s₁}
    {Γ₂ : Ctx s₂} (hρ : RenCtx ρ Γ₁ Γ₂) {p q : Path s₁} (h : LSteps Γ₁ p q) :
    LSteps Γ₂ (p.rename ρ) (q.rename ρ) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (hs.rename hρ) ih


/-- Joinable paths stay joinable under a renaming that respects context lookup. -/
theorem Joinable.rename {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {Γ₁ : Ctx s₁} {Γ₂ : Ctx s₂}
    (hρ : RenCtx ρ Γ₁ Γ₂) {p q : Path s₁} (h : Joinable Γ₁ p q) :
    Joinable Γ₂ (p.rename ρ) (q.rename ρ) := by
  obtain ⟨r, h₁, h₂⟩ := h
  exact ⟨r.rename ρ, h₁.rename hρ, h₂.rename hρ⟩


/-- An old location is a location of the extended context, at its weakened type. -/
theorem _root_.CoPDotEvalW.Loc.weaken {s : Sig} {Γ : Ctx s} (V : Ty s) {l : Path s} {D : Ty s}
    (h : Loc Γ l D) : Loc (Γ.cons V) l.weaken D.weaken :=
  h.rename (RenCtx.succ Γ V)


/-- Old joinable paths are joinable in the extended context. -/
theorem Joinable.weaken {s : Sig} {Γ : Ctx s} (V : Ty s) {p q : Path s} (h : Joinable Γ p q) :
    Joinable (Γ.cons V) p.weaken q.weaken :=
  Joinable.rename (RenCtx.succ Γ V) h


/-- The lifted joinability of the old context is included in the joinability of the extended
context.  This is clause (S2) of weakening past a store extension, and of allocation. -/
theorem Joinable.lift_le {s : Sig} (Γ : Ctx s) (V : Ty s) :
    ∀ p q, (Joinable Γ).lift p q → Joinable (Γ.cons V) p q := by
  intro p q h
  cases h with
  | refl => exact ⟨p, .refl p, .refl p⟩
  | weaken h => exact Joinable.weaken V h


end CoPDotStoreW

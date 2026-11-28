import CoPDotStore.Instantiate
import CoPDotEval.Lookup

/-!
# The context reading under renaming and weakening

**An excerpt** of the accepted `probes/mu-core/probe4/CoPDotStore/Store.lean`, lines 74 to 186
(its sections "The context reading under a renaming" and "Store extension"), with no change to the
copied lines.  The rest of that file is about stores of literals and is not part of this
checkpoint.  The excerpt is needed for the allocation of a sealed root (`SealPaths/Alloc.lean`):
weakening of locations, lookups and joinability, and `Joinable.lift_le`.
-/

namespace CoPDotStore

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval (Shape DShape LocHead LocTy WF SubInt Comp Loc LStep LSteps Joinable)

/-! ## The context reading under a renaming -/

/-- A renaming that carries the lookup of `Γ₁` to that of `Γ₂`. -/
def RenCtx {s₁ s₂ : Sig} (ρ : Rename s₁ s₂) (Γ₁ : Ctx s₁) (Γ₂ : Ctx s₂) : Prop :=
  ∀ y : BVar s₁ .var, Γ₂.lookup (ρ.var y) = (Γ₁.lookup y).rename ρ

theorem RenCtx.succ {s : Sig} (Γ : Ctx s) (V : Ty s) : RenCtx Rename.succ Γ (Γ.cons V) :=
  fun _ => rfl

theorem _root_.CoPDotEval.SubInt.rename {s₁ s₂ : Sig} {C T : Ty s₁} (ρ : Rename s₁ s₂)
    (h : SubInt C T) : SubInt (C.rename ρ) (T.rename ρ) := by
  rw [← Ty.subst_ofRename, ← Ty.subst_ofRename]
  exact h.subst _

theorem _root_.CoPDotEval.LocHead.rename {s₁ s₂ : Sig} {D : Ty s₁} (h : LocHead D)
    (ρ : Rename s₁ s₂) : LocHead (D.rename ρ) := by
  cases h with
  | mu => simp only [Ty.rename]; exact .mu
  | all => simp only [Ty.rename]; exact .all

theorem _root_.CoPDotEval.LocTy.subst {s₁ s₂ : Sig} {D : Ty s₁} (h : LocTy D)
    (σ : PathSubst s₁ s₂) : LocTy (D.subst σ) := by
  cases h with
  | all => simp only [Ty.subst]; exact .all
  | mu hT => simp only [Ty.subst]; exact .mu (hT.subst _)

theorem _root_.CoPDotEval.LocTy.weaken {s : Sig} {D : Ty s} (h : LocTy D) :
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

theorem _root_.CoPDotEval.Loc.rename {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {Γ₁ : Ctx s₁}
    {Γ₂ : Ctx s₂} (hρ : RenCtx ρ Γ₁ Γ₂) {l : Path s₁} {D : Ty s₁} (h : Loc Γ₁ l D) :
    Loc Γ₂ (l.rename ρ) (D.rename ρ) := by
  induction h with
  | var y =>
      rw [← hρ y]
      exact .var _
  | fld _ hc hh ih =>
      simp only [Ty.rename] at ih
      exact .fld ih (comp_rename ρ hc) (hh.rename ρ)

theorem _root_.CoPDotEval.LStep.rename {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {Γ₁ : Ctx s₁}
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

theorem _root_.CoPDotEval.LSteps.rename {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {Γ₁ : Ctx s₁}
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

/-! ## Store extension -/

/-- An old location is a location of the extended context, at its weakened type. -/
theorem _root_.CoPDotEval.Loc.weaken {s : Sig} {Γ : Ctx s} (V : Ty s) {l : Path s} {D : Ty s}
    (h : Loc Γ l D) : Loc (Γ.cons V) l.weaken D.weaken :=
  h.rename (RenCtx.succ Γ V)

/-- An old lookup step is a lookup step of the extended context. -/
theorem _root_.CoPDotEval.LStep.weaken {s : Sig} {Γ : Ctx s} (V : Ty s) {p q : Path s}
    (h : LStep Γ p q) : LStep (Γ.cons V) p.weaken q.weaken :=
  h.rename (RenCtx.succ Γ V)

theorem _root_.CoPDotEval.LSteps.weaken {s : Sig} {Γ : Ctx s} (V : Ty s) {p q : Path s}
    (h : LSteps Γ p q) : LSteps (Γ.cons V) p.weaken q.weaken :=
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

/-- The same inclusion below one further opaque binder. -/
theorem Joinable.lift_lift_le {s : Sig} (Γ : Ctx s) (V : Ty s) :
    ∀ p q, (Joinable Γ).lift.lift p q → (Joinable (Γ.cons V)).lift p q :=
  PRel.lift_mono (Joinable.lift_le Γ V)


end CoPDotStore

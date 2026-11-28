import OptW
import OptProofW.CoPDotProbe.Relation
import OptProofW.CoPDotProbe.Conversion
import OptProof.Coercions.PDot.Source.Repl
import OptProof.Coercions.PDot.Source.Typing
import OptProofW.CoPDotAnn.Evidence
import OptProofW.CoPDotAnn.Terms
import OptProofW.CoPDotAnn.Reskel
import OptProofW.CoPDotAnn.Occurs
import OptProofW.CoPDotAnn.Typing
import OptProofW.CoPDotAnn.Annotation
import OptProofW.CoPDotEval.Shape
import OptProofW.CoPDotEval.Lookup
import OptProofW.CoPDotEval.Resolution
import OptProofW.CoPDotEval.CoInv
import OptProofW.CoPDotEval.Seals
import OptProofW.CoPDotEval.Views
import OptProofW.CoPDotEval.Canon
import OptProofW.CoPDotEval.Eval
import OptProofW.CoPDotStore.Binding
import OptProofW.CoPDotStore.Renaming
import OptProofW.CoPDotStore.Substitution
import OptProofW.CoPDotStore.Instantiate
import OptProofW.CoPDotEval.Backed
import OptProofW.CoPDotEval.Safety
import OptProofW.CoPDotEval.Measure
import OptProofW.CoPDotEval.Local
import OptProofW.CoPDotEval.Normal
import OptProofW.CoPDotStore.Corollaries
import OptProofW.CoPDotStore.CtxRename
import OptProofW.SealPaths.Rank
import OptProofW.SealPaths.Alloc
import OptProofW.CoPDotStore.Store
import OptProofW.SealStore.Tables
import OptProofW.LocSeals.Finite
import OptProofW.LocSeals.Opening
import OptProofW.NestedStore.Meta
import OptProofW.NestedStore.Collect
import OptProofW.NestedStore.Subst
import OptProofW.SealStore.Static
import OptProofW.CoPDotStore.Open
import OptProofW.CoPDotStore.SourceLookup
import OptProofW.NestedStore.Store
import OptProofW.CoPDotMach.Raw
import OptProofW.CoPDotMach.Runtime
import OptProofW.CoPDotMach.Machine
import OptProofW.CoPDotMach.Erase
import OptProofW.CoPDotMach.Tools
import OptProofW.CoPDotMach.Admin
import OptProofW.CoPDotBridge.Lift
import OptProofW.SealSource.Rules
import OptProofW.SealSource.Plain
import OptProofW.SealSource.Coverage
import OptProofW.SealSource.Fresh
import OptProofW.SealSource.Elab
import OptProofW.OpenedPilot.Reskel
import OptProofW.OpenedFragment.Elab
import OptProofW.OpenedRec.Rules

/-! *Ported for GDOT-80-R2* from `OptProof/OpenedRec/Closure.lean` of the frozen GDOT-80 package (sha256 `fa49a06fc226772c7313f03c0e2bd511198575ea3662cde368006a0316f45768`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `OpenedRec.Closure` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/OpenedRec/Closure.lean` (sha256 `4390df2115caea2802f291be1f72282a7f44528b6d89da7e329298d5f03789e5`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace OpenedRecW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)

open CoPDotAnnW

open OpenedPilotW


mutual
/-- **A renaming keeps the absence of sealed literal terms.** -/
theorem noS_tm_rename : ∀ {s₁ s₂ : Sig} (t : ATm s₁) (ρ : Rename s₁ s₂),
    tmNoS t → tmNoS (t.rename ρ)
  | _, _, .path _ _, _, _ => trivial
  | _, _, .val v _, ρ, h => noS_val_rename v ρ h
  | _, _, .app _ _ _ _, _, _ => trivial
  | _, _, .lett t u, ρ, h => ⟨noS_tm_rename t ρ h.1, noS_tm_rename u ρ.lift h.2⟩
  | _, _, .cast t _, ρ, h => noS_tm_rename t ρ h
  | _, _, .valS _ _ _ _, _, h => h.elim
theorem noS_val_rename : ∀ {s₁ s₂ : Sig} (v : AVal s₁) (ρ : Rename s₁ s₂),
    valNoS v → valNoS (v.rename ρ)
  | _, _, .new _ ds, ρ, h => noS_defs_rename ds ρ.lift h
  | _, _, .lam _ t, ρ, h => noS_tm_rename t ρ.lift h
theorem noS_def_rename : ∀ {s₁ s₂ : Sig} (d : ADef s₁) (ρ : Rename s₁ s₂),
    defNoS d → defNoS (d.rename ρ)
  | _, _, .typ _ _, _, _ => trivial
  | _, _, .path _ _ _, _, _ => trivial
  | _, _, .lam _ _ t _, ρ, h => noS_tm_rename t ρ.lift h
  | _, _, .new _ _ ds _, ρ, h => noS_defs_rename ds ρ.lift h
theorem noS_defs_rename : ∀ {s₁ s₂ : Sig} (ds : ADefs s₁) (ρ : Rename s₁ s₂),
    defsNoS ds → defsNoS (ds.rename ρ)
  | _, _, .nil, _, _ => trivial
  | _, _, .cons ds d, ρ, h => ⟨noS_defs_rename ds ρ h.1, noS_def_rename d ρ h.2⟩
end

mutual
/-- **Re-skeletoning keeps the absence of sealed literal terms**, over every skeleton. -/
theorem noS_tm_reskel : ∀ {s₁ s₂ : Sig} (t : ATm s₂) (ρ : Rename s₂ s₁) (k : Tm s₁),
    tmNoS t → tmNoS (t.reskel ρ k)
  | _, _, .path _ _, _, k, _ => by
      cases k <;> exact trivial
  | _, _, .val v c, ρ, k, h => by
      cases k with
      | val v₀ => exact noS_val_reskel v ρ v₀ h
      | path _ => exact noS_tm_rename (.val v c) ρ h
      | app _ _ => exact noS_tm_rename (.val v c) ρ h
      | lett _ _ => exact noS_tm_rename (.val v c) ρ h
  | _, _, .app _ _ _ _, _, k, _ => by
      cases k <;> exact trivial
  | _, _, .lett t u, ρ, k, h => by
      cases k with
      | lett t₀ u₀ => exact ⟨noS_tm_reskel t ρ t₀ h.1, noS_tm_reskel u ρ.lift u₀ h.2⟩
      | path _ => exact noS_tm_rename (.lett t u) ρ h
      | val _ => exact noS_tm_rename (.lett t u) ρ h
      | app _ _ => exact noS_tm_rename (.lett t u) ρ h
  | _, _, .cast t _, ρ, k, h => noS_tm_reskel t ρ k h
  | _, _, .valS _ _ _ _, _, _, h => h.elim
theorem noS_val_reskel : ∀ {s₁ s₂ : Sig} (v : AVal s₂) (ρ : Rename s₂ s₁) (k : Val s₁),
    valNoS v → valNoS (v.reskel ρ k)
  | _, _, .new T ds, ρ, k, h => by
      cases k with
      | new T₀ ds₀ => exact noS_defs_reskel ds ρ.lift ds₀ h
      | lam _ _ => exact noS_val_rename (.new T ds) ρ h
  | _, _, .lam S t, ρ, k, h => by
      cases k with
      | lam S₀ t₀ => exact noS_tm_reskel t ρ.lift t₀ h
      | new _ _ => exact noS_val_rename (.lam S t) ρ h
theorem noS_def_reskel : ∀ {s₁ s₂ : Sig} (d : ADef s₂) (ρ : Rename s₂ s₁) (k : Def s₁),
    defNoS d → defNoS (d.reskel ρ k)
  | _, _, .typ _ _, _, k, _ => by
      cases k with
      | typ _ _ => exact trivial
      | trm _ _ => exact trivial
  | _, _, .path _ _ _, _, k, _ => by
      cases k with
      | typ _ _ => exact trivial
      | trm _ r =>
          cases r with
          | defp _ => exact trivial
          | defv _ => exact trivial
  | _, _, .lam a S t c, ρ, k, h => by
      cases k with
      | typ _ _ => exact noS_def_rename (.lam a S t c) ρ h
      | trm _ r =>
          cases r with
          | defp _ => exact noS_def_rename (.lam a S t c) ρ h
          | defv v₀ =>
              cases v₀ with
              | lam S₀ t₀ => exact noS_tm_reskel t ρ.lift t₀ h
              | new _ _ => exact noS_def_rename (.lam a S t c) ρ h
  | _, _, .new a T ds P, ρ, k, h => by
      cases k with
      | typ _ _ => exact noS_def_rename (.new a T ds P) ρ h
      | trm _ r =>
          cases r with
          | defp _ => exact noS_def_rename (.new a T ds P) ρ h
          | defv v₀ =>
              cases v₀ with
              | new T₀ ds₀ => exact noS_defs_reskel ds ρ.lift ds₀ h
              | lam _ _ => exact noS_def_rename (.new a T ds P) ρ h
theorem noS_defs_reskel : ∀ {s₁ s₂ : Sig} (ds : ADefs s₂) (ρ : Rename s₂ s₁) (k : Defs s₁),
    defsNoS ds → defsNoS (ds.reskel ρ k)
  | _, _, .nil, _, _, _ => by
      simp only [ADefs.reskel]
      exact trivial
  | _, _, .cons ds d, ρ, k, h => by
      cases k with
      | cons ds₀ d₀ => exact ⟨noS_defs_reskel ds ρ ds₀ h.1, noS_def_reskel d ρ d₀ h.2⟩
      | nil => exact noS_defs_rename (.cons ds d) ρ h
end

/-- **The stored body of a literal**: rebuilt from an annotation with no sealed literal term, it
has none. -/
theorem noS_reskelSelf {s : Sig} (k : Defs (s,x)) (D : ADefs s) (h : defsNoS D) :
    defsNoS (ADefs.reskelSelf k D) :=
  noS_defs_reskel D Rename.succ k h


end OpenedRecW

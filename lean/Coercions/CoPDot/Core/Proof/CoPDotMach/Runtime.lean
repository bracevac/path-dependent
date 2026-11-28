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
import Coercions.CoPDot.Core.Proof.CoPDotEval.Resolution
import Coercions.CoPDot.Core.Proof.CoPDotEval.CoInv
import Coercions.CoPDot.Core.Proof.CoPDotEval.Seals
import Coercions.CoPDot.Core.Proof.CoPDotEval.Views
import Coercions.CoPDot.Core.Proof.CoPDotEval.Canon
import Coercions.CoPDot.Core.Proof.CoPDotEval.Eval
import Coercions.CoPDot.Core.Proof.CoPDotStore.Binding
import Coercions.CoPDot.Core.Proof.CoPDotStore.Renaming
import Coercions.CoPDot.Core.Proof.CoPDotStore.Substitution
import Coercions.CoPDot.Core.Proof.CoPDotStore.Instantiate
import Coercions.CoPDot.Core.Proof.CoPDotEval.Backed
import Coercions.CoPDot.Core.Proof.CoPDotEval.Safety
import Coercions.CoPDot.Core.Proof.CoPDotEval.Measure
import Coercions.CoPDot.Core.Proof.CoPDotEval.Local
import Coercions.CoPDot.Core.Proof.CoPDotEval.Normal
import Coercions.CoPDot.Core.Proof.CoPDotStore.Corollaries
import Coercions.CoPDot.Core.Proof.CoPDotStore.CtxRename
import Coercions.CoPDot.Core.Proof.SealPaths.Rank
import Coercions.CoPDot.Core.Proof.SealPaths.Alloc
import Coercions.CoPDot.Core.Proof.CoPDotStore.Store
import Coercions.CoPDot.Core.Proof.SealStore.Tables
import Coercions.CoPDot.Core.Proof.LocSeals.Finite
import Coercions.CoPDot.Core.Proof.LocSeals.Opening
import Coercions.CoPDot.Core.Proof.NestedStore.Meta
import Coercions.CoPDot.Core.Proof.NestedStore.Collect
import Coercions.CoPDot.Core.Proof.NestedStore.Subst
import Coercions.CoPDot.Core.Proof.SealStore.Static
import Coercions.CoPDot.Core.Proof.CoPDotStore.Open
import Coercions.CoPDot.Core.Proof.CoPDotStore.SourceLookup
import Coercions.CoPDot.Core.Proof.NestedStore.Store

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotMach/Runtime.lean` of the frozen GDOT-80 package (sha256 `b02b200090448ea2fc3ab1955ac3ea0ab5c147ddc1a6cdcc4b51049f3447713d`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotMach.Runtime` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe5/CoPDotMach/Runtime.lean` (sha256 `a0d0606461358266e50db00364e09ff764f5c7cf943e292d238fad2e821d8264`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotMachW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Lookups)

open CoPDotAnnW

open CoPDotEvalW

open CoPDotStoreW (AStore StoreTy lsteps_iff_src loc_iff_src)

open SealStoreW

open NestedStoreW


/-- **Agreement of the lookup facts.**  Over a typed store they are those of its context. -/
theorem _root_.CoPDotEvalW.Lk.ofStore_eq {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) :
    Lk.ofStore σ = Lk.ofCtx Γ := by
  have h₁ : (Lk.ofStore σ).steps = (Lk.ofCtx Γ).steps := by
    funext p q
    exact propext (lsteps_iff_src hσ).symm
  have h₂ : (Lk.ofStore σ).loc = (Lk.ofCtx Γ).loc := by
    funext l
    exact propext (loc_iff_src hσ).symm
  show Lk.mk (Lk.ofStore σ).steps (Lk.ofStore σ).loc = Lk.mk (Lk.ofCtx Γ).steps (Lk.ofCtx Γ).loc
  rw [h₁, h₂]


/-- **The runtime step is the step of the evidence layer**, at the context the store is typed
at and at the table read from the store. -/
theorem SStep.iff_step {σ : NStore s} {Γ : Ctx s} (hσ : NStoreTy σ Γ) {e e' : St s} :
    SStep σ e e' ↔ Step Γ σ.seals e e' := by
  show StepK (Lk.ofStore σ.plain) σ.seals e e' ↔ StepK (Lk.ofCtx Γ) σ.seals e e'
  rw [Lk.ofStore_eq hσ.plain]


end CoPDotMachW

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

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotMach/Tools.lean` of the frozen GDOT-80 package (sha256 `0836f897b0b39311fd788c3d5c33a781b66d3451e6de3907fb996998603c7e8e`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotMach.Tools` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe5/CoPDotMach/Tools.lean` (sha256 `45fe5d75e831b3610d2822a421f6ead67b21098166e658d7aa78236ab1a20dd8`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotMachW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Store Lookups Conf Red Reds)

open CoPDotAnnW

open CoPDotEvalW

open CoPDotStoreW (AStore StoreTy LitAt LamAt)

open SealStoreW

open NestedStoreW


/-- Zero or more administrative steps.  (In the accepted development this definition is in the
administrative-termination module, which is not ported.) -/
inductive ASteps {s : Sig} : Cfg s → Cfg s → Prop where
  | refl {c : Cfg s} : ASteps c c
  | step {c c' c'' : Cfg s} : AStep c c' → ASteps c' c'' → ASteps c c''


end CoPDotMachW

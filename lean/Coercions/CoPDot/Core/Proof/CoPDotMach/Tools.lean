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
import Coercions.CoPDot.Core.Proof.CoPDotMach.Raw
import Coercions.CoPDot.Core.Proof.CoPDotMach.Runtime
import Coercions.CoPDot.Core.Proof.CoPDotMach.Machine
import Coercions.CoPDot.Core.Proof.CoPDotMach.Erase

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

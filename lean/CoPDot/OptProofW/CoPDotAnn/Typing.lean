import OptW
import OptProofW.CoPDotProbe.Relation
import OptProofW.CoPDotProbe.Conversion
import OptProof.Coercions.PDot.Source.Repl
import OptProof.Coercions.PDot.Source.Typing
import OptProofW.CoPDotAnn.Evidence
import OptProofW.CoPDotAnn.Terms
import OptProofW.CoPDotAnn.Reskel
import OptProofW.CoPDotAnn.Occurs

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotAnn/Typing.lean` of the frozen GDOT-80 package (sha256 `6df9f76fe8e1f264bd8c777bae1f91f9a8e2413dd06c45821ddce438df167177`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotAnn.Typing` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe2/CoPDotAnn/Typing.lean` (sha256 `b49aa63baefeb7db9155a10259479a83df43e013c762815378b6d0cc71bf1b44`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotAnnW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)

open CoPDotProbeW (PRel Conv)

end CoPDotAnnW


namespace NestedStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW (ASeal ADef ADefs PEv Co CTy)

open CoPDotStoreW (ADefs.get?)

end NestedStoreW


namespace CoPDotAnnW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)

open CoPDotProbeW (PRel Conv)

end CoPDotAnnW

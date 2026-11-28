import Coercions.CoPDot.Core.Rules
import Coercions.CoPDot.PDot.ReplU
import Coercions.CoPDot.PDot.TypingU

/-! *Ported for GDOT-80-R2* from `OptProof/SealSource/Rules.lean` of the frozen GDOT-80 package (sha256 `63c3f97b1a4c79fd590197f429887d481320eccba2ca34f32c92daa19b605d37`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `SealSource.Rules` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/SealSource/Rules.lean` (sha256 `aa2907922ac02d521d7ee29848aef32fe8c0ecb3ba113f14de7983050de30ed1`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace SealSourceW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl)

end SealSourceW

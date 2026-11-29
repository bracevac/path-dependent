import Coercions.FC.Captures.Base.DotMNF
import Coercions.FC.Captures.Base.FCdot
import Coercions.FC.Captures.Base.DotToFCdot
import Coercions.FC.Captures.Base.Runtime

/-!
This extension adds capture checking the DOT way on top of the vanilla
development (`Coercions.FC.DotMNF`, `Coercions.FC.FCdot`, `Coercions.FC.DotToFCdot`,
`Coercions.FC.Runtime`, at the commit recorded in `BASE`). Capture checking
tracks, for each type, the set of variables a value of that type may capture,
and checks that this set is respected throughout typing and evaluation.
-/

import Coercions.FC.Captures.Classifiers.Cls
import Coercions.FC.Captures.Classifiers.DotMNF
import Coercions.FC.Captures.Classifiers.FCdot
import Coercions.FC.Captures.Classifiers.DotToFCdot
import Coercions.FC.Captures.Classifiers.Runtime

/-!
Capability classifiers for DOT.  This copies the base translation
(`Coercions.FC.DotMNF`, `Coercions.FC.FCdot`, `Coercions.FC.DotToFCdot`,
`Coercions.FC.Runtime`) at the commit recorded in `BASE`, and extends it with a
sort of classifiers that track which capabilities a term may use.
-/

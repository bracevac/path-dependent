import Coercions.Captures.Classifiers.Cls
import Coercions.Captures.Classifiers.DotMNF
import Coercions.Captures.Classifiers.FCdot
import Coercions.Captures.Classifiers.DotToFCdot
import Coercions.Captures.Classifiers.Runtime

/-!
Capability classifiers for DOT.  This copies the base translation
(`Coercions.FC.DotMNF`, `Coercions.FC.FCdot`, `Coercions.FC.DotToFCdot`,
`Coercions.FC.Runtime`) at the commit recorded in `BASE`, and extends it with a
sort of classifiers that track which capabilities a term may use.
-/

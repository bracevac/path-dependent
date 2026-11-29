import Coercions.Direct.CoDot.Core
import Coercions.Direct.CoDot.Subst
import Coercions.Direct.CoDot.Eval
import Coercions.Direct.CoDot.Elimination
import Coercions.Direct.CoDot.Term
import Coercions.Direct.CoDot.Machine
import Coercions.Direct.CoDot.Admin
import Coercions.Direct.CoDot.Elab
import Coercions.Direct.CoDot.Bridge
import Coercions.Direct.CoDot.WadlerFest
import Coercions.Direct.CoDot.Examples

/-!
# CoDot

The root of the `CoDot` library: DOT in monadic normal form with explicit
coercions and a direct safety proof (`Core` to `Machine`), and its
correspondence with DOT-MNF and the WadlerFest presentations (`Admin`,
`Elab`, `Bridge`, `WadlerFest`, `Examples`). `README.md` in `CoDot/` is the
introduction.

The axiom audit, `CoDot/Axioms.lean`, is not imported here.
-/

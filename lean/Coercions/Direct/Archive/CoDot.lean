import Coercions.Direct.Archive.CoDot.Core
import Coercions.Direct.Archive.CoDot.Subst
import Coercions.Direct.Archive.CoDot.Eval
import Coercions.Direct.Archive.CoDot.Elimination
import Coercions.Direct.Archive.CoDot.Term
import Coercions.Direct.Archive.CoDot.Machine
import Coercions.Direct.Archive.CoDot.Admin
import Coercions.Direct.Archive.CoDot.Elab
import Coercions.Direct.Archive.CoDot.Bridge
import Coercions.Direct.Archive.CoDot.WadlerFest
import Coercions.Direct.Archive.CoDot.Examples

/-!
# CoDot

The root of the `CoDot` library: DOT in monadic normal form with explicit
coercions and a direct safety proof (`Core` to `Machine`), and its
correspondence with DOT-MNF and the WadlerFest presentations (`Admin`,
`Elab`, `Bridge`, `WadlerFest`, `Examples`). `README.md` in `CoDot/` is the
introduction.

The axiom audit, `CoDot/Axioms.lean`, is not imported here.
-/

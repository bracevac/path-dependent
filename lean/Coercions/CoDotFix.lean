import Coercions.CoDotFix.Core
import Coercions.CoDotFix.Subst
import Coercions.CoDotFix.Eval
import Coercions.CoDotFix.Elimination
import Coercions.CoDotFix.Term
import Coercions.CoDotFix.Machine
import Coercions.CoDotFix.Admin
import Coercions.CoDotFix.Elab
import Coercions.CoDotFix.Bridge
import Coercions.CoDotFix.WadlerFest
import Coercions.CoDotFix.SourceFix
import Coercions.CoDotFix.Examples

/-!
# CoDot-Fix (Tier 1)

`CoDot` extended with productive recursive coercions (`Co.fix`) and bare-vs-coerced
variables (`Ctx.bare`) + self-bound value packaging (`Tm.val v c`).

- Direct constructive coercion termination (`Step.wf`) and administrative machine
  termination (`AStep.wf`) via `(Elim, Unf, Pend)` — strictly `[propext, Quot.sound]`.
- Unchanged `CoDot` views, canonical forms, and machine safety (`CoDotFix.safety`).
- Source elaboration for both plain `DotMNF` and later-free cyclic `SubFix` (`Elab`),
  plus constructive `Bridge` and `WadlerFest` safety without `Classical.choice`.

The axiom audit, `CoDotFix/Axioms.lean`, is not imported here.
-/

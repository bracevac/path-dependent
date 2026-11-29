import Coercions.FC.Captures.CC.Frontend.Surface
import Coercions.FC.Captures.CC.Frontend.Notation
import Coercions.FC.Captures.CC.Frontend.Ann
import Coercions.FC.Captures.CC.Frontend.Resolve
import Coercions.FC.Captures.CC.Frontend.Decide
import Coercions.FC.Captures.CC.Frontend.Search
import Coercions.FC.Captures.CC.Frontend.Look
import Coercions.FC.Captures.CC.Frontend.Sub
import Coercions.FC.Captures.CC.Frontend.Alg
import Coercions.FC.Captures.CC.Frontend.Avoid
import Coercions.FC.Captures.CC.Frontend.Adapt
import Coercions.FC.Captures.CC.Frontend.Typer
import Coercions.FC.Captures.CC.Frontend.Elab
import Coercions.FC.Captures.CC.Frontend.Step
import Coercions.FC.Captures.CC.Frontend.StepFC
import Coercions.FC.Captures.CC.Frontend.Pipeline
import Coercions.FC.Captures.CC.Frontend.Pretty
import Coercions.FC.Captures.CC.Frontend.Examples

/-!
# The front end of `CapturesCC`

The root of the `CapturesCCFrontend` library.  It lets one write, type and run
programs of the `CapturesCC` version, which checks captures the way the Scala 3
compiler does, without assembling derivations by hand.  A program in the
version's notation is resolved, typed by a typer that returns the version's
derivation, translated, checked and run.  The typer follows the compiler's
algorithm on one tank of fuel.  The source is DOT-MNF with scopes and levels,
translated to FCdot.

The elaborator (`Elab.lean`) fills the annotations a program leaves out and
types the result with the typer.  It rejects a program with a `Reason`, the
type that `Coercions.FC.Frontend.Reason` shares among the front ends, at the
labels of this version and with the typer's own reasons.  `formSelfF` forms
the self shape of a literal that has none from its definitions, in rounds, as
the completers of `Namer` type the members of a class.  The literal is then
filled at the formed shape and typed by the typer, so its derivation is the
version's object rule.  `compile` (`Pipeline.lean`) runs the elaborator and
returns the fill, the program with its empty slots filled, with the typer's
derivation.  `compileE` returns the reason a program is rejected as well, and
`Pretty.lean` prints partial terms and reasons.  `Examples.lean` takes every
program through the front end, written and with its annotations erased.  At
the direct sites an erased program compiles as its written form does, from
some fuel on (`compile_complete_canonAt`).

The library imports the version and changes nothing in it.  It is not a
default target.
-/

/-! Every definition of the front end is structural, so the kernel reduces it. -/
#assert_no_wf CapturesCCFrontend

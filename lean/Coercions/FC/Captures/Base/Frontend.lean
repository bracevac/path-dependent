import Coercions.FC.Captures.Base.Frontend.Surface
import Coercions.FC.Captures.Base.Frontend.Notation
import Coercions.FC.Captures.Base.Frontend.Ann
import Coercions.FC.Captures.Base.Frontend.Resolve
import Coercions.FC.Captures.Base.Frontend.Decide
import Coercions.FC.Captures.Base.Frontend.Search
import Coercions.FC.Captures.Base.Frontend.Look
import Coercions.FC.Captures.Base.Frontend.Sub
import Coercions.FC.Captures.Base.Frontend.Alg
import Coercions.FC.Captures.Base.Frontend.Avoid
import Coercions.FC.Captures.Base.Frontend.Adapt
import Coercions.FC.Captures.Base.Frontend.Typer
import Coercions.FC.Captures.Base.Frontend.Elab
import Coercions.FC.Captures.Base.Frontend.Step
import Coercions.FC.Captures.Base.Frontend.StepFC
import Coercions.FC.Captures.Base.Frontend.Pipeline
import Coercions.FC.Captures.Base.Frontend.Pretty
import Coercions.FC.Captures.Base.Frontend.Examples

/-!
# The front end of `Captures`

The root of the `CapturesFrontend` library.  A program in the version's
notation (DOT-MNF with capture sets) is resolved, typed by a typer that
returns the version's derivation, translated to FCdot, checked and run.  The
typer follows the compiler's subtyping and subcapturing (`TypeComparer`),
member lookup (`Types.findMember`) and avoidance (`TypeOps.avoid`), on one fuel
tank.

The elaborator (`Elab.lean`) fills the annotations a program leaves out and
types the result with the typer.  It rejects a program with a `Reason`, the
type that `Coercions.FC.Frontend.Reason` shares among the front ends, at the
labels of this version.  `formSelfF` forms the self shape of a literal that
has none from its definitions, in rounds, as the completers of `Namer` type the
members of a class.  The literal filled at that shape goes to the typer.
`compile` (`Pipeline.lean`) runs the elaborator and returns the fill, the
program with its empty slots filled, with the typer's derivation.
`compileE` returns the reason a program is rejected as well, and
`Pretty.lean` prints partial terms and reasons.  `Examples.lean` takes every
program through the front end, written and with its annotations erased.
`compile_complete_canonAt` says that a program whose erased annotations sit
where the elaborator runs the typer's own clause compiles as the written
program does, from some fuel on.

The library imports the version and changes nothing in it.  It is not a
default target.
-/

/-! Every definition of the front end is structural, so the kernel can reduce it. -/
#assert_no_wf CapturesFrontend

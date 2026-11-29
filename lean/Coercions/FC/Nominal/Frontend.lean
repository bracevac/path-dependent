import Coercions.FC.Nominal.Frontend.Surface
import Coercions.FC.Nominal.Frontend.Notation
import Coercions.FC.Nominal.Frontend.Ann
import Coercions.FC.Nominal.Frontend.Resolve
import Coercions.FC.Nominal.Frontend.Sources
import Coercions.FC.Nominal.Frontend.Decide
import Coercions.FC.Nominal.Frontend.Look
import Coercions.FC.Nominal.Frontend.Sub
import Coercions.FC.Nominal.Frontend.Judgment
import Coercions.FC.Nominal.Frontend.Avoid
import Coercions.FC.Nominal.Frontend.Typer
import Coercions.FC.Nominal.Frontend.Elab
import Coercions.FC.Nominal.Frontend.Pipeline
import Coercions.FC.Nominal.Frontend.Pretty
import Coercions.FC.Nominal.Frontend.Examples

/-!
# The pDOT front end

The library `NominalFrontend` reads programs of pDOT written by hand and turns them
into the terms of `Nominal.Source`.  It is plan XI (`plan-11-pdot-frontends.md`).

`Surface.lean` holds the surface tree, the label tables and the four side
conditions `Scoped`, `LabelsIn`, `FieldsOk` and `PathOperands`.
`Notation.lean` holds the notation `pdcTy%`, `pdc%` and `pdcDefs%`.
`Ann.lean` holds the annotated terms `ATm` and the partial terms `PTm`.
`Resolve.lean` holds resolution, from the surface tree to the partial terms,
with its totality and the no insertion property.  `Sources.lean` holds the
programs of `Nominal.Source` written in the notation, each with its label table
and the theorem that it resolves to its hand term.

Every recursive definition of the library is structural.  The last line fails
the build when one of them is compiled by well-founded recursion.
-/

#assert_no_wf NominalFrontend

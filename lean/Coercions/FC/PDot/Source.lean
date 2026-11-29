import Coercions.FC.PDot.Source.Syntax
import Coercions.FC.PDot.Source.Binding
import Coercions.FC.PDot.Source.Repl
import Coercions.FC.PDot.Source.Typing
import Coercions.FC.PDot.Source.Derived
import Coercions.FC.PDot.Source.Lookup
import Coercions.FC.PDot.Source.Reduction
import Coercions.FC.PDot.Source.Model
import Coercions.FC.PDot.Source.Examples
import Coercions.FC.PDot.Source.Programs
import Coercions.FC.PDot.Source.Erasure

/-!
Import root for the source of PDot: pDOT transcribed from `Definitions.v`, `Lookup.v` and
`Reduction.v` of its Coq formalization.  `Model` and `Examples` add path models of a fixed context
and the small and negative examples.  `Programs` types the programs E1 to E8, three of them the
example lemmas of the Coq files.
-/

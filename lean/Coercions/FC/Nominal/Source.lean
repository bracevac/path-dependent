import Coercions.FC.Nominal.Source.Syntax
import Coercions.FC.Nominal.Source.Binding
import Coercions.FC.Nominal.Source.Repl
import Coercions.FC.Nominal.Source.Typing
import Coercions.FC.Nominal.Source.Derived
import Coercions.FC.Nominal.Source.Lookup
import Coercions.FC.Nominal.Source.Reduction
import Coercions.FC.Nominal.Source.Model
import Coercions.FC.Nominal.Source.Examples
import Coercions.FC.Nominal.Source.Programs
import Coercions.FC.Nominal.Source.Erasure
import Coercions.FC.Nominal.Source.Nominal

/-!
Import root for the source of PDot: pDOT transcribed from `Definitions.v`, `Lookup.v` and
`Reduction.v` of its Coq formalization.  `Model` and `Examples` add path models of a fixed context
and the small and negative examples.  `Programs` types the programs E1 to E8, three of them the
example lemmas of the Coq files.  `Nominal` (plan XII) adds the nominal vocabulary of the source
and its three theorems, `Factor.sub`, `Ty.Structural.not_factor` and `class_order`.
-/

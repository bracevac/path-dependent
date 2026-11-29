import Coercions.FC.Nominal.FCn.Syntax
import Coercions.FC.Nominal.FCn.RenameLemmas
import Coercions.FC.Nominal.FCn.Context
import Coercions.FC.Nominal.FCn.Typing
import Coercions.FC.Nominal.FCn.Store
import Coercions.FC.Nominal.FCn.Machine
import Coercions.FC.Nominal.FCn.Model
import Coercions.FC.Nominal.FCn.TypingRename
import Coercions.FC.Nominal.FCn.TypingSubst
import Coercions.FC.Nominal.FCn.Transparency
import Coercions.FC.Nominal.FCn.Examples
import Coercions.FC.Nominal.FCn.Erasure
import Coercions.FC.Nominal.FCn.Checker
import Coercions.FC.Nominal.FCn.CheckerCompleteness
import Coercions.FC.Nominal.FCn.Canon
import Coercions.FC.Nominal.FCn.Resolution
import Coercions.FC.Nominal.FCn.CanonExamples
import Coercions.FC.Nominal.FCn.Normalizer
import Coercions.FC.Nominal.FCn.FormTyping
import Coercions.FC.Nominal.FCn.FormAlgebra
import Coercions.FC.Nominal.FCn.CanonicalForms
import Coercions.FC.Nominal.FCn.LookupSafety
import Coercions.FC.Nominal.FCn.Consistency
import Coercions.FC.Nominal.FCn.CanonicalExamples
import Coercions.FC.Nominal.FCn.Preservation
import Coercions.FC.Nominal.FCn.Progress
import Coercions.FC.Nominal.FCn.ErasureMetatheory

/-!
Import root for the target of the Nominal tree: FCn, plan X's FCp (Part T) with plan XII's class
entry and seal, in `Nominal/FCn/`.  FCn keeps FCdot's discipline.  Every inclusion is an explicit
cast, evidence is a proof term whose endpoints typing assigns, object types are telescopes of
propositions over a self, and template morphisms prove one telescope from another.  A term is a
path with its typing evidence, and the machine is pDOT's.

The parts, in the order they land.  `Syntax` holds the families of T.1, renaming, path substitution
and evidence substitution, and the functions of T.2 that live in the syntax.  `RenameLemmas` holds
the composition laws of the three for every family.  `Context` holds contexts and the reading of
blocks.  `Typing` holds the typing rules of T.3 with their inversions.  `Store` holds store typing
and the shape of a typed store.  `Machine` holds continuation and state typing and the machine of
T.4, with the application view as a parameter.  `Model` holds the path models of a fixed context.
`TypingRename` holds the renaming of every judgment and the typing of a store's values.
`TypingSubst` holds the substitution of variables by path evidence in every judgment but store
typing, with its one-binder case.  `Transparency` holds the refinement of a context and the
monotonicity of every judgment.  `Examples` holds the negative examples N1 to N3, the binder
example and the adjusted let body.  `Erasure` holds the erasure into the runtime `PDot.Runtime`, the
simulation `erase_step` under a sound application view, and the shuffle steps that keep the
erasure.  `Checker` holds the checker of T.8, structural and sound, and `CheckerCompleteness` holds
its completeness with `checkTm_iff`.  `Examples` decides the binder example and the twins of N2 and
N3 with it.
-/

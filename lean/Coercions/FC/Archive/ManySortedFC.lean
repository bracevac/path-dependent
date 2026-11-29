import Coercions.FC.Archive.ManySortedFC.Classifier
import Coercions.FC.Archive.ManySortedFC.StaticDomain
import Coercions.FC.Archive.ManySortedFC.StaticDomainClassifier
import Coercions.FC.Archive.ManySortedFC.Scope
import Coercions.FC.Archive.ManySortedFC.Syntax
import Coercions.FC.Archive.ManySortedFC.Context
import Coercions.FC.Archive.ManySortedFC.Substitution
import Coercions.FC.Archive.ManySortedFC.Recursion
import Coercions.FC.Archive.ManySortedFC.Intervals
import Coercions.FC.Archive.ManySortedFC.IntervalElaboration
import Coercions.FC.Archive.ManySortedFC.Evidence
import Coercions.FC.Archive.ManySortedFC.EvidenceChecker
import Coercions.FC.Archive.ManySortedFC.EvidenceCheckerCompleteness
import Coercions.FC.Archive.ManySortedFC.EvidenceNormalization
import Coercions.FC.Archive.ManySortedFC.TheoryModel
import Coercions.FC.Archive.ManySortedFC.ModalContext
import Coercions.FC.Archive.ManySortedFC.TheoryModelChecker
import Coercions.FC.Archive.ManySortedFC.TheoryMorphism
import Coercions.FC.Archive.ManySortedFC.TheoryMorphismChecker
import Coercions.FC.Archive.ManySortedFC.TheoryMap
import Coercions.FC.Archive.ManySortedFC.TheoryMapChecker
import Coercions.FC.Archive.ManySortedFC.TheoryMapCheckerCompleteness
import Coercions.FC.Archive.ManySortedFC.TheoryMapComposition
import Coercions.FC.Archive.ManySortedFC.TheoryMapMetatheory
import Coercions.FC.Archive.ManySortedFC.ModalTheoryMap
import Coercions.FC.Archive.ManySortedFC.Adapter
import Coercions.FC.Archive.ManySortedFC.Term
import Coercions.FC.Archive.ManySortedFC.StaticInstantiation
import Coercions.FC.Archive.ManySortedFC.TermTyping
import Coercions.FC.Archive.ManySortedFC.TermChecker
import Coercions.FC.Archive.ManySortedFC.TermCheckerCompleteness
import Coercions.FC.Archive.ManySortedFC.Runtime
import Coercions.FC.Archive.ManySortedFC.TermProjection
import Coercions.FC.Archive.ManySortedFC.Erasure
import Coercions.FC.Archive.ManySortedFC.Consistency
import Coercions.FC.Archive.ManySortedFC.SeparationConsistency
import Coercions.FC.Archive.ManySortedFC.ModalConfinement
import Coercions.FC.Archive.ManySortedFC.DisjointCaptureTheory
import Coercions.FC.Archive.ManySortedFC.StaticExamples
import Coercions.FC.Archive.ManySortedFC.RecursiveExamples
import Coercions.FC.Archive.ManySortedFC.SeparationExamples
import Coercions.FC.Archive.ManySortedFC.ModelConsistency
import Coercions.FC.Archive.ManySortedFC.TermExamples
import Coercions.FC.Archive.ManySortedFC.ModalExamples
import Coercions.FC.Archive.ManySortedFC.DisjointCaptureTheoryExamples
import Coercions.FC.Archive.ManySortedFC.ClassifierProjectionExamples
import Coercions.FC.Archive.ManySortedFC.StaticDomainExamples
import Coercions.FC.Archive.ManySortedFC.EvidenceNormalizationExamples

/-!
Import root for the static layer of the many-sorted FC target: two-sorted
(type and capture) syntax, constraint telescopes, checked evidence with a
sound and complete checker, structural adapters, term typing with a checker,
theory models and maps, the closed and separation consistency models, and the
ground classifier kind algebra.  The operational semantics, erasure dynamics,
and modal preservation layer were removed in the September 2026 cut; a typed
dynamics with full static substitution is future work.
-/

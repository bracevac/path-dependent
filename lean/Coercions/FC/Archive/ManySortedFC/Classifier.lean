import Coercions.FC.Archive.ManySortedFC.Classifier.Core
import Coercions.FC.Archive.ManySortedFC.Classifier.Kind
import Coercions.FC.Archive.ManySortedFC.Classifier.Intersection
import Coercions.FC.Archive.ManySortedFC.Classifier.Subtract
import Coercions.FC.Archive.ManySortedFC.Classifier.Semantics
import Coercions.FC.Archive.ManySortedFC.Classifier.Subkind
import Coercions.FC.Archive.ManySortedFC.Classifier.Disjoint
import Coercions.FC.Archive.ManySortedFC.Classifier.Basic

/-!
# Closed classifier-kind algebra

An isolated, executable algebra of concrete classifier paths and ground
`only`/`except` kinds.  The development proves exact membership semantics for
intersection and subtraction, executable subkinding and disjointness, and the
small extensional law package needed by classifier projection.
-/

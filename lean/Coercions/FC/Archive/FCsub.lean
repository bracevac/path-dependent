import Coercions.FC.Archive.FCsub.Scope
import Coercions.FC.Archive.FCsub.Syntax
import Coercions.FC.Archive.FCsub.Telescope
import Coercions.FC.Archive.FCsub.Recursion
import Coercions.FC.Archive.FCsub.Context
import Coercions.FC.Archive.FCsub.Typing
import Coercions.FC.Archive.FCsub.Checker
import Coercions.FC.Archive.FCsub.CheckerCompleteness
import Coercions.FC.Archive.FCsub.Normalization
import Coercions.FC.Archive.FCsub.Structural
import Coercions.FC.Archive.FCsub.Substitution
import Coercions.FC.Archive.FCsub.SubstitutionMetatheory
import Coercions.FC.Archive.FCsub.TelescopeMetatheory
import Coercions.FC.Archive.FCsub.Dynamics
import Coercions.FC.Archive.FCsub.Preservation
import Coercions.FC.Archive.FCsub.Progress
import Coercions.FC.Archive.FCsub.Runtime
import Coercions.FC.Archive.FCsub.RuntimeSubstitution
import Coercions.FC.Archive.FCsub.RuntimeMetatheory
import Coercions.FC.Archive.FCsub.Erasure
import Coercions.FC.Archive.FCsub.ErasureMetatheory
import Coercions.FC.Archive.FCsub.Simulation
import Coercions.FC.Archive.FCsub.ClosedArtifact
import Coercions.FC.Archive.FCsub.Examples

/-!
The standalone FCsub kernel.  This import root deliberately has no dependency
on DOT or on the DOT-to-FCsub elaboration bridge.
-/

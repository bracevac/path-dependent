import Coercions.Captures.Base.FCdot.Debruijn
import Coercions.Captures.Base.FCdot.Syntax
import Coercions.Captures.Base.FCdot.RenameLemmas
import Coercions.Captures.Base.FCdot.Context
import Coercions.Captures.Base.FCdot.Typing
import Coercions.Captures.Base.FCdot.Store
import Coercions.Captures.Base.FCdot.Machine
import Coercions.Captures.Base.FCdot.Erasure
import Coercions.Captures.Base.FCdot.TypingRename
import Coercions.Captures.Base.FCdot.Transparency
import Coercions.Captures.Base.FCdot.TypingSubst
import Coercions.Captures.Base.FCdot.Preservation
import Coercions.Captures.Base.FCdot.ErasureMetatheory
import Coercions.Captures.Base.FCdot.Checker
import Coercions.Captures.Base.FCdot.CheckerCompleteness
import Coercions.Captures.Base.FCdot.Normalizer
import Coercions.Captures.Base.FCdot.Resolution
import Coercions.Captures.Base.FCdot.FormTyping
import Coercions.Captures.Base.FCdot.FormAlgebra
import Coercions.Captures.Base.FCdot.CanonicalForms
import Coercions.Captures.Base.FCdot.Progress
import Coercions.Captures.Base.FCdot.Consistency
import Coercions.Captures.Base.FCdot.Prediction
import Coercions.Captures.Base.FCdot.Examples
/-!
Import root for FCdot, the coercion calculus with explicit, erasable
evidence that DOT-MNF translates into.
-/

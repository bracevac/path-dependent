import Coercions.FC.PDot.Source
import Coercions.FC.PDot.Runtime
import Coercions.FC.PDot.FCp
import Coercions.FC.PDot.Translation

/-!
# PDot: full pDOT by coercions

The library has four parts.

* The source, `PDot.Source` in `PDot/Source/`.  pDOT as its Coq formalization states it, in the
  de Bruijn signatures of the Paths target.
* The runtime, `PDot.Runtime` in `PDot/Runtime.lean`.  Untyped pDOT, which substitutes paths and
  never copies an object, with nested literals addressed by their path.  The erasure of the source
  into it is `PDot/Source/Erasure.lean`.
* The target, `PDot.FCp` in `PDot/FCp/`.  The coercion calculus FCp: syntax, typing, store and
  machine, erasure into the runtime, and the checker with its completeness.  Its canonical forms
  and metatheory are later stages.
* The translation, `PDot.Translation` in `PDot/Translation/`.  The source into the target, and the
  transport of the target's theorems.  A later stage.
-/

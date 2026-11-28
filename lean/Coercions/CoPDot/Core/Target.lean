import Coercions.CoPDot.Core.Proof.EmptyObj.Target
import Coercions.CoPDot.Core.Review.Elab

/-! The two closed-program theorems for standalone OptW on its ANF store semantics, and the four
results for the absorbed judgment `STyA` (`CoPDot/CoreReview`), from which the accepted ones
follow. -/
namespace CoPDot

theorem safety : OptW.TSafetyW := OptWP.tSafety
theorem lift : OptW.TLiftW := OptWP.tLift

/-- Annotation, admissibility, safety and lifting for `STyA`. -/
theorem generalA : CoreReview.GeneralA := CoreReview.generalA
theorem safetyA : CoreReview.TSafetyA := CoreReview.tSafetyA
theorem liftA : CoreReview.TLiftA := CoreReview.tLiftA

/-- The accepted four, through `CoreReview.retain`. -/
theorem generalW : OptW.GeneralW := CoreReview.generalA.toW

end CoPDot

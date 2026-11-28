import OptProofW.EmptyObj.Target

/-! The two closed-program theorems for standalone OptW on its ANF store semantics. -/
namespace CoPDot

theorem safety : OptW.TSafetyW := OptWP.tSafety
theorem lift : OptW.TLiftW := OptWP.tLift

end CoPDot

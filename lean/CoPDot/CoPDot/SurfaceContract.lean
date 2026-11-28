import SurfQ.Checker

namespace SurfaceCheckReview

open PDotU (Tm Ty)
open SurfQ (Outcome CheckerContract AlgSound inFrag)

/-- Completion of the first surface checker. The run takes only the source term and its requested
type. Its original decision contract and universal typing obligation are both required. -/
structure CheckedSurface where
  run : Tm [] → Ty [] → Outcome
  contract : CheckerContract run
  algSound : AlgSound
  outside_iff : ∀ t T, run t T = .refuse .outsideFragment ↔ inFrag t = false

/-- The accepted target judgment for every success of the completed checker. -/
theorem CheckedSurface.sound (c : CheckedSurface) {t : Tm []} {T : Ty []}
    (h : c.run t T = .accept) : Nonempty (OptW.STyw .nil SealSourceW.SCl.empty t T) :=
  c.contract.sound c.algSound h

end SurfaceCheckReview

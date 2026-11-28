import CoPDot.Core
import OptProofW.Record
import OptWApps
import SurfQ.Checker
import SourceSeparation.Negative
import RelBounds.Counter
import PublicClaim.Model

/-! User-facing results for the standalone later-free calculus. -/
namespace CoPDot

export PinnedPDot.Bridge (source_reach source_safety source_consistent)

theorem separation (T : PDot.Source.Ty []) :
    ¬ Nonempty (PDot.Source.HasTy .nil SourceSeparation.cyc_prog T) :=
  SourceSeparation.cyc_not_pdot_any T

theorem cyclic_checked : Nonempty (OptW.STyw .nil SealSourceW.SCl.empty
    (PDotU.ofTm SourceSeparation.cyc_prog) .top) := SurfQ.cyc_typed

def covariantLists : OptW.ClosedW ListIface.prog ListIface.Elt := OptWP.regressions.list
def returnedFactory : OptW.ClosedW NestedValues.Interface.ret_prog .top := OptWP.regressions.ret
def figure2 : OptW.ClosedW Fig2Q.Figure2.progFS .top := OptWP.regressions.fig2

def optionConcrete := OptW.modConcr_ty
def optionIntermediate := OptW.modInv_w
def optionExported := OptW.modExport_w

theorem fourMember : Nonempty (OptW.STyw .nil SealSourceW.SCl.empty FourQ.PFour FourQ.IFaceE) :=
  SurfQ.four_typed

end CoPDot

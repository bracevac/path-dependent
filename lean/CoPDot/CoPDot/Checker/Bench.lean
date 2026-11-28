import CoPDot.Checker.Core
import CoPDot.Core
import CoPDot.Sealed.Walls
import CoPDot.Sealed.BoolModule
import SurfQ.Checker
import FourQ.Program
import ResultCore.Target
import OptWApps
import ListIface.Run
import CoPDot.Benchmarks
import CoPDot.CoreReview.OpenedSealed

/-!
# M3: the benchmarks, accepted by running the checker

Each acceptance is `check fuel t T = .accept`, proved by `decide +kernel`: the kernel runs the
checker.  `check_sound` turns it into a derivation of `STyA`, and `check_safe`, `check_lift` into
closed safety and execution lifting.
-/

namespace CoPDot.Checker

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs Conf Reds NormForm Step PathSafe)
open SealSourceW

/-- **Safety of an accepted program**, by `CoPDot.safetyA`. -/
theorem check_safe {fuel : Nat} {t : Tm []} {T : Ty []} (h : check fuel t T = .accept)
    {c : Conf} (hc : Reds ⟨[], .nil, t⟩ c) :
    (NormForm c.tm ∨ ∃ c', Step c c') ∧ (∀ p, c.tm = .path p → PathSafe c.store p) :=
  let ⟨d⟩ := check_sound h
  CoPDot.safetyA d hc

/-- **Execution lifting of an accepted program**, by `CoPDot.liftA`. -/
theorem check_lift {fuel : Nat} {t : Tm []} {T : Ty []} (h : check fuel t T = .accept) :
    ∃ a : CoPDotAnnW.ATm [], SealStoreW.Adm (Eq : CoPDotProbeW.PRel []) .nil
      CoPDotEvalW.SealTab.empty a T ∧ a.erase = t ∧
      ∀ {c : Conf}, Reds ⟨[], .nil, t⟩ c →
        ∃ (st : CoPDotMachW.Cfg c.s) (ρ : Rename [] c.s),
          CoPDotMachW.MSteps (CoPDotMachW.Cfg.init a) st ρ ∧
            CoPDotMachW.Ok st (T.rename ρ) ∧ st.erase = c :=
  let ⟨d⟩ := check_sound h
  CoPDot.liftA d

/-! ## The required benchmarks -/

/-- The cyclic method at `⊤`. -/
theorem cyc_accepted : check 30 SurfQ.cycW .top = .accept := by decide +kernel

/-- The four-member object at its interface. -/
theorem four_accepted : check 30 FourQ.PFour FourQ.IFaceE = .accept := by decide +kernel

/-- The sealed Boolean module at its interface. -/
theorem bool_mod_accepted :
    check 30 (.val CoPDot.Sealed.BoolModule.modV) CoPDot.Sealed.BoolModule.Pub = .accept := by
  decide +kernel

/-- The Boolean client program at `⊤`. -/
theorem bool_prog_accepted : check 30 CoPDot.Sealed.BoolModule.prog .top = .accept := by
  decide +kernel

/-- Wall 1: the literal at its intended interface. -/
theorem wall1_lit_accepted :
    check 30 (.val (.new CoPDot.Sealed.Walls.Wall1.T1 CoPDot.Sealed.Walls.Wall1.ds1))
      (.mu CoPDot.Sealed.Walls.Wall1.Tpub) = .accept := by decide +kernel

/-- Wall 1: the client at `R`. -/
theorem wall1_prog_accepted :
    check 30 CoPDot.Sealed.Walls.Wall1.prog CoPDot.Sealed.Walls.Wall1.R = .accept := by
  decide +kernel

/-- Wall 2 at `⊤`. -/
theorem wall2_accepted : check 30 CoPDot.Sealed.Walls.Wall2.prog .top = .accept := by
  decide +kernel

/-- The returned cyclic factory at `⊤`. -/
theorem ret_accepted : check 30 (PDotU.ofTm NestedValues.Interface.ret_prog) .top = .accept := by
  decide +kernel

/-! ## Beyond the required set -/

/-- **The Option module at its concrete interface** (the union, `none` and `mkSome` with
singleton results). -/
theorem option_concrete_accepted :
    check 30 (.val OptQ.modP) (.mu (OptQ.E OptQ.hoptionModTConcrBody)) = .accept := by
  decide +kernel

/-- **The Option module at its intermediate interface**: `μ`-to-`μ` subtyping for `none`. -/
theorem option_inv_accepted :
    check 30 (.val OptQ.modP) (.mu (OptQ.E (OptQ.hoptionModTInvBody OptQ.v0))) = .accept := by
  decide +kernel

/-- **The Option module at its exported interface**: the union below the abstract option type,
each side by `μ`-to-`μ` subtyping. -/
theorem option_export_accepted : check 30 (.val OptQ.modP) (OptQ.E OptQ.hoptionModT) = .accept := by
  decide +kernel

/-- **The covariant lists** at `Elt`. -/
theorem lists_accepted :
    check 30 (PDotU.ofTm ListIface.prog) (PDotU.ofTy ListIface.Elt) = .accept := by
  decide +kernel

/-- **Figure 2** (the mutually recursive modules) at `⊤`. -/
theorem fig2_accepted : check 30 (PDotU.ofTm Fig2Q.Figure2.progFS) .top = .accept := by
  decide +kernel

/-- **The opened nested sealed literal** of M1 at its type. -/
theorem openedSealed_accepted :
    check 30 CoPDot.CoreReview.OpenedSealed.prog (.mu CoPDot.CoreReview.OpenedSealed.Tz) = .accept := by
  decide +kernel

/-- For instance: the Boolean client is safe, from its acceptance alone. -/
theorem bool_prog_safe {c : Conf} (hc : Reds ⟨[], .nil, CoPDot.Sealed.BoolModule.prog⟩ c) :
    (NormForm c.tm ∨ ∃ c', Step c c') ∧ (∀ p, c.tm = .path p → PathSafe c.store p) :=
  check_safe bool_prog_accepted hc

end CoPDot.Checker

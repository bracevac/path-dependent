import Coercions.CoPDot.Checker.Core
import Coercions.CoPDot.Core.Target
import Coercions.CoPDot.PDot.Embed
import Coercions.CoPDot.Sealed.Walls
import Coercions.CoPDot.Sealed.BoolModule
import Coercions.CoPDot.Core.Review.OpenedSealed
import Coercions.CoPDot.Separation.Negative
import Coercions.CoPDot.Benchmarks.FourMember
import Coercions.CoPDot.Benchmarks.ReturnedFactory
import Coercions.CoPDot.Benchmarks.Option
import Coercions.CoPDot.Benchmarks.CovariantLists
import Coercions.CoPDot.Benchmarks.Figure2

/-!
# Surface-checker benchmarks

Each acceptance is `check fuel t T = .accept`, proved by `decide +kernel`: the Lean kernel executes
the checker directly. `check_sound` turns acceptance into an `STyA` derivation, and `check_safe`
and `check_lift` yield closed type safety and execution lifting.
-/

namespace CoPDot.Checker

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs Conf Reds NormForm Step PathSafe)
open SealSourceW

/-- **Safety of an accepted program**, via `CoPDot.safetyA`. -/
theorem check_safe {fuel : Nat} {t : Tm []} {T : Ty []} (h : check fuel t T = .accept)
    {c : Conf} (hc : Reds ⟨[], .nil, t⟩ c) :
    (NormForm c.tm ∨ ∃ c', Step c c') ∧ (∀ p, c.tm = .path p → PathSafe c.store p) :=
  let ⟨d⟩ := check_sound h
  CoPDot.safetyA d hc

/-- **Execution lifting of an accepted program**, via `CoPDot.liftA`. -/
theorem check_lift {fuel : Nat} {t : Tm []} {T : Ty []} (h : check fuel t T = .accept) :
    ∃ a : CoPDotAnnW.ATm [], SealStoreW.Adm (Eq : CoPDotProbeW.PRel []) .nil
      CoPDotEvalW.SealTab.empty a T ∧ a.erase = t ∧
      ∀ {c : Conf}, Reds ⟨[], .nil, t⟩ c →
        ∃ (st : CoPDotMachW.Cfg c.s) (ρ : Rename [] c.s),
          CoPDotMachW.MSteps (CoPDotMachW.Cfg.init a) st ρ ∧
            CoPDotMachW.Ok st (T.rename ρ) ∧ st.erase = c :=
  let ⟨d⟩ := check_sound h
  CoPDot.liftA d

/-! ## Core benchmarks -/

/-- The cyclic method separating CoPDot from pinned pDOT, at `⊤`. -/
theorem cyc_accepted :
    check 30 (PDotU.ofTm SourceSeparation.cyc_prog) .top = .accept := by decide +kernel

/-- The four-member object at its interface. -/
theorem four_accepted : check 30 FourQ.PFour FourQ.IFaceE = .accept := by decide +kernel

/-- The sealed Church Boolean module at its public interface. -/
theorem bool_mod_accepted :
    check 30 (.val CoPDot.Sealed.BoolModule.modV) CoPDot.Sealed.BoolModule.Pub = .accept := by
  decide +kernel

/-- The Church Boolean client program at `⊤`. -/
theorem bool_prog_accepted : check 30 CoPDot.Sealed.BoolModule.prog .top = .accept := by
  decide +kernel

/-- Same-tree sealed sibling upper bound (literal at its public interface). -/
theorem wall1_lit_accepted :
    check 30 (.val (.new CoPDot.Sealed.Walls.Wall1.T1 CoPDot.Sealed.Walls.Wall1.ds1))
      (.mu CoPDot.Sealed.Walls.Wall1.Tpub) = .accept := by decide +kernel

/-- Same-tree sealed sibling upper bound (client at `R`). -/
theorem wall1_prog_accepted :
    check 30 CoPDot.Sealed.Walls.Wall1.prog CoPDot.Sealed.Walls.Wall1.R = .accept := by
  decide +kernel

/-- Downstream cyclic upper bound referencing an older sealed member, at `⊤`. -/
theorem wall2_accepted : check 30 CoPDot.Sealed.Walls.Wall2.prog .top = .accept := by
  decide +kernel

/-- The returned cyclic factory at `⊤`. -/
theorem ret_accepted :
    check 30 (PDotU.ofTm CoPDot.Benchmarks.ReturnedFactory.ret_prog) .top = .accept := by
  decide +kernel

/-! ## Library and module benchmarks -/

/-- Option module at its concrete interface. -/
theorem option_concrete_accepted :
    check 30 (.val CoPDot.Benchmarks.OptionMod.modP)
      (.mu CoPDot.Benchmarks.OptionMod.hoptionModTConcrBody) = .accept := by decide +kernel

/-- Option module at its intermediate interface. -/
theorem option_inv_accepted :
    check 30 (.val CoPDot.Benchmarks.OptionMod.modP)
      (.mu (CoPDot.Benchmarks.OptionMod.hoptionModTInvBody CoPDot.Benchmarks.OptionMod.v0)) = .accept := by
  decide +kernel

/-- Option module at its exported interface (hiding the union behind `Option`). -/
theorem option_export_accepted :
    check 30 (.val CoPDot.Benchmarks.OptionMod.modP)
      CoPDot.Benchmarks.OptionMod.hoptionModT = .accept := by decide +kernel

/-- Covariant lists module and client at `Elt`. -/
theorem lists_accepted :
    check 30 (PDotU.ofTm CoPDot.Benchmarks.CovariantLists.prog)
      (PDotU.ofTy CoPDot.Benchmarks.CovariantLists.Elt) = .accept := by decide +kernel

/-- Mutually recursive modules (gDOT Figure 2) at `⊤`. -/
theorem fig2_accepted : check 30 (PDotU.ofTm Fig2Q.Figure2.progFS) .top = .accept := by
  decide +kernel

/-- Opened nested sealed literal reading both inner and outer claims. -/
theorem openedSealed_accepted :
    check 30 CoPDot.CoreReview.OpenedSealed.prog (.mu CoPDot.CoreReview.OpenedSealed.Tz) = .accept := by
  decide +kernel

/-- Example corollary: the Boolean client is safe directly from its checker acceptance. -/
theorem bool_prog_safe {c : Conf} (hc : Reds ⟨[], .nil, CoPDot.Sealed.BoolModule.prog⟩ c) :
    (NormForm c.tm ∨ ∃ c', Step c c') ∧ (∀ p, c.tm = .path p → PathSafe c.store p) :=
  check_safe bool_prog_accepted hc

end CoPDot.Checker

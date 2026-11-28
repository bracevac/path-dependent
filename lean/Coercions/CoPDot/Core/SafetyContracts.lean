import Coercions.CoPDot.Core.Rules

/-! Elaboration, admissibility, safety and uniform execution lifting for standalone OptW. -/

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

namespace OptW

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs Conf Reds NormForm Step PathSafe)
open CoPDotProbeW (PRel)
open CoPDotAnnW (ATm TTy PTy CTy PEv Co)
open CoPDotEvalW (SealTab View VwTy St EvTy Steps Sealed WF SealInv Local Potential Joinable
  Live compile)
open CoPDotMachW (Cfg MStep MSteps AStep Ok Final EvTyR)
open SealStoreW (Adm)
open SealSourceW (SCl Matches)

/-- **Annotation**: one annotation with exact erasure, the same type, at an arbitrary alias
relation, and backing. -/
def TElabW : Prop :=
  ∀ {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s}, STyw G Δ t T → ∀ (J : PRel s),
    ∃ a, TTy J G a T ∧ a.erase = t ∧ ∀ Ξ, Matches Δ Ξ → a.Backed Ξ

/-- **Admissible entry.** -/
def TAdmW : Prop :=
  ∀ {t : Tm []} {T : Ty []}, STyw .nil SCl.empty t T →
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a T ∧ a.erase = t

/-- **Closed safety.** -/
def TSafetyW : Prop :=
  ∀ {t : Tm []} {T : Ty []}, STyw .nil SCl.empty t T → ∀ {c : Conf}, Reds ⟨[], .nil, t⟩ c →
    (NormForm c.tm ∨ ∃ c', Step c c') ∧
      (∀ p, c.tm = .path p → PathSafe c.store p)

/-- **Execution lifting**: one admissible annotation, fixed before the executions, lifts every
one. -/
def TLiftW : Prop :=
  ∀ {t : Tm []} {T : Ty []}, STyw .nil SCl.empty t T →
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a T ∧ a.erase = t ∧
      ∀ {c : Conf}, Reds ⟨[], .nil, t⟩ c →
        ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
          MSteps (Cfg.init a) st ρ ∧ Ok st (T.rename ρ) ∧ st.erase = c

/-- The four together. -/
structure GeneralW : Prop where
  annotation : TElabW
  admissible : TAdmW
  safety : TSafetyW
  lifting : TLiftW

end OptW

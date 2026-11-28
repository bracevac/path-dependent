import Coercions.CoPDot.Core.Review.Retain
import Coercions.CoPDot.Core.SafetyContracts

/-!
# The statements over the absorbed judgment, and a discriminating example

* `TElabA`, `TAdmA`, `TSafetyA`, `TLiftA`, `GeneralA`: the accepted `TElabW`, `TAdmW`, `TSafetyW`,
  `TLiftW`, `GeneralW` (`CoPDot/SafetyContracts.lean`) with `STyw` replaced by `STyA`.  Proved in
  `CoPDot/CoreReview/Elab.lean` (`generalA`).
* `GeneralA.toW` (checked): the new obligations imply the accepted ones, through `retain`.  So
  adopting `STyA` loses no accepted theorem.
* `emptyOpenA` (checked): a stored empty literal typed through the **opened** route of `STyA`;
  `fdefsNoNil` (checked): the frozen fragment has no empty definition list, so the old opened
  route cannot type it.  The same program has the old fresh route (`ty_def_new_fresh`), so this
  discriminates derivations, not programs.  A stronger example is
  `CoPDot/CoreReview/OpenedSealed.lean`.
-/

namespace CoPDot.CoreReview

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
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
def TElabA : Prop :=
  ∀ {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s}, STyA G Δ t T → ∀ (J : PRel s),
    ∃ a, TTy J G a T ∧ a.erase = t ∧ ∀ Ξ, Matches Δ Ξ → a.Backed Ξ

/-- **Admissible entry.** -/
def TAdmA : Prop :=
  ∀ {t : Tm []} {T : Ty []}, STyA .nil SCl.empty t T →
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a T ∧ a.erase = t

/-- **Closed safety.** -/
def TSafetyA : Prop :=
  ∀ {t : Tm []} {T : Ty []}, STyA .nil SCl.empty t T → ∀ {c : Conf}, Reds ⟨[], .nil, t⟩ c →
    (NormForm c.tm ∨ ∃ c', Step c c') ∧
      (∀ p, c.tm = .path p → PathSafe c.store p)

/-- **Execution lifting**: one admissible annotation, fixed before the executions, lifts every
one. -/
def TLiftA : Prop :=
  ∀ {t : Tm []} {T : Ty []}, STyA .nil SCl.empty t T →
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a T ∧ a.erase = t ∧
      ∀ {c : Conf}, Reds ⟨[], .nil, t⟩ c →
        ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
          MSteps (Cfg.init a) st ρ ∧ Ok st (T.rename ρ) ∧ st.erase = c

/-- The four together. -/
structure GeneralA : Prop where
  annotation : TElabA
  admissible : TAdmA
  safety : TSafetyA
  lifting : TLiftA

/-- **The accepted results follow from the new ones** (checked): every accepted derivation is an
absorbed one, with the same term and type. -/
theorem GeneralA.toW (h : GeneralA) : OptW.GeneralW where
  annotation := fun d J => h.annotation (retain d) J
  admissible := fun d => h.admissible (retain d)
  safety := fun d => h.safety (retain d)
  lifting := fun d => h.lifting (retain d)

/-! ## A discriminating example: an opened empty member -/

abbrev lb : Label := .trm 300

/-- `ν(z : {b : μ(w. ⊤)}) {b = ν(w : ⊤) {}}`. -/
abbrev emptyStored : Tm [] :=
  .val (.new (.rcd (.trm lb (.mu .top))) (.cons .nil (.trm lb (.defv (.new .top .nil)))))

/-- **Typed through the opened route of the absorbed judgment** (checked). -/
def emptyOpenA : STyA Ctx.nil SCl.empty emptyStored (.mu (.rcd (.trm lb (.mu .top)))) :=
  .ty_new_intro (.ty_defs_one (.ty_def_open rfl .ty_defs_nil))

/-- **The frozen fragment has no empty definition list** (checked): the old opened route cannot
type the stored empty literal. -/
theorem fdefsNoNil {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {T : Ty s} :
    OpenedRecW.FDefs G Δ r .nil T → False := nofun

/-- The same program by the old fresh route (checked): the example separates derivations only. -/
def emptyFreshW : OptW.STyw Ctx.nil SCl.empty emptyStored (.mu (.rcd (.trm lb (.mu .top)))) :=
  .ty_new_intro (.ty_defs_one (.ty_def_new_fresh rfl .ty_defs_nil))

end CoPDot.CoreReview

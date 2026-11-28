import CoPDot.SurfaceContract

namespace SurfaceCheckReview

open Paths.FCdot (Sig Label)
open PDotU (Tm Ty)
open SealSourceW
open SurfQ

-- The presented method is definitionally the pinned cyclic program under the pDOT∨ inclusion.
example : cycW = PDotU.ofTm SealSourceOld.Examples.cyc_prog := rfl
example : T1 (s := []) = PDotU.ofTy (SealSourceOld.Base.T1 (s := [])) := rfl
example : Alg FourQ.PFour FourQ.IFaceE := alg_four
example : Alg (PDotU.ofTm SealSourceOld.Examples.cyc_prog) .top := alg_cyc
example : ViaRule FourQ.PFour FourQ.IFaceE := four_via
example : ViaRule (PDotU.ofTm SealSourceOld.Examples.cyc_prog) .top := cyc_via
example : Nonempty (OptW.STyw .nil SCl.empty FourQ.PFour FourQ.IFaceE) := four_typed
example : Nonempty (OptW.STyw .nil SCl.empty (PDotU.ofTm SealSourceOld.Examples.cyc_prog) .top) := cyc_typed
example : inFrag (.val OptQ.modP) = false ∧
    Nonempty (OptW.STyw .nil SCl.empty (.val OptQ.modP) (OptQ.hoptionModT (s := [])).erase) :=
  option_refused_typable
example : AlgSound = (∀ t T, Alg t T → ViaRule t T) := rfl
example (r : Tm [] → Ty [] → Outcome) (h : CheckerContract r) (hs : AlgSound) {t T}
    (ha : r t T = .accept) : Nonempty (OptW.STyw .nil SCl.empty t T) := h.sound hs ha

-- Rank limits upper selection at the self. A reflexive upper bound is still justifiable there.
def alternative_cyclic_tree :
    SealSourceW.TreeTy 0 PDotU.Ctx.nil SCl.empty T1 cycDefs
      (.node [⟨LA, zA, .bot, zA⟩] .nil) := by
  apply SealSourceW.TreeTy.node
  · intro e he; cases List.mem_singleton.mp he; rfl
  · decide
  · intro e he; cases List.mem_singleton.mp he; exact .bot
  · intro e he; cases List.mem_singleton.mp he; exact .refl
  · exact .nil

abbrev emptyObject : Tm [] := .val (.new .top .nil)
abbrev emptyInterface : Ty [] := .mu .top

theorem empty_boundary : inFrag emptyObject = true ∧
    (¬ Alg emptyObject emptyInterface) ∧
    Nonempty (OptW.STyw .nil SCl.empty emptyObject emptyInterface) := by
  refine ⟨rfl, ?_, ⟨.ty_new_intro .ty_defs_nil⟩⟩
  intro d
  cases d with
  | lit _ _ ann _ => cases ann

/-- Finite union and singleton types can occur in precise members under reflexivity. -/
theorem precise_member (V : Ty ([],x)) :
    Alg (.val (.new (.rcd (.typ LA V V)) (.cons .nil (.typ LA V)))) (.mu (.rcd (.typ LA V V))) :=
  .lit rfl (by simp [labels]) (.one .typ) .refl

example := precise_member (Ty.or Ty.top Ty.bot)
example := precise_member (Ty.sngl (.var .here))

/-- Relabel every refusal while keeping the decision bit of an arbitrary run. -/
def allRefusalsOutside (run : Tm [] → Ty [] → Outcome) (t : Tm []) (T : Ty []) : Outcome :=
  match run t T with
  | .accept => .accept
  | .refuse _ => .refuse .outsideFragment

theorem coarse_contract {run} (h : CheckerContract run) : CheckerContract (allRefusalsOutside run) where
  decides t T := by
    calc
      allRefusalsOutside run t T = .accept ↔ run t T = .accept := by
        cases eqn : run t T <;> simp [allRefusalsOutside, eqn]
      _ ↔ Alg t T := h.decides t T
  outside t T hf := by simp [allRefusalsOutside, h.outside t T hf]

theorem coarse_empty {run} (h : CheckerContract run) :
    allRefusalsOutside run emptyObject emptyInterface = .refuse .outsideFragment := by
  cases eqn : run emptyObject emptyInterface with
  | accept => exact False.elim (empty_boundary.2.1 ((h.decides _ _).mp eqn))
  | refuse _ => simp [allRefusalsOutside, eqn]

/-- Reclassify refusals by the computable fragment test. -/
def classify (run : Tm [] → Ty [] → Outcome) (t : Tm []) (T : Ty []) : Outcome :=
  if inFrag t then
    match run t T with
    | .accept => .accept
    | .refuse _ => .refuse .notAccepted
  else .refuse .outsideFragment

theorem classify_accept {run} (h : CheckerContract run) (t T) :
    classify run t T = .accept ↔ run t T = .accept := by
  cases hf : inFrag t with
  | false => simp [classify, hf, h.outside t T hf]
  | true => cases eqn : run t T <;> simp [classify, hf, eqn]

theorem classify_outside (run) (t T) :
    classify run t T = .refuse .outsideFragment ↔ inFrag t = false := by
  cases hf : inFrag t <;> cases eqn : run t T <;> simp [classify, hf, eqn]

/-- The reason law can be met without losing any acceptance of the submitted contract. -/
def withClassifiedReasons {run} (h : CheckerContract run) (hs : AlgSound) : CheckedSurface where
  run := classify run
  contract := {
    decides := fun t T => (classify_accept h t T).trans (h.decides t T)
    outside := fun t T hf => (classify_outside run t T).mpr hf
  }
  algSound := hs
  outside_iff := classify_outside run

theorem CheckedSurface.empty (c : CheckedSurface) :
    c.run emptyObject emptyInterface = .refuse .notAccepted := by
  cases eqn : c.run emptyObject emptyInterface with
  | accept => exact False.elim (empty_boundary.2.1 ((c.contract.decides _ _).mp eqn))
  | refuse reason =>
    cases reason with
    | outsideFragment => exact False.elim (by
        have hf := (c.outside_iff _ _).mp eqn
        rw [empty_boundary.1] at hf
        cases hf)
    | notAccepted => rfl

end SurfaceCheckReview

import CovOpenProof.Image

/-!
# The closed inhabitant of the frozen contracts, and the five programs (GDOT-74)

* `contracts : CovOpen.Contracts`: **all 24 fields**.  Sixteen are proved in this project;
  eight are the accepted inhabitants named in `CovOpen/Instances.lean`.
* `closedResult`: the four results for **every** closed top-level derivation of the fragment,
  from the record: the image typed in the extended target at the erased type, in every claim
  environment; the image related to the source; the readback; `SafeImage`.
* The five fixed source derivations, **through the record**: the list client, the cyclic
  method, the nested returned object, the two-module example (`Module.D_mod`) and the exact
  caller (`Caller.D_caller`, image `ReachSubst.P`, result `⊤`).  Each has its target typing at
  the same erased result type, its translation relation, its readback and its `SafeImage`.
  The module has them at the frozen types `ModTyped`, `ModTr`, `ModBack`, `ModSafe`.

The frozen maps of `CovOpen/Instances.lean` and `CovOpen/Module.lean` (`listTypedO`,
`modTyped`, …) take a contract as an argument; they are applied here to the fields of
`contracts`.  The direct typings of the scaffold (`list_typed_o`, `Module.prog_typed`,
`caller_typed_o`, …) are other facts: they do not use the record.
-/

namespace CovOpenProof

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovAnd
open CovOpen

/-! ## The record -/

/-- **The closed inhabitant of the frozen `CovOpen.Contracts`.** -/
def contracts : Contracts where
  tElab := tElab
  tAdm := tAdm
  tSafety := tSafety
  tLift := tLift
  c1 := c1o
  c1g := c1go
  c1gOP := CovOpen.c1gOPo
  c1gOS := CovOpen.c1gOSo
  c1gNP := CovOpen.c1gNPo
  c1gNS := CovOpen.c1gNSo
  c1gJ := CovOpen.c1gJo
  c1gIP := c1gIPo
  c1gIS := c1gISo
  c1gISp := c1gISpo
  c1gIF := c1gIFo
  wI := wIo
  c1gIM := c1gIMo
  c1gM := c1gMo
  c2 := c2o
  c2R := c2Ro
  r1 := CovOpen.r1o
  r2 := CovOpen.r2o
  r2₀ := CovOpen.r2₀o
  c3 := c3o

/-! ## Every closed derivation -/

/-- The four results for a closed top-level derivation. -/
structure ClosedResult {e : GTm []} {T : GTy []} (D : F1otop GCtx.nil e T) : Type where
  /-- The image at the erased type, in the extended target, in every claim environment. -/
  typed : (Δ : SCl []) → STyo Ctx.nil Δ D.img T.erase
  /-- The image is related to the source with `skip` deleted. -/
  tr : Tr e.eraseSkip D.img
  /-- The readback of the image is the observable source, up to `≈`. -/
  back : Eqv (back D.img) e.eraseSkip.down
  /-- The image is safe. -/
  safe : SafeImage D.img T.erase

/-- **Every closed top-level derivation of the fragment has the four results**, from the
record. -/
def closedResult (c : Contracts) {e : GTm []} {T : GTy []} (D : F1otop GCtx.nil e T) :
    ClosedResult D where
  typed := fun Δ => c.c1 .nil e T D Δ
  tr := c.c2 .nil _ _ e T D
  back := c.c2R .nil _ _ e T D
  safe := c.c3 e T D

/-! ## The list client -/

def list_typed (Δ : SCl []) : STyo Ctx.nil Δ ListIface.prog ListIface.Elt :=
  listTypedO contracts.c1 Δ

theorem list_tr : Tr Bench.LW.progE.eraseSkip ListIface.prog := by
  rw [← D_list_o_img]
  exact contracts.c2 .nil _ _ _ _ D_list_o

theorem list_back : Eqv (back ListIface.prog) Bench.LW.progE.eraseSkip.down := by
  rw [← D_list_o_img]
  exact contracts.c2R .nil _ _ _ _ D_list_o

theorem list_safe : SafeImage ListIface.prog ListIface.Elt := listSafeO contracts.c3

/-! ## The cyclic method -/

def cyc_typed (Δ : SCl []) : STyo Ctx.nil Δ SealSourceOld.Examples.cyc_prog .top :=
  cycTypedO contracts.c1 Δ

theorem cyc_tr : Tr Coverage.Instances.cyc_e.eraseSkip SealSourceOld.Examples.cyc_prog := by
  rw [← D_cyc_o_img]
  exact contracts.c2 .nil _ _ _ _ D_cyc_o

theorem cyc_back :
    Eqv (back SealSourceOld.Examples.cyc_prog) Coverage.Instances.cyc_e.eraseSkip.down := by
  rw [← D_cyc_o_img]
  exact contracts.c2R .nil _ _ _ _ D_cyc_o

theorem cyc_safe : SafeImage SealSourceOld.Examples.cyc_prog .top := cycSafeO contracts.c3

/-! ## The nested returned object -/

def ret_typed (Δ : SCl []) : STyo Ctx.nil Δ NestedValues.Interface.ret_prog .top :=
  retTypedO contracts.c1 Δ

theorem ret_tr : Tr Coverage.Instances.ret_e.eraseSkip NestedValues.Interface.ret_prog := by
  rw [← D_ret_o_img]
  exact contracts.c2 .nil _ _ _ _ D_ret_o

theorem ret_back :
    Eqv (back NestedValues.Interface.ret_prog) Coverage.Instances.ret_e.eraseSkip.down := by
  rw [← D_ret_o_img]
  exact contracts.c2R .nil _ _ _ _ D_ret_o

theorem ret_safe : SafeImage NestedValues.Interface.ret_prog .top := retSafeO contracts.c3

/-! ## The two-module example -/

/-- **`ModTyped`, from general coverage**: `Module.prog` at the erased interface, in every
claim environment.  (`Module.prog_typed` is the direct derivation of the scaffold.) -/
def mod_typed : Module.ModTyped := Module.modTyped contracts.c1 Module.modWitness

/-- **`ModTr`.** -/
theorem mod_tr : Module.ModTr := Module.modTr contracts.c2 Module.modWitness

/-- **`ModBack`.** -/
theorem mod_back : Module.ModBack := Module.modBack contracts.c2R Module.modWitness

/-- **`ModSafe`.** -/
theorem mod_safe : Module.ModSafe := Module.modSafe contracts.c3 Module.modWitness

/-! ## The exact caller -/

/-- **The caller `ReachSubst.P` at `⊤`, from general coverage.**  (`caller_typed_o` is the
accepted direct typing, included.) -/
def caller_typed (Δ : SCl []) : STyo Ctx.nil Δ ReachSubst.P .top :=
  callerTypedO contracts.c1 Δ

theorem caller_tr : Tr Caller.callerE.eraseSkip ReachSubst.P := by
  rw [← Caller.D_caller_img]
  exact contracts.c2 .nil _ _ _ _ Caller.D_caller

theorem caller_back : Eqv (back ReachSubst.P) Caller.callerE.eraseSkip.down := by
  rw [← Caller.D_caller_img]
  exact contracts.c2R .nil _ _ _ _ Caller.D_caller

theorem caller_safe : SafeImage ReachSubst.P .top := by
  rw [← Caller.D_caller_img]
  exact contracts.c3 _ _ Caller.D_caller

end CovOpenProof

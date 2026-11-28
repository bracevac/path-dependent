import OptProofW.EmptyObj.Target
import OptProofW.CoPDotBridge.Lift
import OptProofW.CoPDotMach.Admin
import OptProofW.CoPDotEval.Measure
import OptProofW.CoPDotEval.Normal
import OptProofW.Retain
import OptProof.Red
import OptProof.RawRet

/-! *Ported for GDOT-80-R2* from `OptProof/Record.lean` of the frozen GDOT-80 package (sha256 `01519adad141b420bb91ef3ef070856b1c7b2bb1a01990aab5b1830a2b305a3a`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# GDOT-80-R2: the record `OptW.TargetStepW` from its applications
-/

namespace OptWP

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open OptW

/-- **The general contracts.** -/
theorem general : GeneralW := ⟨tElab, tAdm, tSafety, tLift⟩

/-- **The direct obligations**, the ported accepted theorems over the candidate. -/
theorem direct : DirectW where
  pres := @CoPDotMachW.MStep.preservation
  prog := @CoPDotMachW.Ok.progress
  admin := @CoPDotMachW.Ok.admin_acc
  init := @CoPDotMachW.Ok.init
  eval := @CoPDotEvalW.EvTy.eval
  evidence := @CoPDotEvalW.eval_evidence
  measure := @CoPDotEvalW.Step.measure_lt
  acc := @CoPDotEvalW.step_acc
  rawPres := @CoPDotMachW.Step.preservation_raw
  rawProg := @CoPDotMachW.EvTyR.progress
  canonSngl := @CoPDotEvalW.VwTy.canon_sngl
  canonOr := @CoPDotEvalW.VwTy.canon_or
  -- **GDOT-80-R2**: the view account of the elimination
  unmuView := @CoPDotEvalW.VwTy.unmu
  unmuViewRaw := @CoPDotMachW.EvTyR.unmu

/-! ## Retention, from the frozen judgments -/

/-- **The four frozen target judgments inside the candidate**, at the explicit embeddings. -/
def retention : TargetRetentionW where
  tm := fun d => rSTy (CtxRel.of _) (ClRel.of _) d
  dfn := fun d => rSDef (CtxRel.of _) (ClRel.of _) d
  dfns := fun d => rSDefs (CtxRel.of _) (ClRel.of _) d
  sub := fun d => rSSub (CtxRel.of _) (ClRel.of _) d

/-! ## The regressions -/

/-- The empty frozen claim environment is below every candidate one. -/
theorem clRel_empty {s : Sig} (Δ : SealSourceW.SCl s) : ClRel SealSource.SCl.empty Δ :=
  fun _ _ _ _ h => nomatch h

/-- The frozen context `o : ⊤` is related to every candidate context of the scope of `o`. -/
theorem ctxRel_top (G : PDotU.Ctx Fig2Q.Module.So) :
    CtxRel (PDot.Source.Ctx.nil.cons .top) G := by
  intro y
  cases y with
  | here => exact .inr rfl
  | there y => exact nomatch y

/-- A closed accepted typing at the empty claim environment, in the candidate at every claim
environment, and safe. -/
def closedOf {P : PDot.Source.Tm []} {R : PDot.Source.Ty []}
    (d : EmptyC.STye PDot.Source.Ctx.nil SealSource.SCl.empty P R) : ClosedW P R :=
  ClosedW.ofTyped general (fun Δ => rSTy (CtxRel.of _) (clRel_empty Δ) d)

/-- An accepted open typing at `o : ⊤` and the empty claim environment, in the candidate at every
context and claim environment of the scope of `o`. -/
def openOf {t : PDot.Source.Tm Fig2Q.Module.So} {R : PDot.Source.Ty Fig2Q.Module.So}
    (d : EmptyC.STye (PDot.Source.Ctx.nil.cons .top) SealSource.SCl.empty t R) : OpenW t R :=
  fun G Δ => rSTy (ctxRel_top G) (clRel_empty Δ) d

/-- **The regressions.** -/
def regressions : RegressionsW where
  list := closedOf (EmptyC.reg_list_gain.typed _)
  cyc := closedOf (EmptyC.reg_cyc_gain.typed _)
  ret := closedOf (EmptyC.reg_ret_gain.typed _)
  mod := closedOf (EmptyC.reg_mod_gain.typed _)
  caller := closedOf (EmptyC.reg_caller_gain.typed _)
  fig2 := closedOf (EmptyC.reg_fig2_gain.typed _)
  diag := closedOf (EmptyC.reg_diag_gain.typed _)
  paper := closedOf (EmptyC.paper_gain.typed _)
  paperD := closedOf (EmptyC.paperD_gain.typed _)
  fig2Open := openOf (EmptyC.reg_fig2_open_typed _ _)
  diagOpen := openOf (EmptyC.targetRetention.fromO (Fig2C.diag_open_typed _ _))
  paperOpen := openOf (EmptyC.paper_open_typed _ _)
  paperDOpen := openOf (EmptyC.paperD_open_typed _ _)
  diagRun := diagRun_of OptVP.redRetention  -- **GDOT-80-R2**: the frozen reduction retention

/-- **The record from its applications**: every other field is proved here. -/
def targetStep_of (apps : OptTargetW) : TargetStepW where
  general := general
  direct := direct
  retention := retention
  -- **GDOT-80-R2**: the frozen raw and reduction contracts, by the frozen proofs
  raw := OptVP.rawRetention
  red := OptVP.redRetention
  redBack := OptVP.redReflection
  marked := markedImage_of retention
  markedTop := markedImageTop_of retention
  markedSafe := markedSafe_of general retention
  regressions := regressions
  applications := apps

end OptWP

#print axioms OptWP.retention
#print axioms OptWP.regressions
#print axioms OptWP.targetStep_of
#print axioms OptWP.general
#print axioms OptWP.direct

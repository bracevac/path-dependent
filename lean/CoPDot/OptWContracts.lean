import CoPDot.SafetyContracts
import OptContracts
import EmptyObj.Contracts
import EmptyObj.Instances

/-!
# Query for GDOT-80-R1: the contract types of the variant with recursive-type elimination

Not a module of a project.  **Generated** by a scratch script from the frozen
`option-query/OptVContracts.lean` (sha256 `7d5cdde04687078dd36b81b0e550c108c1e7b42a8556e03eb96a74175c0e035c`): the same declarations, over the variant
`OptW.lean`, with the candidate namespaces `XU` renamed `XW`, the target block `STyv ...` renamed
`STyw ...`, and the contract names `…V` renamed `…W` (`TElabW`, …, `TargetStepW`).  The fixed
Option programs and interfaces (`OptQ`), the frozen judgments of GDOT-78 (`EmptyC`) and the
retention, raw and reduction contracts of GDOT-79 (`OptQ.RawRetentionU`, `RedRetentionU`,
`RedReflectionU`) are the frozen ones.  **None of these types is inhabited here**, except where
the reductions of section 6 say so.

**Added**: the view account of the new coercion, `UnmuViewW` and `UnmuViewRawW`, as two more
fields of `DirectW`.  The termination obligation is the unchanged `MeasureW` (`Step.measure_lt`
over the variant), whose steps now include `app_unmu`.

The record `OptW.TargetStepW` is a record about the variant.  It is not `OptV.TargetStepV`, and
an inhabitant of it is not a proof of `OptV.TargetStepV`.
-/

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

/-! ## Maps from the frozen syntax -/

namespace OptW

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs Conf Reds NormForm Step PathSafe)

/-- A frozen claim environment, embedded. -/
def ofSCl {s : Sig} (Δ : SealSource.SCl s) : SealSourceW.SCl s :=
  fun p A => (Δ p A).map (fun LU => (PDotU.ofTy LU.1, PDotU.ofTy LU.2))

end OptW

namespace OptW

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs Conf Reds NormForm Step PathSafe)
open CoPDotProbeW (PRel)
open CoPDotAnnW (ATm TTy PTy CTy PEv Co)
open CoPDotEvalW (SealTab View VwTy St EvTy Steps Sealed WF SealInv Local Potential Joinable
  Live compile)
open CoPDotMachW (Cfg MStep MSteps AStep Ok Final EvTyR)
open SealStoreW (Adm)
open SealSourceW (SCl Matches)

/-! ## 2. The direct obligations at the candidate invariants -/

/-- `MStep.preservation`. -/
def PresW : Prop :=
  ∀ {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {ρ : Rename s s'} {A : Ty s},
    Ok c A → MStep c c' ρ → Ok c' (A.rename ρ)

/-- `Ok.progress`. -/
def ProgW : Prop :=
  ∀ {s : Sig} {c : Cfg s} {A : Ty s},
    Ok c A → Final c ∨ ∃ (s' : Sig) (c' : Cfg s') (ρ : Rename s s'), MStep c c' ρ

/-- `Ok.admin_acc`: **administrative termination**, at the invariant. -/
def AdminTermW : Prop :=
  ∀ {s : Sig} {c : Cfg s} {A : Ty s}, Ok c A → Acc (fun c' c => AStep c c') c

/-- `Ok.init`. -/
def InitW : Prop :=
  ∀ {t : ATm []} {A : Ty []}, Adm (Eq : PRel []) .nil SealTab.empty t A → Ok (Cfg.init t) A

/-- `EvTy.eval`: typed, backed states evaluate to a typed, backed view at the same subject. -/
def EvalW : Prop :=
  ∀ {s : Sig} {Γ : Ctx s} {Ξ : SealTab s}, Sealed Γ Ξ →
    ∀ {e : St s} {T : Ty s}, EvTy Γ Ξ e T → e.Backed Ξ →
      ∃ w : View s, Steps Γ Ξ e (.ret w) ∧ VwTy Γ Ξ w T ∧ w.path = e.path ∧ w.Backed Ξ

/-- `eval_evidence`. -/
def EvidenceW : Prop :=
  ∀ {s : Sig} {Γ : Ctx s} {Ξ : SealTab s}, Sealed Γ Ξ →
    ∀ {P : PEv s} {T : Ty s}, PTy (Joinable Γ) Γ P T → P.Backed Ξ →
      ∃ w : View s, Steps Γ Ξ (compile P) (.ret w) ∧ VwTy Γ Ξ w T ∧ w.path = P.path

/-- `Step.measure_lt`: **every evidence step lowers the measure** (the size `St.m` and the
claim measure `St.ch`), with the cases of the new formers. -/
def MeasureW : Prop :=
  ∀ {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} {φ : Nat → Nat}, Local Γ → Potential Ξ φ →
    ∀ {e e' : St s}, CoPDotEvalW.Step Γ Ξ e e' → e'.m + St.ch φ e' < e.m + St.ch φ e

/-- `step_acc`: the evidence steps are well founded. -/
def StepAccW : Prop :=
  ∀ {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} {φ : Nat → Nat}, Local Γ → Potential Ξ φ →
    ∀ e : St s, Acc (fun e' e => CoPDotEvalW.Step Γ Ξ e e') e

/-- `Step.preservation_raw`. -/
def RawPresW : Prop :=
  ∀ {s : Sig} {σ : CoPDotStoreW.AStore s} {Γ : Ctx s} {Ξ : SealTab s}, WF Γ → SealInv Γ Ξ →
    ∀ {e e' : St s}, CoPDotEvalW.Step Γ Ξ e e' →
      ∀ {T : Ty s}, EvTyR σ Γ Ξ e T → e.Backed Ξ → EvTyR σ Γ Ξ e' T ∧ e'.path = e.path

/-- `EvTyR.progress`. -/
def RawProgW : Prop :=
  ∀ {s : Sig} {σ : CoPDotStoreW.AStore s} {Γ : Ctx s} {Ξ : SealTab s}, WF Γ →
    ∀ {e : St s} {T : Ty s}, EvTyR σ Γ Ξ e T → e.Backed Ξ →
      (∃ w : View s, e = .ret w) ∨ ∃ e' : St s, CoPDotEvalW.Step Γ Ξ e e'

/-- `VwTy.canon_sngl`: a view at a singleton is a bare path that joins it and is live.  The
singleton coercion `sself` relies on it: the view it is applied to is bare. -/
def CanonSnglW : Prop :=
  ∀ {s : Sig} {Γ : Ctx s} {Ξ : SealTab s}, WF Γ →
    ∀ {w : View s} {q : Path s}, VwTy Γ Ξ w (.sngl q) →
      ∃ p : Path s, w = .bare p ∧ Joinable Γ p q ∧ Live Γ p

/-- **The canonical form at a union** (new): a view at `T ∨ U` is an injection of a view at one
side.  It is what lets `case` step. -/
def CanonOrW : Prop :=
  ∀ {s : Sig} {Γ : Ctx s} {Ξ : SealTab s}, WF Γ →
    ∀ {w : View s} {T U : Ty s}, VwTy Γ Ξ w (.or T U) →
      (∃ w' : View s, w = .wrap .inl w' ∧ VwTy Γ Ξ w' T) ∨
        (∃ w' : View s, w = .wrap .inr w' ∧ VwTy Γ Ξ w' U)

/-- **Added (GDOT-80-R1): the view account of the new coercion.**  A view at a self-independent
recursive type `μ(z. T↑)` is a view at `T`: the step `app_unmu` keeps the view. -/
def UnmuViewW : Prop :=
  ∀ {s : Sig} {Γ : Ctx s} {Ξ : SealTab s}, WF Γ →
    ∀ {w : View s} {T : Ty s}, VwTy Γ Ξ w (.mu T.weaken) → VwTy Γ Ξ w T

/-- **Added (GDOT-80-R1)**: the same in the raw phase. -/
def UnmuViewRawW : Prop :=
  ∀ {s : Sig} {σ : CoPDotStoreW.AStore s} {Γ : Ctx s} {Ξ : SealTab s}, WF Γ →
    ∀ {w : View s} {T : Ty s}, EvTyR σ Γ Ξ (.ret w) (.mu T.weaken) → EvTyR σ Γ Ξ (.ret w) T

/-- The direct obligations together. -/
structure DirectW : Prop where
  pres : PresW
  prog : ProgW
  admin : AdminTermW
  init : InitW
  eval : EvalW
  evidence : EvidenceW
  measure : MeasureW
  acc : StepAccW
  rawPres : RawPresW
  rawProg : RawProgW
  canonSngl : CanonSnglW
  canonOr : CanonOrW
  /-- **Added (GDOT-80-R1).** -/
  unmuView : UnmuViewW
  /-- **Added (GDOT-80-R1).** -/
  unmuViewRaw : UnmuViewRawW

/-! ## 3. Retention from the frozen judgments -/

/-- **The four accepted target judgments of GDOT-78 inside the candidate**, at the explicitly
embedded context, claim environment, subject and result type. -/
structure TargetRetentionW : Type where
  tm : ∀ {s : Sig} {G : PDot.Source.Ctx s} {Δ : SealSource.SCl s} {t : PDot.Source.Tm s}
      {T : PDot.Source.Ty s},
    EmptyC.STye G Δ t T → STyw (PDotU.ofCtx G) (ofSCl Δ) (PDotU.ofTm t) (PDotU.ofTy T)
  dfn : ∀ {s : Sig} {G : PDot.Source.Ctx s} {Δ : SealSource.SCl s} {r : Path s}
      {d : PDot.Source.Def s} {D : PDot.Source.Dec s},
    EmptyC.SDefe G Δ r d D → SDefw (PDotU.ofCtx G) (ofSCl Δ) r (PDotU.ofDef d) (PDotU.ofDec D)
  dfns : ∀ {s : Sig} {G : PDot.Source.Ctx s} {Δ : SealSource.SCl s} {r : Path s}
      {ds : PDot.Source.Defs s} {T : PDot.Source.Ty s},
    EmptyC.SDefse G Δ r ds T → SDefsw (PDotU.ofCtx G) (ofSCl Δ) r (PDotU.ofDefs ds) (PDotU.ofTy T)
  sub : ∀ {s : Sig} {G : PDot.Source.Ctx s} {Δ : SealSource.SCl s} {S T : PDot.Source.Ty s},
    EmptyC.SSube G Δ S T → SSubw (PDotU.ofCtx G) (ofSCl Δ) (PDotU.ofTy S) (PDotU.ofTy T)

/-- **Every accepted marked derivation, its target-side consequence in the candidate**: under the
frozen invariant, the embedded image at the embedded erased type. -/
abbrev MarkedImageW : Type :=
  {s : Sig} → (Γ : RuleAudit.GCtx s) → (u : SealSource.Av s) → (Θ : Coverage.GCl s) →
    (e : Coverage.GTm s) → (T : RuleAudit.GTy s) → (D : EmptyC.F1e Γ u Θ e T) →
    (G : PDot.Source.Ctx s) → (Δ : SealSource.SCl s) → Coverage.Inv Γ u Θ G Δ →
    STyw (PDotU.ofCtx G) (ofSCl Δ) (PDotU.ofTm D.img) (PDotU.ofTy T.erase)

/-- The same at the top, with no premise. -/
abbrev MarkedImageTopW : Type :=
  {s : Sig} → (Γ : RuleAudit.GCtx s) → (e : Coverage.GTm s) → (T : RuleAudit.GTy s) →
    (D : EmptyC.F1etop Γ e T) → (Δ : SealSource.SCl s) →
    STyw (PDotU.ofCtx Γ.erase) (ofSCl Δ) (PDotU.ofTm D.img) (PDotU.ofTy T.erase)

/-- **Image safety in the candidate**: the two halves of the accepted `SafeImage`, over the
candidate reduction, annotated calculus and machine. -/
def SafeImageW (t : Tm []) (T : Ty []) : Prop :=
  (∀ {c : Conf}, Reds ⟨[], .nil, t⟩ c →
    (NormForm c.tm ∨ ∃ c', Step c c') ∧ (∀ p, c.tm = .path p → PathSafe c.store p)) ∧
  (∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a T ∧ a.erase = t ∧
    ∀ {c : Conf}, Reds ⟨[], .nil, t⟩ c →
      ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
        MSteps (Cfg.init a) st ρ ∧ Ok st (T.rename ρ) ∧ st.erase = c)

/-- Closed image safety, in the candidate, of every accepted closed marked derivation. -/
def MarkedSafeW : Prop :=
  ∀ (e : Coverage.GTm []) (T : RuleAudit.GTy []) (D : EmptyC.F1etop .nil e T),
    SafeImageW (PDotU.ofTm D.img) (PDotU.ofTy T.erase)

/-! ## 4. Regressions -/

/-- A closed accepted program in the candidate: typed for **every candidate** claim environment,
as the accepted `ClosedGainE.typed` is for every accepted one, and safe in both halves. -/
structure ClosedW (P : PDot.Source.Tm []) (R : PDot.Source.Ty []) : Type where
  typed : (Δ : SCl []) → STyw .nil Δ (PDotU.ofTm P) (PDotU.ofTy R)
  safe : SafeImageW (PDotU.ofTm P) (PDotU.ofTy R)

/-- An accepted open interface under `o` in the candidate: for **every candidate** context and
claim environment of the scope of `o`, as the accepted `paper_open_typed`,
`paperD_open_typed`, `reg_fig2_open_typed` and `Fig2C.diag_open_typed` are for every accepted
one. -/
abbrev OpenW (t : PDot.Source.Tm Fig2Q.Module.So) (R : PDot.Source.Ty Fig2Q.Module.So) : Type :=
  (G : Ctx Fig2Q.Module.So) → (Δ : SCl Fig2Q.Module.So) →
    STyw G Δ (PDotU.ofTm t) (PDotU.ofTy R)

/-- **The retained image** of a closed accepted typing: for every frozen claim environment, at
its embedding.  What `TargetRetentionW` gives (`regressionImages_of`). -/
abbrev ClosedImageW (P : PDot.Source.Tm []) (R : PDot.Source.Ty []) : Type :=
  (Δ : SealSource.SCl []) → STyw .nil (ofSCl Δ) (PDotU.ofTm P) (PDotU.ofTy R)

/-- The retained image of an accepted open interface: for every frozen context and claim
environment, at their embeddings. -/
abbrev OpenImageW (t : PDot.Source.Tm Fig2Q.Module.So) (R : PDot.Source.Ty Fig2Q.Module.So) :
    Type :=
  (G : PDot.Source.Ctx Fig2Q.Module.So) → (Δ : SealSource.SCl Fig2Q.Module.So) →
    STyw (PDotU.ofCtx G) (ofSCl Δ) (PDotU.ofTm t) (PDotU.ofTy R)

/-- **The regressions**: the seven accepted programs, both empty-module variants, the four open
interfaces and the diagnostic run of GDOT-78. -/
structure RegressionsW : Type where
  list : ClosedW ListIface.prog ListIface.Elt
  cyc : ClosedW SealSourceOld.Examples.cyc_prog .top
  ret : ClosedW NestedValues.Interface.ret_prog .top
  mod : ClosedW CovOpen.Module.prog (CovOpen.Module.R : RuleAudit.GTy []).erase
  caller : ClosedW ReachSubst.P .top
  fig2 : ClosedW Fig2Q.Figure2.progFS .top
  diag : ClosedW Fig2Q.Module.progS .top
  paper : ClosedW EmptyQ.progPaperS .top
  paperD : ClosedW EmptyQ.progPaperD .top
  fig2Open : OpenW Fig2Q.Figure2.innerFS (.mu Fig2Q.Figure2.IP0)
  diagOpen : OpenW Fig2Q.Figure2.innerS .top
  paperOpen : OpenW EmptyQ.innerPaperS (.mu Fig2Q.Figure2.IP0)
  paperDOpen : OpenW EmptyQ.innerPaperD .top
  diagRun : Reds (PDotU.ofConf ⟨[], .nil, EmptyQ.progPaperD⟩)
    (PDotU.ofConf ⟨Fig2Q.Module.Sp, EmptyC.γD, EmptyQ.emptyT⟩)

/-- **The retained images of the regressions**: the accepted typings of the nine closed programs
and of the four open interfaces, embedded. -/
structure RegressionImagesW : Type where
  list : ClosedImageW ListIface.prog ListIface.Elt
  cyc : ClosedImageW SealSourceOld.Examples.cyc_prog .top
  ret : ClosedImageW NestedValues.Interface.ret_prog .top
  mod : ClosedImageW CovOpen.Module.prog (CovOpen.Module.R : RuleAudit.GTy []).erase
  caller : ClosedImageW ReachSubst.P .top
  fig2 : ClosedImageW Fig2Q.Figure2.progFS .top
  diag : ClosedImageW Fig2Q.Module.progS .top
  paper : ClosedImageW EmptyQ.progPaperS .top
  paperD : ClosedImageW EmptyQ.progPaperD .top
  fig2Open : OpenImageW Fig2Q.Figure2.innerFS (.mu Fig2Q.Figure2.IP0)
  diagOpen : OpenImageW Fig2Q.Figure2.innerS .top
  paperOpen : OpenImageW EmptyQ.innerPaperS (.mu Fig2Q.Figure2.IP0)
  paperDOpen : OpenImageW EmptyQ.innerPaperD .top

/-! ## 5. The applications -/

open OptQ (modP modPrecP progOptP clientNoneP clientSomeP E hoptionTSing hoptionModTConcrBody
  hoptionModTInvBody hoptionModT v0 OptRunNone OptRunSome)

/-- **The fixed targets in the candidate.** -/
structure OptTargetW : Type where
  /-- The module at its precise body. -/
  modPrecise : (Δ : SCl []) → STyw .nil Δ (.val modP) (.mu modPrecP)
  /-- At the artifact's concrete interface. -/
  modConcr : (Δ : SCl []) → STyw .nil Δ (.val modP) (.mu (E hoptionModTConcrBody))
  /-- At the intermediate interface, with the union as the upper bound of `Option`. -/
  modInv : (Δ : SCl []) → STyw .nil Δ (.val modP) (.mu (E (hoptionModTInvBody v0)))
  /-- At the exported interface. -/
  modExport : (Δ : SCl []) → STyw .nil Δ (.val modP) (E hoptionModT)
  /-- **The linking variant, open**: the frozen inner target under `o` declared at the erased
  export, at the full interface `μ(p. IP0)`, for every candidate claim environment. -/
  linkOpen : (Δ : SCl Fig2Q.Module.So) →
    STyw (Ctx.nil.cons (E hoptionModT)) Δ (PDotU.ofTm EmptyQ.innerPaperS)
      (PDotU.ofTy (.mu Fig2Q.Figure2.IP0))
  link : (Δ : SCl []) → STyw .nil Δ progOptP .top
  clientNone : (Δ : SCl []) → STyw .nil Δ clientNoneP .top
  clientSome : (Δ : SCl []) → STyw .nil Δ clientSomeP .top
  safeModPrecise : SafeImageW (.val modP) (.mu modPrecP)
  safeModExport : SafeImageW (.val modP) (E hoptionModT)
  safeLink : SafeImageW progOptP .top
  safeNone : SafeImageW clientNoneP .top
  safeSome : SafeImageW clientSomeP .top
  runNone : OptRunNone
  runSome : OptRunSome

/-! ## 6. How the contracts fit, checked

Small consequences between the contracts and the accepted results.  None proves an open
obligation: each takes the open obligations it needs as hypotheses. -/

theorem ofSCl_empty {s : Sig} : ofSCl (SealSource.SCl.empty : SealSource.SCl s) = SCl.empty := by
  funext p A
  rfl

/-- Image safety of a closed candidate typing, from the general contracts. -/
theorem safeImage_of (g : GeneralW) {t : Tm []} {T : Ty []} (d : STyw .nil SCl.empty t T) :
    SafeImageW t T :=
  ⟨fun hc => g.safety d hc, g.lifting d⟩

/-- A closed regression from its typing and the general contracts. -/
def ClosedW.ofTyped (g : GeneralW) {P : PDot.Source.Tm []} {R : PDot.Source.Ty []}
    (typed : (Δ : SCl []) → STyw .nil Δ (PDotU.ofTm P) (PDotU.ofTy R)) : ClosedW P R :=
  ⟨typed, safeImage_of g (typed SCl.empty)⟩

/-- **The marked images from retention**: `MarkedImageW` from `TargetRetentionW` and the accepted
coverage of GDOT-78, `EmptyC.contractsE.c1g`. -/
def markedImage_of (r : TargetRetentionW) : MarkedImageW :=
  fun Γ u Θ e T D G Δ hI => r.tm (EmptyC.contractsE.c1g Γ u Θ e T D G Δ hI)

/-- The same at the top, from `EmptyC.contractsE.c1`. -/
def markedImageTop_of (r : TargetRetentionW) : MarkedImageTopW :=
  fun Γ e T D Δ => r.tm (EmptyC.contractsE.c1 Γ e T D Δ)

/-- Closed image safety of every accepted closed marked derivation, in the candidate, from the
general contracts and retention. -/
theorem markedSafe_of (g : GeneralW) (r : TargetRetentionW) : MarkedSafeW := by
  intro e T D
  have h := markedImageTop_of r .nil e T D SealSource.SCl.empty
  rw [ofSCl_empty] at h
  exact safeImage_of g h

/-- **The retained images of the regressions, from retention** and the accepted typings of
GDOT-78 (the open diagnostic through the frozen inclusion `EmptyC.targetRetention.fromO`). -/
def regressionImages_of (r : TargetRetentionW) : RegressionImagesW where
  list := fun Δ => r.tm (EmptyC.reg_list_gain.typed Δ)
  cyc := fun Δ => r.tm (EmptyC.reg_cyc_gain.typed Δ)
  ret := fun Δ => r.tm (EmptyC.reg_ret_gain.typed Δ)
  mod := fun Δ => r.tm (EmptyC.reg_mod_gain.typed Δ)
  caller := fun Δ => r.tm (EmptyC.reg_caller_gain.typed Δ)
  fig2 := fun Δ => r.tm (EmptyC.reg_fig2_gain.typed Δ)
  diag := fun Δ => r.tm (EmptyC.reg_diag_gain.typed Δ)
  paper := fun Δ => r.tm (EmptyC.paper_gain.typed Δ)
  paperD := fun Δ => r.tm (EmptyC.paperD_gain.typed Δ)
  fig2Open := fun G Δ => r.tm (EmptyC.reg_fig2_open_typed G Δ)
  diagOpen := fun G Δ => r.tm (EmptyC.targetRetention.fromO (Fig2C.diag_open_typed G Δ))
  paperOpen := fun G Δ => r.tm (EmptyC.paper_open_typed G Δ)
  paperDOpen := fun G Δ => r.tm (EmptyC.paperD_open_typed G Δ)

/-- Runs of the pinned reduction, in the candidate, from the reduction retention of GDOT-79. -/
theorem reds_of (h : OptQ.RedRetentionU) {c c' : PDot.Source.Conf}
    (hr : PDot.Source.Reds c c') : Reds (PDotU.ofConf c) (PDotU.ofConf c') := by
  induction hr with
  | refl => exact .refl
  | step hs _ ih =>
      obtain ⟨ρ, hρ⟩ := hs
      exact .step (show Step (PDotU.ofConf _) (PDotU.ofConf _) from ⟨ρ, h hρ⟩) ih

/-- **The diagnostic run of GDOT-78 in the candidate**, from the reduction retention and the
accepted `EmptyC.diagRun`. -/
theorem diagRun_of (h : OptQ.RedRetentionU) :
    Reds (PDotU.ofConf ⟨[], .nil, EmptyQ.progPaperD⟩)
      (PDotU.ofConf ⟨Fig2Q.Module.Sp, EmptyC.γD, EmptyQ.emptyT⟩) :=
  reds_of h EmptyC.diagRun

/-- **The open linking interface is an instance of a regression**: the full open interface of
the empty-module variant, at the context that declares `o` at the erased export. -/
def linkOpen_of (R : RegressionsW) (Δ : SCl Fig2Q.Module.So) :
    STyw (Ctx.nil.cons (E hoptionModT)) Δ (PDotU.ofTm EmptyQ.innerPaperS)
      (PDotU.ofTy (.mu Fig2Q.Figure2.IP0)) :=
  R.paperOpen _ Δ

/-- **What is checked of the applications here**: the two runs, with their distinct outcomes;
the some run returns the stored payload (`OptRun.lean`). -/
theorem runs_checked : OptRunNone ∧ OptRunSome := ⟨OptQ.runNone, OptQ.runSome⟩

/-! ## The whole first step -/

/-- **The target-side step**: its general contracts, its direct obligations, retention from the
frozen judgments and of every accepted marked image, the regressions and the applications.  The
raw and reduction retention obligations of GDOT-79 are kept unchanged (`OptContracts.lean`); they
are different obligations from `retention` and from `marked`.

Not in this record, by design: membership of the fixed programs in a marked family, agreement of
their images with a translation, readback, and the inclusion of `F1e` in a marked family over the
union syntax with equal images.  They belong to the source step and to its own statement review. -/
structure TargetStepW : Type where
  general : GeneralW
  direct : DirectW
  retention : TargetRetentionW
  raw : OptQ.RawRetentionU
  red : OptQ.RedRetentionU
  redBack : OptQ.RedReflectionU
  marked : MarkedImageW
  markedTop : MarkedImageTopW
  markedSafe : MarkedSafeW
  regressions : RegressionsW
  applications : OptTargetW

end OptW

#print axioms OptW.runs_checked
#print axioms OptW.ofSCl_empty
#print axioms OptW.safeImage_of
#print axioms OptW.markedSafe_of
#print axioms OptW.reds_of
#print axioms OptW.diagRun_of

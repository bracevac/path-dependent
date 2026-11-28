import EmptyObj.Image
import EmptyObj.Run
import EmptyObj.Annotated

/-!
# The closed inhabitant of the candidate contracts, and its applications (GDOT-78, new)

* `contractsE : EmptyC.ContractsE`: **all 24 fields, with no parameter**.  The ten changed
  fields are proved in `EmptyObj/Target.lean`, `Terms.lean`, `Image.lean`, at the reviewed
  types; the other fourteen are the accepted inhabitants of the record of GDOT-74, rebuilt in
  this environment, as `ContractsE.ofOpen` takes them.
* **The fixed variants, through the record**: `paper_gain`, `paperD_gain` (typing in the
  candidate target, translation relation, readback, image safety, four separate fields);
  `paper_open_typed`, the unchanged interface `μ(p. IP0)` in **every** context of the pinned
  syntax for `o` and every claim environment; `paperD_open_typed`; `diagSafe : DiagSafe`,
  beside the unchanged `diagRun : DiagRun`; and the two together, `diagLifted`: the annotated
  run of the diagnostic variant ends in a configuration that erases to the empty literal in
  the store of `diagRun`.
* **The empty literal, through the record**: at `μ(x. ⊤)` (`emptyLit_gain`), at `⊤`
  (`emptyTop_gain`), and let-bound (`letEmpty_gain`).  The direct results of
  `EmptyObj/Annotated.lean` (`emptySafe`, `letEmpty_safe`) are other proofs of two of these.
* **The seven accepted programs, through the record**, at their existing sources, images and
  result types: the list client, the cyclic method, the nested returned object, the small
  opened-self module, the caller, the full adaptation and its diagnostic.

Nothing here is an image theorem about a stored or an opened empty object: the candidate
family has none (`f1e_noEmptyMember`).
-/

namespace EmptyC

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Conf Reds)
open CoPDotProbe (PRel)
open CoPDotAnn
open CoPDotEval (SealTab)
open CoPDotMach
open CoPDotBridge
open SealPaths
open SealStore
open SealSource
open RuleAudit
open Coverage
open CovAnd
open CovOpen
open Coverage.Instances (ctxStrip_refl)
open Fig2Q.Module
open Fig2Q.Figure2
open Fig2C
open EmptyQ

/-! ## The record -/

/-- **The closed inhabitant of `ContractsE`.** -/
def contractsE : ContractsE :=
  ContractsE.ofOpen EmptyP.tElab EmptyP.tAdm EmptyP.tSafety EmptyP.tLift EmptyP.c1e EmptyP.c1ge
    EmptyP.c1gMe EmptyP.c2e EmptyP.c2Re EmptyP.c3e

/-! ## The fixed variants -/

/-- **The full adaptation with the empty constructor body, closed.** -/
def paper_gain : ClosedGainE progPaperS .top gProgPaper := paperClosed.gain contractsE

/-- **The diagnostic variant, closed.** -/
def paperD_gain : ClosedGainE progPaperD .top gProgPaperD := paperDiagClosed.gain contractsE

/-- **The unchanged abstract interface of the variant, in the candidate target, in every
context of the pinned syntax for `o`** and every claim environment. -/
def paper_open_typed (G : Ctx So) (Δ : SCl So) : STye G Δ innerPaperS (.mu IP0) := by
  have h := (paperOpen (ctxOf G).1).typed contractsE.c1 Δ
  rw [(ctxOf G).2] at h
  exact h

/-- **The diagnostic variant under `o`, in every context of the pinned syntax for `o`**, at
`⊤`. -/
def paperD_open_typed (G : Ctx So) (Δ : SCl So) : STye G Δ innerPaperD .top := by
  have h := (paperDiagOpenAt (ctxOf G).1).toIn.typed contractsE.c1 Δ
  rw [(ctxOf G).2] at h
  exact h

/-- **`DiagSafe`**: the diagnostic variant is safe.  Its run is `diagRun`: it calls
`symbols.fresh`, then `types.newTypeTop`, and ends at the empty literal. -/
theorem diagSafe : DiagSafe := paperD_gain.safe

/-- The closed variant is safe. -/
theorem paperSafe : SafeImage progPaperS .top := paper_gain.safe

/-- **The diagnostic run, lifted.**  `DiagSafe` and `DiagRun` together: one admissible
annotation of the diagnostic variant, fixed before the run, has an annotated run to a
configuration that is well formed at `⊤` and whose erasure is the end of `diagRun`: the store
with `o` and `pcore`, and the empty literal. -/
theorem diagLifted :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = progPaperD ∧
      ∃ (st : Cfg Sp) (ρ : Rename [] Sp),
        MSteps (Cfg.init a) st ρ ∧ Ok st ((.top : Ty []).rename ρ) ∧
          st.erase = ⟨Sp, γD, emptyT⟩ := by
  obtain ⟨a, ha, he, hl⟩ := diagSafe.2
  obtain ⟨st, ρ, hm, hok, hst⟩ := hl diagRun
  exact ⟨a, ha, he, st, ρ, hm, hok, hst⟩

/-! ## The empty literal -/

/-- **The empty literal at `μ(x. ⊤)`, through the record.** -/
def emptyLit_gain : ClosedGainE (emptyT : Tm []) (.mu .top) (.tv (.obj .nil)) :=
  (emptyLitAt GCtx.nil).toIn.gain contractsE

/-- The empty object at `⊤`: the added rule at the subsumption `μ(x. ⊤) <: ⊤`. -/
def D_emptyTop : F1etop GCtx.nil (.tv (.obj .nil)) .top := .objEmpty (.ofO .top)

/-- **The empty literal at `⊤`, through the record.** -/
def emptyTop_gain : ClosedGainE (emptyT : Tm []) .top (.tv (.obj .nil)) :=
  (⟨D_emptyTop, rfl⟩ : MemberAtE GCtx.nil (.tv (.obj .nil)) .top emptyT).toIn.gain contractsE

/-- `let x = ν{} in x`, as a marked derivation: the ordinary `let` over the added rule.  The
bound variable is declared at `μ(x. ⊤)`. -/
def D_letEmpty :
    F1etop GCtx.nil (letE (.tv (.obj .nil)) (.tv (.var .here))) (.mu .top) :=
  .lett (T₁ := .mu .top) (T₂ := .mu .top) .nil
    (.path (p := .var .here) (.var rfl rfl))
    (.objEmpty (.ofO .refl))

theorem D_letEmpty_img : D_letEmpty.img = .lett emptyT (.path (.var .here)) := rfl

/-- **The let-bound empty object, through the record**: the program allocates the empty
literal. -/
def letEmpty_gain :
    ClosedGainE (.lett emptyT (.path (.var .here))) (.mu .top)
      (letE (.tv (.obj .nil)) (.tv (.var .here))) :=
  (⟨D_letEmpty, D_letEmpty_img⟩ :
    MemberAtE GCtx.nil (letE (.tv (.obj .nil)) (.tv (.var .here))) (.mu .top)
      (.lett emptyT (.path (.var .here)))).toIn.gain contractsE

/-! ## The seven accepted programs, through the record -/

/-- The list client. -/
def reg_list_gain : ClosedGainE ListIface.prog ListIface.Elt Bench.LW.progE :=
  (⟨Bench.LW.progE, Bench.LW.R0, inclETop CovOpen.D_list_o, reg_list, CovOpen.D_list_o_result⟩ :
    MemberInE GCtx.nil ListIface.prog ListIface.Elt).gain contractsE

/-- The cyclic method. -/
def reg_cyc_gain :
    ClosedGainE SealSourceOld.Examples.cyc_prog .top Coverage.Instances.cyc_e :=
  (⟨inclETop CovOpen.D_cyc_o, reg_cyc⟩ :
    MemberAtE GCtx.nil Coverage.Instances.cyc_e .top SealSourceOld.Examples.cyc_prog).toIn.gain
      contractsE

/-- The nested returned object. -/
def reg_ret_gain :
    ClosedGainE NestedValues.Interface.ret_prog .top Coverage.Instances.ret_e :=
  (⟨inclETop CovOpen.D_ret_o, reg_ret⟩ :
    MemberAtE GCtx.nil Coverage.Instances.ret_e .top NestedValues.Interface.ret_prog).toIn.gain
      contractsE

/-- The small opened-self module of GDOT-73, at its erased interface. -/
def reg_mod_gain :
    ClosedGainE CovOpen.Module.prog (CovOpen.Module.R : GTy []).erase CovOpen.Module.srcE :=
  (⟨inclETop CovOpen.Module.D_mod, reg_mod⟩ :
    MemberAtE GCtx.nil CovOpen.Module.srcE CovOpen.Module.R CovOpen.Module.prog).toIn.gain
      contractsE

/-- The caller: the exact `ReachSubst.P`, at `⊤`. -/
def reg_caller_gain : ClosedGainE ReachSubst.P .top CovOpen.Caller.callerE :=
  (⟨inclETop CovOpen.Caller.D_caller, reg_caller⟩ :
    MemberAtE GCtx.nil CovOpen.Caller.callerE .top ReachSubst.P).toIn.gain contractsE

/-- The full module adaptation. -/
def reg_fig2_gain : ClosedGainE progFS .top gProgF :=
  (⟨inclETop Fig2C.D_fig2, reg_fig2⟩ : MemberAtE GCtx.nil gProgF .top progFS).toIn.gain
    contractsE

/-- Its diagnostic. -/
def reg_diag_gain : ClosedGainE progS .top gProg :=
  (⟨inclETop Fig2C.D_diag, reg_diag⟩ : MemberAtE GCtx.nil gProg .top progS).toIn.gain contractsE

/-- The full open interface of the accepted adaptation, in the candidate target, in every
context of the pinned syntax for `o`: the accepted derivation, included. -/
def reg_fig2_open_typed (G : Ctx So) (Δ : SCl So) : STye G Δ innerFS (.mu IP0) := by
  have h := contractsE.c1 (ctxOf G).1 gInnerF (.mu gIP0)
    (inclETop (Fig2C.innerD0 (ctxOf G).1 Av.none GCl.empty)) Δ
  rw [inclETop_img, Fig2C.innerD0_img, (ctxOf G).2] at h
  exact h

end EmptyC

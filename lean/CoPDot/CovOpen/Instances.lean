import CovOpen.Caller

/-!
# Structural instances and the retained programs (GDOT-73, new)

**Closed inhabitants of the four structural contracts, and the three accepted program
derivations in the new fragment.  No general coverage contract and no target-safety contract
is inhabited here.**

* `targetInclusion : TargetInclusion`, `rawInclusion : RawInclusion`,
  `sourceFidelity : SourceFidelity`, `inclusion : Inclusion`: the structural maps of
  `CovOpen/Target.lean`, `Raw.lean`, `Marked.lean`, `Include.lean`.
* `c1gOPo`, `c1gOSo`, `c1gNPo`, `c1gNSo`, `c1gJo`, `r1o`, `r2o`, `r2₀o`: the **accepted**
  inhabitants of the contracts whose types are the accepted ones.  They are about families
  that this project does not change.
* `D_list_o`, `D_cyc_o`, `D_ret_o`: the accepted derivations of the list client, of the
  cyclic-method program and of the nested returned cyclic object, **through the inclusion**:
  the same gDOT terms and types, and the same images (`D_list_o_img`, `D_cyc_o_img`,
  `D_ret_o_img`).  Each forgets to the raw inclusion of the transcribed derivation of the
  accepted one.
* `list_typed_o`, `cyc_typed_o`, `ret_typed_o`: the three programs are typed by the extended
  target, **from the accepted typings** of `probes/coverage-and-proof` and the total inclusion
  `sincl`.  These are not instances of `C1o`, which is not proved.  Their accepted
  correspondence, recovery and `SafeImage` (`CovAndProof/Instances.lean`) are statements about
  the programs and are unchanged.
* `listTypedO` … : the same consequences **from the new general contracts**, as maps; none is
  applied, because `C1o`, `C2o`, `C2Ro`, `C3o` have no inhabitant here.
* `image_strict`: every image of a closed top-level F1∧ derivation is an image of the new
  fragment, and the caller is an image of the new fragment and of no F1∧ derivation.
-/

namespace CovOpen

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovAnd

/-! ## The structural contracts -/

/-- **T-incl and T-ginc**, closed. -/
def targetInclusion : TargetInclusion where
  sty := sincl
  sdef := sinclDef
  sdefs := sinclDefs
  ssub := sinclSub
  gty := gincl
  gdef := ginclDef
  gdefs := ginclDefs
  gsub := ginclSub

/-- **S-raw**, closed. -/
def rawInclusion : RawInclusion where
  path := rawPath
  sub := rawSub
  typ := rawTyp
  dms := rawDms
  dm := rawDm

/-- **S-forget**, closed. -/
def sourceFidelity : SourceFidelity where
  ip := IP.forget
  is := IS.forget
  isp := ISp.forget
  iterm := IF.forget
  imems := IMems.forget
  f1 := F1o.forget
  mems := Memso.forget

/-- **S-incl**, closed, with the image, declaration, definition and sealing equations and the
agreement of forgetting with the raw inclusion. -/
def inclusion : Inclusion where
  f1 := inclF1
  mems := inclMems
  img := inclF1_img
  decs := inclMems_decs
  defs := inclMems_defs
  tree := inclMems_tree
  forgetF1 := inclF1_forget
  forgetMems := inclMems_forget

/-! ## The contracts whose types are the accepted ones -/

def c1gOPo : C1gOPo := CovAndProof.c1gOPa
def c1gOSo : C1gOSo := CovAndProof.c1gOSa
def c1gNPo : C1gNPo := CovProof.c1gNP
def c1gNSo : C1gNSo := CovProof.c1gNS
def c1gJo : C1gJo := CovProof.c1gJ
theorem r1o : R1o := CovProof.r1
theorem r2o : R2o := CovProof.r2
theorem r2₀o : R2₀o := CovProof.r2₀

/-! ## The three accepted programs, through the inclusion -/

/-- The derivation of the list client in the new fragment: the gDOT term and type of
GDOT-69. -/
def D_list_o : F1otop GCtx.nil Bench.LW.progE Bench.LW.R0 := inclTop CovAnd.D_list_a

/-- The derivation of the cyclic-method program in the new fragment. -/
def D_cyc_o : F1otop GCtx.nil Coverage.Instances.cyc_e .top := inclTop CovAnd.D_cyc_a

/-- The derivation of the nested returned cyclic object in the new fragment. -/
def D_ret_o : F1otop GCtx.nil Coverage.Instances.ret_e .top := inclTop CovAnd.D_ret_a

/-- **Its image is the accepted list client.** -/
theorem D_list_o_img : D_list_o.img = ListIface.prog :=
  (inclTop_img CovAnd.D_list_a).trans CovAnd.D_list_a_img

/-- **Its image is the accepted cyclic-method program.** -/
theorem D_cyc_o_img : D_cyc_o.img = SealSourceOld.Examples.cyc_prog :=
  (inclTop_img CovAnd.D_cyc_a).trans CovAnd.D_cyc_a_img

/-- **Its image is the accepted program of the nested returned cyclic object.** -/
theorem D_ret_o_img : D_ret_o.img = NestedValues.Interface.ret_prog :=
  (inclTop_img CovAnd.D_ret_a).trans CovAnd.D_ret_a_img

/-- The erased result type of the list client is the accepted one. -/
theorem D_list_o_result : (Bench.LW.R0 : GTy []).erase = ListIface.Elt :=
  CovAnd.listWitness.result_eq

/-- Each forgets to the raw inclusion of the transcribed derivation of the accepted one. -/
theorem D_list_o_forget : D_list_o.forget = rawTyp CovAnd.D_list_a.forget :=
  inclF1_forget CovAnd.D_list_a

theorem D_cyc_o_forget : D_cyc_o.forget = rawTyp CovAnd.D_cyc_a.forget :=
  inclF1_forget CovAnd.D_cyc_a

theorem D_ret_o_forget : D_ret_o.forget = rawTyp CovAnd.D_ret_a.forget :=
  inclF1_forget CovAnd.D_ret_a

/-! ### Typed by the extended target, from the accepted typings -/

/-- The list client in the extended target, at its exact result type, in every claim
environment: the accepted `CovAndProof.list_typed`, included. -/
def list_typed_o (Δ : SCl []) : STyo Ctx.nil Δ ListIface.prog ListIface.Elt :=
  sincl (CovAndProof.list_typed Δ)

/-- The cyclic-method program in the extended target: the accepted `cyc_typed`, included. -/
def cyc_typed_o (Δ : SCl []) : STyo Ctx.nil Δ SealSourceOld.Examples.cyc_prog .top :=
  sincl (CovAndProof.cyc_typed Δ)

/-- The nested returned cyclic object in the extended target: the accepted `ret_typed`,
included. -/
def ret_typed_o (Δ : SCl []) : STyo Ctx.nil Δ NestedValues.Interface.ret_prog .top :=
  sincl (CovAndProof.ret_typed Δ)

/-! ### From the general contracts of the new fragment: maps only -/

/-- The list client typed by the extended target, **from `C1o`**. -/
def listTypedO (c1 : C1o) (Δ : SCl []) : STyo Ctx.nil Δ ListIface.prog ListIface.Elt := by
  rw [← D_list_o_img, ← D_list_o_result]
  exact c1 .nil _ _ D_list_o Δ

/-- The cyclic-method program typed by the extended target, **from `C1o`**. -/
def cycTypedO (c1 : C1o) (Δ : SCl []) : STyo Ctx.nil Δ SealSourceOld.Examples.cyc_prog .top := by
  rw [← D_cyc_o_img]
  exact c1 .nil _ _ D_cyc_o Δ

/-- The nested returned cyclic object typed by the extended target, **from `C1o`**. -/
def retTypedO (c1 : C1o) (Δ : SCl []) : STyo Ctx.nil Δ NestedValues.Interface.ret_prog .top := by
  rw [← D_ret_o_img]
  exact c1 .nil _ _ D_ret_o Δ

/-- `SafeImage` of the list client **from `C3o`**. -/
theorem listSafeO (c3 : C3o) : SafeImage ListIface.prog ListIface.Elt := by
  rw [← D_list_o_img, ← D_list_o_result]
  exact c3 _ _ D_list_o

/-- `SafeImage` of the cyclic-method program **from `C3o`**. -/
theorem cycSafeO (c3 : C3o) : SafeImage SealSourceOld.Examples.cyc_prog .top := by
  rw [← D_cyc_o_img]
  exact c3 _ _ D_cyc_o

/-- `SafeImage` of the nested returned cyclic object **from `C3o`**. -/
theorem retSafeO (c3 : C3o) : SafeImage NestedValues.Interface.ret_prog .top := by
  rw [← D_ret_o_img]
  exact c3 _ _ D_ret_o

/-- The caller typed by the extended target at `⊤`, **from `C1o`** and the caller witness of
`CovOpen/Caller.lean`. -/
def callerTypedO (c1 : C1o) (Δ : SCl []) : STyo Ctx.nil Δ ReachSubst.P .top := by
  rw [← Caller.D_caller_img]
  exact c1 .nil _ _ Caller.D_caller Δ

/-- The accepted typing of the caller, in the extended target: `ReachSubst.P_typed`,
included.  Not an instance of `C1o`. -/
def caller_typed_o : STyo Ctx.nil SCl.empty ReachSubst.P .top := sincl ReachSubst.P_typed

/-! ## The image sets of the two fragments, at closed top-level derivations -/

/-- **Every image of F1∧ is an image of the new fragment, and one image of the new fragment is
no image of F1∧**: the caller.  The first part is the inclusion with its image equation; the
second is the caller witness of `CovOpen/Caller.lean` against the accepted
`CovAndProof.callerBoundary`.  A statement about the two sets of images of closed top-level
derivations; it says nothing about the accepted fragment `F1`. -/
theorem image_strict :
    (∀ (e : GTm []) (T : GTy []) (D : F1atop GCtx.nil e T),
      ∃ D' : F1otop GCtx.nil e T, D'.img = D.img) ∧
    (∃ (e : GTm []) (T : GTy []) (D : F1otop GCtx.nil e T),
      ∀ (e' : GTm []) (T' : GTy []) (D' : F1atop GCtx.nil e' T'), D'.img ≠ D.img) :=
  ⟨fun _ _ D => ⟨inclTop D, inclTop_img D⟩,
    ⟨_, _, Caller.D_caller, fun e' T' D' h =>
      CovAndProof.callerBoundary e' T' D' (h.trans Caller.D_caller_img)⟩⟩

end CovOpen

import ConditionalStep.Step

/-!
# The common interface on the accepted examples, and its limits (GDOT-59, new)

**The chain of GDOT-55 through the one interface.**

```text
let y = (let z = (let h = λ(v : ⊤). v in h f) in z) in y        cIn        rdy1 : letFn
  ⟼  let y = (let z = h f in z) in y          cOut1      rdy2 : decl
  ⟼  let y = (let z = f in z) in y            cOut2      rdy3 : letPath
  ⟼  let y = f in y                           cOut3      rdy4 : letPath
  ⟼  f                                        cOut4      rdy5 : path;  no step
```

* `rdyk` is the witness of step `k`, and `outk = stepOut _ rdyk s_stepk` the returned record.
* `outk_eq`: the returned record is the store `stA3` and the accepted output `cOutk`, in the
  context and claims of that store.
* **The store certificate and the term certificate of step `k + 1` are the fields `fn` and
  `tm` of `outk`**, moved along `outk_eq` (`in2_fn`, `in2_tm`, and so on).  No certificate of
  an earlier project is an input of a later step.
* `out4_typing`, `out4_dcl`: the final typing is the accepted `cOut4`, with `dclTy`.
  `rdy5`, `chain_end`: the final term is a path; the witness is the terminal one and there is
  no step.

**A call through one comparison of function types** (`rdyFF`, `outFF`, `outFF_eq`): the
accepted `ffCall`, `f f` in `stP2`, with the function typing one comparison above the variable
rule.  The returned record is the accepted output `ffOut`.

**One call, two witnesses** (`ovCall` of GDOT-57, `i f` in the store with `i`).
`rdyOvD` is the declared-type witness and `rdyOvC` the comparison witness; every condition of
each is proved.  `outOvD`, `outOvC`: the two returned records, for the same step.
`ovD_form`, `ovC_form`: the two computed outputs.  **`ov_outs_ne`: they are different
derivations.**  So the case is a choice, and it is part of the data.  No priority is set.

**The limits.**  A witness is asked afresh at each step.

* `selLet_not_ready`: the `let` of GDOT-58 with `cOutI` around the introduction rule has **no
  witness**: every constructor is excluded, the allocation one because the condition on the
  comparisons around the introduction rule fails.  Its computed output is not certified
  (`selOut_not_tm`, accepted), and a typing of the same reduct is (`selAlt_tm`, accepted).
  `sel_scope` states the three facts side by side; they are different facts.
* `ctlLet_not_ready`: the control of GDOT-58 has no witness either, for the same condition,
  **and its computed output is certified** (`ctlOut_tm`, accepted).  `ctl_scope`.  So the
  absence of a witness is not the absence of a certificate of the output.
* `rdyO`, `outO`, `outO_eq`: the derivation `oIn2` of GDOT-55 has a witness, and the returned
  record is the certified `oOut2`.  `oOut2_not_ready`: **that output has no witness**, with
  the certificate that the step returned: its base is a `let` of a path whose comparison
  `cResI` is not in the spine class.  `o_scope`.

No statement is made that a term has no typing, and none is a failure of safety.
-/

namespace ConditionalStep

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl LStep Lookups)
open SealSource
open SelfAlloc (IsPath)
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore
open PreciseSel
open DeclSub
open ClassSubst
open TermClass
open FnStore
open FnAlloc
open DeclCall
open FnCompare
open SubCall
open SubAlloc
open PathLet
open LetInit
open LetAlloc
open LetFrames
open LetDecomp
open StoppedBase
open InitCompare

/-! ## The chain through the one interface -/

/-- **The witness of step 1**: a `let` of a function value. -/
def rdy1 : Ready stP2 cIn cIn_tm :=
  .letFn (rfl : (split cIn).base = innerA) rfl trivial (fun h => False.elim h)

/-- **The returned record of step 1.** -/
def out1 :
    StepOut (Ty.top : Ty ((([] : Sig),x),x)) ⟨_, γA3, prog1⟩
      (Rename.succ : Rename ((([] : Sig),x),x) (((([] : Sig),x),x),x)) :=
  stepOut stP2_fn rdy1 s_step1

/-- **It is the store `stA3` and the accepted output `cOut1`.** -/
theorem out1_eq : out1 = ⟨GA3, ΔA3, stA3, cOut1, xOut1_certs.1, xIn2_tm⟩ := rfl

/-- The store certificate of step 2: the field of the returned record. -/
theorem in2_fn : fnOK stA3 := (congrArg (fun o => fnOK o.store) out1_eq).mp out1.fn

/-- The term certificate of step 2: the field of the returned record. -/
theorem in2_tm : tmOK cOut1 := (congrArg (fun o => tmOK o.typing) out1_eq).mp out1.tm

/-- **The witness of step 2**: a call at the declared function type. -/
def rdy2 : Ready stA3 cOut1 in2_tm :=
  .decl (rfl : (split cOut1).base = .app hA fA) hA_declared (fun _ => ⟨trivial, trivial⟩)

/-- **The returned record of step 2.** -/
def out2 :
    StepOut (Ty.top : Ty (((([] : Sig),x),x),x)) ⟨_, γA3, prog2⟩
      (Rename.id : Rename (((([] : Sig),x),x),x) (((([] : Sig),x),x),x)) :=
  stepOut in2_fn rdy2 s_step2

/-- **It is the store `stA3` and the accepted output `cOut2`.** -/
theorem out2_eq : out2 = ⟨GA3, ΔA3, stA3, cOut2, in2_fn, xIn3_tm⟩ := rfl

theorem in3_fn : fnOK stA3 := (congrArg (fun o => fnOK o.store) out2_eq).mp out2.fn

theorem in3_tm : tmOK cOut2 := (congrArg (fun o => tmOK o.typing) out2_eq).mp out2.tm

/-- **The witness of step 3**: a `let` of a path; the image row from the certificate. -/
def rdy3 : Ready stA3 cOut2 in3_tm :=
  .letPath (rfl : (split cOut2).base = .lett (.path fA) zT)
    (xpath_img cOut2 in3_tm (rfl : (split cOut2).base = .lett (.path fA) zT) rfl)
    (fun _ => ⟨trivial, trivial⟩)

/-- **The returned record of step 3.** -/
def out3 :
    StepOut (Ty.top : Ty (((([] : Sig),x),x),x)) ⟨_, γA3, prog3⟩
      (Rename.id : Rename (((([] : Sig),x),x),x) (((([] : Sig),x),x),x)) :=
  stepOut in3_fn rdy3 s_step3

/-- **It is the store `stA3` and the accepted output `cOut3`.** -/
theorem out3_eq : out3 = ⟨GA3, ΔA3, stA3, cOut3, in3_fn, xIn4_tm⟩ := rfl

theorem in4_fn : fnOK stA3 := (congrArg (fun o => fnOK o.store) out3_eq).mp out3.fn

theorem in4_tm : tmOK cOut3 := (congrArg (fun o => tmOK o.typing) out3_eq).mp out3.tm

/-- **The witness of step 4**: a `let` of a path. -/
def rdy4 : Ready stA3 cOut3 in4_tm :=
  .letPath (rfl : (split cOut3).base = .lett (.path fA) zT)
    (xpath_img cOut3 in4_tm (rfl : (split cOut3).base = .lett (.path fA) zT) rfl)
    (fun _ => ⟨trivial, trivial⟩)

/-- **The returned record of step 4.** -/
def out4 :
    StepOut (Ty.top : Ty (((([] : Sig),x),x),x)) ⟨_, γA3, .path fA⟩
      (Rename.id : Rename (((([] : Sig),x),x),x) (((([] : Sig),x),x),x)) :=
  stepOut in4_fn rdy4 s_step4

/-- **It is the store `stA3` and the accepted final typing `cOut4`.** -/
theorem out4_eq : out4 = ⟨GA3, ΔA3, stA3, cOut4, in4_fn, xIn5_tm⟩ := rfl

theorem in5_fn : fnOK stA3 := (congrArg (fun o => fnOK o.store) out4_eq).mp out4.fn

theorem in5_tm : tmOK cOut4 := (congrArg (fun o => tmOK o.typing) out4_eq).mp out4.tm

/-- **The final typing** is the accepted `cOut4`. -/
theorem out4_typing : HEq out4.typing cOut4 := by
  rw [out4_eq]
  exact HEq.rfl

/-- `dclTy` of the final typing, from the certificate that the last step returned. -/
theorem out4_dcl : dclTy cOut4 := (tmOK_path cOut4).mp in5_tm

/-- **The witness at the end of the chain**: a path. -/
def rdy5 : Ready stA3 cOut4 in5_tm := .path (rfl : (split cOut4).base = .path fA)

/-- **The final term has no step of the pinned reduction.** -/
theorem chain_end {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γA3, .path fA⟩ c' ρ) : False :=
  no_red_path hr

/-! ## A call through one comparison of function types -/

/-- **The witness for the accepted `ffCall`**: the comparison case. -/
def rdyFF : Ready stP2 ffCall ffCall_tm :=
  .cmp (rfl : (split ffCall).base = .app f2 f2) ff_declared (.ty_var ff_declared) .subtyp_top
    .subtyp_refl ffArg .nil rfl rfl trivial (fun _ => trivial) (fun _ => trivial)

/-- **The returned record.** -/
def outFF :
    StepOut (Ty.top : Ty ((([] : Sig),x),x)) ⟨_, γP2, .path f2⟩
      (Rename.id : Rename ((([] : Sig),x),x) ((([] : Sig),x),x)) :=
  stepOut stP2_fn rdyFF ff_step

/-- **It is the unchanged store and the accepted output `ffOut`.** -/
theorem outFF_eq : outFF = ⟨GP2, ΔP2, stP2, ffOut, stP2_fn, ffOut_tm⟩ := rfl

/-! ## One call, two witnesses -/

/-- The call `ovCall` of GDOT-57 is certified. -/
theorem ovCall_tm : tmOK ovCall := ⟨⟨trivial, trivial⟩, imgAt_var _ _⟩

/-- **The declared-type witness for `ovCall`.** -/
def rdyOvD : Ready stI ovCall ovCall_tm :=
  .decl (rfl : (split ovCall).base = .app iI fI) i_declared (fun _ => trivial)

/-- **The comparison witness for the same derivation.** -/
def rdyOvC : Ready stI ovCall ovCall_tm :=
  .cmp (rfl : (split ovCall).base = .app iI fI) i_declared (.ty_var i_declared) .subtyp_refl
    .subtyp_refl iArg .nil rfl rfl trivial (fun _ => trivial) (fun _ => trivial)

/-- The record that the declared-type witness returns at the step `i f ⟼ f`. -/
def outOvD :
    StepOut (TopFun : Ty (((([] : Sig),x),x),x)) ⟨_, γI, .path fI⟩
      (Rename.id : Rename (((([] : Sig),x),x),x) (((([] : Sig),x),x),x)) :=
  stepOut stI_fn rdyOvD i_step

/-- The record that the comparison witness returns at the same step. -/
def outOvC :
    StepOut (TopFun : Ty (((([] : Sig),x),x),x)) ⟨_, γI, .path fI⟩
      (Rename.id : Rename (((([] : Sig),x),x),x) (((([] : Sig),x),x),x)) :=
  stepOut stI_fn rdyOvC i_step

/-- The output of the declared-type case: the argument typing. -/
theorem ovD_form : declPartsOut stI ovCall i_declared = iArg := rfl

/-- The output of the comparison case: the argument typing under the two comparisons. -/
theorem ovC_form :
    cmpWrapOut stI i_declared .subtyp_refl .subtyp_refl iArg .nil
      = .ty_sub (.ty_sub iArg .subtyp_refl) .subtyp_refl := rfl

/-- The typing that the declared-type witness returns. -/
theorem outOvD_typing : HEq outOvD.typing (declPartsOut stI ovCall i_declared) :=
  stepOut_decl_typing stI_fn (rfl : (split ovCall).base = .app iI fI) i_declared
    (fun _ => trivial) i_step

/-- The typing that the comparison witness returns. -/
theorem outOvC_typing :
    HEq outOvC.typing (cmpWrapOut stI i_declared .subtyp_refl .subtyp_refl iArg .nil) :=
  stepOut_cmp_typing stI_fn (rfl : (split ovCall).base = .app iI fI) i_declared
    (.ty_var i_declared) .subtyp_refl .subtyp_refl iArg .nil rfl rfl trivial
    (fun _ => trivial) (fun _ => trivial) i_step

/-- **The two computed outputs are different derivations.** -/
theorem ov_outs_ne :
    declPartsOut stI ovCall i_declared
      ≠ cmpWrapOut stI i_declared .subtyp_refl .subtyp_refl iArg .nil := by
  intro h
  have h₁ : outerRefl (cmpWrapOut stI i_declared .subtyp_refl .subtyp_refl iArg .nil) := by
    rw [ovC_form]
    trivial
  rw [← h, ovD_form] at h₁
  exact h₁

/-! ## The limits -/

/-- **The `let` with `cOutI` around the introduction rule has no witness.** -/
theorem selLet_not_ready : Ready stI selLet selLet_tm → False
  | .path hb => nomatch (show selTm = _ from hb)
  | .fn hb => nomatch (show selTm = _ from hb)
  | .decl hb _ _ => nomatch (show selTm = _ from hb)
  | .cmp hb _ _ _ _ _ _ _ _ _ _ _ => nomatch (show selTm = _ from hb)
  | .letPath hb _ _ => nomatch (show selTm = _ from hb)
  | .letFn hb _ hc _ => by
      have h : selTm = _ := hb
      cases h
      exact sel_not_dcl hc

/-- **Three different facts about it**: no witness; the computed output not certified; a
certified typing of the same reduct. -/
theorem sel_scope : (Ready stI selLet selLet_tm → False) ∧ ¬ tmOK selOut ∧ tmOK selAlt :=
  ⟨selLet_not_ready, selOut_not_tm, selAlt_tm⟩

/-- **The control has no witness either.** -/
theorem ctlLet_not_ready : Ready stI ctlLet ctlLet_tm → False
  | .path hb => nomatch (show innerI = _ from hb)
  | .fn hb => nomatch (show innerI = _ from hb)
  | .decl hb _ _ => nomatch (show innerI = _ from hb)
  | .cmp hb _ _ _ _ _ _ _ _ _ _ _ => nomatch (show innerI = _ from hb)
  | .letPath hb _ _ => nomatch (show innerI = _ from hb)
  | .letFn hb _ hc _ => by
      have h : innerI = _ := hb
      cases h
      exact ctl_not_dcl hc

/-- **No witness, and a certified computed output.** -/
theorem ctl_scope : (Ready stI ctlLet ctlLet_tm → False) ∧ tmOK ctlOut :=
  ⟨ctlLet_not_ready, ctlOut_tm⟩

/-- **The witness for `oIn2`**: a `let` of a function value with no comparison in its base. -/
def rdyO : Ready stI oIn2 oIn2_tm :=
  .letFn (rfl : (split oIn2).base = innerI) rfl trivial (fun _ => trivial)

/-- **The returned record.** -/
def outO :
    StepOut (Ty.sel oI mA4 : Ty (((([] : Sig),x),x),x)) ⟨_, γI4, progI42⟩
      (Rename.succ : Rename (((([] : Sig),x),x),x) ((((([] : Sig),x),x),x),x)) :=
  stepOut stI_fn rdyO so_step

/-- **It is the store `stI4` and the accepted output `oOut2`.** -/
theorem outO_eq : outO = ⟨GI4, ΔI4, stI4, oOut2, stI4_fn, soIn3_tm⟩ := rfl

theorem inO3_fn : fnOK stI4 := (congrArg (fun o => fnOK o.store) outO_eq).mp outO.fn

theorem inO3_tm : tmOK oOut2 := (congrArg (fun o => tmOK o.typing) outO_eq).mp outO.tm

/-- **The returned output has no witness**, with the certificate that the step returned. -/
theorem oOut2_not_ready : Ready stI4 oOut2 inO3_tm → False
  | .path hb => nomatch (show progI4 = _ from hb)
  | .fn hb => nomatch (show progI4 = _ from hb)
  | .decl hb _ _ => nomatch (show progI4 = _ from hb)
  | .cmp hb _ _ _ _ _ _ _ _ _ _ _ => nomatch (show progI4 = _ from hb)
  | .letFn hb _ _ _ => nomatch (show progI4 = _ from hb)
  | .letPath hb _ hw => by
      have h : progI4 = _ := hb
      cases h
      have hd : (Wraps.snoc .nil cResI : Wraps GI4 ΔI4 TopFun (.sel oI' mA4)).dcl := hw trivial
      exact cResI_not_dcl hd.2

/-- **A certified returned output, no witness for it, its computed next output not certified,
and a certified typing of that reduct.** -/
theorem o_scope :
    tmOK oOut2 ∧ (Ready stI4 oOut2 inO3_tm → False) ∧ ¬ tmOK soOut3 ∧ tmOK soAlt3 :=
  ⟨inO3_tm, oOut2_not_ready, soOut3_not_tm, soAlt3_tm⟩

end ConditionalStep

import ReturnedDecomp.Next

/-!
# The equations on the accepted examples (GDOT-60, new)

Every decomposition below is an instance of the general equations of `Plugged` and `Next`:
no split of an output is computed here by evaluation.  The accepted names `cOut1` to `cOut4`
and `oOut2` are the typings that the records of GDOT-59 hold (`out1_eq` to `out4_eq`,
`outO_eq`), and each is by definition an output plugged into a stack.

**The chain of GDOT-55.**

```text
out1  allocation     split cOut1 = (stop aCont).under fs3      base  h f : the next call
out2  call           split cOut2 = ⟨⊤, let z = f in z, wR3.app (ty_let aPath zc3), fs1, _⟩
out3  path binding   split cOut3 = ⟨⊤, let y = f in y, wR3.app (ty_let aOut3 zc3), nil, _⟩
out4  path binding   split cOut4 = stop cOut4                  a path, no frame
```

* `out1_split` to `out4_split`: the split of each returned typing by the general statement
  for its case (`stepOut_letFn_split`, `stepOut_decl_split`, `stepOut_letPath_split`).
* `cOut1_split`: the continuation `h f` that the allocation returns is an application, so it
  is followed under the two weakened frames; its own split is the stop.  `rdyA`, `rdy2'`:
  the next witness is the witness for the call typing alone, moved under the frames.
* `fs3_cons`, `cOut2_split`: the returned path typing `aPath` under the first frame
  `(zc3, wR3)`; the rest is `fs1`.  `cOut2_certs`: the component certificates from the
  certificate that step 2 returned.  `cOut2_next`: the conditions of any next witness are
  the image condition of `aPath` at `⊤` and the spine class of `wR3`.  `rdy3'`: the witness
  from those.
* `cOut3_split`, `cOut3_certs`, `cOut3_next`, `rdy4'`: the same under the one remaining frame.
* `cOut4_split`, `cOut4_depth`: the final path under the empty stack; no frame.
* `next1` to `next4`: each of these witnesses as a witness for the returned record itself
  (`Next outk`), through `nextLetFn`, `nextDecl`, `nextLetPath`.

**The allocation output `oOut2`.**

* `oFs_cons`: the first frame of the input stack is `(zCont, [cOutI])`; the rest is the frame
  of `y`.  `outO_split`: the split of the returned typing by the general statement.
* `oOut2_split`: by `alloc_split_cons`, the base is the `let` of the *weakened* first frame
  around the returned path typing `pBaseCont`, under the weakened wrapper `cResI`; the frames
  are `oFs1`.
* `oOut2_next`: the conditions of any witness for `oOut2` are the image condition of
  `pBaseCont` at `F` and the spine class of `[cResI]`.  `oOut2_img`: the first holds.
  `oOut2_wraps_not_dcl`: the second fails.  `oOut2_no_witness`: so there is no witness;
  `outO_no_next`: none for the returned record either.
* `o_located`: four different facts side by side: the returned typing is certified; it has no
  witness; the next computed output is not certified; a typing of that reduct is certified.

**A function value under a first frame, with a comparison around its introduction.**

* `rFs`, `rIn`: the accepted `rInit` (the introduction rule under `subtyp_refl`) under the
  first frame `(pCont, [])` and one more outer frame with `cOutI`.
* `rIn_split`: the base is the accepted `rLet`, the `let` rule on `rInit` itself.
* `rIn_init`: the extracted initializer typing is `rInit`; `rInit_parts`: its extracted
  wrappers are the one comparison.  Nothing is replaced by the body premise.
* `rIn_next`: the three located conditions; `rdyR`: they hold, by the accepted results.
  `rIn_view`: the same conditions from the computed view of the stack.
-/

namespace ReturnedDecomp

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
open ConditionalStep

/-! ## The chain -/

/-- **Step 1, the returned typing**: the decomposition of the continuation of the record,
plugged into the two frames weakened once. -/
theorem out1_split : HEq (split out1.typing) (plugSplit aCont fs3) :=
  stepOut_letFn_split (d := cIn) (hd := cIn_tm) stP2_fn (rfl : (split cIn).base = innerA) rfl
    trivial (fun h => False.elim h) s_step1

/-- **The split of `cOut1`**: the returned call typing as base, under the two weakened
frames. -/
theorem cOut1_split : split cOut1 = (Split.stop aCont).under fs3 :=
  (split_plug_follow (t' := .app hA fA) trivial aCont fs3).trans
    (congrArg (fun r => r.under fs3) (split_app aCont))

/-- Its base term is the call. -/
theorem cOut1_base : (split cOut1).base = .app hA fA := congrArg Split.base cOut1_split

/-- Its frames are the two weakened frames. -/
theorem cOut1_frames : HEq (split cOut1).frames fs3 := by
  rw [cOut1_split]
  exact heq_of_eq (nil_append fs3)

/-- The certificate of the returned call typing, from the certificate that step 1 returned. -/
theorem aCont_cert : tmOK aCont := ((plug_iff fs3 aCont).mp in2_tm).1

/-- **The witness for the call typing alone.** -/
def rdyA : Ready stA3 aCont aCont_cert :=
  .decl (rfl : (split aCont).base = .app hA fA) hA_declared (fun _ => ⟨trivial, trivial⟩)

/-- **The next witness**: that witness, under the two frames. -/
def rdy2' : Ready stA3 cOut1 in2_tm :=
  readyUnder (t' := .app hA fA) trivial aCont aCont_cert fs3 in2_tm rdyA

/-- **The same as a witness for the record that step 1 returned.** -/
def next1 : Next out1 :=
  (nextLetFn (d := cIn) (hd := cIn_tm) stP2_fn (rfl : (split cIn).base = innerA) rfl trivial
    (fun h => False.elim h) s_step1).1 rdy2'

/-- **The first frame of the two weakened frames.** -/
theorem fs3_cons : fs3 = Frames.cons zc3 wR3 fs1 := rfl

/-- **Step 2, the returned typing.** -/
theorem out2_split : HEq (split out2.typing) (plugSplit aPath fs3) :=
  stepOut_decl_split in2_fn (rfl : (split cOut1).base = .app hA fA) hA_declared
    (fun _ => ⟨trivial, trivial⟩) s_step2

/-- **The split of `cOut2`**: the `let` of the first frame around the returned path typing;
the frames are the rest. -/
theorem cOut2_split :
    split cOut2 = ⟨.top, .lett (.path fA) zT, wR3.app (.ty_let aPath zc3), fs1, rfl⟩ :=
  split_cons_path aPath zc3 wR3 fs1

/-- The component certificates, from the certificate that step 2 returned. -/
theorem cOut2_certs : tmOK aPath ∧ tmOK zc3 ∧ fs1.ok := let_base_certs cOut2 in3_tm cOut2_split

/-- **Where a next witness reads its conditions.** -/
theorem cOut2_next :
    Ready stA3 cOut2 in3_tm →
      imgOK (.top : Ty (((([] : Sig),x),x),x)) aPath ∧ (IsPath zT → wR3.dcl) :=
  ready_let_path cOut2 in3_tm cOut2_split

/-- **The next witness, from the located conditions.** -/
def rdy3' : Ready stA3 cOut2 in3_tm :=
  readyLetPath stA3 cOut2 in3_tm cOut2_split
    (imgOK_of_plain aPath rfl ((tmOK_path aPath).mp cOut2_certs.1))
    (fun _ => ⟨trivial, trivial⟩)

/-- The same as a witness for the record that step 2 returned. -/
def next2 : Next out2 :=
  (nextDecl in2_fn (rfl : (split cOut1).base = .app hA fA) hA_declared
    (fun _ => ⟨trivial, trivial⟩) s_step2).1 rdy3'

/-- **Step 3, the returned typing.** -/
theorem out3_split : HEq (split out3.typing) (plugSplit aOut3 fs1) :=
  stepOut_letPath_split in3_fn (rfl : (split cOut2).base = .lett (.path fA) zT)
    (xpath_img cOut2 in3_tm (rfl : (split cOut2).base = .lett (.path fA) zT) rfl)
    (fun _ => ⟨trivial, trivial⟩) s_step3

/-- **The split of `cOut3`**: the `let` of the remaining frame around the returned path
typing; no frame is left. -/
theorem cOut3_split :
    split cOut3 = ⟨.top, .lett (.path fA) zT, wR3.app (.ty_let aOut3 zc3), .nil, rfl⟩ :=
  split_cons_path aOut3 zc3 wR3 .nil

theorem cOut3_certs :
    tmOK aOut3 ∧ tmOK zc3
      ∧ (Frames.nil : Frames GA3 ΔA3 (.top : Ty (((([] : Sig),x),x),x)) .top).ok :=
  let_base_certs cOut3 in4_tm cOut3_split

/-- Where a next witness reads its conditions. -/
theorem cOut3_next :
    Ready stA3 cOut3 in4_tm →
      imgOK (.top : Ty (((([] : Sig),x),x),x)) aOut3 ∧ (IsPath zT → wR3.dcl) :=
  ready_let_path cOut3 in4_tm cOut3_split

/-- The next witness, from the located conditions. -/
def rdy4' : Ready stA3 cOut3 in4_tm :=
  readyLetPath stA3 cOut3 in4_tm cOut3_split
    (imgOK_of_plain aOut3 rfl ((tmOK_path aOut3).mp cOut3_certs.1))
    (fun _ => ⟨trivial, trivial⟩)

/-- The same as a witness for the record that step 3 returned. -/
def next3 : Next out3 :=
  (nextLetPath in3_fn (rfl : (split cOut2).base = .lett (.path fA) zT)
    (xpath_img cOut2 in3_tm (rfl : (split cOut2).base = .lett (.path fA) zT) rfl)
    (fun _ => ⟨trivial, trivial⟩) s_step3).1 rdy4'

/-- **Step 4, the returned typing.** -/
theorem out4_split :
    HEq (split out4.typing)
      (plugSplit (letPathWrapOut aOut3 zc3 wR3)
        (Frames.nil : Frames GA3 ΔA3 (.top : Ty (((([] : Sig),x),x),x)) .top)) :=
  stepOut_letPath_split in4_fn (rfl : (split cOut3).base = .lett (.path fA) zT)
    (xpath_img cOut3 in4_tm (rfl : (split cOut3).base = .lett (.path fA) zT) rfl)
    (fun _ => ⟨trivial, trivial⟩) s_step4

/-- **The split of the final typing**: the stop at it. -/
theorem cOut4_split : split cOut4 = .stop cOut4 :=
  split_nil_path (letPathWrapOut aOut3 zc3 wR3)

/-- **The final path has no frame.** -/
theorem cOut4_depth : (split cOut4).frames.depth = 0 := by
  rw [cOut4_split]
  rfl

/-- The witness at the end, from the general terminal case. -/
def rdy5' : Ready stA3 cOut4 in5_tm := readyNilPath stA3 (letPathWrapOut aOut3 zc3 wR3) in5_tm

/-- The same as a witness for the record that step 4 returned. -/
def next4 : Next out4 :=
  (nextLetPath in4_fn (rfl : (split cOut3).base = .lett (.path fA) zT)
    (xpath_img cOut3 in4_tm (rfl : (split cOut3).base = .lett (.path fA) zT) rfl)
    (fun _ => ⟨trivial, trivial⟩) s_step4).1 rdy5'

/-! ## The allocation output with the comparison on a frame -/

/-- **The first frame of the input stack** carries `cOutI`; the rest is the frame of `y`. -/
theorem oFs_cons :
    oFs = Frames.cons (W := TopFun) zCont (.snoc .nil cOutI) (.snoc .nil bCont wSel) := rfl

/-- **The returned typing of the allocation.** -/
theorem outO_split :
    HEq (split outO.typing)
      (plugSplit pBaseCont (weakFrames TopFun (fun _ _ => none) oFs)) :=
  stepOut_letFn_split (d := oIn2) (hd := oIn2_tm) stI_fn (rfl : (split oIn2).base = innerI) rfl
    trivial (fun _ => trivial) so_step

/-- **The split of `oOut2`**: the `let` of the weakened first frame around the returned path
typing, under the weakened comparison `cResI`; the frames are the weakened rest. -/
theorem oOut2_split :
    split oOut2
      = ⟨.sel oI' mA4, progI4,
          (Wraps.snoc .nil cResI).app (.ty_let (T := TopFun) (U := TopFun) pBaseCont zCont4),
          oFs1, rfl⟩ :=
  alloc_split_cons (u₀ := .path fI4) (fun h => h) (letVal stI pLet) (W := TopFun) zCont
    (.snoc .nil cOutI) (.snoc .nil bCont wSel)

/-- The component certificates, from the certificate that the step returned. -/
theorem oOut2_certs : tmOK pBaseCont ∧ tmOK zCont4 ∧ oFs1.ok :=
  let_base_certs oOut2 inO3_tm oOut2_split

/-- **Where a witness for `oOut2` reads its conditions**: the image condition of the returned
path typing at the bound type of the first frame, and the weakened wrapper of that frame. -/
theorem oOut2_next :
    Ready stI4 oOut2 inO3_tm →
      imgOK (TopFun : Ty ((((([] : Sig),x),x),x),x)) pBaseCont
        ∧ (IsPath (.path (.var .here) : Tm (((((([] : Sig),x),x),x),x),x))
            → (Wraps.snoc .nil cResI : Wraps GI4 ΔI4 TopFun (.sel oI' mA4)).dcl) :=
  ready_let_path oOut2 inO3_tm oOut2_split

/-- The image condition holds. -/
theorem oOut2_img : imgOK (TopFun : Ty ((((([] : Sig),x),x),x),x)) pBaseCont :=
  imgOK_of_plain pBaseCont rfl ((tmOK_path pBaseCont).mp oOut2_certs.1)

/-- **The condition on the wrapper of the first frame fails.** -/
theorem oOut2_wraps_not_dcl :
    ¬ (Wraps.snoc .nil cResI : Wraps GI4 ΔI4 TopFun (.sel oI' mA4)).dcl :=
  fun h => cResI_not_dcl h.2

/-- **So `oOut2` has no witness**: by the located condition. -/
theorem oOut2_no_witness : Ready stI4 oOut2 inO3_tm → False :=
  fun r => oOut2_wraps_not_dcl ((oOut2_next r).2 trivial)

/-- **The record that the allocation returned has no witness either.** -/
theorem outO_no_next : Next outO → False :=
  fun r =>
    oOut2_no_witness
      ((nextLetFn (d := oIn2) (hd := oIn2_tm) stI_fn (rfl : (split oIn2).base = innerI) rfl
        trivial (fun _ => trivial) so_step).2 r)

/-- **Four different facts**: the returned typing is certified; it has no witness, because the
located wrapper condition fails while the located image condition holds; its next computed
output is not certified; a typing of that reduct is certified. -/
theorem o_located :
    tmOK oOut2
      ∧ (imgOK (TopFun : Ty ((((([] : Sig),x),x),x),x)) pBaseCont
        ∧ ¬ (Wraps.snoc .nil cResI : Wraps GI4 ΔI4 TopFun (.sel oI' mA4)).dcl
        ∧ (Ready stI4 oOut2 inO3_tm → False))
      ∧ ¬ tmOK soOut3 ∧ tmOK soAlt3 :=
  ⟨inO3_tm, ⟨oOut2_img, oOut2_wraps_not_dcl, oOut2_no_witness⟩, soOut3_not_tm, soAlt3_tm⟩

/-! ## A function value with a comparison around its introduction, under a first frame -/

/-- **The stack**: the first frame `let h = ☐ in f` with no wrapper; then `let z = ☐ in z`
under `cOutI`. -/
def rFs : Frames GI ΔI TopFun (.sel oI mA4) :=
  Frames.cons (T := TopFun) (W := TopFun) pCont .nil
    (.snoc (V := TopFun) .nil zCont (.snoc .nil cOutI))

/-- **The accepted `rInit` under that stack.** -/
def rIn : GTy GI ΔI (.lett innerI (.path (.var .here))) (.sel oI mA4) := rFs.plug rInit

/-- Its form: the accepted `rLet` under the outer frame. -/
theorem rIn_form :
    rIn = .ty_sub (.ty_let (T := TopFun) (U := TopFun) rLet zCont) cOutI := rfl

theorem rIn_tm : tmOK rIn :=
  (plug_cons_iff (T := TopFun) (W := TopFun) pCont .nil
    (.snoc (V := TopFun) .nil zCont (.snoc .nil cOutI)) rInit).mpr
    ⟨trivial, trivial, trivial, trivial⟩

/-- **The split**: the base is the `let` rule on `rInit` itself and the first continuation
premise, the accepted `rLet`; the frames are the rest. -/
theorem rIn_split :
    split rIn
      = ⟨TopFun, innerI, rLet, .snoc (V := TopFun) .nil zCont (.snoc .nil cOutI), rfl⟩ :=
  split_cons_val (T := TopFun) (W := TopFun) rInit pCont .nil
    (.snoc (V := TopFun) .nil zCont (.snoc .nil cOutI))

/-- **The extracted initializer typing is `rInit`**, with its comparison. -/
theorem rIn_init (hb : (split rIn).base = innerI) : HEq (splitLet rIn rIn_tm hb).init rInit :=
  let_parts_init (W := TopFun) (o := rInit) (du := pCont)
    (w := (.nil : Wraps GI ΔI TopFun TopFun)) rIn rIn_tm rIn_split hb

/-- **The parts of `rInit`**: the body premise and the one comparison around the
introduction rule. -/
theorem rInit_parts : lamParts rInit = ⟨_, pInit, .snoc .nil .subtyp_refl⟩ :=
  lamParts_wraps pInit (.snoc .nil .subtyp_refl)

/-- The extracted wrappers of the initializer are not empty. -/
theorem rInit_wraps_length : (lamParts rInit).wraps.length = 1 := by
  rw [rInit_parts]
  rfl

/-- **Where a witness for `rIn` reads its conditions.** -/
theorem rIn_next :
    Ready stI rIn rIn_tm →
      need (TopFun : Ty (((([] : Sig),x),x),x)) = .plain ∧ (lamParts rInit).wraps.dcl
        ∧ (IsPath (.path fI4 : Tm ((((([] : Sig),x),x),x),x))
            → (weakWraps (.all .top (lamParts rInit).cod) (fun _ _ => none)
                (Wraps.nil : Wraps GI ΔI TopFun TopFun)).dcl) :=
  ready_let_fn (W := TopFun) (o := rInit) (du := pCont)
    (w := (.nil : Wraps GI ΔI TopFun TopFun)) rIn rIn_tm rIn_split

/-- **The witness, from the located conditions**: they hold here. -/
def rdyR : Ready stI rIn rIn_tm :=
  readyLetFn (W := TopFun) (o := rInit) (du := pCont)
    (w := (.nil : Wraps GI ΔI TopFun TopFun)) stI rIn rIn_tm rIn_split rfl
    ((congrArg (fun L => L.wraps.dcl) rInit_parts).mpr ⟨trivial, trivial⟩) (fun _ => trivial)

/-- **The same conditions from the computed view of the stack.** -/
theorem rIn_view : Ready stI rIn rIn_tm → fnCond rInit rFs.view :=
  ready_fn_view rInit rFs.view rIn_tm

/-- The view of the stack is its first frame and the rest. -/
theorem rFs_view :
    rFs.view
      = .cons (T := TopFun) (W := TopFun) pCont .nil
          (.snoc (V := TopFun) .nil zCont (.snoc .nil cOutI)) :=
  view_cons (T := TopFun) (W := TopFun) pCont .nil
    (.snoc (V := TopFun) .nil zCont (.snoc .nil cOutI))

end ReturnedDecomp

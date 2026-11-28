import PathDecomp.Output

/-!
# The path-binding equations on the examples (GDOT-61, new)

Every decomposition of an output below is an instance of `split_letPathWrapOut` and of the
statements of GDOT-60; no split of an output is computed here by evaluation.

**Steps 3 and 4 of the chain of GDOT-55.**  Both continuations are the path `z`: stopped.

* `aSub3`, `aSub4`: the accepted substitution of the variable rule for `z` is **the given
  typing of the path**, `aPath` with its comparison `subtyp_top`, and then `aOut3`.
* `aOut3_split`, `aOut3_stop`: the output of step 3 is `pathSplit aPath zc3 wR3`, the stop at
  the whole wrapped output.  `out3_term`: the split of the returned typing, by
  `stepOut_letPath_term`.  `cOut3_view`: the accepted `cOut3` from it.  `out3_next`: the
  conditions of a witness for the returned record, at `aOut3` and the view of the frames.
* `cOut4_from`, `cOut4_stop`, `out4_term`, `out4_next`: the same for step 4, under the empty
  stack.  The accepted `cOut4_form` has the four comparisons of the final typing.

**A continuation that is a `let` with a followed initializer.**

```text
let z = f in (let y₂ = (let y₁ = h z in z) in z)        kIn
  ⟼  let y₂ = (let y₁ = h f in f) in f                  kOut = letPathWrapOut aPath kCont wR3
```

* `kInit`, `kBody`, `kFs`, `kCont`: the continuation premise is the call `h z` under two
  frames; the removed variable `z` occurs in the call and below each remaining binder; the
  inner frame has the wrapper `subtyp_refl`, the outer frame none.
* `kCont_split`: its computed decomposition, by GDOT-60.
* `kBody'`, `kBody'_tm`: the mapped continuation premise `sbCont kBody` at the actual data;
  its term is `f` below the remaining binder.
* `kOut_split`, `kOut_form`: **the computed decomposition of the output**: the base is the
  substituted call typing `gsubst_tm aPath kInit`; the two mapped frames in their order; the
  inner frame keeps its wrapper; the comparison `wR3` of the input `let` is on the outermost
  frame.  `kOut_plug`: reconstruction.  `kOut_depth`.
* `kIn`, `kIn_tm`, `kOut_tm`: the certificate of the output, by the accepted result for a
  path binding.  `kReady`: a witness for the output is a witness for the substituted call
  typing, and conversely.  `kBase_tm`, `rdyKB`, `rdyK`: here that witness exists.

**The boundary `oOut2`.**

* `pOut_split`, `pOut_stop`, `oSub3`: its path-binding output, the accepted `pOut`, from the
  continuation premise `zCont4`: the stop, with the comparison `cResI` in the base.
* `soOut3_split`: the computed decomposition of the accepted `soOut3`.
* `so_boundary`: `oOut2` has no witness; the equation describes `soOut3`; `soOut3` is not
  certified; `soAlt3` is.  Four different facts, the last three accepted ones.
-/

namespace PathDecomp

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
open ReturnedDecomp
open SrcSubst (ClSub weaken_subst)

/-! ## Steps 3 and 4 of the chain -/

/-- **The accepted substitution puts the given typing of the path at the variable**, with its
comparison. -/
theorem aSub3 : gsubst_tm aPath zc3 = aPath := rfl

/-- **The output of step 3, from the continuation premise.** -/
theorem aOut3_split : split aOut3 = pathSplit aPath zc3 wR3 :=
  split_letPathWrapOut aPath zc3 wR3

/-- The continuation is a path: the whole wrapped output is the base. -/
theorem aOut3_stop : pathSplit aPath zc3 wR3 = .stop aOut3 :=
  pathSplit_stopped (u := zT) trivial aPath zc3 wR3

/-- **The returned typing of step 3**, by the statement for a continuation that is not
followed. -/
theorem out3_term : HEq (split out3.typing) (termSplit aOut3 fs1.view) :=
  stepOut_letPath_term (d := cOut2) (hd := in3_tm) in3_fn (u₀ := zT) (fun h => h)
    (rfl : (split cOut2).base = .lett (.path fA) zT)
    (xpath_img cOut2 in3_tm (rfl : (split cOut2).base = .lett (.path fA) zT) rfl)
    (fun _ => ⟨trivial, trivial⟩) s_step3

/-- The accepted `cOut3` has that decomposition. -/
theorem cOut3_view : split cOut3 = termSplit aOut3 fs1.view :=
  split_plug_view (t' := .path fA) (fun h => h) aOut3 fs1.view

/-- **Where a witness for the record of step 3 reads its conditions**: at the output and the
view of the remaining frame. -/
theorem out3_next : Next out3 → pathCond aOut3 fs1.view :=
  next_path_path (d := cOut2) (hd := in3_tm) in3_fn (q := .var .here) (p₀ := fA)
    (rfl : (split cOut2).base = .lett (.path fA) zT)
    (xpath_img cOut2 in3_tm (rfl : (split cOut2).base = .lett (.path fA) zT) rfl)
    (fun _ => ⟨trivial, trivial⟩) s_step3

/-- The substitution at the variable in step 4: the typing that step 3 returned. -/
theorem aSub4 : gsubst_tm aOut3 zc3 = aOut3 := rfl

/-- **The output of step 4, from the continuation premise.** -/
theorem cOut4_from : split cOut4 = pathSplit aOut3 zc3 wR3 :=
  split_letPathWrapOut aOut3 zc3 wR3

theorem cOut4_stop : pathSplit aOut3 zc3 wR3 = .stop cOut4 :=
  pathSplit_stopped (u := zT) trivial aOut3 zc3 wR3

/-- **The returned typing of step 4.** -/
theorem out4_term :
    HEq (split out4.typing)
      (termSplit cOut4
        (Frames.nil : Frames GA3 ΔA3 (.top : Ty (((([] : Sig),x),x),x)) .top).view) :=
  stepOut_letPath_term (d := cOut3) (hd := in4_tm) in4_fn (u₀ := zT) (fun h => h)
    (rfl : (split cOut3).base = .lett (.path fA) zT)
    (xpath_img cOut3 in4_tm (rfl : (split cOut3).base = .lett (.path fA) zT) rfl)
    (fun _ => ⟨trivial, trivial⟩) s_step4

/-- Where a witness for the record of step 4 reads its conditions: none, under the empty
stack. -/
theorem out4_next :
    Next out4 →
      pathCond cOut4
        (Frames.nil : Frames GA3 ΔA3 (.top : Ty (((([] : Sig),x),x),x)) .top).view :=
  next_path_path (d := cOut3) (hd := in4_tm) in4_fn (q := .var .here) (p₀ := fA)
    (rfl : (split cOut3).base = .lett (.path fA) zT)
    (xpath_img cOut3 in4_tm (rfl : (split cOut3).base = .lett (.path fA) zT) rfl)
    (fun _ => ⟨trivial, trivial⟩) s_step4

/-! ## A continuation `let` with a followed initializer -/

/-- `h z`, under the binder `z` of the path binding. -/
abbrev kApp : Tm ((((([] : Sig),x),x),x),x) := .app (.var (.there .here)) (.var .here)

/-- `z`, below one more binder. -/
abbrev zB : Tm (((((([] : Sig),x),x),x),x),x) := .path (.var (.there .here))

/-- The continuation `let y₂ = (let y₁ = h z in z) in z`. -/
abbrev kTm : Tm ((((([] : Sig),x),x),x),x) := .lett (.lett kApp zB) zB

/-- The call `h z`, by the variable rule for both. -/
def kInit : GTy (GA3.cons .top) ΔA3.lift kApp .top :=
  .ty_all_elim (S := .top) (T := .top) (.ty_var rfl) (.ty_var rfl)

/-- The continuation premise of each frame: `z` below the binder of the frame. -/
def kBody : GTy ((GA3.cons .top).cons .top) ΔA3.lift.lift zB Ty.top.weaken := .ty_var rfl

/-- **The two frames of the continuation**: the inner one under `subtyp_refl`, the outer one
with no wrapper. -/
def kFs : Frames (GA3.cons .top) ΔA3.lift (.top : Ty ((((([] : Sig),x),x),x),x)) .top :=
  .snoc (.snoc (V := .top) .nil kBody (.snoc .nil .subtyp_refl)) (V := .top) kBody .nil

/-- **The continuation premise.** -/
def kCont : GTy (GA3.cons .top) ΔA3.lift kTm .top := kFs.plug kInit

/-- **Its computed decomposition**: the call as base, the two frames. -/
theorem kCont_split : split kCont = (Split.stop kInit).under kFs :=
  (split_plug_follow (t' := kApp) trivial kInit kFs).trans
    (congrArg (fun r => r.under kFs) (split_app kInit))

/-- **The output of the path binding.** -/
def kOut : GTy GA3 ΔA3 (kTm.substPath fA) .top := letPathWrapOut (V := .top) aPath kCont wR3

/-- **Its computed decomposition, from the continuation premise.** -/
theorem kOut_split : split kOut = pathSplit (V := .top) aPath kCont wR3 :=
  split_letPathWrapOut (V := .top) aPath kCont wR3

/-- **The mapped continuation premise of a frame**: `kBody` along the lifted substitution,
with the extended family that has `aPath`. -/
def kBody' :
    GTy (GA3.cons .top) ΔA3.lift (zB.subst (PathSubst.one fA).lift) Ty.top.weaken :=
  sbCont (V := .top) kBody (PathSubst.one fA) (GCtxSub.one_cons aPath) (ClSub.one ΔA3 fA)

/-- Its term: `f` below the remaining binder. -/
theorem kBody'_tm : zB.subst (PathSubst.one fA).lift = .path (.var (.there (.there .here))) :=
  rfl

/-- **The decomposition of the output**: the substituted call typing as base; the two mapped
frames in their order; the wrapper of the inner frame kept; the comparison of the input `let`
on the outermost frame. -/
theorem kOut_form :
    pathSplit (V := .top) aPath kCont wR3
      = ⟨.top, .app hA fA, gsubst_tm aPath kInit,
          .snoc (.snoc (V := .top) .nil kBody' (.snoc .nil .subtyp_refl)) (V := .top) kBody'
            wR3, rfl⟩ :=
  (congrArg
    (fun r : Split (GA3.cons .top) ΔA3.lift kTm .top =>
      ((r.sb (PathSubst.one fA) (GCtxSub.one_cons aPath) (ClSub.one ΔA3 fA)).retype
        (Ty.weaken_substPath .top fA)).subs wR3)
    kCont_split).trans (by rfl)

/-- **Reconstruction.** -/
theorem kOut_plug : (pathSplit (V := .top) aPath kCont wR3).plug = kOut :=
  pathSplit_plug (V := .top) aPath kCont wR3

/-- The output has the two frames of the continuation premise. -/
theorem kOut_depth : (split kOut).frames.depth = 2 := by
  rw [kOut_split, kOut_form]
  rfl

/-- **The input of the path binding.** -/
def kIn : GTy GA3 ΔA3 (.lett (.path fA) kTm) .top :=
  wR3.app (.ty_let (T := .top) (U := .top) aPath kCont)

theorem kInit_tm : tmOK kInit := ⟨trivial, imgOK_of_plain _ rfl trivial⟩

theorem kCont_tm : tmOK kCont :=
  (plug_iff kFs kInit).mpr ⟨kInit_tm, ⟨⟨trivial, trivial⟩, trivial⟩⟩

theorem kIn_tm : tmOK kIn :=
  (let_init_input (V := .top) aPath kCont wR3).mpr ⟨cOut2_certs.1, kCont_tm⟩

/-- **The output is certified**, by the accepted result for a path binding. -/
theorem kOut_tm : tmOK kOut :=
  frames_path_of_eq (V₀ := .top) aPath kCont wR3 .nil kIn rfl kIn_tm cPath_img
    (fun h => False.elim h)

/-- **A witness for the output is a witness for the substituted base typing, and
conversely.** -/
def kReady :=
  readyPathLet (hγ := stA3) (V := .top) (t₁ := .lett kApp zB) trivial aPath kCont wR3 kOut_tm

/-- The certificate of the substituted call typing, from that of the output. -/
theorem kBase_tm : tmOK (gsubst_tm aPath (split kCont).typing) :=
  pathLet_base_tm (V := .top) (t₁ := .lett kApp zB) trivial aPath kCont wR3 kOut_tm

/-- **The witness for the substituted call typing**: the declared-type case. -/
def rdyKB : Ready stA3 (gsubst_tm aPath (split kCont).typing) kBase_tm :=
  .decl (rfl : (split (gsubst_tm aPath (split kCont).typing)).base = .app hA fA) hA_declared
    (fun _ => trivial)

/-- **The witness for the output**, through the located base. -/
def rdyK : Ready stA3 kOut kOut_tm := kReady.1 rdyKB

/-! ## The boundary -/

/-- The substitution at the variable: the returned path typing. -/
theorem oSub3 : gsubst_tm pBaseCont zCont4 = pBaseCont := rfl

/-- **The path-binding output at the base of `oOut2`, from the continuation premise.** -/
theorem pOut_split :
    split pOut = pathSplit (V := TopFun) pBaseCont zCont4 (.snoc .nil cResI) :=
  split_letPathWrapOut (V := TopFun) pBaseCont zCont4 (.snoc .nil cResI)

/-- It is the stop: the comparison `cResI` is in the base. -/
theorem pOut_stop :
    pathSplit (V := TopFun) pBaseCont zCont4 (.snoc .nil cResI) = .stop pOut :=
  pathSplit_stopped (V := TopFun)
    (u := (.path (.var .here) : Tm (((((([] : Sig),x),x),x),x),x))) trivial pBaseCont zCont4
    (.snoc .nil cResI)

/-- **The computed decomposition of the accepted `soOut3`**: the `let` of the remaining frame
around that output. -/
theorem soOut3_split :
    split soOut3
      = ⟨.sel oI' mA4, progI4,
          wSel4.app (.ty_let (T := .sel oI' mA4) (U := .sel oI' mA4) pOut bCont4), .nil,
          rfl⟩ :=
  split_cons_path (T := .sel oI' mA4) (W := .sel oI' mA4) pOut bCont4 wSel4 .nil

/-- **Four different facts**: `oOut2` has no witness; its path-binding output is described by
the equations; that computed output is not certified; a typing of the same reduct is. -/
theorem so_boundary :
    (Ready stI4 oOut2 inO3_tm → False)
      ∧ split pOut = .stop pOut
      ∧ ¬ tmOK soOut3 ∧ tmOK soAlt3 :=
  ⟨oOut2_no_witness, pOut_split.trans pOut_stop, soOut3_not_tm, soAlt3_tm⟩

end PathDecomp

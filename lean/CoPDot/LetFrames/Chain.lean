import LetFrames.Families

/-!
# Four certified steps under a shrinking stack (GDOT-55, new)

```text
let y = (let z = (let h = λ(v : ⊤). v in h f) in z) in y
  ⟼  let y = (let z = h f in z) in y          the store extended by h;  two frames
  ⟼  let y = (let z = f in z) in y            two frames
  ⟼  let y = f in y                           one frame
  ⟼  f                                        no frame
```

**The store** is the accepted `stP2`, with `stP2_fn`.  The program is the one of GDOT-54 under
one more `let`, with a wrapper around it.

**The input** `cIn`: the ordinary `let` rule with the accepted `aIn` of GDOT-54 and the
variable rule for `y`, under `subtyp_refl`.  It keeps the wrapper of `aInner` (around the
allocation `let`) and the wrapper of `aIn` (around the first outer `let`), and adds one around
the second outer `let`.  `cIn_tm`: certified.  `cIn_plug`: it is the stack `fs2` of two frames
around `aInner`.

**Step 1, the allocation under two frames.**  `cOut1` is `allocPlug (letVal stP2 aInner) fs2`:
the accepted extension at the actual inner derivation, and the two frames weakened once.

* `weakFrames_fs2`: the weakened stack is `fs3`, the two frames in the extended context: the
  variable rules for `z` and for `y`, each under `subtyp_refl`.
* `cOut1_certs`: the store `stA3` and the output are certified, by `frames_alloc_of_eq`, from
  `cIn_tm`.  `cOut1_form`: the output is `fs3` around the returned continuation `aCont`.

**Step 2, the call under two frames**, in `stA3`.  `cOut2` is `fs3` around the output of
GDOT-50 at `aCont`, which is `aPath` (`cOut2_form`).  `cOut2_tm`: by `frames_parts_of_eq`,
from the two certificates of step 1.

**Step 3, the path binding under one frame.**  `cOut2_plug`: `cOut2` is the stack `fs1` of one
frame around the `let` of a path with the path premise `aPath`, the continuation premise `zc3`
and the wrapper of the first frame.  `cPath_img`: the image row, from `cOut2_tm` and the plain
bound type.  `cOut3` is `fs1` around the output of GDOT-52 at it, which is `aOut3`
(`cOut3_form`).  `cOut3_tm`: by `frames_path_of_eq`, from `cOut2_tm`.

**Step 4, the path binding under no frame.**  `cOut3_plug`: `cOut3` is the `let` of a path with
the path premise `aOut3`, the continuation premise `zc3` and the wrapper of the second frame.
`cPath2_img`: the image row, from `cOut3_tm`.  `cOut4` is the output of GDOT-52 at it.
`cOut4_tm`: by `frames_path_of_eq` at the empty stack, from `cOut3_tm`.

* `cOut4_form`: **the final typing of `f : ⊤`**: the variable rule for `f` under `subtyp_top`,
  the comparison of the input, and under three subsumptions by reflexivity: the weakened
  wrapper of the allocation `let`, the weakened wrapper of the first outer `let`, the weakened
  wrapper of the second outer `let`.  Four wrappers; none is added by the computation beyond
  those, and none is removed.  `cOut4_dcl`: `dclTy`, through `tmOK_path`.

**The four pinned steps** (`c_step1`, with the weakening renaming; `c_step2`, `c_step3`,
`c_step4`); **for any step** `c_red1` to `c_red4`; **the trace** `c_trace`.  From the named
store `stP2`.  No configuration invariant.
-/

namespace LetFrames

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

/-! ## The input and its frames -/

/-- One wrapper `subtyp_refl` at `⊤`, in the store after `f`. -/
abbrev wR2 : Wraps GP2 ΔP2 (.top : Ty ((([] : Sig),x),x)) .top := .snoc .nil .subtyp_refl

/-- **The two frames of the input**: `let z = ☐ in z` and `let y = ☐ in y`, each with the
variable rule as continuation premise and one wrapper. -/
def fs2 : Frames GP2 ΔP2 (.top : Ty ((([] : Sig),x),x)) .top :=
  .snoc (.snoc .nil zc2 wR2) zc2 wR2

/-- `let y = (let z = (let h = λ(v : ⊤). v in h f) in z) in y`. -/
abbrev progC : Tm ((([] : Sig),x),x) := .lett progA (.path (.var .here))

/-- **The input**: the outer `let` with the accepted `aIn` as initializer typing, under one
wrapper. -/
def cIn : GTy GP2 ΔP2 progC .top :=
  .ty_sub (.ty_let (T := .top) (U := .top) aIn zc2) .subtyp_refl

/-- **The input is certified.** -/
theorem cIn_tm : tmOK cIn := ⟨aIn_tm, trivial⟩

/-- **It is the two frames around the allocation `let`.** -/
theorem cIn_plug : cIn = fs2.plug aInner := rfl

theorem fs2_ok : fs2.ok := ⟨⟨trivial, trivial⟩, trivial⟩

/-! ## Step 1: the allocation under two frames -/

/-- One wrapper `subtyp_refl` at `⊤`, in the extended store. -/
abbrev wR3 : Wraps GA3 ΔA3 (.top : Ty (((([] : Sig),x),x),x)) .top := .snoc .nil .subtyp_refl

/-- The two frames in the extended context. -/
def fs3 : Frames GA3 ΔA3 (.top : Ty (((([] : Sig),x),x),x)) .top :=
  .snoc (.snoc .nil zc3 wR3) zc3 wR3

/-- **The two frames weakened once are those.** -/
theorem weakFrames_fs2 : weakFrames TopFun (fun _ _ => none) fs2 = fs3 := rfl

/-- The continuation `z`, under its binder, in the extended store. -/
abbrev zT : Tm ((((([] : Sig),x),x),x),x) := .path (.var .here)

/-- `let y = (let z = h f in z) in y`. -/
abbrev prog1 : Tm (((([] : Sig),x),x),x) := .lett (.lett (.app hA fA) zT) zT

/-- `let y = (let z = f in z) in y`. -/
abbrev prog2 : Tm (((([] : Sig),x),x),x) := .lett (.lett (.path fA) zT) zT

/-- `let y = f in y`. -/
abbrev prog3 : Tm (((([] : Sig),x),x),x) := .lett (.path fA) zT

/-- **The output of step 1**: the accepted extension at `aInner`, under the two frames. -/
def cOut1 : GTy GA3 ΔA3 prog1 .top := allocPlug (letVal stP2 aInner) fs2

/-- **The store and the output are certified**, from the certificate of the input. -/
theorem cOut1_certs : fnOK stA3 ∧ tmOK cOut1 :=
  frames_alloc_of_eq stP2_fn aInner aInit aCont0 (.snoc .nil .subtyp_refl) fs2 cIn rfl cIn_plug
    cIn_tm (fun h => False.elim h)

/-- **Its form**: the weakened frames around the continuation that the extension returns. -/
theorem cOut1_form : cOut1 = fs3.plug aCont := rfl

/-! ## Step 2: the call under two frames -/

/-- **The output of step 2**: the output of GDOT-50 at `aCont`, under the two frames. -/
def cOut2 : GTy GA3 ΔA3 prog2 .top := fs3.plug (declPartsOut stA3 aCont hA_declared)

/-- **It is certified**, from the two certificates of step 1. -/
theorem cOut2_tm : tmOK cOut2 :=
  frames_parts_of_eq cOut1_certs.1 aCont hA_declared fs3 cOut1 cOut1_form cOut1_certs.2
    (fun _ => ⟨trivial, trivial⟩)

/-- **Its form**: the frames around the typing that the inner call returns. -/
theorem cOut2_form : cOut2 = fs3.plug aPath := rfl

/-! ## Step 3: the path binding under one frame -/

/-- The one frame that remains: `let y = ☐ in y`. -/
def fs1 : Frames GA3 ΔA3 (.top : Ty (((([] : Sig),x),x),x)) .top := .snoc .nil zc3 wR3

/-- **The decomposition of `cOut2`**: one frame around a wrapped `let` of a path. -/
theorem cOut2_plug :
    cOut2 = fs1.plug (wR3.app (.ty_let (T := .top) (U := .top) aPath zc3)) := rfl

/-- **The row of the bound type for the returned typing**, from the certificate of `cOut2`. -/
theorem cPath_img : imgOK (.top : Ty (((([] : Sig),x),x),x)) aPath :=
  imgOK_of_plain aPath rfl
    ((let_path_input aPath zc3 wR3).mp
      ((plug_iff fs1 (wR3.app (.ty_let (T := .top) (U := .top) aPath zc3))).mp
        ((congrArg tmOK cOut2_plug).mp cOut2_tm)).1).1

/-- **The output of step 3**: the output of GDOT-52, under the one frame. -/
def cOut3 : GTy GA3 ΔA3 prog3 .top := fs1.plug (letPathWrapOut aPath zc3 wR3)

/-- **It is certified**, from the certificate of `cOut2` and the image row. -/
theorem cOut3_tm : tmOK cOut3 :=
  frames_path_of_eq aPath zc3 wR3 fs1 cOut2 cOut2_plug cOut2_tm cPath_img
    (fun _ => ⟨trivial, trivial⟩)

/-- **Its form**: the frame around the accepted `aOut3`. -/
theorem cOut3_form : cOut3 = fs1.plug aOut3 := rfl

/-! ## Step 4: the path binding under no frame -/

/-- **The decomposition of `cOut3`**: a wrapped `let` of a path, under no frame. -/
theorem cOut3_plug :
    cOut3
      = (Frames.nil : Frames GA3 ΔA3 (.top : Ty (((([] : Sig),x),x),x)) .top).plug
          (wR3.app (.ty_let (T := .top) (U := .top) aOut3 zc3)) := rfl

/-- **The row of the bound type for the returned typing**, from the certificate of `cOut3`. -/
theorem cPath2_img : imgOK (.top : Ty (((([] : Sig),x),x),x)) aOut3 :=
  imgOK_of_plain aOut3 rfl
    ((let_path_input aOut3 zc3 wR3).mp ((congrArg tmOK cOut3_plug).mp cOut3_tm)).1

/-- **The output of step 4**: the output of GDOT-52, under the empty stack. -/
def cOut4 : GTy GA3 ΔA3 (.path fA) .top :=
  (Frames.nil : Frames GA3 ΔA3 (.top : Ty (((([] : Sig),x),x),x)) .top).plug
    (letPathWrapOut aOut3 zc3 wR3)

/-- **It is certified**, from the certificate of `cOut3` and the image row. -/
theorem cOut4_tm : tmOK cOut4 :=
  frames_path_of_eq aOut3 zc3 wR3 .nil cOut3 cOut3_plug cOut3_tm cPath2_img
    (fun _ => ⟨trivial, trivial⟩)

/-- **The final typing of `f : ⊤`**: the variable rule under `subtyp_top` and under the three
weakened wrappers. -/
theorem cOut4_form :
    cOut4
      = .ty_sub
          (.ty_sub (.ty_sub (.ty_sub (.ty_var rfl) .subtyp_top) .subtyp_refl) .subtyp_refl)
          .subtyp_refl := rfl

/-- `dclTy` of the final typing. -/
theorem cOut4_dcl : dclTy cOut4 := (tmOK_path cOut4).mp cOut4_tm

/-! ## The pinned steps and the trace -/

/-- The pinned step: the allocation of `h` under two frames, with the weakening renaming. -/
theorem c_step1 : PDot.Source.Red ⟨_, γP2, progC⟩ ⟨_, γA3, prog1⟩ Rename.succ :=
  frames_step_succ TopFun (fun _ _ => none) γP2 idLam hfA fs2

/-- The pinned step: the call `h f` under two frames. -/
theorem c_step2 : PDot.Source.Red ⟨_, γA3, prog1⟩ ⟨_, γA3, prog2⟩ Rename.id :=
  frames_step_id (.red_app hA_lookups) fs3

/-- The pinned step: the path binding under one frame. -/
theorem c_step3 : PDot.Source.Red ⟨_, γA3, prog2⟩ ⟨_, γA3, prog3⟩ Rename.id :=
  frames_step_id .red_let_path fs1

/-- The pinned step: the last path binding. -/
theorem c_step4 : PDot.Source.Red ⟨_, γA3, prog3⟩ ⟨_, γA3, .path fA⟩ Rename.id :=
  .red_let_path

/-- **Any step of the program** is the allocation, with the weakening renaming, the certified
store and the certified output. -/
theorem c_red1 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γP2, progC⟩ c' ρ) :
    c' = ⟨_, γA3, prog1⟩
      ∧ HEq ρ (Rename.succ : Rename ((([] : Sig),x),x) (((([] : Sig),x),x),x))
      ∧ fnOK stA3 ∧ tmOK cOut1 :=
  ⟨(frames_det_succ TopFun (fun _ _ => none) (v := idLam) (u₀ := hfA) fs2 hr).1,
    (frames_det_succ TopFun (fun _ _ => none) (v := idLam) (u₀ := hfA) fs2 hr).2,
    cOut1_certs.1, cOut1_certs.2⟩

/-- **Any step of `prog1`** is the call, with the identity renaming and the certified
output. -/
theorem c_red2 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γA3, prog1⟩ c' ρ) :
    c' = ⟨_, γA3, prog2⟩ ∧ HEq ρ (Rename.id : Rename (((([] : Sig),x),x),x) _)
      ∧ tmOK cOut2 :=
  red_frames_parts stA3 cOut1_certs.1 aCont hA_declared fs3
    ((congrArg tmOK cOut1_form).mp cOut1_certs.2) (fun _ => ⟨trivial, trivial⟩) hr

/-- **Any step of `prog2`** is the path binding under one frame. -/
theorem c_red3 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γA3, prog2⟩ c' ρ) :
    c' = ⟨_, γA3, prog3⟩ ∧ HEq ρ (Rename.id : Rename (((([] : Sig),x),x),x) _)
      ∧ tmOK cOut3 :=
  red_frames_path aPath zc3 wR3 fs1 ((congrArg tmOK cOut2_plug).mp cOut2_tm) cPath_img
    (fun _ => ⟨trivial, trivial⟩) hr

/-- **Any step of `prog3`** is the last path binding. -/
theorem c_red4 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γA3, prog3⟩ c' ρ) :
    c' = ⟨_, γA3, .path fA⟩ ∧ HEq ρ (Rename.id : Rename (((([] : Sig),x),x),x) _)
      ∧ tmOK cOut4 :=
  red_frames_path aOut3 zc3 wR3 .nil ((congrArg tmOK cOut3_plug).mp cOut3_tm) cPath2_img
    (fun _ => ⟨trivial, trivial⟩) hr

/-- **The four steps.** -/
theorem c_trace : PDot.Source.Reds ⟨_, γP2, progC⟩ ⟨_, γA3, .path fA⟩ :=
  .step ⟨_, c_step1⟩ (.step ⟨_, c_step2⟩ (.step ⟨_, c_step3⟩ (.step ⟨_, c_step4⟩ .refl)))

end LetFrames

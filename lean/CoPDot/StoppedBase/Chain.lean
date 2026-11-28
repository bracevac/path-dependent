import StoppedBase.Families

/-!
# The chain, with classified bases and extracted parts (GDOT-57, new)

```text
let y = (let z = (let h = λ(v : ⊤). v in h f) in z) in y        cIn
  ⟼  let y = (let z = h f in z) in y          the store extended by h
  ⟼  let y = (let z = f in z) in y
  ⟼  let y = f in y
  ⟼  f
```

**The five classifications**, each computed (`rfl`) from the derivation and a certificate that
comes from the step before:

* `form_cIn`: a `let` of a function value; the body premise `aInit`, **no comparison around
  the introduction rule**, the continuation `aCont0`, one comparison around the `let`.
* `form_cOut1`: an application, with the accepted parts of `aCont`.  **Its function typing is
  the variable rule under the reflexivity that the allocation adds** (`xFn_form`), not the
  variable rule; the call still meets the declared-type condition (`aCont_decl`, accepted).
  The classification keeps that typing.
* `form_cOut2`, `form_cOut3`: a `let` of a path, with the path premise, the continuation
  premise and the one comparison.
* `form_cOut4`: a path.

**The four steps.**  As in GDOT-56, the input of each later step is the output of the step
before under its name of GDOT-55, through the proved equation, with the certificate moved
along it (`xIn2_tm` to `xIn5_tm`); the certificates of GDOT-55 and of GDOT-56 are not used.

* Step 1, by the allocation interface on extracted parts: `xParts1` are the extracted parts
  of the base, `xIntro1` the condition on the computed initializer; `xOut1`, `xOut1_certs` by
  `xalloc_certified`; `xOut1_eq : xOut1 = sOut1`.
* Step 2, the call, by the declared-type interface of GDOT-56 at the computed parts of the
  application: `xOut2`, `xOut2_tm`, `xOut2_eq : xOut2 = sOut2`.
* Step 3, by the path-binding interface on extracted parts: `xParts3`; `xPath_img`, the image
  row of the extracted path typing, from the certificate and the plain bound type; `xOut3`,
  `xOut3_tm`, `xOut3_eq : xOut3 = sOut3`.
* Step 4: `xParts4`, `xPath2_img`, `xOut4`, `xOut4_tm`, `xOut4_eq : xOut4 = sOut4`,
  `xOut4_form`, `xOut4_dcl`.

No premise derivation and no equation of reconstruction is given to the two `let` interfaces:
their only inputs are the derivation, its certificate, the equation naming the base term, and
the conditions.  The store of steps 2 to 4 is `stA3`, with `fnOK` from step 1.

**Any step** through the new interfaces: `x_red1`, `x_red3`, `x_red4`.  The pinned steps and
the trace are those of GDOT-56 (`s_step1` to `s_step4`, `s_trace`).
-/

namespace StoppedBase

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

/-! ## Step 1: the allocation, on extracted parts -/

/-- **The form of the base of the input**: a `let` of a function value, with no comparison
around its introduction rule and one around the `let`. -/
theorem form_cIn :
    splitForm cIn cIn_tm
      = (BaseForm.letFn aInit .nil aCont0 (.snoc .nil .subtyp_refl) :
          BaseForm GP2 ΔP2 innerA .top) := rfl

/-- **The extracted parts of the base of the input.** -/
theorem xParts1 :
    splitLet cIn cIn_tm (rfl : (split cIn).base = innerA)
      = ⟨TopFun, .top, .ty_all_intro aInit, aCont0, .snoc .nil .subtyp_refl⟩ := rfl

/-- **The computed initializer has no comparison around its introduction rule.** -/
theorem xIntro1 :
    noWraps (lamParts (splitLet cIn cIn_tm (rfl : (split cIn).base = innerA)).init).wraps :=
  trivial

/-- **The output of step 1**: the accepted extension at the computed base, in the computed
frames weakened once. -/
def xOut1 : GTy GA3 ΔA3 prog1 .top :=
  allocPlug (letVal stP2 ((split cIn).baseAt (b := innerA) rfl)) (split cIn).frames

/-- **The store and the output are certified**, by the interface on extracted parts. -/
theorem xOut1_certs : fnOK stA3 ∧ tmOK xOut1 :=
  xalloc_certified stP2_fn cIn cIn_tm (rfl : (split cIn).base = innerA) xIntro1
    (fun h => False.elim h)

/-- **It is the output of GDOT-56.** -/
theorem xOut1_eq : xOut1 = sOut1 := rfl

/-- It is the output of GDOT-55. -/
theorem xOut1_cOut : xOut1 = cOut1 := rfl

/-! ## Step 2: the call, at the computed parts of the application -/

/-- **The certificate of the input of step 2**: that of the output of step 1, along
`xOut1_cOut`. -/
theorem xIn2_tm : tmOK cOut1 := (congrArg tmOK xOut1_cOut).mp xOut1_certs.2

/-- **The form of the base after the allocation**: an application, with the accepted parts of
`aCont`. -/
theorem form_cOut1 :
    splitForm cOut1 xIn2_tm
      = (BaseForm.app (appParts aCont) : BaseForm GA3 ΔA3 (.app hA fA) .top) := rfl

/-- **The function typing of that call is not the variable rule**: it has the reflexivity of
the allocation.  The classification keeps it. -/
theorem xFn_form :
    (appParts ((split cOut1).baseAt (b := .app hA fA) rfl)).fn
      = .ty_sub (.ty_var hA_declared) .subtyp_refl := rfl

/-- **The output of step 2**: the output of GDOT-50 at the computed base, in the computed
frames. -/
def xOut2 : GTy GA3 ΔA3 prog2 .top :=
  (split cOut1).frames.plug
    (declPartsOut stA3 ((split cOut1).baseAt (b := .app hA fA) rfl) hA_declared)

/-- **It is certified**, by the declared-type interface, from the two certificates of step
1. -/
theorem xOut2_tm : tmOK xOut2 :=
  split_parts_tm xOut1_certs.1 cOut1 xIn2_tm (rfl : (split cOut1).base = .app hA fA)
    hA_declared (fun _ => ⟨trivial, trivial⟩)

/-- **It is the output of GDOT-56.** -/
theorem xOut2_eq : xOut2 = sOut2 := rfl

/-- It is the output of GDOT-55. -/
theorem xOut2_cOut : xOut2 = cOut2 := rfl

/-! ## Step 3: the path binding, on extracted parts -/

/-- **The certificate of the input of step 3.** -/
theorem xIn3_tm : tmOK cOut2 := (congrArg tmOK xOut2_cOut).mp xOut2_tm

/-- **The form of the base after the call**: a `let` of a path. -/
theorem form_cOut2 :
    splitForm cOut2 xIn3_tm
      = (BaseForm.letPath aPath zc3 wR3 : BaseForm GA3 ΔA3 (.lett (.path fA) zT) .top) := rfl

/-- **The extracted parts of that base.** -/
theorem xParts3 :
    splitLet cOut2 xIn3_tm (rfl : (split cOut2).base = .lett (.path fA) zT)
      = ⟨.top, .top, aPath, zc3, wR3⟩ := rfl

/-- **The image row of the extracted path typing**, from the certificate and the plain bound
type. -/
theorem xPath_img :
    imgOK (splitLet cOut2 xIn3_tm (rfl : (split cOut2).base = .lett (.path fA) zT)).T
      (splitLet cOut2 xIn3_tm (rfl : (split cOut2).base = .lett (.path fA) zT)).init :=
  xpath_img cOut2 xIn3_tm (rfl : (split cOut2).base = .lett (.path fA) zT) rfl

/-- **The output of step 3**: the output of GDOT-52 at the extracted parts, in the computed
frames. -/
def xOut3 : GTy GA3 ΔA3 prog3 .top :=
  (split cOut2).frames.plug
    (pathOut (splitLet cOut2 xIn3_tm (rfl : (split cOut2).base = .lett (.path fA) zT)))

/-- **It is certified**, by the interface on extracted parts. -/
theorem xOut3_tm : tmOK xOut3 :=
  xpath_tm cOut2 xIn3_tm (rfl : (split cOut2).base = .lett (.path fA) zT) xPath_img
    (fun _ => ⟨trivial, trivial⟩)

/-- **It is the output of GDOT-56.** -/
theorem xOut3_eq : xOut3 = sOut3 := rfl

/-- It is the output of GDOT-55. -/
theorem xOut3_cOut : xOut3 = cOut3 := rfl

/-! ## Step 4: the path binding, on extracted parts -/

/-- **The certificate of the input of step 4.** -/
theorem xIn4_tm : tmOK cOut3 := (congrArg tmOK xOut3_cOut).mp xOut3_tm

/-- **The form of the base after the first path binding**: a `let` of a path. -/
theorem form_cOut3 :
    splitForm cOut3 xIn4_tm
      = (BaseForm.letPath aOut3 zc3 wR3 : BaseForm GA3 ΔA3 (.lett (.path fA) zT) .top) := rfl

/-- **The extracted parts of that base.** -/
theorem xParts4 :
    splitLet cOut3 xIn4_tm (rfl : (split cOut3).base = .lett (.path fA) zT)
      = ⟨.top, .top, aOut3, zc3, wR3⟩ := rfl

/-- **The image row of the extracted path typing.** -/
theorem xPath2_img :
    imgOK (splitLet cOut3 xIn4_tm (rfl : (split cOut3).base = .lett (.path fA) zT)).T
      (splitLet cOut3 xIn4_tm (rfl : (split cOut3).base = .lett (.path fA) zT)).init :=
  xpath_img cOut3 xIn4_tm (rfl : (split cOut3).base = .lett (.path fA) zT) rfl

/-- **The output of step 4.** -/
def xOut4 : GTy GA3 ΔA3 (.path fA) .top :=
  (split cOut3).frames.plug
    (pathOut (splitLet cOut3 xIn4_tm (rfl : (split cOut3).base = .lett (.path fA) zT)))

/-- **It is certified**, by the interface on extracted parts. -/
theorem xOut4_tm : tmOK xOut4 :=
  xpath_tm cOut3 xIn4_tm (rfl : (split cOut3).base = .lett (.path fA) zT) xPath2_img
    (fun _ => ⟨trivial, trivial⟩)

/-- **It is the output of GDOT-56.** -/
theorem xOut4_eq : xOut4 = sOut4 := rfl

/-- It is the output of GDOT-55. -/
theorem xOut4_cOut : xOut4 = cOut4 := rfl

/-- **The final typing of `f : ⊤`.** -/
theorem xOut4_form :
    xOut4
      = .ty_sub
          (.ty_sub (.ty_sub (.ty_sub (.ty_var rfl) .subtyp_top) .subtyp_refl) .subtyp_refl)
          .subtyp_refl := rfl

/-- `dclTy` of the final typing. -/
theorem xOut4_dcl : dclTy xOut4 := (tmOK_path xOut4).mp xOut4_tm

/-- The certificate of the final typing, under its name of GDOT-55. -/
theorem xIn5_tm : tmOK cOut4 := (congrArg tmOK xOut4_cOut).mp xOut4_tm

/-- **The form of the final base**: a path. -/
theorem form_cOut4 :
    splitForm cOut4 xIn5_tm
      = (BaseForm.path cOut4 ((tmOK_path cOut4).mp xIn5_tm) :
          BaseForm GA3 ΔA3 (.path fA) .top) := rfl

/-! ## Any step, through the interfaces on extracted parts -/

/-- **Any step of the program**: the allocation, the weakening renaming, the certified store
and the certified output. -/
theorem x_red1 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γP2, progC⟩ c' ρ) :
    c' = ⟨_, γA3, prog1⟩
      ∧ HEq ρ (Rename.succ : Rename ((([] : Sig),x),x) (((([] : Sig),x),x),x))
      ∧ fnOK stA3 ∧ tmOK xOut1 :=
  red_xalloc stP2_fn cIn cIn_tm (rfl : (split cIn).base = innerA) xIntro1
    (fun h => False.elim h) hr

/-- **Any step of `prog2`**: the path binding under one frame. -/
theorem x_red3 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γA3, prog2⟩ c' ρ) :
    c' = ⟨_, γA3, prog3⟩ ∧ HEq ρ (Rename.id : Rename (((([] : Sig),x),x),x) _)
      ∧ tmOK xOut3 :=
  red_xpath cOut2 xIn3_tm (rfl : (split cOut2).base = .lett (.path fA) zT) xPath_img
    (fun _ => ⟨trivial, trivial⟩) hr

/-- **Any step of `prog3`**: the last path binding. -/
theorem x_red4 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γA3, prog3⟩ c' ρ) :
    c' = ⟨_, γA3, .path fA⟩ ∧ HEq ρ (Rename.id : Rename (((([] : Sig),x),x),x) _)
      ∧ tmOK xOut4 :=
  red_xpath cOut3 xIn4_tm (rfl : (split cOut3).base = .lett (.path fA) zT) xPath2_img
    (fun _ => ⟨trivial, trivial⟩) hr

end StoppedBase

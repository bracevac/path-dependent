import StoppedBase.Chain

/-!
# The boundary, with extracted conditions, and a residual base (GDOT-57, new)

The term is `let y = (let z = (let h = λ(v : ⊤). v in f) in z) in y` in the store with `i`,
with the two derivations `bIn2` and `oIn2` of GDOT-55, and `oOut2`, the output of the second.

**The three classifications** (`form_bIn2`, `form_oIn2`, `form_oOut2`), each of a certified
base:

* `bIn2`: a `let` of a function value, no comparison around its introduction rule, and the
  comparison `cOutI` around the `let`.
* `oIn2`: a `let` of a function value, no comparison at all.
* `oOut2`: a `let` of a path, with the comparison `cResI` around it.

**A. `bIn2`**, by the allocation interface on extracted parts.  `xb_parts`: the extracted
parts; `xb_intro`: the condition on the computed initializer.  `xbOut2`, `xbOut2_eq : xbOut2 =
sbOut2`.  `xbOut2_iff`: the exact condition, on the extracted outer comparisons weakened.
**`xbOut2_not_tm`: not certified**, because the extracted condition fails.  `xb_store`.  The
alternative is the accepted `sbAlt2`, certified from the certificates of the computed frames
(`sbAlt2_tm`).  `x_bad2_boundary`.  The base of `xbOut2` is not classified: that output has no
certificate.

**B. `oIn2`**: `xo_parts`, `xo_intro`, `xoOut2`, `xoOut2_eq : xoOut2 = soOut2`,
**`xoOut2_certs`: certified**; the extracted outer comparisons are empty.

**The step after B**, by the path-binding interface on extracted parts, at `oOut2` with the
certificate of B moved along the proved equation (`xoIn3_tm`).  `xo_parts3`: the extracted
comparisons are `cResI`.  `xo_img`: the image row.  `xoOut3`, `xoOut3_eq : xoOut3 = soOut3`.
`xoOut3_iff`: the exact condition on the extracted comparisons.  **`xoOut3_not_tm`: not
certified.**  `xoAlt3_tm`: the accepted `soAlt3` is certified, from the certificate of the
computed frame.  `x_out2_next`.

The conditions are extracted, not assumed and not proved.  These are facts about computed
derivations and their certificates: none says that a term has no typing, and none is a failure
of safety.

**A residual base** (`rLet`): `let h = λ(v : ⊤). v in f`, the function value typed by the
introduction rule **under one comparison by reflexivity**.

* `rLet_tm`: certified.  `split_rLet`: a stopped term, so the whole derivation is the base.
* `form_rLet`: a `let` of a function value whose list of comparisons around the introduction
  rule is `subtyp_refl`; `rLet_wraps`: the extracted list.  `rLet_typing`: the form
  reconstructs `rLet`, with that comparison.
* **`rLet_residual`: the condition `noWraps` fails.**  The extraction does not turn this base
  into the introduction form; the allocation interface does not apply to it, and no result is
  stated for it.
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

/-! ## A. The comparison around the allocation `let` -/

/-- **The form of the base of `bIn2`**: a `let` of a function value, no comparison around its
introduction rule, `cOutI` around the `let`. -/
theorem form_bIn2 :
    splitForm bIn2 bIn2_tm
      = (BaseForm.letFn (V := TopFun) pInit .nil pCont (.snoc .nil cOutI) :
          BaseForm GI ΔI innerI (.sel oI mA4)) := rfl

/-- **The extracted parts of that base.** -/
theorem xb_parts :
    splitLet bIn2 bIn2_tm (rfl : (split bIn2).base = innerI)
      = ⟨TopFun, TopFun, .ty_all_intro pInit, pCont, .snoc .nil cOutI⟩ := rfl

/-- The computed initializer has no comparison around its introduction rule. -/
theorem xb_intro :
    noWraps (lamParts (splitLet bIn2 bIn2_tm (rfl : (split bIn2).base = innerI)).init).wraps :=
  trivial

/-- **The output of A**: the accepted extension at the computed base, in the computed frames
weakened once. -/
def xbOut2 : GTy GI4 ΔI4 progI42 (.sel oI' mA4) :=
  allocPlug (letVal stI ((split bIn2).baseAt (b := innerI) rfl)) (split bIn2).frames

/-- **It is the output of GDOT-56.** -/
theorem xbOut2_eq : xbOut2 = sbOut2 := rfl

/-- The extended store has certified entries. -/
theorem xb_store : fnOK (letVal stI ((split bIn2).baseAt (b := innerI) rfl)).store :=
  xalloc_fn stI_fn bIn2 bIn2_tm (rfl : (split bIn2).base = innerI) xb_intro

/-- **The exact condition, on the extracted data**: the extracted outer comparisons, weakened,
in the spine class. -/
theorem xbOut2_iff :
    tmOK xbOut2
      ↔ (IsPath (Tm.path fI4)
          → (weakWraps (splitLet bIn2 bIn2_tm (rfl : (split bIn2).base = innerI)).T
              (fun _ _ => none)
              (splitLet bIn2 bIn2_tm (rfl : (split bIn2).base = innerI)).wraps).dcl) :=
  xalloc_iff stI bIn2 bIn2_tm (rfl : (split bIn2).base = innerI) xb_intro

/-- **The output of A is not certified**: the extracted condition fails. -/
theorem xbOut2_not_tm : ¬ tmOK xbOut2 := fun h => qWeak_not_dcl (xbOut2_iff.mp h trivial)

/-- **The boundary of A, with the extracted condition**: certified entries and a certified
input; certified entries of the extended store; the computed output not certified; the
accepted alternative, a typing of the same reduct at the same type, certified. -/
theorem x_bad2_boundary :
    fnOK stI ∧ tmOK bIn2
      ∧ fnOK (letVal stI ((split bIn2).baseAt (b := innerI) rfl)).store
      ∧ ¬ tmOK xbOut2 ∧ tmOK sbAlt2 :=
  ⟨stI_fn, bIn2_tm, xb_store, xbOut2_not_tm, sbAlt2_tm⟩

/-! ## B. The comparison on a frame -/

/-- **The form of the base of `oIn2`**: a `let` of a function value, with no comparison. -/
theorem form_oIn2 :
    splitForm oIn2 oIn2_tm
      = (BaseForm.letFn (V := TopFun) pInit .nil pCont .nil : BaseForm GI ΔI innerI TopFun) :=
  rfl

/-- **The extracted parts of that base.** -/
theorem xo_parts :
    splitLet oIn2 oIn2_tm (rfl : (split oIn2).base = innerI)
      = ⟨TopFun, TopFun, .ty_all_intro pInit, pCont, .nil⟩ := rfl

/-- The computed initializer has no comparison around its introduction rule. -/
theorem xo_intro :
    noWraps (lamParts (splitLet oIn2 oIn2_tm (rfl : (split oIn2).base = innerI)).init).wraps :=
  trivial

/-- **The output of B.** -/
def xoOut2 : GTy GI4 ΔI4 progI42 (.sel oI' mA4) :=
  allocPlug (letVal stI ((split oIn2).baseAt (b := innerI) rfl)) (split oIn2).frames

/-- **It is the output of GDOT-56.** -/
theorem xoOut2_eq : xoOut2 = soOut2 := rfl

/-- It is the output of GDOT-55. -/
theorem xoOut2_oOut : xoOut2 = oOut2 := rfl

/-- **The store and the output of B are certified**: the extracted outer comparisons are
empty. -/
theorem xoOut2_certs : fnOK stI4 ∧ tmOK xoOut2 :=
  xalloc_certified stI_fn oIn2 oIn2_tm (rfl : (split oIn2).base = innerI) xo_intro
    (fun _ => trivial)

/-! ## The step after B -/

/-- **The certificate of the input of the next step**: that of the output of B, along
`xoOut2_oOut`. -/
theorem xoIn3_tm : tmOK oOut2 := (congrArg tmOK xoOut2_oOut).mp xoOut2_certs.2

/-- **The form of the base of the output of B**: a `let` of a path, with `cResI` around
it. -/
theorem form_oOut2 :
    splitForm oOut2 xoIn3_tm
      = (BaseForm.letPath (V := TopFun) pBaseCont zCont4 (.snoc .nil cResI) :
          BaseForm GI4 ΔI4 progI4 (.sel oI' mA4)) := rfl

/-- **The extracted parts of that base.** -/
theorem xo_parts3 :
    splitLet oOut2 xoIn3_tm (rfl : (split oOut2).base = progI4)
      = ⟨TopFun, TopFun, pBaseCont, zCont4, .snoc .nil cResI⟩ := rfl

/-- The image row of the extracted path typing, from the certificate and the plain bound
type. -/
theorem xo_img :
    imgOK (splitLet oOut2 xoIn3_tm (rfl : (split oOut2).base = progI4)).T
      (splitLet oOut2 xoIn3_tm (rfl : (split oOut2).base = progI4)).init :=
  xpath_img oOut2 xoIn3_tm (rfl : (split oOut2).base = progI4) rfl

/-- **The output of the next step**: the output of GDOT-52 at the extracted parts, in the
computed frame. -/
def xoOut3 : GTy GI4 ΔI4 progI4 (.sel oI' mA4) :=
  (split oOut2).frames.plug
    (pathOut (splitLet oOut2 xoIn3_tm (rfl : (split oOut2).base = progI4)))

/-- **It is the output of GDOT-56.** -/
theorem xoOut3_eq : xoOut3 = soOut3 := rfl

/-- **The exact condition, on the extracted data**: the extracted comparisons in the spine
class. -/
theorem xoOut3_iff :
    tmOK xoOut3
      ↔ (IsPath (Tm.path (.var .here) : Tm (((((([] : Sig),x),x),x),x),x))
          → (splitLet oOut2 xoIn3_tm (rfl : (split oOut2).base = progI4)).wraps.dcl) :=
  xpath_iff oOut2 xoIn3_tm (rfl : (split oOut2).base = progI4) xo_img

/-- **The output of the next step is not certified**: the extracted condition fails. -/
theorem xoOut3_not_tm : ¬ tmOK xoOut3 := fun h => cResI_not_dcl (xoOut3_iff.mp h trivial).2

/-- **The accepted alternative is certified**, from the certificate of the computed frame. -/
theorem xoAlt3_tm : tmOK soAlt3 :=
  (plug_iff (split oOut2).frames resAlt4).mpr ⟨resAlt4_tm, split_frames_ok oOut2 xoIn3_tm⟩

/-- **The certificate of B does not give the condition of the next step.** -/
theorem x_out2_next : tmOK xoOut2 ∧ ¬ tmOK xoOut3 ∧ tmOK soAlt3 :=
  ⟨xoOut2_certs.2, xoOut3_not_tm, xoAlt3_tm⟩

/-! ## A residual base: comparisons around the introduction rule of the initializer -/

/-- `λ(v : ⊤). v : F`, by the introduction rule under one comparison by reflexivity. -/
def rInit : GTy GI ΔI (.val idLam) TopFun := .ty_sub (.ty_all_intro pInit) .subtyp_refl

/-- **`let h = λ(v : ⊤). v in f : F`**, with that typing of the function value. -/
def rLet : GTy GI ΔI innerI TopFun := .ty_let (T := TopFun) (U := TopFun) rInit pCont

/-- **It is certified.** -/
theorem rLet_tm : tmOK rLet := ⟨trivial, trivial⟩

/-- Its term is stopped: the whole derivation is the base. -/
theorem split_rLet : split rLet = .stop rLet := rfl

/-- **Its form**: a `let` of a function value with one comparison around the introduction
rule. -/
theorem form_rLet :
    splitForm rLet rLet_tm
      = (BaseForm.letFn (V := TopFun) pInit (.snoc .nil .subtyp_refl) pCont .nil :
          BaseForm GI ΔI innerI TopFun) := rfl

/-- **The form reconstructs the derivation**, with that comparison. -/
theorem rLet_typing : (splitForm rLet rLet_tm).typing = rLet := splitForm_typing rLet rLet_tm

/-- **The extracted list of comparisons around the introduction rule.** -/
theorem rLet_wraps :
    (lamParts (splitLet rLet rLet_tm (rfl : (split rLet).base = innerI)).init).wraps
      = .snoc .nil .subtyp_refl := rfl

/-- **The condition of the allocation interface fails**: the extraction does not make this
base an introduction form. -/
theorem rLet_residual :
    ¬ noWraps (lamParts (splitLet rLet rLet_tm (rfl : (split rLet).base = innerI)).init).wraps :=
  fun h => h

end StoppedBase

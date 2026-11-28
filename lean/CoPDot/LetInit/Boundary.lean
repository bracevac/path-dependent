import LetInit.Chain

/-!
# The initializer step does not carry the condition of the next step (GDOT-53, new)

In the store `stI` of GDOT-49 (`o`, `f`, `i = λ(u : F). u`), with the accepted `iDecl`
(`i f : F`, the call at the declared type), `iArg`, `zCont` and the comparison
`cOutI : F <: o.A` of GDOT-50, which is not in the spine class.

**The input** `iLetWrapped`: `let z = i f in z : F`, by the ordinary `let` rule with `iDecl`
and `zCont` (`iLet`), under `cOutI` around the `let`.  It is certified (`iLetWrapped_tm`): at
a `let` the wrapper is not read.

**The first step, by this project.**  `iLetOut` is `letPartsOut stI iDecl … zCont` at the
wrapper `cOutI`.

* **It is certified** (`iLetOut_tm`), by `let_parts_tm`.  The comparison around the `let` is
  outside the spine class (`cOutI_not_dcl`, GDOT-50), and the theorem asks nothing of it.
* **It is the derivation `zWrapped` of GDOT-52** (`iLetOut_eq`), proved by unfolding; its form
  is `iLetOut_form`.

**The second step, by GDOT-52, from those premises.**  The path premise is `iPath`, the typing
that the inner call returned; it is `iArg` (`iPath_eq`), and the row of the bound type holds
for it (`iPath_img`).

* `iLetOut2` is `letPathWrapOut iPath zCont` at the same wrapper.  **It is the output `zOut` of
  GDOT-52** (`iLetOut2_eq`), and **it is not certified** (`iLetOut2_not_tm`, by the checked
  `zOut_not_tm`): the continuation is a path and `cOutI` is not in the spine class.
* The accepted `resAlt` is a certified typing of the same reduct at the same type.

**The two pinned steps** (`iLet_step1`, `iLet_step2`).

`iLet_boundary` collects these.  The certificate of the first output does not give the wrapper
condition of the next step: the wrappers around a `let` are not read while the term is a
`let`, and become readable when the `let` is gone.  This is about the certificate of the
derivation `iLetOut2`, which is a typing of the reduct `f`; it is not a statement that the
reduct is untypable, and not a failure of safety.

The image row of the next step is likewise not given by the certificate of the first output
in general; here the bound type is in the row `plain`.  The obstruction of GDOT-52 at a
recursive bound type (`PathLet.imgLet_boundary`) stands.
-/

namespace LetInit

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

/-! ## The input -/

/-- **`let z = i f in z : F`**, the inner call by the accepted `iDecl`. -/
def iLet : GTy GI ΔI (.lett (.app iI fI) (.path (.var .here))) TopFun :=
  .ty_let (T := TopFun) (U := TopFun) iDecl zCont

theorem iLet_tm : tmOK iLet := (tmOK_let (U := TopFun) iDecl zCont).mpr ⟨iDecl_tm, trivial⟩

/-- **The `let` at `o.A`**: under the comparison `cOutI`. -/
def iLetWrapped : GTy GI ΔI (.lett (.app iI fI) (.path (.var .here))) (.sel oI mA4) :=
  .ty_sub iLet cOutI

/-- **The input is certified.** -/
theorem iLetWrapped_tm : tmOK iLetWrapped :=
  (tmOK_wraps_let (.snoc .nil cOutI) iLet).mpr iLet_tm

/-! ## The first step -/

/-- **The output of the initializer step**, computed from the actual inner call. -/
def iLetOut : GTy GI ΔI (.lett (.path fI) (.path (.var .here))) (.sel oI mA4) :=
  letPartsOut (V := TopFun) stI iDecl i_declared zCont (.snoc .nil cOutI)

/-- **It is certified**, with no condition on the comparison around the `let`. -/
theorem iLetOut_tm : tmOK iLetOut :=
  let_parts_tm (V := TopFun) stI_fn iDecl i_declared zCont (.snoc .nil cOutI) iLetWrapped_tm
    (fun _ => trivial)

/-- **It is the wrapped `let` of GDOT-52.** -/
theorem iLetOut_eq : iLetOut = zWrapped := rfl

/-- Its form. -/
theorem iLetOut_form :
    iLetOut = .ty_sub (.ty_let (T := TopFun) (U := TopFun) iArg zCont) cOutI := rfl

/-! ## The second step -/

/-- **The typing that the inner call returns.** -/
def iPath : GTy GI ΔI (.path fI) TopFun := declPartsOut stI iDecl i_declared

/-- It is the argument typing. -/
theorem iPath_eq : iPath = iArg := rfl

/-- **The row of the bound type holds for it.** -/
theorem iPath_img : imgOK (TopFun : Ty (((([] : Sig),x),x),x)) iPath := imgAt_var _ _

/-- **The output of GDOT-52 from those premises.** -/
def iLetOut2 : GTy GI ΔI (.path fI) (.sel oI mA4) :=
  letPathWrapOut (V := TopFun) iPath zCont (.snoc .nil cOutI)

/-- **It is the output `zOut` of GDOT-52.** -/
theorem iLetOut2_eq : iLetOut2 = zOut := rfl

/-- **It is not certified.** -/
theorem iLetOut2_not_tm : ¬ tmOK iLetOut2 := by
  rw [iLetOut2_eq]
  exact zOut_not_tm

/-! ## The pinned steps -/

/-- The pinned step `let z = i f in z ⟼ let z = f in z`, inside the initializer. -/
theorem iLet_step1 :
    PDot.Source.Red ⟨_, γI, .lett (.app iI fI) (.path (.var .here))⟩
      ⟨_, γI, .lett (.path fI) (.path (.var .here))⟩ Rename.id :=
  red_let_tgt_id (.red_app i_lookups)

/-- The pinned step `let z = f in z ⟼ f`. -/
theorem iLet_step2 :
    PDot.Source.Red ⟨_, γI, .lett (.path fI) (.path (.var .here))⟩ ⟨_, γI, .path fI⟩
      Rename.id :=
  .red_let_path

/-! ## The boundary -/

/-- **The initializer step does not carry the wrapper condition of the next step**: certified
entries, a certified input under a comparison outside the spine class, a certified output of
the initializer step, the image row for the returned typing, the output of the next step not
certified, and a certified typing of the same reduct at the same type. -/
theorem iLet_boundary :
    fnOK stI ∧ tmOK iLetWrapped ∧ ¬ dclSub cOutI ∧ tmOK iLetOut
      ∧ imgOK (TopFun : Ty (((([] : Sig),x),x),x)) iPath ∧ ¬ tmOK iLetOut2 ∧ tmOK resAlt :=
  ⟨stI_fn, iLetWrapped_tm, cOutI_not_dcl, iLetOut_tm, iPath_img, iLetOut2_not_tm, resAlt_tm⟩

end LetInit

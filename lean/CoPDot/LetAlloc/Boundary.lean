import LetAlloc.Chain

/-!
# Inner wrappers and outer wrappers at an allocation inside an initializer (GDOT-54, new)

Both cases are in the store `stI` of GDOT-49 and type the same term,
`let z = (let h = λ(v : ⊤). v in f) in z`.  They differ in where the comparison
`cOutI : F <: o.A` of GDOT-50 sits.  Its actual weakening is `cResI` and is outside the spine
class (`cOutI_weak`, `cOutI_weak_not_dcl`, GDOT-51).  Each negative statement is about one
computed derivation, which is a typing of its reduct.

**A. The comparison around the inner `let`** (`badIn`).  The initializer typing is the
accepted `pWrapped` of GDOT-51, the inner `let` under `cOutI`.  The outer continuation is the
variable rule for `z` at `o.A` (`bCont`).  No outer wrapper.

* The input is certified (`badIn_tm`).  The store that the extension returns is `stI4`
  (`badStore_eq`), with `fnOK` (`stI4_fn`, GDOT-51).
* **The continuation that the extension returns is `pOut`** (`badCont_eq`), which is not
  certified (`pOut_not_tm`, GDOT-51).
* `badOut` is the output computed from the record; its form is the `let` rule with `pOut` and
  the weakened continuation premise (`badOut_form`, `weakCont_bCont`).  **It is not certified**
  (`badOut_not_tm`), by the exact decomposition `letAllocOut_iff`: the certificate of a `let`
  reads its initializer typing.
* `badAlt`: the `let` rule with the accepted `resAlt4` in place of `pOut` and the same weakened
  continuation premise.  **A certified typing of the same reduct at the same type in the same
  extended store** (`badAlt_tm`).
* `bad_step`: the pinned step.  `badInner_boundary` collects these.

**B. The comparison around the outer `let`** (`outIn`).  The initializer typing is the
accepted `pLet`, the inner `let` with no wrapper.  The outer continuation is the variable rule
for `z` at `F` (`zCont`, GDOT-52).  `cOutI` is around the outer `let`.

* The input is certified (`outIn_tm`).  The inner continuation `pBaseCont` is certified
  (`pBaseCont_tm`, GDOT-51).
* `outOut` is the output computed from the record.  **It is certified** (`outOut_tm`), by the
  general result `let_alloc_tm`; the inner wrappers are none.
* `outOut_form`: the `let` rule with `pBaseCont` and the weakened continuation premise, under
  `cResI`, **the actual weakened outer comparison, which is outside the spine class**
  (`qWeak_not_dcl`, GDOT-51).
* The pinned step is that of case A: the term is the same.  `outWrap_control` collects these.

So the condition of this step is on the inner wrappers and not on the outer ones.  Case B is a
control for where the condition sits.  It says nothing about the step after it: by GDOT-52 and
GDOT-53 an outer comparison outside the spine class can make a later output uncertified.
-/

namespace LetAlloc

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

/-- `let z = (let h = λ(v : ⊤). v in f) in z`, in the store with `i`. -/
abbrev progI : Tm (((([] : Sig),x),x),x) :=
  .lett (.lett (.val idLam) (.path fI4)) (.path (.var .here))

/-- `let z = f in z`, in the store extended by `h`. -/
abbrev progI4 : Tm ((((([] : Sig),x),x),x),x) := .lett (.path fI4) (.path (.var .here))

/-- **The pinned step**: the allocation of `h` inside the initializer. -/
theorem bad_step : PDot.Source.Red ⟨_, γI, progI⟩ ⟨_, γI4, progI4⟩ Rename.succ :=
  let_alloc_step γI idLam (.path fI4) (.path (.var .here))

/-! ## A. The comparison around the inner `let` -/

/-- The outer continuation: `z : o.A`, by the variable rule. -/
def bCont :
    GTy (GI.cons (.sel oI mA4)) ΔI.lift (.path (.var .here))
      (Ty.weaken (.sel oI mA4 : Ty (((([] : Sig),x),x),x))) :=
  .ty_var rfl

/-- **The input**: the outer `let` whose initializer typing is `pWrapped`. -/
def badIn : GTy GI ΔI progI (.sel oI mA4) :=
  .ty_let (T := .sel oI mA4) (U := .sel oI mA4) pWrapped bCont

/-- **The input is certified.** -/
theorem badIn_tm : tmOK badIn := (tmOK_let pWrapped bCont).mpr ⟨pWrapped_tm, trivial⟩

/-- The store that the extension returns is the store of GDOT-51. -/
theorem badStore_eq : (letVal stI pWrapped).store = stI4 := rfl

/-- **The continuation that the extension returns is `pOut`.** -/
theorem badCont_eq : (letVal stI pWrapped).cont = pOut := rfl

/-- The variable rule for `z` at `o.A`, in the extended context. -/
def bCont4 :
    GTy (GI4.cons (.sel oI' mA4)) ΔI4.lift (.path (.var .here))
      (Ty.weaken (.sel oI' mA4 : Ty ((((([] : Sig),x),x),x),x))) :=
  .ty_var rfl

/-- The outer continuation premise weakened below `z` is that variable rule. -/
theorem weakCont_bCont : weakCont TopFun (fun _ _ => none) bCont = bCont4 := rfl

/-- **The output computed from the record.** -/
def badOut : GTy GI4 ΔI4 progI4 (.sel oI' mA4) :=
  letAllocOut (letVal stI pWrapped) bCont .nil

/-- Its form: the `let` rule with `pOut` and the weakened continuation premise. -/
theorem badOut_form :
    badOut = .ty_let (T := .sel oI' mA4) (U := .sel oI' mA4) pOut bCont4 := rfl

/-- **It is not certified**: the certificate of a `let` reads its initializer typing, which is
`pOut`. -/
theorem badOut_not_tm : ¬ tmOK badOut := fun h =>
  pOut_not_tm ((letAllocOut_iff (letVal stI pWrapped) bCont .nil).mp h).1

/-- **A typing of the same reduct at the same type in the same extended store**, with the
accepted `resAlt4` as initializer typing. -/
def badAlt : GTy GI4 ΔI4 progI4 (.sel oI' mA4) :=
  .ty_let (T := .sel oI' mA4) (U := .sel oI' mA4) resAlt4
    (weakCont TopFun (fun _ _ => none) bCont)

/-- **It is certified.** -/
theorem badAlt_tm : tmOK badAlt :=
  (tmOK_let resAlt4 (weakCont TopFun (fun _ _ => none) bCont)).mpr
    ⟨resAlt4_tm, weakCont_tm TopFun (fun _ _ => none) bCont trivial⟩

/-- **The boundary at the inner wrapper**: certified entries and a certified input; certified
entries of the extended store; the returned continuation and the computed output not
certified; a certified typing of the same reduct at the same type. -/
theorem badInner_boundary :
    fnOK stI ∧ tmOK badIn ∧ fnOK stI4 ∧ ¬ tmOK pOut ∧ ¬ tmOK badOut ∧ tmOK badAlt :=
  ⟨stI_fn, badIn_tm, stI4_fn, pOut_not_tm, badOut_not_tm, badAlt_tm⟩

/-! ## B. The comparison around the outer `let` -/

/-- **The input**: the outer `let` whose initializer typing is `pLet`, under `cOutI`. -/
def outIn : GTy GI ΔI progI (.sel oI mA4) :=
  .ty_sub (.ty_let (T := TopFun) (U := TopFun) pLet zCont) cOutI

/-- **The input is certified.** -/
theorem outIn_tm : tmOK outIn :=
  (tmOK_wraps_let (.snoc .nil cOutI) (.ty_let (T := TopFun) (U := TopFun) pLet zCont)).mpr
    ((tmOK_let (U := TopFun) pLet zCont).mpr ⟨pLet_tm, trivial⟩)

/-- The store that the extension returns is the store of GDOT-51. -/
theorem outStore_eq : (letVal stI pLet).store = stI4 := rfl

/-- The continuation that the extension returns is `pBaseCont`. -/
theorem outCont_eq : (letVal stI pLet).cont = pBaseCont := rfl

/-- **The output computed from the record.** -/
def outOut : GTy GI4 ΔI4 progI4 (.sel oI' mA4) :=
  letAllocOut (V := TopFun) (letVal stI pLet) zCont (.snoc .nil cOutI)

/-- **It is certified**, by the general result: there is no inner wrapper, and nothing is
asked of the outer one. -/
theorem outOut_tm : tmOK outOut :=
  let_alloc_tm (R := TopFun) (V := TopFun) stI pInit pCont .nil zCont (.snoc .nil cOutI)
    outIn_tm (fun _ => trivial)

/-- The variable rule for `z` at `F`, in the extended context. -/
def zCont4 : GTy (GI4.cons TopFun) ΔI4.lift (.path (.var .here)) TopFun := .ty_var rfl

/-- **Its form**: the `let` rule with `pBaseCont` and the weakened continuation premise, under
the actual weakened outer comparison `cResI`. -/
theorem outOut_form :
    outOut = .ty_sub (.ty_let (T := TopFun) (U := TopFun) pBaseCont zCont4) cResI := rfl

/-- **The control for the location of the condition**: a certified input, a certified inner
continuation, the weakened outer comparison outside the spine class, and the computed output
certified, with certified entries of the extended store. -/
theorem outWrap_control :
    tmOK outIn ∧ tmOK pBaseCont
      ∧ ¬ dclSub (gweakenSub TopFun (fun _ _ => none) cOutI)
      ∧ ¬ (weakWraps TopFun (fun _ _ => none)
          (Wraps.snoc .nil cOutI : Wraps GI ΔI TopFun (.sel oI mA4))).dcl
      ∧ fnOK stI4 ∧ tmOK outOut :=
  ⟨outIn_tm, pBaseCont_tm, cOutI_weak_not_dcl, qWeak_not_dcl, stI4_fn, outOut_tm⟩

end LetAlloc

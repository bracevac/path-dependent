import SubAlloc.Chain

/-!
# Allocation under wrappers: the condition at the continuation (GDOT-51, new)

Both cases are in the store `stI` of GDOT-49 (`o`, `f`, `i`), with the comparison `cOutI` of
GDOT-50 around a whole `let`: `F <: o.A`, the lower bound read at a declaration typing of `o`
under a subsumption by reflexivity.

**The actual weakening of that comparison** (`cOutI_weak`): the accepted `gweakenSub` of
`cOutI` under the new function variable is, by unfolding, the comparison `cResI` of GDOT-49:
the same reading in the extended context.  **It is not in the spine class**
(`cOutI_weak_not_dcl`), by the proof for that term (`cResI_not_dcl`).  This is not obtained
from the failure of `cOutI` by forward preservation.

**A. A path continuation** (`pWrapped`).  `pLet` is `let h = λ(v : ⊤). v in f : F`, by the
ordinary `let` rule with the introduction rule and the variable rule for `f`.
`pWrapped = ty_sub pLet cOutI`.

* The `let` and the wrapped input are certified (`pLet_tm`, `pWrapped_tm`).
* The extended store `stI4` has certified entries (`stI4_fn`), by `wrap_alloc_fn`.
* The base continuation `pBaseCont`, the continuation that the extension returns at `pLet`,
  is certified (`pBaseCont_tm`, by `alloc_tm` of GDOT-47); it is the variable rule for `f`
  (`pBaseCont_form`).
* **The continuation that the extension returns at `pWrapped`** is `pOut`; its form is the
  base continuation under `cResI` (`pOut_form`).  **It is not certified** (`pOut_not_tm`), by
  the equivalence `wrap_alloc_iff`: the continuation term is a path.
* **A certified typing of the same term at the same type in the extended store**: `resAlt4`,
  the accepted weakening of the accepted `resAlt` (`resAlt4_tm`, by `tmOK_gweaken`);
  `resAlt4_form`.
* `pLet_boundary` collects these.  The negative is about the derivation `pOut`, which is a
  typing of the continuation.

**B. A continuation that is not a path** (`qWrapped`).  `qLet` is
`let h = λ(v : ⊤). v in λ(v : ⊤). v : F`.  `qWrapped = ty_sub qLet cOutI`.

* **The continuation that the extension returns is certified** (`qOut_tm`), by the exact
  condition: the continuation term is a function value.  Its form: the introduction rule under
  `cResI` (`qOut_form`).
* The wrappers are not all in the spine class, before weakening (`qWraps_not_dcl`) and after
  (`qWeak_not_dcl`): the uniform corollary does not apply.
* The extended store is the one of case A (`qStore_eq`).
* `qLet_conditional` collects these.
-/

namespace SubAlloc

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

/-! ## The actual weakening of the comparison -/

/-- **The weakening of `cOutI` under the new function variable is `cResI`.** -/
theorem cOutI_weak : gweakenSub TopFun (fun _ _ => none) cOutI = cResI := rfl

/-- **The weakened comparison is not in the spine class.** -/
theorem cOutI_weak_not_dcl : ¬ dclSub (gweakenSub TopFun (fun _ _ => none) cOutI) := by
  rw [cOutI_weak]
  exact cResI_not_dcl

/-! ## A. A path continuation -/

/-- `…, i ↦ …, h ↦ λ(v : ⊤). v`. -/
abbrev γI4 : Store ((((([] : Sig),x),x),x),x) := γI.cons idLam
abbrev GI4 : Ctx ((((([] : Sig),x),x),x),x) := GI.cons TopFun
abbrev ΔI4 : SCl ((((([] : Sig),x),x),x),x) := ΔI.lift

/-- `f`, below `h`. -/
abbrev fI4 : Path ((((([] : Sig),x),x),x),x) := .var (.there (.there .here))

/-- The initializer premise: the body of the function value, by the variable rule. -/
def pInit : GTy (GI.cons .top) ΔI.lift (.path (.var .here)) .top := .ty_var rfl

/-- The continuation premise: `f : F`, by the variable rule. -/
def pCont : GTy GI4 ΔI4 (.path fI4) TopFun := .ty_var rfl

/-- **`let h = λ(v : ⊤). v in f : F`.** -/
def pLet : GTy GI ΔI (.lett (.val idLam) (.path fI4)) TopFun :=
  .ty_let (T := TopFun) (U := TopFun) (.ty_all_intro pInit) pCont

/-- The `let` is certified. -/
theorem pLet_tm : tmOK pLet := ⟨trivial, trivial⟩

/-- **The `let` at `o.A`**: under the comparison `cOutI`. -/
def pWrapped : GTy GI ΔI (.lett (.val idLam) (.path fI4)) (.sel oI mA4) := .ty_sub pLet cOutI

/-- **The wrapped input is certified**: the wrapper is not read at a `let`. -/
theorem pWrapped_tm : tmOK pWrapped := (tmOK_wraps_let (.snoc .nil cOutI) pLet).mpr pLet_tm

/-- **The store that the extension returns at the wrapped input.** -/
def stI4 : GStoreTy γI4 GI4 ΔI4 := (letVal stI pWrapped).store

theorem stI4_form : stI4 = .lam stI pInit := rfl

/-- **Its function entries are certified.** -/
theorem stI4_fn : fnOK stI4 :=
  wrap_alloc_fn stI_fn (V := TopFun) pInit pCont (.snoc .nil cOutI) pWrapped_tm

/-- The base continuation: what the extension returns at the `let` without the wrapper. -/
def pBaseCont : GTy GI4 ΔI4 (.path fI4) TopFun := (letVal stI pLet).cont

/-- **The base continuation is certified**, by GDOT-47. -/
theorem pBaseCont_tm : tmOK pBaseCont := alloc_tm stI (V := TopFun) pInit pCont pLet_tm

/-- It is the variable rule for `f`. -/
theorem pBaseCont_form : pBaseCont = .ty_var rfl := rfl

/-- **The continuation that the extension returns at the wrapped input.** -/
def pOut : GTy GI4 ΔI4 (.path fI4) (.sel oI' mA4) := (letVal stI pWrapped).cont

/-- **Its form**: the base continuation under the weakened comparison. -/
theorem pOut_form : pOut = .ty_sub pBaseCont cResI := rfl

/-- **It is not certified**, by the exact condition: the continuation term is a path and the
weakened comparison is not in the spine class. -/
theorem pOut_not_tm : ¬ tmOK pOut := fun h =>
  cOutI_weak_not_dcl
    (((wrap_alloc_iff stI (V := TopFun) pInit pCont (.snoc .nil cOutI) pWrapped_tm).mp h)
      trivial).2

/-- A typing of `f` at `o.A` in the extended store: the accepted weakening of `resAlt`. -/
def resAlt4 : GTy GI4 ΔI4 (.path fI4) (.sel oI' mA4) := gweaken TopFun (fun _ _ => none) resAlt

/-- **It is certified.** -/
theorem resAlt4_tm : tmOK resAlt4 := tmOK_gweaken TopFun (fun _ _ => none) resAlt resAlt_tm

theorem resAlt4_form :
    resAlt4 = .ty_sub (.ty_var rfl) (.subtyp_sel2 (S := TopFun) (T := TopFun) oDeclI') := rfl

/-- **The boundary at a path continuation**: certified entries, a certified `let`, a certified
wrapped input, certified entries of the extended store, a certified base continuation, the
weakened comparison outside the spine class, the continuation that the extension returns not
certified, and a certified typing of the same term at the same type. -/
theorem pLet_boundary :
    fnOK stI ∧ tmOK pLet ∧ tmOK pWrapped ∧ fnOK stI4 ∧ tmOK pBaseCont
      ∧ ¬ dclSub (gweakenSub TopFun (fun _ _ => none) cOutI) ∧ ¬ tmOK pOut ∧ tmOK resAlt4 :=
  ⟨stI_fn, pLet_tm, pWrapped_tm, stI4_fn, pBaseCont_tm, cOutI_weak_not_dcl, pOut_not_tm,
    resAlt4_tm⟩

/-! ## B. A continuation that is not a path -/

/-- The continuation premise: the function value `λ(v : ⊤). v` at `F`. -/
def qCont : GTy GI4 ΔI4 (.val idLam) TopFun := .ty_all_intro (.ty_var rfl)

/-- **`let h = λ(v : ⊤). v in λ(v : ⊤). v : F`.** -/
def qLet : GTy GI ΔI (.lett (.val idLam) (.val idLam)) TopFun :=
  .ty_let (T := TopFun) (U := TopFun) (.ty_all_intro pInit) qCont

theorem qLet_tm : tmOK qLet := ⟨trivial, trivial⟩

/-- **The `let` at `o.A`**: under the comparison `cOutI`. -/
def qWrapped : GTy GI ΔI (.lett (.val idLam) (.val idLam)) (.sel oI mA4) := .ty_sub qLet cOutI

theorem qWrapped_tm : tmOK qWrapped := (tmOK_wraps_let (.snoc .nil cOutI) qLet).mpr qLet_tm

/-- The extended store is the one of case A. -/
theorem qStore_eq : (letVal stI qWrapped).store = stI4 := rfl

/-- **The continuation that the extension returns at the wrapped input.** -/
def qOut : GTy GI4 ΔI4 (.val idLam) (.sel oI' mA4) := (letVal stI qWrapped).cont

/-- **It is certified**, by the exact condition: the continuation term is not a path. -/
theorem qOut_tm : tmOK qOut :=
  (wrap_alloc_iff stI (V := TopFun) pInit qCont (.snoc .nil cOutI) qWrapped_tm).mpr
    (fun h => False.elim h)

/-- Its form: the introduction rule under the weakened comparison. -/
theorem qOut_form : qOut = .ty_sub (.ty_all_intro (.ty_var rfl)) cResI := rfl

/-- The wrappers are not all in the spine class. -/
theorem qWraps_not_dcl : ¬ (Wraps.snoc .nil cOutI : Wraps GI ΔI TopFun (.sel oI mA4)).dcl :=
  fun h => cOutI_not_dcl h.2

/-- Nor are the weakened wrappers. -/
theorem qWeak_not_dcl :
    ¬ (weakWraps TopFun (fun _ _ => none)
        (Wraps.snoc .nil cOutI : Wraps GI ΔI TopFun (.sel oI mA4))).dcl :=
  fun h => cOutI_weak_not_dcl h.2

/-- **The exact condition is weaker than the uniform one**: a certified wrapped `let` whose
comparison is outside the spine class, before and after weakening, at a continuation that is
not a path, with a certified continuation. -/
theorem qLet_conditional :
    tmOK qWrapped
      ∧ ¬ (Wraps.snoc .nil cOutI : Wraps GI ΔI TopFun (.sel oI mA4)).dcl
      ∧ ¬ (weakWraps TopFun (fun _ _ => none)
          (Wraps.snoc .nil cOutI : Wraps GI ΔI TopFun (.sel oI mA4))).dcl
      ∧ tmOK qOut :=
  ⟨qWrapped_tm, qWraps_not_dcl, qWeak_not_dcl, qOut_tm⟩

end SubAlloc

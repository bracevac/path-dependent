import SubCall.Chain

/-!
# Applications under wrappers: why the wrapper condition is asked (GDOT-50, new)

Both cases use a store of GDOT-49 and a call at the declared function type, with one
comparison around the whole call.  The comparison reads the lower bound `F <: o.A` at a
declaration typing of `o` under a subsumption by reflexivity; it is not in the spine class.
It is the same kind of comparison as `cResI` and `cRes` of GDOT-49, which were result
comparisons inside the function typing, under the parameter.  Here it is in the context of the
call, around the application.

**A. A path result** (`iWrapped`, in `stI`).  `iDecl` is `i f : F`, the call of
`i = λ(u : F). u` at its declared type `∀(u : F) F`.  `iWrapped = ty_sub iDecl cOutI` is that
call at `o.A`.

* The base call is certified (`iDecl_tm`), and so is the wrapped input (`iWrapped_tm`): at an
  application the wrapper is not read.
* The output of the base call is certified (`iBaseOut_tm`); it is the argument typing
  (`iBaseOut_eq`).
* The stored body is a path (`i_body_path`, GDOT-49), and `cOutI` is not in `dclSub`
  (`cOutI_not_dcl`).
* **The output under that comparison is not certified** (`iWrapOut_not_tm`), by the
  equivalence `decl_wrap_iff`.  Its form: the argument typing under `cOutI`
  (`iWrapOut_form`).
* The reduct `f` has a certified typing at `o.A`: the accepted `resAlt` (`resAlt_tm`).
* `iWrap_boundary` collects these.  The negative is about the derivation `iWrapOut`.  The
  reduct is typed, by `iWrapOut` itself, and has a certified typing.

**B. A result that is not a path** (`wWrapped`, in `stW`).  `wDecl` is `w f : F`, the call of
`w = λ(u : ⊤). λ(v : ⊤). v` at its declared type `∀(u : ⊤) F`.  `wWrapped = ty_sub wDecl cOutW`.

* The stored body is a function value (`w_body_not_path`, GDOT-49).  The wrapper condition
  holds vacuously, and **the output is certified** (`wWrapOut_tm`), by the conditional
  theorem.
* `cOutW` is not in `dclSub` (`cOutW_not_dcl`), so the wrappers are not all in the spine class
  (`wWraps_not_dcl`): the uniform corollary does not apply.
* `wWrapOut_form`: the output is the function value under `cOutW`.
* `wWrapOut_eq`: **it is the output `wOut` of GDOT-49**, proved by unfolding.  There the
  comparison was the result comparison of the function typing, under the parameter; here it is
  around the call.  The two inputs are different derivations (`wWrapped_ne`).
* `wWrap_conditional` collects these.

Nothing here weakens the premise that the wrapped input is certified.
-/

namespace SubCall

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

/-! ## A. A path result -/

/-- **`i f : F`**, at the declared function type of `i`. -/
def iDecl : GTy GI ΔI (.app iI fI) TopFun :=
  .ty_all_elim (S := TopFun) (T := TopFun) (.ty_var i_declared) iArg

/-- The base call is certified. -/
theorem iDecl_tm : tmOK iDecl := ⟨trivial, imgAt_var _ _⟩

/-- It is a call at the declared function type. -/
theorem iDecl_decl : declCall iDecl := i_declared

/-- **`F <: o.A` in the context of the call**: the lower bound, read at the declaration typing
of `o` under a subsumption by reflexivity. -/
def cOutI : GSub GI ΔI TopFun (.sel oI mA4) := .subtyp_sel2 (.ty_sub oDeclI .subtyp_refl)

/-- **It is not in the spine class.** -/
theorem cOutI_not_dcl : ¬ dclSub cOutI := fun h =>
  h.elim (fun a => False.elim a.2) (fun b => False.elim b.2)

/-- **`i f : o.A`**: the call at the declared type, under that comparison. -/
def iWrapped : GTy GI ΔI (.app iI fI) (.sel oI mA4) := .ty_sub iDecl cOutI

/-- Its parts: the application rule of `iDecl`, and the one wrapper. -/
theorem iWrapped_parts :
    appParts iWrapped = ⟨TopFun, TopFun, .ty_var i_declared, iArg, .snoc .nil cOutI⟩ := rfl

/-- **The wrapped input is certified**: the wrapper is not read at an application. -/
theorem iWrapped_tm : tmOK iWrapped := (tmOK_wraps_app (.snoc .nil cOutI) iDecl).mpr iDecl_tm

/-- The output of the base call. -/
def iBaseOut : GTy GI ΔI (.path fI) TopFun :=
  declOut stI (.ty_var i_declared) (S := TopFun) (T := TopFun) i_declared iArg

/-- **The output of the base call is certified**, by the theorem of GDOT-48. -/
theorem iBaseOut_tm : tmOK iBaseOut :=
  declOut_tm stI_fn (.ty_var i_declared) i_declared iArg iDecl_tm

/-- It is the argument typing. -/
theorem iBaseOut_eq : iBaseOut = iArg := rfl

/-- **The output under the comparison.** -/
def iWrapOut : GTy GI ΔI (.path fI) (.sel oI mA4) :=
  declWrapOut stI (.ty_var i_declared) (S := TopFun) (T := TopFun) i_declared iArg
    (.snoc .nil cOutI)

/-- Its form: the argument typing under `cOutI`. -/
theorem iWrapOut_form : iWrapOut = .ty_sub iArg cOutI := rfl

/-- It is the output computed from the wrapped input. -/
theorem iWrapOut_parts : iWrapOut = declPartsOut stI iWrapped i_declared := rfl

/-- **The output under the comparison is not certified**, by the equivalence: the stored body
is a path and the comparison is not in the spine class. -/
theorem iWrapOut_not_tm : ¬ tmOK iWrapOut := fun h =>
  cOutI_not_dcl
    (((decl_wrap_iff stI_fn (.ty_var i_declared) i_declared iArg (.snoc .nil cOutI)
      iWrapped_tm).mp h) i_body_path).2

/-- **The boundary at a path result**: certified entries, a certified base call, a certified
wrapped input, a certified base output, a stored body that is a path, a comparison outside the
spine class, the wrapped output not certified, and a certified typing of the same reduct at
the same type. -/
theorem iWrap_boundary :
    fnOK stI ∧ tmOK iDecl ∧ tmOK iWrapped ∧ tmOK iBaseOut
      ∧ IsPath (fnBody stI .here i_declared).body ∧ ¬ dclSub cOutI ∧ ¬ tmOK iWrapOut
      ∧ tmOK resAlt :=
  ⟨stI_fn, iDecl_tm, iWrapped_tm, iBaseOut_tm, i_body_path, cOutI_not_dcl, iWrapOut_not_tm,
    resAlt_tm⟩

/-! ## B. A result that is not a path -/

/-- **`w f : F`**, at the declared function type of `w`. -/
def wDecl : GTy GW ΔW (.app wW fW) TopFun :=
  .ty_all_elim (S := .top) (T := TopFun) (.ty_var w_declared) wArg

/-- The base call is certified. -/
theorem wDecl_tm : tmOK wDecl := ⟨trivial, ⟨trivial, trivial⟩⟩

theorem wDecl_decl : declCall wDecl := w_declared

/-- **`F <: o.A` in the context of the call.** -/
def cOutW : GSub GW ΔW TopFun (.sel oW mA4) := .subtyp_sel2 (.ty_sub oDeclW .subtyp_refl)

/-- **It is not in the spine class.** -/
theorem cOutW_not_dcl : ¬ dclSub cOutW := fun h =>
  h.elim (fun a => False.elim a.2) (fun b => False.elim b.2)

/-- **`w f : o.A`**: the call at the declared type, under that comparison. -/
def wWrapped : GTy GW ΔW (.app wW fW) (.sel oW mA4) := .ty_sub wDecl cOutW

/-- The wrapped input is certified. -/
theorem wWrapped_tm : tmOK wWrapped := (tmOK_wraps_app (.snoc .nil cOutW) wDecl).mpr wDecl_tm

/-- **The wrappers are not all in the spine class**: the uniform corollary does not apply. -/
theorem wWraps_not_dcl : ¬ (Wraps.snoc .nil cOutW : Wraps GW ΔW TopFun (.sel oW mA4)).dcl :=
  fun h => cOutW_not_dcl h.2

/-- **The output under the comparison.** -/
def wWrapOut : GTy GW ΔW (.val idLam) (.sel oW mA4) :=
  declWrapOut stW (.ty_var w_declared) (S := .top) (T := TopFun) w_declared wArg
    (.snoc .nil cOutW)

/-- **It is certified**, by the conditional theorem: the stored body is not a path. -/
theorem wWrapOut_tm : tmOK wWrapOut :=
  decl_wrap_tm stW_fn (.ty_var w_declared) w_declared wArg (.snoc .nil cOutW) wWrapped_tm
    (fun h => (w_body_not_path h).elim)

/-- Its form: the function value under `cOutW`. -/
theorem wWrapOut_form : wWrapOut = .ty_sub (.ty_all_intro (.ty_var rfl)) cOutW := rfl

/-- **It is the output of GDOT-49 at `wCall`**, where the comparison was inside the function
typing. -/
theorem wWrapOut_eq : wWrapOut = wOut := rfl

/-- The two inputs are different derivations: the root of `wCall` is the application rule. -/
theorem wWrapped_ne : wWrapped ≠ wCall := fun h => nomatch h

/-- **The conditional premise is weaker than the uniform one**: a certified wrapped call whose
comparison is outside the spine class, at a body that is not a path, with a certified
output. -/
theorem wWrap_conditional :
    tmOK wWrapped ∧ ¬ dclSub cOutW ∧ ¬ IsPath (fnBody stW .here w_declared).body
      ∧ tmOK wWrapOut :=
  ⟨wWrapped_tm, cOutW_not_dcl, w_body_not_path, wWrapOut_tm⟩

end SubCall

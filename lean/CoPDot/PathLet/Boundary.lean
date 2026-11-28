import PathLet.Chain

/-!
# The `let` of a path: the two conditions, separately (GDOT-52, new)

Each negative statement is about one named derivation, which is a typing of its reduct.  None
says that a reduct has no typing or no certified typing.

**A. The image condition** (`imgLet`).  In the context `GM` of GDOT-45, where
`o : μ(z. {A : F..F})`.  The continuation is the body of `g` of GDOT-45,
`λ(y : x.A). y x` under `x : μ(z. {A : F..F})`, typed at `⊤` by a subsumption with `subtyp_top`
around it (`imgCont`): the type of a `let` does not mention its bound variable, and the type
`∀(y : x.A) ⊤` of that body does.  The term is a function value, so the certificate of
`imgCont` is the certificate of `muBody` (`imgCont_tm`).

* `imgLet` is `let x = o in λ(y : x.A). y x : ⊤`, with the path premise `oReflM`: the variable
  rule under a subsumption by reflexivity.  **The `let` is certified** (`imgLet_tm`):
  `oReflM` is in `dclTy`.
* **The row of the bound type fails** (`imgLet_row`): the bound type is a recursive type, its
  row is `prec`, and `oReflM` is not a precise reading.
* **The actual output is not certified** (`imgOut_not_tm`).  Its form (`imgOut_form`): the
  substitution of GDOT-45 at `oReflM`, under `subtyp_top`; the cast of the output is along an
  equation between two closed types and computes away.  `imgOut_full`: written out, it reads
  `o.A <: F` at the unfolding of the variable rule under reflexivity.  The negative is proved
  on that derivation, through `subBad_not_tm` (GDOT-45); it does not follow from the failed
  row alone.
* **With the precise path premise** `oVarM`, the variable rule: the row holds, and the output
  `imgGoodOut` is certified by `letPathOut_tm` (`imgGoodOut_tm`).  It types the same reduct at
  the same type.
* `imgLet_boundary` collects these.

**B. The wrapper condition, at a path continuation** (`zWrapped`).  In the store `stI` of
GDOT-49.  `zLet` is `let z = f in z : F`, with the path premise `iArg : f : F` and the
variable rule for `z`.  `zWrapped = ty_sub zLet cOutI`, with the comparison `cOutI : F <: o.A`
of GDOT-50 around the `let`.

* The image condition holds (`zImg`); the bound type is in the row `plain`.  The base output
  is certified (`zBaseOut_tm`) and is `iArg` (`zBaseOut_eq`).
* The wrapped output `zOut` is `iArg` under `cOutI` (`zOut_form`).  **It is the output
  `iWrapOut` of GDOT-50** (`zOut_eq`), proved by unfolding.  **It is not certified**
  (`zOut_not_tm`), by the equivalence `let_path_wrap_iff`: the continuation is a path.
* The accepted `resAlt` is a certified typing of the same reduct at the same type.
* `zLet_boundary` collects these.

**C. The wrapper condition, at a continuation that is not a path** (`lamWrapped`).  `lamLet` is
`let z = f in λ(v : ⊤). v : F`; `lamWrapped = ty_sub lamLet cOutI`.

* **The wrapped output is certified** (`lamOut_tm`), by the conditional theorem.  Its form: the
  introduction rule under `cOutI` (`lamOut_form`).
* The uniform condition fails (`qWraps_not_dcl`, GDOT-51).  `lamLet_conditional`.
-/

namespace PathLet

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

/-! ## A. The image condition -/

/-- **The continuation**: the body of `g` under its parameter, at `⊤`, by a subsumption with
`subtyp_top` around it. -/
def imgCont : GTy (GM.cons (.mu TA4)) ΔM.lift innerLam Ty.top.weaken :=
  .ty_sub (muBody GM ΔM) .subtyp_top

/-- **It is certified**: the term is not a path, and the body of `g` is certified. -/
theorem imgCont_tm : tmOK imgCont :=
  (tmOK_sub (muBody GM ΔM) .subtyp_top (fun hp => hp)).mpr (muBody_tm GM ΔM)

/-- **`let x = o in λ(y : x.A). y x : ⊤`**, the bound path typed by the variable rule under a
subsumption by reflexivity. -/
def imgLet : GTy GM ΔM (.lett (.path o4) innerLam) .top :=
  .ty_let (T := .mu TA4) (U := .top) oReflM imgCont

/-- **The `let` is certified.** -/
theorem imgLet_tm : tmOK imgLet :=
  (tmOK_let oReflM imgCont).mpr ⟨(tmOK_path oReflM).mpr oReflM_dclTy, imgCont_tm⟩

/-- **The row of the bound type fails for the path premise.** -/
theorem imgLet_row : ¬ imgOK (Ty.mu TA4 : Ty ((((([] : Sig),x),x),x),x)) oReflM :=
  fun h => oReflM_not_prec h.2

/-- **The actual output of the `let`.** -/
def imgOut : GTy GM ΔM (.val (.lam (.sel o4 mA4) (.app (.var .here) o5))) .top :=
  letPathOut oReflM imgCont

/-- **Its form**: the substitution of GDOT-45 at the path premise, under `subtyp_top`. -/
theorem imgOut_form : imgOut = .ty_sub (gsubst_tm oReflM (muBody GM ΔM)) .subtyp_top := rfl

/-- Written out: the call `y o` reads `o.A <: F` at the unfolding of the path premise. -/
theorem imgOut_full :
    imgOut
      = .ty_sub
          (.ty_all_intro
            (.ty_all_elim (S := .top) (T := .top)
              (.ty_sub (.ty_var rfl)
                (.subtyp_sel1 (p := o5) (A := mA4) (S := TopFun) (T := TopFun)
                  (.ty_rec_elim (T := TA4) oReflW)))
              (.ty_sub oReflW .subtyp_top)))
          .subtyp_top := rfl

/-- **The actual output is not certified.** -/
theorem imgOut_not_tm : ¬ tmOK imgOut := by
  rw [imgOut_form]
  exact fun h =>
    subBad_not_tm
      ((tmOK_sub (gsubst_tm oReflM (muBody GM ΔM)) .subtyp_top (fun hp => hp)).mp h)

/-- The same `let` with the bound path typed by the variable rule. -/
def imgLetGood : GTy GM ΔM (.lett (.path o4) innerLam) .top :=
  .ty_let (T := .mu TA4) (U := .top) oVarM imgCont

theorem imgLetGood_tm : tmOK imgLetGood :=
  (tmOK_let oVarM imgCont).mpr ⟨trivial, imgCont_tm⟩

/-- The row of the bound type holds for the variable rule. -/
theorem imgGood_row : imgOK (Ty.mu TA4 : Ty ((((([] : Sig),x),x),x),x)) oVarM := imgAt_var _ _

/-- The output with the precise path premise: a typing of the same reduct at the same type. -/
def imgGoodOut : GTy GM ΔM (.val (.lam (.sel o4 mA4) (.app (.var .here) o5))) .top :=
  letPathOut oVarM imgCont

/-- **It is certified**, by the theorem. -/
theorem imgGoodOut_tm : tmOK imgGoodOut := letPathOut_tm oVarM imgCont imgGood_row imgCont_tm

theorem imgGoodOut_form :
    imgGoodOut = .ty_sub (gsubst_tm oVarM (muBody GM ΔM)) .subtyp_top := rfl

/-- **The boundary at the image condition**: a certified `let` of a path whose path premise is
in `dclTy` and fails the row of its recursive bound type; the actual output not certified; the
output with the precise path premise, a typing of the same reduct at the same type,
certified. -/
theorem imgLet_boundary :
    tmOK imgLet ∧ dclTy oReflM
      ∧ ¬ imgOK (Ty.mu TA4 : Ty ((((([] : Sig),x),x),x),x)) oReflM
      ∧ ¬ tmOK imgOut ∧ tmOK imgGoodOut :=
  ⟨imgLet_tm, oReflM_dclTy, imgLet_row, imgOut_not_tm, imgGoodOut_tm⟩

/-! ## B. The wrapper condition, at a path continuation -/

/-- The continuation premise: `z : F`, by the variable rule. -/
def zCont : GTy (GI.cons TopFun) ΔI.lift (.path (.var .here)) TopFun := .ty_var rfl

/-- **`let z = f in z : F`**, the bound path by the accepted `iArg`. -/
def zLet : GTy GI ΔI (.lett (.path fI) (.path (.var .here))) TopFun :=
  .ty_let (T := TopFun) (U := TopFun) iArg zCont

theorem zLet_tm : tmOK zLet := ⟨trivial, trivial⟩

/-- **The `let` at `o.A`**: under the comparison `cOutI`. -/
def zWrapped : GTy GI ΔI (.lett (.path fI) (.path (.var .here))) (.sel oI mA4) :=
  .ty_sub zLet cOutI

theorem zWrapped_tm : tmOK zWrapped := (tmOK_wraps_let (.snoc .nil cOutI) zLet).mpr zLet_tm

/-- **The image condition holds.** -/
theorem zImg : imgOK (TopFun : Ty (((([] : Sig),x),x),x)) iArg := imgAt_var _ _

/-- The base output. -/
def zBaseOut : GTy GI ΔI (.path fI) TopFun := letPathOut (V := TopFun) iArg zCont

/-- **The base output is certified.** -/
theorem zBaseOut_tm : tmOK zBaseOut :=
  let_path_base_tm (V := TopFun) iArg zCont (.snoc .nil cOutI) zWrapped_tm zImg

/-- It is the path premise. -/
theorem zBaseOut_eq : zBaseOut = iArg := rfl

/-- **The wrapped output.** -/
def zOut : GTy GI ΔI (.path fI) (.sel oI mA4) :=
  letPathWrapOut (V := TopFun) iArg zCont (.snoc .nil cOutI)

/-- Its form: the path premise under `cOutI`. -/
theorem zOut_form : zOut = .ty_sub iArg cOutI := rfl

/-- **It is the output of GDOT-50 at the call `i f` under the same comparison.** -/
theorem zOut_eq : zOut = iWrapOut := rfl

/-- **The wrapped output is not certified**, by the equivalence: the continuation is a path and
the comparison is not in the spine class. -/
theorem zOut_not_tm : ¬ tmOK zOut := fun h =>
  cOutI_not_dcl
    (((let_path_wrap_iff (V := TopFun) iArg zCont (.snoc .nil cOutI) zWrapped_tm zImg).mp h)
      trivial).2

/-- **The boundary at the wrapper condition**: a certified `let` and wrapped input, the image
condition, a certified base output, a comparison outside the spine class, the wrapped output
not certified, and a certified typing of the same reduct at the same type. -/
theorem zLet_boundary :
    tmOK zLet ∧ tmOK zWrapped ∧ imgOK (TopFun : Ty (((([] : Sig),x),x),x)) iArg
      ∧ tmOK zBaseOut ∧ ¬ dclSub cOutI ∧ ¬ tmOK zOut ∧ tmOK resAlt :=
  ⟨zLet_tm, zWrapped_tm, zImg, zBaseOut_tm, cOutI_not_dcl, zOut_not_tm, resAlt_tm⟩

/-! ## C. The wrapper condition, at a continuation that is not a path -/

/-- The continuation premise: the function value `λ(v : ⊤). v` at `F`. -/
def lamCont : GTy (GI.cons TopFun) ΔI.lift (.val idLam) TopFun := .ty_all_intro (.ty_var rfl)

/-- **`let z = f in λ(v : ⊤). v : F`.** -/
def lamLet : GTy GI ΔI (.lett (.path fI) (.val idLam)) TopFun :=
  .ty_let (T := TopFun) (U := TopFun) iArg lamCont

theorem lamLet_tm : tmOK lamLet := ⟨trivial, trivial⟩

/-- **The `let` at `o.A`**: under the comparison `cOutI`. -/
def lamWrapped : GTy GI ΔI (.lett (.path fI) (.val idLam)) (.sel oI mA4) := .ty_sub lamLet cOutI

theorem lamWrapped_tm : tmOK lamWrapped :=
  (tmOK_wraps_let (.snoc .nil cOutI) lamLet).mpr lamLet_tm

/-- **The wrapped output.** -/
def lamOut : GTy GI ΔI (.val idLam) (.sel oI mA4) :=
  letPathWrapOut (V := TopFun) iArg lamCont (.snoc .nil cOutI)

/-- **It is certified**, by the conditional theorem: the continuation is not a path. -/
theorem lamOut_tm : tmOK lamOut :=
  let_path_wrap_tm (V := TopFun) iArg lamCont (.snoc .nil cOutI) lamWrapped_tm zImg
    (fun h => False.elim h)

/-- Its form: the introduction rule under `cOutI`. -/
theorem lamOut_form : lamOut = .ty_sub (.ty_all_intro (.ty_var rfl)) cOutI := rfl

/-- **The conditional premise is weaker than the uniform one**: a certified wrapped `let` whose
comparison is outside the spine class, at a continuation that is not a path, with a certified
output. -/
theorem lamLet_conditional :
    tmOK lamWrapped ∧ ¬ (Wraps.snoc .nil cOutI : Wraps GI ΔI TopFun (.sel oI mA4)).dcl
      ∧ tmOK lamOut :=
  ⟨lamWrapped_tm, qWraps_not_dcl, lamOut_tm⟩

end PathLet

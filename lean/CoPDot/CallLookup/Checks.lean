import CallLookup.Lookup

/-!
# The lookup premises of the located call witnesses (GDOT-65, new)

The lookup premise of each accepted located witness, from the general results of
`Lookup.lean`, the stored declaration and `decl_slot`.  The stored declarations
`hA_declared`, `hK_declared`, `i_declared` and the pinned lookup at a binder are the inputs.
The lookup equations of the target contexts come from the general results, not from evaluating
those lookups.

**`rdyKB`** (GDOT-61), the call `h f` at `gsubst_tm aPath kInit`: removal, older function
variable.

* `kInit_lookup`: the source equation, from `hA_declared` and the pinned lookup.
  `kB_lookup`: by `lookup_gsubst_there`.  `kB_base`, `kB_slot`: the premise of `Ready.decl`.
* `rdyKB'`, `rdyKB_eq`: the witness with that premise in its lookup slot is `rdyKB`.

**`nextKD`, `nextKC`** (GDOT-62), the calls `h f` at `gsubst_tm kArg kInitW` and at
`gsubst_tm kArg (gnarrow subtyp_refl kInitW)`: removal, and narrowing followed by removal;
older function variable.

* `kInitW_lookup`: the source equation, from `hK_declared`.  `kD_lookup`: by
  `lookup_gsubst_there`.  `kC_lookup`: by `lookup_gsubst_gnarrow_there`.  `kD_slot`,
  `kC_slot`.
* `nextKD'`, `nextKD_eq`, `nextKC'`, `nextKC_eq`: the two witnesses.  `kDC_kept`: the two
  located typings keep different argument premises.

**`nextM`** (GDOT-63), the call `g f` at `gnarrow (compose wvM) mInit`: narrowing, at the
narrowed function variable.

* `mInit_lookup`: the source equation, the pinned lookup at the binder of `g`.  `mDecl_eq`:
  the precise declaration and the exposed type of the initializer are the same type.
  `mN_lookup`: by `lookup_gnarrow_here_eq`, the sufficient case.  `mN_weak`: the exact
  remaining equation, read back by `lookup_gnarrow_here_iff`.  `mN_slot`.
* `nextM'`, `nextM_eq`: the witness.  `mN_fn_kept`: the comparison `hsM` of the narrowing is
  in the function premise although the declarations are equal.

The equalities `rdyKB_eq`, `nextKD_eq`, `nextKC_eq`, `nextM_eq` are by `rfl`: two proofs of
one proposition are equal.  What is checked is that each derived equation has the type of the
lookup slot of the accepted witness.

**The removed function variable**: two typings, no step, no witness.

* `zCallF`, `zCallF_lookup`, `iVar`, `zF_lookup`: the call `z f` under `z : ∀(u : F) F`, with
  `z` replaced by the variable `i` at its declaration.  By `lookup_gsubst_here`; the residual
  equation is the stored declaration `i_declared`.
* `zCallT`, `zCallT_lookup`, `zT_out`, `zT_fnTy`, `zT_no_lookup`, `zT_cases`: the call `z f`
  under `z : ∀(u : F) ⊤`, with `z` replaced by `i` through the accepted typing `iFun`, a
  subsumption.  The typing obtained is the accepted `iCall`.  **`iFun` types `i` at the type
  of the binder, and the lookup equation fails**: the declaration of `i` is `∀(u : F) F`.
  The accepted facts about `iCall` are kept: it does not meet the declared-type condition and
  meets the comparison condition.
-/

namespace CallLookup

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
open PathDecomp
open CallDecomp
open AllocDecomp
open CallParts
/-! ## The call located by the path binding of GDOT-61: an older function variable -/

/-- **The stored lookup equation**, from the stored declaration `hA_declared` of `h` through
the pinned lookup at the binder of `z`. -/
theorem kInit_lookup : (GA3.cons .top).lookup (.there .here) = (appParts kInit).fnTy :=
  (lookup_cons_there GA3 .top .here).trans (congrArg Ty.weaken hA_declared)

/-- **The lookup equation at the computed parts of the located call typing**, by the general
result for the removal of the newest variable at an older function variable. -/
theorem kB_lookup : GA3.lookup .here = (appParts (gsubst_tm aPath kInit)).fnTy :=
  lookup_gsubst_there aPath kInit kInit_lookup

/-- The base term of the located call typing. -/
theorem kB_base : (split (gsubst_tm aPath kInit)).base = Tm.app hA fA :=
  split_base (gsubst_tm aPath kInit)

/-- **The lookup premise of the declared-type case at the located call typing.** -/
theorem kB_slot :
    GA3.lookup .here
      = .all (appParts ((split (gsubst_tm aPath kInit)).baseAt kB_base)).dom
          (appParts ((split (gsubst_tm aPath kInit)).baseAt kB_base)).res :=
  decl_slot (gsubst_tm aPath kInit) kB_base kB_lookup

/-- **The accepted witness `rdyKB`, with that premise in its lookup slot.** -/
def rdyKB' : Ready stA3 (gsubst_tm aPath (split kCont).typing) kBase_tm :=
  .decl (rfl : (split (gsubst_tm aPath (split kCont).typing)).base = .app hA fA) kB_slot
    (fun _ => trivial)

theorem rdyKB_eq : rdyKB' = rdyKB := rfl

/-! ## The calls located by the two call outputs of GDOT-62: an older function variable -/

/-- **The stored lookup equation** in the typed store with `g`, from the stored declaration
`hK_declared` of `h` through the pinned lookup at the binder of the parameter. -/
theorem kInitW_lookup :
    (CallDecomp.GK.cons .top).lookup (.there (.there .here)) = (appParts kInitW).fnTy :=
  (lookup_cons_there CallDecomp.GK .top (.there .here)).trans (congrArg Ty.weaken hK_declared)

/-- **The declared-type call**: the lookup equation at the computed parts of the located call
typing, by the general result for the removal. -/
theorem kD_lookup :
    CallDecomp.GK.lookup (.there .here) = (appParts (gsubst_tm kArg kInitW)).fnTy :=
  lookup_gsubst_there kArg kInitW kInitW_lookup

/-- **The comparison call**: the lookup equation at the computed parts of the located call
typing, by the general result for the narrowing followed by the removal. -/
theorem kC_lookup :
    CallDecomp.GK.lookup (.there .here)
      = (appParts (gsubst_tm kArg (gnarrow (S := .top) .subtyp_refl kInitW))).fnTy :=
  lookup_gsubst_gnarrow_there (S := .top) .subtyp_refl kArg kInitW kInitW_lookup

/-- The lookup premises at the two located call typings. -/
theorem kD_slot :
    CallDecomp.GK.lookup (.there .here)
      = .all (appParts ((split (gsubst_tm kArg kInitW)).baseAt kBaseD_base)).dom
          (appParts ((split (gsubst_tm kArg kInitW)).baseAt kBaseD_base)).res :=
  decl_slot (gsubst_tm kArg kInitW) kBaseD_base kD_lookup

theorem kC_slot :
    CallDecomp.GK.lookup (.there .here)
      = .all
          (appParts ((split (gsubst_tm kArg (gnarrow (S := .top) .subtyp_refl kInitW))).baseAt
            kBaseC_base)).dom
          (appParts ((split (gsubst_tm kArg (gnarrow (S := .top) .subtyp_refl kInitW))).baseAt
            kBaseC_base)).res :=
  decl_slot (gsubst_tm kArg (gnarrow (S := .top) .subtyp_refl kInitW)) kBaseC_base kC_lookup

/-- **The accepted witness `nextKD`, with the derived premise in its lookup slot.** -/
def nextKD' : Next outKD :=
  kNextD.1 (.decl (x := .there .here) (p := fK) kBaseD_base kD_slot (fun _ => trivial))

theorem nextKD_eq : nextKD' = nextKD := rfl

/-- **The accepted witness `nextKC`, with the derived premise in its lookup slot.** -/
def nextKC' : Next outKC :=
  kNextC.1 (.decl (x := .there .here) (p := fK) kBaseC_base kC_slot (fun _ => trivial))

theorem nextKC_eq : nextKC' = nextKC := rfl

/-- The two located typings keep different argument premises (GDOT-64). -/
theorem kDC_kept :
    (appParts (gsubst_tm kArg kInitW)).arg
      ≠ (appParts (gsubst_tm kArg (gnarrow (S := .top) .subtyp_refl kInitW))).arg :=
  kDC_args_ne

/-! ## The call located by the allocation of GDOT-63: the narrowed function variable -/

/-- **The stored lookup equation**: the declaration of `g` in the context of the continuation
premise is the weakened exposed type of the initializer. -/
theorem mInit_lookup : (GA3.cons TopFun).lookup .here = (appParts mInit).fnTy :=
  lookup_cons_here GA3 TopFun

/-- **The two declarations are equal**: the precise declaration of the record and the exposed
type of the initializer. -/
theorem mDecl_eq : (.all .top .top : Ty (((([] : Sig),x),x),x)) = TopFun := rfl

/-- **The lookup equation at the computed parts of the located call typing**, by the general
result for the narrowing at the narrowed function variable, in its sufficient case of equal
declarations. -/
theorem mN_lookup :
    (GA3.cons (.all .top .top)).lookup .here
      = (appParts (gnarrow (compose wvM) mInit)).fnTy :=
  lookup_gnarrow_here_eq (compose wvM) mInit mInit_lookup mDecl_eq

/-- The exact remaining equation holds here. -/
theorem mN_weak :
    (Ty.all .top .top : Ty (((([] : Sig),x),x),x)).weaken = (TopFun : Ty _).weaken :=
  (lookup_gnarrow_here_iff (compose wvM) mInit mInit_lookup).mp mN_lookup

/-- The lookup premise at the located call typing. -/
theorem mN_slot :
    (GA3.cons (.all .top .top)).lookup .here
      = .all (appParts ((split (gnarrow (compose wvM) mInit)).baseAt mBase_base)).dom
          (appParts ((split (gnarrow (compose wvM) mInit)).baseAt mBase_base)).res :=
  decl_slot (gnarrow (compose wvM) mInit) mBase_base mN_lookup

/-- **The accepted witness `nextM`, with the derived premise in its lookup slot.** -/
def nextM' : Next outM :=
  mNext.1 (.decl (x := .here) (p := fM) mBase_base mN_slot (fun _ => trivial))

theorem nextM_eq : nextM' = nextM := rfl

/-- **The comparison `hsM` of the narrowing is kept in the function premise**, although the
declarations are equal (GDOT-64). -/
theorem mN_fn_kept :
    (appParts mInit).narrow hsM
      = ⟨.top, .top, .ty_sub (.ty_var rfl) hsM, .ty_sub (.ty_var rfl) .subtyp_top, .nil⟩ :=
  mN_form

/-! ## The removed function variable: two typings without a step -/

/-- `f`, below one more binder. -/
abbrev fZ : Path ((((([] : Sig),x),x),x),x) := .var (.there (.there .here))

/-- **A call of the newest variable `z` at the declaration `∀(u : F) F`**: the variable rule
for both. -/
def zCallF : GTy (GI.cons TidF) ΔI.lift (.app (.var .here) fZ) TopFun :=
  .ty_all_elim (S := TopFun) (T := TopFun) (.ty_var rfl) (.ty_var rfl)

/-- The stored lookup equation: the declaration of `z` is the weakened type of its binder. -/
theorem zCallF_lookup : (GI.cons TidF).lookup .here = (appParts zCallF).fnTy :=
  lookup_cons_here GI TidF

/-- `i` at its declaration, by the variable rule. -/
def iVar : GTy GI ΔI (.path iI) TidF := .ty_var i_declared

/-- **`z` replaced by the variable `i`, whose declaration is the type of the binder**: the
lookup equation at the computed parts, by the general result at the removed function
variable.  The residual equation is the stored declaration `i_declared`. -/
theorem zF_lookup : GI.lookup .here = (appParts (gsubst_tm iVar zCallF)).fnTy :=
  lookup_gsubst_here iVar zCallF zCallF_lookup i_declared

/-- **A call of the newest variable `z` at the declaration `∀(u : F) ⊤`.** -/
def zCallT : GTy (GI.cons (.all TopFun .top)) ΔI.lift (.app (.var .here) fZ) .top :=
  .ty_all_elim (S := TopFun) (T := .top) (.ty_var rfl) (.ty_var rfl)

theorem zCallT_lookup :
    (GI.cons (.all TopFun .top)).lookup .here = (appParts zCallT).fnTy :=
  lookup_cons_here GI (.all TopFun .top)

/-- **`z` replaced by `i` through the accepted typing `iFun` of `i` at `∀(u : F) ⊤`, a
subsumption: the typing is the accepted `iCall`**, with the comparison of function types in
its function premise. -/
theorem zT_out : gsubst_tm iFun zCallT = iCall := rfl

/-- The function type of its computed parts is the type of the removed binder. -/
theorem zT_fnTy : (appParts (gsubst_tm iFun zCallT)).fnTy = .all TopFun .top :=
  fnTy_gsubst_here iFun zCallT zCallT_lookup

/-- **The typing `iFun` of the replacement at the type of the binder does not give the lookup
equation**: the declaration of `i` is `∀(u : F) F`, the residual equation fails, and so does
the lookup equation at the computed parts. -/
theorem zT_no_lookup : ¬ GI.lookup .here = (appParts (gsubst_tm iFun zCallT)).fnTy :=
  fun h =>
    nomatch (Ty.all.inj
      (i_declared.symm.trans
        ((lookup_gsubst_here_iff iFun zCallT zCallT_lookup .here).mp h))).2

/-- The accepted facts about that typing: it does not meet the declared-type condition, and it
meets the comparison condition. -/
theorem zT_cases : ¬ declCall (gsubst_tm iFun zCallT) ∧ cmpCall (gsubst_tm iFun zCallT) :=
  ⟨iCall_not_decl, iCall_cmp⟩

end CallLookup

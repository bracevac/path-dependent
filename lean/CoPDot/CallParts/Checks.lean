import CallParts.Instances

/-!
# The parts of the located call typings (GDOT-64, new)

Every identification of the parts of a transformed call typing below is a case of
`appParts_sb` or of one of its instances; the explicit records are the values of the mapping
at the parts of the stored typing.  No certificate and no witness is used.

**The call located by the path binding of GDOT-61**, `gsubst_tm aPath kInit`: `h f`.

* `kInit_parts`: the stored call typing `h z` has the variable rule for both and no
  comparison.  `kB_parts`: the general equation.  `kB_form`: the function premise is the
  variable rule for `h`; **the argument premise is the given typing `aPath` of `f`**, whose
  two comparisons are inside it (`kB_arg`); no outer comparison (`kB_length`).  `kB_plug`.

**The calls located by the two call outputs of GDOT-62**: `h f`.

* `kW_parts`, `kW_form`: the stored call typing `kInitW` of the typed store is `kInit` along
  the accepted weakening past `g`; its parts by the general equation.
* `kD_parts`, `kD_form`, `kD_plug`: the declared-type case, `gsubst_tm kArg kInitW`: the
  argument premise is `kArg`.
* `kC_parts`, `kN_form`, `kC_form`, `kC_plug`: the comparison case,
  `gsubst_tm kArg (gnarrow subtyp_refl kInitW)`: the narrowed stored parts have **the variable
  rule for the parameter under the comparison `hsK` of the narrowing** as argument premise;
  the mapped parts have `kArg` under the substituted comparison, **a reflexivity that is
  kept**.
* `rootSubs`, `kD_arg_subs`, `kC_arg_subs`, `kDC_args_ne`: **the argument premises of the two
  located typings are different derivations.**

**The call located by the allocation of GDOT-63**, `gnarrow (compose wvM) mInit`: `g f`.

* `mInit_parts`, `mN_parts`, `mN_form`, `mN_cmp`, `mN_plug`: **the function premise is the
  variable rule for `g` under the comparison `hsM`**, the weakened composite
  `subtyp_trans subtyp_refl subtyp_refl`; the argument premise is that of the stored typing.

**A comparison in the function premise, and an outer comparison.**

* `ov_parts`: the actual parts of `ovCall`: the variable rule under one comparison of function
  types as function premise; no outer comparison.
* `ovW`, `ovW_parts`: `ovCall` under the comparison `cOutI`, which is outside the spine class:
  one outer comparison.
* `hsO`, `ovN_parts`, `ovN_form`, `ovN_outer`, `ovN_length`, `ovN_plug`: the declaration of
  `i` narrowed by reflexivity.  **In the function premise the comparison of the narrowing is
  below the comparison of function types.**  **The outer comparison is the accepted
  substitution of `cOutI`**, which is `cOutI`; it stays outside the premises, and there is one.
* `ov_kept`: the two accepted outputs of `ovCall` are kept, and they are different
  derivations (`ov_outs_ne`).  Nothing here relates the parts of a narrowed typing to either
  call case.
-/

namespace CallParts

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
/-! ## The call located by the path binding of GDOT-61 -/

/-- The stored call typing `h z`: the variable rule for both, no comparison. -/
theorem kInit_parts : appParts kInit = ⟨.top, .top, .ty_var rfl, .ty_var rfl, .nil⟩ :=
  appParts_app _ _

/-- **The parts of the located call typing**, by the general equation: the stored parts along
the substitution of `f` for `z` with the given typing `aPath`. -/
theorem kB_parts :
    appParts (gsubst_tm aPath kInit)
      = (appParts kInit).sb (PathSubst.one fA) (GCtxSub.one_cons aPath) (ClSub.one ΔA3 fA) :=
  appParts_gsubst aPath kInit

/-- **The mapped parts.**  The function premise is the variable rule for `h`: the family at an
older variable.  **The argument premise is the given typing `aPath` of `f`**: the family at
the removed variable.  No outer comparison. -/
theorem kB_form :
    (appParts kInit).sb (PathSubst.one fA) (GCtxSub.one_cons aPath) (ClSub.one ΔA3 fA)
      = ⟨.top, .top, .ty_var hA_declared, aPath, .nil⟩ := rfl

/-- The two comparisons of `aPath` are inside the argument premise. -/
theorem kB_arg :
    ((appParts kInit).sb (PathSubst.one fA) (GCtxSub.one_cons aPath) (ClSub.one ΔA3 fA)).arg
      = .ty_sub (.ty_sub (.ty_var rfl) .subtyp_top) .subtyp_refl := rfl

/-- No outer comparison. -/
theorem kB_length : (appParts (gsubst_tm aPath kInit)).wraps.length = 0 :=
  congrArg (fun a : AppParts GA3 ΔA3 hA fA .top => a.wraps.length) (kB_parts.trans kB_form)

/-- **Reconstruction of the located typing.** -/
theorem kB_plug :
    ((appParts kInit).sb (PathSubst.one fA) (GCtxSub.one_cons aPath)
        (ClSub.one ΔA3 fA)).typing
      = gsubst_tm aPath kInit :=
  appParts_gsubst_plug aPath kInit

/-! ## The calls located by the two call outputs of GDOT-62 -/

/-- **The stored call typing of the typed store**, `h v` below `g`: the parts of `kInit` along
the accepted weakening past `g`, by the general equation. -/
theorem kW_parts :
    appParts kInitW
      = (appParts kInit).sb wkS.lift ((gctx_wk GA3 TopFun CallDecomp.ΔK).cons .top)
          (clSub_wk ΔA3 (fun _ _ => none)).lift :=
  appParts_sb kInit wkS.lift ((gctx_wk GA3 TopFun CallDecomp.ΔK).cons .top)
    (clSub_wk ΔA3 (fun _ _ => none)).lift

/-- The variable rule for both, no comparison. -/
theorem kW_form :
    (appParts kInit).sb wkS.lift ((gctx_wk GA3 TopFun CallDecomp.ΔK).cons .top)
        (clSub_wk ΔA3 (fun _ _ => none)).lift
      = ⟨.top, .top, .ty_var rfl, .ty_var rfl, .nil⟩ := rfl

/-- **The declared-type call**: the parts of the located call typing, by the general
equation. -/
theorem kD_parts :
    appParts (gsubst_tm kArg kInitW)
      = (appParts kInitW).sb (PathSubst.one fK) (GCtxSub.one_cons kArg)
          (ClSub.one CallDecomp.ΔK fK) :=
  appParts_gsubst kArg kInitW

/-- **The mapped parts**: the variable rule for `h`; **the argument premise is the argument
typing `kArg` of the call `g f`**; no outer comparison. -/
theorem kD_form :
    (appParts kInitW).sb (PathSubst.one fK) (GCtxSub.one_cons kArg) (ClSub.one CallDecomp.ΔK fK)
      = ⟨.top, .top, .ty_var hK_declared, kArg, .nil⟩ :=
  (congrArg
    (fun a : AppParts (CallDecomp.GK.cons .top) CallDecomp.ΔK.lift _ _ _ =>
      a.sb (PathSubst.one fK) (GCtxSub.one_cons kArg) (ClSub.one CallDecomp.ΔK fK))
    (kW_parts.trans kW_form)).trans (by rfl)

theorem kD_plug :
    ((appParts kInitW).sb (PathSubst.one fK) (GCtxSub.one_cons kArg)
        (ClSub.one CallDecomp.ΔK fK)).typing
      = gsubst_tm kArg kInitW :=
  appParts_gsubst_plug kArg kInitW

/-- **The comparison call**: the parts of the located call typing, by the general equation:
the stored parts narrowed by the weakened domain comparison, then along the substitution of
the argument. -/
theorem kC_parts :
    appParts (gsubst_tm kArg (gnarrow (S := .top) .subtyp_refl kInitW))
      = ((appParts kInitW).narrow hsK).sb (PathSubst.one fK) (GCtxSub.one_cons kArg)
          (ClSub.one CallDecomp.ΔK fK) :=
  appParts_gsubst_gnarrow (S := .top) .subtyp_refl kArg kInitW

/-- **The narrowed stored parts.**  The function premise is the variable rule for `h`, an older
variable.  **The argument premise is the variable rule for the parameter under the comparison
`hsK` of the narrowing**, the weakened reflexivity. -/
theorem kN_form :
    (appParts kInitW).narrow hsK
      = ⟨.top, .top, .ty_var rfl, .ty_sub (.ty_var rfl) hsK, .nil⟩ :=
  (congrArg (fun a : AppParts (CallDecomp.GK.cons .top) CallDecomp.ΔK.lift _ _ _ => a.narrow hsK)
    (kW_parts.trans kW_form)).trans (by rfl)

/-- **The mapped parts**: the variable rule for `h`; **the argument premise is `kArg` under the
substituted comparison of the narrowing, a reflexivity that is kept**; no outer comparison. -/
theorem kC_form :
    ((appParts kInitW).narrow hsK).sb (PathSubst.one fK) (GCtxSub.one_cons kArg)
        (ClSub.one CallDecomp.ΔK fK)
      = ⟨.top, .top, .ty_var hK_declared, .ty_sub kArg .subtyp_refl, .nil⟩ :=
  (congrArg
    (fun a : AppParts (CallDecomp.GK.cons .top) CallDecomp.ΔK.lift _ _ _ =>
      a.sb (PathSubst.one fK) (GCtxSub.one_cons kArg) (ClSub.one CallDecomp.ΔK fK))
    kN_form).trans (by rfl)

theorem kC_plug :
    (((appParts kInitW).narrow hsK).sb (PathSubst.one fK) (GCtxSub.one_cons kArg)
        (ClSub.one CallDecomp.ΔK fK)).typing
      = gsubst_tm kArg (gnarrow (S := .top) .subtyp_refl kInitW) :=
  appParts_gsubst_gnarrow_plug (S := .top) .subtyp_refl kArg kInitW

/-- The number of subsumptions at the root of a typing. -/
def rootSubs {s : Sig} {G : Ctx s} {Δ : SCl s} : {e : Tm s} → {U : Ty s} → GTy G Δ e U → Nat
  | _, _, .ty_sub d _ => rootSubs d + 1
  | _, _, .ty_var _ => 0
  | _, _, .ty_all_intro _ => 0
  | _, _, .ty_all_elim _ _ => 0
  | _, _, .ty_new_intro _ => 0
  | _, _, .ty_new_elim _ => 0
  | _, _, .ty_rcd_intro _ => 0
  | _, _, .ty_let _ _ => 0
  | _, _, .ty_sngl _ _ => 0
  | _, _, .ty_path_elim _ _ => 0
  | _, _, .ty_rec_intro _ => 0
  | _, _, .ty_rec_elim _ => 0
  | _, _, .ty_and_intro _ _ => 0
  | _, _, .ty_claim _ => 0
  | _, _, .ty_let_tree _ _ _ _ => 0

/-- The argument premise of the declared-type case has one subsumption at its root. -/
theorem kD_arg_subs : rootSubs (appParts (gsubst_tm kArg kInitW)).arg = 1 :=
  congrArg (fun a : AppParts CallDecomp.GK CallDecomp.ΔK hK fK .top => rootSubs a.arg)
    (kD_parts.trans kD_form)

/-- That of the comparison case has two. -/
theorem kC_arg_subs :
    rootSubs (appParts (gsubst_tm kArg (gnarrow (S := .top) .subtyp_refl kInitW))).arg = 2 :=
  congrArg (fun a : AppParts CallDecomp.GK CallDecomp.ΔK hK fK .top => rootSubs a.arg)
    (kC_parts.trans kC_form)

/-- **The argument premises of the two located call typings are different derivations**,
although the comparison of the narrowing is a reflexivity. -/
theorem kDC_args_ne :
    (appParts (gsubst_tm kArg kInitW)).arg
      ≠ (appParts (gsubst_tm kArg (gnarrow (S := .top) .subtyp_refl kInitW))).arg :=
  fun h =>
    absurd (kD_arg_subs.symm.trans ((congrArg (fun z => rootSubs z) h).trans kC_arg_subs))
      (by decide)

/-! ## The call located by the allocation of GDOT-63 -/

/-- The stored call typing `g f`: the variable rule for `g`, `f` under `subtyp_top`, no outer
comparison. -/
theorem mInit_parts :
    appParts mInit = ⟨.top, .top, .ty_var rfl, .ty_sub (.ty_var rfl) .subtyp_top, .nil⟩ :=
  appParts_app _ _

/-- **The parts of the located call typing**, by the general equation: the stored parts
narrowed by the weakened composite of the comparisons around the introduction rule. -/
theorem mN_parts :
    appParts (gnarrow (compose wvM) mInit) = (appParts mInit).narrow hsM :=
  appParts_gnarrow (compose wvM) mInit

/-- **The narrowed parts.**  **The function premise is the variable rule for `g` under the
comparison `hsM` of the narrowing**, the weakened composite
`subtyp_trans subtyp_refl subtyp_refl`.  The argument premise is that of the stored typing, at
an older variable.  No outer comparison. -/
theorem mN_form :
    (appParts mInit).narrow hsM
      = ⟨.top, .top, .ty_sub (.ty_var rfl) hsM, .ty_sub (.ty_var rfl) .subtyp_top, .nil⟩ :=
  (congrArg (fun a : AppParts (GA3.cons TopFun) ΔA3.lift _ _ _ => a.narrow hsM)
    mInit_parts).trans (by rfl)

/-- The comparison is the weakened composite; its reflexivities are kept. -/
theorem mN_cmp : hsM = gweakenSub (.all .top .top) (fun _ _ => none) (compose wvM) := rfl

theorem mN_plug : ((appParts mInit).narrow hsM).typing = gnarrow (compose wvM) mInit :=
  appParts_gnarrowCore_plug hsM mInit

/-! ## A call with a comparison in its function premise, and an outer comparison -/

/-- **The actual parts of `ovCall`**: the function premise is the variable rule under one
comparison of function types; no outer comparison. -/
theorem ov_parts :
    appParts ovCall
      = ⟨TopFun, TopFun, .ty_sub (.ty_var i_declared) (.subtyp_all .subtyp_refl .subtyp_refl),
          iArg, .nil⟩ :=
  appParts_app _ _

/-- `ovCall` under the comparison `cOutI`, which is outside the spine class. -/
def ovW : GTy GI ΔI (.app iI fI) (.sel oI mA4) := .ty_sub ovCall cOutI

/-- **Its parts**: those of `ovCall`, and one outer comparison. -/
theorem ovW_parts :
    appParts ovW
      = ⟨TopFun, TopFun, .ty_sub (.ty_var i_declared) (.subtyp_all .subtyp_refl .subtyp_refl),
          iArg, .snoc .nil cOutI⟩ :=
  (appParts_sub ovCall cOutI).trans
    (congrArg (fun a : AppParts GI ΔI iI fI TopFun => AppParts.mk a.dom a.res a.fn a.arg
      (.snoc a.wraps cOutI)) ov_parts)

/-- The comparison of the narrowing of the declaration of `i` by reflexivity. -/
abbrev hsO : GSub GI ΔI (TidF.weaken : Ty (((([] : Sig),x),x),x)) TidF.weaken :=
  gweakenSub TidF (fun _ _ => none) (.subtyp_refl : GSub GP2 ΔP2 TidF TidF)

/-- **The parts of the narrowed wrapped call**, by the general equation. -/
theorem ovN_parts :
    appParts (gnarrow (S := TidF) .subtyp_refl ovW) = (appParts ovW).narrow hsO :=
  appParts_gnarrow (S := TidF) .subtyp_refl ovW

/-- **The image of the outer comparison**: `cOutI` does not use the narrowed variable, and its
accepted substitution at the narrowing family is `cOutI`. -/
theorem ovN_outer :
    sb_gsub cOutI idS (gctx_narrow (S := TidF) hsO) (clSub_id ΔI) = cOutI := rfl

/-- **The narrowed parts.**  **In the function premise the comparison `hsO` of the narrowing
is below the comparison of function types**, both kept.  The argument premise is the variable
rule for `f`.  **The one outer comparison is the accepted substitution of `cOutI`**, and it
stays outside the premises. -/
theorem ovN_form :
    (appParts ovW).narrow hsO
      = ⟨TopFun, TopFun,
          .ty_sub (.ty_sub (.ty_var rfl) hsO) (.subtyp_all .subtyp_refl .subtyp_refl), iArg,
          .snoc .nil (sb_gsub cOutI idS (gctx_narrow (S := TidF) hsO) (clSub_id ΔI))⟩ :=
  (congrArg (fun a : AppParts GI ΔI iI fI (.sel oI mA4) => a.narrow hsO) ovW_parts).trans
    (by rfl)

/-- **As many outer comparisons**: one. -/
theorem ovN_length : (appParts (gnarrow (S := TidF) .subtyp_refl ovW)).wraps.length = 1 :=
  (congrArg (fun a : AppParts GI ΔI iI fI (.sel oI mA4) => a.wraps.length) ovN_parts).trans
    ((parts_narrow_length hsO (appParts ovW)).trans
      (congrArg (fun a : AppParts GI ΔI iI fI (.sel oI mA4) => a.wraps.length) ovW_parts))

theorem ovN_plug :
    ((appParts ovW).narrow hsO).typing = gnarrow (S := TidF) .subtyp_refl ovW :=
  appParts_gnarrowCore_plug hsO ovW

/-- **The two accepted outputs of `ovCall` are kept, and they are different derivations.** -/
theorem ov_kept :
    declPartsOut stI ovCall i_declared
      ≠ cmpWrapOut stI i_declared .subtyp_refl .subtyp_refl iArg .nil :=
  ov_outs_ne

end CallParts

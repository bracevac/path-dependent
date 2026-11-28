import ClassSubst.Lifted

/-!
# The calls of GDOT-43 through the general theorem (GDOT-44, new)

`DeclSub.foP` and `DeclSub.foC` (GDOT-43, unchanged) are the typings of the last call `f o` of
the parameter program, as the accepted substitution produces them.  GDOT-43 proved them in the
class by computing their shape (`foP_shape`, `foC_shape`).  Here **their certificates come from
the transport theorems**.  The computed shapes, `DeclSub.foP_dcl` and `DeclSub.foC_dcl` are not
used.

```text
h = λ(x : {A : ⊥..F}). λ(y : x.A). y x          k = h o          k f  ⟶  f o
```

The four steps, for the precise base (`…P`) and for the claim base (`…C`):

1. **The body under the two parameters of `h`** (`yxBody`): the typing of `y x`, which is the
   premise of the introduction in `hBody` (`hBody_intro`, an equation by unfolding).  It is in
   `dclApp` (`yxBody_app`): `y : x.A <: F` by the upper bound read at the variable rule for `x`.
2. **`o` for `x`, under the binder of `y`.**  The image of `x` is `dArgP : o : {A : ⊥..F}`, the
   precise declaration of `o` under a comparison of declarations.  It is **not a precise
   reading** (`dArgP_not_prec`) and satisfies the row of the declared type of `x`, a type-member
   declaration (`dArgP_img`): `dclTy` and `declOK`.  The family that the accepted substitution
   uses under the binder satisfies the condition (`famP_img`: `imgOK_one_cons`, then
   `ImgOK.cons`).  The entry of `k` in the store, `kBodyP`, is the premise of the introduction of
   the substituted function typing, which is the accepted substitution of `yxBody` at that
   lifted family (`kBodyP_premise`, an equation by unfolding the introduction).  So it is in
   `dclApp` by `dclApp_subst` (`kBodyP_app`).
3. **Past `k`** (`kBody4_app`): `kBody4` is `gweakenUnder` of that entry; `dclApp_gweakenUnder`.
   The family there is the lifted weakening family (`famWk_img`).
4. **`f` for `y`** (`foP_cert`): `foP` is `gsubst_tm` at `fArg : f : o.A`.  The declared type of
   `y` is a selection, whose row asks `dclTy` only (`fArg_img`).  `dclApp_gsubst_tm`.

**The reduct** (`fo_reduct`, `foC_reduct`): `dcl_app_typed` at these certificates, the stores of
GDOT-43 and the lookup of `f`: `o : ⊤` in the context and claims of the call.

The only equations by computation here identify the premise of an introduction rule
(`hBody_intro`, `kBodyP_premise`, `kBodyC_premise`).  The right-hand side of the last two is the
accepted substitution applied to `yxBody`, not evaluated.
-/

namespace ClassSubst

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl LStep Lookups)
open SealSource
open SrcSubst (ClSub)
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore
open PreciseSel
open DeclSub

/-! ## 1. The body under the two parameters -/

/-- **The typing of `y x` under `x : {A : ⊥..F}` and `y : x.A`**: `y : x.A <: F` by the upper
bound of the declaration of `x`, read at the variable rule. -/
def yxBody {t : Sig} (G : Ctx t) (Δ : SCl t) : GTy ((G.cons TI).cons xA) Δ.lift.lift yx .top :=
  .ty_all_elim (S := .top) (T := .top)
    (.ty_sub (.ty_var rfl)
      (.subtyp_sel1 (p := .var (.there .here)) (A := mA4) (S := .bot) (T := TopFun)
        (.ty_var rfl)))
    (.ty_sub (.ty_var rfl) .subtyp_top)

/-- It is the premise of the introduction in the typing of the body of `h`. -/
theorem hBody_intro {t : Sig} (G : Ctx t) (Δ : SCl t) :
    hBody G Δ = .ty_all_intro (yxBody G Δ) := rfl

/-- **The call inside the lambda is in the class.** -/
theorem yxBody_app {t : Sig} (G : Ctx t) (Δ : SCl t) : dclApp (yxBody G Δ) := ⟨trivial, trivial⟩

/-! ## 2. `o` for `x`, under the binder of `y` -/

/-- **The image of `x` satisfies the row of a type-member declaration.** -/
theorem dArgP_img : imgOK (TI : Ty (((([] : Sig),x),x),x)) dArgP :=
  ⟨⟨trivial, trivial⟩, Or.inr ⟨precTy_var, trivial, trivial⟩⟩

/-- **It is not a precise reading.** -/
theorem dArgP_not_prec : ¬ precTy dArgP := fun h => (precTy_sub.mp h).2.elim

/-- The same for the image from the claim rule. -/
theorem dArgC_img : imgOK (TI : Ty (((([] : Sig),x),x),x)) dArgC :=
  ⟨⟨trivial, trivial⟩, Or.inr ⟨trivial, trivial, trivial⟩⟩

theorem dArgC_not_prec : ¬ precTy dArgC := fun h => (precTy_sub.mp h).2.elim

/-- **The family that the accepted substitution uses under the binder of `y` satisfies the
condition.** -/
theorem famP_img : ImgOK ((GCtxSub.one_cons dArgP).cons xA) :=
  (imgOK_one_cons dArgP dArgP_img).cons xA

theorem famC_img : ImgOK ((GCtxSub.one_cons dArgC).cons xA) :=
  (imgOK_one_cons dArgC dArgC_img).cons xA

/-- **The entry of `k` is the accepted substitution of the body `y x`** at that family: the
premise of the introduction of the substituted function typing. -/
theorem kBodyP_premise :
    kBodyP = sb_gty (yxBody GP3 ΔP3) (PathSubst.one o3).lift ((GCtxSub.one_cons dArgP).cons xA)
      (ClSub.one ΔP3 o3).lift := rfl

theorem kBodyC_premise :
    kBodyC = sb_gty (yxBody GP3 ΔP3) (PathSubst.one o3).lift ((GCtxSub.one_cons dArgC).cons xA)
      (ClSub.one ΔP3 o3).lift := rfl

/-- **The entry of `k` is in the class**, by the transport of the application. -/
theorem kBodyP_app : dclApp kBodyP := by
  rw [kBodyP_premise]
  exact dclApp_subst (yxBody GP3 ΔP3) (yxBody_app _ _) _ _ _ famP_img

theorem kBodyC_app : dclApp kBodyC := by
  rw [kBodyC_premise]
  exact dclApp_subst (yxBody GP3 ΔP3) (yxBody_app _ _) _ _ _ famC_img

/-! ## 3. Past `k` -/

/-- The lifted weakening family satisfies the condition. -/
theorem famWk_img :
    ImgOK ((gctx_wk GP3 (.all (.sel o3 mA4) .top) (ΔP3.cons (fun _ _ => none))).cons
      (.sel o3 mA4)) :=
  (imgOK_gctx_wk _ _ _).cons _

/-- **The entry of `k`, weakened past `k` below its parameter, is in the class.** -/
theorem kBody4_app : dclApp kBody4 := dclApp_gweakenUnder _ _ kBodyP kBodyP_app

theorem kBodyC4_app : dclApp kBodyC4 := dclApp_gweakenUnder _ _ kBodyC kBodyC_app

/-! ## 4. `f` for `y` -/

/-- **The image of `y` satisfies the row of a selection**: `dclTy`. -/
theorem fArg_img : imgOK (Ty.sel o4 mA4) fArg := ⟨trivial, oDecl4_decl⟩

theorem fArgC_img : imgOK (Ty.sel o4 mA4) fArgC := ⟨trivial, trivial⟩

/-- **The typing of `f o` that the accepted substitution produces is in the class**, by the
transport theorems. -/
theorem foP_cert : dclApp foP := dclApp_gsubst_tm fArg fArg_img kBody4 kBody4_app

/-- **The same along the claim rule.** -/
theorem foC_cert : dclApp foC := dclApp_gsubst_tm fArgC fArgC_img kBodyC4 kBodyC4_app

/-! ## The reduct -/

/-- **The reduct of `f o`, from the store**, at the certificate from the transport theorems:
`o : ⊤`. -/
theorem fo_reduct : Nonempty (GTy GP4 ΔP4 (.path o4) .top) :=
  dcl_app_typed stP4 stP4_plain stP4_root stP4_j foP foP_cert f4_lookups'

/-- **The same along the claim rule**, in the store whose entry of `k` comes from the
claim-typed argument. -/
theorem foC_reduct : Nonempty (GTy GP4 ΔP4 (.path o4) .top) :=
  dcl_app_typed stC4 stC4_plain stC4_root stC4_j foC foC_cert f4_lookups'

end ClassSubst

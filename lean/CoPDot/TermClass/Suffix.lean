import TermClass.Subst

/-!
# The caller after the allocation of its object, certified (GDOT-45, new)

The program of GDOT-43 (`DeclSub.prog`, `DeclSub.prog_ty`, unchanged) begins with the
allocation of `o` by the rule with a tree, which the certificate excludes.  The recursive
instance starts after it:

```text
let f = λ(u : ⊤). u in
let h = λ(x : {A : ⊥..F}). λ(y : x.A). y x in
let k = h o in
k f                                            F = ∀(u : ⊤) ⊤
```

* `suffix`, `suffix_ty`: this term and its typing in the context `o : μ(z. {A : F..F})` with
  the checked claim of `o`.  **It is the continuation premise of the allocation rule in
  `prog_ty`** (`prog_ty_cont`) **and the continuation that the accepted extension lemma returns
  at the first `let`** (`lvO_cont`: `DeclSub.lvO.cont`), in the context and claims of
  `DeclSub.lvO.store`, which is the store `store4a` (`stores_from_prog`, GDOT-43).  Both are
  equations by unfolding.
* The typing and the execution of the allocation of `o` are as accepted.  **No certificate is
  claimed for it**: `prog_ty` is not certified (`prog_ty_excluded`).

**The whole suffix is certified** (`suffix_tm`, `lvO_cont_tm`), through the interfaces of the
class:

* the body of `f`, a path (`tmOK_lam`);
* the body of `h`: the function `λ(y : x.A). y x` and inside it the call `y x`, whose function
  typing reads `x.A <: F` at the variable rule for `x` and whose argument `x : ⊤` is at the row
  of `⊤` (`yxBody_tm`, `hBody_tm`);
* the call `h o`: the argument `dArgP` at the row of the parameter type `{A : ⊥..F}`, a
  type-member declaration (`hoP_tm`, by `dArgP_img` of GDOT-44);
* the call `k f`: the argument `fArg` at the row of the selection `o.A` (`contP_tm`, by
  `fArg_img`).

**The derivations that the accepted substitution produces**, unchanged, by the general theorem:

* `kTyP_tm`: `kTyP`, the typing of the function value `λ(y : o.A). y o` produced at the first
  call, is certified: `tmOK_beta` at the certified call `h o` and the certified body of `h`.
  The transport goes under the binder of `y` and certifies the call `y o` inside.
* `kLet_tm`: so is the typing of `let k = λ(y : o.A). y o in k f`.
* `kBodyP_tm`: the entry of `k` in the store `stP4` is certified.  By the accepted premise
  equation `kBodyP_premise` of GDOT-44 it is the accepted substitution of the call `y x` at the
  lifted family, and `tmOK_subst_under` applies with the image fact `dArgP_img`.  It is also the
  premise of the introduction of `kTyP` (`kTyP_intro`, an equation by unfolding), so the two
  certificates are equivalent (`kTyP_iff`).
* `kBody4_tm`: its weakening past `k` below its parameter, by `tmOK_gweakenUnder`.
* `foP_tm`: **`foP`, the typing of `f o` produced at the second call, is certified**:
  `tmOK_beta` at the certified call `k f` and that body.
* `foP_app`, `fo_reduct_tm`: the certificate gives `dclApp foP` (`tmOK_app_dclApp`), and
  `dcl_app_typed` with the store `stP4` and the lookup of `f` gives the reduct `o : ⊤`.

The same for the claim base: `hoC_tm`, `contC_tm`, `kTyC_tm`, `kBodyC_tm` (by
`kBodyC_premise`), `kBodyC4_tm`, `foC_tm`, `foC_app`, `foC_reduct_tm`.

`foP_cert` and `foC_cert` of GDOT-44 are not used.  No complete output of a substitution is
computed.
-/

namespace TermClass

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
open ClassSubst

/-! ## The suffix and its typing -/

/-- The program after the allocation of `o`. -/
abbrev suffix : Tm (([] : Sig),x) :=
  .lett (.val idLam) (.lett (.val hLam) (.lett (.app h3 o3) (.app k4 f4')))

/-- **The typing of the suffix**, in the context and claims after the allocation of `o`. -/
def suffix_ty : GTy G4a Δ4a suffix .top :=
  .ty_let (T := TopFun) (U := .top) (.ty_all_intro (.ty_var rfl))
    (.ty_let (T := Th3) (U := .top) (.ty_all_intro (hBody GP2 ΔP2))
      (.ty_let (U := .top) hoP contP))

/-- **It is the continuation premise of the allocation rule in the typing of the program.** -/
theorem prog_ty_cont :
    prog_ty = .ty_let_tree IA4 (.ty_defs_one .ty_def_typ) treeA4 suffix_ty := rfl

/-- **It is the continuation that the accepted extension lemma returns at the first `let`.** -/
theorem lvO_cont : DeclSub.lvO.cont = suffix_ty := rfl

/-- **The typing of the whole program is not certified**: it begins with the allocation rule
with a tree. -/
theorem prog_ty_excluded : ¬ tmOK prog_ty := fun h => h

/-! ## The certificate of the suffix -/

/-- **The call `y x` inside `h`**: the function typing in the spine class, the argument at the
row of `⊤`. -/
theorem yxBody_tm {t : Sig} (G : Ctx t) (Δ : SCl t) : tmOK (yxBody G Δ) :=
  (tmOK_app _ _).mpr ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

/-- **The body of `h`**: the function `λ(y : x.A). y x`, with its body. -/
theorem hBody_tm {t : Sig} (G : Ctx t) (Δ : SCl t) : tmOK (hBody G Δ) :=
  (tmOK_lam (yxBody G Δ)).mpr (yxBody_tm G Δ)

/-- **The call `h o`**: the argument at the row of the parameter type `{A : ⊥..F}`. -/
theorem hoP_tm : tmOK hoP := (tmOK_app _ _).mpr ⟨trivial, dArgP_img⟩

/-- **The call `k f`**: the argument at the row of the selection `o.A`. -/
theorem contP_tm : tmOK contP := (tmOK_app _ _).mpr ⟨trivial, fArg_img⟩

/-- **The suffix is certified**: its three `let`s, the bodies of `f` and `h`, the function
inside `h` and its call, and the two calls. -/
theorem suffix_tm : tmOK suffix_ty :=
  (tmOK_let _ _).mpr ⟨(tmOK_lam _).mpr trivial,
    (tmOK_let _ _).mpr ⟨(tmOK_lam _).mpr (hBody_tm GP2 ΔP2),
      (tmOK_let _ _).mpr ⟨hoP_tm, contP_tm⟩⟩⟩

/-- **The continuation of the program after the allocation of `o` is certified.** -/
theorem lvO_cont_tm : tmOK DeclSub.lvO.cont := by
  rw [lvO_cont]
  exact suffix_tm

/-! ## The first call: the function value that substitution types -/

/-- **`kTyP` is certified**, by the transport of the certificate: the call `h o` is certified,
and so is the body of `h` under its parameter. -/
theorem kTyP_tm : tmOK kTyP := tmOK_beta hoP_tm (hBody GP3 ΔP3) (hBody_tm GP3 ΔP3)

/-- **The typing of `let k = λ(y : o.A). y o in k f`** with that initializer is certified. -/
theorem kLet_tm : tmOK (.ty_let (U := .top) kTyP contP) := (tmOK_let _ _).mpr ⟨kTyP_tm, contP_tm⟩

/-- **The entry of `k` in the store is certified**: by the accepted premise equation of
GDOT-44 it is the substitution of the call `y x` at the lifted family, and the transport
applies under the binder. -/
theorem kBodyP_tm : tmOK kBodyP := by
  rw [kBodyP_premise]
  exact tmOK_subst_under xA dArgP dArgP_img (yxBody GP3 ΔP3) (yxBody_tm GP3 ΔP3)

/-- The entry of `k` in the store is the premise of the introduction of `kTyP`. -/
theorem kTyP_intro : kTyP = .ty_all_intro kBodyP := rfl

/-- **The certificate of the function value is the certificate of its stored body.** -/
theorem kTyP_iff : tmOK kTyP ↔ tmOK kBodyP := by
  rw [kTyP_intro]
  exact tmOK_lam kBodyP

/-! ## The second call: the typing of `f o` that substitution produces -/

/-- **The entry of `k`, weakened past `k` below its parameter, is certified.** -/
theorem kBody4_tm : tmOK kBody4 := tmOK_gweakenUnder _ _ kBodyP kBodyP_tm

/-- **`foP` is certified**: the call `k f` is certified, and so is the body of `k` under its
parameter. -/
theorem foP_tm : tmOK foP := tmOK_beta contP_tm kBody4 kBody4_tm

/-- **The certificate gives the class of GDOT-43.** -/
theorem foP_app : dclApp foP := tmOK_app_dclApp foP foP_tm

/-- **The reduct of `f o`, from the store**: `o : ⊤`. -/
theorem fo_reduct_tm : Nonempty (GTy GP4 ΔP4 (.path o4) .top) :=
  dcl_app_typed stP4 stP4_plain stP4_root stP4_j foP foP_app f4_lookups'

/-! ## The claim base -/

theorem hoC_tm : tmOK hoC := (tmOK_app _ _).mpr ⟨trivial, dArgC_img⟩

theorem contC_tm : tmOK contC := (tmOK_app _ _).mpr ⟨trivial, fArgC_img⟩

/-- **`kTyC` is certified.** -/
theorem kTyC_tm : tmOK kTyC := tmOK_beta hoC_tm (hBody GP3 ΔP3) (hBody_tm GP3 ΔP3)

theorem kBodyC_tm : tmOK kBodyC := by
  rw [kBodyC_premise]
  exact tmOK_subst_under xA dArgC dArgC_img (yxBody GP3 ΔP3) (yxBody_tm GP3 ΔP3)

theorem kBodyC4_tm : tmOK kBodyC4 := tmOK_gweakenUnder _ _ kBodyC kBodyC_tm

/-- **`foC` is certified.** -/
theorem foC_tm : tmOK foC := tmOK_beta contC_tm kBodyC4 kBodyC4_tm

theorem foC_app : dclApp foC := tmOK_app_dclApp foC foC_tm

/-- **The reduct of `f o` along the claim rule, from the store.** -/
theorem foC_reduct_tm : Nonempty (GTy GP4 ΔP4 (.path o4) .top) :=
  dcl_app_typed stC4 stC4_plain stC4_root stC4_j foC foC_app f4_lookups'

end TermClass

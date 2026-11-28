import SubCall.Calls

/-!
# Two certified steps: `relay f ⟼ f f ⟼ f` (GDOT-50, new)

**The store** `stR` extends the accepted `stP2` (`o`, then `f = λ(u : ⊤). u`, declared at
`F = ∀(u : ⊤) ⊤`) by

```text
relay = λ(u : ⊤). f u          declared at ∀(u : ⊤) ⊤
```

Its entry is the body `f u` typed by the application rule with the variable rule for `f` and
for `u` (`relayBody`); it is certified (`relayBody_tm`), so `fnOK stR` (`stR_fn`).  Nothing is
assumed of an extracted body.

**The first step, by GDOT-49.**  `relCall` is `relay f` at the visible function type
`∀(u : F) ⊤`: the variable rule for `relay` under the comparison of function types with
`subtyp_top : F <: ⊤` at the domain and `subtyp_refl` at the result, and the argument
`relArg : f : F` by the variable rule.

* `relOut` is `cmpOut` at that call: a typing of `f f` at `⊤`.  `relOut_tm`: certified, by
  `cmp_app_tm`.
* `relOut_form`: **its actual form.**  The root is the subsumption rule with `subtyp_refl`, the
  result comparison.  Under it, the application rule with the variable rule for `f` and the
  argument `relInner = ty_sub relArg subtyp_top`: the argument keeps the wrapper of the domain
  comparison.
* `relOut_parts`: the parts that `appParts` computes from it: that application rule, and the
  one wrapper `subtyp_refl`.

**The second step, by this project, on that same derivation.**  The base call of `relOut` is a
call of `f` at its declared type (`relOut_decl`).

* `relOut2` is `declPartsOut stR relOut`: the wrappers of `relOut` around the output of its
  application rule.  It is not computed from another typing of `f f`.
* `relOut2_tm`: certified, by `declParts_tm`, **from `relOut_tm`**, the certificate that the
  first theorem gave.  The body of `f` is a path, so the wrapper condition is asked; the
  wrapper is `subtyp_refl`.
* `relOut2_explicit`: it is `declWrapOut` at the explicit parts.  `relBase_eq`: the output of
  the base call is `relInner`.
* `relOut2_form`: **the final typing of `f : ⊤`** is `relArg` under `subtyp_top` and then under
  `subtyp_refl`.  Both wrappers are kept.  `relOut2_ne`: it is not `relInner`.
* `relOut2_dcl`: `dclTy` of it, through `tmOK_path`.

**The pinned steps** (`rel_step1`, `rel_step2`), **with their certificates** (`rel_red1`,
`rel_red2`), **and the trace** (`rel_trace`).  A chain from the named store `stR`.  The literal
entry of `o` is not inspected, and no configuration invariant is proved.

**Two wrappers, in the comparison family** (`ffWrapOut`).  The accepted `ffCall` under
`subtyp_refl` and then under `subtyp_top`: the output is `ffOut` under the same two, in that
order (`ffWrapOut_form`), certified by `cmp_wrap_tm`.

**The two families at one call** (`rrWrap_ne`).  `rrCall` (GDOT-49) is in both families.  Under
one wrapper the two outputs are different derivations; the family is an explicit choice.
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

/-! ## The store -/

/-- `λ(u : ⊤). f u`, in the store after `f`. -/
abbrev relayLam : Val ((([] : Sig),x),x) :=
  .lam .top (.app (.var (.there .here)) (.var .here))

/-- `o ↦ …, f ↦ λ(u : ⊤). u, relay ↦ λ(u : ⊤). f u`. -/
abbrev γR : Store (((([] : Sig),x),x),x) := γP2.cons relayLam
abbrev GR : Ctx (((([] : Sig),x),x),x) := GP2.cons TopFun
abbrev ΔR : SCl (((([] : Sig),x),x),x) := ΔP2.lift

/-- **The body of `relay` under its parameter**: `f u`, by the application rule with the
variable rule for `f : F` and for `u : ⊤`. -/
def relayBody : GTy (GP2.cons .top) ΔP2.lift (.app (.var (.there .here)) (.var .here)) .top :=
  .ty_all_elim (S := .top) (T := .top) (.ty_var rfl) (.ty_var rfl)

/-- **It is certified.** -/
theorem relayBody_tm : tmOK relayBody := ⟨trivial, imgAt_var _ _⟩

/-- **The store with `relay`.** -/
def stR : GStoreTy γR GR ΔR := .lam stP2 relayBody

/-- **Its function entries are certified.** -/
theorem stR_fn : fnOK stR := ⟨stP2_fn, relayBody_tm⟩

abbrev rR : Path (((([] : Sig),x),x),x) := .var .here
abbrev fR : Path (((([] : Sig),x),x),x) := .var (.there .here)

/-- The declared type of `relay` is `∀(u : ⊤) ⊤`. -/
theorem rel_declared : GR.lookup .here = TopFun := rfl

/-- The declared type of `f` is `F`. -/
theorem fR_declared : GR.lookup (.there .here) = TopFun := rfl

/-! ## The first step -/

/-- **`relay : ∀(u : F) ⊤`**: `F <: ⊤` at the domain, reflexivity at the result. -/
def relFun : GTy GR ΔR (.path rR) (.all TopFun .top) :=
  .ty_sub (.ty_var rel_declared) (.subtyp_all .subtyp_top .subtyp_refl)

/-- `f : F`, by the variable rule. -/
def relArg : GTy GR ΔR (.path fR) TopFun := .ty_var fR_declared

/-- **`relay f`**, at the visible function type `∀(u : F) ⊤`. -/
def relCall : GTy GR ΔR (.app rR fR) .top :=
  .ty_all_elim (S := TopFun) (T := .top) relFun relArg

theorem relCall_tm : tmOK relCall :=
  (tmOK_app relFun relArg).mpr ⟨⟨trivial, trivial⟩, imgAt_var _ _⟩

theorem relCall_cmp : cmpCall relCall := rel_declared

/-- **The output of the first step**: the output of GDOT-49 at `relCall`, a typing of
`f f`. -/
def relOut : GTy GR ΔR (.app fR fR) .top :=
  cmpOut stR (x := .here) (S₁ := .top) (T₁ := .top) rel_declared .subtyp_top .subtyp_refl
    relArg

/-- **It is certified**, by the theorem of GDOT-49. -/
theorem relOut_tm : tmOK relOut :=
  cmp_app_tm stR_fn rel_declared (.ty_var rel_declared) .subtyp_top .subtyp_refl relArg
    relCall_tm rfl trivial (fun _ => trivial)

/-- The argument of the inner call: `f : ⊤`, with the wrapper of the domain comparison. -/
def relInner : GTy GR ΔR (.path fR) .top := .ty_sub relArg .subtyp_top

/-- **The actual form of the output**: the application rule for `f f`, with the argument under
the domain comparison, under the subsumption rule with the result comparison. -/
theorem relOut_form :
    relOut
      = .ty_sub (.ty_all_elim (S := .top) (T := .top) (.ty_var fR_declared) relInner)
          .subtyp_refl := rfl

/-- **Its parts**: that application rule, and one wrapper. -/
theorem relOut_parts :
    appParts relOut = ⟨.top, .top, .ty_var fR_declared, relInner, .snoc .nil .subtyp_refl⟩ :=
  rfl

/-! ## The second step -/

/-- The application rule of `relOut` is a call of `f` at its declared type. -/
theorem relOut_decl : declCall (appParts relOut).base := fR_declared

/-- **The output of the second step**, computed from `relOut`: its wrappers around the output
of its application rule. -/
def relOut2 : GTy GR ΔR (.path fR) .top := declPartsOut stR relOut fR_declared

/-- **It is certified**, from the certificate of `relOut` that the first step gave. -/
theorem relOut2_tm : tmOK relOut2 :=
  declParts_tm stR_fn relOut fR_declared relOut_tm (fun _ => ⟨trivial, trivial⟩)

/-- It is the wrapped output at the explicit parts. -/
theorem relOut2_explicit :
    relOut2
      = declWrapOut stR (.ty_var fR_declared) (S := .top) (T := .top) fR_declared relInner
          (.snoc .nil .subtyp_refl) := rfl

/-- The output of the base call is the argument of the inner call. -/
theorem relBase_eq :
    declOut stR (.ty_var fR_declared) (S := .top) (T := .top) fR_declared relInner = relInner :=
  rfl

/-- **The final typing of `f : ⊤`**: `relArg` under the domain comparison and under the result
comparison. -/
theorem relOut2_form : relOut2 = .ty_sub (.ty_sub relArg .subtyp_top) .subtyp_refl := rfl

/-- It is not the typing without the outer wrapper. -/
theorem relOut2_ne : relOut2 ≠ relInner := by
  intro h
  have h₁ : outerRefl relOut2 := by
    rw [relOut2_form]
    trivial
  rw [h] at h₁
  exact h₁

/-- `dclTy` of the final typing. -/
theorem relOut2_dcl : dclTy relOut2 := (tmOK_path relOut2).mp relOut2_tm

/-! ## The pinned steps and the trace -/

/-- `relay`, as the store has it. -/
abbrev relayVal : Val (((([] : Sig),x),x),x) :=
  .lam .top (.app (.var (.there (.there .here))) (.var .here))

/-- The lookup of `relay`. -/
theorem rel_lookups : Lookups γR (.defp rR) (.defv relayVal) := Lookups.single .lookup_var

/-- The lookup of `f`. -/
theorem fR_lookups : Lookups γR (.defp fR) (.defv idLam) := Lookups.single .lookup_var

/-- The pinned step `relay f ⟼ f f`. -/
theorem rel_step1 :
    PDot.Source.Red ⟨_, γR, .app rR fR⟩ ⟨_, γR, .app fR fR⟩ Rename.id :=
  .red_app rel_lookups

/-- The pinned step `f f ⟼ f`. -/
theorem rel_step2 :
    PDot.Source.Red ⟨_, γR, .app fR fR⟩ ⟨_, γR, .path fR⟩ Rename.id :=
  .red_app fR_lookups

/-- **Any step of `relay f`** is to `f f`, with the certified output of GDOT-49. -/
theorem rel_red1 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γR, .app rR fR⟩ c' ρ) :
    c' = ⟨_, γR, .app fR fR⟩ ∧ tmOK relOut :=
  red_app_cmp stR stR_fn rel_declared (.ty_var rel_declared) .subtyp_top .subtyp_refl relArg
    relCall_tm rfl trivial (fun _ => trivial) hr

/-- **Any step of `f f`** is to `f`, with the certified output of this project at `relOut`. -/
theorem rel_red2 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γR, .app fR fR⟩ c' ρ) :
    c' = ⟨_, γR, .path fR⟩ ∧ tmOK relOut2 :=
  red_parts_decl stR stR_fn relOut fR_declared relOut_tm (fun _ => ⟨trivial, trivial⟩) hr

/-- **The two steps.** -/
theorem rel_trace : PDot.Source.Reds ⟨_, γR, .app rR fR⟩ ⟨_, γR, .path fR⟩ :=
  .step ⟨_, rel_step1⟩ (.step ⟨_, rel_step2⟩ .refl)

/-! ## Two wrappers, in the comparison family -/

/-- `subtyp_refl`, then `subtyp_top`, at `⊤`. -/
def ffWraps : Wraps GP2 ΔP2 (.top : Ty ((([] : Sig),x),x)) .top :=
  .snoc (.snoc .nil .subtyp_refl) .subtyp_top

/-- `ffCall` under those two subsumptions. -/
def ffWrapped : GTy GP2 ΔP2 (.app f2 f2) .top := ffWraps.app ffCall

theorem ffWrapped_form : ffWrapped = .ty_sub (.ty_sub ffCall .subtyp_refl) .subtyp_top := rfl

theorem ffWrapped_tm : tmOK ffWrapped := (tmOK_wraps_app ffWraps ffCall).mpr ffCall_tm

/-- The output: the same two wrappers around the output of GDOT-49. -/
def ffWrapOut : GTy GP2 ΔP2 (.path f2) .top :=
  cmpWrapOut stP2 (x := .here) (S₁ := .top) (T₁ := .top) ff_declared .subtyp_top .subtyp_refl
    ffArg ffWraps

/-- **It is certified**, by the theorem for the comparison family. -/
theorem ffWrapOut_tm : tmOK ffWrapOut :=
  cmp_wrap_tm stP2_fn ff_declared (.ty_var ff_declared) .subtyp_top .subtyp_refl ffArg ffWraps
    ffWrapped_tm rfl trivial (fun _ => trivial) (fun _ => ⟨⟨trivial, trivial⟩, trivial⟩)

/-- **The wrappers are kept, in their order.** -/
theorem ffWrapOut_form : ffWrapOut = .ty_sub (.ty_sub ffOut .subtyp_refl) .subtyp_top := rfl

/-! ## The two families at one call -/

/-- **Under one wrapper the two outputs at `rrCall` are different derivations.** -/
theorem rrWrap_ne (c : GSub GP2 ΔP2 (.top : Ty ((([] : Sig),x),x)) .top) :
    cmpWrapOut stP2 (x := .here) (S₁ := .top) (T₁ := .top) ff_declared .subtyp_refl
        .subtyp_refl rrArg (.snoc .nil c)
      ≠ declWrapOut stP2 rrFun (S := .top) (T := .top) ff_declared rrArg (.snoc .nil c) := by
  intro h
  have h₁ : GTy.ty_sub rrOutC c = GTy.ty_sub rrOutD c := h
  exact rrOut_ne (eq_of_heq (GTy.ty_sub.inj h₁).2.1)

end SubCall

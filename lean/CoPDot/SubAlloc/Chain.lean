import SubAlloc.Alloc

/-!
# A call, an allocation and a call: `maker f ⟼ let … ⟼ h f ⟼ f` (GDOT-51, new)

**The store** `stK` extends the accepted `stP2` (`o`, then `f = λ(v : ⊤). v`, declared at
`F = ∀(v : ⊤) ⊤`) by

```text
maker = λ(u : ⊤). let h = λ(v : ⊤). v in h u          declared at F
```

Its entry is the body typed by the ordinary `let` rule: the initializer by the introduction
rule, the continuation `h u` by the application rule with the variable rule for `h` and for
`u` (`makerBody`).  It is certified (`makerBody_tm`), so `fnOK stK` (`stK_fn`).

**Step 1, by GDOT-49.**  `mkCall` is `maker f` at the visible function type `∀(u : F) ⊤`:
`subtyp_top` at the domain, `subtyp_refl` at the result, the argument `mkArg : f : F` by the
variable rule.  `mkOut` is `cmpOut` at it, certified by `cmp_app_tm` (`mkOut_tm`).

* `mkOut_form`: **its actual form**: the ordinary `let` rule under the subsumption rule with
  `subtyp_refl`.  The initializer premise is `mkInit`, the variable rule for the parameter of
  the function value.  The continuation premise is `mkCont`: the application rule with the
  variable rule for `h` and the argument `f : ⊤` as the variable rule under `subtyp_top`, the
  wrapper of the domain comparison.
* `mkOut_wraps`: it is the wrapped form of `SubAlloc/Alloc.lean`, with one wrapper.

**Step 2, by this project, on that same derivation.**  `mkAlloc` is `letVal stK mkOut`, the
accepted extension at the output of step 1.

* `mkAlloc_eq`: it is the record `wrapAlloc` at `mkInit`, `mkCont` and that wrapper.
* `stK4`, `allocCont`: its store and its continuation.  `stK4_form`: the store is
  `GStoreTy.lam stK mkInit`.
* `alloc_certs`: **both are certified**, by `wrap_alloc_of_eq`, **from `mkOut_tm`**.  The
  continuation term is a call, so the wrapper condition holds vacuously.
* `allocCont_form`: **the actual continuation**: the application rule for `h f` under
  `subtyp_refl`, the weakened outer wrapper.  Its function typing is the variable rule for `h`
  under `subtyp_refl`, the wrapper that the narrowing of the allocation puts on the new
  variable.  Its argument is the variable rule for `f` under `subtyp_top`.

**Step 3, by GDOT-50, on the continuation that `letVal` returned, in its store.**

* `allocCont_parts`: the parts that `appParts` computes.  The base call is a call of `h` at its
  declared type (`allocCont_decl`): the declared family.  Its function typing is in the
  reflexive class of GDOT-47 (`allocCont_spine`); it is the one of the derivation, with its
  wrapper.
* `finalOut` is `declPartsOut stK4 allocCont`.  `finalOut_tm`: certified, by `declParts_tm`,
  **from the two certificates of `alloc_certs`**.  The body of `h` is a path, so the wrapper
  condition is asked; the wrapper is `subtyp_refl`.
* `finalOut_form`: **the final typing of `f : ⊤`**: the variable rule for `f` under
  `subtyp_top` and then under `subtyp_refl`.  The output of the declared family does not
  contain the function typing (`declOut_indep`, GDOT-48), so the wrapper on `h` is in the
  input and not in this output.
* `finalOut_dcl`: `dclTy`, through `tmOK_path`.

**The three pinned steps** (`mk_step1`, `mk_step2`, `mk_step3`), **with their certificates for
any step** (`mk_red1`, `mk_red2`, `mk_red3`), **and the trace** (`mk_trace`).  A chain from the
named store `stK`.  The literal entry of `o` is not inspected.  No configuration invariant.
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

/-! ## The store -/

/-- `λ(u : ⊤). let h = λ(v : ⊤). v in h u`. -/
abbrev makerLam {t : Sig} : Val t :=
  .lam .top (.lett (.val idLam) (.app (.var .here) (.var (.there .here))))

/-- `o ↦ …, f ↦ λ(v : ⊤). v, maker ↦ λ(u : ⊤). let h = λ(v : ⊤). v in h u`. -/
abbrev γK : Store (((([] : Sig),x),x),x) := γP2.cons makerLam
abbrev GK : Ctx (((([] : Sig),x),x),x) := GP2.cons TopFun
abbrev ΔK : SCl (((([] : Sig),x),x),x) := ΔP2.lift

/-- **The body of `maker` under its parameter**: the ordinary `let` rule, the initializer by
the introduction rule, the continuation `h u` by the application rule. -/
def makerBody :
    GTy (GP2.cons .top) ΔP2.lift
      (.lett (.val idLam) (.app (.var .here) (.var (.there .here)))) .top :=
  .ty_let (T := TopFun) (U := .top) (.ty_all_intro (.ty_var rfl))
    (.ty_all_elim (S := .top) (T := .top) (.ty_var rfl) (.ty_var rfl))

/-- **It is certified.** -/
theorem makerBody_tm : tmOK makerBody := ⟨trivial, trivial, imgAt_var _ _⟩

/-- **The store with `maker`.** -/
def stK : GStoreTy γK GK ΔK := .lam stP2 makerBody

/-- **Its function entries are certified.** -/
theorem stK_fn : fnOK stK := ⟨stP2_fn, makerBody_tm⟩

abbrev mkrP : Path (((([] : Sig),x),x),x) := .var .here
abbrev fM : Path (((([] : Sig),x),x),x) := .var (.there .here)

/-- The declared type of `maker` is `F`. -/
theorem mk_declared : GK.lookup .here = TopFun := rfl

/-- The declared type of `f` is `F`. -/
theorem fM_declared : GK.lookup (.there .here) = TopFun := rfl

/-! ## Step 1: the call of `maker` -/

/-- **`maker : ∀(u : F) ⊤`**: `F <: ⊤` at the domain, reflexivity at the result. -/
def mkFun : GTy GK ΔK (.path mkrP) (.all TopFun .top) :=
  .ty_sub (.ty_var mk_declared) (.subtyp_all .subtyp_top .subtyp_refl)

/-- `f : F`, by the variable rule. -/
def mkArg : GTy GK ΔK (.path fM) TopFun := .ty_var fM_declared

/-- **`maker f`**, at the visible function type `∀(u : F) ⊤`. -/
def mkCall : GTy GK ΔK (.app mkrP fM) .top :=
  .ty_all_elim (S := TopFun) (T := .top) mkFun mkArg

theorem mkCall_tm : tmOK mkCall :=
  (tmOK_app mkFun mkArg).mpr ⟨⟨trivial, trivial⟩, imgAt_var _ _⟩

theorem mkCall_cmp : cmpCall mkCall := mk_declared

/-- `h f`, under `h`. -/
abbrev hfTm : Tm ((((([] : Sig),x),x),x),x) := .app (.var .here) (.var (.there (.there .here)))

/-- `let h = λ(v : ⊤). v in h f`. -/
abbrev letTm : Tm (((([] : Sig),x),x),x) := .lett (.val idLam) hfTm

/-- **The output of step 1**: the output of GDOT-49 at `mkCall`, a typing of the `let`. -/
def mkOut : GTy GK ΔK letTm .top :=
  cmpOut stK (x := .here) (S₁ := .top) (T₁ := .top) mk_declared .subtyp_top .subtyp_refl mkArg

/-- **It is certified**, by the theorem of GDOT-49. -/
theorem mkOut_tm : tmOK mkOut :=
  cmp_app_tm stK_fn mk_declared (.ty_var mk_declared) .subtyp_top .subtyp_refl mkArg mkCall_tm
    rfl trivial (fun _ => trivial)

/-- The initializer premise: the body of the function value, by the variable rule. -/
def mkInit : GTy (GK.cons .top) ΔK.lift (.path (.var .here)) .top := .ty_var rfl

/-- The continuation premise: `h f`, the argument `f : ⊤` under the domain comparison. -/
def mkCont : GTy (GK.cons TopFun) ΔK.lift hfTm Ty.top.weaken :=
  .ty_all_elim (S := .top) (T := .top) (.ty_var rfl) (.ty_sub (.ty_var rfl) .subtyp_top)

/-- **The actual form of the output**: the ordinary `let` rule, under the subsumption rule with
the result comparison. -/
theorem mkOut_form :
    mkOut = .ty_sub (.ty_let (T := TopFun) (U := .top) (.ty_all_intro mkInit) mkCont)
      .subtyp_refl := rfl

/-- It is the wrapped form, with one wrapper. -/
theorem mkOut_wraps :
    mkOut
      = (Wraps.snoc .nil .subtyp_refl).app
          (.ty_let (T := TopFun) (U := .top) (.ty_all_intro mkInit) mkCont) := rfl

/-! ## Step 2: the allocation -/

/-- **The accepted extension at the output of step 1.** -/
def mkAlloc : LetVal γK GK ΔK idLam hfTm .top := letVal stK mkOut

/-- It is the record of the wrapped allocation. -/
theorem mkAlloc_eq : mkAlloc = wrapAlloc stK mkInit mkCont (.snoc .nil .subtyp_refl) := rfl

/-- `…, maker ↦ …, h ↦ λ(v : ⊤). v`. -/
abbrev γK4 : Store ((((([] : Sig),x),x),x),x) := γK.cons idLam
abbrev GK4 : Ctx ((((([] : Sig),x),x),x),x) := GK.cons TopFun
abbrev ΔK4 : SCl ((((([] : Sig),x),x),x),x) := ΔK.lift

abbrev hM4 : Path ((((([] : Sig),x),x),x),x) := .var .here
abbrev fM4 : Path ((((([] : Sig),x),x),x),x) := .var (.there (.there .here))

/-- **The store that the extension returns.** -/
def stK4 : GStoreTy γK4 GK4 ΔK4 := (letVal stK mkOut).store

/-- **The continuation that the extension returns.** -/
def allocCont : GTy GK4 ΔK4 (.app hM4 fM4) .top := (letVal stK mkOut).cont

/-- The store: the entry of `h` is the initializer premise. -/
theorem stK4_form : stK4 = .lam stK mkInit := rfl

/-- **Both are certified**, from the certificate of the output of step 1. -/
theorem alloc_certs : fnOK stK4 ∧ tmOK allocCont :=
  wrap_alloc_of_eq stK_fn mkOut mkInit mkCont (.snoc .nil .subtyp_refl) mkOut_wraps mkOut_tm
    (fun h => h.elim)

/-- The declared type of `h` is `F`. -/
theorem hM4_declared : GK4.lookup .here = TopFun := rfl

/-- **The actual continuation**: the application rule for `h f`, the function typing under the
reflexive wrapper of the allocation, the argument under the domain comparison, all under the
weakened outer wrapper. -/
theorem allocCont_form :
    allocCont
      = .ty_sub
          (.ty_all_elim (S := .top) (T := .top) (.ty_sub (.ty_var hM4_declared) .subtyp_refl)
            (.ty_sub (.ty_var rfl) .subtyp_top))
          .subtyp_refl := rfl

/-! ## Step 3: the call of `h` -/

/-- **The parts of the continuation.** -/
theorem allocCont_parts :
    appParts allocCont
      = ⟨.top, .top, .ty_sub (.ty_var hM4_declared) .subtyp_refl,
          .ty_sub (.ty_var rfl) .subtyp_top, .snoc .nil .subtyp_refl⟩ := rfl

/-- **The base call is at the declared type of `h`.** -/
theorem allocCont_decl : declCall (appParts allocCont).base := hM4_declared

/-- Its function typing is the variable rule under a subsumption by reflexivity. -/
theorem allocCont_spine : reflVar (appParts allocCont).fn := ⟨trivial, trivial⟩

/-- **The output of step 3**, computed from the continuation that the extension returned. -/
def finalOut : GTy GK4 ΔK4 (.path fM4) .top := declPartsOut stK4 allocCont hM4_declared

/-- **It is certified**, from the two certificates of step 2. -/
theorem finalOut_tm : tmOK finalOut :=
  declParts_tm alloc_certs.1 allocCont hM4_declared alloc_certs.2 (fun _ => ⟨trivial, trivial⟩)

/-- **The final typing of `f : ⊤`**: the variable rule under the domain comparison and under
the weakened outer wrapper. -/
theorem finalOut_form : finalOut = .ty_sub (.ty_sub (.ty_var rfl) .subtyp_top) .subtyp_refl :=
  rfl

/-- `dclTy` of the final typing. -/
theorem finalOut_dcl : dclTy finalOut := (tmOK_path finalOut).mp finalOut_tm

/-! ## The pinned steps and the trace -/

/-- The lookup of `maker`. -/
theorem mk_lookups : Lookups γK (.defp mkrP) (.defv makerLam) := Lookups.single .lookup_var

/-- The lookup of `h`. -/
theorem hM4_lookups : Lookups γK4 (.defp hM4) (.defv idLam) := Lookups.single .lookup_var

/-- The pinned step `maker f ⟼ let h = λ(v : ⊤). v in h f`. -/
theorem mk_step1 : PDot.Source.Red ⟨_, γK, .app mkrP fM⟩ ⟨_, γK, letTm⟩ Rename.id :=
  .red_app mk_lookups

/-- The pinned step `let h = λ(v : ⊤). v in h f ⟼ h f`, with the store extended by `h`. -/
theorem mk_step2 : PDot.Source.Red ⟨_, γK, letTm⟩ ⟨_, γK4, .app hM4 fM4⟩ Rename.succ :=
  .red_let_val

/-- The pinned step `h f ⟼ f`. -/
theorem mk_step3 :
    PDot.Source.Red ⟨_, γK4, .app hM4 fM4⟩ ⟨_, γK4, .path fM4⟩ Rename.id :=
  .red_app hM4_lookups

/-- **Any step of `maker f`** is to the `let`, with the certified output of GDOT-49. -/
theorem mk_red1 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γK, .app mkrP fM⟩ c' ρ) :
    c' = ⟨_, γK, letTm⟩ ∧ tmOK mkOut :=
  red_app_cmp stK stK_fn mk_declared (.ty_var mk_declared) .subtyp_top .subtyp_refl mkArg
    mkCall_tm rfl trivial (fun _ => trivial) hr

/-- **Any step of the `let`** is the allocation, with the certified store and continuation of
the accepted extension at `mkOut`. -/
theorem mk_red2 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γK, letTm⟩ c' ρ) :
    c' = ⟨_, γK4, .app hM4 fM4⟩ ∧ fnOK stK4 ∧ tmOK allocCont := by
  cases hr with
  | red_let_val => exact ⟨rfl, alloc_certs⟩
  | red_let_tgt h => cases h

/-- **Any step of `h f`** is to `f`, with the certified output of GDOT-50 at `allocCont`. -/
theorem mk_red3 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γK4, .app hM4 fM4⟩ c' ρ) :
    c' = ⟨_, γK4, .path fM4⟩ ∧ tmOK finalOut :=
  red_parts_decl stK4 alloc_certs.1 allocCont hM4_declared alloc_certs.2
    (fun _ => ⟨trivial, trivial⟩) hr

/-- **The three steps.** -/
theorem mk_trace : PDot.Source.Reds ⟨_, γK, .app mkrP fM⟩ ⟨_, γK4, .path fM4⟩ :=
  .step ⟨_, mk_step1⟩ (.step ⟨_, mk_step2⟩ (.step ⟨_, mk_step3⟩ .refl))

end SubAlloc

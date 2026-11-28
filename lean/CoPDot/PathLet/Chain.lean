import PathLet.Bind

/-!
# A call, a path binding and a call: `binder f ⟼ let z = f in f z ⟼ f f ⟼ f` (GDOT-52, new)

**The store** `stB` extends the accepted `stP2` (`o`, then `f = λ(v : ⊤). v`, declared at
`F = ∀(v : ⊤) ⊤`) by

```text
binder = λ(u : ⊤). let z = u in f z          declared at F
```

Its entry is the body typed by the ordinary `let` rule: the bound path `u` by the variable
rule, the continuation `f z` by the application rule with the variable rule for `f` and for
`z` (`binderBody`).  It is certified (`binderBody_tm`), so `fnOK stB` (`stB_fn`).  The stored
body contains the path-binding `let`; no step inside a `let` initializer occurs in the chain.

**Step 1, by GDOT-49.**  `bCall` is `binder f` at the visible function type `∀(u : F) ⊤`:
`subtyp_top` at the domain, `subtyp_refl` at the result, the argument `bArg : f : F` by the
variable rule.  `bOut` is `cmpOut` at it, certified by `cmp_app_tm` (`bOut_tm`).

* `bOut_form`: **its actual form**: the ordinary `let` rule under the subsumption rule with
  `subtyp_refl`.  The path premise is `bInit = ty_sub bArg subtyp_top`: the typing of the bound
  path keeps the wrapper of the domain comparison.  The continuation premise is `bCont`, the
  application rule with the variable rule for `f` and for `z`.
* `bOut_wraps`: it is the wrapped form of `PathLet/Bind.lean`, with one wrapper.

**Step 2, by this project, on that same derivation.**

* `bInit_img`: the row of the bound type `⊤` for `bInit`.  The type is in the row `plain`, so
  the row is `dclTy bInit`, and it is taken from the certificate `bOut_tm` of the first output.
* `bOut2` is `letPathWrapOut bInit bCont` at the wrapper of `bOut`: the substitution of the
  actual path typing `bInit` in `bCont`, under `subtyp_refl`.  `bOut2_tm`: certified, by
  `let_path_of_eq`, **from `bOut_tm`** and `bInit_img`.  The continuation term is a call, so
  the wrapper condition holds vacuously.
* `bOut2_form`: **its actual form**: the application rule for `f f` with the variable rule for
  `f` and the argument `bInit`, under `subtyp_refl`.

**Step 3, by GDOT-50, on the output of step 2, in the same store.**

* `bOut2_parts`: its parts.  The base call is a call of `f` at its declared type
  (`bOut2_decl`): the declared family.
* `bOut3` is `declPartsOut stB bOut2`.  `bOut3_tm`: certified, by `declParts_tm`, **from
  `bOut2_tm`**.  The body of `f` is a path, so the wrapper condition is asked; the wrapper is
  `subtyp_refl`.
* `bOut3_form`: **the final typing of `f : ⊤`**: `bArg` under `subtyp_top` and then under
  `subtyp_refl`.  `bOut3_dcl`: `dclTy`, through `tmOK_path`.

**The three pinned steps** (`b_step1`, `b_step2`, `b_step3`), **with their certificates for
any step** (`b_red1`, `b_red2`, `b_red3`), **and the trace** (`b_trace`).  The store is `stB`
throughout.  A chain from a named store.  No configuration invariant.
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

/-! ## The store -/

/-- `λ(u : ⊤). let z = u in f z`, in the store after `f`. -/
abbrev binderLam : Val ((([] : Sig),x),x) :=
  .lam .top (.lett (.path (.var .here)) (.app (.var (.there (.there .here))) (.var .here)))

/-- `o ↦ …, f ↦ λ(v : ⊤). v, binder ↦ λ(u : ⊤). let z = u in f z`. -/
abbrev γB : Store (((([] : Sig),x),x),x) := γP2.cons binderLam
abbrev GB : Ctx (((([] : Sig),x),x),x) := GP2.cons TopFun
abbrev ΔB : SCl (((([] : Sig),x),x),x) := ΔP2.lift

/-- **The body of `binder` under its parameter**: the ordinary `let` rule, the bound path `u`
by the variable rule, the continuation `f z` by the application rule. -/
def binderBody :
    GTy (GP2.cons .top) ΔP2.lift
      (.lett (.path (.var .here)) (.app (.var (.there (.there .here))) (.var .here))) .top :=
  .ty_let (T := .top) (U := .top) (.ty_var rfl)
    (.ty_all_elim (S := .top) (T := .top) (.ty_var rfl) (.ty_var rfl))

/-- **It is certified.** -/
theorem binderBody_tm : tmOK binderBody := ⟨trivial, trivial, imgAt_var _ _⟩

/-- **The store with `binder`.** -/
def stB : GStoreTy γB GB ΔB := .lam stP2 binderBody

/-- **Its function entries are certified.** -/
theorem stB_fn : fnOK stB := ⟨stP2_fn, binderBody_tm⟩

abbrev bP : Path (((([] : Sig),x),x),x) := .var .here
abbrev fB : Path (((([] : Sig),x),x),x) := .var (.there .here)

/-- The declared type of `binder` is `F`. -/
theorem b_declared : GB.lookup .here = TopFun := rfl

/-- The declared type of `f` is `F`. -/
theorem fB_declared : GB.lookup (.there .here) = TopFun := rfl

/-! ## Step 1: the call of `binder` -/

/-- **`binder : ∀(u : F) ⊤`**: `F <: ⊤` at the domain, reflexivity at the result. -/
def bFun : GTy GB ΔB (.path bP) (.all TopFun .top) :=
  .ty_sub (.ty_var b_declared) (.subtyp_all .subtyp_top .subtyp_refl)

/-- `f : F`, by the variable rule. -/
def bArg : GTy GB ΔB (.path fB) TopFun := .ty_var fB_declared

/-- **`binder f`**, at the visible function type `∀(u : F) ⊤`. -/
def bCall : GTy GB ΔB (.app bP fB) .top := .ty_all_elim (S := TopFun) (T := .top) bFun bArg

theorem bCall_tm : tmOK bCall := (tmOK_app bFun bArg).mpr ⟨⟨trivial, trivial⟩, imgAt_var _ _⟩

theorem bCall_cmp : cmpCall bCall := b_declared

/-- `f z`, under `z`. -/
abbrev zfTm : Tm ((((([] : Sig),x),x),x),x) := .app (.var (.there (.there .here))) (.var .here)

/-- `let z = f in f z`. -/
abbrev letB : Tm (((([] : Sig),x),x),x) := .lett (.path fB) zfTm

/-- **The output of step 1**: the output of GDOT-49 at `bCall`, a typing of the `let`. -/
def bOut : GTy GB ΔB letB .top :=
  cmpOut stB (x := .here) (S₁ := .top) (T₁ := .top) b_declared .subtyp_top .subtyp_refl bArg

/-- **It is certified**, by the theorem of GDOT-49. -/
theorem bOut_tm : tmOK bOut :=
  cmp_app_tm stB_fn b_declared (.ty_var b_declared) .subtyp_top .subtyp_refl bArg bCall_tm rfl
    trivial (fun _ => trivial)

/-- **The path premise**: `f : ⊤`, the argument typing under the domain comparison. -/
def bInit : GTy GB ΔB (.path fB) .top := .ty_sub bArg .subtyp_top

/-- The continuation premise: `f z`, by the variable rule for `f` and for `z`. -/
def bCont : GTy (GB.cons .top) ΔB.lift zfTm Ty.top.weaken :=
  .ty_all_elim (S := .top) (T := .top) (.ty_var rfl) (.ty_var rfl)

/-- **The actual form of the output**: the ordinary `let` rule, under the subsumption rule with
the result comparison; the path premise keeps the domain comparison. -/
theorem bOut_form :
    bOut = .ty_sub (.ty_let (T := .top) (U := .top) bInit bCont) .subtyp_refl := rfl

/-- It is the wrapped form, with one wrapper. -/
theorem bOut_wraps :
    bOut = (Wraps.snoc .nil .subtyp_refl).app (.ty_let (T := .top) (U := .top) bInit bCont) :=
  rfl

/-! ## Step 2: the path binding -/

/-- **The row of the bound type for the path premise**, from the certificate of the output of
step 1: the bound type is in the row `plain`. -/
theorem bInit_img : imgOK (.top : Ty (((([] : Sig),x),x),x)) bInit :=
  imgOK_of_plain bInit rfl
    ((let_path_input bInit bCont (.snoc .nil .subtyp_refl)).mp
      ((congrArg tmOK bOut_wraps).mp bOut_tm)).1

/-- **The output of step 2**: the substitution of the path premise in the continuation
premise, under the wrapper of `bOut`.  A typing of `f f`. -/
def bOut2 : GTy GB ΔB (.app fB fB) .top :=
  letPathWrapOut bInit bCont (.snoc .nil .subtyp_refl)

/-- **It is certified**, from the certificate of the output of step 1 and the image row. -/
theorem bOut2_tm : tmOK bOut2 :=
  let_path_of_eq bOut bInit bCont (.snoc .nil .subtyp_refl) bOut_wraps bOut_tm bInit_img
    (fun h => False.elim h)

/-- **Its actual form**: the application rule for `f f` with the path premise as argument,
under the subsumption rule with the result comparison. -/
theorem bOut2_form :
    bOut2
      = .ty_sub (.ty_all_elim (S := .top) (T := .top) (.ty_var fB_declared) bInit)
          .subtyp_refl := rfl

/-! ## Step 3: the call of `f` -/

/-- **The parts of the output of step 2.** -/
theorem bOut2_parts :
    appParts bOut2 = ⟨.top, .top, .ty_var fB_declared, bInit, .snoc .nil .subtyp_refl⟩ := rfl

/-- **The base call is at the declared type of `f`.** -/
theorem bOut2_decl : declCall (appParts bOut2).base := fB_declared

/-- **The output of step 3**, computed from the output of step 2, in the same store. -/
def bOut3 : GTy GB ΔB (.path fB) .top := declPartsOut stB bOut2 fB_declared

/-- **It is certified**, from the certificate of the output of step 2. -/
theorem bOut3_tm : tmOK bOut3 :=
  declParts_tm stB_fn bOut2 fB_declared bOut2_tm (fun _ => ⟨trivial, trivial⟩)

/-- **The final typing of `f : ⊤`**: the argument typing under the domain comparison and under
the result comparison. -/
theorem bOut3_form : bOut3 = .ty_sub (.ty_sub bArg .subtyp_top) .subtyp_refl := rfl

/-- `dclTy` of the final typing. -/
theorem bOut3_dcl : dclTy bOut3 := (tmOK_path bOut3).mp bOut3_tm

/-! ## The pinned steps and the trace -/

/-- `binder`, as the store has it. -/
abbrev binderVal : Val (((([] : Sig),x),x),x) :=
  .lam .top
    (.lett (.path (.var .here)) (.app (.var (.there (.there (.there .here)))) (.var .here)))

/-- The lookup of `binder`. -/
theorem b_lookups : Lookups γB (.defp bP) (.defv binderVal) := Lookups.single .lookup_var

/-- The lookup of `f`. -/
theorem fB_lookups : Lookups γB (.defp fB) (.defv idLam) := Lookups.single .lookup_var

/-- The pinned step `binder f ⟼ let z = f in f z`. -/
theorem b_step1 : PDot.Source.Red ⟨_, γB, .app bP fB⟩ ⟨_, γB, letB⟩ Rename.id :=
  .red_app b_lookups

/-- The pinned step `let z = f in f z ⟼ f f`. -/
theorem b_step2 : PDot.Source.Red ⟨_, γB, letB⟩ ⟨_, γB, .app fB fB⟩ Rename.id :=
  .red_let_path

/-- The pinned step `f f ⟼ f`. -/
theorem b_step3 : PDot.Source.Red ⟨_, γB, .app fB fB⟩ ⟨_, γB, .path fB⟩ Rename.id :=
  .red_app fB_lookups

/-- **Any step of `binder f`** is to the `let`, with the certified output of GDOT-49. -/
theorem b_red1 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γB, .app bP fB⟩ c' ρ) :
    c' = ⟨_, γB, letB⟩ ∧ tmOK bOut :=
  red_app_cmp stB stB_fn b_declared (.ty_var b_declared) .subtyp_top .subtyp_refl bArg bCall_tm
    rfl trivial (fun _ => trivial) hr

/-- **Any step of the `let`** is to `f f` in the same store, with the certified output of this
project at `bOut`. -/
theorem b_red2 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γB, letB⟩ c' ρ) :
    c' = ⟨_, γB, .app fB fB⟩ ∧ fnOK stB ∧ tmOK bOut2 :=
  red_let_path_store stB stB_fn bInit bCont (.snoc .nil .subtyp_refl)
    ((congrArg tmOK bOut_wraps).mp bOut_tm) bInit_img (fun h => False.elim h) hr

/-- **Any step of `f f`** is to `f`, with the certified output of GDOT-50 at `bOut2`. -/
theorem b_red3 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γB, .app fB fB⟩ c' ρ) :
    c' = ⟨_, γB, .path fB⟩ ∧ tmOK bOut3 :=
  red_parts_decl stB stB_fn bOut2 fB_declared bOut2_tm (fun _ => ⟨trivial, trivial⟩) hr

/-- **The three steps.** -/
theorem b_trace : PDot.Source.Reds ⟨_, γB, .app bP fB⟩ ⟨_, γB, .path fB⟩ :=
  .step ⟨_, b_step1⟩ (.step ⟨_, b_step2⟩ (.step ⟨_, b_step3⟩ .refl))

end PathLet

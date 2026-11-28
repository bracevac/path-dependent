import LetInit.Outer

/-!
# A call, an initializer step and a path binding (GDOT-53, new)

`n f ⟼ let z = f f in z ⟼ let z = f in z ⟼ f`

**The store** `stN` extends the accepted `stP2` (`o`, then `f = λ(v : ⊤). v`, declared at
`F = ∀(v : ⊤) ⊤`) by a function, here called `n`,

```text
n = λ(u : ⊤). let z = f u in z          declared at F
```

Its entry is the body typed by the ordinary `let` rule: the initializer `f u` by the
application rule with the variable rule for `f` and for `u`, the continuation `z` by the
variable rule (`nestBody`).  It is certified (`nestBody_tm`), so `fnOK stN` (`stN_fn`).

**Step 1, by GDOT-49.**  `nCall` is `n f` at the visible function type `∀(u : F) ⊤`:
`subtyp_top` at the domain, `subtyp_refl` at the result, the argument `nArg : f : F`.  `nOut`
is `cmpOut` at it, certified by `cmp_app_tm` (`nOut_tm`).

* `nOut_form`: **its actual form**: the ordinary `let` rule under the subsumption rule with
  `subtyp_refl`, the result wrapper.  The initializer premise is `nInner`: the application
  rule for `f f` with the variable rule for `f` and the argument `nArg` under `subtyp_top`, the
  comparison of the domain.  The continuation premise is `nCont`, the variable rule for `z`.
* `nOut_wraps`: the wrapped form, with one wrapper around the `let`.

**Step 2, by this project, on that same derivation.**  The initializer `f f` steps to `f`.

* `nInner_parts`, `nInner_decl`: the inner call has no wrapper of its own and is at the
  declared type of `f`: the declared family.
* `nPath` is `declPartsOut stN nInner`, **the typing that the inner call returns**; it is
  `nArg` under `subtyp_top` (`nPath_form`).
* `nOut2` is `letPartsOut stN nInner … nCont` at the wrapper of `nOut`.  `nOut2_tm`: certified,
  by `let_parts_of_eq`, **from `nOut_tm`**.  No condition on the wrapper around the `let`.
* `nOut2_form`: the ordinary `let` rule with `nPath` and `nCont`, under `subtyp_refl`.

**Step 3, by GDOT-52, on the output of step 2.**

* `nPath_img`: the row of the bound type `⊤` for `nPath`.  The type is in the row `plain`; the
  row is `dclTy nPath`, taken from the certificate `nOut2_tm`.
* `nOut3` is `letPathWrapOut nPath nCont` at the wrapper of `nOut2`: the substitution of
  `nPath`, the typing that the inner call returned, in `nCont`.  `nOut3_tm`: certified, by
  `let_path_of_eq`, **from `nOut2_tm`** and `nPath_img`.  The continuation is the path `z`, so
  the wrapper condition is asked; the wrapper is `subtyp_refl`.
* `nOut3_form`: **the final typing of `f : ⊤`**: `nArg` under `subtyp_top`, the comparison of
  the domain, and under `subtyp_refl`, the comparison of the result.  `nOut3_dcl`: `dclTy`,
  through `tmOK_path`.

**The three pinned steps** (`n_step1`, `n_step2`, `n_step3`); **for any step** `n_red1`,
`n_red2` (with the identity renaming), `n_red3`; **the trace** `n_trace`.  The store is `stN`
throughout.  A chain from a named store.  No configuration invariant.

**Two more instances of the initializer result**, in the accepted `stP2`.

* **The comparison family** (`ffLet`): `let z = f f in z`, the inner call typed by the accepted
  `ffCall`.  The output `ffLetOut` is the `let` rule with the accepted `ffOut` (`ffLetOut_form`),
  certified by `let_cmp_tm` with the premises of GDOT-49 (`ffLetOut_tm`); `ffLet_step`,
  `ffLet_red`.
* **A `let` of a path inside a `let`** (`pinLet`): `let y = (let z = f in z) in y`.  The output
  `pinOut` is the `let` rule with the output of GDOT-52 for the inner `let`, certified by
  `let_pathin_tm_plain` (`pinOut_tm`); it is the typing `pinInner` of the inner `let` itself
  (`pinOut_eq`); `pinLet_step`, `pinLet_red`.  No store typing.
-/

namespace LetInit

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

/-! ## The store -/

/-- `λ(u : ⊤). let z = f u in z`, in the store after `f`. -/
abbrev nestLam : Val ((([] : Sig),x),x) :=
  .lam .top (.lett (.app (.var (.there .here)) (.var .here)) (.path (.var .here)))

/-- `o ↦ …, f ↦ λ(v : ⊤). v, n ↦ λ(u : ⊤). let z = f u in z`. -/
abbrev γN : Store (((([] : Sig),x),x),x) := γP2.cons nestLam
abbrev GN : Ctx (((([] : Sig),x),x),x) := GP2.cons TopFun
abbrev ΔN : SCl (((([] : Sig),x),x),x) := ΔP2.lift

/-- **The body of `n` under its parameter**: the ordinary `let` rule, the initializer `f u` by
the application rule, the continuation `z` by the variable rule. -/
def nestBody :
    GTy (GP2.cons .top) ΔP2.lift
      (.lett (.app (.var (.there .here)) (.var .here)) (.path (.var .here))) .top :=
  .ty_let (T := .top) (U := .top)
    (.ty_all_elim (S := .top) (T := .top) (.ty_var rfl) (.ty_var rfl)) (.ty_var rfl)

/-- **It is certified.** -/
theorem nestBody_tm : tmOK nestBody := ⟨⟨trivial, imgAt_var _ _⟩, trivial⟩

/-- **The store with `n`.** -/
def stN : GStoreTy γN GN ΔN := .lam stP2 nestBody

/-- **Its function entries are certified.** -/
theorem stN_fn : fnOK stN := ⟨stP2_fn, nestBody_tm⟩

abbrev nP : Path (((([] : Sig),x),x),x) := .var .here
abbrev fN : Path (((([] : Sig),x),x),x) := .var (.there .here)

/-- The declared type of `n` is `F`. -/
theorem n_declared : GN.lookup .here = TopFun := rfl

/-- The declared type of `f` is `F`. -/
theorem fN_declared : GN.lookup (.there .here) = TopFun := rfl

/-! ## Step 1: the call of `n` -/

/-- **`n : ∀(u : F) ⊤`**: `F <: ⊤` at the domain, reflexivity at the result. -/
def nFun : GTy GN ΔN (.path nP) (.all TopFun .top) :=
  .ty_sub (.ty_var n_declared) (.subtyp_all .subtyp_top .subtyp_refl)

/-- `f : F`, by the variable rule. -/
def nArg : GTy GN ΔN (.path fN) TopFun := .ty_var fN_declared

/-- **`n f`**, at the visible function type `∀(u : F) ⊤`. -/
def nCall : GTy GN ΔN (.app nP fN) .top := .ty_all_elim (S := TopFun) (T := .top) nFun nArg

theorem nCall_tm : tmOK nCall := (tmOK_app nFun nArg).mpr ⟨⟨trivial, trivial⟩, imgAt_var _ _⟩

theorem nCall_cmp : cmpCall nCall := n_declared

/-- `z`, under `z`. -/
abbrev zTm : Tm ((((([] : Sig),x),x),x),x) := .path (.var .here)

/-- `let z = f f in z`. -/
abbrev letFF : Tm (((([] : Sig),x),x),x) := .lett (.app fN fN) zTm

/-- `let z = f in z`. -/
abbrev letF : Tm (((([] : Sig),x),x),x) := .lett (.path fN) zTm

/-- **The output of step 1**: the output of GDOT-49 at `nCall`, a typing of
`let z = f f in z`. -/
def nOut : GTy GN ΔN letFF .top :=
  cmpOut stN (x := .here) (S₁ := .top) (T₁ := .top) n_declared .subtyp_top .subtyp_refl nArg

/-- **It is certified**, by the theorem of GDOT-49. -/
theorem nOut_tm : tmOK nOut :=
  cmp_app_tm stN_fn n_declared (.ty_var n_declared) .subtyp_top .subtyp_refl nArg nCall_tm rfl
    trivial (fun _ => trivial)

/-- **The initializer premise**: `f f`, the argument under the comparison of the domain. -/
def nInner : GTy GN ΔN (.app fN fN) .top :=
  .ty_all_elim (S := .top) (T := .top) (.ty_var fN_declared) (.ty_sub nArg .subtyp_top)

/-- The continuation premise: `z`, by the variable rule. -/
def nCont : GTy (GN.cons .top) ΔN.lift zTm Ty.top.weaken := .ty_var rfl

/-- **The actual form of the output**: the ordinary `let` rule, under the subsumption rule with
the result comparison. -/
theorem nOut_form :
    nOut = .ty_sub (.ty_let (T := .top) (U := .top) nInner nCont) .subtyp_refl := rfl

/-- It is the wrapped form, with one wrapper around the `let`. -/
theorem nOut_wraps :
    nOut = (Wraps.snoc .nil .subtyp_refl).app (.ty_let (T := .top) (U := .top) nInner nCont) :=
  rfl

/-! ## Step 2: the step inside the initializer -/

/-- The parts of the inner call: no wrapper of its own. -/
theorem nInner_parts :
    appParts nInner = ⟨.top, .top, .ty_var fN_declared, .ty_sub nArg .subtyp_top, .nil⟩ := rfl

/-- **The inner call is at the declared type of `f`.** -/
theorem nInner_decl : declCall nInner := fN_declared

/-- **The typing that the inner call returns**: the output of GDOT-50 at `nInner`. -/
def nPath : GTy GN ΔN (.path fN) .top := declPartsOut stN nInner fN_declared

/-- It is the argument typing under the comparison of the domain. -/
theorem nPath_form : nPath = .ty_sub nArg .subtyp_top := rfl

/-- **The output of step 2**: the `let` rule with the returned typing and the continuation
premise of `nOut`, under the wrapper of `nOut`.  A typing of `let z = f in z`. -/
def nOut2 : GTy GN ΔN letF .top :=
  letPartsOut stN nInner fN_declared nCont (.snoc .nil .subtyp_refl)

/-- **It is certified**, from the certificate of the output of step 1. -/
theorem nOut2_tm : tmOK nOut2 :=
  let_parts_of_eq stN_fn nOut nInner fN_declared nCont (.snoc .nil .subtyp_refl) nOut_wraps
    nOut_tm (fun _ => trivial)

/-- **Its actual form.** -/
theorem nOut2_form :
    nOut2 = .ty_sub (.ty_let (T := .top) (U := .top) nPath nCont) .subtyp_refl := rfl

/-- It is the wrapped form of a `let` of a path, with one wrapper. -/
theorem nOut2_wraps :
    nOut2 = (Wraps.snoc .nil .subtyp_refl).app (.ty_let (T := .top) (U := .top) nPath nCont) :=
  rfl

/-! ## Step 3: the path binding -/

/-- **The row of the bound type for the returned typing**, from the certificate of the output
of step 2: the bound type is in the row `plain`. -/
theorem nPath_img : imgOK (.top : Ty (((([] : Sig),x),x),x)) nPath :=
  imgOK_of_plain nPath rfl
    ((let_path_input nPath nCont (.snoc .nil .subtyp_refl)).mp
      ((congrArg tmOK nOut2_wraps).mp nOut2_tm)).1

/-- **The output of step 3**: the output of GDOT-52 at the premises and the wrapper of
`nOut2`. -/
def nOut3 : GTy GN ΔN (.path fN) .top := letPathWrapOut nPath nCont (.snoc .nil .subtyp_refl)

/-- **It is certified**, from the certificate of the output of step 2 and the image row. -/
theorem nOut3_tm : tmOK nOut3 :=
  let_path_of_eq nOut2 nPath nCont (.snoc .nil .subtyp_refl) nOut2_wraps nOut2_tm nPath_img
    (fun _ => ⟨trivial, trivial⟩)

/-- **The final typing of `f : ⊤`**: the argument typing under the comparison of the domain
and under the comparison of the result. -/
theorem nOut3_form : nOut3 = .ty_sub (.ty_sub nArg .subtyp_top) .subtyp_refl := rfl

/-- `dclTy` of the final typing. -/
theorem nOut3_dcl : dclTy nOut3 := (tmOK_path nOut3).mp nOut3_tm

/-! ## The pinned steps and the trace -/

/-- `n`, as the store has it. -/
abbrev nestVal : Val (((([] : Sig),x),x),x) :=
  .lam .top (.lett (.app (.var (.there (.there .here))) (.var .here)) (.path (.var .here)))

/-- The lookup of `n`. -/
theorem n_lookups : Lookups γN (.defp nP) (.defv nestVal) := Lookups.single .lookup_var

/-- The lookup of `f`. -/
theorem fN_lookups : Lookups γN (.defp fN) (.defv idLam) := Lookups.single .lookup_var

/-- The pinned step `n f ⟼ let z = f f in z`. -/
theorem n_step1 : PDot.Source.Red ⟨_, γN, .app nP fN⟩ ⟨_, γN, letFF⟩ Rename.id :=
  .red_app n_lookups

/-- The pinned step `let z = f f in z ⟼ let z = f in z`, inside the initializer. -/
theorem n_step2 : PDot.Source.Red ⟨_, γN, letFF⟩ ⟨_, γN, letF⟩ Rename.id :=
  red_let_tgt_id (.red_app fN_lookups)

/-- The pinned step `let z = f in z ⟼ f`. -/
theorem n_step3 : PDot.Source.Red ⟨_, γN, letF⟩ ⟨_, γN, .path fN⟩ Rename.id :=
  .red_let_path

/-- **Any step of `n f`** is to `let z = f f in z`, with the certified output of GDOT-49. -/
theorem n_red1 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γN, .app nP fN⟩ c' ρ) :
    c' = ⟨_, γN, letFF⟩ ∧ tmOK nOut :=
  red_app_cmp stN stN_fn n_declared (.ty_var n_declared) .subtyp_top .subtyp_refl nArg nCall_tm
    rfl trivial (fun _ => trivial) hr

/-- **Any step of `let z = f f in z`** is to `let z = f in z` with the identity renaming, with
the certified output of this project at `nOut`. -/
theorem n_red2 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γN, letFF⟩ c' ρ) :
    c' = ⟨_, γN, letF⟩ ∧ HEq ρ (Rename.id : Rename (((([] : Sig),x),x),x) _) ∧ tmOK nOut2 :=
  red_let_parts stN stN_fn nInner fN_declared nCont (.snoc .nil .subtyp_refl)
    ((congrArg tmOK nOut_wraps).mp nOut_tm) (fun _ => trivial) hr

/-- **Any step of `let z = f in z`** is to `f`, with the certified output of GDOT-52 at
`nOut2`. -/
theorem n_red3 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γN, letF⟩ c' ρ) :
    c' = ⟨_, γN, .path fN⟩ ∧ tmOK nOut3 :=
  red_let_path_wrap nPath nCont (.snoc .nil .subtyp_refl)
    ((congrArg tmOK nOut2_wraps).mp nOut2_tm) nPath_img (fun _ => ⟨trivial, trivial⟩) hr

/-- **The three steps.** -/
theorem n_trace : PDot.Source.Reds ⟨_, γN, .app nP fN⟩ ⟨_, γN, .path fN⟩ :=
  .step ⟨_, n_step1⟩ (.step ⟨_, n_step2⟩ (.step ⟨_, n_step3⟩ .refl))

/-! ## The comparison family under a `let` -/

/-- The continuation `z : ⊤`, in the store after `f`. -/
def zc2 : GTy (GP2.cons .top) ΔP2.lift (.path (.var .here)) Ty.top.weaken := .ty_var rfl

/-- **`let z = f f in z`**, the inner call typed by the accepted `ffCall`. -/
def ffLet : GTy GP2 ΔP2 (.lett (.app f2 f2) (.path (.var .here))) .top :=
  .ty_let (T := .top) (U := .top) ffCall zc2

theorem ffLet_tm : tmOK ffLet := (tmOK_let ffCall zc2).mpr ⟨ffCall_tm, trivial⟩

/-- **The output**: the `let` rule with the output of GDOT-49 at `ffCall`. -/
def ffLetOut : GTy GP2 ΔP2 (.lett (.path f2) (.path (.var .here))) .top :=
  letCmpOut stP2 (x := .here) (S₁ := .top) (T₁ := .top) ff_declared .subtyp_top .subtyp_refl
    ffArg .nil zc2 .nil

/-- **It is certified**, by the theorem for the comparison family, with the premises of
GDOT-49. -/
theorem ffLetOut_tm : tmOK ffLetOut :=
  let_cmp_tm stP2_fn ff_declared (.ty_var ff_declared) .subtyp_top .subtyp_refl ffArg .nil zc2
    .nil ffLet_tm rfl trivial (fun _ => trivial) (fun _ => trivial)

/-- Its form: the `let` rule with the accepted `ffOut`. -/
theorem ffLetOut_form : ffLetOut = .ty_let (T := .top) (U := .top) ffOut zc2 := rfl

/-- The constructed step. -/
theorem ffLet_step :
    PDot.Source.Red ⟨_, γP2, .lett (.app f2 f2) (.path (.var .here))⟩
      ⟨_, γP2, .lett (.path f2) (.path (.var .here))⟩ Rename.id :=
  let_cmp_step stP2 ff_declared f2 (.path (.var .here))

/-- **Any step of it**: the target, the identity renaming, the certified output. -/
theorem ffLet_red {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γP2, .lett (.app f2 f2) (.path (.var .here))⟩ c' ρ) :
    c' = ⟨_, γP2, .lett (.path f2) (.path (.var .here))⟩
      ∧ HEq ρ (Rename.id : Rename ((([] : Sig),x),x) _) ∧ tmOK ffLetOut :=
  red_let_cmp stP2 stP2_fn ff_declared (.ty_var ff_declared) .subtyp_top .subtyp_refl ffArg .nil
    zc2 .nil ffLet_tm rfl trivial (fun _ => trivial) (fun _ => trivial) hr

/-! ## A `let` of a path inside a `let` -/

/-- The continuation `z : F`, in the store after `f`. -/
def pinCont : GTy (GP2.cons TopFun) ΔP2.lift (.path (.var .here)) TopFun := .ty_var rfl

/-- The inner `let`: `let z = f in z : F`. -/
def pinInner : GTy GP2 ΔP2 (.lett (.path f2) (.path (.var .here))) TopFun :=
  .ty_let (T := TopFun) (U := TopFun) (.ty_var ff_declared) pinCont

/-- **`let y = (let z = f in z) in y : F`.** -/
def pinLet :
    GTy GP2 ΔP2 (.lett (.lett (.path f2) (.path (.var .here))) (.path (.var .here))) TopFun :=
  .ty_let (T := TopFun) (U := TopFun) pinInner pinCont

theorem pinLet_tm : tmOK pinLet := ⟨⟨trivial, trivial⟩, trivial⟩

/-- **The output**: the `let` rule with the output of GDOT-52 at the inner `let`. -/
def pinOut : GTy GP2 ΔP2 (.lett (.path f2) (.path (.var .here))) TopFun :=
  letPathInOut (V₀ := TopFun) (V := TopFun) (.ty_var ff_declared) pinCont .nil pinCont .nil

/-- **It is certified**: the inner bound type is in the row `plain`. -/
theorem pinOut_tm : tmOK pinOut :=
  let_pathin_tm_plain (V₀ := TopFun) (V := TopFun) (.ty_var ff_declared) pinCont .nil pinCont
    .nil pinLet_tm rfl (fun _ => trivial)

/-- It is the typing of the inner `let`. -/
theorem pinOut_eq : pinOut = pinInner := rfl

/-- The constructed step. -/
theorem pinLet_step :
    PDot.Source.Red ⟨_, γP2, .lett (.lett (.path f2) (.path (.var .here))) (.path (.var .here))⟩
      ⟨_, γP2, .lett (.path f2) (.path (.var .here))⟩ Rename.id :=
  let_pathin_step γP2 f2 (.path (.var .here)) (.path (.var .here))

/-- **Any step of it**: the target, the identity renaming, the certified output. -/
theorem pinLet_red {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red
      ⟨_, γP2, .lett (.lett (.path f2) (.path (.var .here))) (.path (.var .here))⟩ c' ρ) :
    c' = ⟨_, γP2, .lett (.path f2) (.path (.var .here))⟩
      ∧ HEq ρ (Rename.id : Rename ((([] : Sig),x),x) _) ∧ tmOK pinOut :=
  red_let_pathin (V₀ := TopFun) (V := TopFun) (.ty_var ff_declared) pinCont .nil pinCont .nil
    pinLet_tm (imgAt_var _ _) (fun _ => trivial) hr

end LetInit

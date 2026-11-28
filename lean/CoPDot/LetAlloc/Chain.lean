import LetAlloc.Alloc

/-!
# An allocation inside an initializer, a call there, and a path binding (GDOT-54, new)

```text
let z = (let h = λ(v : ⊤). v in h f) in z
  ⟼  let z = h f in z            the store extended by h
  ⟼  let z = f in z
  ⟼  f
```

**The store** is the accepted `stP2` (`o`, then `f = λ(v : ⊤). v`, declared at
`F = ∀(v : ⊤) ⊤`), with `stP2_fn`.

**The input** `aIn`, built from certified premises:

* `aInit`: the body of the function value, by the variable rule; the initializer of the inner
  `let` is typed by the introduction rule at it.
* `aCont0`: the inner continuation `h f`, by the application rule with the variable rule for
  `h` and the argument `f : ⊤` as the variable rule under `subtyp_top`.
* `aInner`: the inner `let` rule under one wrapper, `subtyp_refl`.
* `aIn`: the outer `let` rule with `aInner` and the variable rule for `z` (`zc2`, GDOT-53),
  under one wrapper, `subtyp_refl`.  `aIn_tm`: certified.  `aIn_wraps`: the displayed form.

**Step 1, by this project.**  `aRec` is `letVal stP2 aInner`, the accepted extension at the
actual inner derivation; it is the record of GDOT-51 (`aRec_eq`).

* `stA3`, `aCont`: its store and its continuation.  `stA3_form`: the store is
  `GStoreTy.lam stP2 aInit`.
* `aCont_form`: **the continuation that the extension returns**: the application rule for
  `h f` under `subtyp_refl`, the weakened inner wrapper; its function typing is the variable
  rule for `h` under `subtyp_refl`, the reflexivity that the narrowing of the allocation puts
  on the new variable; its argument is the variable rule for `f` under `subtyp_top`.
* `weakCont_zc2`: the outer continuation premise weakened below `z` is the variable rule for
  `z` in the extended context (`zc3`); the cast computes away.
* `aOut` is `letAllocOut` at the record, `zc2` and the outer wrapper.  `aOut_certs`: **the
  store and the output are certified**, by `let_alloc_of_eq`, from `aIn_tm` and `stP2_fn`.
* `aOut_form`: **its actual form**: the `let` rule with `aCont` and `zc3`, under `subtyp_refl`,
  the weakened outer wrapper.

**Step 2, by GDOT-53, on that output, in the store `stA3`.**  The initializer typing `aCont`
is a call of `h` at its declared type under one wrapper (`aCont_parts`, `aCont_decl`).

* `aPath` is `declPartsOut stA3 aCont`, the typing that the inner call returns: the variable
  rule for `f` under `subtyp_top` and under `subtyp_refl` (`aPath_form`).
* `aOut2` is `letPartsOut stA3 aCont … zc3` at the wrapper of `aOut`.  `aOut2_tm`: certified,
  by `let_parts_of_eq`, **from the two certificates of `aOut_certs`**.  The body of `h` is a
  path, so the inner wrapper condition is asked; the wrapper is `subtyp_refl`.
* `aOut2_form`: the `let` rule with `aPath` and `zc3`, under `subtyp_refl`.

**Step 3, by GDOT-52, on the output of step 2.**

* `aPath_img`: the row of the bound type `⊤` for `aPath`, from `aOut2_tm`; the type is in the
  row `plain`.
* `aOut3` is `letPathWrapOut aPath zc3` at the wrapper of `aOut2`.  `aOut3_tm`: certified, by
  `let_path_of_eq`, **from `aOut2_tm`** and `aPath_img`.
* `aOut3_form`: **the final typing of `f : ⊤`**: the variable rule for `f` under `subtyp_top`,
  the comparison of the input, under `subtyp_refl`, the weakened inner wrapper, and under
  `subtyp_refl`, the weakened outer wrapper.  All three are kept.  `aOut3_dcl`: `dclTy`.

**The three pinned steps** (`a_step1`, with the weakening renaming; `a_step2`; `a_step3`);
**for any step** `a_red1` (target, renaming `Rename.succ`, store and output), `a_red2`,
`a_red3`; **the trace** `a_trace`.  From the named store `stP2`.  No configuration invariant.
-/

namespace LetAlloc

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

/-! ## The input -/

/-- `h f`, under `h`, in the store after `f`. -/
abbrev hfA : Tm (((([] : Sig),x),x),x) := .app (.var .here) (.var (.there .here))

/-- `let h = λ(v : ⊤). v in h f`. -/
abbrev innerA : Tm ((([] : Sig),x),x) := .lett (.val idLam) hfA

/-- `let z = (let h = λ(v : ⊤). v in h f) in z`. -/
abbrev progA : Tm ((([] : Sig),x),x) := .lett innerA (.path (.var .here))

/-- The body of the function value, by the variable rule. -/
def aInit : GTy (GP2.cons .top) ΔP2.lift (.path (.var .here)) .top := .ty_var rfl

/-- The inner continuation: `h f`, the argument `f : ⊤` under `subtyp_top`. -/
def aCont0 : GTy (GP2.cons TopFun) ΔP2.lift hfA Ty.top.weaken :=
  .ty_all_elim (S := .top) (T := .top) (.ty_var rfl) (.ty_sub (.ty_var rfl) .subtyp_top)

/-- **The inner `let`**, under one wrapper. -/
def aInner : GTy GP2 ΔP2 innerA .top :=
  .ty_sub (.ty_let (T := TopFun) (U := .top) (.ty_all_intro aInit) aCont0) .subtyp_refl

/-- **The input**: the outer `let` with the inner one as initializer, under one wrapper. -/
def aIn : GTy GP2 ΔP2 progA .top :=
  .ty_sub (.ty_let (T := .top) (U := .top) aInner zc2) .subtyp_refl

/-- **The input is certified.** -/
theorem aIn_tm : tmOK aIn := ⟨⟨trivial, trivial, trivial, trivial⟩, trivial⟩

/-- It has the displayed form: one wrapper around the inner `let`, one around the outer. -/
theorem aIn_wraps :
    aIn
      = (Wraps.snoc .nil .subtyp_refl).app
          (.ty_let (T := .top) (U := .top)
            ((Wraps.snoc .nil .subtyp_refl).app
              (.ty_let (T := TopFun) (U := .top) (.ty_all_intro aInit) aCont0))
            zc2) := rfl

/-! ## Step 1: the allocation inside the initializer -/

/-- **The accepted extension at the inner `let`.** -/
def aRec : LetVal γP2 GP2 ΔP2 idLam hfA .top := letVal stP2 aInner

/-- It is the record of GDOT-51 at the premises and the wrapper of the inner `let`. -/
theorem aRec_eq : aRec = wrapAlloc stP2 aInit aCont0 (.snoc .nil .subtyp_refl) := rfl

/-- `o ↦ …, f ↦ …, h ↦ λ(v : ⊤). v`. -/
abbrev γA3 : Store (((([] : Sig),x),x),x) := γP2.cons idLam
abbrev GA3 : Ctx (((([] : Sig),x),x),x) := GP2.cons TopFun
abbrev ΔA3 : SCl (((([] : Sig),x),x),x) := ΔP2.lift

abbrev hA : Path (((([] : Sig),x),x),x) := .var .here
abbrev fA : Path (((([] : Sig),x),x),x) := .var (.there .here)

/-- **The store that the extension returns.** -/
def stA3 : GStoreTy γA3 GA3 ΔA3 := (letVal stP2 aInner).store

theorem stA3_form : stA3 = .lam stP2 aInit := rfl

/-- The declared type of `h` is `F`. -/
theorem hA_declared : GA3.lookup .here = TopFun := rfl

/-- **The continuation that the extension returns.** -/
def aCont : GTy GA3 ΔA3 (.app hA fA) .top := (letVal stP2 aInner).cont

/-- **Its actual form**: `h f`, the function typing under the reflexivity of the allocation,
the argument under `subtyp_top`, all under the weakened inner wrapper. -/
theorem aCont_form :
    aCont
      = .ty_sub
          (.ty_all_elim (S := .top) (T := .top) (.ty_sub (.ty_var hA_declared) .subtyp_refl)
            (.ty_sub (.ty_var rfl) .subtyp_top))
          .subtyp_refl := rfl

/-- The variable rule for `z`, in the extended context. -/
def zc3 : GTy (GA3.cons .top) ΔA3.lift (.path (.var .here)) Ty.top.weaken := .ty_var rfl

/-- **The outer continuation premise weakened below `z`** is that variable rule. -/
theorem weakCont_zc2 : weakCont TopFun (fun _ _ => none) zc2 = zc3 := rfl

/-- **The output of step 1**, computed from the record and the outer continuation premise. -/
def aOut : GTy GA3 ΔA3 (.lett (.app hA fA) (.path (.var .here))) .top :=
  letAllocOut (letVal stP2 aInner) zc2 (.snoc .nil .subtyp_refl)

/-- **The store and the output are certified**, from the certificate of the input. -/
theorem aOut_certs : fnOK stA3 ∧ tmOK aOut :=
  let_alloc_of_eq stP2_fn aIn aInner aInit aCont0 (.snoc .nil .subtyp_refl) zc2
    (.snoc .nil .subtyp_refl) rfl rfl aIn_tm (fun h => False.elim h)

/-- **Its actual form**: the `let` rule with the returned continuation and the weakened
continuation premise, under the weakened outer wrapper. -/
theorem aOut_form :
    aOut = .ty_sub (.ty_let (T := .top) (U := .top) aCont zc3) .subtyp_refl := rfl

/-- It is the wrapped form of a `let` around a call. -/
theorem aOut_wraps :
    aOut = (Wraps.snoc .nil .subtyp_refl).app (.ty_let (T := .top) (U := .top) aCont zc3) :=
  rfl

/-! ## Step 2: the call inside the initializer -/

/-- **The parts of the initializer typing**: a call of `h` under one wrapper. -/
theorem aCont_parts :
    appParts aCont
      = ⟨.top, .top, .ty_sub (.ty_var hA_declared) .subtyp_refl,
          .ty_sub (.ty_var rfl) .subtyp_top, .snoc .nil .subtyp_refl⟩ := rfl

/-- **The inner call is at the declared type of `h`.** -/
theorem aCont_decl : declCall (appParts aCont).base := hA_declared

/-- **The typing that the inner call returns**: the output of GDOT-50 at `aCont`. -/
def aPath : GTy GA3 ΔA3 (.path fA) .top := declPartsOut stA3 aCont hA_declared

/-- It is the variable rule for `f` under `subtyp_top` and under the inner wrapper. -/
theorem aPath_form : aPath = .ty_sub (.ty_sub (.ty_var rfl) .subtyp_top) .subtyp_refl := rfl

/-- **The output of step 2**: the output of GDOT-53 at `aOut`. -/
def aOut2 : GTy GA3 ΔA3 (.lett (.path fA) (.path (.var .here))) .top :=
  letPartsOut stA3 aCont hA_declared zc3 (.snoc .nil .subtyp_refl)

/-- **It is certified**, from the two certificates of step 1. -/
theorem aOut2_tm : tmOK aOut2 :=
  let_parts_of_eq aOut_certs.1 aOut aCont hA_declared zc3 (.snoc .nil .subtyp_refl) aOut_wraps
    aOut_certs.2 (fun _ => ⟨trivial, trivial⟩)

/-- **Its actual form.** -/
theorem aOut2_form :
    aOut2 = .ty_sub (.ty_let (T := .top) (U := .top) aPath zc3) .subtyp_refl := rfl

/-- It is the wrapped form of a `let` of a path. -/
theorem aOut2_wraps :
    aOut2 = (Wraps.snoc .nil .subtyp_refl).app (.ty_let (T := .top) (U := .top) aPath zc3) :=
  rfl

/-! ## Step 3: the path binding -/

/-- **The row of the bound type for the returned typing**, from the certificate of the output
of step 2. -/
theorem aPath_img : imgOK (.top : Ty (((([] : Sig),x),x),x)) aPath :=
  imgOK_of_plain aPath rfl
    ((let_path_input aPath zc3 (.snoc .nil .subtyp_refl)).mp
      ((congrArg tmOK aOut2_wraps).mp aOut2_tm)).1

/-- **The output of step 3**: the output of GDOT-52 at `aOut2`. -/
def aOut3 : GTy GA3 ΔA3 (.path fA) .top := letPathWrapOut aPath zc3 (.snoc .nil .subtyp_refl)

/-- **It is certified**, from the certificate of the output of step 2 and the image row. -/
theorem aOut3_tm : tmOK aOut3 :=
  let_path_of_eq aOut2 aPath zc3 (.snoc .nil .subtyp_refl) aOut2_wraps aOut2_tm aPath_img
    (fun _ => ⟨trivial, trivial⟩)

/-- **The final typing of `f : ⊤`**: the variable rule under `subtyp_top`, under the weakened
inner wrapper, and under the weakened outer wrapper. -/
theorem aOut3_form :
    aOut3 = .ty_sub (.ty_sub (.ty_sub (.ty_var rfl) .subtyp_top) .subtyp_refl) .subtyp_refl :=
  rfl

/-- `dclTy` of the final typing. -/
theorem aOut3_dcl : dclTy aOut3 := (tmOK_path aOut3).mp aOut3_tm

/-! ## The pinned steps and the trace -/

/-- The pinned step: the allocation of `h` inside the initializer, with the weakening
renaming. -/
theorem a_step1 :
    PDot.Source.Red ⟨_, γP2, progA⟩ ⟨_, γA3, .lett (.app hA fA) (.path (.var .here))⟩
      Rename.succ :=
  let_alloc_step γP2 idLam hfA (.path (.var .here))

/-- The lookup of `h`. -/
theorem hA_lookups : Lookups γA3 (.defp hA) (.defv idLam) := Lookups.single .lookup_var

/-- The pinned step `let z = h f in z ⟼ let z = f in z`. -/
theorem a_step2 :
    PDot.Source.Red ⟨_, γA3, .lett (.app hA fA) (.path (.var .here))⟩
      ⟨_, γA3, .lett (.path fA) (.path (.var .here))⟩ Rename.id :=
  red_let_tgt_id (.red_app hA_lookups)

/-- The pinned step `let z = f in z ⟼ f`. -/
theorem a_step3 :
    PDot.Source.Red ⟨_, γA3, .lett (.path fA) (.path (.var .here))⟩ ⟨_, γA3, .path fA⟩
      Rename.id :=
  .red_let_path

/-- **Any step of the program** is the allocation, with the weakening renaming, the certified
store and the certified output. -/
theorem a_red1 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γP2, progA⟩ c' ρ) :
    c' = ⟨_, γA3, .lett (.app hA fA) (.path (.var .here))⟩
      ∧ HEq ρ (Rename.succ : Rename ((([] : Sig),x),x) (((([] : Sig),x),x),x))
      ∧ fnOK stA3 ∧ tmOK aOut :=
  ⟨(let_alloc_det hr).1, (let_alloc_det hr).2, aOut_certs.1, aOut_certs.2⟩

/-- **Any step of `let z = h f in z`** is to `let z = f in z` with the identity renaming, with
the certified output of GDOT-53 at `aOut`. -/
theorem a_red2 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γA3, .lett (.app hA fA) (.path (.var .here))⟩ c' ρ) :
    c' = ⟨_, γA3, .lett (.path fA) (.path (.var .here))⟩
      ∧ HEq ρ (Rename.id : Rename (((([] : Sig),x),x),x) _) ∧ tmOK aOut2 :=
  red_let_parts stA3 aOut_certs.1 aCont hA_declared zc3 (.snoc .nil .subtyp_refl)
    ((congrArg tmOK aOut_wraps).mp aOut_certs.2) (fun _ => ⟨trivial, trivial⟩) hr

/-- **Any step of `let z = f in z`** is to `f`, with the certified output of GDOT-52 at
`aOut2`. -/
theorem a_red3 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γA3, .lett (.path fA) (.path (.var .here))⟩ c' ρ) :
    c' = ⟨_, γA3, .path fA⟩ ∧ tmOK aOut3 :=
  red_let_path_wrap aPath zc3 (.snoc .nil .subtyp_refl)
    ((congrArg tmOK aOut2_wraps).mp aOut2_tm) aPath_img (fun _ => ⟨trivial, trivial⟩) hr

/-- **The three steps.** -/
theorem a_trace : PDot.Source.Reds ⟨_, γP2, progA⟩ ⟨_, γA3, .path fA⟩ :=
  .step ⟨_, a_step1⟩ (.step ⟨_, a_step2⟩ (.step ⟨_, a_step3⟩ .refl))

end LetAlloc

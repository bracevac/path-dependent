import LetDecomp.Families

/-!
# The chain of GDOT-55, from computed decompositions (GDOT-56, new)

```text
let y = (let z = (let h = λ(v : ⊤). v in h f) in z) in y        cIn
  ⟼  let y = (let z = h f in z) in y          the store extended by h
  ⟼  let y = (let z = f in z) in y
  ⟼  let y = f in y
  ⟼  f
```

**The computed decompositions** of the typings of GDOT-55, each by `rfl`.

* `split_cIn`: two frames `fs2` around the accepted `aInner`, the `let` of a function value
  under its wrapper.  The policy on the term: `focus_progC`, `depth_progC`.
* `split_cOut1`: two frames `fs3` around the accepted `aCont`, the call `h f` with its
  comparisons.
* `split_cOut2`: one frame `fs1` around the wrapped `let` of a path, with the path premise
  `aPath`, the continuation premise `zc3` and one wrapper.  The first frame of the preceding
  step is now the base, and its wrapper is a base wrapper.
* `split_cOut3`: the empty stack around the wrapped `let` of a path with the path premise
  `aOut3`.
* `split_cOut4`: the final typing of a path stops at the empty stack.

The wrappers and the continuation premises are the actual ones: the equations are between the
computed stack and the stacks `fs2`, `fs3`, `fs1` of GDOT-55, which are not inputs here.

**The chain through the interfaces of `LetDecomp/Families.lean`**, starting from `cIn` and its
certificate `cIn_tm`.  The base forms are witnessed by `rfl`.

* `sOut1`: the accepted extension at the computed base of `cIn`, in its computed frames
  weakened once.  `sOut1_certs`: `fnOK stA3 ∧ tmOK sOut1`, by `split_alloc_certified`.
  `sOut1_eq : sOut1 = cOut1`, by `rfl`.
* **The input of each later step is the output of the step before, under its name of
  GDOT-55**: the two are equal by the equation just proved (`sOut1_eq`, `sOut2_eq`,
  `sOut3_eq`).  Its certificate is the one computed at the step before, moved along that
  equation (`sIn2_tm`, `sIn3_tm`, `sIn4_tm`); the certificates `cOut1_certs`, `cOut2_tm`,
  `cOut3_tm` of GDOT-55 are not used.  The stacks `fs2`, `fs3`, `fs1` and the plug equations
  of GDOT-55 are not inputs: each stack is `(split _).frames`.  `split_sOut1`, `split_sOut2`,
  `split_sOut3`: the decompositions of the computed outputs themselves.
* `sOut2`: the output of GDOT-50 at the computed base of the output of step 1, in its computed
  frames.  `sOut2_tm`, by `split_parts_tm` from both certificates of step 1.  `sOut2_eq`.
* `sPath_img`: the image row for the returned path typing, by `split_path_img`, from the
  certificate of the output of step 2 and the plain bound type.  `sOut3`, `sOut3_tm` by
  `split_path_tm`; `sOut3_eq`.
* `sPath2_img`, from the certificate of the output of step 3.  `sOut4`, `sOut4_tm`,
  `sOut4_eq`.
* `sOut4_form`: the final typing of `f : ⊤`: the variable rule under `subtyp_top` and three
  comparisons by reflexivity.  `sOut4_dcl`.

**Where the final comparisons come from.**  `subtyp_top` is the comparison of the *argument*
typing in the accepted `aCont0`: `f : ⊤` there is the variable rule under `subtyp_top`
(`aCont0_form`).  The body of `h`, `aInit`, is the variable rule alone (`aInit_form`).  The
three reflexivities are the weakened wrappers of the three `let`s.  The intermediate `aCont`
also has a reflexivity on the function variable, from the narrowing at the allocation
(`aCont_form`, accepted); the output of the call does not contain the function typing, so that
comparison is not in the later derivations.  The number of comparisons is not an invariant of
the chain, and none is claimed.

**The pinned steps from the original terms**, through the computed decompositions:
`s_step1` (the weakening renaming), `s_step2`, `s_step3`, `s_step4`; for any step `s_red1` to
`s_red4`, with target, renaming and certificates; the trace `s_trace`.
-/

namespace LetDecomp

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

/-! ## The computed decompositions -/

/-- The policy on the term of the input: it stops at the `let` of the function value. -/
theorem focus_progC : focus progC = innerA := rfl

/-- Two initializer nodes are peeled. -/
theorem depth_progC : depth progC = 2 := rfl

/-- **The input**: two frames around the accepted `aInner`. -/
theorem split_cIn : split cIn = ⟨.top, innerA, aInner, fs2, rfl⟩ := rfl

/-- **After the allocation**: two frames around the accepted `aCont`. -/
theorem split_cOut1 : split cOut1 = ⟨.top, .app hA fA, aCont, fs3, rfl⟩ := rfl

/-- **After the call**: one frame around the wrapped `let` of a path. -/
theorem split_cOut2 :
    split cOut2
      = ⟨.top, .lett (.path fA) zT, wR3.app (.ty_let (T := .top) (U := .top) aPath zc3), fs1,
          rfl⟩ := rfl

/-- **After the first path binding**: the empty stack around the wrapped `let` of a path. -/
theorem split_cOut3 :
    split cOut3
      = ⟨.top, prog3, wR3.app (.ty_let (T := .top) (U := .top) aOut3 zc3), .nil, rfl⟩ := rfl

/-- It is the stop at the whole typing. -/
theorem split_cOut3_stop : split cOut3 = .stop cOut3 := rfl

/-- **The final typing of the path stops at the empty stack.** -/
theorem split_cOut4 : split cOut4 = .stop cOut4 := rfl

/-- The numbers of computed frames: two, two, one, none, none. -/
theorem split_chain_depths :
    (split cIn).frames.depth = 2 ∧ (split cOut1).frames.depth = 2
      ∧ (split cOut2).frames.depth = 1 ∧ (split cOut3).frames.depth = 0
      ∧ (split cOut4).frames.depth = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Step 1: the allocation, at the computed decomposition of `cIn` -/

/-- **The output of step 1**: the accepted extension at the computed base, in the computed
frames weakened once. -/
def sOut1 : GTy GA3 ΔA3 prog1 .top :=
  allocPlug (letVal stP2 ((split cIn).baseAt (b := innerA) rfl)) (split cIn).frames

/-- **The store and the output are certified**, from the certificate of the input. -/
theorem sOut1_certs : fnOK stA3 ∧ tmOK sOut1 :=
  split_alloc_certified stP2_fn cIn cIn_tm (rfl : (split cIn).base = innerA) aInit aCont0
    (.snoc .nil .subtyp_refl) rfl (fun h => False.elim h)

/-- **It is the output of GDOT-55.** -/
theorem sOut1_eq : sOut1 = cOut1 := rfl

/-- **The decomposition of the output of step 1**: two frames around the accepted `aCont`. -/
theorem split_sOut1 : split sOut1 = ⟨.top, .app hA fA, aCont, fs3, rfl⟩ :=
  (congrArg split sOut1_eq).trans split_cOut1

/-! ## Step 2: the call, at the computed decomposition of the output of step 1 -/

/-- **The certificate of the input of step 2**: that of the output of step 1, along
`sOut1_eq`. -/
theorem sIn2_tm : tmOK cOut1 := (congrArg tmOK sOut1_eq).mp sOut1_certs.2

/-- **The output of step 2**: the output of GDOT-50 at the computed base, in the computed
frames. -/
def sOut2 : GTy GA3 ΔA3 prog2 .top :=
  (split cOut1).frames.plug
    (declPartsOut stA3 ((split cOut1).baseAt (b := .app hA fA) rfl) hA_declared)

/-- **It is certified**, from the two certificates of step 1. -/
theorem sOut2_tm : tmOK sOut2 :=
  split_parts_tm sOut1_certs.1 cOut1 sIn2_tm (rfl : (split cOut1).base = .app hA fA)
    hA_declared (fun _ => ⟨trivial, trivial⟩)

/-- **It is the output of GDOT-55.** -/
theorem sOut2_eq : sOut2 = cOut2 := rfl

/-- **The decomposition of the output of step 2**: one frame around the wrapped `let` of a
path. -/
theorem split_sOut2 :
    split sOut2
      = ⟨.top, .lett (.path fA) zT, wR3.app (.ty_let (T := .top) (U := .top) aPath zc3), fs1,
          rfl⟩ :=
  (congrArg split sOut2_eq).trans split_cOut2

/-! ## Step 3: the path binding, at the computed decomposition of the output of step 2 -/

/-- **The certificate of the input of step 3**: that of the output of step 2, along
`sOut2_eq`. -/
theorem sIn3_tm : tmOK cOut2 := (congrArg tmOK sOut2_eq).mp sOut2_tm

/-- **The row of the bound type for the returned path typing**, from the certificate of the
output of step 2 and the plain bound type. -/
theorem sPath_img : imgOK (.top : Ty (((([] : Sig),x),x),x)) aPath :=
  split_path_img cOut2 sIn3_tm (rfl : (split cOut2).base = .lett (.path fA) zT) aPath zc3 wR3
    rfl rfl

/-- **The output of step 3**: the output of GDOT-52 at the computed base, in the computed
frames. -/
def sOut3 : GTy GA3 ΔA3 prog3 .top :=
  (split cOut2).frames.plug (letPathWrapOut aPath zc3 wR3)

/-- **It is certified**, from the certificate of the output of step 2 and the image row. -/
theorem sOut3_tm : tmOK sOut3 :=
  split_path_tm cOut2 sIn3_tm (rfl : (split cOut2).base = .lett (.path fA) zT) aPath zc3 wR3
    rfl sPath_img (fun _ => ⟨trivial, trivial⟩)

/-- **It is the output of GDOT-55.** -/
theorem sOut3_eq : sOut3 = cOut3 := rfl

/-- **The decomposition of the output of step 3**: the empty stack around the wrapped `let` of
a path. -/
theorem split_sOut3 :
    split sOut3
      = ⟨.top, prog3, wR3.app (.ty_let (T := .top) (U := .top) aOut3 zc3), .nil, rfl⟩ :=
  (congrArg split sOut3_eq).trans split_cOut3

/-! ## Step 4: the path binding, at the computed decomposition of the output of step 3 -/

/-- **The certificate of the input of step 4**: that of the output of step 3, along
`sOut3_eq`. -/
theorem sIn4_tm : tmOK cOut3 := (congrArg tmOK sOut3_eq).mp sOut3_tm

/-- **The row of the bound type for the returned path typing**, from the certificate of the
output of step 3. -/
theorem sPath2_img : imgOK (.top : Ty (((([] : Sig),x),x),x)) aOut3 :=
  split_path_img cOut3 sIn4_tm (rfl : (split cOut3).base = .lett (.path fA) zT) aOut3 zc3 wR3
    rfl rfl

/-- **The output of step 4**: at the empty computed stack. -/
def sOut4 : GTy GA3 ΔA3 (.path fA) .top :=
  (split cOut3).frames.plug (letPathWrapOut aOut3 zc3 wR3)

/-- **It is certified**, from the certificate of the output of step 3 and the image row. -/
theorem sOut4_tm : tmOK sOut4 :=
  split_path_tm cOut3 sIn4_tm (rfl : (split cOut3).base = .lett (.path fA) zT) aOut3 zc3 wR3
    rfl sPath2_img (fun _ => ⟨trivial, trivial⟩)

/-- **It is the output of GDOT-55.** -/
theorem sOut4_eq : sOut4 = cOut4 := rfl

/-- **The final typing of `f : ⊤`.** -/
theorem sOut4_form :
    sOut4
      = .ty_sub
          (.ty_sub (.ty_sub (.ty_sub (.ty_var rfl) .subtyp_top) .subtyp_refl) .subtyp_refl)
          .subtyp_refl := rfl

/-- `dclTy` of the final typing. -/
theorem sOut4_dcl : dclTy sOut4 := (tmOK_path sOut4).mp sOut4_tm

/-- The final typing stops at the empty stack. -/
theorem split_sOut4 : split sOut4 = .stop sOut4 := split_path sOut4

/-! ## Where the final comparisons come from -/

/-- The body of `h` is the variable rule alone. -/
theorem aInit_form : aInit = .ty_var rfl := rfl

/-- **The argument typing of the inner call carries `subtyp_top`.** -/
theorem aCont0_form :
    aCont0
      = .ty_all_elim (S := .top) (T := .top) (.ty_var rfl) (.ty_sub (.ty_var rfl) .subtyp_top) :=
  rfl

/-! ## The pinned steps, through the computed decompositions -/

/-- The pinned step from the term of `cIn`: the allocation, with the weakening renaming. -/
theorem s_step1 : PDot.Source.Red ⟨_, γP2, progC⟩ ⟨_, γA3, prog1⟩ Rename.succ :=
  split_alloc_step cIn (rfl : (split cIn).base = innerA)
    (letVal stP2 ((split cIn).baseAt (b := innerA) rfl))

/-- The pinned step from the term of the output of step 1: the call. -/
theorem s_step2 : PDot.Source.Red ⟨_, γA3, prog1⟩ ⟨_, γA3, prog2⟩ Rename.id :=
  split_app_step stA3 cOut1 (rfl : (split cOut1).base = .app hA fA) hA_declared

/-- The pinned step from the term of the output of step 2: the path binding under one
frame. -/
theorem s_step3 : PDot.Source.Red ⟨_, γA3, prog2⟩ ⟨_, γA3, prog3⟩ Rename.id :=
  split_path_step cOut2 (rfl : (split cOut2).base = .lett (.path fA) zT) γA3

/-- The pinned step from the term of the output of step 3: the last path binding. -/
theorem s_step4 : PDot.Source.Red ⟨_, γA3, prog3⟩ ⟨_, γA3, .path fA⟩ Rename.id :=
  split_path_step cOut3 (rfl : (split cOut3).base = .lett (.path fA) zT) γA3

/-- **Any step of the program**: the allocation, the weakening renaming, the certified store
and the certified output. -/
theorem s_red1 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γP2, progC⟩ c' ρ) :
    c' = ⟨_, γA3, prog1⟩
      ∧ HEq ρ (Rename.succ : Rename ((([] : Sig),x),x) (((([] : Sig),x),x),x))
      ∧ fnOK stA3 ∧ tmOK sOut1 :=
  red_split_alloc stP2_fn cIn cIn_tm (rfl : (split cIn).base = innerA) aInit aCont0
    (.snoc .nil .subtyp_refl) rfl (fun h => False.elim h) hr

/-- **Any step of `prog1`**: the call, the identity renaming and the certified output. -/
theorem s_red2 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γA3, prog1⟩ c' ρ) :
    c' = ⟨_, γA3, prog2⟩ ∧ HEq ρ (Rename.id : Rename (((([] : Sig),x),x),x) _)
      ∧ tmOK sOut2 :=
  red_split_parts stA3 sOut1_certs.1 cOut1 sIn2_tm
    (rfl : (split cOut1).base = .app hA fA) hA_declared (fun _ => ⟨trivial, trivial⟩) hr

/-- **Any step of `prog2`**: the path binding under one frame. -/
theorem s_red3 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γA3, prog2⟩ c' ρ) :
    c' = ⟨_, γA3, prog3⟩ ∧ HEq ρ (Rename.id : Rename (((([] : Sig),x),x),x) _)
      ∧ tmOK sOut3 :=
  red_split_path cOut2 sIn3_tm (rfl : (split cOut2).base = .lett (.path fA) zT) aPath zc3 wR3
    rfl sPath_img (fun _ => ⟨trivial, trivial⟩) hr

/-- **Any step of `prog3`**: the last path binding. -/
theorem s_red4 {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γA3, prog3⟩ c' ρ) :
    c' = ⟨_, γA3, .path fA⟩ ∧ HEq ρ (Rename.id : Rename (((([] : Sig),x),x),x) _)
      ∧ tmOK sOut4 :=
  red_split_path cOut3 sIn4_tm (rfl : (split cOut3).base = .lett (.path fA) zT) aOut3 zc3 wR3
    rfl sPath2_img (fun _ => ⟨trivial, trivial⟩) hr

/-- **The four steps.** -/
theorem s_trace : PDot.Source.Reds ⟨_, γP2, progC⟩ ⟨_, γA3, .path fA⟩ :=
  .step ⟨_, s_step1⟩ (.step ⟨_, s_step2⟩ (.step ⟨_, s_step3⟩ (.step ⟨_, s_step4⟩ .refl)))

end LetDecomp

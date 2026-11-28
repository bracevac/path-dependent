import CallDecomp.Next

/-!
# The call-output equations on the examples (GDOT-62, new)

Every decomposition of an output below is an instance of `split_declPartsOut`,
`split_cmpWrapOut` and of the statements of GDOT-60; no split of an output is computed here by
evaluation.

**Step 2 of the chain of GDOT-55**, the declared-type case.  The stored body of `h` is the path
`v`: stopped.

* `aPath_split`, `aPath_stop`: the accepted output `aPath` is `declSplit` at the stored body
  and the parts of the call typing `aCont` that step 1 returned; it is the stop at the whole
  output.  `out2_term`: the split of the returned typing, at the certificates `in2_fn`,
  `in2_tm` of the record of step 1.

**`f f`**, the comparison case.  `ffOut_split`, `ffOut_stop`, `outFF_term`: the accepted
`ffOut` is `cmpSplit` at the stored body of `f`; the stop at the whole output, which has the
comparison of the narrowing and the result comparison.

**One call, two outputs.**  `ovD_split`, `ovC_split`, `ov_stops`: the two accepted outputs of
`ovCall`, each from the same stored body of `i`.  `ov_splits_ne`: the two computed
decompositions are different, by the accepted `ov_outs_ne`.  No priority and no
identification.

**A stored body with two frames.**

```text
g = λ(v : ⊤). let y₂ = (let y₁ = h v in v) in v          the store stK = stA3, g
g f  ⟼  let y₂ = (let y₁ = h f in f) in f                 kOutD (declared type),  kOutC (comparison)
```

* `stK`, `stK_fn`, `gK_declared`: the typed store, the store typing of the chain with the body
  typing `kCont` of GDOT-61 at `g`; its entries are certified.
* `kTmW`, `kTmW_form`, `kStored`: the body term and **the body typing that the accepted
  `fnBody` extracts from the store**.  `kStored_eq`: it is `kCont` along the accepted
  weakening below the parameter past `g`, which is the accepted substitution at those data.
  `kStored_split`: its computed decomposition, by `split_sb` and `kCont_split`.
  `kInitW`, `kBodyW`: the stored call typing `h v` and the stored continuation premise of each
  frame.  The parameter `v` is the argument of the call and occurs below both binders; the
  inner frame has the wrapper `subtyp_refl`.
* **The declared-type call** `kCallD`, under the ambient comparison `wK`.  `kOutD`,
  `kOutD_split`, `kOutD_form`: the base is `gsubst_tm kArg kInitW`; the two frames are mapped
  in their order with `kBodyD`; the inner wrapper is kept; **`wK` is on the outermost frame**.
  `kOutD_plug`: reconstruction.
* **The comparison call** `kCallC`, with reflexive domain and result comparisons.  `kOutC`,
  `kOutC_split`, `kOutC_form`: the base is `gsubst_tm kArg (gnarrow subtyp_refl kInitW)`, the
  stored call typing **narrowed and then substituted**; the frames are narrowed and then
  substituted (`kBodyN`, `kBodyC`); **the outermost frame has the result comparison and then
  `wK`**.  `kOutC_plug`.
* `hsK`, `kNarrow_here`: the narrowing family at the parameter is the variable rule **under the
  weakened domain comparison**; it is not erased although the comparison is reflexive.
* `outerLen`, `kOuts_ne`: the two outputs of the same stored body are different derivations.
* `kCallD_tm`, `rdyKD`, `kStep`, `outKD`, `outKD_under`, `kNextD`; `kCallC_tm`, `rdyKC`,
  `outKC`, `outKC_under`, `kNextC`: the two witnesses, the two returned records at the same
  step, the splits of their typings, and the transports of witnesses to the located base
  typings.
* `hK_declared`, `kBaseD_base`, `kBaseC_base`, `nextKD`, `nextKC`: **here the located
  witnesses exist**: the call `h f` at the declared type of `h`.  This is a fact about this
  body; nothing is said of bodies in general.
-/

namespace CallDecomp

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

/-! ## Step 2 of the chain: the declared-type case -/

/-- **The output of step 2, from the stored body of `h`.** -/
theorem aPath_split :
    split aPath
      = declSplit stA3 hA_declared (appParts aCont).arg (appParts aCont).wraps :=
  split_declPartsOut stA3 aCont hA_declared

/-- The stored body of `h` is a path: the whole output is the base. -/
theorem aPath_stop :
    declSplit stA3 hA_declared (appParts aCont).arg (appParts aCont).wraps = .stop aPath :=
  declSplit_stopped stA3 hA_declared trivial (appParts aCont).arg (appParts aCont).wraps

/-- **The returned typing of step 2**, by the statement for a body that is not followed, at
the certificates that step 1 returned. -/
theorem out2_term : HEq (split out2.typing) (termSplit aPath fs3.view) :=
  stepOut_decl_term (d := cOut1) (hd := in2_tm) in2_fn
    (rfl : (split cOut1).base = .app hA fA) hA_declared (fun _ => ⟨trivial, trivial⟩)
    (fun h => h) s_step2

/-! ## `f f`: the comparison case -/

/-- **The accepted output `ffOut`, from the stored body of `f`.** -/
theorem ffOut_split :
    split ffOut
      = cmpSplit stP2 (x := .here) (S₁ := .top) (T₁ := .top) ff_declared .subtyp_top
          .subtyp_refl ffArg .nil :=
  split_cmpWrapOut stP2 (x := .here) (S₁ := .top) (T₁ := .top) ff_declared .subtyp_top
    .subtyp_refl ffArg .nil

/-- The stored body is a path: the whole output is the base, with the comparison of the
narrowing and the result comparison in it. -/
theorem ffOut_stop :
    cmpSplit stP2 (x := .here) (S₁ := .top) (T₁ := .top) ff_declared .subtyp_top .subtyp_refl
        ffArg .nil
      = .stop ffOut :=
  cmpSplit_stopped stP2 (x := .here) (S₁ := .top) (T₁ := .top) ff_declared trivial
    .subtyp_top .subtyp_refl ffArg .nil

/-- **The returned typing**, by the statement for a body that is not followed. -/
theorem outFF_term :
    HEq (split outFF.typing)
      (termSplit ffOut (Frames.nil : Frames GP2 ΔP2 (.top : Ty ((([] : Sig),x),x)) .top).view) :=
  stepOut_cmp_term (d := ffCall) (hd := ffCall_tm) stP2_fn
    (rfl : (split ffCall).base = .app f2 f2) ff_declared (.ty_var ff_declared) .subtyp_top
    .subtyp_refl ffArg .nil rfl rfl trivial (fun _ => trivial) (fun _ => trivial) (fun h => h)
    ff_step

/-! ## One call, two outputs -/

/-- **The declared-type output of `ovCall`, from the stored body of `i`.** -/
theorem ovD_split :
    split (declPartsOut stI ovCall i_declared)
      = declSplit stI i_declared (appParts ovCall).arg (appParts ovCall).wraps :=
  split_declPartsOut stI ovCall i_declared

/-- **The comparison output of the same call, from the same stored body.** -/
theorem ovC_split :
    split (cmpWrapOut stI i_declared .subtyp_refl .subtyp_refl iArg .nil)
      = cmpSplit stI i_declared .subtyp_refl .subtyp_refl iArg .nil :=
  split_cmpWrapOut stI i_declared .subtyp_refl .subtyp_refl iArg .nil

/-- Both are stops at their own output. -/
theorem ov_stops :
    declSplit stI i_declared (appParts ovCall).arg (appParts ovCall).wraps
        = .stop (declPartsOut stI ovCall i_declared)
      ∧ cmpSplit stI i_declared .subtyp_refl .subtyp_refl iArg .nil
        = .stop (cmpWrapOut stI i_declared .subtyp_refl .subtyp_refl iArg .nil) :=
  ⟨declSplit_stopped stI i_declared trivial (appParts ovCall).arg (appParts ovCall).wraps,
    cmpSplit_stopped stI i_declared trivial .subtyp_refl .subtyp_refl iArg .nil⟩

/-- **The two computed decompositions are different**: the accepted `ov_outs_ne`. -/
theorem ov_splits_ne :
    split (declPartsOut stI ovCall i_declared)
      ≠ split (cmpWrapOut stI i_declared .subtyp_refl .subtyp_refl iArg .nil) :=
  fun h =>
    ov_outs_ne
      ((split_plug (declPartsOut stI ovCall i_declared)).symm.trans
        ((congrArg Split.plug h).trans
          (split_plug (cmpWrapOut stI i_declared .subtyp_refl .subtyp_refl iArg .nil))))

/-! ## A stored body with two frames -/

/-- The store of the chain with one more function, `g = λ(v : ⊤). let y₂ = (let y₁ = h v in v)
in v`. -/
abbrev γK : Store ((((([] : Sig),x),x),x),x) := γA3.cons (.lam .top kTm)

abbrev GK : Ctx ((((([] : Sig),x),x),x),x) := GA3.cons TopFun

abbrev ΔK : SCl ((((([] : Sig),x),x),x),x) := ΔA3.lift

/-- **The typed store**: the store typing of the chain, with the body typing `kCont` of
GDOT-61 at the new function. -/
def stK : GStoreTy γK GK ΔK := .lam stA3 kCont

/-- Its function entries are certified, with the certificates that the chain returned and that
of `kCont`. -/
theorem stK_fn : fnOK stK := ⟨in2_fn, kCont_tm⟩

/-- The declared type of `g`. -/
theorem gK_declared : GK.lookup .here = .all .top .top := rfl

/-- The body term that the store holds for `g`, under its parameter. -/
abbrev kTmW : Tm (((((([] : Sig),x),x),x),x),x) := (fnBody stK .here gK_declared).body

/-- It is the body of `g` with `h` below the new variable. -/
theorem kTmW_form :
    kTmW
      = .lett
          (.lett (.app (.var (.there (.there .here))) (.var .here))
            (.path (.var (.there .here))))
          (.path (.var (.there .here))) := rfl

/-- **The body typing that the store holds for `g`.** -/
def kStored : GTy (GK.cons .top) ΔK.lift kTmW .top := (fnBody stK .here gK_declared).ty

/-- It is `kCont` along the accepted weakening below the parameter, past `g`: the accepted
substitution at those data. -/
theorem kStored_eq :
    kStored
      = sb_gty kCont wkS.lift ((gctx_wk GA3 TopFun ΔK).cons .top)
          (clSub_wk ΔA3 (fun _ _ => none)).lift := rfl

/-- **Its computed decomposition**: the decomposition of `kCont`, along that substitution. -/
theorem kStored_split :
    split kStored
      = ((Split.stop kInit).under kFs).sb wkS.lift ((gctx_wk GA3 TopFun ΔK).cons .top)
          (clSub_wk ΔA3 (fun _ _ => none)).lift :=
  (split_sb kCont wkS.lift ((gctx_wk GA3 TopFun ΔK).cons .top)
      (clSub_wk ΔA3 (fun _ _ => none)).lift).trans
    (congrArg
      (fun r => r.sb wkS.lift ((gctx_wk GA3 TopFun ΔK).cons .top)
        (clSub_wk ΔA3 (fun _ _ => none)).lift)
      kCont_split)

/-- The stored body is a `let` with a followed initializer. -/
theorem kStored_not_stopped : ¬ Stopped (fnBody stK .here gK_declared).body :=
  fun h => h trivial

/-- **The stored call typing** `h v`. -/
def kInitW : GTy (GK.cons .top) ΔK.lift (kApp.subst wkS.lift) .top :=
  sb_gty kInit wkS.lift ((gctx_wk GA3 TopFun ΔK).cons .top) (clSub_wk ΔA3 (fun _ _ => none)).lift

/-- **The stored continuation premise of each frame**: `v` below the binder of the frame. -/
def kBodyW :
    GTy ((GK.cons .top).cons .top) ΔK.lift.lift (zB.subst wkS.lift.lift) Ty.top.weaken :=
  sbCont (V := .top) kBody wkS.lift ((gctx_wk GA3 TopFun ΔK).cons .top)
    (clSub_wk ΔA3 (fun _ _ => none)).lift

abbrev gK : Path ((((([] : Sig),x),x),x),x) := .var .here

abbrev fK : Path ((((([] : Sig),x),x),x),x) := .var (.there (.there .here))

/-- The argument typing: `f` at `⊤`, by `subtyp_top`. -/
def kArg : GTy GK ΔK (.path fK) .top := .ty_sub (.ty_var rfl) .subtyp_top

/-- The comparison around each call. -/
abbrev wK : Wraps GK ΔK (.top : Ty ((((([] : Sig),x),x),x),x)) .top := .snoc .nil .subtyp_refl

/-! ### The declared-type call -/

/-- **`g f` at the declared type of `g`**, under `subtyp_refl`. -/
def kCallD : GTy GK ΔK (.app gK fK) .top :=
  .ty_sub (.ty_all_elim (S := .top) (T := .top) (.ty_var gK_declared) kArg) .subtyp_refl

/-- **Its output.** -/
def kOutD : GTy GK ΔK (kTmW.substPath fK) .top := declPartsOut stK kCallD gK_declared

/-- **Its computed decomposition, from the stored body.** -/
theorem kOutD_split : split kOutD = declSplit stK gK_declared kArg wK :=
  split_declPartsOut stK kCallD gK_declared

/-- The mapped continuation premise of a frame: the argument substituted below the remaining
binder. -/
def kBodyD :
    GTy (GK.cons .top) ΔK.lift ((zB.subst wkS.lift.lift).subst (PathSubst.one fK).lift)
      Ty.top.weaken :=
  sbCont (V := .top) kBodyW (PathSubst.one fK) (GCtxSub.one_cons kArg) (ClSub.one ΔK fK)

/-- **The decomposition**: the substituted stored call typing as base; the two mapped frames
in their order; the wrapper of the inner frame kept; the comparison of the call on the
outermost frame. -/
theorem kOutD_form :
    declSplit stK gK_declared kArg wK
      = ⟨.top, (kApp.subst wkS.lift).substPath fK, gsubst_tm kArg kInitW,
          .snoc (.snoc (V := .top) .nil kBodyD (.snoc .nil .subtyp_refl)) (V := .top) kBodyD
            wK, rfl⟩ :=
  (congrArg
    (fun r : Split (GK.cons .top) ΔK.lift kTmW .top =>
      (r.sb (PathSubst.one fK) (GCtxSub.one_cons kArg) (ClSub.one ΔK fK)).subs wK)
    kStored_split).trans (by rfl)

/-- **Reconstruction.** -/
theorem kOutD_plug : (declSplit stK gK_declared kArg wK).plug = kOutD :=
  declSplit_plug stK gK_declared kArg wK

/-! ### The comparison call -/

/-- **`g f` through one comparison of function types**, both comparisons reflexive, under
`subtyp_refl`. -/
def kCallC : GTy GK ΔK (.app gK fK) .top :=
  .ty_sub
    (.ty_all_elim (S := .top) (T := .top)
      (.ty_sub (.ty_var gK_declared) (.subtyp_all .subtyp_refl .subtyp_refl)) kArg)
    .subtyp_refl

/-- **Its output**: the same stored body, narrowed, under the result comparison, with the
argument substituted. -/
def kOutC : GTy GK ΔK (kTmW.substPath fK) .top :=
  cmpWrapOut stK gK_declared .subtyp_refl .subtyp_refl kArg wK

/-- **Its computed decomposition, from the stored body.** -/
theorem kOutC_split :
    split kOutC = cmpSplit stK gK_declared .subtyp_refl .subtyp_refl kArg wK :=
  split_cmpWrapOut stK gK_declared .subtyp_refl .subtyp_refl kArg wK

/-- The comparison of the narrowing: the domain comparison, weakened. -/
abbrev hsK : GSub (GK.cons .top) ΔK.lift (Ty.top.weaken : Ty (((((([] : Sig),x),x),x),x),x))
    Ty.top.weaken :=
  gweakenSub .top (fun _ _ => none) (.subtyp_refl : GSub GK ΔK .top .top)

/-- **The narrowing family at the parameter is the variable rule under that comparison**; it
is kept although the comparison is reflexive. -/
theorem kNarrow_here :
    gctx_narrow (S := .top) hsK .here = gretype (ty_id _).symm (.ty_sub (.ty_var rfl) hsK) :=
  gctx_narrow_here hsK

/-- The narrowed continuation premise of a frame. -/
def kBodyN :
    GTy ((GK.cons .top).cons .top) ΔK.lift.lift ((zB.subst wkS.lift.lift).subst idS.lift)
      Ty.top.weaken :=
  sbCont (V := .top) kBodyW idS (gctx_narrow (S := .top) hsK) (clSub_id ΔK.lift)

/-- The mapped continuation premise of a frame: narrowed, then the argument substituted. -/
def kBodyC :
    GTy (GK.cons .top) ΔK.lift
      (((zB.subst wkS.lift.lift).subst idS.lift).subst (PathSubst.one fK).lift)
      Ty.top.weaken :=
  sbCont (V := .top) kBodyN (PathSubst.one fK) (GCtxSub.one_cons kArg) (ClSub.one ΔK fK)

/-- **The decomposition**: the base is the stored call typing, narrowed and then substituted;
the two frames are narrowed and substituted, in their order; the inner wrapper is kept; **the
outermost frame has the result comparison and then the comparison of the call**. -/
theorem kOutC_form :
    cmpSplit stK gK_declared .subtyp_refl .subtyp_refl kArg wK
      = ⟨.top, (kApp.subst wkS.lift).substPath fK,
          gsubst_tm kArg (gnarrow (S := .top) .subtyp_refl kInitW),
          .snoc (.snoc (V := .top) .nil kBodyC (.snoc .nil .subtyp_refl)) (V := .top) kBodyC
            (.snoc wK .subtyp_refl), rfl⟩ :=
  (congrArg
    (fun r : Split (GK.cons .top) ΔK.lift kTmW .top =>
      (((r.narrow hsK).sub .subtyp_refl).sb (PathSubst.one fK) (GCtxSub.one_cons kArg)
        (ClSub.one ΔK fK)).subs wK)
    kStored_split).trans (by rfl)

/-- **Reconstruction.** -/
theorem kOutC_plug :
    (cmpSplit stK gK_declared .subtyp_refl .subtyp_refl kArg wK).plug = kOutC :=
  cmpSplit_plug stK gK_declared .subtyp_refl .subtyp_refl kArg wK

/-- The number of wrappers of the outermost frame; none for the empty stack. -/
def outerLen {s : Sig} {G : Ctx s} {Δ : SCl s} {T : Ty s} : {U : Ty s} → Frames G Δ T U → Nat
  | _, .nil => 0
  | _, .snoc _ _ w => w.length

/-- **The two outputs of the same stored body are different derivations**: their outermost
frames have one and two comparisons. -/
theorem kOuts_ne : kOutD ≠ kOutC := by
  intro h
  have h₁ : outerLen (split kOutD).frames = outerLen (split kOutC).frames :=
    congrArg (fun d => outerLen (split d).frames) h
  rw [kOutD_split, kOutD_form, kOutC_split, kOutC_form] at h₁
  cases h₁

/-! ### The two steps and their next witnesses -/

theorem kArg_img : imgOK (.top : Ty ((((([] : Sig),x),x),x),x)) kArg :=
  imgOK_of_plain kArg rfl ⟨trivial, trivial⟩

theorem kCallD_tm : tmOK kCallD := ⟨trivial, kArg_img⟩

/-- **The witness for the declared-type call.** -/
def rdyKD : Ready stK kCallD kCallD_tm :=
  .decl (rfl : (split kCallD).base = .app gK fK) gK_declared (fun _ => ⟨trivial, trivial⟩)

/-- The pinned step of the call. -/
theorem kStep :
    PDot.Source.Red ⟨_, γK, .app gK fK⟩ ⟨_, γK, kTmW.substPath fK⟩ Rename.id :=
  split_app_step stK kCallD (rfl : (split kCallD).base = .app gK fK) gK_declared

/-- **The returned record.** -/
def outKD :
    StepOut (Ty.top : Ty ((((([] : Sig),x),x),x),x)) ⟨_, γK, kTmW.substPath fK⟩
      (Rename.id : Rename ((((([] : Sig),x),x),x),x) ((((([] : Sig),x),x),x),x)) :=
  stepOut stK_fn rdyKD kStep

/-- **The split of the returned typing**: the decomposition from the stored body, under the
empty stack of the call. -/
theorem outKD_under :
    HEq (split outKD.typing)
      ((declSplit stK gK_declared kArg wK).under
        (Frames.nil : Frames GK ΔK (.top : Ty ((((([] : Sig),x),x),x),x)) .top)) :=
  stepOut_decl_under (d := kCallD) (hd := kCallD_tm) stK_fn
    (rfl : (split kCallD).base = .app gK fK) gK_declared (fun _ => ⟨trivial, trivial⟩) trivial
    kStep

/-- **A witness for the returned record is a witness for the substituted stored call typing,
and conversely.** -/
def kNextD :=
  nextDeclBody (d := kCallD) (hd := kCallD_tm) stK_fn
    (rfl : (split kCallD).base = .app gK fK) gK_declared (fun _ => ⟨trivial, trivial⟩)
    kStored_not_stopped kStep

theorem kCallC_tm : tmOK kCallC := ⟨⟨trivial, trivial⟩, kArg_img⟩

/-- **The witness for the comparison call.** -/
def rdyKC : Ready stK kCallC kCallC_tm :=
  .cmp (rfl : (split kCallC).base = .app gK fK) gK_declared (.ty_var gK_declared) .subtyp_refl
    .subtyp_refl kArg wK rfl rfl trivial (fun _ => trivial) (fun _ => ⟨trivial, trivial⟩)

/-- **The returned record of the comparison call**, at the same step. -/
def outKC :
    StepOut (Ty.top : Ty ((((([] : Sig),x),x),x),x)) ⟨_, γK, kTmW.substPath fK⟩
      (Rename.id : Rename ((((([] : Sig),x),x),x),x) ((((([] : Sig),x),x),x),x)) :=
  stepOut stK_fn rdyKC kStep

/-- **The split of its returned typing.** -/
theorem outKC_under :
    HEq (split outKC.typing)
      ((cmpSplit stK gK_declared .subtyp_refl .subtyp_refl kArg wK).under
        (Frames.nil : Frames GK ΔK (.top : Ty ((((([] : Sig),x),x),x),x)) .top)) :=
  stepOut_cmp_under (d := kCallC) (hd := kCallC_tm) stK_fn
    (rfl : (split kCallC).base = .app gK fK) gK_declared (.ty_var gK_declared) .subtyp_refl
    .subtyp_refl kArg wK rfl rfl trivial (fun _ => trivial) (fun _ => ⟨trivial, trivial⟩)
    trivial kStep

/-- **A witness for that record is a witness for the stored call typing, narrowed and then
substituted, and conversely.** -/
def kNextC :=
  nextCmpBody (d := kCallC) (hd := kCallC_tm) stK_fn
    (rfl : (split kCallC).base = .app gK fK) gK_declared (.ty_var gK_declared) .subtyp_refl
    .subtyp_refl kArg wK rfl rfl trivial (fun _ => trivial) (fun _ => ⟨trivial, trivial⟩)
    kStored_not_stopped kStep

/-! ### The located witnesses exist here -/

/-- `h`, in the store with `g`. -/
abbrev hK : Path ((((([] : Sig),x),x),x),x) := .var (.there .here)

theorem hK_declared : GK.lookup (.there .here) = .all .top .top := rfl

/-- The base term of the substituted stored call typing: the call `h f`. -/
theorem kBaseD_base : (split (gsubst_tm kArg kInitW)).base = Tm.app hK fK := rfl

/-- The same for the narrowed and substituted one. -/
theorem kBaseC_base :
    (split (gsubst_tm kArg (gnarrow (S := .top) .subtyp_refl kInitW))).base = Tm.app hK fK :=
  rfl

/-- **The witness for the returned record of the declared-type call**: the declared-type case
for the substituted stored call typing, through `kNextD`. -/
def nextKD : Next outKD :=
  kNextD.1 (.decl (x := .there .here) (p := fK) kBaseD_base hK_declared (fun _ => trivial))

/-- **The witness for the returned record of the comparison call**: the declared-type case for
the narrowed and substituted stored call typing, through `kNextC`. -/
def nextKC : Next outKC :=
  kNextC.1 (.decl (x := .there .here) (p := fK) kBaseC_base hK_declared (fun _ => trivial))

end CallDecomp

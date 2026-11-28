import AllocDecomp.Next

/-!
# The allocation equations on the examples (GDOT-63, new)

Every decomposition of an output below is a case of `split_initAlloc_cont` and of the
statements of GDOT-60; no split of an output is computed here by evaluation.

**Step 1 of the chain of GDOT-55.**

* `aRecord`: the accepted record at the base `aInner`: no comparison around the introduction
  rule, the continuation premise `aCont0`, the comparison `wA` around the `let`.  `aCompose`:
  the composite of the narrowing is the initial reflexivity; it is kept.
* `aCont_split`, `aCont_stop`: the returned continuation `aCont` is the stop at the whole
  continuation of the record: the call `h f`.
* `out1_under`: the split of the returned typing, under the two frames weakened once.
  `next1'`: the accepted witness `rdyA` for the call typing as a witness for the returned
  record, in the returned store, through `nextAllocFollow`.

**`oIn2`.**

* `pRecord`, `pBaseCont_narrow`, `pBaseCont_split`, `pBaseCont_stop`: the returned
  continuation `pBaseCont` is the accepted narrowing of the continuation premise `pCont` by the
  initial reflexivity; a path: the stop.
* `outO_term`, `outO_cond`: the returned typing has the accepted `termSplit` at `pBaseCont` and
  the view of the two weakened frames; a witness for the returned record has the conditions
  located there.
* `o_alloc`: five different facts, the last four accepted: the decomposition; `oOut2` is
  certified; the returned record has no witness; `soOut3` is not certified; `soAlt3` is.

**Two allocations without a witness.**  Neither is a case of `stepOut` here.

* `wSelI`, `selCompose`: the initializer of both has the comparison `cOutI`; the composite is
  `subtyp_trans subtyp_refl cOutI`.
* `selOut_split`, `selOut_stop`, `sel_alloc`: the computed output `selOut` is decomposed from
  the continuation premise `bCont`; `selLet` has no witness; `selOut` is not certified;
  `selAlt` is.
* `ctlOut_split`, `ctlOut_stop`, `ctl_alloc`: the same for `ctlLet`, whose computed output
  `ctlOut` is certified.

**An allocation whose continuation has two frames.**

```text
let g = λ(v : ⊤). v in (let y₂ = (let y₁ = g f in g) in g)        mIn, in the store of the chain
  ⟼  let y₂ = (let y₁ = g f in g) in g                            mOut, in the store with g
```

* `mLam`, `wvM`, `mInit`, `mBody1`, `mBody2`, `mFs`, `mCont`, `wM`, `mIn`: the body premise;
  **one comparison around the introduction rule**; the continuation premise, the call `g f`
  under two frames, whose inner frame has **the comparison `subtyp_refl`**; **one comparison
  around the `let`**.  The allocated variable `g` is the function of the call and occurs
  below both remaining binders.
* `mRecord`: the accepted record.  `mCompose`: the composite is
  `subtyp_trans subtyp_refl subtyp_refl`.  `hsM`, `mNarrow_here`: the narrowing family types
  `g` by the variable rule under that composite, weakened.
* `mCont_split` (GDOT-60), `mOut_split`, **`mOut_form`**: the base is the call typing narrowed
  by the composite; the two frames are narrowed in their order (`mBody1N`, `mBody2N`); the
  inner wrapper is kept; the weakened comparison of the `let` is on the outermost frame.
  `mOut_plug`: reconstruction.  `mOut_depth`.
* `mIn_tm`, `rdyM`, `mStep`, `outM`, `outM_under`, `mNext`: the witness for the allocation,
  the pinned step, the returned record, the split of its typing and the transport to the
  narrowed call typing in the extended store.
* `gM_declared`, `mBase_base`, `nextM`: **here the located witness exists**: the
  declared-type case for the call `g f` at the narrowed typing.  A fact about this input.
-/

namespace AllocDecomp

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

/-! ## Step 1 of the chain -/

/-- The comparisons around the `let` of the base `aInner`. -/
abbrev wA : Wraps GP2 ΔP2 (.top : Ty ((([] : Sig),x),x)) .top := .snoc .nil .subtyp_refl

/-- **The accepted record of step 1**: no comparison around the introduction rule, the
continuation premise `aCont0`, one comparison around the `let`. -/
theorem aRecord :
    letVal stP2 aInner
      = initAlloc stP2 aInit (.nil : Wraps GP2 ΔP2 TopFun TopFun) aCont0 wA :=
  letVal_init stP2 aInit (.nil : Wraps GP2 ΔP2 TopFun TopFun) aCont0 wA

/-- The composed comparison of the narrowing is the initial reflexivity. -/
theorem aCompose : compose (.nil : Wraps GP2 ΔP2 TopFun TopFun) = .subtyp_refl := rfl

/-- **The returned continuation `aCont`, from the continuation premise.** -/
theorem aCont_split :
    split aCont = allocSplit (.nil : Wraps GP2 ΔP2 TopFun TopFun) aCont0 wA :=
  split_initAlloc_cont stP2 aInit (.nil : Wraps GP2 ΔP2 TopFun TopFun) aCont0 wA

/-- The continuation is a call: the whole continuation of the record is the base. -/
theorem aCont_stop :
    allocSplit (.nil : Wraps GP2 ΔP2 TopFun TopFun) aCont0 wA = .stop aCont :=
  allocSplit_stopped (u := hfA) trivial (.nil : Wraps GP2 ΔP2 TopFun TopFun) aCont0 wA

/-- **The returned typing of step 1**: that decomposition, under the two frames weakened
once. -/
theorem out1_under :
    HEq (split out1.typing)
      ((allocSplit (.nil : Wraps GP2 ΔP2 TopFun TopFun) aCont0 wA).under fs3) :=
  stepOut_letFn_under (d := cIn) (hd := cIn_tm) stP2_fn (u₀ := hfA) trivial
    (rfl : (split cIn).base = innerA) rfl trivial (fun h => False.elim h) s_step1

/-- **The next witness of step 1**: the accepted witness `rdyA` for the call typing, in the
returned store, through the transport of this probe. -/
def next1' : Next out1 :=
  (nextAllocFollow (d := cIn) (hd := cIn_tm) stP2_fn (u₀ := hfA) trivial
    (rfl : (split cIn).base = innerA) rfl trivial (fun h => False.elim h) s_step1).1 rdyA

/-! ## The allocation under a frame with a comparison -/

/-- **The accepted record at `pLet`**: no comparison at all. -/
theorem pRecord :
    letVal stI pLet
      = initAlloc stI pInit (.nil : Wraps GI ΔI TopFun TopFun) pCont
          (.nil : Wraps GI ΔI TopFun TopFun) :=
  letVal_init stI pInit (.nil : Wraps GI ΔI TopFun TopFun) (u := .path fI4) (V := TopFun)
    pCont (.nil : Wraps GI ΔI TopFun TopFun)

/-- **The returned continuation is the accepted narrowing of the continuation premise by the
initial reflexivity.** -/
theorem pBaseCont_narrow :
    pBaseCont = gnarrow (compose (.nil : Wraps GI ΔI TopFun TopFun)) pCont := rfl

/-- **Its decomposition, from the continuation premise.** -/
theorem pBaseCont_split :
    split pBaseCont
      = allocSplit (.nil : Wraps GI ΔI TopFun TopFun) pCont
          (.nil : Wraps GI ΔI TopFun TopFun) :=
  split_initAlloc_cont stI pInit (.nil : Wraps GI ΔI TopFun TopFun) (u := .path fI4)
    (V := TopFun) pCont (.nil : Wraps GI ΔI TopFun TopFun)

/-- The continuation is a path: the stop at the narrowed premise. -/
theorem pBaseCont_stop :
    allocSplit (.nil : Wraps GI ΔI TopFun TopFun) pCont (.nil : Wraps GI ΔI TopFun TopFun)
      = .stop pBaseCont :=
  allocSplit_stopped (u := .path fI4) (V := TopFun) trivial
    (.nil : Wraps GI ΔI TopFun TopFun) pCont (.nil : Wraps GI ΔI TopFun TopFun)

/-- **The returned typing of the allocation at `oIn2`**: the continuation of the record under
the view of the two weakened frames. -/
theorem outO_term :
    HEq (split outO.typing)
      (termSplit pBaseCont (weakFrames TopFun (fun _ _ => none) oFs).view) :=
  stepOut_letFn_term (d := oIn2) (hd := oIn2_tm) stI_fn (u₀ := .path fI4) (fun h => h)
    (rfl : (split oIn2).base = innerI) rfl trivial (fun _ => trivial) so_step

/-- **Where a witness for the returned record reads its conditions**: at `pBaseCont` and the
view of the weakened frames. -/
theorem outO_cond :
    Next outO → pathCond pBaseCont (weakFrames TopFun (fun _ _ => none) oFs).view :=
  next_alloc_path (d := oIn2) (hd := oIn2_tm) stI_fn (q := fI4)
    (rfl : (split oIn2).base = innerI) rfl trivial (fun _ => trivial) so_step

/-- **Five different facts**: the returned continuation is the stop of its own decomposition;
the returned typing `oOut2` is certified; the returned record has no witness; the next
computed output is not certified; a typing of that reduct is certified. -/
theorem o_alloc :
    split pBaseCont = .stop pBaseCont ∧ tmOK oOut2 ∧ (Next outO → False) ∧ ¬ tmOK soOut3
      ∧ tmOK soAlt3 :=
  ⟨pBaseCont_split.trans pBaseCont_stop, inO3_tm, outO_no_next, soOut3_not_tm, soAlt3_tm⟩

/-! ## Two allocations without a witness -/

/-- The comparisons around the introduction rule of `selInit`: the one comparison `cOutI`. -/
abbrev wSelI : Wraps GI ΔI TopFun (.sel oI mA4) := .snoc .nil cOutI

/-- The composed comparison of the narrowing: the initial reflexivity, then `cOutI`. -/
theorem selCompose : compose wSelI = .subtyp_trans .subtyp_refl cOutI := rfl

/-- **The computed output `selOut`, from the continuation premise `bCont`.** -/
theorem selOut_split :
    split selOut = allocSplit wSelI bCont (.nil : Wraps GI ΔI (.sel oI mA4) (.sel oI mA4)) :=
  split_initAlloc_cont stI pInit wSelI bCont (.nil : Wraps GI ΔI (.sel oI mA4) (.sel oI mA4))

theorem selOut_stop :
    allocSplit wSelI bCont (.nil : Wraps GI ΔI (.sel oI mA4) (.sel oI mA4)) = .stop selOut :=
  allocSplit_stopped (u := (.path (.var .here) : Tm ((((([] : Sig),x),x),x),x)))
    (V := .sel oI mA4) trivial wSelI bCont (.nil : Wraps GI ΔI (.sel oI mA4) (.sel oI mA4))

/-- **Four different facts about `selLet`**: its computed output is decomposed; it has no
witness; that output is not certified; a typing of the same reduct is certified. -/
theorem sel_alloc :
    split selOut = .stop selOut ∧ (Ready stI selLet selLet_tm → False) ∧ ¬ tmOK selOut
      ∧ tmOK selAlt :=
  ⟨selOut_split.trans selOut_stop, selLet_not_ready, selOut_not_tm, selAlt_tm⟩

/-- **The computed output `ctlOut`, from the continuation premise `ctlCont`.** -/
theorem ctlOut_split :
    split ctlOut = allocSplit wSelI ctlCont (.nil : Wraps GI ΔI TopFun TopFun) :=
  split_initAlloc_cont stI pInit wSelI (u := .path fI4) (V := TopFun) ctlCont
    (.nil : Wraps GI ΔI TopFun TopFun)

theorem ctlOut_stop :
    allocSplit wSelI ctlCont (.nil : Wraps GI ΔI TopFun TopFun) = .stop ctlOut :=
  allocSplit_stopped (u := .path fI4) (V := TopFun) trivial wSelI ctlCont
    (.nil : Wraps GI ΔI TopFun TopFun)

/-- **Three different facts about `ctlLet`**: its computed output is decomposed; it has no
witness; that output is certified. -/
theorem ctl_alloc :
    split ctlOut = .stop ctlOut ∧ (Ready stI ctlLet ctlLet_tm → False) ∧ tmOK ctlOut :=
  ⟨ctlOut_split.trans ctlOut_stop, ctlLet_not_ready, ctlOut_tm⟩

/-! ## An allocation whose continuation has frames -/

/-- The body premise of the new function `λ(v : ⊤). v`. -/
def mLam : GTy (GA3.cons .top) ΔA3.lift (.path (.var .here)) .top := .ty_var rfl

/-- **The comparisons around the introduction rule**: one comparison. -/
abbrev wvM : Wraps GA3 ΔA3 (.all .top .top : Ty (((([] : Sig),x),x),x)) TopFun :=
  .snoc .nil .subtyp_refl

/-- `g f`, under the binder `g` of the allocation. -/
abbrev mApp : Tm ((((([] : Sig),x),x),x),x) := .app (.var .here) (.var (.there (.there .here)))

/-- `g`, below one more binder. -/
abbrev gB : Tm (((((([] : Sig),x),x),x),x),x) := .path (.var (.there .here))

/-- The continuation `let y₂ = (let y₁ = g f in g) in g`. -/
abbrev mTm : Tm ((((([] : Sig),x),x),x),x) := .lett (.lett mApp gB) gB

/-- The call `g f`: the variable rule for `g`, and `f` at `⊤` by `subtyp_top`. -/
def mInit : GTy (GA3.cons TopFun) ΔA3.lift mApp .top :=
  .ty_all_elim (S := .top) (T := .top) (.ty_var rfl) (.ty_sub (.ty_var rfl) .subtyp_top)

/-- The continuation premise of the inner frame: `g` below `y₁ : ⊤`. -/
def mBody1 :
    GTy ((GA3.cons TopFun).cons .top) ΔA3.lift.lift gB
      (Ty.weaken (TopFun : Ty ((((([] : Sig),x),x),x),x))) :=
  .ty_var rfl

/-- The continuation premise of the outer frame: `g` below `y₂ : F`. -/
def mBody2 :
    GTy ((GA3.cons TopFun).cons TopFun) ΔA3.lift.lift gB
      (Ty.weaken (TopFun : Ty ((((([] : Sig),x),x),x),x))) :=
  .ty_var rfl

/-- **The two frames of the continuation**: the inner one under `subtyp_refl`, the outer one
with no wrapper. -/
def mFs : Frames (GA3.cons TopFun) ΔA3.lift (.top : Ty ((((([] : Sig),x),x),x),x)) TopFun :=
  .snoc (.snoc (V := TopFun) .nil mBody1 (.snoc .nil .subtyp_refl)) (V := TopFun) mBody2 .nil

/-- **The continuation premise.** -/
def mCont : GTy (GA3.cons TopFun) ΔA3.lift mTm TopFun := mFs.plug mInit

/-- **The comparison around the `let`.** -/
abbrev wM : Wraps GA3 ΔA3 (TopFun : Ty (((([] : Sig),x),x),x)) TopFun := .snoc .nil .subtyp_refl

/-- **The allocation input**: `let g = λ(v : ⊤). v in (let y₂ = (let y₁ = g f in g) in g)`. -/
def mIn : GTy GA3 ΔA3 (.lett (.val idLam) mTm) TopFun :=
  wM.app (.ty_let (T := TopFun) (U := TopFun) (wvM.app (.ty_all_intro mLam)) mCont)

/-- **The accepted record at that input.** -/
theorem mRecord : letVal stA3 mIn = initAlloc stA3 mLam wvM (V := TopFun) mCont wM :=
  letVal_init stA3 mLam wvM (V := TopFun) mCont wM

/-- **The composed comparison of the narrowing**: the initial reflexivity, then the comparison
of the initializer. -/
theorem mCompose : compose wvM = .subtyp_trans .subtyp_refl .subtyp_refl := rfl

/-- **The returned continuation.** -/
def mOut :
    GTy (GA3.cons (.all .top .top)) (ΔA3.cons (fun _ _ => none)) mTm
      (Ty.weaken (TopFun : Ty (((([] : Sig),x),x),x))) :=
  (initAlloc stA3 mLam wvM (V := TopFun) mCont wM).cont

/-- The computed decomposition of the continuation premise. -/
theorem mCont_split : split mCont = (Split.stop mInit).under mFs :=
  (split_plug_follow (t' := mApp) trivial mInit mFs).trans
    (congrArg (fun r => r.under mFs) (split_app mInit))

/-- **The computed decomposition of the returned continuation, from the premise.** -/
theorem mOut_split : split mOut = allocSplit wvM (V := TopFun) mCont wM :=
  split_initAlloc_cont stA3 mLam wvM (V := TopFun) mCont wM

/-- The comparison of the narrowing: the composite, weakened. -/
abbrev hsM :
    GSub (GA3.cons (.all .top .top)) (ΔA3.cons (fun _ _ => none))
      (Ty.all (.top : Ty (((([] : Sig),x),x),x)) .top).weaken
      (Ty.weaken (TopFun : Ty (((([] : Sig),x),x),x))) :=
  allocHs wvM

/-- **The narrowing family at the new variable is the variable rule under the weakened
composite.** -/
theorem mNarrow_here :
    gctx_narrow (S := TopFun) hsM .here = gretype (ty_id _).symm (.ty_sub (.ty_var rfl) hsM) :=
  gctx_narrow_here hsM

/-- The narrowed continuation premise of the inner frame. -/
def mBody1N :
    GTy ((GA3.cons (.all .top .top)).cons .top) ΔA3.lift.lift (gB.subst idS.lift)
      (Ty.weaken (TopFun : Ty ((((([] : Sig),x),x),x),x))) :=
  sbCont (V := TopFun) mBody1 idS (gctx_narrow (S := TopFun) hsM) (clSub_id ΔA3.lift)

/-- The narrowed continuation premise of the outer frame. -/
def mBody2N :
    GTy ((GA3.cons (.all .top .top)).cons TopFun) ΔA3.lift.lift (gB.subst idS.lift)
      (Ty.weaken (TopFun : Ty ((((([] : Sig),x),x),x),x))) :=
  sbCont (V := TopFun) mBody2 idS (gctx_narrow (S := TopFun) hsM) (clSub_id ΔA3.lift)

/-- **The decomposition**: the base is the call typing narrowed by the composite; the two
frames are narrowed, in their order; the inner wrapper is kept; the weakened comparison of
the `let` is on the outermost frame. -/
theorem mOut_form :
    allocSplit wvM (V := TopFun) mCont wM
      = ⟨.top, mApp, gnarrow (compose wvM) mInit,
          .snoc (.snoc (V := TopFun) .nil mBody1N (.snoc .nil .subtyp_refl)) (V := TopFun)
            mBody2N (weakWraps (.all .top .top) (fun _ _ => none) wM), rfl⟩ :=
  (congrArg
    (fun r : Split (GA3.cons TopFun) ΔA3.lift mTm TopFun =>
      (r.narrow hsM).subs (weakWraps (.all .top .top) (fun _ _ => none) wM))
    mCont_split).trans (by rfl)

/-- **Reconstruction.** -/
theorem mOut_plug : (allocSplit wvM (V := TopFun) mCont wM).plug = mOut :=
  allocSplit_plug stA3 mLam wvM (V := TopFun) mCont wM

/-- The returned continuation has the two frames of the premise. -/
theorem mOut_depth : (split mOut).frames.depth = 2 := by
  rw [mOut_split, mOut_form]
  rfl

/-! ### The step and the located witness -/

theorem mInit_tm : tmOK mInit := ⟨trivial, imgOK_of_plain _ rfl ⟨trivial, trivial⟩⟩

theorem mCont_tm : tmOK mCont :=
  (plug_iff mFs mInit).mpr ⟨mInit_tm, ⟨⟨trivial, trivial⟩, trivial⟩⟩

theorem mIn_tm : tmOK mIn :=
  (init_base_tm mLam wvM (V := TopFun) mCont wM).mpr ⟨trivial, mCont_tm⟩

/-- **The witness for the allocation.** -/
def rdyM : Ready stA3 mIn mIn_tm :=
  .letFn (rfl : (split mIn).base = .lett (.val idLam) mTm) rfl ⟨trivial, trivial⟩
    (fun h => False.elim h)

/-- The pinned step of the allocation. -/
theorem mStep :
    PDot.Source.Red ⟨_, γA3, .lett (.val idLam) mTm⟩ ⟨_, γA3.cons idLam, mTm⟩ Rename.succ :=
  split_alloc_step mIn (rfl : (split mIn).base = .lett (.val idLam) mTm)
    (letVal stA3 ((split mIn).baseAt (b := .lett (.val idLam) mTm) rfl))

/-- **The returned record.** -/
def outM :
    StepOut (TopFun : Ty (((([] : Sig),x),x),x)) ⟨_, γA3.cons idLam, mTm⟩
      (Rename.succ : Rename (((([] : Sig),x),x),x) ((((([] : Sig),x),x),x),x)) :=
  stepOut in2_fn rdyM mStep

/-- **The split of the returned typing**: the decomposition from the continuation premise,
under the empty stack of the input. -/
theorem outM_under :
    HEq (split outM.typing)
      ((allocSplit wvM (V := TopFun) mCont wM).under
        (Frames.nil : Frames (GA3.cons (.all .top .top)) (ΔA3.cons (fun _ _ => none))
          (Ty.weaken (TopFun : Ty (((([] : Sig),x),x),x))) _)) :=
  stepOut_letFn_under (d := mIn) (hd := mIn_tm) in2_fn (u₀ := mTm) trivial
    (rfl : (split mIn).base = .lett (.val idLam) mTm) rfl ⟨trivial, trivial⟩
    (fun h => False.elim h) mStep

/-- **A witness for the returned record is a witness, in the extended store, for the narrowed
call typing, and conversely.** -/
def mNext :=
  nextAllocBody (d := mIn) (hd := mIn_tm) in2_fn (u₀ := mTm) (fun h => h trivial)
    (rfl : (split mIn).base = .lett (.val idLam) mTm) rfl ⟨trivial, trivial⟩
    (fun h => False.elim h) mStep

/-- `f`, in the extended store. -/
abbrev fM : Path ((((([] : Sig),x),x),x),x) := .var (.there (.there .here))

/-- The declared type of the new variable. -/
theorem gM_declared : (GA3.cons (.all .top .top)).lookup .here = .all .top .top := rfl

/-- The base term of the narrowed call typing: the call `g f`. -/
theorem mBase_base : (split (gnarrow (compose wvM) mInit)).base = Tm.app (.var .here) fM := rfl

/-- **Here the located witness exists**: the declared-type case for the narrowed call
typing, in the extended store. -/
def nextM : Next outM :=
  mNext.1 (.decl (x := .here) (p := fM) mBase_base gM_declared (fun _ => trivial))

end AllocDecomp

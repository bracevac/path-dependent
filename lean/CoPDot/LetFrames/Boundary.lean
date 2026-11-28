import LetFrames.Chain

/-!
# The boundaries under a stack of frames (GDOT-55, new)

The certificate of a plugged typing is that of the typing at the hole and those of the
continuation premises of the frames (`plug_iff`).  So **an uncertified base output stays
uncertified under any stack** (`plug_not_tm`, `allocPlug_not_tm`), and a certified typing of
the same term at the hole type plugs into a certified typing of the same plugged term at the
same result type (`plug_iff`; at an allocation `alloc_alt_tm`, with the frames weakened once
and certified forward, no reflection of weakening).  `alloc_frames_boundary` states the two
for any record of the extension.

Every negative below is about one computed derivation: the output of the accepted
construction at the given input.  None says that a term has no typing, and none is a failure
of safety.

**At any depth, without a new variable** (`iFrames_boundary`, `zFrames_boundary`): for every
certified stack around the accepted wrapped call `iWrapped` of GDOT-50, or around the accepted
wrapped path binding `zWrapped` of GDOT-52, the plugged input is certified, the plugged
computed output is not, and the accepted `resAlt` in the same frames is a certified typing of
the same reduct.

**At any depth, at an allocation** (`pFrames_boundary`): for every certified stack `fs` around
the accepted `pWrapped` of GDOT-51, the plugged input is certified, the store that the
extension returns has certified entries, **the computed output `pFramesOut fs` is not
certified**, and `pFramesAlt fs`, the accepted `resAlt4` in the same weakened frames, is a
certified typing of the same reduct at the same type in the same extended store.
`pFrames_step`: the pinned step.

**The two positions of `cOutI`, under two frames.**  The term is
`let y = (let z = (let h = λ(v : ⊤). v in f) in z) in y` in the store with `i`
(`progI2`); its step allocates `h` (`bad2_step`, `bad2_red`, with the weakening renaming).

* **A. Around the allocation `let`** (`bFs`, `bIn2`, `bOut2`).  The base input is `pWrapped`,
  whose wrapper is `cOutI`; the two frames have continuation premises at `o.A`.
  `bIn2_form`: the input is the accepted `badIn` of GDOT-54 under one more frame.
  `weakFrames_bFs`: the weakened frames.  `bOut2_badOut`: the output is the accepted `badOut`
  under the weakened second frame; `bOut2_form`: the retained comparison is `cResI`, on the
  base continuation.  `bOut2_not_tm`: **not certified.**  `bAlt2`, with `resAlt4` at the hole
  of the same weakened frames: certified (`bAlt2_tm`), and it is `badAlt` under the weakened
  second frame (`bAlt2_badAlt`).  `bad2_boundary`.
* **B. On the first surrounding frame** (`oFs`, `oIn2`, `oOut2`).  The base input is `pLet`,
  with no wrapper; the first frame has the wrapper `cOutI`, the second frame is a further one
  with a certified continuation premise.  `oIn2_form`: the input is the accepted `outIn` under
  one more frame.  `weakFrames_oFs`: the weakened frames; the first carries `cResI`, which is
  not in the spine class.  `oOut2_outOut`: the output is the accepted `outOut` under the
  weakened second frame; `oOut2_form`.  `oOut2_tm`: **certified**, by `frames_alloc_tm`, whose
  condition is on the base wrappers only.  `out2_control`.
* **The next step after B** (`oOut2_plug`, `oOut3`, `out2_next`).  `oOut2` is one frame
  around a wrapped `let` of a path whose base wrapper is now `cResI`.  The output computed by
  GDOT-52 at it is the accepted `pOut` (`oBase3_eq`), so `oOut3`, that output in the frame, is
  **not certified** (`oOut3_not_tm`), while `resAlt4` in the same frame is (`oAlt3_tm`).  So
  the certificate of `oOut2` does not give the wrapper condition of the following step at a
  path result.
-/

namespace LetFrames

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

/-! ## The generic statements at an allocation -/

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-- **A certified typing of the base continuation term, in the weakened frames of a record**:
certified, when the original frames are.  It types the same term at the same type as
`allocPlug r fs`, in the same context and claims. -/
theorem alloc_alt_tm {v : Val s} {u₀ : Tm (s,x)} {T U : Ty s} (r : LetVal γ G Δ v u₀ T)
    (fs : Frames G Δ T U) (hfs : fs.ok) (alt : GTy (G.cons r.W) (Δ.cons r.N) u₀ T.weaken)
    (ha : tmOK alt) : tmOK ((weakFrames r.W r.N fs).plug alt) :=
  weak_plug_tm r.W r.N fs hfs alt ha

/-- **The boundary at an allocation, for any record and any certified stack**: an uncertified
continuation of the record gives an uncertified output, and a certified typing of the same
continuation term gives a certified typing of the same target at the same type. -/
theorem alloc_frames_boundary {v : Val s} {u₀ : Tm (s,x)} {T U : Ty s}
    (r : LetVal γ G Δ v u₀ T) (fs : Frames G Δ T U) (hfs : fs.ok)
    (alt : GTy (G.cons r.W) (Δ.cons r.N) u₀ T.weaken) (hn : ¬ tmOK r.cont) (ha : tmOK alt) :
    ¬ tmOK (allocPlug r fs) ∧ tmOK ((weakFrames r.W r.N fs).plug alt) :=
  ⟨allocPlug_not_tm r fs hn, alloc_alt_tm r fs hfs alt ha⟩

end

/-! ## At any depth, without a new variable -/

/-- **The wrapped call of GDOT-50 under any certified stack**: the plugged input is certified,
the plugged computed output is not, and `resAlt` in the same frames is. -/
theorem iFrames_boundary {U : Ty (((([] : Sig),x),x),x)}
    (fs : Frames GI ΔI (.sel oI mA4) U) (hfs : fs.ok) :
    tmOK (fs.plug iWrapped) ∧ ¬ tmOK (fs.plug (declPartsOut stI iWrapped i_declared))
      ∧ tmOK (fs.plug resAlt) :=
  ⟨(plug_iff fs iWrapped).mpr ⟨iWrapped_tm, hfs⟩, plug_not_tm fs iWrapOut iWrapOut_not_tm,
    (plug_iff fs resAlt).mpr ⟨resAlt_tm, hfs⟩⟩

/-- **The wrapped path binding of GDOT-52 under any certified stack.** -/
theorem zFrames_boundary {U : Ty (((([] : Sig),x),x),x)}
    (fs : Frames GI ΔI (.sel oI mA4) U) (hfs : fs.ok) :
    tmOK (fs.plug zWrapped)
      ∧ ¬ tmOK (fs.plug (letPathWrapOut (V := TopFun) iArg zCont (.snoc .nil cOutI)))
      ∧ tmOK (fs.plug resAlt) :=
  ⟨(plug_iff fs zWrapped).mpr ⟨zWrapped_tm, hfs⟩, plug_not_tm fs zOut zOut_not_tm,
    (plug_iff fs resAlt).mpr ⟨resAlt_tm, hfs⟩⟩

/-! ## At any depth, at an allocation -/

/-- The record of the extension at `pWrapped` declares the new variable at `F`. -/
theorem pRec_W : (letVal stI pWrapped).W = TopFun := rfl

/-- It has no claims for the new variable. -/
theorem pRec_N : (letVal stI pWrapped).N = fun _ _ => none := rfl

/-- **The computed output under a stack**: the extension at `pWrapped`, in the frames weakened
once. -/
def pFramesOut {U : Ty (((([] : Sig),x),x),x)} (fs : Frames GI ΔI (.sel oI mA4) U) :
    GTy GI4 ΔI4 ((weakFrames TopFun (fun _ _ => none) fs).tm (.path fI4)) U.weaken :=
  allocPlug (letVal stI pWrapped) fs

/-- **The alternative**: the accepted `resAlt4` in the same weakened frames.  The same term,
type, context and claims. -/
def pFramesAlt {U : Ty (((([] : Sig),x),x),x)} (fs : Frames GI ΔI (.sel oI mA4) U) :
    GTy GI4 ΔI4 ((weakFrames TopFun (fun _ _ => none) fs).tm (.path fI4)) U.weaken :=
  (weakFrames TopFun (fun _ _ => none) fs).plug resAlt4

/-- **The computed output is not certified**, under any stack: its hole is `pOut`. -/
theorem pFramesOut_not_tm {U : Ty (((([] : Sig),x),x),x)}
    (fs : Frames GI ΔI (.sel oI mA4) U) : ¬ tmOK (pFramesOut fs) :=
  allocPlug_not_tm (letVal stI pWrapped) fs pOut_not_tm

/-- **The alternative is certified**, under any certified stack. -/
theorem pFramesAlt_tm {U : Ty (((([] : Sig),x),x),x)} (fs : Frames GI ΔI (.sel oI mA4) U)
    (hfs : fs.ok) : tmOK (pFramesAlt fs) :=
  weak_plug_tm TopFun (fun _ _ => none) fs hfs resAlt4 resAlt4_tm

/-- **The boundary at an allocation under any certified stack**: certified entries and a
certified plugged input; certified entries of the extended store; the computed output not
certified; a certified typing of the same reduct at the same type in the same store. -/
theorem pFrames_boundary {U : Ty (((([] : Sig),x),x),x)} (fs : Frames GI ΔI (.sel oI mA4) U)
    (hfs : fs.ok) :
    fnOK stI ∧ tmOK (fs.plug pWrapped) ∧ fnOK (letVal stI pWrapped).store
      ∧ ¬ tmOK (pFramesOut fs) ∧ tmOK (pFramesAlt fs) :=
  ⟨stI_fn, (plug_iff fs pWrapped).mpr ⟨pWrapped_tm, hfs⟩, stI4_fn, pFramesOut_not_tm fs,
    pFramesAlt_tm fs hfs⟩

/-- **The pinned step**, under any stack: the allocation of `h`, to the weakened frames around
`f`. -/
theorem pFrames_step {U : Ty (((([] : Sig),x),x),x)} (fs : Frames GI ΔI (.sel oI mA4) U) :
    PDot.Source.Red ⟨_, γI, fs.tm (.lett (.val idLam) (.path fI4))⟩
      ⟨_, γI4, (weakFrames TopFun (fun _ _ => none) fs).tm (.path fI4)⟩ Rename.succ :=
  frames_step_succ TopFun (fun _ _ => none) γI idLam (.path fI4) fs

/-! ## The two positions of `cOutI`, under two frames -/

/-- `let y = (let z = (let h = λ(v : ⊤). v in f) in z) in y`, in the store with `i`. -/
abbrev progI2 : Tm (((([] : Sig),x),x),x) := .lett progI (.path (.var .here))

/-- `let y = (let z = f in z) in y`, in the store extended by `h`. -/
abbrev progI42 : Tm ((((([] : Sig),x),x),x),x) := .lett progI4 (.path (.var .here))

/-- One wrapper `subtyp_refl` at `o.A`, in the store with `i`. -/
abbrev wSel : Wraps GI ΔI (.sel oI mA4) (.sel oI mA4) := .snoc .nil .subtyp_refl

/-- One wrapper `subtyp_refl` at `o.A`, in the extended store. -/
abbrev wSel4 : Wraps GI4 ΔI4 (.sel oI' mA4) (.sel oI' mA4) := .snoc .nil .subtyp_refl

/-! ### A. `cOutI` around the allocation `let` -/

/-- **The two frames of A**: both continuation premises are `bCont`, at `o.A`; the first frame
has no wrapper, as in `badIn`; the second has one. -/
def bFs : Frames GI ΔI (.sel oI mA4) (.sel oI mA4) := .snoc (.snoc .nil bCont .nil) bCont wSel

theorem bFs_ok : bFs.ok := ⟨⟨trivial, trivial⟩, trivial⟩

/-- **The input of A**: the two frames around `pWrapped`. -/
def bIn2 : GTy GI ΔI progI2 (.sel oI mA4) := bFs.plug pWrapped

/-- It is the accepted `badIn` under one more frame. -/
theorem bIn2_form :
    bIn2 = .ty_sub (.ty_let (T := .sel oI mA4) (U := .sel oI mA4) badIn bCont) .subtyp_refl :=
  rfl

/-- **The input is certified.** -/
theorem bIn2_tm : tmOK bIn2 := (plug_iff bFs pWrapped).mpr ⟨pWrapped_tm, bFs_ok⟩

/-- **The weakened frames of A.** -/
theorem weakFrames_bFs :
    weakFrames TopFun (fun _ _ => none) bFs = .snoc (.snoc .nil bCont4 .nil) bCont4 wSel4 :=
  rfl

/-- **The output of A**: the extension at `pWrapped`, in the two frames weakened once. -/
def bOut2 : GTy GI4 ΔI4 progI42 (.sel oI' mA4) := allocPlug (letVal stI pWrapped) bFs

/-- It is the computed output of the statement at any depth. -/
theorem bOut2_frames : bOut2 = pFramesOut bFs := rfl

/-- **It is the accepted `badOut` under the weakened second frame.** -/
theorem bOut2_badOut :
    bOut2
      = .ty_sub (.ty_let (T := .sel oI' mA4) (U := .sel oI' mA4) badOut bCont4) .subtyp_refl :=
  rfl

/-- **Its form**: the retained comparison `cResI` is on the base continuation. -/
theorem bOut2_form :
    bOut2
      = .ty_sub
          (.ty_let (T := .sel oI' mA4) (U := .sel oI' mA4)
            (.ty_let (T := .sel oI' mA4) (U := .sel oI' mA4) (.ty_sub pBaseCont cResI) bCont4)
            bCont4)
          .subtyp_refl := rfl

/-- **The output of A is not certified.** -/
theorem bOut2_not_tm : ¬ tmOK bOut2 := pFramesOut_not_tm bFs

/-- **The alternative of A**: `resAlt4` at the hole of the same weakened frames. -/
def bAlt2 : GTy GI4 ΔI4 progI42 (.sel oI' mA4) := pFramesAlt bFs

/-- It is the accepted `badAlt` under the weakened second frame. -/
theorem bAlt2_badAlt :
    bAlt2
      = .ty_sub (.ty_let (T := .sel oI' mA4) (U := .sel oI' mA4) badAlt bCont4) .subtyp_refl :=
  rfl

/-- **The alternative is certified.** -/
theorem bAlt2_tm : tmOK bAlt2 := pFramesAlt_tm bFs bFs_ok

/-- **The pinned step**: the allocation of `h` under the two frames. -/
theorem bad2_step : PDot.Source.Red ⟨_, γI, progI2⟩ ⟨_, γI4, progI42⟩ Rename.succ :=
  frames_step_succ TopFun (fun _ _ => none) γI idLam (.path fI4) bFs

/-- **Any step of the term** has that target and the weakening renaming. -/
theorem bad2_red {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γI, progI2⟩ c' ρ) :
    c' = ⟨_, γI4, progI42⟩
      ∧ HEq ρ (Rename.succ : Rename (((([] : Sig),x),x),x) ((((([] : Sig),x),x),x),x)) :=
  frames_det_succ TopFun (fun _ _ => none) (v := idLam) (u₀ := .path fI4) bFs hr

/-- **The boundary of A**: certified entries and a certified input; certified entries of the
extended store; the computed output not certified; a certified typing of the same reduct at
the same type. -/
theorem bad2_boundary :
    fnOK stI ∧ tmOK bIn2 ∧ fnOK (letVal stI pWrapped).store ∧ ¬ tmOK bOut2 ∧ tmOK bAlt2 :=
  ⟨stI_fn, bIn2_tm, stI4_fn, bOut2_not_tm, bAlt2_tm⟩

/-! ### B. `cOutI` on the first surrounding frame -/

/-- **The two frames of B**: the first is `let z = ☐ in z` at `F` under `cOutI`, as in
`outIn`; the second is `let y = ☐ in y` at `o.A` under `subtyp_refl`. -/
def oFs : Frames GI ΔI TopFun (.sel oI mA4) :=
  .snoc (.snoc (V := TopFun) .nil zCont (.snoc .nil cOutI)) bCont wSel

theorem oFs_ok : oFs.ok := ⟨⟨trivial, trivial⟩, trivial⟩

/-- **The input of B**: the two frames around `pLet`. -/
def oIn2 : GTy GI ΔI progI2 (.sel oI mA4) := oFs.plug pLet

/-- It is the accepted `outIn` under one more frame. -/
theorem oIn2_form :
    oIn2 = .ty_sub (.ty_let (T := .sel oI mA4) (U := .sel oI mA4) outIn bCont) .subtyp_refl :=
  rfl

/-- **The input is certified.** -/
theorem oIn2_tm : tmOK oIn2 := (plug_iff oFs pLet).mpr ⟨pLet_tm, oFs_ok⟩

/-- **The weakened frames of B**: the first carries the weakened comparison `cResI`. -/
theorem weakFrames_oFs :
    weakFrames TopFun (fun _ _ => none) oFs
      = .snoc (.snoc (V := TopFun) .nil zCont4 (.snoc .nil cResI)) bCont4 wSel4 := rfl

/-- **The output of B**: the extension at `pLet`, in the two frames weakened once. -/
def oOut2 : GTy GI4 ΔI4 progI42 (.sel oI' mA4) := allocPlug (letVal stI pLet) oFs

/-- **It is the accepted `outOut` under the weakened second frame.** -/
theorem oOut2_outOut :
    oOut2
      = .ty_sub (.ty_let (T := .sel oI' mA4) (U := .sel oI' mA4) outOut bCont4) .subtyp_refl :=
  rfl

/-- **Its form**: the retained comparison `cResI` is around the first `let`. -/
theorem oOut2_form :
    oOut2
      = .ty_sub
          (.ty_let (T := .sel oI' mA4) (U := .sel oI' mA4)
            (.ty_sub (.ty_let (T := TopFun) (U := TopFun) pBaseCont zCont4) cResI) bCont4)
          .subtyp_refl := rfl

/-- **The output of B is certified**, by the general result: there is no base wrapper, and
nothing is asked of the frames. -/
theorem oOut2_tm : tmOK oOut2 :=
  frames_alloc_tm (R := TopFun) stI pInit pCont .nil oFs oIn2_tm (fun _ => trivial)

/-- The pinned step of B is the step of A: the two inputs type the same term. -/
theorem out2_step : PDot.Source.Red ⟨_, γI, progI2⟩ ⟨_, γI4, progI42⟩ Rename.succ :=
  frames_step_succ TopFun (fun _ _ => none) γI idLam (.path fI4) oFs

/-- **The control for the location of the condition**: a certified input, the weakened
comparison of the first frame outside the spine class, certified entries of the extended
store, and the computed output certified. -/
theorem out2_control :
    tmOK oIn2 ∧ ¬ dclSub (gweakenSub TopFun (fun _ _ => none) cOutI)
      ∧ ¬ (weakWraps TopFun (fun _ _ => none)
          (Wraps.snoc .nil cOutI : Wraps GI ΔI TopFun (.sel oI mA4))).dcl
      ∧ fnOK (letVal stI pLet).store ∧ tmOK oOut2 :=
  ⟨oIn2_tm, cOutI_weak_not_dcl, qWeak_not_dcl, stI4_fn, oOut2_tm⟩

/-! ### The next step after B -/

/-- The one frame that remains after the path binding: `let y = ☐ in y`. -/
def oFs1 : Frames GI4 ΔI4 (.sel oI' mA4) (.sel oI' mA4) := .snoc .nil bCont4 wSel4

theorem oFs1_ok : oFs1.ok := ⟨trivial, trivial⟩

/-- **The decomposition of `oOut2`**: one frame around a wrapped `let` of a path, whose base
wrapper is the weakened comparison `cResI`. -/
theorem oOut2_plug :
    oOut2
      = oFs1.plug
          ((Wraps.snoc .nil cResI).app (.ty_let (T := TopFun) (U := TopFun) pBaseCont zCont4)) :=
  rfl

/-- **The output that GDOT-52 computes at that base is the accepted `pOut`.** -/
theorem oBase3_eq : letPathWrapOut (V := TopFun) pBaseCont zCont4 (.snoc .nil cResI) = pOut :=
  rfl

/-- **The output of the next step**: that base output, in the frame. -/
def oOut3 : GTy GI4 ΔI4 progI4 (.sel oI' mA4) :=
  oFs1.plug (letPathWrapOut (V := TopFun) pBaseCont zCont4 (.snoc .nil cResI))

/-- **It is not certified.** -/
theorem oOut3_not_tm : ¬ tmOK oOut3 :=
  plug_not_tm oFs1 (letPathWrapOut (V := TopFun) pBaseCont zCont4 (.snoc .nil cResI))
    (fun h => pOut_not_tm ((congrArg tmOK oBase3_eq).mp h))

/-- A typing of the same reduct at the same type: `resAlt4` in the same frame. -/
def oAlt3 : GTy GI4 ΔI4 progI4 (.sel oI' mA4) := oFs1.plug resAlt4

/-- **It is certified.** -/
theorem oAlt3_tm : tmOK oAlt3 := (plug_iff oFs1 resAlt4).mpr ⟨resAlt4_tm, oFs1_ok⟩

/-- The pinned step: the path binding under the one frame. -/
theorem out3_step : PDot.Source.Red ⟨_, γI4, progI42⟩ ⟨_, γI4, progI4⟩ Rename.id :=
  frames_path_step γI4 fI4 (.path (.var .here)) oFs1

/-- **The certificate of `oOut2` does not give the next step's condition**: `oOut2` is
certified, its base wrapper is outside the spine class at a path continuation, the output
computed at the next step is not certified, and a typing of the same reduct at the same type
is. -/
theorem out2_next :
    tmOK oOut2 ∧ ¬ (Wraps.snoc .nil cResI : Wraps GI4 ΔI4 TopFun (.sel oI' mA4)).dcl
      ∧ ¬ tmOK oOut3 ∧ tmOK oAlt3 :=
  ⟨oOut2_tm, fun h => cResI_not_dcl h.2, oOut3_not_tm, oAlt3_tm⟩

end LetFrames

import LetDecomp.Chain

/-!
# The position of a comparison, found by the computation (GDOT-56, new)

The term is `let y = (let z = (let h = λ(v : ⊤). v in f) in z) in y` in the store with `i`
(`progI2`).  GDOT-55 has two derivations of it, `bIn2` and `oIn2`, which differ in the place
of the comparison `cOutI : F <: o.A`.  The comparison is not in the spine class, and neither is
its weakening `cResI`.

**The computed decompositions keep the two derivations apart** (`split_bIn2`, `split_oIn2`).
Both have two frames around a base at the term `let h = λ(v : ⊤). v in f` (`innerI`).

* `split bIn2`: the base is the accepted `pWrapped`, the allocation `let` **under `cOutI`**, at
  the hole type `o.A`; the frames are `bFs`.  The comparison is a base wrapper.
* `split oIn2`: the base is the accepted `pLet`, with no wrapper, at the hole type `F`; the
  frames are `oFs`, whose first frame carries `cOutI`.  The comparison is a frame wrapper.
* `split_in2_ne`: the two hole types differ.

**A. The comparison at the base** (`sbOut2`): the accepted extension at the computed base of
`bIn2`, in its computed frames weakened once.  `sbOut2_eq : sbOut2 = bOut2`.  `sbOut2_iff`: the
exact condition of `split_alloc_iff` at the computed base: the weakened base comparison in the
spine class.  **`sbOut2_not_tm`: not certified**, because that condition fails
(`qWeak_not_dcl`, accepted).  `sb_store`: the extended store has certified entries.
`sbAlt2`: the accepted `resAlt4` in the same computed frames weakened once, certified from the
certificates of the computed frames (`sbAlt2_tm`); it is `bAlt2` (`sbAlt2_eq`).
`split_bad2_boundary`.

**B. The comparison on a frame** (`soOut2`): the accepted extension at the computed base of
`oIn2`.  `soOut2_eq : soOut2 = oOut2`.  **`soOut2_certs`: the store and the output are
certified**, by `split_alloc_certified`: the computed base has no wrapper, and nothing is asked
of the computed frames.  `split_out2_control`.

**The step after B.**  The input is the output of B, under its name of GDOT-55 through
`soOut2_eq`, with the certificate of B moved along that equation (`soIn3_tm`).

* `split_oOut2`, `split_soOut2`: one frame `oFs1` around the `let` of a path
  `let z = f in z`, **whose base wrapper is `cResI`**: the first frame of the preceding step
  has become the stopped base, and its comparison is now a base wrapper.
* `so_img`: the image row, from the certificate and the plain bound type.
* `soOut3`: the output of GDOT-52 at that computed base, in the computed frame.
  `soOut3_eq : soOut3 = oOut3`.  `soOut3_iff`: the exact condition of `split_path_iff`: `cResI`
  in the spine class.  **`soOut3_not_tm`: not certified.**
* `soAlt3`: `resAlt4` in the same computed frame, certified from the certificate of that frame
  (`soAlt3_tm`); it is `oAlt3`.  `split_out2_next`.

So the computation places the comparison where the next theorem asks its condition.  It does
not prove the condition.  These are facts about computed derivations and their certificates:
none says that a term has no typing, and none is a failure of safety.

**The pinned steps through the computed decompositions**: `sb_step`, `so_step` (the
allocation, from either derivation of the one term), `sb_red` (any step), `so_step3` (the path
binding).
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

/-! ## The two computed decompositions of one term -/

/-- `let h = λ(v : ⊤). v in f`, in the store with `i`. -/
abbrev innerI : Tm (((([] : Sig),x),x),x) := .lett (.val idLam) (.path fI4)

/-- The policy on the term: it stops at the allocation `let`, after two initializer nodes. -/
theorem focus_progI2 : focus progI2 = innerI ∧ depth progI2 = 2 := ⟨rfl, rfl⟩

/-- **The comparison is in the base**: two frames around the wrapped allocation `let`. -/
theorem split_bIn2 : split bIn2 = ⟨.sel oI mA4, innerI, pWrapped, bFs, rfl⟩ := rfl

/-- **The comparison is on a frame**: two frames around the unwrapped allocation `let`. -/
theorem split_oIn2 : split oIn2 = ⟨TopFun, innerI, pLet, oFs, rfl⟩ := rfl

/-- **The two decompositions of the one term differ**: their hole types do. -/
theorem split_in2_ne : (split bIn2).T ≠ (split oIn2).T :=
  fun h => nomatch (h : (Ty.sel oI mA4 : Ty (((([] : Sig),x),x),x)) = TopFun)

/-! ## A. The comparison at the base -/

/-- **The output of A**: the accepted extension at the computed base, in the computed frames
weakened once. -/
def sbOut2 : GTy GI4 ΔI4 progI42 (.sel oI' mA4) :=
  allocPlug (letVal stI ((split bIn2).baseAt (b := innerI) rfl)) (split bIn2).frames

/-- **It is the output of GDOT-55.** -/
theorem sbOut2_eq : sbOut2 = LetFrames.bOut2 := rfl

/-- The extended store has certified entries. -/
theorem sb_store : fnOK (letVal stI ((split bIn2).baseAt (b := innerI) rfl)).store :=
  split_alloc_fn (R := TopFun) stI_fn bIn2 bIn2_tm (rfl : (split bIn2).base = innerI) pInit
    pCont (.snoc .nil cOutI) rfl

/-- **The exact condition at the computed base**: the weakened base comparison in the spine
class. -/
theorem sbOut2_iff :
    tmOK sbOut2
      ↔ (IsPath (Tm.path fI4)
          → (weakWraps TopFun (fun _ _ => none)
              (Wraps.snoc .nil cOutI : Wraps GI ΔI TopFun (.sel oI mA4))).dcl) :=
  split_alloc_iff (R := TopFun) stI bIn2 bIn2_tm (rfl : (split bIn2).base = innerI) pInit pCont
    (.snoc .nil cOutI) rfl

/-- **The output of A is not certified**: the condition fails. -/
theorem sbOut2_not_tm : ¬ tmOK sbOut2 := fun h => qWeak_not_dcl (sbOut2_iff.mp h trivial)

/-- **The alternative of A**: the accepted `resAlt4` in the same computed frames, weakened
once. -/
def sbAlt2 : GTy GI4 ΔI4 progI42 (.sel oI' mA4) :=
  (weakFrames TopFun (fun _ _ => none) (split bIn2).frames).plug resAlt4

/-- **It is certified**, from the certificates of the computed frames, forward. -/
theorem sbAlt2_tm : tmOK sbAlt2 :=
  weak_plug_tm TopFun (fun _ _ => none) (split bIn2).frames (split_frames_ok bIn2 bIn2_tm)
    resAlt4 resAlt4_tm

/-- It is the alternative of GDOT-55. -/
theorem sbAlt2_eq : sbAlt2 = bAlt2 := rfl

/-- **The boundary of A, at the computed decomposition**: certified entries and a certified
input; certified entries of the extended store; the computed output not certified; a certified
typing of the same reduct at the same type. -/
theorem split_bad2_boundary :
    fnOK stI ∧ tmOK bIn2
      ∧ fnOK (letVal stI ((split bIn2).baseAt (b := innerI) rfl)).store
      ∧ ¬ tmOK sbOut2 ∧ tmOK sbAlt2 :=
  ⟨stI_fn, bIn2_tm, sb_store, sbOut2_not_tm, sbAlt2_tm⟩

/-! ## B. The comparison on a frame -/

/-- **The output of B**: the accepted extension at the computed base, in the computed frames
weakened once. -/
def soOut2 : GTy GI4 ΔI4 progI42 (.sel oI' mA4) :=
  allocPlug (letVal stI ((split oIn2).baseAt (b := innerI) rfl)) (split oIn2).frames

/-- **It is the output of GDOT-55.** -/
theorem soOut2_eq : soOut2 = oOut2 := rfl

/-- **The store and the output of B are certified**: the computed base has no wrapper. -/
theorem soOut2_certs : fnOK stI4 ∧ tmOK soOut2 :=
  split_alloc_certified (R := TopFun) stI_fn oIn2 oIn2_tm (rfl : (split oIn2).base = innerI)
    pInit pCont .nil rfl (fun _ => trivial)

/-- **The control**: a certified input, the weakened frame comparison outside the spine class,
certified entries of the extended store, and the computed output certified. -/
theorem split_out2_control : tmOK oIn2 ∧ ¬ dclSub cResI ∧ fnOK stI4 ∧ tmOK soOut2 :=
  ⟨oIn2_tm, cResI_not_dcl, soOut2_certs.1, soOut2_certs.2⟩

/-! ## The step after B -/

/-- **The decomposition of the output of B, under its name of GDOT-55**: one frame around the
`let` of a path, whose base wrapper is `cResI`. -/
theorem split_oOut2 :
    split oOut2
      = ⟨.sel oI' mA4, progI4,
          (Wraps.snoc .nil cResI).app (.ty_let (T := TopFun) (U := TopFun) pBaseCont zCont4),
          oFs1, rfl⟩ := rfl

/-- **The decomposition of the computed output of B.** -/
theorem split_soOut2 :
    split soOut2
      = ⟨.sel oI' mA4, progI4,
          (Wraps.snoc .nil cResI).app (.ty_let (T := TopFun) (U := TopFun) pBaseCont zCont4),
          oFs1, rfl⟩ :=
  (congrArg split soOut2_eq).trans split_oOut2

/-- **The certificate of the input of the next step**: that of the output of B, along
`soOut2_eq`. -/
theorem soIn3_tm : tmOK oOut2 := (congrArg tmOK soOut2_eq).mp soOut2_certs.2

/-- The row of the bound type for the path premise, from that certificate and the plain bound
type. -/
theorem so_img : imgOK (TopFun : Ty ((((([] : Sig),x),x),x),x)) pBaseCont :=
  split_path_img (V₀ := TopFun) oOut2 soIn3_tm (rfl : (split oOut2).base = progI4) pBaseCont
    zCont4 (.snoc .nil cResI) rfl rfl

/-- **The output of the next step**: the output of GDOT-52 at the computed base, in the
computed frame. -/
def soOut3 : GTy GI4 ΔI4 progI4 (.sel oI' mA4) :=
  (split oOut2).frames.plug (letPathWrapOut (V := TopFun) pBaseCont zCont4 (.snoc .nil cResI))

/-- **It is the output of GDOT-55.** -/
theorem soOut3_eq : soOut3 = oOut3 := rfl

/-- **The exact condition at the computed base**: its wrapper `cResI` in the spine class. -/
theorem soOut3_iff :
    tmOK soOut3
      ↔ (IsPath (Tm.path (.var .here) : Tm (((((([] : Sig),x),x),x),x),x))
          → (Wraps.snoc .nil cResI : Wraps GI4 ΔI4 TopFun (.sel oI' mA4)).dcl) :=
  split_path_iff (V₀ := TopFun) oOut2 soIn3_tm (rfl : (split oOut2).base = progI4) pBaseCont
    zCont4 (.snoc .nil cResI) rfl so_img

/-- **The output of the next step is not certified**: the condition fails. -/
theorem soOut3_not_tm : ¬ tmOK soOut3 := fun h => cResI_not_dcl (soOut3_iff.mp h trivial).2

/-- **The alternative**: the accepted `resAlt4` in the same computed frame. -/
def soAlt3 : GTy GI4 ΔI4 progI4 (.sel oI' mA4) := (split oOut2).frames.plug resAlt4

/-- **It is certified**, from the certificate of the computed frame. -/
theorem soAlt3_tm : tmOK soAlt3 :=
  (plug_iff (split oOut2).frames resAlt4).mpr ⟨resAlt4_tm, split_frames_ok oOut2 soIn3_tm⟩

/-- It is the alternative of GDOT-55. -/
theorem soAlt3_eq : soAlt3 = oAlt3 := rfl

/-- **The certificate of B does not give the condition of the next step**: the output of B is
certified, the computed output of the step after it is not, and a typing of the same reduct at
the same type is. -/
theorem split_out2_next : tmOK soOut2 ∧ ¬ tmOK soOut3 ∧ tmOK soAlt3 :=
  ⟨soOut2_certs.2, soOut3_not_tm, soAlt3_tm⟩

/-! ## The pinned steps, through the computed decompositions -/

/-- The pinned step from the term, through the decomposition of `bIn2`. -/
theorem sb_step : PDot.Source.Red ⟨_, γI, progI2⟩ ⟨_, γI4, progI42⟩ Rename.succ :=
  split_alloc_step bIn2 (rfl : (split bIn2).base = innerI)
    (letVal stI ((split bIn2).baseAt (b := innerI) rfl))

/-- The pinned step from the term, through the decomposition of `oIn2`: the same step. -/
theorem so_step : PDot.Source.Red ⟨_, γI, progI2⟩ ⟨_, γI4, progI42⟩ Rename.succ :=
  split_alloc_step oIn2 (rfl : (split oIn2).base = innerI)
    (letVal stI ((split oIn2).baseAt (b := innerI) rfl))

/-- **Any step of the term** has that target and the weakening renaming. -/
theorem sb_red {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γI, progI2⟩ c' ρ) :
    c' = ⟨_, γI4, progI42⟩
      ∧ HEq ρ (Rename.succ : Rename (((([] : Sig),x),x),x) ((((([] : Sig),x),x),x),x)) :=
  split_det_succ TopFun (fun _ _ => none) bIn2 (rfl : (split bIn2).base = innerI) hr

/-- The pinned step after B: the path binding under the computed frame. -/
theorem so_step3 : PDot.Source.Red ⟨_, γI4, progI42⟩ ⟨_, γI4, progI4⟩ Rename.id :=
  split_path_step oOut2 (rfl : (split oOut2).base = progI4) γI4

end LetDecomp

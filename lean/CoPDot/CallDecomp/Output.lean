import CallDecomp.Narrow

/-!
# The two call outputs from the stored function body (GDOT-62, new)

For a typed store `hγ`, a function variable `x` with `hx : G.lookup x = ∀(S) T`, the accepted
`fnBody hγ x hx` (GDOT-46) is the entry of `x`: its body term and **its body typing
`(fnBody hγ x hx).ty`**, with the transports of the declaration that `fnBody` contains.  No
other typing of the body is used below.

**The accepted outputs** (`appOut_def`, `declOut_def`, `declWrapOut_def`, `declPartsOut_def`,
`cmpWrapOut_def`, and the accepted `cmpBody_def`, `cmpOut_def`), by computation:

```text
appOut hγ hx arg              = gsubst_tm arg body
declWrapOut hγ df hx arg w    = w.app (appOut hγ hx arg)
declPartsOut hγ d hx          = declWrapOut at the parts of d
cmpWrapOut hγ hx c₁ c₂ arg w  = w.app (gsubst_tm arg (ty_sub (gnarrow c₁ body) c₂))
```

The declared-type output does not depend on the function typing `df`.

**The declared-type output** (`declSplit`, `split_appOut`, `split_declWrapOut`,
`split_declPartsOut`):

```text
split (declWrapOut hγ df hx arg w) = declSplit hγ hx arg w
declSplit hγ hx arg w
  = ((split body).sb (PathSubst.one p) (GCtxSub.one_cons arg) (ClSub.one Δ p)).subs w
```

**The comparison output** (`cmpSplit`, `split_cmpBody`, `split_cmpOut`, `split_cmpWrapOut`):

```text
split (cmpWrapOut hγ hx c₁ c₂ arg w) = cmpSplit hγ hx c₁ c₂ arg w
cmpSplit hγ hx c₁ c₂ arg w
  = ((((split body).narrow (gweakenSub S₂ _ c₁)).sub c₂).sb (PathSubst.one p)
        (GCtxSub.one_cons arg) (ClSub.one Δ p)).subs w
```

Four operations on the computed split of the stored body, in the order of the definition:
the accepted narrowing; the accepted `Split.sub` with the result comparison `c₂`; the accepted
substitution of the argument with its given typing; the wrappers of the call.  **The result
comparison is under the argument substitution**: it is substituted with the frames.  **The
wrappers of the call are not**: they are ambient.

* `declSplit_plug`, `cmpSplit_plug`: reconstruction of the output derivation.
* `declSplit_stopped`, `cmpSplit_stopped`: **a stopped body**: the stop at the whole output,
  with every comparison in the base.
* `declSplit_frames`, `cmpSplit_frames`: **a body with computed frames**: the substituted hole
  type and base term; the base typing is `gsubst_tm arg` of the base typing of the stored
  body, **in the comparison case of its accepted narrowing `gnarrow c₁`**; as many frames.

The returned records and the next witnesses are in `Next`.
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

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} (hγ : GStoreTy γ G Δ)
  {x : BVar s .var} {p : Path s}

/-! ## The accepted definitions -/

/-- **The output of a call**: the accepted substitution of the argument typing in the body
typing of the entry. -/
theorem appOut_def {S : Ty s} {T : Ty (s,x)} (hx : G.lookup x = .all S T)
    (arg : GTy G Δ (.path p) S) : appOut hγ hx arg = gsubst_tm arg (fnBody hγ x hx).ty := rfl

/-- The declared-type output is that output; the function typing is not read. -/
theorem declOut_def {S : Ty s} {T : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T))
    (hx : G.lookup x = .all S T) (arg : GTy G Δ (.path p) S) :
    declOut hγ df hx arg = appOut hγ hx arg := rfl

/-- **The wrapped declared-type output.** -/
theorem declWrapOut_def {S : Ty s} {T : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T))
    (hx : G.lookup x = .all S T) (arg : GTy G Δ (.path p) S) {U : Ty s}
    (w : Wraps G Δ (T.substPath p) U) :
    declWrapOut hγ df hx arg w = w.app (appOut hγ hx arg) := rfl

/-- **At the parts of an actual typing of the call.** -/
theorem declPartsOut_def {U : Ty s} (d : GTy G Δ (.app (.var x) p) U)
    (hx : G.lookup x = .all (appParts d).dom (appParts d).res) :
    declPartsOut hγ d hx = (appParts d).wraps.app (appOut hγ hx (appParts d).arg) := rfl

/-- **The wrapped comparison output.** -/
theorem cmpWrapOut_def {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (c₁ : GSub G Δ S₂ S₁) (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (arg : GTy G Δ (.path p) S₂)
    {U : Ty s} (w : Wraps G Δ (T₂.substPath p) U) :
    cmpWrapOut hγ hx c₁ c₂ arg w
      = w.app (gsubst_tm arg (.ty_sub (gnarrow c₁ (fnBody hγ x hx).ty) c₂)) := rfl

/-! ## The declared-type output -/

/-- **The decomposition of the declared-type output, from the stored body**: the decomposition
of the body typing along the accepted substitution of the argument, with the wrappers of the
call. -/
def declSplit {S : Ty s} {T : Ty (s,x)} (hx : G.lookup x = .all S T)
    (arg : GTy G Δ (.path p) S) {U : Ty s} (w : Wraps G Δ (T.substPath p) U) :
    Split G Δ ((fnBody hγ x hx).body.substPath p) U :=
  ((split (fnBody hγ x hx).ty).sb (PathSubst.one p) (GCtxSub.one_cons arg)
    (ClSub.one Δ p)).subs w

/-- The unwrapped output. -/
theorem split_appOut {S : Ty s} {T : Ty (s,x)} (hx : G.lookup x = .all S T)
    (arg : GTy G Δ (.path p) S) :
    split (appOut hγ hx arg)
      = (split (fnBody hγ x hx).ty).sb (PathSubst.one p) (GCtxSub.one_cons arg)
          (ClSub.one Δ p) :=
  split_gsubst arg (fnBody hγ x hx).ty

/-- **The wrapped output**: the computed decomposition is `declSplit`. -/
theorem split_declWrapOut {S : Ty s} {T : Ty (s,x)}
    (df : GTy G Δ (.path (.var x)) (.all S T)) (hx : G.lookup x = .all S T)
    (arg : GTy G Δ (.path p) S) {U : Ty s} (w : Wraps G Δ (T.substPath p) U) :
    split (declWrapOut hγ df hx arg w) = declSplit hγ hx arg w :=
  (split_wraps (appOut hγ hx arg) w).trans
    (congrArg (fun r => r.subs w) (split_appOut hγ hx arg))

/-- **At the parts of an actual typing of the call.** -/
theorem split_declPartsOut {U : Ty s} (d : GTy G Δ (.app (.var x) p) U)
    (hx : G.lookup x = .all (appParts d).dom (appParts d).res) :
    split (declPartsOut hγ d hx) = declSplit hγ hx (appParts d).arg (appParts d).wraps :=
  split_declWrapOut hγ (appParts d).fn hx (appParts d).arg (appParts d).wraps

/-- **Reconstruction.** -/
theorem declSplit_plug {S : Ty s} {T : Ty (s,x)} (hx : G.lookup x = .all S T)
    (arg : GTy G Δ (.path p) S) {U : Ty s} (w : Wraps G Δ (T.substPath p) U) :
    (declSplit hγ hx arg w).plug = w.app (appOut hγ hx arg) :=
  (congrArg Split.plug
      ((split_wraps (appOut hγ hx arg) w).trans
        (congrArg (fun r => r.subs w) (split_appOut hγ hx arg)))).symm.trans
    (split_plug (w.app (appOut hγ hx arg)))

/-- **A stopped body**: the stop at the whole wrapped output. -/
theorem declSplit_stopped {S : Ty s} {T : Ty (s,x)} (hx : G.lookup x = .all S T)
    (hs : Stopped (fnBody hγ x hx).body) (arg : GTy G Δ (.path p) S) {U : Ty s}
    (w : Wraps G Δ (T.substPath p) U) :
    declSplit hγ hx arg w = .stop (w.app (appOut hγ hx arg)) :=
  ((split_wraps (appOut hγ hx arg) w).trans
      (congrArg (fun r => r.subs w) (split_appOut hγ hx arg))).symm.trans
    (split_stopped (w.app (appOut hγ hx arg)) (stopped_subst hs (PathSubst.one p)))

/-- **A body with computed frames**: the substituted hole type and base term, the accepted
substitution of the base typing of the stored body, and as many frames. -/
theorem declSplit_frames {S : Ty s} {T : Ty (s,x)} (hx : G.lookup x = .all S T)
    (hn : ¬ Stopped (fnBody hγ x hx).body) (arg : GTy G Δ (.path p) S) {U : Ty s}
    (w : Wraps G Δ (T.substPath p) U) :
    (declSplit hγ hx arg w).T = (split (fnBody hγ x hx).ty).T.substPath p
      ∧ (declSplit hγ hx arg w).base = (split (fnBody hγ x hx).ty).base.substPath p
      ∧ HEq (declSplit hγ hx arg w).typing
          (gsubst_tm arg (split (fnBody hγ x hx).ty).typing)
      ∧ (declSplit hγ hx arg w).frames.depth = (split (fnBody hγ x hx).ty).frames.depth :=
  have hpos : 0 < ((split (fnBody hγ x hx).ty).sb (PathSubst.one p) (GCtxSub.one_cons arg)
      (ClSub.one Δ p)).frames.depth :=
    (sbFrames_depth (PathSubst.one p) (GCtxSub.one_cons arg) (ClSub.one Δ p)
      (split (fnBody hγ x hx).ty).frames).symm ▸ split_pos (fnBody hγ x hx).ty hn
  ⟨(subs_pos _ hpos w).1, subs_base _ w, (subs_pos _ hpos w).2.1,
    (subs_pos _ hpos w).2.2.trans
      (sbFrames_depth (PathSubst.one p) (GCtxSub.one_cons arg) (ClSub.one Δ p)
        (split (fnBody hγ x hx).ty).frames)⟩

/-! ## The comparison output -/

/-- **The decomposition of the comparison output, from the stored body**: the decomposition of
the body typing along the accepted narrowing, with the result comparison, along the accepted
substitution of the argument, with the wrappers of the call. -/
def cmpSplit {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (c₁ : GSub G Δ S₂ S₁) (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (arg : GTy G Δ (.path p) S₂)
    {U : Ty s} (w : Wraps G Δ (T₂.substPath p) U) :
    Split G Δ ((fnBody hγ x hx).body.substPath p) U :=
  ((((split (fnBody hγ x hx).ty).narrow (gweakenSub S₂ (fun _ _ => none) c₁)).sub c₂).sb
    (PathSubst.one p) (GCtxSub.one_cons arg) (ClSub.one Δ p)).subs w

/-- **The transported body**: the narrowed decomposition, with the result comparison. -/
theorem split_cmpBody {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (c₁ : GSub G Δ S₂ S₁) (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) :
    split (cmpBody hγ hx c₁ c₂)
      = ((split (fnBody hγ x hx).ty).narrow (gweakenSub S₂ (fun _ _ => none) c₁)).sub c₂ :=
  (split_ty_sub (gnarrow c₁ (fnBody hγ x hx).ty) c₂).trans
    (congrArg (fun r => r.sub c₂) (split_gnarrow c₁ (fnBody hγ x hx).ty))

/-- The unwrapped output. -/
theorem split_cmpOut {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (c₁ : GSub G Δ S₂ S₁) (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (arg : GTy G Δ (.path p) S₂) :
    split (cmpOut hγ hx c₁ c₂ arg)
      = (((split (fnBody hγ x hx).ty).narrow (gweakenSub S₂ (fun _ _ => none) c₁)).sub c₂).sb
          (PathSubst.one p) (GCtxSub.one_cons arg) (ClSub.one Δ p) :=
  (split_gsubst arg (cmpBody hγ hx c₁ c₂)).trans
    (congrArg (fun r => r.sb (PathSubst.one p) (GCtxSub.one_cons arg) (ClSub.one Δ p))
      (split_cmpBody hγ hx c₁ c₂))

/-- **The wrapped output**: the computed decomposition is `cmpSplit`. -/
theorem split_cmpWrapOut {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (c₁ : GSub G Δ S₂ S₁) (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (arg : GTy G Δ (.path p) S₂)
    {U : Ty s} (w : Wraps G Δ (T₂.substPath p) U) :
    split (cmpWrapOut hγ hx c₁ c₂ arg w) = cmpSplit hγ hx c₁ c₂ arg w :=
  (split_wraps (cmpOut hγ hx c₁ c₂ arg) w).trans
    (congrArg (fun r => r.subs w) (split_cmpOut hγ hx c₁ c₂ arg))

/-- **Reconstruction.** -/
theorem cmpSplit_plug {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (c₁ : GSub G Δ S₂ S₁) (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (arg : GTy G Δ (.path p) S₂)
    {U : Ty s} (w : Wraps G Δ (T₂.substPath p) U) :
    (cmpSplit hγ hx c₁ c₂ arg w).plug = cmpWrapOut hγ hx c₁ c₂ arg w :=
  (congrArg Split.plug (split_cmpWrapOut hγ hx c₁ c₂ arg w)).symm.trans
    (split_plug (cmpWrapOut hγ hx c₁ c₂ arg w))

/-- **A stopped body**: the stop at the whole wrapped output. -/
theorem cmpSplit_stopped {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (hs : Stopped (fnBody hγ x hx).body) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (arg : GTy G Δ (.path p) S₂) {U : Ty s}
    (w : Wraps G Δ (T₂.substPath p) U) :
    cmpSplit hγ hx c₁ c₂ arg w = .stop (cmpWrapOut hγ hx c₁ c₂ arg w) :=
  (split_cmpWrapOut hγ hx c₁ c₂ arg w).symm.trans
    (split_stopped (cmpWrapOut hγ hx c₁ c₂ arg w) (stopped_subst hs (PathSubst.one p)))

/-- The narrowed body has a computed frame when the body has one. -/
theorem cmpBody_pos {S₁ S₂ : Ty s} {T₁ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (hn : ¬ Stopped (fnBody hγ x hx).body) (c₁ : GSub G Δ S₂ S₁) :
    0 < ((split (fnBody hγ x hx).ty).narrow
        (gweakenSub S₂ (fun _ _ => none) c₁)).frames.depth :=
  (narrow_depth (gweakenSub S₂ (fun _ _ => none) c₁) (split (fnBody hγ x hx).ty)).symm ▸
    split_pos (fnBody hγ x hx).ty hn

/-- **A body with computed frames**: the substituted hole type and base term; the base typing
is the accepted substitution of **the accepted narrowing** of the base typing of the stored
body; as many frames. -/
theorem cmpSplit_frames {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (hn : ¬ Stopped (fnBody hγ x hx).body) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (arg : GTy G Δ (.path p) S₂) {U : Ty s}
    (w : Wraps G Δ (T₂.substPath p) U) :
    (cmpSplit hγ hx c₁ c₂ arg w).T = (split (fnBody hγ x hx).ty).T.substPath p
      ∧ (cmpSplit hγ hx c₁ c₂ arg w).base = (split (fnBody hγ x hx).ty).base.substPath p
      ∧ HEq (cmpSplit hγ hx c₁ c₂ arg w).typing
          (gsubst_tm arg (gnarrow c₁ (split (fnBody hγ x hx).ty).typing))
      ∧ (cmpSplit hγ hx c₁ c₂ arg w).frames.depth
          = (split (fnBody hγ x hx).ty).frames.depth :=
  have h₁ := cmpBody_pos hγ hx hn c₁
  have h₂ := sub_pos ((split (fnBody hγ x hx).ty).narrow
    (gweakenSub S₂ (fun _ _ => none) c₁)) h₁ c₂
  have eT : (((split (fnBody hγ x hx).ty).narrow
      (gweakenSub S₂ (fun _ _ => none) c₁)).sub c₂).T = (split (fnBody hγ x hx).ty).T :=
    h₂.1.trans (narrow_T _ _)
  have eB : (((split (fnBody hγ x hx).ty).narrow
      (gweakenSub S₂ (fun _ _ => none) c₁)).sub c₂).base
      = (split (fnBody hγ x hx).ty).base :=
    (sub_base _ c₂).trans (narrow_base _ _)
  have eTy : HEq (((split (fnBody hγ x hx).ty).narrow
      (gweakenSub S₂ (fun _ _ => none) c₁)).sub c₂).typing
      (gnarrow c₁ (split (fnBody hγ x hx).ty).typing) :=
    h₂.2.1.trans (narrow_typing _ _)
  have hpos : 0 < ((((split (fnBody hγ x hx).ty).narrow
      (gweakenSub S₂ (fun _ _ => none) c₁)).sub c₂).sb (PathSubst.one p)
      (GCtxSub.one_cons arg) (ClSub.one Δ p)).frames.depth :=
    ((sbFrames_depth (PathSubst.one p) (GCtxSub.one_cons arg) (ClSub.one Δ p) _).trans
      h₂.2.2).symm ▸ h₁
  ⟨(subs_pos _ hpos w).1.trans (congrArg (fun z => Ty.substPath z p) eT),
    (subs_base _ w).trans (congrArg (fun z => Tm.substPath z p) eB),
    (subs_pos _ hpos w).2.1.trans
      (sb_gty_heq eB eT eTy (PathSubst.one p) (GCtxSub.one_cons arg) (ClSub.one Δ p)),
    (subs_pos _ hpos w).2.2.trans
      (((sbFrames_depth (PathSubst.one p) (GCtxSub.one_cons arg) (ClSub.one Δ p) _).trans
        h₂.2.2).trans (narrow_depth _ _))⟩

end

end CallDecomp

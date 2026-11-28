import PathDecomp.Subst

/-!
# The path-binding output from the continuation premise (GDOT-61, new)

The accepted output of a `let` of a path (GDOT-52) is

```text
letPathOut dp du        = gretype (Ty.weaken_substPath V p) (gsubst_tm dp du)
letPathWrapOut dp du w  = w.app (letPathOut dp du)
```

for the path typing `dp : p : T`, the continuation premise `du : u : V↑` under `z : T`, and
the comparisons `w` around the `let`, which are in the ambient context.  This file gives the
computed decomposition of that output from the computed decomposition of `du`.

**The transport of the result type** (`Split.retype`, `split_gretype`): the decomposition of
a typing moved along an equation of its type is the decomposition moved along it.  `retype_T`,
`retype_base`, `retype_typing`, `retype_frames`, `retype_depth`: its components are the same.
`retype_nil`: at the empty stack the base typing is moved; `retype_snoc`: otherwise the
wrappers of the outermost frame are (`Wraps.retype`).

**The outer comparisons** (`Split.subs`, `split_ty_sub`, `split_wraps`): the accepted
decomposition of a typing under a list of comparisons is the accepted `Split.sub` with each,
in order.  `split_ty_sub` is at every term, stopped or not.

* `subs_snoc`: **at a nonempty stack the comparisons are appended to the wrappers of the
  outermost frame, in their order** (`Wraps.append`).
* `subs_nil`, `subs_stop`: **at the empty stack they are put on the base typing**, which is
  kept below them.
* `subs_base`, `subs_plug`, `sub_pos`, `subs_pos`.

The outer comparisons are not substituted: they are those of the input `let`.

**The decomposition of the output** (`pathSplit`, `split_letPathOut`, `split_letPathWrapOut`,
`split_pathOut`):

```text
split (letPathWrapOut dp du w) = pathSplit dp du w
pathSplit dp du w = (((split du).sb (PathSubst.one p) (GCtxSub.one_cons dp) (ClSub.one Δ p))
                        .retype (Ty.weaken_substPath V p)).subs w
```

* `pathSplit_stopped`: **a stopped continuation**: the stop at the whole wrapped output.  This
  includes a continuation that is a `let` of a path or of a value.
* `pathSplit_let`: **a continuation `let` with a followed initializer**: the hole type and the
  base term are the substituted ones, **the base typing is the accepted substitution
  `gsubst_tm dp` of the base typing of `split du`**, and the number of frames is that of
  `split du`.  The frames are the substituted frames, with `w` on the outermost.
* `pathSplit_plug`: reconstruction.

**The returned record of the path-binding case** (`stepOut_letPath_under`,
`stepOut_letPath_term`): with `stepOut_letPath_split` of GDOT-60.  For a followed
continuation the split of the returned typing is `pathSplit` at the extracted parts, under the
computed frames of the input.  For a path or a value it is the accepted `termSplit` at the
output and the view of those frames.

**The next witness** (nothing here shows that a condition holds):

* `nextPathFollow`: a followed continuation: a witness for the returned record is a witness
  for the output `pathOut P` alone, and conversely.
* `readyPathLet`, `nextPathLet`: a continuation `let` with a followed initializer: it is a
  witness for **the substituted base typing `gsubst_tm P.init (split P.cont).typing`**, and
  conversely.  Its conditions are read on that substituted typing; they are not shown to
  follow from conditions on the base typing before the substitution.
* `next_path_path`, `nextPathPath`, `next_path_fn`, `nextPathFn`: a continuation that is a
  path or a function value: the located conditions of GDOT-60 at the output and the view of
  the computed frames.
-/

namespace PathDecomp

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

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-! ## A decomposition at an equal result type -/

/-- **A decomposition moved along an equation of the result type.** -/
def _root_.LetDecomp.Split.retype {e : Tm s} {U U' : Ty s} (h : U = U')
    (r : Split G Δ e U) : Split G Δ e U' :=
  h ▸ r

/-- **A list of comparisons moved along an equation of its last type.** -/
def _root_.SubCall.Wraps.retype {T U U' : Ty s} (h : U = U') (w : Wraps G Δ T U) :
    Wraps G Δ T U' :=
  h ▸ w

theorem retype_rfl {e : Tm s} {U : Ty s} (r : Split G Δ e U) : r.retype rfl = r := rfl

/-- **The decomposition of a typing moved along an equation of its type.** -/
theorem split_gretype {e : Tm s} {U U' : Ty s} (h : U = U') (d : GTy G Δ e U) :
    split (gretype h d) = (split d).retype h := by
  subst h
  rfl

theorem retype_heq {e : Tm s} {U U' : Ty s} (h : U = U') (r : Split G Δ e U) :
    HEq (r.retype h) r := by
  subst h
  exact HEq.rfl

theorem retype_T {e : Tm s} {U U' : Ty s} (h : U = U') (r : Split G Δ e U) :
    (r.retype h).T = r.T := by
  subst h
  rfl

theorem retype_base {e : Tm s} {U U' : Ty s} (h : U = U') (r : Split G Δ e U) :
    (r.retype h).base = r.base := by
  subst h
  rfl

theorem retype_typing {e : Tm s} {U U' : Ty s} (h : U = U') (r : Split G Δ e U) :
    HEq (r.retype h).typing r.typing := by
  subst h
  exact HEq.rfl

theorem retype_frames {e : Tm s} {U U' : Ty s} (h : U = U') (r : Split G Δ e U) :
    HEq (r.retype h).frames r.frames := by
  subst h
  exact HEq.rfl

theorem retype_depth {e : Tm s} {U U' : Ty s} (h : U = U') (r : Split G Δ e U) :
    (r.retype h).frames.depth = r.frames.depth := by
  subst h
  rfl

/-- Its plugged typing is the plugged typing, moved. -/
theorem retype_plug {e : Tm s} {U U' : Ty s} (h : U = U') (r : Split G Δ e U) :
    (r.retype h).plug = gretype h r.plug := by
  subst h
  rfl

/-- **At the empty stack the base typing is moved.** -/
theorem retype_nil {e b : Tm s} {U U' : Ty s} (h : U = U') (d₀ : GTy G Δ b U)
    (hb : (Frames.nil : Frames G Δ U U).tm b = e) :
    (⟨U, b, d₀, .nil, hb⟩ : Split G Δ e U).retype h = ⟨U', b, gretype h d₀, .nil, hb⟩ := by
  subst h
  rfl

/-- **At a nonempty stack the wrappers of the outermost frame are moved.** -/
theorem retype_snoc {e b : Tm s} {T T' V U U' : Ty s} {u : Tm (s,x)} (h : U = U')
    (d₀ : GTy G Δ b T) (fs : Frames G Δ T T') (du : GTy (G.cons T') Δ.lift u V.weaken)
    (w₀ : Wraps G Δ V U) (hb : (Frames.snoc fs du w₀).tm b = e) :
    (⟨T, b, d₀, .snoc fs du w₀, hb⟩ : Split G Δ e U).retype h
      = ⟨T, b, d₀, .snoc fs du (w₀.retype h), hb⟩ := by
  subst h
  rfl

/-! ## Comparisons around a decomposition -/

/-- **The comparisons of the second list after those of the first.** -/
def _root_.SubCall.Wraps.append {T V : Ty s} (w₀ : Wraps G Δ T V) :
    {U : Ty s} → Wraps G Δ V U → Wraps G Δ T U
  | _, .nil => w₀
  | _, .snoc w c => .snoc (w₀.append w) c

/-- Around a typing: the first list, then the second. -/
theorem append_app {T V : Ty s} (w₀ : Wraps G Δ T V) {e : Tm s} (d : GTy G Δ e T) :
    {U : Ty s} → (w : Wraps G Δ V U) → (w₀.append w).app d = w.app (w₀.app d)
  | _, .nil => rfl
  | _, .snoc w c => congrArg (fun z => GTy.ty_sub z c) (append_app w₀ d w)

/-- **A list of comparisons around a decomposition**: the accepted `Split.sub` with each, in
order. -/
def _root_.LetDecomp.Split.subs {e : Tm s} {V : Ty s} (r : Split G Δ e V) :
    {U : Ty s} → Wraps G Δ V U → Split G Δ e U
  | _, .nil => r
  | _, .snoc w c => (r.subs w).sub c

/-- At a stopped term. -/
theorem split_ty_sub_stopped {e : Tm s} {T U : Ty s} (d : GTy G Δ e T) (c : GSub G Δ T U)
    (hs : Stopped e) : split (.ty_sub d c) = (split d).sub c :=
  (split_sub_stop hs d c).trans (congrArg (fun r => r.sub c) (split_stopped d hs)).symm

/-- **Subsumption at any term**: the accepted decomposition of the premise, with the accepted
`Split.sub`. -/
theorem split_ty_sub : {e : Tm s} → {T U : Ty s} → (d : GTy G Δ e T) → (c : GSub G Δ T U) →
    split (.ty_sub d c) = (split d).sub c
  | .lett (.app p q) _, _, _, d, c => split_sub (t₁ := .app p q) trivial d c
  | .lett (.lett t₀ u₀) _, _, _, d, c => split_sub (t₁ := .lett t₀ u₀) trivial d c
  | .lett (.path _) _, _, _, d, c => split_ty_sub_stopped d c (fun h => h)
  | .lett (.val _) _, _, _, d, c => split_ty_sub_stopped d c (fun h => h)
  | .app _ _, _, _, d, c => split_ty_sub_stopped d c trivial
  | .path _, _, _, d, c => split_ty_sub_stopped d c trivial
  | .val _, _, _, d, c => split_ty_sub_stopped d c trivial

/-- **A typing under a list of comparisons**: its decomposition, with each comparison in
order. -/
theorem split_wraps {e : Tm s} {V : Ty s} (o : GTy G Δ e V) :
    {U : Ty s} → (w : Wraps G Δ V U) → split (w.app o) = (split o).subs w
  | _, .nil => rfl
  | _, .snoc w c =>
      (split_ty_sub (w.app o) c).trans (congrArg (fun r => r.sub c) (split_wraps o w))

/-- **At a nonempty stack the comparisons are appended to the wrappers of the outermost
frame**, in their order. -/
theorem subs_snoc {e b : Tm s} {T T' V₀ V : Ty s} {u : Tm (s,x)} (d₀ : GTy G Δ b T)
    (fs : Frames G Δ T T') (du : GTy (G.cons T') Δ.lift u V₀.weaken) (w₀ : Wraps G Δ V₀ V)
    (hb : (Frames.snoc fs du w₀).tm b = e) :
    {U : Ty s} → (w : Wraps G Δ V U) →
      (⟨T, b, d₀, .snoc fs du w₀, hb⟩ : Split G Δ e V).subs w
        = ⟨T, b, d₀, .snoc fs du (w₀.append w), hb⟩
  | _, .nil => rfl
  | _, .snoc w c => congrArg (fun r => r.sub c) (subs_snoc d₀ fs du w₀ hb w)

/-- **At the empty stack the comparisons are put on the base typing.** -/
theorem subs_nil {e b : Tm s} {V : Ty s} (d₀ : GTy G Δ b V)
    (hb : (Frames.nil : Frames G Δ V V).tm b = e) :
    {U : Ty s} → (w : Wraps G Δ V U) →
      (⟨V, b, d₀, .nil, hb⟩ : Split G Δ e V).subs w = ⟨U, b, w.app d₀, .nil, hb⟩
  | _, .nil => rfl
  | _, .snoc w c => congrArg (fun r => r.sub c) (subs_nil d₀ hb w)

/-- The stop at a typing, under comparisons: the stop at the wrapped typing. -/
theorem subs_stop {e : Tm s} {V U : Ty s} (o : GTy G Δ e V) (w : Wraps G Δ V U) :
    (Split.stop o).subs w = .stop (w.app o) :=
  subs_nil o rfl w

/-- The comparisons do not change the base term. -/
theorem subs_base {e : Tm s} {V : Ty s} (r : Split G Δ e V) :
    {U : Ty s} → (w : Wraps G Δ V U) → (r.subs w).base = r.base
  | _, .nil => rfl
  | _, .snoc w c => (sub_base (r.subs w) c).trans (subs_base r w)

/-- **The plugged typing**: the comparisons around the plugged typing. -/
theorem subs_plug {e : Tm s} {V : Ty s} (r : Split G Δ e V) :
    {U : Ty s} → (w : Wraps G Δ V U) → (r.subs w).plug = w.app r.plug
  | _, .nil => rfl
  | _, .snoc w c =>
      (sub_plug (r.subs w) c).trans (congrArg (fun z => GTy.ty_sub z c) (subs_plug r w))

/-- One comparison at a nonempty stack keeps the hole type, the base typing and the number of
frames. -/
theorem sub_pos {e : Tm s} {T U : Ty s} (r : Split G Δ e T) (hpos : 0 < r.frames.depth)
    (c : GSub G Δ T U) :
    (r.sub c).T = r.T ∧ HEq (r.sub c).typing r.typing
      ∧ (r.sub c).frames.depth = r.frames.depth := by
  obtain ⟨T₀, b, d₀, fs, h⟩ := r
  cases fs with
  | nil => exact absurd hpos (Nat.lt_irrefl 0)
  | snoc fs du w => exact ⟨rfl, HEq.rfl, rfl⟩

/-- **Comparisons at a nonempty stack keep the hole type, the base typing and the number of
frames.** -/
theorem subs_pos {e : Tm s} {V : Ty s} (r : Split G Δ e V) (hpos : 0 < r.frames.depth) :
    {U : Ty s} → (w : Wraps G Δ V U) →
      (r.subs w).T = r.T ∧ HEq (r.subs w).typing r.typing
        ∧ (r.subs w).frames.depth = r.frames.depth
  | _, .nil => ⟨rfl, HEq.rfl, rfl⟩
  | _, .snoc w c =>
      ⟨(sub_pos (r.subs w) ((subs_pos r hpos w).2.2.symm ▸ hpos) c).1.trans
          (subs_pos r hpos w).1,
        (sub_pos (r.subs w) ((subs_pos r hpos w).2.2.symm ▸ hpos) c).2.1.trans
          (subs_pos r hpos w).2.1,
        (sub_pos (r.subs w) ((subs_pos r hpos w).2.2.symm ▸ hpos) c).2.2.trans
          (subs_pos r hpos w).2.2⟩

/-- The typings of equal decompositions. -/
theorem typing_heq_of_eq {e : Tm s} {U : Ty s} {r r' : Split G Δ e U} (h : r = r') :
    HEq r.typing r'.typing := by
  subst h
  exact HEq.rfl

/-- Heterogeneously equal typings at equal terms and types have the same certificate. -/
theorem tmOK_heq {T T' : Ty s} {b b' : Tm s} (hT : T = T') (hb : b = b') {d : GTy G Δ b T}
    {d' : GTy G Δ b' T'} (h : HEq d d') : tmOK d ↔ tmOK d' := by
  subst hT
  subst hb
  cases eq_of_heq h
  exact Iff.rfl

end

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s} {T V : Ty s} {u : Tm (s,x)}

/-! ## The decomposition of the path-binding output -/

/-- **The decomposition of the output of a `let` of a path, from the continuation premise**:
the decomposition of the premise along the accepted substitution of the path, at the type of
the `let`, with the comparisons of the `let`. -/
def pathSplit (dp : GTy G Δ (.path p) T) (du : GTy (G.cons T) Δ.lift u V.weaken) {U : Ty s}
    (w : Wraps G Δ V U) : Split G Δ (u.substPath p) U :=
  (((split du).sb (PathSubst.one p) (GCtxSub.one_cons dp) (ClSub.one Δ p)).retype
    (Ty.weaken_substPath V p)).subs w

/-- **The base output.** -/
theorem split_letPathOut (dp : GTy G Δ (.path p) T) (du : GTy (G.cons T) Δ.lift u V.weaken) :
    split (letPathOut dp du)
      = ((split du).sb (PathSubst.one p) (GCtxSub.one_cons dp) (ClSub.one Δ p)).retype
          (Ty.weaken_substPath V p) :=
  (split_gretype (Ty.weaken_substPath V p) (gsubst_tm dp du)).trans
    (congrArg (fun r => r.retype (Ty.weaken_substPath V p)) (split_gsubst dp du))

/-- **The wrapped output**: the computed decomposition is `pathSplit`. -/
theorem split_letPathWrapOut (dp : GTy G Δ (.path p) T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) {U : Ty s} (w : Wraps G Δ V U) :
    split (letPathWrapOut dp du w) = pathSplit dp du w :=
  (split_wraps (letPathOut dp du) w).trans
    (congrArg (fun r => r.subs w) (split_letPathOut dp du))

/-- **The output at extracted parts.** -/
theorem split_pathOut {U : Ty s} (P : LetParts G Δ (.path p) u U) :
    split (pathOut P) = pathSplit P.init P.cont P.wraps :=
  split_letPathWrapOut P.init P.cont P.wraps

/-- **Reconstruction**: the plugged typing of the decomposition is the output. -/
theorem pathSplit_plug (dp : GTy G Δ (.path p) T) (du : GTy (G.cons T) Δ.lift u V.weaken)
    {U : Ty s} (w : Wraps G Δ V U) : (pathSplit dp du w).plug = letPathWrapOut dp du w :=
  (congrArg Split.plug (split_letPathWrapOut dp du w)).symm.trans
    (split_plug (letPathWrapOut dp du w))

/-- Its base term is the substituted base term of the continuation premise. -/
theorem pathSplit_base (dp : GTy G Δ (.path p) T) (du : GTy (G.cons T) Δ.lift u V.weaken)
    {U : Ty s} (w : Wraps G Δ V U) :
    (pathSplit dp du w).base = (split du).base.substPath p :=
  (subs_base _ w).trans (retype_base _ _)

/-- **A stopped continuation**: the stop at the whole wrapped output. -/
theorem pathSplit_stopped (hs : Stopped u) (dp : GTy G Δ (.path p) T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) {U : Ty s} (w : Wraps G Δ V U) :
    pathSplit dp du w = .stop (letPathWrapOut dp du w) :=
  (split_letPathWrapOut dp du w).symm.trans
    (split_stopped (letPathWrapOut dp du w) (stopped_subst hs (PathSubst.one p)))

/-- Before the comparisons of the `let`, the number of frames is that of the continuation
premise. -/
theorem pathBase_depth (dp : GTy G Δ (.path p) T) (du : GTy (G.cons T) Δ.lift u V.weaken) :
    (((split du).sb (PathSubst.one p) (GCtxSub.one_cons dp) (ClSub.one Δ p)).retype
        (Ty.weaken_substPath V p)).frames.depth
      = (split du).frames.depth :=
  (retype_depth (Ty.weaken_substPath V p)
      ((split du).sb (PathSubst.one p) (GCtxSub.one_cons dp) (ClSub.one Δ p))).trans
    (sbFrames_depth (PathSubst.one p) (GCtxSub.one_cons dp) (ClSub.one Δ p) (split du).frames)

/-- **A continuation `let` with a followed initializer**: the substituted hole type and base
term, the accepted substitution of the base typing, and as many frames. -/
theorem pathSplit_let {t₁ : Tm (s,x)} (hf : Follow t₁) {u₁ : Tm ((s,x),x)}
    (dp : GTy G Δ (.path p) T) (du : GTy (G.cons T) Δ.lift (.lett t₁ u₁) V.weaken) {U : Ty s}
    (w : Wraps G Δ V U) :
    (pathSplit dp du w).T = (split du).T.substPath p
      ∧ (pathSplit dp du w).base = (split du).base.substPath p
      ∧ HEq (pathSplit dp du w).typing (gsubst_tm dp (split du).typing)
      ∧ (pathSplit dp du w).frames.depth = (split du).frames.depth :=
  have hpos : 0 < (((split du).sb (PathSubst.one p) (GCtxSub.one_cons dp)
      (ClSub.one Δ p)).retype (Ty.weaken_substPath V p)).frames.depth :=
    (pathBase_depth dp du).symm ▸ split_depth_pos hf du
  ⟨(subs_pos _ hpos w).1.trans
      (retype_T (Ty.weaken_substPath V p)
        ((split du).sb (PathSubst.one p) (GCtxSub.one_cons dp) (ClSub.one Δ p))),
    pathSplit_base dp du w,
    (subs_pos _ hpos w).2.1.trans
      (retype_typing (Ty.weaken_substPath V p)
        ((split du).sb (PathSubst.one p) (GCtxSub.one_cons dp) (ClSub.one Δ p))),
    (subs_pos _ hpos w).2.2.trans (pathBase_depth dp du)⟩

/-- The certificate of the substituted base typing, from the certificate of the output. -/
theorem pathLet_base_tm {t₁ : Tm (s,x)} (hf : Follow t₁) {u₁ : Tm ((s,x),x)}
    (dp : GTy G Δ (.path p) T) (du : GTy (G.cons T) Δ.lift (.lett t₁ u₁) V.weaken) {U : Ty s}
    (w : Wraps G Δ V U) (hO : tmOK (letPathWrapOut dp du w)) :
    tmOK (gsubst_tm dp (split du).typing) := by
  have h₁ := ((split_tm_iff (letPathWrapOut dp du w)).mp hO).1
  rw [split_letPathWrapOut dp du w] at h₁
  exact (tmOK_heq (pathSplit_let hf dp du w).1 (pathSplit_let hf dp du w).2.1
    (pathSplit_let hf dp du w).2.2.1).mp h₁

end

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {hγ : GStoreTy γ G Δ}
  {p : Path s} {T V : Ty s}

/-! ## The witnesses for the output of a continuation `let` -/

/-- **A continuation `let` with a followed initializer**: a witness for the output is a
witness for the accepted substitution of the base typing of the continuation premise, and
conversely.  The conditions are those of that substituted typing. -/
def readyPathLet {t₁ : Tm (s,x)} (hf : Follow t₁) {u₁ : Tm ((s,x),x)}
    (dp : GTy G Δ (.path p) T) (du : GTy (G.cons T) Δ.lift (.lett t₁ u₁) V.weaken) {U : Ty s}
    (w : Wraps G Δ V U) (hO : tmOK (letPathWrapOut dp du w)) :
    (Ready hγ (gsubst_tm dp (split du).typing) (pathLet_base_tm hf dp du w hO)
        → Ready hγ (letPathWrapOut dp du w) hO)
      × (Ready hγ (letPathWrapOut dp du w) hO
        → Ready hγ (gsubst_tm dp (split du).typing) (pathLet_base_tm hf dp du w hO)) :=
  have hs : split (gsubst_tm dp (split du).typing) = .stop (gsubst_tm dp (split du).typing) :=
    split_stopped _ (stopped_subst (split_base_stopped du) (PathSubst.one p))
  have hT : (split (letPathWrapOut dp du w)).T = (split (gsubst_tm dp (split du).typing)).T :=
    (congrArg Split.T (split_letPathWrapOut dp du w)).trans
      ((pathSplit_let hf dp du w).1.trans (congrArg Split.T hs).symm)
  have hB : (split (letPathWrapOut dp du w)).base
      = (split (gsubst_tm dp (split du).typing)).base :=
    (congrArg Split.base (split_letPathWrapOut dp du w)).trans
      ((pathSplit_let hf dp du w).2.1.trans (congrArg Split.base hs).symm)
  have hTy : HEq (split (letPathWrapOut dp du w)).typing
      (split (gsubst_tm dp (split du).typing)).typing :=
    (typing_heq_of_eq (split_letPathWrapOut dp du w)).trans
      ((pathSplit_let hf dp du w).2.2.1.trans (typing_heq_of_eq hs).symm)
  ⟨Ready.move hT hB hTy, Ready.move hT.symm hB.symm hTy.symm⟩

end

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {t : Tm s} {U : Ty s}
  {hγ : GStoreTy γ G Δ} {d : GTy G Δ t U} {hd : tmOK d} {c' : PDot.Source.Conf}
  {ρ : Rename s c'.s}

/-! ## The returned record of the path-binding case -/

/-- **A followed continuation**: the split of the returned typing is the decomposition of the
output from the extracted continuation premise, under the computed frames of the input. -/
theorem stepOut_letPath_under (hf : fnOK hγ) {p : Path s} {u₀ : Tm (s,x)} (hfu : Follow u₀)
    (hb : (split d).base = .lett (.path p) u₀)
    (hI : imgOK (splitLet d hd hb).T (splitLet d hd hb).init)
    (hw : IsPath u₀ → (splitLet d hd hb).wraps.dcl) (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (split (stepOut hf (.letPath hb hI hw : Ready hγ d hd) hr).typing)
      ((pathSplit (splitLet d hd hb).init (splitLet d hd hb).cont
          (splitLet d hd hb).wraps).under (split d).frames) :=
  (stepOut_letPath_split hf hb hI hw hr).trans
    (heq_of_eq
      ((plugSplit_follow (follow_subst hfu (PathSubst.one p)) (pathOut (splitLet d hd hb))
          (split d).frames).trans
        (congrArg (fun r => r.under (split d).frames) (split_pathOut (splitLet d hd hb)))))

/-- **A continuation that is not followed**, a path or a value: the accepted decomposition of
GDOT-60 at the output and the view of the computed frames; the output is the stop of its own
decomposition. -/
theorem stepOut_letPath_term (hf : fnOK hγ) {p : Path s} {u₀ : Tm (s,x)} (hn : ¬ Follow u₀)
    (hb : (split d).base = .lett (.path p) u₀)
    (hI : imgOK (splitLet d hd hb).T (splitLet d hd hb).init)
    (hw : IsPath u₀ → (splitLet d hd hb).wraps.dcl) (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (split (stepOut hf (.letPath hb hI hw : Ready hγ d hd) hr).typing)
      (termSplit (pathOut (splitLet d hd hb)) (split d).frames.view) :=
  (stepOut_letPath_split hf hb hI hw hr).trans
    (heq_of_eq
      (plugSplit_term (not_follow_subst hn (PathSubst.one p)) (pathOut (splitLet d hd hb))
        (split d).frames))

/-- The certificate of the output alone, from the accepted certificate of the output in the
computed frames. -/
theorem pathOut_tm {p : Path s} {u₀ : Tm (s,x)} (hb : (split d).base = .lett (.path p) u₀)
    (hI : imgOK (splitLet d hd hb).T (splitLet d hd hb).init)
    (hw : IsPath u₀ → (splitLet d hd hb).wraps.dcl) : tmOK (pathOut (splitLet d hd hb)) :=
  ((plug_iff (split d).frames (pathOut (splitLet d hd hb))).mp (xpath_tm d hd hb hI hw)).1

/-- **A followed continuation**: a witness for the returned record is a witness for the
output alone, and conversely. -/
def nextPathFollow (hf : fnOK hγ) {p : Path s} {u₀ : Tm (s,x)} (hfu : Follow u₀)
    (hb : (split d).base = .lett (.path p) u₀)
    (hI : imgOK (splitLet d hd hb).T (splitLet d hd hb).init)
    (hw : IsPath u₀ → (splitLet d hd hb).wraps.dcl) (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    (Ready hγ (pathOut (splitLet d hd hb)) (pathOut_tm hb hI hw)
        → Next (stepOut hf (.letPath hb hI hw : Ready hγ d hd) hr))
      × (Next (stepOut hf (.letPath hb hI hw : Ready hγ d hd) hr)
        → Ready hγ (pathOut (splitLet d hd hb)) (pathOut_tm hb hI hw)) :=
  ⟨fun r =>
      (nextLetPath hf hb hI hw hr).1
        (readyUnder (follow_subst hfu (PathSubst.one p)) (pathOut (splitLet d hd hb))
          (pathOut_tm hb hI hw) (split d).frames (red_xpath d hd hb hI hw hr).2.2 r),
    fun r =>
      readyOf (follow_subst hfu (PathSubst.one p)) (pathOut (splitLet d hd hb))
        (pathOut_tm hb hI hw) (split d).frames (red_xpath d hd hb hI hw hr).2.2
        ((nextLetPath hf hb hI hw hr).2 r)⟩

/-- **A continuation `let` with a followed initializer**: a witness for the returned record is
a witness for the accepted substitution of the base typing of the extracted continuation
premise, and conversely. -/
def nextPathLet (hf : fnOK hγ) {p : Path s} {t₁ : Tm (s,x)} (hft : Follow t₁)
    {u₁ : Tm ((s,x),x)} (hb : (split d).base = .lett (.path p) (.lett t₁ u₁))
    (hI : imgOK (splitLet d hd hb).T (splitLet d hd hb).init)
    (hw : IsPath (.lett t₁ u₁) → (splitLet d hd hb).wraps.dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    (Ready hγ (gsubst_tm (splitLet d hd hb).init (split (splitLet d hd hb).cont).typing)
          (pathLet_base_tm hft (splitLet d hd hb).init (splitLet d hd hb).cont
            (splitLet d hd hb).wraps (pathOut_tm hb hI hw))
        → Next (stepOut hf (.letPath hb hI hw : Ready hγ d hd) hr))
      × (Next (stepOut hf (.letPath hb hI hw : Ready hγ d hd) hr)
        → Ready hγ (gsubst_tm (splitLet d hd hb).init (split (splitLet d hd hb).cont).typing)
          (pathLet_base_tm hft (splitLet d hd hb).init (splitLet d hd hb).cont
            (splitLet d hd hb).wraps (pathOut_tm hb hI hw))) :=
  ⟨fun r =>
      (nextPathFollow hf (u₀ := .lett t₁ u₁) trivial hb hI hw hr).1
        ((readyPathLet hft (splitLet d hd hb).init (splitLet d hd hb).cont
          (splitLet d hd hb).wraps (pathOut_tm hb hI hw)).1 r),
    fun r =>
      (readyPathLet hft (splitLet d hd hb).init (splitLet d hd hb).cont
          (splitLet d hd hb).wraps (pathOut_tm hb hI hw)).2
        ((nextPathFollow hf (u₀ := .lett t₁ u₁) trivial hb hI hw hr).2 r)⟩

/-- **A continuation that is a path**: every witness for the returned record has the
conditions that GDOT-60 locates at the output and the view of the computed frames. -/
theorem next_path_path (hf : fnOK hγ) {q : Path (s,x)} {p₀ : Path s}
    (hb : (split d).base = .lett (.path p₀) (.path q))
    (hI : imgOK (splitLet d hd hb).T (splitLet d hd hb).init)
    (hw : IsPath (.path q : Tm (s,x)) → (splitLet d hd hb).wraps.dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    Next (stepOut hf (.letPath hb hI hw : Ready hγ d hd) hr) →
      pathCond (p := q.subst (PathSubst.one p₀)) (pathOut (splitLet d hd hb))
        (split d).frames.view :=
  fun r =>
    ready_path_view (p := q.subst (PathSubst.one p₀)) (pathOut (splitLet d hd hb))
      (split d).frames.view (red_xpath d hd hb hI hw hr).2.2
      ((nextLetPath hf hb hI hw hr).2 r)

/-- The witness for the returned record, from those conditions. -/
def nextPathPath (hf : fnOK hγ) {q : Path (s,x)} {p₀ : Path s}
    (hb : (split d).base = .lett (.path p₀) (.path q))
    (hI : imgOK (splitLet d hd hb).T (splitLet d hd hb).init)
    (hw : IsPath (.path q : Tm (s,x)) → (splitLet d hd hb).wraps.dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ)
    (hc : pathCond (p := q.subst (PathSubst.one p₀)) (pathOut (splitLet d hd hb))
      (split d).frames.view) :
    Next (stepOut hf (.letPath hb hI hw : Ready hγ d hd) hr) :=
  (nextLetPath hf hb hI hw hr).1
    (readyPathView (p := q.subst (PathSubst.one p₀)) hγ (pathOut (splitLet d hd hb))
      (split d).frames.view (red_xpath d hd hb hI hw hr).2.2 hc)

/-- **A continuation that is a function value**: every witness for the returned record has the
conditions that GDOT-60 locates at the output, which is the substituted typing of the value
under the comparisons of the `let`, and the view of the computed frames. -/
theorem next_path_fn (hf : fnOK hγ) {S : Ty (s,x)} {b : Tm ((s,x),x)} {p₀ : Path s}
    (hb : (split d).base = .lett (.path p₀) (.val (.lam S b)))
    (hI : imgOK (splitLet d hd hb).T (splitLet d hd hb).init)
    (hw : IsPath (.val (.lam S b) : Tm (s,x)) → (splitLet d hd hb).wraps.dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    Next (stepOut hf (.letPath hb hI hw : Ready hγ d hd) hr) →
      fnCond (S := S.subst (PathSubst.one p₀)) (b := b.subst (PathSubst.one p₀).lift)
        (pathOut (splitLet d hd hb)) (split d).frames.view :=
  fun r =>
    ready_fn_view (S := S.subst (PathSubst.one p₀)) (b := b.subst (PathSubst.one p₀).lift)
      (pathOut (splitLet d hd hb)) (split d).frames.view (red_xpath d hd hb hI hw hr).2.2
      ((nextLetPath hf hb hI hw hr).2 r)

/-- The witness for the returned record, from those conditions. -/
def nextPathFn (hf : fnOK hγ) {S : Ty (s,x)} {b : Tm ((s,x),x)} {p₀ : Path s}
    (hb : (split d).base = .lett (.path p₀) (.val (.lam S b)))
    (hI : imgOK (splitLet d hd hb).T (splitLet d hd hb).init)
    (hw : IsPath (.val (.lam S b) : Tm (s,x)) → (splitLet d hd hb).wraps.dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ)
    (hc : fnCond (S := S.subst (PathSubst.one p₀)) (b := b.subst (PathSubst.one p₀).lift)
      (pathOut (splitLet d hd hb)) (split d).frames.view) :
    Next (stepOut hf (.letPath hb hI hw : Ready hγ d hd) hr) :=
  (nextLetPath hf hb hI hw hr).1
    (readyFnView (S := S.subst (PathSubst.one p₀)) (b := b.subst (PathSubst.one p₀).lift) hγ
      (pathOut (splitLet d hd hb)) (split d).frames.view (red_xpath d hd hb hI hw hr).2.2 hc)

end

end PathDecomp

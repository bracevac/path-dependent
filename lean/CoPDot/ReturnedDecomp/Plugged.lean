import ReturnedDecomp.Compose

/-!
# The computed decomposition of a typing plugged into a stack (GDOT-60, new)

For an arbitrary typing `o : t' : T` and an arbitrary stack `fs : Frames G Δ T U`, **the value
of the accepted `split` at `fs.plug o`**, as an equation of `Split` records.  No certificate is
assumed; the typing `o` is kept as it is, with every comparison in it.

```text
split (fs.plug o) = plugSplit o fs

t' an application or a `let`      (split o).under fs :   the hole type, base and base typing of
                                  split o;   the frames of split o, then fs
t' a path or a value, fs empty    Split.stop o
t' a path or a value,             hole type T₁,   base term  let z = t' in u,
  fs = cons du w rest             base typing  w.app (ty_let o du),   frames  rest
```

* `Split.wrap`, `split_wraps_let`: the split of a `let` with a followed initializer under a
  list of wrappers is the split of the initializer typing with one more outer frame, which
  has the actual continuation premise and that list, in its order.  By the accepted
  `split_let` and `split_sub`.
* `Split.under`, `split_plug_follow`: **a followed result** (`Follow t'`).  `Follow` is about
  a term as the initializer of an enclosing `let`; it is not the negation of `Stopped`.  An
  application, and a `let` of a path or of a value, are stopped terms and are followed: the
  split of such an `o` is the stop at `o`, which becomes the base under all of `fs`.  A `let`
  with a followed initializer contributes its own frames below `fs`: they are not skipped.
  `under_plug`: the plugged typing of `r.under fs` is `fs.plug r.plug`.
* `split_plug_cons`: **a result that is not followed, under a first frame**.  The first frame
  becomes part of the new stopped base: the `let` of that frame with `o` as initializer
  typing, the first continuation premise and the first wrappers.  The remaining computed
  stack is `rest`, which may be empty.
* `split_plug_view`, `termSplit`: the same by the view of the stack, with the empty case
  `Split.stop o`.
* `plugSplit`, `split_plug_eq`: the one equation, by cases on the term of `o` and on the view
  of the stack.  `plugSplit_follow`, `plugSplit_term`, `plugSplit_nil`, `plugSplit_cons`: its
  values.  `plugSplit_plug`: its plugged typing is `fs.plug o`.
* Components: `plug_follow_T`, `plug_follow_base`, `plug_follow_typing`, `plug_follow_frames`,
  `plug_follow_depth`; `plug_cons_T`, `plug_cons_base`, `plug_cons_typing`, `plug_cons_frames`,
  `plug_cons_baseAt`; at a path and at a value `split_cons_path`, `split_cons_val`,
  `split_nil_path`, `split_nil_val`.

A literal is a value, so it occurs in these equations.  They give no certificate for it and no
step.
-/

namespace ReturnedDecomp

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

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-! ## The policy under a stack -/

/-- A term that is not followed is a stopped term. -/
theorem stopped_of_not_follow : {t : Tm s} → ¬ Follow t → Stopped t
  | .path _, _ => trivial
  | .val _, _ => trivial
  | .app _ _, h => False.elim (h trivial)
  | .lett _ _, h => False.elim (h trivial)

/-- A term that is not followed is a path or a value. -/
theorem not_follow_iff (t : Tm s) : ¬ Follow t ↔ (∃ p, t = .path p) ∨ (∃ v, t = .val v) :=
  match t with
  | .path p => ⟨fun _ => .inl ⟨p, rfl⟩, fun _ h => h⟩
  | .val v => ⟨fun _ => .inr ⟨v, rfl⟩, fun _ h => h⟩
  | .app _ _ =>
      ⟨fun h => False.elim (h trivial),
        fun h => h.elim (fun ⟨_, e⟩ => nomatch e) (fun ⟨_, e⟩ => nomatch e)⟩
  | .lett _ _ =>
      ⟨fun h => False.elim (h trivial),
        fun h => h.elim (fun ⟨_, e⟩ => nomatch e) (fun ⟨_, e⟩ => nomatch e)⟩

/-- **A followed term stays followed under any stack.** -/
theorem tm_follow {T : Ty s} :
    {U : Ty s} → (fs : Frames G Δ T U) → {t : Tm s} → Follow t → Follow (fs.tm t)
  | _, .nil, _, h => h
  | _, .snoc _ _ _, _, _ => trivial

/-- **Under a stack with a first frame every term is followed.** -/
theorem cons_tm_follow {T W T₁ : Ty s} {u : Tm (s,x)} (du : GTy (G.cons T) Δ.lift u W.weaken)
    (w : Wraps G Δ W T₁) :
    {U : Ty s} → (rest : Frames G Δ T₁ U) → (t : Tm s) → Follow ((Frames.cons du w rest).tm t)
  | _, .nil, _ => trivial
  | _, .snoc _ _ _, _ => trivial

/-! ## Wrappers around a `let` with a followed initializer -/

/-- **One more outer frame with its wrappers**: the continuation premise and the list. -/
def _root_.LetDecomp.Split.wrap {t : Tm s} {T' : Ty s} (r : Split G Δ t T') {u : Tm (s,x)}
    {W U : Ty s} (du : GTy (G.cons T') Δ.lift u W.weaken) (w : Wraps G Δ W U) :
    Split G Δ (.lett t u) U :=
  ⟨r.T, r.base, r.typing, .snoc r.frames du w, congrArg (fun z => Tm.lett z u) r.tm_eq⟩

/-- With no wrapper it is the accepted `Split.frame`. -/
theorem wrap_nil {t : Tm s} {T' : Ty s} (r : Split G Δ t T') {u : Tm (s,x)} {W : Ty s}
    (du : GTy (G.cons T') Δ.lift u W.weaken) : r.wrap du .nil = r.frame du := rfl

/-- One more wrapper is the accepted `Split.sub`. -/
theorem wrap_snoc {t : Tm s} {T' : Ty s} (r : Split G Δ t T') {u : Tm (s,x)} {W U U' : Ty s}
    (du : GTy (G.cons T') Δ.lift u W.weaken) (w : Wraps G Δ W U) (c : GSub G Δ U U') :
    r.wrap du (.snoc w c) = (r.wrap du w).sub c := rfl

/-- **The split of a `let` with a followed initializer under wrappers**: the split of the
initializer typing, with one more outer frame that has the actual continuation premise and
the wrappers in their order. -/
theorem split_wraps_let {t₁ : Tm s} (hf : Follow t₁) {T' : Ty s} (d₁ : GTy G Δ t₁ T')
    {u : Tm (s,x)} {W : Ty s} (du : GTy (G.cons T') Δ.lift u W.weaken) :
    {U : Ty s} → (w : Wraps G Δ W U) →
      split (w.app (.ty_let d₁ du)) = (split d₁).wrap du w
  | _, .nil => split_let hf d₁ du
  | _, .snoc w c =>
      (split_sub hf (w.app (.ty_let d₁ du)) c).trans
        (congrArg (fun r => r.sub c) (split_wraps_let hf d₁ du w))

/-! ## A decomposition under further outer frames -/

/-- **A decomposition under further outer frames**: the same hole type, base term and base
typing; its frames, then the outer ones. -/
def _root_.LetDecomp.Split.under {t' : Tm s} {T : Ty s} (r : Split G Δ t' T) {U : Ty s}
    (fs : Frames G Δ T U) : Split G Δ (fs.tm t') U :=
  ⟨r.T, r.base, r.typing, r.frames.append fs,
    (append_tm r.frames fs r.base).trans (congrArg fs.tm r.tm_eq)⟩

theorem under_nil {t' : Tm s} {T : Ty s} (r : Split G Δ t' T) : r.under .nil = r := rfl

/-- One more outer frame of the stack is one more outer frame of the result. -/
theorem under_snoc {t' : Tm s} {T T' W U : Ty s} {u : Tm (s,x)} (r : Split G Δ t' T)
    (fs : Frames G Δ T T') (du : GTy (G.cons T') Δ.lift u W.weaken) (w : Wraps G Δ W U) :
    r.under (.snoc fs du w) = (r.under fs).wrap du w := rfl

/-- **Its plugged typing**: the plugged typing of the decomposition, plugged into the outer
frames. -/
theorem under_plug {t' : Tm s} {T U : Ty s} (r : Split G Δ t' T) (fs : Frames G Δ T U) :
    (r.under fs).plug = fs.plug r.plug := by
  obtain ⟨T₀, b, d₀, fs₀, h⟩ := r
  subst h
  exact append_plug_cast fs₀ fs d₀

/-- The stop at a typing, under a stack: that typing as base, the stack as frames. -/
theorem stop_under {t' : Tm s} {T U : Ty s} (o : GTy G Δ t' T) (fs : Frames G Δ T U) :
    (Split.stop o).under fs
      = ⟨T, t', o, (Frames.nil : Frames G Δ T T).append fs, append_tm .nil fs t'⟩ := rfl

/-! ## A followed result -/

/-- **A followed result under a stack**: the base and the base typing of its own split; its
own frames, then the stack. -/
theorem split_plug_follow {t' : Tm s} (hf : Follow t') {T : Ty s} (o : GTy G Δ t' T) :
    {U : Ty s} → (fs : Frames G Δ T U) → split (fs.plug o) = (split o).under fs
  | _, .nil => rfl
  | _, .snoc fs du w =>
      (split_wraps_let (tm_follow fs hf) (fs.plug o) du w).trans
        (congrArg (fun r => r.wrap du w) (split_plug_follow hf o fs))

/-! ## A result that is not followed -/

/-- **A result that is not followed, under a first frame**: the base is the `let` of the first
frame, typed by the `let` rule on the result typing and the first continuation premise, under
the first wrappers; the frames are the rest. -/
theorem split_plug_cons {t' : Tm s} (hn : ¬ Follow t') {T W T₁ : Ty s} (o : GTy G Δ t' T)
    {u : Tm (s,x)} (du : GTy (G.cons T) Δ.lift u W.weaken) (w : Wraps G Δ W T₁) :
    {U : Ty s} → (rest : Frames G Δ T₁ U) →
      split ((Frames.cons du w rest).plug o)
        = ⟨T₁, .lett t' u, w.app (.ty_let o du), rest, (cons_tm du w rest t').symm⟩
  | _, .nil => split_stopped (w.app (.ty_let o du)) hn
  | _, .snoc rest du' w' =>
      (split_wraps_let (cons_tm_follow du w rest t') ((Frames.cons du w rest).plug o) du'
          w').trans
        (congrArg (fun r => r.wrap du' w') (split_plug_cons hn o du w rest))

/-- **The decomposition of a result that is not followed**, from the view of the stack. -/
def termSplit {t' : Tm s} {T : Ty s} (o : GTy G Δ t' T) :
    {U : Ty s} → {fs : Frames G Δ T U} → View fs → Split G Δ (fs.tm t') U
  | _, _, .nil => .stop o
  | _, _, .cons (u := u) du w rest =>
      ⟨_, .lett t' u, w.app (.ty_let o du), rest, (cons_tm du w rest t').symm⟩

/-- **A result that is not followed, under any stack**: by the view of the stack. -/
theorem split_plug_view {t' : Tm s} (hn : ¬ Follow t') {T : Ty s} (o : GTy G Δ t' T) :
    {U : Ty s} → {fs : Frames G Δ T U} → (v : View fs) → split (fs.plug o) = termSplit o v
  | _, _, .nil => split_stopped o (stopped_of_not_follow hn)
  | _, _, .cons du w rest => split_plug_cons hn o du w rest

/-! ## The one equation -/

/-- **The decomposition of a typing plugged into a stack**, from the typing and the stack. -/
def plugSplit : {t' : Tm s} → {T : Ty s} → GTy G Δ t' T → {U : Ty s} →
    (fs : Frames G Δ T U) → Split G Δ (fs.tm t') U
  | .app _ _, _, o, _, fs => (split o).under fs
  | .lett _ _, _, o, _, fs => (split o).under fs
  | .path _, _, o, _, fs => termSplit o fs.view
  | .val _, _, o, _, fs => termSplit o fs.view

/-- **The computed decomposition of a plugged typing**, for every typing and every stack. -/
theorem split_plug_eq : {t' : Tm s} → {T : Ty s} → (o : GTy G Δ t' T) → {U : Ty s} →
    (fs : Frames G Δ T U) → split (fs.plug o) = plugSplit o fs
  | .app p q, _, o, _, fs => split_plug_follow (t' := .app p q) trivial o fs
  | .lett t₁ u, _, o, _, fs => split_plug_follow (t' := .lett t₁ u) trivial o fs
  | .path p, _, o, _, fs => split_plug_view (t' := .path p) (fun h => h) o fs.view
  | .val v, _, o, _, fs => split_plug_view (t' := .val v) (fun h => h) o fs.view

/-- At a followed result. -/
theorem plugSplit_follow : {t' : Tm s} → Follow t' → {T : Ty s} → (o : GTy G Δ t' T) →
    {U : Ty s} → (fs : Frames G Δ T U) → plugSplit o fs = (split o).under fs
  | .app _ _, _, _, _, _, _ => rfl
  | .lett _ _, _, _, _, _, _ => rfl
  | .path _, h, _, _, _, _ => False.elim h
  | .val _, h, _, _, _, _ => False.elim h

/-- At a result that is not followed. -/
theorem plugSplit_term : {t' : Tm s} → ¬ Follow t' → {T : Ty s} → (o : GTy G Δ t' T) →
    {U : Ty s} → (fs : Frames G Δ T U) → plugSplit o fs = termSplit o fs.view
  | .app _ _, h, _, _, _, _ => False.elim (h trivial)
  | .lett _ _, h, _, _, _, _ => False.elim (h trivial)
  | .path _, _, _, _, _, _ => rfl
  | .val _, _, _, _, _, _ => rfl

/-- **A result that is not followed, under the empty stack**: the stop at the result. -/
theorem plugSplit_nil {t' : Tm s} (hn : ¬ Follow t') {T : Ty s} (o : GTy G Δ t' T) :
    plugSplit o (Frames.nil : Frames G Δ T T) = .stop o :=
  plugSplit_term hn o .nil

/-- **A result that is not followed, under a first frame.** -/
theorem plugSplit_cons {t' : Tm s} (hn : ¬ Follow t') {T W T₁ U : Ty s} (o : GTy G Δ t' T)
    {u : Tm (s,x)} (du : GTy (G.cons T) Δ.lift u W.weaken) (w : Wraps G Δ W T₁)
    (rest : Frames G Δ T₁ U) :
    plugSplit o (Frames.cons du w rest)
      = ⟨T₁, .lett t' u, w.app (.ty_let o du), rest, (cons_tm du w rest t').symm⟩ :=
  (plugSplit_term hn o (Frames.cons du w rest)).trans
    (congrArg (termSplit o) (view_cons du w rest))

/-- **Reconstruction**: the plugged typing of the decomposition is the plugged typing. -/
theorem plugSplit_plug {t' : Tm s} {T U : Ty s} (o : GTy G Δ t' T) (fs : Frames G Δ T U) :
    (plugSplit o fs).plug = fs.plug o :=
  (congrArg Split.plug (split_plug_eq o fs)).symm.trans (split_plug (fs.plug o))

/-! ## The components at a followed result -/

variable {t' : Tm s} {T U : Ty s}

/-- The hole type is that of the split of the result. -/
theorem plug_follow_T (hf : Follow t') (o : GTy G Δ t' T) (fs : Frames G Δ T U) :
    (split (fs.plug o)).T = (split o).T :=
  congrArg Split.T (split_plug_follow hf o fs)

/-- The base term is that of the split of the result. -/
theorem plug_follow_base (hf : Follow t') (o : GTy G Δ t' T) (fs : Frames G Δ T U) :
    (split (fs.plug o)).base = (split o).base :=
  congrArg Split.base (split_plug_follow hf o fs)

/-- **The base typing is that of the split of the result.** -/
theorem plug_follow_typing (hf : Follow t') (o : GTy G Δ t' T) (fs : Frames G Δ T U) :
    HEq (split (fs.plug o)).typing (split o).typing := by
  rw [split_plug_follow hf o fs]
  exact HEq.rfl

/-- **The frames are those of the split of the result, then the stack.** -/
theorem plug_follow_frames (hf : Follow t') (o : GTy G Δ t' T) (fs : Frames G Δ T U) :
    HEq (split (fs.plug o)).frames ((split o).frames.append fs) := by
  rw [split_plug_follow hf o fs]
  exact HEq.rfl

/-- The number of frames: those of the result and those of the stack. -/
theorem plug_follow_depth (hf : Follow t') (o : GTy G Δ t' T) (fs : Frames G Δ T U) :
    (split (fs.plug o)).frames.depth = (split o).frames.depth + fs.depth := by
  rw [split_plug_follow hf o fs]
  exact append_depth (split o).frames fs

/-! ## The components at a result that is not followed, under a first frame -/

variable {W T₁ : Ty s} {u : Tm (s,x)}

/-- The hole type is the type that the first wrappers end at. -/
theorem plug_cons_T (hn : ¬ Follow t') (o : GTy G Δ t' T)
    (du : GTy (G.cons T) Δ.lift u W.weaken) (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ U) :
    (split ((Frames.cons du w rest).plug o)).T = T₁ :=
  congrArg Split.T (split_plug_cons hn o du w rest)

/-- **The base term is the `let` of the first frame.** -/
theorem plug_cons_base (hn : ¬ Follow t') (o : GTy G Δ t' T)
    (du : GTy (G.cons T) Δ.lift u W.weaken) (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ U) :
    (split ((Frames.cons du w rest).plug o)).base = .lett t' u :=
  congrArg Split.base (split_plug_cons hn o du w rest)

/-- **The base typing**: the `let` rule on the result typing and the first continuation
premise, under the first wrappers. -/
theorem plug_cons_typing (hn : ¬ Follow t') (o : GTy G Δ t' T)
    (du : GTy (G.cons T) Δ.lift u W.weaken) (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ U) :
    HEq (split ((Frames.cons du w rest).plug o)).typing (w.app (.ty_let o du)) := by
  rw [split_plug_cons hn o du w rest]

/-- **The frames are the rest.** -/
theorem plug_cons_frames (hn : ¬ Follow t') (o : GTy G Δ t' T)
    (du : GTy (G.cons T) Δ.lift u W.weaken) (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ U) :
    HEq (split ((Frames.cons du w rest).plug o)).frames rest := by
  rw [split_plug_cons hn o du w rest]

/-- The base typing at the named `let`. -/
theorem plug_cons_baseAt (hn : ¬ Follow t') (o : GTy G Δ t' T)
    (du : GTy (G.cons T) Δ.lift u W.weaken) (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ U)
    (hb : (split ((Frames.cons du w rest).plug o)).base = .lett t' u) :
    HEq ((split ((Frames.cons du w rest).plug o)).baseAt hb) (w.app (.ty_let o du)) :=
  (gtm_cast_heq hb _).trans (plug_cons_typing hn o du w rest)

/-! ## At a path and at a value -/

/-- **A returned path typing under a first frame**: the base is a `let` of that path. -/
theorem split_cons_path {p : Path s} (o : GTy G Δ (.path p) T)
    (du : GTy (G.cons T) Δ.lift u W.weaken) (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ U) :
    split ((Frames.cons du w rest).plug o)
      = ⟨T₁, .lett (.path p) u, w.app (.ty_let o du), rest, (cons_tm du w rest _).symm⟩ :=
  split_plug_cons (t' := .path p) (fun h => h) o du w rest

/-- **A returned value typing under a first frame**: the base is a `let` of that value, with
the actual typing of the value, the comparisons around its introduction included. -/
theorem split_cons_val {v : Val s} (o : GTy G Δ (.val v) T)
    (du : GTy (G.cons T) Δ.lift u W.weaken) (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ U) :
    split ((Frames.cons du w rest).plug o)
      = ⟨T₁, .lett (.val v) u, w.app (.ty_let o du), rest, (cons_tm du w rest _).symm⟩ :=
  split_plug_cons (t' := .val v) (fun h => h) o du w rest

/-- **A returned path typing under the empty stack**: the stop at it, no frame. -/
theorem split_nil_path {p : Path s} (o : GTy G Δ (.path p) T) :
    split ((Frames.nil : Frames G Δ T T).plug o) = .stop o :=
  split_path o

/-- A returned value typing under the empty stack: the stop at it, no frame. -/
theorem split_nil_val {v : Val s} (o : GTy G Δ (.val v) T) :
    split ((Frames.nil : Frames G Δ T T).plug o) = .stop o :=
  split_val o

end

end ReturnedDecomp

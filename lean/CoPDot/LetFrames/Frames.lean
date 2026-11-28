import LetAlloc.Boundary

/-!
# Finite stacks of `let` frames (GDOT-55, new)

**A frame** in the ambient context `G` and claims `Δ`: a continuation premise and the wrappers
around its `let`,

```text
du : u : V↑          under z : T
w  : Wraps V U
frame at d = w.app (ty_let d du)          d : t : T
```

**A stack** (`Frames G Δ T U`): a finite sequence of frames from the hole type `T` to the
result type `U`.  **The innermost frame is first; an outer frame is added last**:

```text
plug nil d = d          plug (snoc fs du w) d = w.app (ty_let (plug fs d) du)
```

* **All frames are in the same `G` and `Δ`.**  The binder of a `let` scopes its continuation,
  not its initializer; so the hole of a stack of initializers is in the ambient context, and a
  longer stack does not extend it.  Each stored continuation premise has its own extension of
  the ambient context by one variable, its own binder.
* The data are the continuation premises and the comparisons themselves.  No function on
  derivations is stored.
* `Frames.tm`: the same on terms; `Frames.plug` types `fs.tm t` (its term index is that term);
  `tm_nil`, `tm_snoc`, `plug_nil`, `plug_snoc`, `plug_one`.

**The certificate** (`Frames.ok`, `plug_iff`).  `fs.ok`: every stored continuation premise is
certified; nothing is said of the comparisons.  For every stack, the empty one included,

```text
tmOK (fs.plug d)  ↔  tmOK d ∧ fs.ok
```

by `let_init_input` (GDOT-53) at each frame.  So the certificate of a plugged input gives the
certificate of the base input and those of the frames.  `plug_out_tm`: a certified typing of
another term at the hole type, in the frames of a certified plugged input.  `plug_not_tm`: an
uncertified typing at the hole stays uncertified under any stack.

**The renamed stack on terms** (`Frames.tmRen`): each continuation renamed by the lift of a
renaming `ρ`: one lift, for its own binder.  This is what the pinned rule `Red.red_let_tgt`
does at each frame (`frames_step`).  `tmRen_id`: at the identity renaming it is `fs.tm`.

**The stack weakened once** (`weakFrames W N`): for one new variable declared at `W` with
claims `N`, each frame by the accepted `weakCont W N` on its continuation premise and
`weakWraps W N` on its wrappers (GDOT-54, GDOT-51).  The ambient context becomes `G, h : W`,
the claims `Δ, N`, and the two end types are weakened once.  Every frame uses the same `W` and
`N`: a longer stack is not weakened more often.  The casts are those inside `weakCont`.

* `weakFrames_tm`: **the term of the weakened stack is the stack renamed by the weakening**,
  `(weakFrames W N fs).tm t = fs.tmRen Rename.succ t`.  So the weakened stack types the target
  of the pinned step at an allocation.
* `weakFrames_ok`: certified frames stay certified, by `weakCont_tm`.  **Forward only.**
* `weak_plug_iff`: the certificate of a plugged weakened stack is with the certificates of the
  *weakened* continuation premises.  `weak_plug_tm`: from certified original frames, any
  certified typing at the weakened hole type plugs into a certified typing.

**The pinned step through a stack.**

* `frames_step`: from a step of the hole with a renaming `ρ`, the step of the plugged term,
  with the same `ρ`, to the renamed stack around the new term: `Red.red_let_tgt` at each frame.
* `frames_det`: any step of the plugged term has that target and that renaming, by `Red.det`.
* `frames_step_id`, `frames_det_id`: for a step that keeps the signature and has the identity
  renaming, the frames are unchanged.
* `frames_step_succ`, `frames_det_succ`: for the allocation step, the target is the weakened
  stack around the continuation, the renaming is `Rename.succ`.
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

/-! ## The stack -/

/-- **A finite stack of `let` frames** in the ambient `G` and `Δ`, from the hole type `T` to the
result type.  The innermost frame is first; `snoc` adds an outer frame: a continuation premise
under its own binder, and the wrappers around its `let`. -/
inductive Frames {s : Sig} (G : Ctx s) (Δ : SCl s) (T : Ty s) : Ty s → Type where
  | nil : Frames G Δ T T
  | snoc {T' V U : Ty s} {u : Tm (s,x)} :
      Frames G Δ T T' → GTy (G.cons T') Δ.lift u V.weaken → Wraps G Δ V U → Frames G Δ T U

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- **The stack on terms**: `let z = ☐ in u` for each frame, the innermost first. -/
def Frames.tm {T : Ty s} : {U : Ty s} → Frames G Δ T U → Tm s → Tm s
  | _, .nil, t => t
  | _, .snoc (u := u) fs _ _, t => .lett (fs.tm t) u

/-- **The stack on typings**: at each frame, the `let` rule with the typing so far and the
continuation premise of the frame, under the wrappers of the frame. -/
def Frames.plug {T : Ty s} {t : Tm s} :
    {U : Ty s} → (fs : Frames G Δ T U) → GTy G Δ t T → GTy G Δ (fs.tm t) U
  | _, .nil, d => d
  | _, .snoc fs du w, d => w.app (.ty_let (fs.plug d) du)

/-- The number of frames. -/
def Frames.depth {T : Ty s} : {U : Ty s} → Frames G Δ T U → Nat
  | _, .nil => 0
  | _, .snoc fs _ _ => fs.depth + 1

/-- **Every stored continuation premise is certified.**  Nothing about the comparisons. -/
def Frames.ok {T : Ty s} : {U : Ty s} → Frames G Δ T U → Prop
  | _, .nil => True
  | _, .snoc fs du _ => fs.ok ∧ tmOK du

theorem tm_nil {T : Ty s} (t : Tm s) : (Frames.nil : Frames G Δ T T).tm t = t := rfl

theorem tm_snoc {T T' V U : Ty s} {u : Tm (s,x)} (fs : Frames G Δ T T')
    (du : GTy (G.cons T') Δ.lift u V.weaken) (w : Wraps G Δ V U) (t : Tm s) :
    (Frames.snoc fs du w).tm t = .lett (fs.tm t) u := rfl

/-- **The empty stack**: the typing itself. -/
theorem plug_nil {T : Ty s} {t : Tm s} (d : GTy G Δ t T) :
    (Frames.nil : Frames G Δ T T).plug d = d := rfl

/-- **One more outer frame.** -/
theorem plug_snoc {T T' V U : Ty s} {u : Tm (s,x)} {t : Tm s} (fs : Frames G Δ T T')
    (du : GTy (G.cons T') Δ.lift u V.weaken) (w : Wraps G Δ V U) (d : GTy G Δ t T) :
    (Frames.snoc fs du w).plug d = w.app (.ty_let (fs.plug d) du) := rfl

/-- **One frame**: the outer output of GDOT-53. -/
theorem plug_one {T V U : Ty s} {u : Tm (s,x)} {t : Tm s}
    (du : GTy (G.cons T) Δ.lift u V.weaken) (w : Wraps G Δ V U) (d : GTy G Δ t T) :
    (Frames.snoc .nil du w).plug d = letInitOut d du w := rfl

theorem ok_nil {T : Ty s} : (Frames.nil : Frames G Δ T T).ok := trivial

theorem ok_snoc {T T' V U : Ty s} {u : Tm (s,x)} (fs : Frames G Δ T T')
    (du : GTy (G.cons T') Δ.lift u V.weaken) (w : Wraps G Δ V U) :
    (Frames.snoc fs du w).ok ↔ fs.ok ∧ tmOK du := Iff.rfl

/-! ## The certificate of a plugged typing -/

/-- **The certificate of a plugged typing**: that of the typing at the hole, and those of the
continuation premises of the frames. -/
theorem plug_iff {T : Ty s} {t : Tm s} :
    {U : Ty s} → (fs : Frames G Δ T U) → (d : GTy G Δ t T) →
      (tmOK (fs.plug d) ↔ tmOK d ∧ fs.ok)
  | _, .nil, _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  | _, .snoc fs du w, d =>
      ⟨fun h =>
          ⟨((plug_iff fs d).mp ((let_init_input (fs.plug d) du w).mp h).1).1,
            ((plug_iff fs d).mp ((let_init_input (fs.plug d) du w).mp h).1).2,
            ((let_init_input (fs.plug d) du w).mp h).2⟩,
        fun h =>
          (let_init_input (fs.plug d) du w).mpr ⟨(plug_iff fs d).mpr ⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-- **A certified typing at the hole, in the frames of a certified plugged input.** -/
theorem plug_out_tm {T U : Ty s} {t t' : Tm s} (fs : Frames G Δ T U) (d : GTy G Δ t T)
    (out : GTy G Δ t' T) (hd : tmOK (fs.plug d)) (ho : tmOK out) : tmOK (fs.plug out) :=
  (plug_iff fs out).mpr ⟨ho, ((plug_iff fs d).mp hd).2⟩

/-- **Given a certified plugged input, the plugged output is certified exactly when the output
at the hole is.** -/
theorem plug_out_iff {T U : Ty s} {t t' : Tm s} (fs : Frames G Δ T U) (d : GTy G Δ t T)
    (out : GTy G Δ t' T) (hd : tmOK (fs.plug d)) : tmOK (fs.plug out) ↔ tmOK out :=
  ⟨fun h => ((plug_iff fs out).mp h).1, fun h => plug_out_tm fs d out hd h⟩

/-- **An uncertified typing at the hole stays uncertified under any stack.** -/
theorem plug_not_tm {T U : Ty s} {t : Tm s} (fs : Frames G Δ T U) (d : GTy G Δ t T)
    (h : ¬ tmOK d) : ¬ tmOK (fs.plug d) :=
  fun hp => h ((plug_iff fs d).mp hp).1

/-! ## The renamed stack on terms -/

/-- **The stack with each continuation renamed by the lift of a renaming**: one lift, for the
binder of that continuation. -/
def Frames.tmRen {T : Ty s} {s' : Sig} (ρ : Rename s s') :
    {U : Ty s} → Frames G Δ T U → Tm s' → Tm s'
  | _, .nil, t => t
  | _, .snoc (u := u) fs _ _, t => .lett (fs.tmRen ρ t) (u.rename ρ.lift)

/-- **At the identity renaming the stack is unchanged.** -/
theorem tmRen_id {T : Ty s} :
    {U : Ty s} → (fs : Frames G Δ T U) → (t : Tm s) → fs.tmRen Rename.id t = fs.tm t
  | _, .nil, _ => rfl
  | _, .snoc (u := u) fs _ _, t => by
      show Tm.lett (fs.tmRen Rename.id t) (u.rename (Rename.id : Rename s s).lift)
        = Tm.lett (fs.tm t) u
      rw [tmRen_id fs t, rename_lift_id]

/-! ## The stack weakened once -/

/-- **The stack under one new variable**: each continuation premise by `weakCont`, each
sequence of wrappers by `weakWraps`, with the same declaration and claims at every frame. -/
def weakFrames (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {T : Ty s} : {U : Ty s} → Frames G Δ T U → Frames (G.cons W) (Δ.cons N) T.weaken U.weaken
  | _, .nil => .nil
  | _, .snoc fs du w => .snoc (weakFrames W N fs) (weakCont W N du) (weakWraps W N w)

theorem weakFrames_nil (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {T : Ty s} : weakFrames W N (Frames.nil : Frames G Δ T T) = .nil := rfl

theorem weakFrames_snoc (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {T T' V U : Ty s} {u : Tm (s,x)} (fs : Frames G Δ T T')
    (du : GTy (G.cons T') Δ.lift u V.weaken) (w : Wraps G Δ V U) :
    weakFrames W N (.snoc fs du w)
      = .snoc (weakFrames W N fs) (weakCont W N du) (weakWraps W N w) := rfl

/-- **The term of the weakened stack is the stack renamed by the weakening.** -/
theorem weakFrames_tm (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {T : Ty s} :
    {U : Ty s} → (fs : Frames G Δ T U) → (t : Tm (s,x)) →
      (weakFrames W N fs).tm t = fs.tmRen (Rename.succ (k := .var)) t
  | _, .nil, _ => rfl
  | _, .snoc (u := u) fs _ _, t =>
      congrArg (fun z => Tm.lett z (u.rename (Rename.succ (k := .var)).lift))
        (weakFrames_tm W N fs t)

/-- **Certified frames stay certified under weakening.**  Forward only. -/
theorem weakFrames_ok (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {T : Ty s} : {U : Ty s} → (fs : Frames G Δ T U) → fs.ok → (weakFrames W N fs).ok
  | _, .nil, _ => trivial
  | _, .snoc fs du _, h => ⟨weakFrames_ok W N fs h.1, weakCont_tm W N du h.2⟩

/-- **The certificate of a typing plugged into a weakened stack**: with the certificates of the
weakened continuation premises. -/
theorem weak_plug_iff (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {T U : Ty s} (fs : Frames G Δ T U) {t : Tm (s,x)}
    (d : GTy (G.cons W) (Δ.cons N) t T.weaken) :
    tmOK ((weakFrames W N fs).plug d) ↔ tmOK d ∧ (weakFrames W N fs).ok :=
  plug_iff (weakFrames W N fs) d

/-- **From certified original frames**: a certified typing at the weakened hole type plugs
into a certified typing. -/
theorem weak_plug_tm (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {T U : Ty s} (fs : Frames G Δ T U) (hfs : fs.ok) {t : Tm (s,x)}
    (d : GTy (G.cons W) (Δ.cons N) t T.weaken) (hd : tmOK d) :
    tmOK ((weakFrames W N fs).plug d) :=
  (weak_plug_iff W N fs d).mpr ⟨hd, weakFrames_ok W N fs hfs⟩

/-- **Given certified original frames, the plugged typing is certified exactly when the typing
at the hole is.** -/
theorem weak_plug_out_iff (W : Ty s)
    (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) {T U : Ty s}
    (fs : Frames G Δ T U) (hfs : fs.ok) {t : Tm (s,x)}
    (d : GTy (G.cons W) (Δ.cons N) t T.weaken) :
    tmOK ((weakFrames W N fs).plug d) ↔ tmOK d :=
  ⟨fun h => ((weak_plug_iff W N fs d).mp h).1, fun h => weak_plug_tm W N fs hfs d h⟩

/-! ## The pinned step through a stack -/

/-- **The step of a plugged term**, from a step of the hole: `Red.red_let_tgt` at each frame,
with the renaming of the inner step and each continuation renamed by its lift. -/
theorem frames_step {T : Ty s} {γ : Store s} {t₀ : Tm s} {s' : Sig} {γ' : Store s'}
    {t₀' : Tm s'} {ρ : Rename s s'}
    (h : PDot.Source.Red ⟨s, γ, t₀⟩ ⟨s', γ', t₀'⟩ ρ) :
    {U : Ty s} → (fs : Frames G Δ T U) →
      PDot.Source.Red ⟨s, γ, fs.tm t₀⟩ ⟨s', γ', fs.tmRen ρ t₀'⟩ ρ
  | _, .nil => h
  | _, .snoc fs _ _ => .red_let_tgt (frames_step h fs)

/-- **Any step of the plugged term has that target and that renaming**, by the determinism of
the pinned reduction. -/
theorem frames_det {T U : Ty s} {γ : Store s} {t₀ : Tm s} {s' : Sig} {γ' : Store s'}
    {t₀' : Tm s'} {ρ : Rename s s'}
    (h : PDot.Source.Red ⟨s, γ, t₀⟩ ⟨s', γ', t₀'⟩ ρ) (fs : Frames G Δ T U)
    {c' : PDot.Source.Conf} {ρ' : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, fs.tm t₀⟩ c' ρ') :
    c' = ⟨s', γ', fs.tmRen ρ t₀'⟩ ∧ HEq ρ' ρ :=
  PDot.Source.Red.det hr (frames_step h fs)

/-- **A step with the identity renaming, through a stack**: the frames are unchanged. -/
theorem frames_step_id {T U : Ty s} {γ : Store s} {t₀ t₀' : Tm s}
    (h : PDot.Source.Red ⟨s, γ, t₀⟩ ⟨s, γ, t₀'⟩ Rename.id) (fs : Frames G Δ T U) :
    PDot.Source.Red ⟨s, γ, fs.tm t₀⟩ ⟨s, γ, fs.tm t₀'⟩ Rename.id := by
  have h' := frames_step h fs
  rw [tmRen_id] at h'
  exact h'

/-- Any step of the plugged term then has that target and the identity renaming. -/
theorem frames_det_id {T U : Ty s} {γ : Store s} {t₀ t₀' : Tm s}
    (h : PDot.Source.Red ⟨s, γ, t₀⟩ ⟨s, γ, t₀'⟩ Rename.id) (fs : Frames G Δ T U)
    {c' : PDot.Source.Conf} {ρ' : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, fs.tm t₀⟩ c' ρ') :
    c' = ⟨s, γ, fs.tm t₀'⟩ ∧ HEq ρ' (Rename.id : Rename s s) :=
  PDot.Source.Red.det hr (frames_step_id h fs)

/-- **The allocation step through a stack**: the target is the weakened stack around the
continuation, the renaming is the weakening. -/
theorem frames_step_succ (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {T U : Ty s} (γ : Store s) (v : Val s) (u₀ : Tm (s,x)) (fs : Frames G Δ T U) :
    PDot.Source.Red ⟨s, γ, fs.tm (.lett (.val v) u₀)⟩
      ⟨(s,x), γ.cons v, (weakFrames W N fs).tm u₀⟩ Rename.succ := by
  have h := frames_step (PDot.Source.Red.red_let_val (γ := γ) (v := v) (t := u₀)) fs
  rw [← weakFrames_tm W N fs u₀] at h
  exact h

/-- Any step of a plugged `let` of a value has that target and the weakening renaming. -/
theorem frames_det_succ (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {T U : Ty s} {γ : Store s} {v : Val s} {u₀ : Tm (s,x)} (fs : Frames G Δ T U)
    {c' : PDot.Source.Conf} {ρ' : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, fs.tm (.lett (.val v) u₀)⟩ c' ρ') :
    c' = ⟨(s,x), γ.cons v, (weakFrames W N fs).tm u₀⟩
      ∧ HEq ρ' (Rename.succ : Rename s (s,x)) :=
  PDot.Source.Red.det hr (frames_step_succ W N γ v u₀ fs)

end

end LetFrames

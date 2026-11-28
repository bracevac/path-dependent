import ConditionalStep.Checks

/-!
# Composition of stacks and the first frame (GDOT-60, new)

**Concatenation** (`Frames.append`).  For `inner : Frames G Δ V T` and `outer : Frames G Δ T U`,
the stack `inner.append outer : Frames G Δ V U` has the frames of `inner`, then those of
`outer`.  It is by recursion on `outer`: the frames of `outer` are put back in their order,
each with its own continuation premise and its own list of wrappers.

```text
inner.append nil = inner          inner.append (snoc fs du w) = snoc (inner.append fs) du w
```

* `append_tm`: on terms, `(inner.append outer).tm t = outer.tm (inner.tm t)`: plug `inner`
  first, then `outer`.
* `append_plug`: on typings, `(inner.append outer).plug d` is `outer.plug (inner.plug d)`, up
  to the term index (`HEq`); `append_plug_cast`: the same with the explicit transport along
  `append_tm`.
* `nil_append`, `append_ok`, `append_depth`, `append_conts`, `weakFrames_append`: the laws used
  later.  No other law of stacks is proved.

**The first frame** (`Frames.cons`).  `Frames.snoc` adds an outermost frame; the innermost
frame of a stack is under all its `snoc`s.  `Frames.cons du w rest` puts the frame `(du, w)`
*below* the stack `rest`: it is `(snoc nil du w).append rest`.

* `cons_tm`: `(cons du w rest).tm t = rest.tm (let z = t in u)`.
* `cons_plug`, `cons_plug_cast`: `(cons du w rest).plug d` is
  `rest.plug (w.app (ty_let d du))`, up to the term index.
* `cons_ok`, `plug_cons_iff`: the certificate of a typing plugged into such a stack is that of
  the typing, that of the first continuation premise and those of the rest.
* `weakFrames_cons`: the stack weakened once has the weakened first frame and the weakened
  rest.

**The view** (`View fs`, `Frames.view`).  A stack is empty, or it is `cons du w rest` for its
innermost frame `(du, w)` and the remaining outer frames `rest`.  `Frames.view fs : View fs`
computes this by structural recursion on the stack; the caller supplies nothing.

* The index of the view is the stack itself, so a case of the view *is* the reconstruction;
  `View.frames`, `view_frames` state it as an equation.
* `view_nil`, `view_cons`: the view of the empty stack and of a stack given as `cons du w rest`
  are those data.  So the first frame and the rest of a stack are determined.
* `view_snoc`: one more outer frame goes to the rest, or is the first frame of a stack that
  was empty.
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

/-! ## Concatenation -/

/-- **The frames of `inner`, then those of `outer`.** -/
def _root_.LetFrames.Frames.append {V T : Ty s} (inner : Frames G Δ V T) :
    {U : Ty s} → Frames G Δ T U → Frames G Δ V U
  | _, .nil => inner
  | _, .snoc fs du w => .snoc (inner.append fs) du w

theorem append_nil {V T : Ty s} (inner : Frames G Δ V T) : inner.append .nil = inner := rfl

theorem append_snoc {V T T' W U : Ty s} {u : Tm (s,x)} (inner : Frames G Δ V T)
    (fs : Frames G Δ T T') (du : GTy (G.cons T') Δ.lift u W.weaken) (w : Wraps G Δ W U) :
    inner.append (.snoc fs du w) = .snoc (inner.append fs) du w := rfl

/-- **The empty stack below a stack** is that stack. -/
theorem nil_append {T : Ty s} :
    {U : Ty s} → (fs : Frames G Δ T U) → (Frames.nil : Frames G Δ T T).append fs = fs
  | _, .nil => rfl
  | _, .snoc fs du w => congrArg (fun z => Frames.snoc z du w) (nil_append fs)

/-- **On terms**: `inner` is plugged first, then `outer`. -/
theorem append_tm {V T : Ty s} (inner : Frames G Δ V T) :
    {U : Ty s} → (outer : Frames G Δ T U) → (t : Tm s) →
      (inner.append outer).tm t = outer.tm (inner.tm t)
  | _, .nil, _ => rfl
  | _, .snoc (u := u) fs _ _, t => congrArg (fun z => Tm.lett z u) (append_tm inner fs t)

/-- One frame around heterogeneously equal typings of equal terms. -/
theorem frame_heq {T' W U : Ty s} {u : Tm (s,x)} (du : GTy (G.cons T') Δ.lift u W.weaken)
    (w : Wraps G Δ W U) {t₁ t₂ : Tm s} (h : t₁ = t₂) {d₁ : GTy G Δ t₁ T'}
    {d₂ : GTy G Δ t₂ T'} (hd : HEq d₁ d₂) :
    HEq (w.app (.ty_let d₁ du)) (w.app (.ty_let d₂ du)) := by
  subst h
  cases eq_of_heq hd
  exact HEq.rfl

/-- **On typings**: the typing plugged into `inner` and then into `outer`, up to the term
index.  Every continuation premise and every list of wrappers is the stored one. -/
theorem append_plug {V T : Ty s} (inner : Frames G Δ V T) {t : Tm s} (d : GTy G Δ t V) :
    {U : Ty s} → (outer : Frames G Δ T U) →
      HEq ((inner.append outer).plug d) (outer.plug (inner.plug d))
  | _, .nil => HEq.rfl
  | _, .snoc fs du w => frame_heq du w (append_tm inner fs t) (append_plug inner d fs)

/-- A typing moved along an equation of its term is that typing, heterogeneously. -/
theorem gtm_cast_heq {t t' : Tm s} {U : Ty s} (e : t = t') (d : GTy G Δ t U) :
    HEq (gtm_cast e rfl d) d := by
  subst e
  exact HEq.rfl

/-- **The same with the transport of the term index.** -/
theorem append_plug_cast {V T U : Ty s} (inner : Frames G Δ V T) (outer : Frames G Δ T U)
    {t : Tm s} (d : GTy G Δ t V) :
    gtm_cast (append_tm inner outer t) rfl ((inner.append outer).plug d)
      = outer.plug (inner.plug d) :=
  eq_of_heq ((gtm_cast_heq _ _).trans (append_plug inner d outer))

/-- **The certificates of the continuation premises**: those of both stacks. -/
theorem append_ok {V T : Ty s} (inner : Frames G Δ V T) :
    {U : Ty s} → (outer : Frames G Δ T U) → ((inner.append outer).ok ↔ inner.ok ∧ outer.ok)
  | _, .nil => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  | _, .snoc fs _ _ =>
      ⟨fun h => ⟨((append_ok inner fs).mp h.1).1, ((append_ok inner fs).mp h.1).2, h.2⟩,
        fun h => ⟨(append_ok inner fs).mpr ⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-- The number of frames. -/
theorem append_depth {V T : Ty s} (inner : Frames G Δ V T) :
    {U : Ty s} → (outer : Frames G Δ T U) →
      (inner.append outer).depth = inner.depth + outer.depth
  | _, .nil => rfl
  | _, .snoc fs _ _ => congrArg (· + 1) (append_depth inner fs)

/-- The continuation terms, the innermost first. -/
theorem append_conts {V T : Ty s} (inner : Frames G Δ V T) :
    {U : Ty s} → (outer : Frames G Δ T U) →
      (inner.append outer).conts = inner.conts ++ outer.conts
  | _, .nil => (List.append_nil _).symm
  | _, .snoc (u := u) fs _ _ => by
      show (inner.append fs).conts ++ [u] = inner.conts ++ (fs.conts ++ [u])
      rw [append_conts inner fs, List.append_assoc]

/-- **Weakening once is frame by frame**: the weakened concatenation is the concatenation of
the weakened stacks. -/
theorem weakFrames_append (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {V T : Ty s} (inner : Frames G Δ V T) :
    {U : Ty s} → (outer : Frames G Δ T U) →
      weakFrames W N (inner.append outer) = (weakFrames W N inner).append (weakFrames W N outer)
  | _, .nil => rfl
  | _, .snoc fs du w =>
      congrArg (fun z => Frames.snoc z (weakCont W N du) (weakWraps W N w))
        (weakFrames_append W N inner fs)

/-! ## A frame below a stack -/

/-- **The frame `(du, w)` below the stack `rest`**: the innermost frame of the result. -/
def _root_.LetFrames.Frames.cons {T W T₁ U : Ty s} {u : Tm (s,x)}
    (du : GTy (G.cons T) Δ.lift u W.weaken) (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ U) :
    Frames G Δ T U :=
  (Frames.snoc .nil du w).append rest

/-- A frame below the empty stack is the stack of that frame. -/
theorem cons_nil {T W T₁ : Ty s} {u : Tm (s,x)} (du : GTy (G.cons T) Δ.lift u W.weaken)
    (w : Wraps G Δ W T₁) : Frames.cons du w .nil = .snoc .nil du w := rfl

/-- **An outer frame of the rest is an outer frame of the result.** -/
theorem cons_snoc {T W T₁ T' W' U : Ty s} {u u' : Tm (s,x)}
    (du : GTy (G.cons T) Δ.lift u W.weaken) (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ T')
    (du' : GTy (G.cons T') Δ.lift u' W'.weaken) (w' : Wraps G Δ W' U) :
    Frames.cons du w (.snoc rest du' w') = .snoc (Frames.cons du w rest) du' w' := rfl

/-- **On terms**: the `let` of the first frame, then the rest. -/
theorem cons_tm {T W T₁ U : Ty s} {u : Tm (s,x)} (du : GTy (G.cons T) Δ.lift u W.weaken)
    (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ U) (t : Tm s) :
    (Frames.cons du w rest).tm t = rest.tm (.lett t u) :=
  append_tm (.snoc .nil du w) rest t

/-- **On typings**: the `let` rule with the first continuation premise under the first
wrappers, then the rest, up to the term index. -/
theorem cons_plug {T W T₁ U : Ty s} {u : Tm (s,x)} (du : GTy (G.cons T) Δ.lift u W.weaken)
    (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ U) {t : Tm s} (d : GTy G Δ t T) :
    HEq ((Frames.cons du w rest).plug d) (rest.plug (w.app (.ty_let d du))) :=
  append_plug (.snoc .nil du w) d rest

/-- The same with the transport of the term index. -/
theorem cons_plug_cast {T W T₁ U : Ty s} {u : Tm (s,x)}
    (du : GTy (G.cons T) Δ.lift u W.weaken) (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ U)
    {t : Tm s} (d : GTy G Δ t T) :
    gtm_cast (cons_tm du w rest t) rfl ((Frames.cons du w rest).plug d)
      = rest.plug (w.app (.ty_let d du)) :=
  append_plug_cast (.snoc .nil du w) rest d

/-- **The certificates of the continuation premises**: that of the first frame and those of
the rest. -/
theorem cons_ok {T W T₁ U : Ty s} {u : Tm (s,x)} (du : GTy (G.cons T) Δ.lift u W.weaken)
    (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ U) :
    (Frames.cons du w rest).ok ↔ tmOK du ∧ rest.ok :=
  (append_ok (.snoc .nil du w) rest).trans
    ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨trivial, h.1⟩, h.2⟩⟩

/-- **The certificate of a typing plugged into such a stack**: that of the typing, that of the
first continuation premise and those of the rest.  The wrappers carry no condition. -/
theorem plug_cons_iff {T W T₁ U : Ty s} {u : Tm (s,x)}
    (du : GTy (G.cons T) Δ.lift u W.weaken) (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ U)
    {t : Tm s} (d : GTy G Δ t T) :
    tmOK ((Frames.cons du w rest).plug d) ↔ tmOK d ∧ tmOK du ∧ rest.ok :=
  (plug_iff (Frames.cons du w rest) d).trans
    ⟨fun h => ⟨h.1, ((cons_ok du w rest).mp h.2).1, ((cons_ok du w rest).mp h.2).2⟩,
      fun h => ⟨h.1, (cons_ok du w rest).mpr ⟨h.2.1, h.2.2⟩⟩⟩

/-- The number of frames. -/
theorem cons_depth {T W T₁ U : Ty s} {u : Tm (s,x)} (du : GTy (G.cons T) Δ.lift u W.weaken)
    (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ U) :
    (Frames.cons du w rest).depth = rest.depth + 1 := by
  show ((Frames.snoc .nil du w).append rest).depth = rest.depth + 1
  rw [append_depth]
  exact Nat.add_comm _ _

/-- **The stack weakened once**: the weakened first frame below the weakened rest. -/
theorem weakFrames_cons (W₀ : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {T W T₁ U : Ty s} {u : Tm (s,x)} (du : GTy (G.cons T) Δ.lift u W.weaken)
    (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ U) :
    weakFrames W₀ N (Frames.cons du w rest)
      = Frames.cons (weakCont W₀ N du) (weakWraps W₀ N w) (weakFrames W₀ N rest) :=
  weakFrames_append W₀ N (.snoc .nil du w) rest

/-! ## The view from the first frame -/

/-- **A stack seen from its innermost frame**: empty, or a first frame below the remaining
outer frames.  The index is the stack. -/
inductive View {T : Ty s} : {U : Ty s} → Frames G Δ T U → Type where
  | nil : View (Frames.nil : Frames G Δ T T)
  | cons {W T₁ U : Ty s} {u : Tm (s,x)} (du : GTy (G.cons T) Δ.lift u W.weaken)
      (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ U) : View (Frames.cons du w rest)

/-- **One more outer frame**: it is the first frame of a stack that was empty, and otherwise it
goes to the rest. -/
def View.snoc {T T' W U : Ty s} {u : Tm (s,x)} :
    {fs : Frames G Δ T T'} → View fs → (du : GTy (G.cons T') Δ.lift u W.weaken) →
      (w : Wraps G Δ W U) → View (.snoc fs du w)
  | _, .nil, du, w => .cons du w .nil
  | _, .cons du₁ w₁ rest, du, w => .cons du₁ w₁ (.snoc rest du w)

/-- **The view of a stack**, by structural recursion. -/
def _root_.LetFrames.Frames.view {T : Ty s} : {U : Ty s} → (fs : Frames G Δ T U) → View fs
  | _, .nil => .nil
  | _, .snoc fs du w => fs.view.snoc du w

/-- The stack that a view presents. -/
def View.frames {T : Ty s} : {U : Ty s} → {fs : Frames G Δ T U} → View fs → Frames G Δ T U
  | _, _, .nil => .nil
  | _, _, .cons du w rest => Frames.cons du w rest

/-- **Reconstruction**: the first frame below the rest is the stack. -/
theorem view_frames {T : Ty s} :
    {U : Ty s} → {fs : Frames G Δ T U} → (v : View fs) → v.frames = fs
  | _, _, .nil => rfl
  | _, _, .cons _ _ _ => rfl

theorem view_nil {T : Ty s} : (Frames.nil : Frames G Δ T T).view = .nil := rfl

/-- The view of one more outer frame. -/
theorem view_snoc {T T' W U : Ty s} {u : Tm (s,x)} (fs : Frames G Δ T T')
    (du : GTy (G.cons T') Δ.lift u W.weaken) (w : Wraps G Δ W U) :
    (Frames.snoc fs du w).view = fs.view.snoc du w := rfl

/-- **The view of a frame below a stack is that frame and that stack.** -/
theorem view_cons {T W T₁ : Ty s} {u : Tm (s,x)} (du : GTy (G.cons T) Δ.lift u W.weaken)
    (w : Wraps G Δ W T₁) :
    {U : Ty s} → (rest : Frames G Δ T₁ U) → (Frames.cons du w rest).view = .cons du w rest
  | _, .nil => rfl
  | _, .snoc rest du' w' => by
      show (Frames.cons du w rest).view.snoc du' w' = _
      rw [view_cons du w rest]
      rfl

/-- **A stack of positive depth has a first frame.** -/
theorem view_pos {T : Ty s} :
    {U : Ty s} → {fs : Frames G Δ T U} → View fs → 0 < fs.depth →
      ∃ (W T₁ : Ty s) (u : Tm (s,x)) (du : GTy (G.cons T) Δ.lift u W.weaken)
        (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ U), fs = Frames.cons du w rest
  | _, _, .nil, h => False.elim (Nat.lt_irrefl 0 h)
  | _, _, .cons du w rest, _ => ⟨_, _, _, du, w, rest, rfl⟩

end

end ReturnedDecomp

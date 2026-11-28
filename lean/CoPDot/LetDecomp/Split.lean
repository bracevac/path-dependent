import LetDecomp.Policy

/-!
# The frames and the base of an actual derivation (GDOT-56, new)

**The result** (`Split G Δ t U`), for a term `t` at a type `U`: a hole type `T`, a base term, an
actual typing of the base term at `T`, a stack `Frames G Δ T U` of GDOT-55, and the equation
`frames.tm base = t`.  The hole and all frames are in the one ambient `G` and `Δ`.

**The transport** (`Split.plug`): `gtm_cast tm_eq rfl (frames.plug typing)`, the plugged typing
moved along the term equation to a typing of `t`.  Its certificate is that of the plugged
typing (`tmOK_gtm_cast`, accepted), hence that of the base typing and those of the frames
(`Split.plug_tm`).  `Split.plug_heq`: it is heterogeneously equal to the plugged typing.

**The three operations.**

* `Split.stop d`: the empty stack, with the whole typing `d` as base.
* `Split.frame r du`: one more outer frame with the continuation premise `du` and no
  comparison.  `frame_plug`: the `let` rule with the plugged typing of `r` and `du`.
* `Split.sub r c`: a comparison around the result.  **At a nonempty stack it is appended to the
  comparisons of the outermost frame, in order** (`sub_snoc`).  The helper is total: at the
  empty stack the comparison is put on the base typing, which is kept (`sub_nil`).
  `sub_plug`: in both cases the subsumption rule with the plugged typing of `r` and `c`.

**The computation** (`split`), by structural recursion on the derivation, with one clause for
every rule and four for subsumption.

* The `let` rule (`Split.letAt`): when the initializer is an application or a `let`, the split
  of the initializer typing with the actual continuation premise as one more outer frame; when
  it is a path or a value, stop.
* Subsumption at a `let` (`Split.subAt`): when the initializer is an application or a `let`,
  the comparison goes to the outermost frame of the split of the premise; when it is a path or
  a value, stop.  Subsumption at a path, a value or an application: stop.
* Every other rule: stop.  The allocation rule `ty_let_tree` has a literal value as
  initializer and stops, with its tree, its premises and its claims in the unchanged base.
* The recursion enters only the initializer typing of a `let` rule and the premise of a
  subsumption.  It does not enter a function body, a continuation or definitions.

**The equations.**  `split_let`, `split_sub`: the two recursive cases.  `split_stopped`: at a
stopped term the split is `Split.stop d`, for every derivation; with the special cases
`split_path`, `split_val`, `split_app`, `split_let_path`, `split_let_val`, and
`split_let_tree`.

**Reconstruction** (`split_plug`): `(split d).plug = d`.  The original derivation, not another
typing of the term.  `split_heq`: the heterogeneous form.

**The certificate** (`split_tm_iff`): `tmOK d ↔ tmOK (split d).typing ∧ (split d).frames.ok`.
Both certificates come from the certificate of the actual input.

**The connection with the policy on terms.**  `split_base`: the base term is `focus t`.
`split_conts`: the continuation terms of the frames are `conts t`.  `split_depth`: the number
of frames is `depth t`.  `split_base_stopped`: the base is a stopped term.
`split_depth_pos`: at a `let` with a followed initializer the stack is not empty, so the
comparison of a subsumption around it has an outermost frame to go to (`pos_snoc`).

This is one deterministic structural choice.  Nothing is said about other decompositions.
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

/-! ## The result and its transport -/

/-- **A stack and a base for a term at a type**: the hole type, the base term, its actual
typing, the frames, and the equation of the plugged term. -/
structure Split {s : Sig} (G : Ctx s) (Δ : SCl s) (t : Tm s) (U : Ty s) where
  /-- The type of the hole. -/
  T : Ty s
  /-- The base term. -/
  base : Tm s
  /-- The actual typing of the base term. -/
  typing : GTy G Δ base T
  /-- The frames around it. -/
  frames : Frames G Δ T U
  /-- The frames around the base term are the term. -/
  tm_eq : frames.tm base = t

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- **The plugged typing, moved along the term equation.** -/
def Split.plug {t : Tm s} {U : Ty s} (r : Split G Δ t U) : GTy G Δ t U :=
  gtm_cast r.tm_eq rfl (r.frames.plug r.typing)

/-- It is the plugged typing, up to the term index. -/
theorem Split.plug_heq {t : Tm s} {U : Ty s} (r : Split G Δ t U) :
    HEq r.plug (r.frames.plug r.typing) := by
  obtain ⟨T, b, d₀, fs, h⟩ := r
  subst h
  exact HEq.rfl

/-- **The certificate of the transported typing**: that of the base typing and those of the
frames. -/
theorem Split.plug_tm {t : Tm s} {U : Ty s} (r : Split G Δ t U) :
    tmOK r.plug ↔ tmOK r.typing ∧ r.frames.ok :=
  (tmOK_gtm_cast r.tm_eq rfl (r.frames.plug r.typing)).trans (plug_iff r.frames r.typing)

/-! ## The three operations -/

/-- **Stop**: the empty stack, the whole typing as base. -/
def Split.stop {t : Tm s} {U : Ty s} (d : GTy G Δ t U) : Split G Δ t U :=
  ⟨U, t, d, .nil, rfl⟩

/-- **One more outer frame**, with the actual continuation premise and no comparison. -/
def Split.frame {t : Tm s} {T' : Ty s} (r : Split G Δ t T') {u : Tm (s,x)} {V : Ty s}
    (du : GTy (G.cons T') Δ.lift u V.weaken) : Split G Δ (.lett t u) V :=
  ⟨r.T, r.base, r.typing, .snoc r.frames du .nil, congrArg (fun z => Tm.lett z u) r.tm_eq⟩

/-- A comparison around a stack and a base: on the outermost frame, or on the base when there
is no frame. -/
def subFrames {T : Ty s} {b t : Tm s} :
    {U : Ty s} → (fs : Frames G Δ T U) → GTy G Δ b T → fs.tm b = t → {U' : Ty s} →
      GSub G Δ U U' → Split G Δ t U'
  | _, .nil, d₀, h, _, c => ⟨_, b, .ty_sub d₀ c, .nil, h⟩
  | _, .snoc fs du w, d₀, h, _, c => ⟨T, b, d₀, .snoc fs du (.snoc w c), h⟩

/-- **A comparison around the result.** -/
def Split.sub {t : Tm s} {U U' : Ty s} (r : Split G Δ t U) (c : GSub G Δ U U') :
    Split G Δ t U' :=
  subFrames r.frames r.typing r.tm_eq c

theorem stop_plug {t : Tm s} {U : Ty s} (d : GTy G Δ t U) : (Split.stop d).plug = d := rfl

/-- **The plugged typing of one more frame**: the `let` rule. -/
theorem frame_plug {t : Tm s} {T' : Ty s} (r : Split G Δ t T') {u : Tm (s,x)} {V : Ty s}
    (du : GTy (G.cons T') Δ.lift u V.weaken) : (r.frame du).plug = .ty_let r.plug du := by
  obtain ⟨T, b, d₀, fs, h⟩ := r
  subst h
  rfl

/-- **At a nonempty stack the comparison is appended to the outermost frame.** -/
theorem sub_snoc {T T' V U U' : Ty s} {b t : Tm s} {u : Tm (s,x)} (fs : Frames G Δ T T')
    (du : GTy (G.cons T') Δ.lift u V.weaken) (w : Wraps G Δ V U) (d₀ : GTy G Δ b T)
    (h : (Frames.snoc fs du w).tm b = t) (c : GSub G Δ U U') :
    Split.sub ⟨T, b, d₀, .snoc fs du w, h⟩ c = ⟨T, b, d₀, .snoc fs du (.snoc w c), h⟩ := rfl

/-- **At the empty stack it is put on the base typing**, which is kept. -/
theorem sub_nil {U U' : Ty s} {b t : Tm s} (d₀ : GTy G Δ b U)
    (h : (Frames.nil : Frames G Δ U U).tm b = t) (c : GSub G Δ U U') :
    Split.sub ⟨U, b, d₀, .nil, h⟩ c = ⟨U', b, .ty_sub d₀ c, .nil, h⟩ := rfl

/-- **The plugged typing after a comparison**: the subsumption rule. -/
theorem sub_plug {t : Tm s} {U U' : Ty s} (r : Split G Δ t U) (c : GSub G Δ U U') :
    (r.sub c).plug = .ty_sub r.plug c := by
  obtain ⟨T, b, d₀, fs, h⟩ := r
  subst h
  cases fs <;> rfl

/-- The comparison does not change the base term. -/
theorem sub_base {t : Tm s} {U U' : Ty s} (r : Split G Δ t U) (c : GSub G Δ U U') :
    (r.sub c).base = r.base := by
  obtain ⟨T, b, d₀, fs, h⟩ := r
  cases fs <;> rfl

/-- The comparison does not change the continuation terms. -/
theorem sub_conts {t : Tm s} {U U' : Ty s} (r : Split G Δ t U) (c : GSub G Δ U U') :
    (r.sub c).frames.conts = r.frames.conts := by
  obtain ⟨T, b, d₀, fs, h⟩ := r
  cases fs <;> rfl

/-- **A stack of positive depth has an outermost frame.** -/
theorem pos_snoc {T : Ty s} :
    {U : Ty s} → (fs : Frames G Δ T U) → 0 < fs.depth →
      ∃ (T' V : Ty s) (u : Tm (s,x)) (fs' : Frames G Δ T T')
        (du : GTy (G.cons T') Δ.lift u V.weaken) (w : Wraps G Δ V U), fs = .snoc fs' du w
  | _, .nil, h => False.elim (Nat.lt_irrefl 0 h)
  | _, .snoc fs' du w, _ => ⟨_, _, _, fs', du, w, rfl⟩

/-! ## The computation -/

/-- **The `let` rule**: a followed initializer gives one more frame around its split; a path or
a value stops. -/
def Split.letAt : {t₁ : Tm s} → {T' : Ty s} → Split G Δ t₁ T' → GTy G Δ t₁ T' →
    {u : Tm (s,x)} → {V : Ty s} → GTy (G.cons T') Δ.lift u V.weaken → Split G Δ (.lett t₁ u) V
  | .app _ _, _, r, _, _, _, du => r.frame du
  | .lett _ _, _, r, _, _, _, du => r.frame du
  | .path _, _, _, d₁, _, _, du => .stop (.ty_let d₁ du)
  | .val _, _, _, d₁, _, _, du => .stop (.ty_let d₁ du)

/-- **Subsumption at a `let`**: with a followed initializer the comparison goes to the split of
the premise; with a path or a value it stops. -/
def Split.subAt : {t₁ : Tm s} → {u : Tm (s,x)} → {T U : Ty s} → Split G Δ (.lett t₁ u) T →
    GTy G Δ (.lett t₁ u) T → GSub G Δ T U → Split G Δ (.lett t₁ u) U
  | .app _ _, _, _, _, r, _, c => r.sub c
  | .lett _ _, _, _, _, r, _, c => r.sub c
  | .path _, _, _, _, _, d, c => .stop (.ty_sub d c)
  | .val _, _, _, _, _, d, c => .stop (.ty_sub d c)

end

/-- **The frames and the base of an actual derivation**, by structural recursion. -/
def split : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {t : Tm s} → {U : Ty s} →
    GTy G Δ t U → Split G Δ t U
  | _, _, _, _, _, d@(.ty_var _) => .stop d
  | _, _, _, _, _, d@(.ty_all_intro _) => .stop d
  | _, _, _, _, _, d@(.ty_all_elim _ _) => .stop d
  | _, _, _, _, _, d@(.ty_new_intro _) => .stop d
  | _, _, _, _, _, d@(.ty_new_elim _) => .stop d
  | _, _, _, _, _, d@(.ty_rcd_intro _) => .stop d
  | _, _, _, _, _, .ty_let d₁ du => Split.letAt (split d₁) d₁ du
  | _, _, _, _, _, d@(.ty_sngl _ _) => .stop d
  | _, _, _, _, _, d@(.ty_path_elim _ _) => .stop d
  | _, _, _, _, _, d@(.ty_rec_intro _) => .stop d
  | _, _, _, _, _, d@(.ty_rec_elim _) => .stop d
  | _, _, _, _, _, d@(.ty_and_intro _ _) => .stop d
  | _, _, _, .path _, _, d@(.ty_sub _ _) => .stop d
  | _, _, _, .val _, _, d@(.ty_sub _ _) => .stop d
  | _, _, _, .app _ _, _, d@(.ty_sub _ _) => .stop d
  | _, _, _, .lett _ _, _, .ty_sub d c => Split.subAt (split d) d c
  | _, _, _, _, _, d@(.ty_claim _) => .stop d
  | _, _, _, _, _, d@(.ty_let_tree _ _ _ _) => .stop d

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-! ## The equations of the computation -/

/-- **The `let` rule with a followed initializer**: the actual continuation premise as one
more outer frame around the split of the initializer typing. -/
theorem split_let : {t₁ : Tm s} → Follow t₁ → {T' : Ty s} → (d₁ : GTy G Δ t₁ T') →
    {u : Tm (s,x)} → {V : Ty s} → (du : GTy (G.cons T') Δ.lift u V.weaken) →
      split (.ty_let d₁ du) = (split d₁).frame du
  | .app _ _, _, _, _, _, _, _ => rfl
  | .lett _ _, _, _, _, _, _, _ => rfl
  | .path _, h, _, _, _, _, _ => False.elim h
  | .val _, h, _, _, _, _, _ => False.elim h

/-- **Subsumption around a `let` with a followed initializer**: the comparison goes to the
split of the premise. -/
theorem split_sub : {t₁ : Tm s} → Follow t₁ → {u : Tm (s,x)} → {T U : Ty s} →
    (d : GTy G Δ (.lett t₁ u) T) → (c : GSub G Δ T U) → split (.ty_sub d c) = (split d).sub c
  | .app _ _, _, _, _, _, _, _ => rfl
  | .lett _ _, _, _, _, _, _, _ => rfl
  | .path _, h, _, _, _, _, _ => False.elim h
  | .val _, h, _, _, _, _, _ => False.elim h

/-- The `let` rule at an initializer that is not followed: stop. -/
theorem split_let_stop : {t₁ : Tm s} → ¬ Follow t₁ → {T' : Ty s} → (d₁ : GTy G Δ t₁ T') →
    {u : Tm (s,x)} → {V : Ty s} → (du : GTy (G.cons T') Δ.lift u V.weaken) →
      split (.ty_let d₁ du) = .stop (.ty_let d₁ du)
  | .app _ _, h, _, _, _, _, _ => False.elim (h trivial)
  | .lett _ _, h, _, _, _, _, _ => False.elim (h trivial)
  | .path _, _, _, _, _, _, _ => rfl
  | .val _, _, _, _, _, _, _ => rfl

/-- Subsumption at a stopped term: stop. -/
theorem split_sub_stop : {t : Tm s} → Stopped t → {T U : Ty s} → (d : GTy G Δ t T) →
    (c : GSub G Δ T U) → split (.ty_sub d c) = .stop (.ty_sub d c)
  | .lett (.app _ _) _, h, _, _, _, _ => False.elim (h trivial)
  | .lett (.lett _ _) _, h, _, _, _, _ => False.elim (h trivial)
  | .lett (.path _) _, _, _, _, _, _ => rfl
  | .lett (.val _) _, _, _, _, _, _ => rfl
  | .app _ _, _, _, _, _, _ => rfl
  | .path _, _, _, _, _, _ => rfl
  | .val _, _, _, _, _, _ => rfl

/-- **At a stopped term the split is the empty stack with the whole typing as base**, for
every derivation. -/
theorem split_stopped {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (h : Stopped t) :
    split d = .stop d := by
  cases d with
  | ty_let d₁ du => exact split_let_stop h d₁ du
  | ty_sub d c => exact split_sub_stop h d c
  | _ => rfl

/-- A typing of a path stops. -/
theorem split_path {p : Path s} {U : Ty s} (d : GTy G Δ (.path p) U) : split d = .stop d :=
  split_stopped d trivial

/-- A typing of a value stops. -/
theorem split_val {v : Val s} {U : Ty s} (d : GTy G Δ (.val v) U) : split d = .stop d :=
  split_stopped d trivial

/-- A typing of an application stops, with its subsumptions in the base. -/
theorem split_app {p q : Path s} {U : Ty s} (d : GTy G Δ (.app p q) U) : split d = .stop d :=
  split_stopped d trivial

/-- A typing of a `let` of a path stops, with the comparisons around it in the base. -/
theorem split_let_path {p : Path s} {u : Tm (s,x)} {U : Ty s}
    (d : GTy G Δ (.lett (.path p) u) U) : split d = .stop d :=
  split_stopped d (fun h => h)

/-- A typing of a `let` of a value stops, with the comparisons around it in the base. -/
theorem split_let_val {v : Val s} {u : Tm (s,x)} {U : Ty s}
    (d : GTy G Δ (.lett (.val v) u) U) : split d = .stop d :=
  split_stopped d (fun h => h)

/-- **The allocation rule stops**: its tree, its premises and its claims stay in the base. -/
theorem split_let_tree {T : Ty (s,x)} {ds : Defs (s,x)} {u : Tm (s,x)} {U : Ty s}
    (M : STree s) (hds : GDefs (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T)
    (hM : TreeTy s.length G Δ T ds M)
    (hu : GTy (G.cons (.mu T)) (Δ.cons (claims M.flat)) u U.weaken) :
    split (.ty_let_tree M hds hM hu) = .stop (.ty_let_tree M hds hM hu) := rfl

/-! ## Reconstruction -/

theorem letAt_plug : {t₁ : Tm s} → {T' : Ty s} → (r : Split G Δ t₁ T') →
    (d₁ : GTy G Δ t₁ T') → {u : Tm (s,x)} → {V : Ty s} →
    (du : GTy (G.cons T') Δ.lift u V.weaken) → r.plug = d₁ →
      (Split.letAt r d₁ du).plug = .ty_let d₁ du
  | .app _ _, _, r, _, _, _, du, h => (frame_plug r du).trans (congrArg (GTy.ty_let · du) h)
  | .lett _ _, _, r, _, _, _, du, h => (frame_plug r du).trans (congrArg (GTy.ty_let · du) h)
  | .path _, _, _, _, _, _, _, _ => rfl
  | .val _, _, _, _, _, _, _, _ => rfl

theorem subAt_plug : {t₁ : Tm s} → {u : Tm (s,x)} → {T U : Ty s} →
    (r : Split G Δ (.lett t₁ u) T) → (d : GTy G Δ (.lett t₁ u) T) → (c : GSub G Δ T U) →
    r.plug = d → (Split.subAt r d c).plug = .ty_sub d c
  | .app _ _, _, _, _, r, _, c, h => (sub_plug r c).trans (congrArg (GTy.ty_sub · c) h)
  | .lett _ _, _, _, _, r, _, c, h => (sub_plug r c).trans (congrArg (GTy.ty_sub · c) h)
  | .path _, _, _, _, _, _, _, _ => rfl
  | .val _, _, _, _, _, _, _, _ => rfl

end

/-- **Reconstruction**: the computed base, plugged into the computed frames and moved along
the term equation, is the original derivation. -/
theorem split_plug : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {t : Tm s} → {U : Ty s} →
    (d : GTy G Δ t U) → (split d).plug = d
  | _, _, _, _, _, .ty_var _ => rfl
  | _, _, _, _, _, .ty_all_intro _ => rfl
  | _, _, _, _, _, .ty_all_elim _ _ => rfl
  | _, _, _, _, _, .ty_new_intro _ => rfl
  | _, _, _, _, _, .ty_new_elim _ => rfl
  | _, _, _, _, _, .ty_rcd_intro _ => rfl
  | _, _, _, _, _, .ty_let d₁ du => letAt_plug (split d₁) d₁ du (split_plug d₁)
  | _, _, _, _, _, .ty_sngl _ _ => rfl
  | _, _, _, _, _, .ty_path_elim _ _ => rfl
  | _, _, _, _, _, .ty_rec_intro _ => rfl
  | _, _, _, _, _, .ty_rec_elim _ => rfl
  | _, _, _, _, _, .ty_and_intro _ _ => rfl
  | _, _, _, .path _, _, .ty_sub _ _ => rfl
  | _, _, _, .val _, _, .ty_sub _ _ => rfl
  | _, _, _, .app _ _, _, .ty_sub _ _ => rfl
  | _, _, _, .lett _ _, _, .ty_sub d c => subAt_plug (split d) d c (split_plug d)
  | _, _, _, _, _, .ty_claim _ => rfl
  | _, _, _, _, _, .ty_let_tree _ _ _ _ => rfl

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- **Reconstruction, heterogeneous form**: the computed base in the computed frames is the
original derivation, up to the term index. -/
theorem split_heq {t : Tm s} {U : Ty s} (d : GTy G Δ t U) :
    HEq ((split d).frames.plug (split d).typing) d :=
  ((split d).plug_heq.symm).trans (heq_of_eq (split_plug d))

/-- **The certificate of an actual derivation**: that of its computed base typing and those of
the continuation premises of its computed frames. -/
theorem split_tm_iff {t : Tm s} {U : Ty s} (d : GTy G Δ t U) :
    tmOK d ↔ tmOK (split d).typing ∧ (split d).frames.ok :=
  ⟨fun h => (split d).plug_tm.mp ((congrArg tmOK (split_plug d)).mpr h),
    fun h => (congrArg tmOK (split_plug d)).mp ((split d).plug_tm.mpr h)⟩

/-- The certificate of the computed base in the computed frames, from that of the input. -/
theorem split_plug_tm {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d) :
    tmOK ((split d).frames.plug (split d).typing) :=
  (plug_iff (split d).frames (split d).typing).mpr ((split_tm_iff d).mp hd)

/-! ## The connection with the policy on terms -/

theorem letAt_base : {t₁ : Tm s} → {T' : Ty s} → (r : Split G Δ t₁ T') →
    (d₁ : GTy G Δ t₁ T') → {u : Tm (s,x)} → {V : Ty s} →
    (du : GTy (G.cons T') Δ.lift u V.weaken) → r.base = focus t₁ →
      (Split.letAt r d₁ du).base = focus (.lett t₁ u)
  | .app _ _, _, _, _, _, _, _, h => h
  | .lett _ _, _, _, _, _, _, _, h => h
  | .path _, _, _, _, _, _, _, _ => rfl
  | .val _, _, _, _, _, _, _, _ => rfl

theorem subAt_base : {t₁ : Tm s} → {u : Tm (s,x)} → {T U : Ty s} →
    (r : Split G Δ (.lett t₁ u) T) → (d : GTy G Δ (.lett t₁ u) T) → (c : GSub G Δ T U) →
    r.base = focus (.lett t₁ u) → (Split.subAt r d c).base = focus (.lett t₁ u)
  | .app _ _, _, _, _, r, _, c, h => (sub_base r c).trans h
  | .lett _ _, _, _, _, r, _, c, h => (sub_base r c).trans h
  | .path _, _, _, _, _, _, _, _ => rfl
  | .val _, _, _, _, _, _, _, _ => rfl

theorem letAt_conts : {t₁ : Tm s} → {T' : Ty s} → (r : Split G Δ t₁ T') →
    (d₁ : GTy G Δ t₁ T') → {u : Tm (s,x)} → {V : Ty s} →
    (du : GTy (G.cons T') Δ.lift u V.weaken) → r.frames.conts = conts t₁ →
      (Split.letAt r d₁ du).frames.conts = conts (.lett t₁ u)
  | .app _ _, _, _, _, u, _, _, h => congrArg (· ++ [u]) h
  | .lett _ _, _, _, _, u, _, _, h => congrArg (· ++ [u]) h
  | .path _, _, _, _, _, _, _, _ => rfl
  | .val _, _, _, _, _, _, _, _ => rfl

theorem subAt_conts : {t₁ : Tm s} → {u : Tm (s,x)} → {T U : Ty s} →
    (r : Split G Δ (.lett t₁ u) T) → (d : GTy G Δ (.lett t₁ u) T) → (c : GSub G Δ T U) →
    r.frames.conts = conts (.lett t₁ u) →
      (Split.subAt r d c).frames.conts = conts (.lett t₁ u)
  | .app _ _, _, _, _, r, _, c, h => (sub_conts r c).trans h
  | .lett _ _, _, _, _, r, _, c, h => (sub_conts r c).trans h
  | .path _, _, _, _, _, _, _, _ => rfl
  | .val _, _, _, _, _, _, _, _ => rfl

end

/-- **The computed base term is the focus of the term.** -/
theorem split_base : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {t : Tm s} → {U : Ty s} →
    (d : GTy G Δ t U) → (split d).base = focus t
  | _, _, _, _, _, .ty_var _ => rfl
  | _, _, _, _, _, .ty_all_intro _ => rfl
  | _, _, _, _, _, .ty_all_elim _ _ => rfl
  | _, _, _, _, _, .ty_new_intro _ => rfl
  | _, _, _, _, _, .ty_new_elim _ => rfl
  | _, _, _, _, _, .ty_rcd_intro _ => rfl
  | _, _, _, _, _, .ty_let d₁ du => letAt_base (split d₁) d₁ du (split_base d₁)
  | _, _, _, _, _, .ty_sngl _ _ => rfl
  | _, _, _, _, _, .ty_path_elim _ _ => rfl
  | _, _, _, _, _, .ty_rec_intro _ => rfl
  | _, _, _, _, _, .ty_rec_elim _ => rfl
  | _, _, _, _, _, .ty_and_intro _ _ => rfl
  | _, _, _, .path _, _, .ty_sub _ _ => rfl
  | _, _, _, .val _, _, .ty_sub _ _ => rfl
  | _, _, _, .app _ _, _, .ty_sub _ _ => rfl
  | _, _, _, .lett _ _, _, .ty_sub d c => subAt_base (split d) d c (split_base d)
  | _, _, _, _, _, .ty_claim _ => rfl
  | _, _, _, _, _, .ty_let_tree _ _ _ _ => rfl

/-- **The continuation terms of the computed frames are the peeled continuations.** -/
theorem split_conts : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {t : Tm s} → {U : Ty s} →
    (d : GTy G Δ t U) → (split d).frames.conts = conts t
  | _, _, _, _, _, .ty_var _ => rfl
  | _, _, _, _, _, .ty_all_intro _ => rfl
  | _, _, _, _, _, .ty_all_elim _ _ => rfl
  | _, _, _, _, _, .ty_new_intro _ => rfl
  | _, _, _, _, _, .ty_new_elim _ => rfl
  | _, _, _, _, _, .ty_rcd_intro _ => rfl
  | _, _, _, _, _, .ty_let d₁ du => letAt_conts (split d₁) d₁ du (split_conts d₁)
  | _, _, _, _, _, .ty_sngl _ _ => rfl
  | _, _, _, _, _, .ty_path_elim _ _ => rfl
  | _, _, _, _, _, .ty_rec_intro _ => rfl
  | _, _, _, _, _, .ty_rec_elim _ => rfl
  | _, _, _, _, _, .ty_and_intro _ _ => rfl
  | _, _, _, .path _, _, .ty_sub _ _ => rfl
  | _, _, _, .val _, _, .ty_sub _ _ => rfl
  | _, _, _, .app _ _, _, .ty_sub _ _ => rfl
  | _, _, _, .lett _ _, _, .ty_sub d c => subAt_conts (split d) d c (split_conts d)
  | _, _, _, _, _, .ty_claim _ => rfl
  | _, _, _, _, _, .ty_let_tree _ _ _ _ => rfl

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- **The number of computed frames is the count of the peeled initializer nodes.** -/
theorem split_depth {t : Tm s} {U : Ty s} (d : GTy G Δ t U) :
    (split d).frames.depth = depth t := by
  rw [frames_depth_conts, split_conts d]
  rfl

/-- **The terminal shape**: the computed base term is a stopped term. -/
theorem split_base_stopped {t : Tm s} {U : Ty s} (d : GTy G Δ t U) :
    Stopped (split d).base := by
  rw [split_base d]
  exact focus_stopped t

/-- **At a `let` with a followed initializer the computed stack is not empty.** -/
theorem split_depth_pos {t₁ : Tm s} (hf : Follow t₁) {u : Tm (s,x)} {U : Ty s}
    (d : GTy G Δ (.lett t₁ u) U) : 0 < (split d).frames.depth := by
  rw [split_depth d]
  exact depth_pos hf u

/-- At a stopped term the computed stack is empty. -/
theorem split_depth_stopped {t : Tm s} (h : Stopped t) {U : Ty s} (d : GTy G Δ t U) :
    (split d).frames.depth = 0 := by
  rw [split_depth d]
  exact depth_of_stopped h

end

end LetDecomp

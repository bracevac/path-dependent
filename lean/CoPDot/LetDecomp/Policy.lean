import LetFrames.Boundary

/-!
# The stopping policy on terms (GDOT-56, new)

**The policy.**  Follow the initializer of an ordinary `let` while that initializer is an
application or another `let`.  Stop at a path, a value, an application, or a `let` whose
initializer is a path or a value.

```text
focus (let z = t in u) = focus t       when t is an application or a let
focus t                = t             otherwise
```

* `Follow t`: `t` is an application or a `let`.  `Stopped t`: `t` is not a `let` with a
  followed initializer.  `stopped_iff`: the five terminal shapes.
* `focus t`: the term at which the policy stops.  `conts t`: the continuations of the peeled
  `let`s, the innermost first.  `depth t`: their number, the count of the peeled initializer
  nodes.  `focus_follow`, `conts_follow`, `depth_follow`: one more peeled node;
  `focus_of_stopped`, `conts_of_stopped`, `depth_of_stopped`: none.
* `plugTm us t`: the nested initializers around `t`, for a list of continuations, the
  innermost first.  **Reconstruction** (`plug_focus`): `plugTm (conts t) (focus t) = t`.
* **The terminal shape** (`focus_stopped`): `focus t` is stopped.  `depth_pos`: a `let` with a
  followed initializer has positive depth.
* The policy does not enter a function body, a continuation, or the definitions of a literal:
  only the initializer position of a `let` is followed.

**The stacks of GDOT-55 on terms.**  `Frames.conts fs`: the continuation terms of a stack, the
innermost first.  `frames_tm_conts`: `fs.tm t = plugTm fs.conts t`.  `frames_depth_conts`:
`fs.depth` is their number.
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

/-! ## The policy -/

section
variable {s : Sig}

/-- **An initializer that the policy follows**: an application or a `let`. -/
def Follow : Tm s → Prop
  | .app _ _ => True
  | .lett _ _ => True
  | .path _ => False
  | .val _ => False

/-- **A term at which the policy stops**: not a `let` with a followed initializer. -/
def Stopped : Tm s → Prop
  | .lett t _ => ¬ Follow t
  | .app _ _ => True
  | .path _ => True
  | .val _ => True

/-- **The term at which the policy stops.** -/
def focus : {s : Sig} → Tm s → Tm s
  | _, .lett t u =>
      match t with
      | .app p q => .app p q
      | .lett _ _ => focus t
      | .path p => .lett (.path p) u
      | .val v => .lett (.val v) u
  | _, .app p q => .app p q
  | _, .path p => .path p
  | _, .val v => .val v

/-- **The continuations of the peeled `let`s**, the innermost first. -/
def conts : {s : Sig} → Tm s → List (Tm (s,x))
  | _, .lett t u =>
      match t with
      | .app _ _ => [u]
      | .lett _ _ => conts t ++ [u]
      | .path _ => []
      | .val _ => []
  | _, .app _ _ => []
  | _, .path _ => []
  | _, .val _ => []

/-- **The count of the peeled initializer nodes.** -/
def depth (t : Tm s) : Nat := (conts t).length

/-- **The nested initializers around a term**, for a list of continuations, the innermost
first. -/
def plugTm : List (Tm (s,x)) → Tm s → Tm s
  | [], t => t
  | u :: us, t => plugTm us (.lett t u)

theorem plugTm_append : (us us' : List (Tm (s,x))) → (t : Tm s) →
    plugTm (us ++ us') t = plugTm us' (plugTm us t)
  | [], _, _ => rfl
  | u :: us, us', t => plugTm_append us us' (.lett t u)

/-- One more outer continuation. -/
theorem plugTm_snoc (us : List (Tm (s,x))) (u : Tm (s,x)) (t : Tm s) :
    plugTm (us ++ [u]) t = .lett (plugTm us t) u :=
  plugTm_append us [u] t

/-- **One more peeled node**: the focus. -/
theorem focus_follow : {t : Tm s} → Follow t → (u : Tm (s,x)) → focus (.lett t u) = focus t
  | .app _ _, _, _ => rfl
  | .lett _ _, _, _ => rfl
  | .path _, h, _ => False.elim h
  | .val _, h, _ => False.elim h

/-- **One more peeled node**: the continuations. -/
theorem conts_follow : {t : Tm s} → Follow t → (u : Tm (s,x)) →
    conts (.lett t u) = conts t ++ [u]
  | .app _ _, _, _ => rfl
  | .lett _ _, _, _ => rfl
  | .path _, h, _ => False.elim h
  | .val _, h, _ => False.elim h

/-- **One more peeled node**: the count. -/
theorem depth_follow {t : Tm s} (h : Follow t) (u : Tm (s,x)) :
    depth (.lett t u) = depth t + 1 := by
  unfold depth
  rw [conts_follow h u, List.length_append]
  rfl

/-- **At a stopped term the focus is the term.** -/
theorem focus_of_stopped : {t : Tm s} → Stopped t → focus t = t
  | .lett (.app _ _) _, h => False.elim (h trivial)
  | .lett (.lett _ _) _, h => False.elim (h trivial)
  | .lett (.path _) _, _ => rfl
  | .lett (.val _) _, _ => rfl
  | .app _ _, _ => rfl
  | .path _, _ => rfl
  | .val _, _ => rfl

/-- **At a stopped term nothing is peeled.** -/
theorem conts_of_stopped : {t : Tm s} → Stopped t → conts t = []
  | .lett (.app _ _) _, h => False.elim (h trivial)
  | .lett (.lett _ _) _, h => False.elim (h trivial)
  | .lett (.path _) _, _ => rfl
  | .lett (.val _) _, _ => rfl
  | .app _ _, _ => rfl
  | .path _, _ => rfl
  | .val _, _ => rfl

theorem depth_of_stopped {t : Tm s} (h : Stopped t) : depth t = 0 := by
  unfold depth
  rw [conts_of_stopped h]
  rfl

/-- **A `let` with a followed initializer has positive depth.** -/
theorem depth_pos {t : Tm s} (h : Follow t) (u : Tm (s,x)) : 0 < depth (.lett t u) := by
  rw [depth_follow h u]
  exact Nat.succ_pos _

/-- **The terminal shape**: the focus is a stopped term. -/
theorem focus_stopped : {s : Sig} → (t : Tm s) → Stopped (focus t)
  | _, .lett t _ =>
      match t, focus_stopped t with
      | .app _ _, _ => trivial
      | .lett _ _, ih => ih
      | .path _, _ => fun h => h
      | .val _, _ => fun h => h
  | _, .app _ _ => trivial
  | _, .path _ => trivial
  | _, .val _ => trivial

/-- **The five terminal shapes.** -/
theorem stopped_iff (t : Tm s) :
    Stopped t ↔ (∃ p, t = .path p) ∨ (∃ v, t = .val v) ∨ (∃ p q, t = .app p q)
      ∨ (∃ p u, t = .lett (.path p) u) ∨ (∃ v u, t = .lett (.val v) u) :=
  match t with
  | .path p => ⟨fun _ => .inl ⟨p, rfl⟩, fun _ => trivial⟩
  | .val v => ⟨fun _ => .inr (.inl ⟨v, rfl⟩), fun _ => trivial⟩
  | .app p q => ⟨fun _ => .inr (.inr (.inl ⟨p, q, rfl⟩)), fun _ => trivial⟩
  | .lett (.path p) u => ⟨fun _ => .inr (.inr (.inr (.inl ⟨p, u, rfl⟩))), fun _ h => h⟩
  | .lett (.val v) u => ⟨fun _ => .inr (.inr (.inr (.inr ⟨v, u, rfl⟩))), fun _ h => h⟩
  | .lett (.app _ _) _ =>
      ⟨fun h => False.elim (h trivial), fun h =>
        h.elim (fun ⟨_, e⟩ => nomatch e) (fun h => h.elim (fun ⟨_, e⟩ => nomatch e)
          (fun h => h.elim (fun ⟨_, _, e⟩ => nomatch e)
            (fun h => h.elim (fun ⟨_, _, e⟩ => nomatch e) (fun ⟨_, _, e⟩ => nomatch e))))⟩
  | .lett (.lett _ _) _ =>
      ⟨fun h => False.elim (h trivial), fun h =>
        h.elim (fun ⟨_, e⟩ => nomatch e) (fun h => h.elim (fun ⟨_, e⟩ => nomatch e)
          (fun h => h.elim (fun ⟨_, _, e⟩ => nomatch e)
            (fun h => h.elim (fun ⟨_, _, e⟩ => nomatch e) (fun ⟨_, _, e⟩ => nomatch e))))⟩

/-- **Reconstruction on terms**: the peeled continuations around the focus are the term. -/
theorem plug_focus : {s : Sig} → (t : Tm s) → plugTm (conts t) (focus t) = t
  | _, .lett t u =>
      match t, plug_focus t with
      | .app _ _, _ => rfl
      | .lett t₁ u₁, ih => by
          show plugTm (conts (.lett t₁ u₁) ++ [u]) (focus (.lett t₁ u₁)) = _
          rw [plugTm_snoc, ih]
      | .path _, _ => rfl
      | .val _, _ => rfl
  | _, .app _ _ => rfl
  | _, .path _ => rfl
  | _, .val _ => rfl

end

/-! ## The stacks of GDOT-55 on terms -/

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- **The continuation terms of a stack**, the innermost first. -/
def _root_.LetFrames.Frames.conts {T : Ty s} : {U : Ty s} → Frames G Δ T U → List (Tm (s,x))
  | _, .nil => []
  | _, .snoc (u := u) fs _ _ => fs.conts ++ [u]

/-- **The term of a stack is the nested initializers of its continuation terms.** -/
theorem frames_tm_conts {T : Ty s} :
    {U : Ty s} → (fs : Frames G Δ T U) → (t : Tm s) → fs.tm t = plugTm fs.conts t
  | _, .nil, _ => rfl
  | _, .snoc (u := u) fs _ _, t => by
      show Tm.lett (fs.tm t) u = plugTm (fs.conts ++ [u]) t
      rw [plugTm_snoc, frames_tm_conts fs t]

/-- **The number of frames is the number of continuation terms.** -/
theorem frames_depth_conts {T : Ty s} :
    {U : Ty s} → (fs : Frames G Δ T U) → fs.depth = fs.conts.length
  | _, .nil => rfl
  | _, .snoc (u := u) fs _ _ => by
      show fs.depth + 1 = (fs.conts ++ [u]).length
      rw [List.length_append, frames_depth_conts fs]
      rfl

end

end LetDecomp

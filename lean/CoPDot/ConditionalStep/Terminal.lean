import InitCompare.Checks

/-!
# The terminal cases of the computed decomposition (GDOT-59, new)

**When the computed base is a path or a value, the term is that path or value and the computed
stack is empty.**

* `focus_path`, `focus_val`: if the policy stops at a path or at a value, the term is that path
  or value.  A `let` never has a path or a value as focus: its focus is an application, or a
  `let` of a path or of a value.
* `base_path_term`, `base_val_term`: the same for the computed base term of a derivation, by
  `split_base`.
* `base_path_stop`, `base_val_stop`: then `split d = Split.stop d`, the empty stack with the
  whole derivation as base; `base_path_depth`, `base_val_depth`: no frame.
* These use the actual policy.  A record `Split` with a stopped base does not have an empty
  stack by that fact alone; the statement is about `split d`.

**Such a term has no step of the pinned reduction.**

* `no_red_path`, `no_red_val`: `PDot.Source.Red` has no rule at a path or at a value.
* `base_path_no_red`, `base_val_no_red`: a term whose computed base is a path or a value has no
  `Red` step.
* This is about the pinned ordinary `Red`.  The extended reduction has a lookup step at a
  path; nothing is said about it.  Nothing is said about a term whose base is an application
  outside the supported cases: no progress statement.
-/

namespace ConditionalStep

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

/-! ## The focus of a `let` is not a path or a value -/

/-- **If the policy stops at a path, the term is that path.** -/
theorem focus_path : {s : Sig} → (t : Tm s) → (p : Path s) → focus t = .path p → t = .path p
  | _, .path _, _, h => h
  | _, .val _, _, h => nomatch h
  | _, .app _ _, _, h => nomatch h
  | _, .lett t _, p, h =>
      match t, focus_path t p, h with
      | .app _ _, _, h => nomatch h
      | .lett _ _, ih, h => nomatch ih h
      | .path _, _, h => nomatch h
      | .val _, _, h => nomatch h

/-- **If the policy stops at a value, the term is that value.** -/
theorem focus_val : {s : Sig} → (t : Tm s) → (v : Val s) → focus t = .val v → t = .val v
  | _, .val _, _, h => h
  | _, .path _, _, h => nomatch h
  | _, .app _ _, _, h => nomatch h
  | _, .lett t _, v, h =>
      match t, focus_val t v, h with
      | .app _ _, _, h => nomatch h
      | .lett _ _, ih, h => nomatch ih h
      | .path _, _, h => nomatch h
      | .val _, _, h => nomatch h

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {t : Tm s} {U : Ty s}

/-! ## The computed decomposition at a terminal base -/

/-- **A path as computed base: the term is that path.** -/
theorem base_path_term (d : GTy G Δ t U) {p : Path s} (hb : (split d).base = .path p) :
    t = .path p :=
  focus_path t p ((split_base d).symm.trans hb)

/-- **A value as computed base: the term is that value.** -/
theorem base_val_term (d : GTy G Δ t U) {v : Val s} (hb : (split d).base = .val v) :
    t = .val v :=
  focus_val t v ((split_base d).symm.trans hb)

/-- **Then the computed stack is empty**: the split is the stop at the whole derivation. -/
theorem base_path_stop (d : GTy G Δ t U) {p : Path s} (hb : (split d).base = .path p) :
    split d = .stop d := by
  have e := base_path_term d hb
  subst e
  exact split_path d

/-- The same at a value. -/
theorem base_val_stop (d : GTy G Δ t U) {v : Val s} (hb : (split d).base = .val v) :
    split d = .stop d := by
  have e := base_val_term d hb
  subst e
  exact split_val d

/-- No frame at a path base. -/
theorem base_path_depth (d : GTy G Δ t U) {p : Path s} (hb : (split d).base = .path p) :
    (split d).frames.depth = 0 := by
  rw [base_path_stop d hb]
  rfl

/-- No frame at a value base. -/
theorem base_val_depth (d : GTy G Δ t U) {v : Val s} (hb : (split d).base = .val v) :
    (split d).frames.depth = 0 := by
  rw [base_val_stop d hb]
  rfl

/-! ## No step of the pinned reduction -/

/-- **The pinned reduction has no rule at a path.** -/
theorem no_red_path {p : Path s} {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, .path p⟩ c' ρ) : False :=
  nomatch hr

/-- **The pinned reduction has no rule at a value.** -/
theorem no_red_val {v : Val s} {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, .val v⟩ c' ρ) : False :=
  nomatch hr

/-- **A term whose computed base is a path has no step of the pinned reduction.** -/
theorem base_path_no_red (d : GTy G Δ t U) {p : Path s} (hb : (split d).base = .path p)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s} (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    False := by
  have e := base_path_term d hb
  subst e
  exact no_red_path hr

/-- **A term whose computed base is a value has no step of the pinned reduction.** -/
theorem base_val_no_red (d : GTy G Δ t U) {v : Val s} (hb : (split d).base = .val v)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s} (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    False := by
  have e := base_val_term d hb
  subst e
  exact no_red_val hr

end

end ConditionalStep

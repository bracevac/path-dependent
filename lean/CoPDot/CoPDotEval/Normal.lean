import CoPDotEval.Local

/-!
# Typed evaluation and its corollaries, over a sealed store (GDOT-4)

The accepted `eval_evidence` and its corollaries, with their new hypotheses.  The **store
hypotheses** are three, and they are about the context and the seal table, not about the evidence
being run:

* `WF Γ`, the accepted shape condition;
* `SealInv Γ Ξ`, typing and backing of the seals (`Backed.lean`);
* `Potential Ξ φ`, for some `φ` (`Measure.lean`).

Locality of aliases is not among them: every context is local (`local_all`, `Local.lean`).

`Sealed Γ Ξ` bundles them.  The **evidence hypothesis** is backing: every sealed claim in the
evidence is at a sealed anchor, with the bounds of its seal.  (Since GDOT-13 an anchor is a
literal location of the context, a root variable or a nested one; the statements of this file
are the accepted ones, over the changed table and invariant.)

* `EvTy.eval`: a typed and backed state evaluates in finitely many steps to a view at its type,
  with the same subject, and the view is backed.  Preservation and progress give partial
  correctness; `step_acc` gives termination.
* `eval_evidence`: the same for typed and backed path evidence.
* `evidence_live`, `alias_sound`, `evidence_fun_loc`: the accepted corollaries.
* `evidence_not_bot`, `no_top_le_bot`: **consistency**.  No typed and backed evidence at `⊥`; no
  typed and backed coercion from `⊤` to `⊥`.
* Lookup safety (`Live.step`, `lookup_safe`, `evidence_lookup_safe`), with the evidence of the
  targets of path fields backed.
-/

namespace CoPDotEval

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv Head)
open CoPDotAnn (PEv Co PTy CTy)

theorem Steps.trans {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} {e₁ e₂ e₃ : St s}
    (h₁ : Steps Γ Ξ e₁ e₂) (h₂ : Steps Γ Ξ e₂ e₃) : Steps Γ Ξ e₁ e₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- The store hypotheses of evaluation. -/
structure Sealed {s : Sig} (Γ : Ctx s) (Ξ : SealTab s) : Prop where
  wf : WF Γ
  inv : SealInv Γ Ξ
  pot : ∃ φ : Nat → Nat, Potential Ξ φ

section
variable {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} (hS : Sealed Γ Ξ)
include hS

/-- **Typed states evaluate.** -/
theorem EvTy.eval {e : St s} {T : Ty s} (h : EvTy Γ Ξ e T) (hb : e.Backed Ξ) :
    ∃ w, Steps Γ Ξ e (.ret w) ∧ VwTy Γ Ξ w T ∧ w.path = e.path ∧ w.Backed Ξ := by
  obtain ⟨φ, hφ⟩ := hS.pot
  have hacc := step_acc (local_all Γ) hφ e
  induction hacc generalizing T with
  | intro e _ ih =>
      rcases h.progress hS.wf hb with ⟨w, rfl⟩ | ⟨e', hs⟩
      · cases h with
        | ret hw => exact ⟨w, .refl _, hw, rfl, hb⟩
      · obtain ⟨h', hp⟩ := hs.preservation hS.wf hS.inv h hb
        obtain ⟨w, hsteps, hw, hpw, hbw⟩ := ih e' hs h' (hs.backed hS.inv hb)
        exact ⟨w, .step hs hsteps, hw, hpw.trans hp, hbw⟩

/-- Typed and backed path evidence evaluates, in finitely many steps, to a view at its type and at
its original path. -/
theorem eval_evidence {P : PEv s} {T : Ty s} (h : PTy (Joinable Γ) Γ P T) (hb : P.Backed Ξ) :
    ∃ w, Steps Γ Ξ (compile P) (.ret w) ∧ VwTy Γ Ξ w T ∧ w.path = P.path := by
  obtain ⟨w, hs, hw, hp, _⟩ := (compile_typed hS.wf h hb).eval hS (compile_backed P hb)
  exact ⟨w, hs, hw, hp.trans (compile_path P)⟩

/-- The path of typed and backed evidence is live. -/
theorem evidence_live {P : PEv s} {T : Ty s} (h : PTy (Joinable Γ) Γ P T) (hb : P.Backed Ξ) :
    Live Γ P.path := by
  obtain ⟨w, _, hw, hp⟩ := eval_evidence hS h hb
  rw [← hp]
  exact hw.live hS.wf

/-- Alias soundness: evidence at `q.type` has a path whose lookup meets that of `q`. -/
theorem alias_sound {P : PEv s} {q : Path s} (h : PTy (Joinable Γ) Γ P (.sngl q))
    (hb : P.Backed Ξ) : Joinable Γ P.path q := by
  obtain ⟨w, _, hw, hp⟩ := eval_evidence hS h hb
  obtain ⟨p, e, hj, _⟩ := VwTy.canon_sngl hS.wf hw
  subst e
  rw [← hp]
  exact hj

/-- Evidence at a function type has a path whose lookup ends at a location declared at a function
type.  A suspension is not a view at a function type, so the canonical form is the accepted
one. -/
theorem evidence_fun_loc {P : PEv s} {S : Ty s} {U : Ty (s,x)}
    (h : PTy (Joinable Γ) Γ P (.all S U)) (hb : P.Backed Ξ) :
    ∃ (l : Path s) (D : Ty s), LSteps Γ P.path l ∧ Loc Γ l D ∧ CoPDotProbe.head D = .all := by
  obtain ⟨w, _, hw, hp⟩ := eval_evidence hS h hb
  rw [← hp]
  exact VwTy.fun_loc hS.wf hw

/-- **No typed and backed path evidence has the type `⊥`.** -/
theorem evidence_not_bot {P : PEv s} (hb : P.Backed Ξ) : ¬ PTy (Joinable Γ) Γ P .bot := by
  intro h
  obtain ⟨w, _, hw, _⟩ := eval_evidence hS h hb
  exact VwTy.no_bot hS.wf hw

/-- **Consistency.**  Over a sealed store with a variable, no typed and backed coercion goes from
`⊤` to `⊥`.  This is for every coercion of the extended syntax. -/
theorem no_top_le_bot (y : BVar s .var) {c : Co s} (hb : c.Backed Ξ) :
    ¬ CTy (Joinable Γ) Γ c .top .bot :=
  fun hc => evidence_not_bot hS (P := .cast (.cast (.var y) .top) c) ⟨⟨trivial, trivial⟩, hb⟩
    (.cast (.cast .var .top) hc)

/-! ## Lookup safety -/

/-- The target of every path field of every location has typed and backed evidence. -/
def TargetsTyped (Γ : Ctx s) (Ξ : SealTab s) : Prop :=
  ∀ (l : Path s) (T : Ty (s,x)) (a : Label) (q : Path s), Loc Γ l (.mu T) →
    Comp (.trm a (.sngl q)) (T.substPath l) →
    ∃ (Q : PEv s) (U : Ty s), PTy (Joinable Γ) Γ Q U ∧ Q.path = q ∧ Q.Backed Ξ

theorem Live.step (ht : TargetsTyped Γ Ξ) {p p' : Path s} (hs : LStep Γ p p') :
    Live Γ p → Live Γ p' := by
  induction hs with
  | alias hl hc =>
      intro _
      obtain ⟨Q, U, hQ, hq, hbQ⟩ := ht _ _ _ _ hl hc
      rw [← hq]
      exact evidence_live hS hQ hbQ
  | pre a hs ih =>
      intro hp
      obtain ⟨hp, hf⟩ := hp.sel_inv
      exact .sel (ih hp) (hf.of_step hs)

theorem Live.steps_live (ht : TargetsTyped Γ Ξ) {p p' : Path s} (hs : LSteps Γ p p') :
    Live Γ p → Live Γ p' := by
  induction hs with
  | refl => exact id
  | step h _ ih => exact fun hl => ih (Live.step hS ht h hl)

/-- Lookup safety: from a live path, every path the lookup passes is a location or steps on.  The
lookup may go on for ever: the accepted cyclic lookup is untouched. -/
theorem lookup_safe (ht : TargetsTyped Γ Ξ) {p p' : Path s} (hp : Live Γ p)
    (hs : LSteps Γ p p') : (∃ D, Loc Γ p' D) ∨ ∃ p'', LStep Γ p' p'' :=
  (Live.steps_live hS ht hs hp).steps hS.wf

theorem evidence_lookup_safe (ht : TargetsTyped Γ Ξ) {P : PEv s} {T : Ty s}
    (h : PTy (Joinable Γ) Γ P T) (hb : P.Backed Ξ) {p' : Path s} (hs : LSteps Γ P.path p') :
    (∃ D, Loc Γ p' D) ∨ ∃ p'', LStep Γ p' p'' :=
  lookup_safe hS ht (evidence_live hS h hb) hs

end

end CoPDotEval

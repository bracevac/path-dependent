import Coercions.CoPDot.Core.Rules
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Relation
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Conversion
import Coercions.CoPDot.PDot.ReplU
import Coercions.CoPDot.PDot.TypingU
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Evidence
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Terms
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Reskel
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Occurs
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Typing
import Coercions.CoPDot.Core.Proof.CoPDotEval.Shape
import Coercions.CoPDot.Core.Proof.CoPDotEval.Lookup
import Coercions.CoPDot.Core.Proof.CoPDotEval.Resolution
import Coercions.CoPDot.Core.Proof.CoPDotEval.CoInv
import Coercions.CoPDot.Core.Proof.CoPDotEval.Seals
import Coercions.CoPDot.Core.Proof.CoPDotEval.Views
import Coercions.CoPDot.Core.Proof.CoPDotEval.Canon
import Coercions.CoPDot.Core.Proof.CoPDotEval.Eval
import Coercions.CoPDot.Core.Proof.CoPDotStore.Binding
import Coercions.CoPDot.Core.Proof.CoPDotStore.Renaming
import Coercions.CoPDot.Core.Proof.CoPDotStore.Substitution
import Coercions.CoPDot.Core.Proof.CoPDotStore.Instantiate
import Coercions.CoPDot.Core.Proof.CoPDotEval.Backed
import Coercions.CoPDot.Core.Proof.CoPDotEval.Safety
import Coercions.CoPDot.Core.Proof.CoPDotEval.Measure
import Coercions.CoPDot.Core.Proof.CoPDotEval.Local

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotEval/Normal.lean` of the frozen GDOT-80 package (sha256 `58c63337f2e4b908991cb592c06298972b8152d2ec9c6bde5d6b10c61bb89bbb`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotEval.Normal` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe3/CoPDotEval/Normal.lean` (sha256 `a42be98f34c4ee6b4266ad9c161b71e15b6166296ffab8428b0f415a55cb387d`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotEvalW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv Head)

open CoPDotAnnW (PEv Co PTy CTy)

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


end CoPDotEvalW

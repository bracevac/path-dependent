import ReachSubst.Control
import ResultSource.Lifted

/-!
# The accepted elaboration and safety theorems at the closed caller (GDOT-34, new)

The four applications that Codex compiled in the audit of GDOT-33
(`AuditElaboration.lean` in its audit directory, outside the formal inputs of that project), as
named declarations of this project.  They need no hypothesis: `P_typed` is a closed source
derivation, and the accepted theorems are for every closed source derivation.

* `P_initial`: `source_adm` at `P_typed`: an admissible annotation of `P`.
* `P_lifting`: `source_lift` at `P_typed`.  **One admissible annotation is fixed before all
  source executions**; every execution of `P` is lifted from it to a machine run that ends in a
  configuration satisfying the invariant and erasing to the end of the execution.
* `P_reached`: `lift_known` at `P_typed` and the trace: a run to a configuration `st` with
  `Ok st (⊤.rename ρ)` and `st.erase = ⟨γ2, reduct⟩`.
* `P_reached_safe`: `source_safety` at the end of the trace.
* `P_annotated_and_source`: the run of `P_reached` together with the theorem of GDOT-33 that the
  reduct has no source typing, at any type, in the context and claim environment of the call.

These are existence statements.  The annotation of `P_lifting` and `P_reached` is the witness of
the accepted existence proof; nothing here says what it is.  `ReachElab/Annot.lean` exhibits one
annotation, and `ReachElab/Run.lean` runs that one.
-/

namespace ReachElab

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Tm Conf Reds NormForm PathSafe Step)
open CoPDotProbe (PRel)
open CoPDotAnn
open CoPDotEval (SealTab)
open CoPDotMach
open SealStore (Adm)
open SealSource (STy)
open ReachSubst

/-- An admissible annotation of the closed caller. -/
theorem P_initial :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = P :=
  SealSource.source_adm P_typed

/-- **Uniform lifting**: one admissible annotation, fixed before the executions. -/
theorem P_lifting :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = P ∧
      ∀ {c : Conf}, Reds ⟨[], .nil, P⟩ c →
        ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
          MSteps (Cfg.init a) st ρ ∧ Ok st (Ty.top.rename ρ) ∧ st.erase = c :=
  SealSource.source_lift P_typed

/-- **At the trace**: a run to a configuration that satisfies the invariant and erases exactly
to the substituted body over the store with `o` and `h`. -/
theorem P_reached :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = P ∧
      ∃ (st : Cfg ((([] : Sig),x),x)) (ρ : Rename [] ((([] : Sig),x),x)),
        MSteps (Cfg.init a) st ρ ∧ Ok st (Ty.top.rename ρ) ∧
          st.erase = ⟨((([] : Sig),x),x), γ2, reduct⟩ :=
  ResultSource.lift_known P_typed trace

/-- Safety at the end of the trace. -/
theorem P_reached_safe :
    (NormForm reduct ∨ ∃ c', Step ⟨((([] : Sig),x),x), γ2, reduct⟩ c') ∧
      ∀ p, reduct = .path p → PathSafe γ2 p :=
  SealSource.source_safety P_typed trace

/-- **The annotated run and the source boundary together**: the reached configuration is the
erasure of a configuration that satisfies the machine invariant, and its term has no source
typing, at any type, in the context and claim environment of the call. -/
theorem P_annotated_and_source :
    (∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = P ∧
      ∃ (st : Cfg ((([] : Sig),x),x)) (ρ : Rename [] ((([] : Sig),x),x)),
        MSteps (Cfg.init a) st ρ ∧ Ok st (Ty.top.rename ρ) ∧
          st.erase = ⟨((([] : Sig),x),x), γ2, reduct⟩) ∧
      ∀ T : Ty ((([] : Sig),x),x), ¬ Nonempty (STy Gh Δh reduct T) :=
  ⟨P_reached, reached_not_typed⟩

end ReachElab

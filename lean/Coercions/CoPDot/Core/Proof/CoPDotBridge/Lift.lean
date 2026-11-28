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
import Coercions.CoPDot.Core.Proof.CoPDotEval.Normal
import Coercions.CoPDot.Core.Proof.CoPDotStore.Corollaries
import Coercions.CoPDot.Core.Proof.CoPDotStore.CtxRename
import Coercions.CoPDot.Core.Proof.SealPaths.Rank
import Coercions.CoPDot.Core.Proof.SealPaths.Alloc
import Coercions.CoPDot.Core.Proof.CoPDotStore.Store
import Coercions.CoPDot.Core.Proof.SealStore.Tables
import Coercions.CoPDot.Core.Proof.LocSeals.Finite
import Coercions.CoPDot.Core.Proof.LocSeals.Opening
import Coercions.CoPDot.Core.Proof.NestedStore.Meta
import Coercions.CoPDot.Core.Proof.NestedStore.Collect
import Coercions.CoPDot.Core.Proof.NestedStore.Subst
import Coercions.CoPDot.Core.Proof.SealStore.Static
import Coercions.CoPDot.Core.Proof.CoPDotStore.Open
import Coercions.CoPDot.Core.Proof.CoPDotStore.SourceLookup
import Coercions.CoPDot.Core.Proof.NestedStore.Store
import Coercions.CoPDot.Core.Proof.CoPDotMach.Raw
import Coercions.CoPDot.Core.Proof.CoPDotMach.Runtime
import Coercions.CoPDot.Core.Proof.CoPDotMach.Machine
import Coercions.CoPDot.Core.Proof.CoPDotMach.Erase
import Coercions.CoPDot.Core.Proof.CoPDotMach.Tools
import Coercions.CoPDot.Core.Proof.CoPDotMach.Admin

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotBridge/Lift.lean` of the frozen GDOT-80 package (sha256 `bb9827e12e0982414d37e56afc71dc525d2a4747f131c276e437a8bb0eae941c`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotBridge.Lift` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe6/CoPDotBridge/Lift.lean` (sha256 `183165d13dad7a96a3bbe78be282c9fe048b31aa908287c495e3513aa453d544`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotBridgeW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Store Lookups Conf Red Reds NormForm PathSafe)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW (Joinable WF SealTab)

open CoPDotStoreW (AStore StoreTy)

open CoPDotMachW

open SealStoreW

open NestedStoreW


theorem _root_.CoPDotMachW.MSteps.of_asteps {s s' : Sig} {c c₁ : Cfg s} {c₂ : Cfg s'} {ρ : Rename s s'}
    (hs : ASteps c c₁) (h : MSteps c₁ c₂ ρ) : MSteps c c₂ ρ := by
  induction hs with
  | refl => exact h
  | step h₁ _ ih =>
      have h' := MSteps.step (.adm h₁) (ih h)
      rw [Rename.id_comp] at h'
      exact h'


theorem _root_.CoPDotMachW.MSteps.single {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {ρ : Rename s s'}
    (h : MStep c c' ρ) : MSteps c c' ρ := by
  have h' := MSteps.step h .refl
  rw [Rename.comp_id] at h'
  exact h'


theorem _root_.CoPDotMachW.MSteps.trans {s s' s'' : Sig} {c : Cfg s} {c' : Cfg s'} {c'' : Cfg s''}
    {ρ : Rename s s'} {ρ' : Rename s' s''} (h₁ : MSteps c c' ρ) (h₂ : MSteps c' c'' ρ') :
    MSteps c c'' (ρ.comp ρ') := by
  induction h₁ with
  | refl =>
      rw [Rename.id_comp]
      exact h₂
  | step h _ ih =>
      rw [Rename.comp_assoc]
      exact .step h (ih h₂)


theorem _root_.CoPDotMachW.ASteps.erase {s : Sig} {c c' : Cfg s} (h : ASteps c c') : c'.erase = c.erase := by
  induction h with
  | refl => rfl
  | step h₁ _ ih => rw [ih, h₁.erase]


/-- Two configurations over one scope with the same erasure have the same erased store and the
same erased term. -/
theorem erase_parts {s : Sig} {c₁ c : Cfg s} (e : c₁.erase = c.erase) :
    c₁.σ.plain.erase = c.σ.plain.erase ∧
      plug (eraseK c₁.K) c₁.r.erase = plug (eraseK c.K) c.r.erase := by
  have e' : (⟨s, c₁.σ.plain.erase, plug (eraseK c₁.K) c₁.r.erase⟩ : Conf)
      = ⟨s, c.σ.plain.erase, plug (eraseK c.K) c.r.erase⟩ := e
  injection e' with _ h₁ h₂
  exact ⟨h₁, h₂⟩


/-- A source step from the erasure of `c₁` is a source step from an equal erasure. -/
theorem red_of_erase_eq {s : Sig} {c₁ c : Cfg s} (e : c₁.erase = c.erase) {d : Conf}
    {ρ : Rename s d.s} (h : Red c₁.erase d ρ) : Red c.erase d ρ := by
  obtain ⟨h₁, h₂⟩ := erase_parts e
  have h' : Red ⟨s, c₁.σ.plain.erase, plug (eraseK c₁.K) c₁.r.erase⟩ d ρ := h
  rw [h₁, h₂] at h'
  exact h'


/-- **A final configuration erases to a source normal form.**  A final sealed literal erases to
the literal, a value. -/
theorem _root_.CoPDotMachW.Final.normForm {s : Sig} {c : Cfg s} (h : Final c) : NormForm c.erase.tm := by
  cases h with
  | path => exact .nf_path
  | val => exact .nf_val
  | valS => exact .nf_val


/-- The erased term of a configuration, when an administratively reachable one is final. -/
theorem normForm_of_asteps {s : Sig} {c c₁ : Cfg s} (hs : ASteps c c₁) (hf : Final c₁) :
    NormForm c.erase.tm := by
  have h := hf.normForm
  have h' : NormForm (plug (eraseK c₁.K) c₁.r.erase) := h
  rw [(erase_parts (ASteps.erase hs)).2] at h'
  exact h'


/-- The erasure of a configuration that satisfies the invariant is a source normal form or takes a
source step. -/
theorem _root_.CoPDotMachW.Ok.erase_progress {s : Sig} {c : Cfg s} {A : Ty s} (h : Ok c A) :
    NormForm c.erase.tm ∨ ∃ d, PDotU.Step c.erase d := by
  obtain ⟨c₁, hs, hok, hres⟩ := admin_progress h
  rcases hres with hf | ⟨s', c₂, ρ, hr⟩
  · exact .inl (normForm_of_asteps hs hf)
  · exact .inr ⟨c₂.erase, ρ, red_of_erase_eq (ASteps.erase hs) (hr.erase hok)⟩


/-- One source step from the erasure of a configuration that satisfies the invariant is matched by
a machine run to a configuration with exactly the requested erasure. -/
theorem lift_step {s : Sig} {c : Cfg s} {A : Ty s} (h : Ok c A) {d : Conf} {ρ : Rename s d.s}
    (hr : Red c.erase d ρ) :
    ∃ c' : Cfg d.s, MSteps c c' ρ ∧ Ok c' (A.rename ρ) ∧ c'.erase = d := by
  obtain ⟨c₁, hs, hok, hres⟩ := admin_progress h
  rcases hres with hf | ⟨s', c₂, ρ₂, hr₂⟩
  · -- a source normal form does not reduce
    exact (NormForm.no_red (normForm_of_asteps hs hf) hr).elim
  · -- the real step erases to a source step from the same configuration: source determinism
    have hr₂' : Red c.erase c₂.erase ρ₂ := red_of_erase_eq (ASteps.erase hs) (hr₂.erase hok)
    obtain ⟨e₁, e₂⟩ := Red.det hr₂' hr
    subst e₁
    cases e₂
    exact ⟨c₂, MSteps.of_asteps hs (MSteps.single (.real hr₂)), hr₂.preservation hok, rfl⟩


theorem lift_reds_aux {e d : Conf} (hr : Reds e d) :
    ∀ {s : Sig} (c : Cfg s) (A : Ty s), Ok c A → c.erase = e →
      ∃ (c' : Cfg d.s) (ρ : Rename s d.s), MSteps c c' ρ ∧ Ok c' (A.rename ρ) ∧ c'.erase = d := by
  induction hr with
  | refl =>
      intro s c A h e
      subst e
      have h' : Ok c (A.rename (Rename.id (s := s))) := by
        rw [Ty.rename_id]
        exact h
      exact ⟨c, Rename.id, .refl, h', rfl⟩
  | step hstep _ ih =>
      intro s c A h e
      subst e
      obtain ⟨ρ, hred⟩ := hstep
      obtain ⟨c₁, hs₁, hok₁, e₁⟩ := lift_step h hred
      obtain ⟨c', ρ', hs', hok', e'⟩ := ih c₁ _ hok₁ e₁
      exact ⟨c', ρ.comp ρ', hs₁.trans hs',
        (congrArg (Ok c') (Ty.rename_rename A ρ ρ')).mp hok', e'⟩


/-- A source execution from the erasure of a configuration that satisfies the invariant is matched
by a machine run: the reached configuration is over the scope of the source configuration, has
exactly that configuration as its erasure, and satisfies the invariant at the answer type renamed
along the run. -/
theorem lift_reds {s : Sig} {c : Cfg s} {A : Ty s} (h : Ok c A) {d : Conf}
    (hr : Reds c.erase d) :
    ∃ (c' : Cfg d.s) (ρ : Rename s d.s), MSteps c c' ρ ∧ Ok c' (A.rename ρ) ∧ c'.erase = d :=
  lift_reds_aux hr c A h rfl


/-- **Every source execution from the erasure of a closed admissible term is lifted.**  The
annotation `a`, with its seals, is fixed before the execution: every source configuration reached
from `a.erase` is the erasure of a machine configuration reached from `Cfg.init a`, over the same
scope, with the composed renaming, satisfying the invariant at the answer type renamed along the
run. -/
theorem reach_annotated {a : ATm []} {T : Ty []}
    (ha : Adm (Eq : PRel []) .nil SealTab.empty a T) {c : Conf}
    (hc : Reds ⟨[], .nil, a.erase⟩ c) :
    ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
      MSteps (Cfg.init a) st ρ ∧ Ok st (T.rename ρ) ∧ st.erase = c :=
  lift_reds (Ok.init ha) hc


/-- If the erasure of a configuration that satisfies the invariant is a path, the lookup of that
path in the erased store is safe.  The configuration may have administrative work left. -/
theorem _root_.CoPDotMachW.Ok.path_safe {s : Sig} {c : Cfg s} {A : Ty s} (h : Ok c A) {p : Path s}
    (hp : c.erase.tm = .path p) : PathSafe c.erase.store p := by
  obtain ⟨c₁, hs, hok, hres⟩ := admin_progress h
  obtain ⟨hσ, ht⟩ := erase_parts (ASteps.erase hs)
  have hp' : plug (eraseK c.K) c.r.erase = .path p := hp
  rcases hres with hf | ⟨s', c₂, ρ, hr⟩
  · cases hf with
    | path =>
        cases hok with
        | intro hst hrun hrb hK hKb =>
            cases hrun with
            | tm htm =>
                cases htm with
                | path hP hpp =>
                    -- the erased term of the final path is the path in focus; its evidence is
                    -- typed and backed, and the typed store supplies the backed lookup targets
                    have e : Tm.path _ = Tm.path p := ht.trans hp'
                    cases e
                    have hsafe := hst.path_safe hP hrb
                    rw [hpp] at hsafe
                    show PathSafe c.σ.plain.erase _
                    rw [← hσ]
                    exact hsafe
    | val =>
        have e : Tm.val _ = Tm.path p := ht.trans hp'
        cases e
    | valS =>
        have e : Tm.val _ = Tm.path p := ht.trans hp'
        cases e
  · -- a real step would erase to a source step from a path
    have hn : NormForm c₁.erase.tm := by
      show NormForm (plug (eraseK c₁.K) c₁.r.erase)
      rw [ht, hp']
      exact .nf_path
    exact (NormForm.no_red hn (hr.erase hok)).elim


/-- **Source-reduction safety of the erasure of an admissible annotation.**  Let `a` be a closed
annotated term that is admissible: typed at the relation "equality" and backed by the empty seal
table.  Then every configuration `d` that the **pinned pDOT reduction** reaches from the erasure
of `a` is a normal form or takes a source step, and when its term is a path, the lookup of that
path in its store is safe.

The premise is admissibility of the annotation.  No source typing derivation of `a.erase` is
assumed or produced.  Path safety is not termination of lookup: a safe path may be cyclic. -/
theorem admissible_erasure_safety {a : ATm []} {T : Ty []}
    (ha : Adm (Eq : PRel []) .nil SealTab.empty a T) {d : Conf}
    (hd : Reds ⟨[], .nil, a.erase⟩ d) :
    (NormForm d.tm ∨ ∃ d', PDotU.Step d d') ∧
      (∀ p, d.tm = .path p → PathSafe d.store p) := by
  obtain ⟨st, ρ, _, hok, est⟩ := reach_annotated ha hd
  rw [← est]
  exact ⟨hok.erase_progress, fun p hp => hok.path_safe hp⟩


end CoPDotBridgeW

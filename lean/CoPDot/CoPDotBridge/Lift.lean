import CoPDotMach.Admin

/-!
# Safety of the erasure of an admissible term (GDOT-7; over nested seal stores since GDOT-16)

Extended copy of the accepted `probes/guarded-recursive/probe6/CoPDotBridge/Lift.lean`.  The
source relations are the pinned pDOT ones, unchanged: `Red`, `Reds`, `NormForm`, `PathSafe`.

*Changed for GDOT-16.*  The machine is the machine of GDOT-15, over stores with the seal metadata
of their literal trees (`NestedStore.NStore`, `NStoreTy`), and an admissible term is a term of
that calculus: a sealed literal carries the metadata of its whole tree.  The statements
`Ok.consistent` and `erasure_consistent` name `NStoreTy`; `Ok.path_safe` uses
`NStoreTy.path_safe`.  The proofs are the accepted ones: they use the invariant `Ok`, its
preservation and progress, administrative termination, one-step forward erasure and the
determinism of the source reduction, and none of them looks inside a store.

1. **Erasure of a configuration.**  `Final.normForm`: a final configuration erases to a source
   normal form; a final sealed literal erases to the literal.  `Ok.erase_progress`: the erasure of
   a configuration that satisfies the invariant is a normal form or takes a source step.
2. **Execution lifting.**  `lift_step`: from `Ok c A` and a **specified** source step
   `Red c.erase d ρ`, a machine run `MSteps c c' ρ`, finitely many administrative steps and one
   real step, to a configuration over the scope of `d` with `Ok c' (A.rename ρ)` and
   `c'.erase = d`.  The real step's erasure is identified with `d`, and its renaming with `ρ`, by
   the source's `Red.det`; the other outcome of `admin_progress`, a final configuration, is
   excluded because a normal form does not reduce.  The real step may be either allocation of a
   sealed literal (`letS`, `letValS`): both erase to `red_let_val`.  `lift_reds`: the same along
   `Reds`, with the composed renaming.  No determinism of the machine is used.
3. **A fixed annotation.**  `reach_annotated`: for a closed **admissible** term `a`, every source
   configuration reached from `a.erase` is the erasure of a machine configuration reached from
   `Cfg.init a`, satisfying the invariant at the answer type renamed into its scope.  The
   annotation and its seals are an input; nothing is chosen after an execution is seen.
4. **A path in focus.**  `Ok.path_safe`: if the erasure of a configuration that satisfies the
   invariant is a path `p`, then `PathSafe` holds of `p` in the erased store.  The configuration
   need not be final: pending casts and coercion frames are run by `admin_progress`, a real step
   is impossible because it would erase to a source step from a path, and at the final path the
   typed and backed evidence gives `NStoreTy.path_safe`.  The backed lookup targets are supplied
   by the store typing, not assumed.
5. **`admissible_erasure_safety`**, the theorem of this stage.
6. `Ok.consistent`, `erasure_consistent`: consistency of the store along an execution.

Not ported from the accepted file: `source_reach`, `source_init` and `source_safety`, which start
from a derivation of the source typing `HasTy` and use the annotation theorem of probe 2.  It
gives a typed annotation and does not record that it is backed, so it does not give an admissible
one as it stands.  Nothing here starts from `HasTy`.

Scope: a reachable source configuration is a normal form or steps, and a path in focus has safe
lookup.  This is not a source typing of the reached configuration, not termination of path lookup,
and not a statement about divergence.
-/

namespace CoPDotBridge

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Store Lookups Conf Red Reds NormForm PathSafe)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval (Joinable WF SealTab)
open CoPDotStore (AStore StoreTy)
open CoPDotMach
open SealStore
open NestedStore

/-! ## Runs -/

theorem _root_.CoPDotMach.MSteps.of_asteps {s s' : Sig} {c c₁ : Cfg s} {c₂ : Cfg s'} {ρ : Rename s s'}
    (hs : ASteps c c₁) (h : MSteps c₁ c₂ ρ) : MSteps c c₂ ρ := by
  induction hs with
  | refl => exact h
  | step h₁ _ ih =>
      have h' := MSteps.step (.adm h₁) (ih h)
      rw [Rename.id_comp] at h'
      exact h'

theorem _root_.CoPDotMach.MSteps.single {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {ρ : Rename s s'}
    (h : MStep c c' ρ) : MSteps c c' ρ := by
  have h' := MSteps.step h .refl
  rw [Rename.comp_id] at h'
  exact h'

theorem _root_.CoPDotMach.MSteps.trans {s s' s'' : Sig} {c : Cfg s} {c' : Cfg s'} {c'' : Cfg s''}
    {ρ : Rename s s'} {ρ' : Rename s' s''} (h₁ : MSteps c c' ρ) (h₂ : MSteps c' c'' ρ') :
    MSteps c c'' (ρ.comp ρ') := by
  induction h₁ with
  | refl =>
      rw [Rename.id_comp]
      exact h₂
  | step h _ ih =>
      rw [Rename.comp_assoc]
      exact .step h (ih h₂)

/-! ## Erasure of administrative runs and of final configurations -/

theorem _root_.CoPDotMach.ASteps.erase {s : Sig} {c c' : Cfg s} (h : ASteps c c') : c'.erase = c.erase := by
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
theorem _root_.CoPDotMach.Final.normForm {s : Sig} {c : Cfg s} (h : Final c) : NormForm c.erase.tm := by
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
theorem _root_.CoPDotMach.Ok.erase_progress {s : Sig} {c : Cfg s} {A : Ty s} (h : Ok c A) :
    NormForm c.erase.tm ∨ ∃ d, PDot.Source.Step c.erase d := by
  obtain ⟨c₁, hs, hok, hres⟩ := admin_progress h
  rcases hres with hf | ⟨s', c₂, ρ, hr⟩
  · exact .inl (normForm_of_asteps hs hf)
  · exact .inr ⟨c₂.erase, ρ, red_of_erase_eq (ASteps.erase hs) (hr.erase hok)⟩

/-! ## Lifting source execution -/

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

/-! ## A path in focus -/

/-- If the erasure of a configuration that satisfies the invariant is a path, the lookup of that
path in the erased store is safe.  The configuration may have administrative work left. -/
theorem _root_.CoPDotMach.Ok.path_safe {s : Sig} {c : Cfg s} {A : Ty s} (h : Ok c A) {p : Path s}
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

/-! ## Safety of the erasure -/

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
    (NormForm d.tm ∨ ∃ d', PDot.Source.Step d d') ∧
      (∀ p, d.tm = .path p → PathSafe d.store p) := by
  obtain ⟨st, ρ, _, hok, est⟩ := reach_annotated ha hd
  rw [← est]
  exact ⟨hok.erase_progress, fun p hp => hok.path_safe hp⟩

/-- The invariant gives backing of the running component and of every frame. -/
theorem _root_.CoPDotMach.Ok.backed {s : Sig} {c : Cfg s} {A : Ty s} (h : Ok c A) :
    RunBacked c.σ.seals c.r ∧ KBacked c.σ.seals c.K := by
  cases h with
  | intro _ _ hrb _ hkb => exact ⟨hrb, hkb⟩

/-! ## Consistency along an execution -/

/-- A configuration that satisfies the invariant has an admissibly typed store, and over every
typing of it no typed and backed coercion goes from `⊤` to `⊥`. -/
theorem _root_.CoPDotMach.Ok.consistent {s : Sig} {c : Cfg s} {A : Ty s} (h : Ok c A) :
    (∃ Γ, NStoreTy c.σ Γ) ∧
      ∀ (Γ : Ctx s), NStoreTy c.σ Γ → ∀ k : Co s, k.Backed c.σ.seals →
        ¬ CTy (Joinable Γ) Γ k .top .bot := by
  refine ⟨?_, fun Γ hΓ k hb => hΓ.consistent hb⟩
  cases h with
  | intro hσ _ _ _ _ => exact ⟨_, hσ⟩

/-- Consistency at every source configuration reached from the erasure of an admissible term: it
is the erasure of a machine configuration whose store is admissibly typed and consistent. -/
theorem erasure_consistent {a : ATm []} {T : Ty []}
    (ha : Adm (Eq : PRel []) .nil SealTab.empty a T) {d : Conf}
    (hd : Reds ⟨[], .nil, a.erase⟩ d) :
    ∃ st : Cfg d.s, st.erase = d ∧ (∃ Γ, NStoreTy st.σ Γ) ∧
      ∀ (Γ : Ctx d.s), NStoreTy st.σ Γ → ∀ k : Co d.s, k.Backed st.σ.seals →
        ¬ CTy (Joinable Γ) Γ k .top .bot := by
  obtain ⟨st, ρ, _, hok, est⟩ := reach_annotated ha hd
  exact ⟨st, est, hok.consistent⟩

end CoPDotBridge

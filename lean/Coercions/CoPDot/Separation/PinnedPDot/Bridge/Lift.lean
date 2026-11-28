import Coercions.CoPDot.Separation.PinnedPDot.Mach.Tools
import Coercions.CoPDot.Separation.PinnedPDot.Ann.Annotation

/-!
# The source-safety bridge

From the machine of probe 5 to the pDOT source: its `HasTy`, `Red`, `Reds`, `NormForm` and
`PathSafe`, as pinned.

1. **Erasure of a typed configuration.**  `Final.normForm`: a final configuration erases to a
   source normal form.  `Ok.erase_progress`: the erasure of a configuration that satisfies the
   invariant is a normal form or takes a source step.
2. **Execution lifting.**  `lift_step`: from `Ok c A` and a source step `Red c.erase d ρ`, a
   machine run `MSteps c c' ρ`, finitely many administrative steps and one real step, to a
   configuration over the scope of `d` with `Ok c' (A.rename ρ)` and `c'.erase = d`.  The real
   step's erasure is identified with `d`, and its renaming with `ρ`, by the source's `Red.det`;
   the other outcome of `admin_progress`, a final configuration, is excluded because a normal
   form does not reduce.  `lift_reds`: the same along `Reds`, with the composed renaming.  No
   determinism of the machine is used.
3. **A fixed annotation.**  `reach_annotated`: for a closed annotated term `a` typed at equality,
   every source configuration reached from `a.erase` is the erasure of a machine configuration
   reached from `Cfg.init a`, satisfying the invariant at the answer type renamed into its scope.
   `source_reach`: for a source derivation, by probe 2's `annotation_static`; one annotation is
   chosen before the execution and serves all of them.
4. **Source safety.**  `Ok.path_safe`: if the erasure of a configuration that satisfies the
   invariant is a path `p`, then `PathSafe` holds of `p` in the erased store.  The configuration
   need not be final: pending casts and coercion frames are run by `admin_progress`, a real step
   is impossible because it would erase to a source step from a path, and at the final path the
   typed evidence gives probe 4's `path_safe`.  `source_safety` is the theorem for the source.
5. **Consistency of a typed store.**  `StoreTy.consistent`: over any typed store, the empty one
   included, no coercion is typed from `⊤` to `⊥`.  Probe 3's `no_top_le_bot` needs a variable;
   the proof extends the store by an identity lambda and weakens the coercion.

Scope of `source_safety`: a reachable source configuration is a normal form or steps, and a path
in focus has safe lookup.  It does not give a source typing of the reached configuration, nor
termination of path lookup, nor a statement about divergence.
-/

namespace PinnedPDot.Bridge

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Store Lookups Conf Red Reds NormForm PathSafe HasTy)
open CoPDotProbe (PRel Conv)
open PinnedPDot.Ann
open PinnedPDot.Eval (Joinable WF)
open PinnedPDot.Store (AStore StoreTy)
open PinnedPDot.Mach

/-! ## Runs -/

theorem _root_.PinnedPDot.Mach.MSteps.of_asteps {s s' : Sig} {c c₁ : Cfg s} {c₂ : Cfg s'} {ρ : Rename s s'}
    (hs : ASteps c c₁) (h : MSteps c₁ c₂ ρ) : MSteps c c₂ ρ := by
  induction hs with
  | refl => exact h
  | step h₁ _ ih =>
      have h' := MSteps.step (.adm h₁) (ih h)
      rw [Rename.id_comp] at h'
      exact h'

theorem _root_.PinnedPDot.Mach.MSteps.single {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {ρ : Rename s s'}
    (h : MStep c c' ρ) : MSteps c c' ρ := by
  have h' := MSteps.step h .refl
  rw [Rename.comp_id] at h'
  exact h'

theorem _root_.PinnedPDot.Mach.MSteps.trans {s s' s'' : Sig} {c : Cfg s} {c' : Cfg s'} {c'' : Cfg s''}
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

theorem _root_.PinnedPDot.Mach.ASteps.erase {s : Sig} {c c' : Cfg s} (h : ASteps c c') : c'.erase = c.erase := by
  induction h with
  | refl => rfl
  | step h₁ _ ih => rw [ih, h₁.erase]

/-- Two configurations over one scope with the same erasure have the same erased store and the
same erased term. -/
theorem erase_parts {s : Sig} {c₁ c : Cfg s} (e : c₁.erase = c.erase) :
    c₁.σ.erase = c.σ.erase ∧
      plug (eraseK c₁.K) c₁.r.erase = plug (eraseK c.K) c.r.erase := by
  have e' : (⟨s, c₁.σ.erase, plug (eraseK c₁.K) c₁.r.erase⟩ : Conf)
      = ⟨s, c.σ.erase, plug (eraseK c.K) c.r.erase⟩ := e
  injection e' with _ h₁ h₂
  exact ⟨h₁, h₂⟩

/-- A source step from the erasure of `c₁` is a source step from an equal erasure. -/
theorem red_of_erase_eq {s : Sig} {c₁ c : Cfg s} (e : c₁.erase = c.erase) {d : Conf}
    {ρ : Rename s d.s} (h : Red c₁.erase d ρ) : Red c.erase d ρ := by
  obtain ⟨h₁, h₂⟩ := erase_parts e
  have h' : Red ⟨s, c₁.σ.erase, plug (eraseK c₁.K) c₁.r.erase⟩ d ρ := h
  rw [h₁, h₂] at h'
  exact h'

/-- A final configuration erases to a source normal form. -/
theorem _root_.PinnedPDot.Mach.Final.normForm {s : Sig} {c : Cfg s} (h : Final c) : NormForm c.erase.tm := by
  cases h with
  | path => exact .nf_path
  | val => exact .nf_val

/-- The erased term of a configuration, when an administratively reachable one is final. -/
theorem normForm_of_asteps {s : Sig} {c c₁ : Cfg s} (hs : ASteps c c₁) (hf : Final c₁) :
    NormForm c.erase.tm := by
  have h := hf.normForm
  have h' : NormForm (plug (eraseK c₁.K) c₁.r.erase) := h
  rw [(erase_parts (ASteps.erase hs)).2] at h'
  exact h'

/-- The erasure of a configuration that satisfies the invariant is a source normal form or takes a
source step. -/
theorem _root_.PinnedPDot.Mach.Ok.erase_progress {s : Sig} {c : Cfg s} {A : Ty s} (h : Ok c A) :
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

/-- For a closed annotated term typed by the static rules: every source configuration reached
from its erasure is the erasure of a machine configuration reached from its initial
configuration. -/
theorem reach_annotated {a : ATm []} {T : Ty []} (ha : TTy (Eq : PRel []) .nil a T) {c : Conf}
    (hc : Reds ⟨[], .nil, a.erase⟩ c) :
    ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
      MSteps (Cfg.init a) st ρ ∧ Ok st (T.rename ρ) ∧ st.erase = c :=
  lift_reds (Ok.init ha) hc

/-- The same for a source derivation.  The annotation is chosen once, before any execution. -/
theorem source_reach {t : Tm []} {T : Ty []} (d : HasTy .nil t T) :
    ∃ a : ATm [], TTy (Eq : PRel []) .nil a T ∧ a.erase = t ∧
      ∀ {c : Conf}, Reds ⟨[], .nil, t⟩ c →
        ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
          MSteps (Cfg.init a) st ρ ∧ Ok st (T.rename ρ) ∧ st.erase = c := by
  obtain ⟨a, ha, e⟩ := annotation_static d
  subst e
  exact ⟨a, ha, rfl, fun hc => reach_annotated ha hc⟩

/-- A typed source program has an annotation whose initial configuration satisfies the
invariant. -/
theorem source_init {t : Tm []} {T : Ty []} (d : HasTy .nil t T) :
    ∃ a : ATm [], TTy (Eq : PRel []) .nil a T ∧ a.erase = t ∧ Ok (Cfg.init a) T := by
  obtain ⟨a, ha, e⟩ := annotation_static d
  exact ⟨a, ha, e, Ok.init ha⟩

/-! ## A path in focus -/

/-- If the erasure of a configuration that satisfies the invariant is a path, the lookup of that
path in the erased store is safe.  The configuration may have administrative work left. -/
theorem _root_.PinnedPDot.Mach.Ok.path_safe {s : Sig} {c : Cfg s} {A : Ty s} (h : Ok c A) {p : Path s}
    (hp : c.erase.tm = .path p) : PathSafe c.erase.store p := by
  obtain ⟨c₁, hs, hok, hres⟩ := admin_progress h
  obtain ⟨hσ, ht⟩ := erase_parts (ASteps.erase hs)
  have hp' : plug (eraseK c.K) c.r.erase = .path p := hp
  rcases hres with hf | ⟨s', c₂, ρ, hr⟩
  · cases hf with
    | path =>
        cases hok with
        | intro hst hrun hK =>
            cases hrun with
            | tm htm =>
                cases htm with
                | path hP hpp =>
                    -- the erased term of the final path is the path in focus
                    have e : Tm.path _ = Tm.path p := ht.trans hp'
                    cases e
                    have hsafe := PinnedPDot.Store.path_safe hst hP
                    rw [hpp] at hsafe
                    show PathSafe c.σ.erase _
                    rw [← hσ]
                    exact hsafe
    | val =>
        have e : Tm.val _ = Tm.path p := ht.trans hp'
        cases e
  · -- a real step would erase to a source step from a path
    have hn : NormForm c₁.erase.tm := by
      show NormForm (plug (eraseK c₁.K) c₁.r.erase)
      rw [ht, hp']
      exact .nf_path
    exact (NormForm.no_red hn (hr.erase hok)).elim

/-! ## Source safety -/

/-- Safety of the pinned pDOT source.  A configuration reached from a closed typed program is a
normal form or takes a step, and when it is a path the lookup of that path is safe. -/
theorem source_safety {t : Tm []} {T : Ty []} (d : HasTy .nil t T) {c : Conf}
    (hc : Reds ⟨[], .nil, t⟩ c) :
    (NormForm c.tm ∨ ∃ c', PDot.Source.Step c c') ∧
      (∀ p, c.tm = .path p → PathSafe c.store p) := by
  obtain ⟨a, _, _, hreach⟩ := source_reach d
  obtain ⟨st, ρ, _, hok, est⟩ := hreach hc
  rw [← est]
  exact ⟨hok.erase_progress, fun p hp => hok.path_safe hp⟩

/-! ## Consistency of a typed store -/

/-- Over any typed store, the empty one included, no coercion is typed from `⊤` to `⊥`. -/
theorem _root_.PinnedPDot.Store.StoreTy.consistent {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {c : Co s} :
    ¬ CTy (Joinable Γ) Γ c .top .bot := by
  intro hc
  -- extend the store by an identity lambda, so that the context has a variable
  have hv : VTy (Joinable Γ) Γ (.lam .top (.path (.var .here) (.var .here))) (.all .top .top) :=
    .lam (.path .var rfl)
  have hσ' : StoreTy (σ.cons _) (Γ.cons (.all .top .top)) := .cons hσ hv
  have hc' := hc.weaken (PinnedPDot.Store.Joinable.lift_le Γ (.all .top .top)) (.all .top .top)
  exact PinnedPDot.Eval.no_top_le_bot hσ'.wf .here hc'

/-- A configuration that satisfies the invariant has a typed store, and every typing of its store
is consistent.  No uniqueness of the context is used. -/
theorem _root_.PinnedPDot.Mach.Ok.consistent {s : Sig} {c : Cfg s} {A : Ty s} (h : Ok c A) :
    (∃ Γ, StoreTy c.σ Γ) ∧
      ∀ (Γ : Ctx s), StoreTy c.σ Γ → ∀ k : Co s, ¬ CTy (Joinable Γ) Γ k .top .bot := by
  refine ⟨?_, fun Γ hΓ k => hΓ.consistent⟩
  cases h with
  | intro hσ _ _ => exact ⟨_, hσ⟩

/-- Consistency at every source configuration reached from a typed program: it is the erasure of a
machine configuration whose store is typed, and every typing of that store is consistent. -/
theorem source_consistent {t : Tm []} {T : Ty []} (d : HasTy .nil t T) {c : Conf}
    (hc : Reds ⟨[], .nil, t⟩ c) :
    ∃ st : Cfg c.s, st.erase = c ∧ (∃ Γ, StoreTy st.σ Γ) ∧
      ∀ (Γ : Ctx c.s), StoreTy st.σ Γ → ∀ k : Co c.s, ¬ CTy (Joinable Γ) Γ k .top .bot := by
  obtain ⟨a, _, _, hreach⟩ := source_reach d
  obtain ⟨st, ρ, _, hok, est⟩ := hreach hc
  exact ⟨st, est, hok.consistent⟩

end PinnedPDot.Bridge

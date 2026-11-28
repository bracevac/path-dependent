import Coercions.CoPDot.Separation.PinnedPDot.Store.Open

/-!
# The context reading and the source's lookup

`σ : Γ` is a typed store.  `PDot.Source.LStep σ.erase` is pDOT's lookup in the erased store.

Forward (context reading to source lookup):

* `LitAt.src`, `LamAt.src`, `ValAt.src`: the value read at a location is, erased, the value the
  source looks the location up to in one step.  The erased stored syntax of a nested literal or of
  a lambda field is exactly the source's result of its successive self substitutions, because the
  self image of each enclosing literal has that literal's location as its path (`LitAt.typed`).
* `LStep.src`: a context lookup step is a source step between paths.  `LSteps.src` for sequences.

Backward (source lookup to context reading):

* `src_step_inv`: a source step from a path is a context step to a path, or ends at a value that
  is the erasure of the value read at that path.  `LStep.of_src`, `src_val_inv`.
* `lookups_inv`: the same for a finite lookup sequence.

Consequences, none of them a premise of store typing:

* `StoreTy.targetsTyped`: `TargetsTyped Γ`.
* `path_safe`: `PDot.Source.PathSafe σ.erase P.path` for typed path evidence `P`.
* `fun_lookup`: evidence at a function type has a finite source lookup to a lambda, read at a
  location, typed at its own function type, with its field coercion to the declared type.

Nothing says that an arbitrary lookup ends.
-/

namespace PinnedPDot.Store

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Lookups PathSafe)
open CoPDotProbe (PRel Conv)
open PinnedPDot.Ann
open PinnedPDot.Eval (Shape DShape LocHead LocTy WF SubInt Comp Loc LStep LSteps Joinable decLabel
  TargetsTyped)

/-! ## Fields of a literal in the source -/

/-- The source's field step, with the right-hand side read from the opened definitions. -/
theorem src_field {s : Sig} {γ : Store s} {l : Path s} {T : Ty (s,x)} {ds : Defs (s,x)}
    {a : Label} {r' : Rhs s} (h : PDot.Source.LStep γ (.defp l) (.defv (.new T ds)))
    (hg : (ds.substPath l).get a = some (.trm a r')) :
    PDot.Source.LStep γ (.defp (l.sel a)) r' := by
  rw [Defs.substPath, Defs.get_subst] at hg
  cases hd : ds.get a with
  | none =>
      rw [hd] at hg
      cases hg
  | some d =>
      rw [hd] at hg
      cases d with
      | typ A U =>
          simp only [Option.map, Def.subst] at hg
          cases hg
      | trm a' r =>
          simp only [Option.map, Def.subst, Option.some.injEq, Def.trm.injEq] at hg
          obtain ⟨rfl, rfl⟩ := hg
          exact PDot.Source.LStep.lookup_sel_v h hd

/-- The erased opened definitions of a literal whose self image has the path `l`. -/
theorem opened_erase_at {s : Sig} (ds : ADefs (s,x)) {W : PEv s} {l : Path s} (hp : W.path = l) :
    (ds.esubst (ESub.one W)).erase = ds.erase.substPath l := by
  rw [opened_erase, hp]

/-- The erased definition at a label of the opened definitions. -/
theorem opened_erase_get {s : Sig} (ds : ADefs (s,x)) {W : PEv s} {l : Path s}
    (hp : W.path = l) {b : Label} {d : ADef s}
    (hg : ADefs.get? (ds.esubst (ESub.one W)) b = some d) :
    (ds.erase.substPath l).get b = some d.erase := by
  rw [← opened_erase_at ds hp, ADefs.erase_get, hg]
  rfl

/-! ## Forward -/

/-- The source looks a literal's location up to the erased stored literal. -/
theorem LitAt.src {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {l : Path s}
    {T : Ty (s,x)} {ds : ADefs (s,x)} {W : PEv s} (h : LitAt σ l T ds W) :
    PDot.Source.LStep σ.erase (.defp l) (.defv (.new T ds.erase)) := by
  induction h with
  | root hg =>
      rename_i y T ds
      have h := PDot.Source.LStep.lookup_var (γ := σ.erase) (x := y)
      rw [AStore.erase_get, hg] at h
      exact h
  | nested h₀ hg ih =>
      exact src_field ih (opened_erase_get _ (h₀.typed hσ).1 hg)

/-- The source looks a lambda's location up to the erased opened lambda. -/
theorem LamAt.src {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {l : Path s}
    {S : Ty s} {t : ATm (s,x)} {oc : Option (Co s)} (h : LamAt σ l S t oc) :
    PDot.Source.LStep σ.erase (.defp l) (.defv (.lam S t.erase)) := by
  cases h with
  | root hg =>
      rename_i y
      have h := PDot.Source.LStep.lookup_var (γ := σ.erase) (x := y)
      rw [AStore.erase_get, hg] at h
      exact h
  | field h₀ hg =>
      exact src_field (h₀.src hσ) (opened_erase_get _ (h₀.typed hσ).1 hg)

/-- The source looks a location up to the erasure of the value read there. -/
theorem ValAt.src {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {l : Path s}
    {v : AVal s} (h : ValAt σ l v) : PDot.Source.LStep σ.erase (.defp l) (.defv v.erase) := by
  cases h with
  | lit hlit => exact hlit.src hσ
  | lam hlam => exact hlam.src hσ

/-- A context lookup step is a source lookup step between paths. -/
theorem _root_.PinnedPDot.Eval.LStep.src {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ)
    {p q : Path s} (h : LStep Γ p q) : PDot.Source.LStep σ.erase (.defp p) (.defp q) := by
  induction h with
  | alias hl hc =>
      obtain ⟨ds, W, hlit⟩ := hl.lit hσ
      obtain ⟨hp, _, hds, _⟩ := hlit.typed hσ
      obtain ⟨d, hg, hd⟩ := hds.get_of_comp hc
      obtain ⟨Q, U, rfl, _, _⟩ := hd.sngl_inv
      exact src_field (hlit.src hσ) (opened_erase_get _ hp hg)
  | pre a _ ih => exact .lookup_sel_p ih

theorem _root_.PinnedPDot.Eval.LSteps.src {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ)
    {p q : Path s} (h : LSteps Γ p q) : Lookups σ.erase (.defp p) (.defp q) := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (hs.src hσ) ih

/-! ## Backward -/

/-- The value of a root variable is read at it. -/
theorem ValAt.root {s : Sig} (σ : AStore s) (y : BVar s .var) : ValAt σ (.var y) (σ.get y) := by
  cases hv : σ.get y with
  | new T ds => exact .lit (.root hv)
  | lam S t => exact .lam (.root hv)

/-- A source step from a path is a context step to a path, or it ends at the erasure of the value
read at that path. -/
theorem src_step_inv {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {r₁ r₂ : Rhs s}
    (h : PDot.Source.LStep σ.erase r₁ r₂) : ∀ {p : Path s}, r₁ = .defp p →
      (∃ q, r₂ = .defp q ∧ LStep Γ p q) ∨ (∃ v, r₂ = .defv v.erase ∧ ValAt σ p v) := by
  induction h with
  | @lookup_var y =>
      intro p e
      cases e
      exact .inr ⟨σ.get y, by rw [AStore.erase_get], ValAt.root σ y⟩
  | lookup_sel_p _ ih =>
      intro p e
      cases e
      rcases ih rfl with ⟨q, e', hs⟩ | ⟨v, e', _⟩
      · cases e'
        exact .inl ⟨_, rfl, .pre _ hs⟩
      · cases e'
  | @lookup_sel_v p₀ T ds a r _ hg ih =>
      intro p e
      cases e
      rcases ih rfl with ⟨q, e', _⟩ | ⟨v, e', hv⟩
      · cases e'
      · cases hv with
        | lam _ => cases e'
        | lit hlit =>
            rename_i T₁ dsA W
            simp only [AVal.erase, Rhs.defv.injEq, Val.new.injEq] at e'
            obtain ⟨rfl, rfl⟩ := e'
            obtain ⟨hp, hl, hds, _⟩ := hlit.typed hσ
            rw [ADefs.erase_get] at hg
            cases hd : ADefs.get? dsA a with
            | none =>
                rw [hd] at hg
                cases hg
            | some d =>
                rw [hd] at hg
                simp only [Option.map, Option.some.injEq] at hg
                have hgo : ADefs.get? (dsA.esubst (ESub.one W)) a
                    = some (d.esubst (ESub.one W)) := by
                  rw [ADefs.get?_esubst, hd]
                  rfl
                have hone : (ESub.one W).paths = PathSubst.one p₀ := by
                  rw [ESub.one_paths, hp]
                cases d with
                | typ A U => cases hg
                | path a' q₀ Q₀ =>
                    simp only [ADef.erase, Def.trm.injEq] at hg
                    obtain ⟨rfl, rfl⟩ := hg
                    obtain ⟨hc, _⟩ := hlit.path_field hσ hgo
                    rw [hone] at hc
                    exact .inl ⟨_, rfl, .alias hl hc⟩
                | lam a' S t c =>
                    simp only [ADef.erase, Def.trm.injEq] at hg
                    obtain ⟨rfl, rfl⟩ := hg
                    refine .inr ⟨(AVal.lam S t).esubst (ESub.one W), ?_, .lam (.field hlit hgo)⟩
                    rw [AVal.erase_esubst, hone]
                    rfl
                | new a' T₀ ds₀ P₀ =>
                    simp only [ADef.erase, Def.trm.injEq] at hg
                    obtain ⟨rfl, rfl⟩ := hg
                    refine .inr ⟨(AVal.new T₀ ds₀).esubst (ESub.one W), ?_,
                      .lit (.nested hlit hgo)⟩
                    rw [AVal.erase_esubst, hone]
                    rfl

/-- A source lookup step between paths is a context lookup step. -/
theorem _root_.PinnedPDot.Eval.LStep.of_src {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ)
    {p q : Path s} (h : PDot.Source.LStep σ.erase (.defp p) (.defp q)) : LStep Γ p q := by
  rcases src_step_inv hσ h rfl with ⟨q', e, hs⟩ | ⟨v, e, _⟩
  · cases e
    exact hs
  · cases e

/-- Context steps and source steps between paths agree. -/
theorem lstep_iff_src {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {p q : Path s} :
    LStep Γ p q ↔ PDot.Source.LStep σ.erase (.defp p) (.defp q) :=
  ⟨fun h => h.src hσ, fun h => LStep.of_src hσ h⟩

/-- A source step from a path to a value ends at the erasure of the value read at that path. -/
theorem src_val_inv {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {p : Path s}
    {v' : Val s} (h : PDot.Source.LStep σ.erase (.defp p) (.defv v')) :
    ∃ v, v' = v.erase ∧ ValAt σ p v := by
  rcases src_step_inv hσ h rfl with ⟨q', e, _⟩ | ⟨v, e, hv⟩
  · cases e
  · cases e
    exact ⟨v, rfl, hv⟩

/-- The source looks a path up to a value in one step exactly when the path is a context
location; the value is the erasure of the value read there. -/
theorem loc_iff_src {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {l : Path s} :
    (∃ D, Loc Γ l D) ↔ ∃ v', PDot.Source.LStep σ.erase (.defp l) (.defv v') := by
  constructor
  · rintro ⟨D, hl⟩
    obtain ⟨v, hv⟩ := hl.valAt hσ
    exact ⟨_, hv.src hσ⟩
  · rintro ⟨v', h⟩
    obtain ⟨v, _, hv⟩ := src_val_inv hσ h
    exact hv.loc hσ

/-- A finite source lookup from a path is a context lookup to a path, or a context lookup to a
location followed by the read of its value. -/
theorem lookups_inv {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {r₁ r₂ : Rhs s}
    (h : Lookups σ.erase r₁ r₂) : ∀ {p : Path s}, r₁ = .defp p →
      (∃ q, r₂ = .defp q ∧ LSteps Γ p q) ∨
      (∃ l v, r₂ = .defv v.erase ∧ LSteps Γ p l ∧ ValAt σ l v) := by
  induction h with
  | refl =>
      intro p e
      exact .inl ⟨p, e, .refl p⟩
  | step hs rest ih =>
      intro p e
      cases e
      rcases src_step_inv hσ hs rfl with ⟨q, e', hstep⟩ | ⟨v, e', hv⟩
      · cases e'
        rcases ih rfl with ⟨q', e'', hsteps⟩ | ⟨l, v, e'', hsteps, hv⟩
        · exact .inl ⟨q', e'', .step hstep hsteps⟩
        · exact .inr ⟨l, v, e'', .step hstep hsteps, hv⟩
      · cases e'
        have e'' := Lookups.from_val rest
        exact .inr ⟨p, v, e'', .refl p, hv⟩

/-- Finite lookup sequences between paths agree. -/
theorem lsteps_iff_src {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {p q : Path s} :
    LSteps Γ p q ↔ Lookups σ.erase (.defp p) (.defp q) := by
  constructor
  · exact fun h => h.src hσ
  · intro h
    rcases lookups_inv hσ h rfl with ⟨q', e, hs⟩ | ⟨_, _, e, _, _⟩
    · cases e
      exact hs
    · cases e

/-- A finite source lookup to a value is a context lookup to a location whose value, erased, is
that value; and conversely. -/
theorem lookups_val_iff {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {p : Path s}
    {v' : Val s} :
    Lookups σ.erase (.defp p) (.defv v') ↔ ∃ l v, v' = v.erase ∧ LSteps Γ p l ∧ ValAt σ l v := by
  constructor
  · intro h
    rcases lookups_inv hσ h rfl with ⟨_, e, _⟩ | ⟨l, v, e, hs, hv⟩
    · cases e
    · cases e
      exact ⟨l, v, rfl, hs, hv⟩
  · rintro ⟨l, v, rfl, hs, hv⟩
    exact (hs.src hσ).trans (.single (hv.src hσ))

/-! ## Consequences -/

/-- `TargetsTyped` is a consequence of store typing. -/
theorem StoreTy.targetsTyped {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) :
    TargetsTyped Γ := by
  intro l T a q hl hc
  obtain ⟨ds, W, hlit⟩ := hl.lit hσ
  obtain ⟨_, _, hds, _⟩ := hlit.typed hσ
  obtain ⟨d, _, hd⟩ := hds.get_of_comp hc
  obtain ⟨Q, U, _, hQ, hq⟩ := hd.sngl_inv
  exact ⟨Q, U, hQ, hq⟩

/-- Source path safety for the path of typed evidence over a typed store. -/
theorem path_safe {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {P : PEv s} {T : Ty s}
    (h : PTy (Joinable Γ) Γ P T) : PathSafe σ.erase P.path := by
  intro r hr
  rcases lookups_inv hσ hr rfl with ⟨q, rfl, hs⟩ | ⟨l, v, rfl, _, _⟩
  · rcases PinnedPDot.Eval.evidence_lookup_safe hσ.wf hσ.targetsTyped h hs with ⟨D, hl⟩ | ⟨p'', hs'⟩
    · obtain ⟨v, hv⟩ := hl.valAt hσ
      exact .inr ⟨_, hv.src hσ⟩
    · exact .inr ⟨_, hs'.src hσ⟩
  · exact .inl ⟨_, rfl⟩

/-- Evidence at a function type: its path has a finite source lookup to a lambda.  The lambda is
read at a context location `l`, is typed exactly at its own function type, and has the coercion
data of its location: none at a root, its opened stored coercion into the declared type at a
field. -/
theorem fun_lookup {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {P : PEv s} {S : Ty s}
    {U : Ty (s,x)} (h : PTy (Joinable Γ) Γ P (.all S U)) :
    ∃ (l : Path s) (S₀ : Ty s) (t : ATm (s,x)) (oc : Option (Co s)) (T₀ : Ty (s,x)) (D : Ty s),
      Lookups σ.erase (.defp P.path) (.defv (.lam S₀ t.erase)) ∧ LSteps Γ P.path l ∧
      LamAt σ l S₀ t oc ∧ VTy (Joinable Γ) Γ (.lam S₀ t) (.all S₀ T₀) ∧ Loc Γ l D ∧
      FieldCo (Joinable Γ) Γ oc (.all S₀ T₀) D := by
  obtain ⟨l, D, hs, hl, hh⟩ := PinnedPDot.Eval.evidence_fun_loc hσ.wf h
  have hD := hl.locTy hσ.wf
  cases hD with
  | mu _ => cases hh
  | all =>
      obtain ⟨S₀, t, oc, hlam⟩ := hl.lam hσ
      obtain ⟨T₀, D', hv, hl', hco⟩ := hlam.typed hσ
      exact ⟨l, S₀, t, oc, T₀, D', (hs.src hσ).trans (.single (hlam.src hσ)), hs, hlam, hv, hl',
        hco⟩

end PinnedPDot.Store

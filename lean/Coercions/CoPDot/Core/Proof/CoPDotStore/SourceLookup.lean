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
import Coercions.CoPDot.Core.Proof.CoPDotStore.Store
import Coercions.CoPDot.Core.Proof.CoPDotStore.Open

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotStore/SourceLookup.lean` of the frozen GDOT-80 package (sha256 `add006ac7b3b69f02cc758f369e42e6ae0b42544ba91dfd024dd73f67d1eb0f3`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotStore.SourceLookup` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe4/CoPDotStore/SourceLookup.lean` (sha256 `77b07fc0899b67bf9ee7b6204f6bf9ab288bdcccc74cf4d3f477a73793f96b11`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs Store Lookups PathSafe)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW (Shape DShape LocHead LocTy WF SubInt Comp Loc LStep LSteps Joinable decLabel TargetsTyped)

/-- The source's field step, with the right-hand side read from the opened definitions. -/
theorem src_field {s : Sig} {γ : Store s} {l : Path s} {T : Ty (s,x)} {ds : Defs (s,x)}
    {a : Label} {r' : Rhs s} (h : PDotU.LStep γ (.defp l) (.defv (.new T ds)))
    (hg : (ds.substPath l).get a = some (.trm a r')) :
    PDotU.LStep γ (.defp (l.sel a)) r' := by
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
          exact PDotU.LStep.lookup_sel_v h hd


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


/-- The source looks a literal's location up to the erased stored literal. -/
theorem LitAt.src {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {l : Path s}
    {T : Ty (s,x)} {ds : ADefs (s,x)} {W : PEv s} (h : LitAt σ l T ds W) :
    PDotU.LStep σ.erase (.defp l) (.defv (.new T ds.erase)) := by
  induction h with
  | root hg =>
      rename_i y T ds
      have h := PDotU.LStep.lookup_var (γ := σ.erase) (x := y)
      rw [AStore.erase_get, hg] at h
      exact h
  | nested h₀ hg ih =>
      exact src_field ih (opened_erase_get _ (h₀.typed hσ).1 hg)


/-- The source looks a lambda's location up to the erased opened lambda. -/
theorem LamAt.src {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {l : Path s}
    {S : Ty s} {t : ATm (s,x)} {oc : Option (Co s)} (h : LamAt σ l S t oc) :
    PDotU.LStep σ.erase (.defp l) (.defv (.lam S t.erase)) := by
  cases h with
  | root hg =>
      rename_i y
      have h := PDotU.LStep.lookup_var (γ := σ.erase) (x := y)
      rw [AStore.erase_get, hg] at h
      exact h
  | field h₀ hg =>
      exact src_field (h₀.src hσ) (opened_erase_get _ (h₀.typed hσ).1 hg)


/-- The source looks a location up to the erasure of the value read there. -/
theorem ValAt.src {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {l : Path s}
    {v : AVal s} (h : ValAt σ l v) : PDotU.LStep σ.erase (.defp l) (.defv v.erase) := by
  cases h with
  | lit hlit => exact hlit.src hσ
  | lam hlam => exact hlam.src hσ


/-- A context lookup step is a source lookup step between paths. -/
theorem _root_.CoPDotEvalW.LStep.src {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ)
    {p q : Path s} (h : LStep Γ p q) : PDotU.LStep σ.erase (.defp p) (.defp q) := by
  induction h with
  | alias hl hc =>
      obtain ⟨ds, W, hlit⟩ := hl.lit hσ
      obtain ⟨hp, _, hds, _⟩ := hlit.typed hσ
      obtain ⟨d, hg, hd⟩ := hds.get_of_comp hc
      obtain ⟨Q, U, rfl, _, _⟩ := hd.sngl_inv
      exact src_field (hlit.src hσ) (opened_erase_get _ hp hg)
  | pre a _ ih => exact .lookup_sel_p ih


theorem _root_.CoPDotEvalW.LSteps.src {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ)
    {p q : Path s} (h : LSteps Γ p q) : Lookups σ.erase (.defp p) (.defp q) := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (hs.src hσ) ih


/-- The value of a root variable is read at it. -/
theorem ValAt.root {s : Sig} (σ : AStore s) (y : BVar s .var) : ValAt σ (.var y) (σ.get y) := by
  cases hv : σ.get y with
  | new T ds => exact .lit (.root hv)
  | lam S t => exact .lam (.root hv)


/-- A source step from a path is a context step to a path, or it ends at the erasure of the value
read at that path. -/
theorem src_step_inv {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {r₁ r₂ : Rhs s}
    (h : PDotU.LStep σ.erase r₁ r₂) : ∀ {p : Path s}, r₁ = .defp p →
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


/-- A source step from a path to a value ends at the erasure of the value read at that path. -/
theorem src_val_inv {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {p : Path s}
    {v' : Val s} (h : PDotU.LStep σ.erase (.defp p) (.defv v')) :
    ∃ v, v' = v.erase ∧ ValAt σ p v := by
  rcases src_step_inv hσ h rfl with ⟨q', e, _⟩ | ⟨v, e, hv⟩
  · cases e
  · cases e
    exact ⟨v, rfl, hv⟩


/-- The source looks a path up to a value in one step exactly when the path is a context
location; the value is the erasure of the value read there. -/
theorem loc_iff_src {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {l : Path s} :
    (∃ D, Loc Γ l D) ↔ ∃ v', PDotU.LStep σ.erase (.defp l) (.defv v') := by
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


end CoPDotStoreW

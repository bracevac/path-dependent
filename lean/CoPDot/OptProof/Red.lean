import OptProof.Embed
import OptContracts

/-!
# GDOT-80: the pinned reduction inside the reduction with unions, both ways

Written by hand.  `redRetention : OptQ.RedRetentionU`: every pinned step is a step of the
embedding, with the same renaming.  `redReflection : OptQ.RedReflectionU`: a step of an embedded
configuration is the embedding of a pinned step.  The second is by the first, by the determinism
of the reduction with unions (`PDotU.Red.det`), and by a pinned step existing whenever the
embedding steps (`canStep`), for which a lookup of an embedded store is the embedding of a lookup.
-/

namespace OptVP

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (ofTy ofDec ofTm ofVal ofDef ofDefs ofRhs ofCtx ofStore ofConf ofStore_get ofDefs_get
  ofTm_substPath ofTm_rename)

theorem ofRhs_substPath {s : Sig} (r : PDot.Source.Rhs (s,x)) (p : Path s) :
    ofRhs (r.substPath p) = (ofRhs r).substPath p :=
  PDotU.ofRhs_subst r _

/-! ## Retention -/

theorem lstep_ret {s : Sig} {γ : PDot.Source.Store s} {r r' : PDot.Source.Rhs s}
    (h : PDot.Source.LStep γ r r') : PDotU.LStep (ofStore γ) (ofRhs r) (ofRhs r') := by
  induction h with
  | lookup_var =>
      show PDotU.LStep _ (.defp _) (.defv (ofVal _))
      rw [← ofStore_get]
      exact .lookup_var
  | lookup_sel_p _ ih => exact .lookup_sel_p ih
  | @lookup_sel_v p T ds a r _ hg ih =>
      rw [ofRhs_substPath]
      exact .lookup_sel_v ih (by rw [ofDefs_get, hg]; rfl)

theorem lookups_ret {s : Sig} {γ : PDot.Source.Store s} {r r' : PDot.Source.Rhs s}
    (h : PDot.Source.Lookups γ r r') : PDotU.Lookups (ofStore γ) (ofRhs r) (ofRhs r') := by
  induction h with
  | refl => exact .refl
  | step h _ ih => exact .step (lstep_ret h) ih

/-- **The pinned reduction inside the reduction with unions.** -/
theorem redRetention : OptQ.RedRetentionU := by
  intro c c' ρ h
  induction h with
  | red_app hl =>
      show PDotU.Red ⟨_, _, .app _ _⟩ ⟨_, _, ofTm (PDot.Source.Tm.substPath _ _)⟩ _
      rw [ofTm_substPath]
      exact .red_app (lookups_ret hl)
  | red_let_val => exact .red_let_val
  | red_let_path =>
      show PDotU.Red ⟨_, _, .lett (.path _) _⟩ ⟨_, _, ofTm (PDot.Source.Tm.substPath _ _)⟩ _
      rw [ofTm_substPath]
      exact .red_let_path
  | red_let_tgt _ ih =>
      show PDotU.Red ⟨_, _, .lett _ _⟩ ⟨_, _, .lett _ (ofTm (PDot.Source.Tm.rename _ _))⟩ _
      rw [ofTm_rename]
      exact .red_let_tgt ih

/-! ## Reflection -/

theorem ofRhs_defp {s : Sig} {r : PDot.Source.Rhs s} {p : Path s} (h : ofRhs r = .defp p) :
    r = .defp p := by
  cases r with
  | defp q => cases h; rfl
  | defv v => cases h

theorem ofRhs_defv {s : Sig} {r : PDot.Source.Rhs s} {v : PDotU.Val s} (h : ofRhs r = .defv v) :
    ∃ v₀, r = .defv v₀ ∧ ofVal v₀ = v := by
  cases r with
  | defp q => cases h
  | defv v₀ => cases h; exact ⟨v₀, rfl, rfl⟩

theorem ofVal_new {s : Sig} {v : PDot.Source.Val s} {T : PDotU.Ty (s,x)} {ds : PDotU.Defs (s,x)}
    (h : ofVal v = .new T ds) : ∃ T₀ ds₀, v = .new T₀ ds₀ ∧ ofDefs ds₀ = ds := by
  cases v with
  | new T₀ ds₀ => cases h; exact ⟨T₀, ds₀, rfl, rfl⟩
  | lam _ _ => cases h

theorem ofVal_lam {s : Sig} {v : PDot.Source.Val s} {T : PDotU.Ty s} {t : PDotU.Tm (s,x)}
    (h : ofVal v = .lam T t) : ∃ T₀ t₀, v = .lam T₀ t₀ ∧ ofTm t₀ = t := by
  cases v with
  | new _ _ => cases h
  | lam T₀ t₀ => cases h; exact ⟨T₀, t₀, rfl, rfl⟩

theorem ofDef_trm {s : Sig} {d : PDot.Source.Def s} {a : Label} {r : PDotU.Rhs s}
    (h : ofDef d = .trm a r) : ∃ r₀, d = .trm a r₀ ∧ ofRhs r₀ = r := by
  cases d with
  | typ _ _ => cases h
  | trm a₀ r₀ => cases h; exact ⟨r₀, rfl, rfl⟩

/-- A lookup step of an embedded store from an embedded right-hand side is the embedding of one. -/
theorem lstep_refl {s : Sig} {γ : PDot.Source.Store s} {r₁ r' : PDotU.Rhs s}
    (h : PDotU.LStep (ofStore γ) r₁ r') :
    ∀ {r : PDot.Source.Rhs s}, ofRhs r = r₁ → ∃ r₀, PDot.Source.LStep γ r r₀ ∧ ofRhs r₀ = r' := by
  induction h with
  | lookup_var =>
      intro r e
      rw [ofRhs_defp e]
      exact ⟨_, .lookup_var, by simp only [ofRhs, ofStore_get]⟩
  | @lookup_sel_p p q a _ ih =>
      intro r e
      rw [ofRhs_defp e]
      obtain ⟨r₀, h₀, e₀⟩ := ih (r := .defp p) rfl
      rw [ofRhs_defp e₀] at h₀
      exact ⟨_, .lookup_sel_p h₀, rfl⟩
  | @lookup_sel_v p T ds a r₂ _ hg ih =>
      intro r e
      rw [ofRhs_defp e]
      obtain ⟨r₀, h₀, e₀⟩ := ih (r := .defp p) rfl
      obtain ⟨v₀, rfl, ev⟩ := ofRhs_defv e₀
      obtain ⟨T₀, ds₀, rfl, eds⟩ := ofVal_new ev
      subst eds
      rw [ofDefs_get] at hg
      obtain ⟨d₀, hd₀, ed₀⟩ := Option.map_eq_some_iff.mp hg
      obtain ⟨r₃, rfl, er₃⟩ := ofDef_trm ed₀
      subst er₃
      exact ⟨_, .lookup_sel_v h₀ hd₀, ofRhs_substPath _ _⟩

theorem lookups_refl {s : Sig} {γ : PDot.Source.Store s} {r₁ r' : PDotU.Rhs s}
    (h : PDotU.Lookups (ofStore γ) r₁ r') :
    ∀ {r : PDot.Source.Rhs s}, ofRhs r = r₁ → ∃ r₀, PDot.Source.Lookups γ r r₀ ∧ ofRhs r₀ = r' := by
  induction h with
  | refl => intro r e; exact ⟨r, .refl, e⟩
  | step h _ ih =>
      intro r e
      obtain ⟨r₀, h₀, e₀⟩ := lstep_refl h e
      obtain ⟨r₁, h₁, e₁⟩ := ih e₀
      exact ⟨r₁, .step h₀ h₁, e₁⟩

/-- **A pinned step exists whenever the embedding steps.** -/
theorem canStep {s : Sig} (γ : PDot.Source.Store s) :
    ∀ (t : PDot.Source.Tm s), (∃ d, PDotU.Step ⟨s, ofStore γ, ofTm t⟩ d) →
      ∃ c', PDot.Source.Step ⟨s, γ, t⟩ c'
  | .val v, ⟨d, ρ, h⟩ => by cases h
  | .path p, ⟨d, ρ, h⟩ => by cases h
  | .app q p, ⟨d, ρ, h⟩ => by
      cases h with
      | red_app hl =>
          obtain ⟨r₀, h₀, e₀⟩ := lookups_refl hl (r := .defp q) rfl
          obtain ⟨v₀, rfl, ev⟩ := ofRhs_defv e₀
          obtain ⟨T₀, t₀, rfl, _⟩ := ofVal_lam ev
          exact ⟨_, _, .red_app h₀⟩
  | .lett t u, ⟨d, ρ, h⟩ => by
      cases t with
      | val v => exact ⟨_, _, .red_let_val⟩
      | path p => exact ⟨_, _, .red_let_path⟩
      | app q p =>
          cases h with
          | red_let_tgt h' =>
              obtain ⟨c', ρ', h₀⟩ := canStep γ (.app q p) ⟨_, _, h'⟩
              exact ⟨_, _, .red_let_tgt h₀⟩
      | lett t₁ u₁ =>
          cases h with
          | red_let_tgt h' =>
              obtain ⟨c', ρ', h₀⟩ := canStep γ (.lett t₁ u₁) ⟨_, _, h'⟩
              exact ⟨_, _, .red_let_tgt h₀⟩

/-- **And back.** -/
theorem redReflection : OptQ.RedReflectionU := by
  intro c d ⟨ρ, h⟩
  obtain ⟨s, γ, t⟩ := c
  obtain ⟨c', ρ', h'⟩ := canStep γ t ⟨d, ρ, h⟩
  have hr := redRetention h'
  obtain ⟨e, _⟩ := PDotU.Red.det hr h
  exact ⟨c', ⟨ρ', h'⟩, e⟩

end OptVP

#print axioms OptVP.redRetention
#print axioms OptVP.redReflection

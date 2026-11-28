import Coercions.CoPDot.Core.Rules
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Relation
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Conversion
import Coercions.CoPDot.PDot.ReplU
import Coercions.CoPDot.PDot.TypingU
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Evidence
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Terms

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotAnn/Reskel.lean` of the frozen GDOT-80 package (sha256 `9a8c93837b6e77b5b4c2a8e26a0482deeda44e705a185427ee3b8e5b5352ed18`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotAnn.Reskel` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe2/CoPDotAnn/Reskel.lean` (sha256 `00b516383e557edeb5b66476a18f086e268cb94c5284960b71f42012b970ca89`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

set_option linter.unusedSimpArgs false


namespace CoPDotAnnW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)

mutual
def ATm.reskel : ATm s₂ → Rename s₂ s₁ → Tm s₁ → ATm s₁
  | .path _ P, ρ, .path p₀ => .path p₀ (P.rename ρ)
  | .val v c, ρ, .val v₀ => .val (v.reskel ρ v₀) (c.rename ρ)
  | .app _ P _ Q, ρ, .app p₀ q₀ => .app p₀ (P.rename ρ) q₀ (Q.rename ρ)
  | .lett t u, ρ, .lett t₀ u₀ => .lett (t.reskel ρ t₀) (u.reskel ρ.lift u₀)
  | .cast t c, ρ, k => .cast (t.reskel ρ k) (c.rename ρ)      -- no source constructor is consumed
  -- GDOT-5: a sealed literal over a literal skeleton; the seals are evidence and are renamed
  | .valS _ ds M Q, ρ, .val (.new T₀ ds₀) =>
      .valS T₀ (ds.reskel ρ.lift ds₀) (NestedStoreW.Meta.rename ρ M) (Q.rename ρ.lift)
  | .path p P, ρ, _ => .path (p.rename ρ) (P.rename ρ)
  | .val v c, ρ, _ => .val (v.rename ρ) (c.rename ρ)
  | .app p P q Q, ρ, _ => .app (p.rename ρ) (P.rename ρ) (q.rename ρ) (Q.rename ρ)
  | .lett t u, ρ, _ => .lett (t.rename ρ) (u.rename ρ.lift)
  | .valS T ds M Q, ρ, _ =>
      .valS (T.rename ρ.lift) (ds.rename ρ.lift) (NestedStoreW.Meta.rename ρ M) (Q.rename ρ.lift)
def AVal.reskel : AVal s₂ → Rename s₂ s₁ → Val s₁ → AVal s₁
  | .new _ ds, ρ, .new T₀ ds₀ => .new T₀ (ds.reskel ρ.lift ds₀)
  | .lam _ t, ρ, .lam S₀ t₀ => .lam S₀ (t.reskel ρ.lift t₀)
  | .new T ds, ρ, _ => .new (T.rename ρ.lift) (ds.rename ρ.lift)
  | .lam S t, ρ, _ => .lam (S.rename ρ) (t.rename ρ.lift)
def ADef.reskel : ADef s₂ → Rename s₂ s₁ → Def s₁ → ADef s₁
  | .typ _ _, _, .typ A₀ U₀ => .typ A₀ U₀
  | .path _ _ Q, ρ, .trm a₀ (.defp q₀) => .path a₀ q₀ (Q.rename ρ)
  | .lam _ _ t c, ρ, .trm a₀ (.defv (.lam S₀ t₀)) => .lam a₀ S₀ (t.reskel ρ.lift t₀) (c.rename ρ)
  | .new _ _ ds P, ρ, .trm a₀ (.defv (.new T₀ ds₀)) =>
      .new a₀ T₀ (ds.reskel ρ.lift ds₀) (P.rename ρ)
  | .typ A U, ρ, _ => .typ A (U.rename ρ)
  | .path a q Q, ρ, _ => .path a (q.rename ρ) (Q.rename ρ)
  | .lam a S t c, ρ, _ => .lam a (S.rename ρ) (t.rename ρ.lift) (c.rename ρ)
  | .new a T ds P, ρ, _ => .new a (T.rename ρ.lift) (ds.rename ρ.lift) (P.rename ρ)
def ADefs.reskel : ADefs s₂ → Rename s₂ s₁ → Defs s₁ → ADefs s₁
  | .nil, _, _ => .nil
  | .cons ds d, ρ, .cons ds₀ d₀ => .cons (ds.reskel ρ ds₀) (d.reskel ρ d₀)
  | .cons ds d, ρ, _ => .cons (ds.rename ρ) (d.rename ρ)
end

mutual
theorem ATm.reskel_laws : ∀ (t : ATm s₂) (ρ : Rename s₂ s₁) (θ : ESub s₁ s₂) (k : Tm s₁),
    ρ.ecompW θ = ESub.id → t.erase = k.subst θ.paths →
    (t.reskel ρ k).erase = k ∧ (t.reskel ρ k).esubst θ = t
  | .path p P, ρ, θ, k, hρ, h => by
      cases k with
      | path p₀ =>
          simp [ATm.erase, Tm.subst] at h
          subst h
          exact ⟨by simp only [ATm.reskel, ATm.erase],
            by simp only [ATm.reskel, ATm.esubst, PEv.rename_esubst, hρ, PEv.esubst_id]⟩
      | val _ => simp [ATm.erase, Tm.subst] at h
      | app _ _ => simp [ATm.erase, Tm.subst] at h
      | lett _ _ => simp [ATm.erase, Tm.subst] at h
  | .val v c, ρ, θ, k, hρ, h => by
      cases k with
      | val v₀ =>
          simp [ATm.erase, Tm.subst] at h
          have ih := AVal.reskel_laws v ρ θ v₀ hρ h
          exact ⟨by simp only [ATm.reskel, ATm.erase, ih.1],
            by simp only [ATm.reskel, ATm.esubst, ih.2, Co.rename_esubst, hρ, Co.esubst_id]⟩
      | path _ => simp [ATm.erase, Tm.subst] at h
      | app _ _ => simp [ATm.erase, Tm.subst] at h
      | lett _ _ => simp [ATm.erase, Tm.subst] at h
  | .app p P q Q, ρ, θ, k, hρ, h => by
      cases k with
      | app p₀ q₀ =>
          simp [ATm.erase, Tm.subst] at h
          obtain ⟨hp, hq⟩ := h
          subst hp
          subst hq
          exact ⟨by simp only [ATm.reskel, ATm.erase],
            by simp only [ATm.reskel, ATm.esubst, PEv.rename_esubst, hρ, PEv.esubst_id]⟩
      | path _ => simp [ATm.erase, Tm.subst] at h
      | val _ => simp [ATm.erase, Tm.subst] at h
      | lett _ _ => simp [ATm.erase, Tm.subst] at h
  | .lett t u, ρ, θ, k, hρ, h => by
      cases k with
      | lett t₀ u₀ =>
          simp [ATm.erase, Tm.subst] at h
          have ih₁ := ATm.reskel_laws t ρ θ t₀ hρ h.1
          have ih₂ := ATm.reskel_laws u ρ.lift θ.lift u₀ (ESub.ecomp_lift_id hρ)
            (by rw [ESub.lift_paths]; exact h.2)
          exact ⟨by simp only [ATm.reskel, ATm.erase, ih₁.1, ih₂.1],
            by simp only [ATm.reskel, ATm.esubst, ih₁.2, ih₂.2]⟩
      | path _ => simp [ATm.erase, Tm.subst] at h
      | val _ => simp [ATm.erase, Tm.subst] at h
      | app _ _ => simp [ATm.erase, Tm.subst] at h
  | .cast t c, ρ, θ, k, hρ, h => by
      have ih := ATm.reskel_laws t ρ θ k hρ h
      exact ⟨by simp only [ATm.reskel, ATm.erase, ih.1],
        by simp only [ATm.reskel, ATm.esubst, ih.2, Co.rename_esubst, hρ, Co.esubst_id]⟩
  | .valS T ds ss c, ρ, θ, k, hρ, h => by
      cases k with
      | val v₀ =>
          cases v₀ with
          | new T₀ ds₀ =>
              simp [ATm.erase, Tm.subst, Val.subst] at h
              obtain ⟨hT, hds⟩ := h
              subst hT
              have ih := ADefs.reskel_laws ds ρ.lift θ.lift ds₀ (ESub.ecomp_lift_id hρ)
                (by rw [ESub.lift_paths]; exact hds)
              exact ⟨by simp only [ATm.reskel, ATm.erase, ih.1],
                by simp only [ATm.reskel, ATm.esubst, ih.2, PEv.rename_esubst,
                  ESub.ecomp_lift_id hρ, PEv.esubst_id, hρ,
                  NestedStoreW.Meta.rename_esubst, NestedStoreW.Meta.esubst_id]⟩
          | lam _ _ => simp [ATm.erase, Tm.subst, Val.subst] at h
      | path _ => simp [ATm.erase, Tm.subst] at h
      | app _ _ => simp [ATm.erase, Tm.subst] at h
      | lett _ _ => simp [ATm.erase, Tm.subst] at h
theorem AVal.reskel_laws : ∀ (v : AVal s₂) (ρ : Rename s₂ s₁) (θ : ESub s₁ s₂) (k : Val s₁),
    ρ.ecompW θ = ESub.id → v.erase = k.subst θ.paths →
    (v.reskel ρ k).erase = k ∧ (v.reskel ρ k).esubst θ = v
  | .new T ds, ρ, θ, k, hρ, h => by
      cases k with
      | new T₀ ds₀ =>
          simp [AVal.erase, Val.subst] at h
          obtain ⟨hT, hds⟩ := h
          subst hT
          have ih := ADefs.reskel_laws ds ρ.lift θ.lift ds₀ (ESub.ecomp_lift_id hρ)
            (by rw [ESub.lift_paths]; exact hds)
          exact ⟨by simp only [AVal.reskel, AVal.erase, ih.1],
            by simp only [AVal.reskel, AVal.esubst, ih.2]⟩
      | lam _ _ => simp [AVal.erase, Val.subst] at h
  | .lam S t, ρ, θ, k, hρ, h => by
      cases k with
      | lam S₀ t₀ =>
          simp [AVal.erase, Val.subst] at h
          obtain ⟨hS, ht⟩ := h
          subst hS
          have ih := ATm.reskel_laws t ρ.lift θ.lift t₀ (ESub.ecomp_lift_id hρ)
            (by rw [ESub.lift_paths]; exact ht)
          exact ⟨by simp only [AVal.reskel, AVal.erase, ih.1],
            by simp only [AVal.reskel, AVal.esubst, ih.2]⟩
      | new _ _ => simp [AVal.erase, Val.subst] at h
theorem ADef.reskel_laws : ∀ (d : ADef s₂) (ρ : Rename s₂ s₁) (θ : ESub s₁ s₂) (k : Def s₁),
    ρ.ecompW θ = ESub.id → d.erase = k.subst θ.paths →
    (d.reskel ρ k).erase = k ∧ (d.reskel ρ k).esubst θ = d
  | .typ A U, ρ, θ, k, hρ, h => by
      cases k with
      | typ A₀ U₀ =>
          simp [ADef.erase, Def.subst] at h
          obtain ⟨hA, hU⟩ := h
          subst hA
          subst hU
          exact ⟨by simp only [ADef.reskel, ADef.erase], by simp only [ADef.reskel, ADef.esubst]⟩
      | trm _ _ => simp [ADef.erase, Def.subst] at h
  | .path a q Q, ρ, θ, k, hρ, h => by
      cases k with
      | typ _ _ => simp [ADef.erase, Def.subst] at h
      | trm a₀ r =>
          cases r with
          | defp q₀ =>
              simp [ADef.erase, Def.subst, Rhs.subst] at h
              obtain ⟨ha, hq⟩ := h
              subst ha
              subst hq
              exact ⟨by simp only [ADef.reskel, ADef.erase],
                by simp only [ADef.reskel, ADef.esubst, PEv.rename_esubst, hρ, PEv.esubst_id]⟩
          | defv _ => simp [ADef.erase, Def.subst, Rhs.subst] at h
  | .lam a S t c, ρ, θ, k, hρ, h => by
      cases k with
      | typ _ _ => simp [ADef.erase, Def.subst] at h
      | trm a₀ r =>
          cases r with
          | defp _ => simp [ADef.erase, Def.subst, Rhs.subst] at h
          | defv v =>
              cases v with
              | new _ _ => simp [ADef.erase, Def.subst, Rhs.subst, Val.subst] at h
              | lam S₀ t₀ =>
                  simp [ADef.erase, Def.subst, Rhs.subst, Val.subst] at h
                  obtain ⟨ha, hS, ht⟩ := h
                  subst ha
                  subst hS
                  have ih := ATm.reskel_laws t ρ.lift θ.lift t₀ (ESub.ecomp_lift_id hρ)
                    (by rw [ESub.lift_paths]; exact ht)
                  exact ⟨by simp only [ADef.reskel, ADef.erase, ih.1],
                    by simp only [ADef.reskel, ADef.esubst, ih.2, Co.rename_esubst, hρ,
                      Co.esubst_id]⟩
  | .new a T ds P, ρ, θ, k, hρ, h => by
      cases k with
      | typ _ _ => simp [ADef.erase, Def.subst] at h
      | trm a₀ r =>
          cases r with
          | defp _ => simp [ADef.erase, Def.subst, Rhs.subst] at h
          | defv v =>
              cases v with
              | lam _ _ => simp [ADef.erase, Def.subst, Rhs.subst, Val.subst] at h
              | new T₀ ds₀ =>
                  simp [ADef.erase, Def.subst, Rhs.subst, Val.subst] at h
                  obtain ⟨ha, hT, hds⟩ := h
                  subst ha
                  subst hT
                  have ih := ADefs.reskel_laws ds ρ.lift θ.lift ds₀ (ESub.ecomp_lift_id hρ)
                    (by rw [ESub.lift_paths]; exact hds)
                  exact ⟨by simp only [ADef.reskel, ADef.erase, ih.1],
                    by simp only [ADef.reskel, ADef.esubst, ih.2, PEv.rename_esubst, hρ,
                      PEv.esubst_id]⟩
theorem ADefs.reskel_laws : ∀ (ds : ADefs s₂) (ρ : Rename s₂ s₁) (θ : ESub s₁ s₂) (k : Defs s₁),
    ρ.ecompW θ = ESub.id → ds.erase = k.subst θ.paths →
    (ds.reskel ρ k).erase = k ∧ (ds.reskel ρ k).esubst θ = ds
  | .nil, ρ, θ, k, _, h => by
      cases k with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ _ => simp [ADefs.erase, Defs.subst] at h
  | .cons ds d, ρ, θ, k, hρ, h => by
      cases k with
      | nil => simp [ADefs.erase, Defs.subst] at h
      | cons ds₀ d₀ =>
          simp [ADefs.erase, Defs.subst] at h
          have ih₁ := ADefs.reskel_laws ds ρ θ ds₀ hρ h.1
          have ih₂ := ADef.reskel_laws d ρ θ d₀ hρ h.2
          exact ⟨by simp only [ADefs.reskel, ADefs.erase, ih₁.1, ih₂.1],
            by simp only [ADefs.reskel, ADefs.esubst, ih₁.2, ih₂.2]⟩
end

/-- The re-skeleton of an opened body `D` over the pre-opening source body `k`: `D` weakened past
the nested self `w`, with the source-visible parts of `k`. -/
def ADefs.reskelSelf (k : Defs (s,x)) (D : ADefs s) : ADefs (s,x) := D.reskel Rename.succ k


/-- The two reconstruction laws for a nested self.  `P` is any evidence whose path is the path at
which the source body was opened. -/
theorem ADefs.reskel_inst {k : Defs (s,x)} {D : ADefs s} (P : PEv s)
    (h : D.erase = k.substPath P.path) :
    (ADefs.reskelSelf k D).erase = k ∧ (ADefs.reskelSelf k D).esubst (ESub.one P) = D := by
  refine ADefs.reskel_laws D Rename.succ (ESub.one P) k (ESub.succ_ecomp_one P) ?_
  rw [ESub.one_paths]
  exact h


end CoPDotAnnW

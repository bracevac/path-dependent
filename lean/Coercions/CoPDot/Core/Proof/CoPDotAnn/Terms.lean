import Coercions.CoPDot.Core.Rules
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Relation
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Conversion
import Coercions.CoPDot.PDot.ReplU
import Coercions.CoPDot.PDot.TypingU
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Evidence

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotAnn/Terms.lean` of the frozen GDOT-80 package (sha256 `cb1ee6c909c9c52f56269ce6d528b90c21d88934cb01e3e4947b680cb60e4141`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotAnn.Terms` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe2/CoPDotAnn/Terms.lean` (sha256 `70170ed776d09f1a256f2ddba4a9818ef06b04caa36fc9598d2d5e8ee6cb2f25`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

set_option linter.unusedSimpArgs false


namespace CoPDotAnnW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)

theorem ASeal.rename_esubst (e : ASeal s₁) (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃) :
    (e.rename ρ).esubst θ = e.esubst (ρ.ecompW θ) := by
  simp only [ASeal.rename, ASeal.esubst, Co.rename_esubst, Ty.rename_subst, ESub.ecomp_paths]


theorem ASeal.esubst_esubst (e : ASeal s₁) (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃) :
    (e.esubst θ₁).esubst θ₂ = e.esubst (θ₁.comp θ₂) := by
  simp only [ASeal.esubst, Co.esubst_esubst, Ty.subst_subst, ESub.comp_paths]


theorem ASeal.esubst_id (e : ASeal s) : e.esubst ESub.id = e := by
  cases e
  simp only [ASeal.esubst, Co.esubst_id, ESub.id_paths, Ty.subst_id]


theorem ASeal.map_rename_esubst (ss : List (ASeal s₁)) (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃) :
    (ss.map (·.rename ρ)).map (·.esubst θ) = ss.map (·.esubst (ρ.ecompW θ)) := by
  induction ss with
  | nil => rfl
  | cons e ss ih => simp only [List.map_cons, ih, ASeal.rename_esubst]


theorem ASeal.map_esubst_esubst (ss : List (ASeal s₁)) (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃) :
    (ss.map (·.esubst θ₁)).map (·.esubst θ₂) = ss.map (·.esubst (θ₁.comp θ₂)) := by
  induction ss with
  | nil => rfl
  | cons e ss ih => simp only [List.map_cons, ih, ASeal.esubst_esubst]


theorem ASeal.map_esubst_id (ss : List (ASeal s)) : ss.map (·.esubst ESub.id) = ss := by
  induction ss with
  | nil => rfl
  | cons e ss ih =>
      show e.esubst ESub.id :: ss.map (·.esubst ESub.id) = e :: ss
      rw [ASeal.esubst_id, ih]


end CoPDotAnnW


namespace NestedStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open CoPDotAnnW (ASeal ESub)

mutual
theorem Meta.rename_esubst : ∀ {s₁ s₂ s₃ : Sig} (M : Meta s₁) (ρ : Rename s₁ s₂)
    (θ : ESub s₂ s₃), Meta.esubst θ (Meta.rename ρ M) = Meta.esubst (ρ.ecompW θ) M
  | _, _, _, .node ss kids, ρ, θ => by
      simp only [Meta.rename, Meta.esubst, CoPDotAnnW.ASeal.map_rename_esubst,
        Metas.rename_esubst kids ρ.lift θ.lift, CoPDotAnnW.ESub.ecomp_lift]
theorem Metas.rename_esubst : ∀ {t₁ t₂ t₃ : Sig} (ks : Metas t₁) (ρ : Rename t₁ t₂)
    (θ : ESub t₂ t₃), Metas.esubst θ (Metas.rename ρ ks) = Metas.esubst (ρ.ecompW θ) ks
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons ks b M, ρ, θ => by
      simp only [Metas.rename, Metas.esubst, Metas.rename_esubst ks ρ θ,
        Meta.rename_esubst M ρ θ]
end

mutual
theorem Meta.esubst_esubst : ∀ {s₁ s₂ s₃ : Sig} (M : Meta s₁) (θ₁ : ESub s₁ s₂)
    (θ₂ : ESub s₂ s₃), Meta.esubst θ₂ (Meta.esubst θ₁ M) = Meta.esubst (θ₁.comp θ₂) M
  | _, _, _, .node ss kids, θ₁, θ₂ => by
      simp only [Meta.esubst, CoPDotAnnW.ASeal.map_esubst_esubst,
        Metas.esubst_esubst kids θ₁.lift θ₂.lift, CoPDotAnnW.ESub.comp_lift]
theorem Metas.esubst_esubst : ∀ {t₁ t₂ t₃ : Sig} (ks : Metas t₁) (θ₁ : ESub t₁ t₂)
    (θ₂ : ESub t₂ t₃), Metas.esubst θ₂ (Metas.esubst θ₁ ks) = Metas.esubst (θ₁.comp θ₂) ks
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons ks b M, θ₁, θ₂ => by
      simp only [Metas.esubst, Metas.esubst_esubst ks θ₁ θ₂, Meta.esubst_esubst M θ₁ θ₂]
end

mutual
theorem Meta.esubst_id : ∀ {s : Sig} (M : Meta s), Meta.esubst ESub.id M = M
  | _, .node ss kids => by
      simp only [Meta.esubst, CoPDotAnnW.ESub.lift_id, CoPDotAnnW.ASeal.map_esubst_id,
        Metas.esubst_id kids]
theorem Metas.esubst_id : ∀ {t : Sig} (ks : Metas t), Metas.esubst ESub.id ks = ks
  | _, .nil => rfl
  | _, .cons ks b M => by simp only [Metas.esubst, Metas.esubst_id ks, Meta.esubst_id M]
end

end NestedStoreW


namespace CoPDotAnnW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)

mutual
theorem ATm.erase_rename : ∀ (t : ATm s₁) (ρ : Rename s₁ s₂),
    (t.rename ρ).erase = t.erase.rename ρ
  | .path _ _, _ => rfl
  | .val v _, ρ => by simp only [ATm.rename, ATm.erase, Tm.rename, AVal.erase_rename v ρ]
  | .app _ _ _ _, _ => rfl
  | .lett t u, ρ => by
      simp only [ATm.rename, ATm.erase, Tm.rename, ATm.erase_rename t ρ,
        ATm.erase_rename u ρ.lift]
  | .cast t _, ρ => by simp only [ATm.rename, ATm.erase, ATm.erase_rename t ρ]
  | .valS _ ds _ _, ρ => by
      simp only [ATm.rename, ATm.erase, Tm.rename, Val.rename, ADefs.erase_rename ds ρ.lift]
theorem AVal.erase_rename : ∀ (v : AVal s₁) (ρ : Rename s₁ s₂),
    (v.rename ρ).erase = v.erase.rename ρ
  | .new _ ds, ρ => by
      simp only [AVal.rename, AVal.erase, Val.rename, ADefs.erase_rename ds ρ.lift]
  | .lam _ t, ρ => by
      simp only [AVal.rename, AVal.erase, Val.rename, ATm.erase_rename t ρ.lift]
theorem ADef.erase_rename : ∀ (d : ADef s₁) (ρ : Rename s₁ s₂),
    (d.rename ρ).erase = d.erase.rename ρ
  | .typ _ _, _ => rfl
  | .path _ _ _, _ => rfl
  | .lam _ _ t _, ρ => by
      simp only [ADef.rename, ADef.erase, Def.rename, Rhs.rename, Val.rename,
        ATm.erase_rename t ρ.lift]
  | .new _ _ ds _, ρ => by
      simp only [ADef.rename, ADef.erase, Def.rename, Rhs.rename, Val.rename,
        ADefs.erase_rename ds ρ.lift]
theorem ADefs.erase_rename : ∀ (ds : ADefs s₁) (ρ : Rename s₁ s₂),
    (ds.rename ρ).erase = ds.erase.rename ρ
  | .nil, _ => rfl
  | .cons ds d, ρ => by
      simp only [ADefs.rename, ADefs.erase, Defs.rename, ADefs.erase_rename ds ρ,
        ADef.erase_rename d ρ]
end

mutual
/-- `|t θ| = |t|.subst θ.paths`, with the source's substitution. -/
theorem ATm.erase_esubst : ∀ (t : ATm s₁) (θ : ESub s₁ s₂),
    (t.esubst θ).erase = t.erase.subst θ.paths
  | .path _ _, _ => rfl
  | .val v _, θ => by simp only [ATm.esubst, ATm.erase, Tm.subst, AVal.erase_esubst v θ]
  | .app _ _ _ _, _ => rfl
  | .lett t u, θ => by
      simp only [ATm.esubst, ATm.erase, Tm.subst, ATm.erase_esubst t θ,
        ATm.erase_esubst u θ.lift, ESub.lift_paths]
  | .cast t _, θ => by simp only [ATm.esubst, ATm.erase, ATm.erase_esubst t θ]
  | .valS _ ds _ _, θ => by
      simp only [ATm.esubst, ATm.erase, Tm.subst, Val.subst, ADefs.erase_esubst ds θ.lift,
        ESub.lift_paths]
theorem AVal.erase_esubst : ∀ (v : AVal s₁) (θ : ESub s₁ s₂),
    (v.esubst θ).erase = v.erase.subst θ.paths
  | .new _ ds, θ => by
      simp only [AVal.esubst, AVal.erase, Val.subst, ADefs.erase_esubst ds θ.lift,
        ESub.lift_paths]
  | .lam _ t, θ => by
      simp only [AVal.esubst, AVal.erase, Val.subst, ATm.erase_esubst t θ.lift, ESub.lift_paths]
theorem ADef.erase_esubst : ∀ (d : ADef s₁) (θ : ESub s₁ s₂),
    (d.esubst θ).erase = d.erase.subst θ.paths
  | .typ _ _, _ => rfl
  | .path _ _ _, _ => rfl
  | .lam _ _ t _, θ => by
      simp only [ADef.esubst, ADef.erase, Def.subst, Rhs.subst, Val.subst,
        ATm.erase_esubst t θ.lift, ESub.lift_paths]
  | .new _ _ ds _, θ => by
      simp only [ADef.esubst, ADef.erase, Def.subst, Rhs.subst, Val.subst,
        ADefs.erase_esubst ds θ.lift, ESub.lift_paths]
theorem ADefs.erase_esubst : ∀ (ds : ADefs s₁) (θ : ESub s₁ s₂),
    (ds.esubst θ).erase = ds.erase.subst θ.paths
  | .nil, _ => rfl
  | .cons ds d, θ => by
      simp only [ADefs.esubst, ADefs.erase, Defs.subst, ADefs.erase_esubst ds θ,
        ADef.erase_esubst d θ]
end

mutual
theorem ATm.rename_esubst : ∀ (t : ATm s₁) (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃),
    (t.rename ρ).esubst θ = t.esubst (ρ.ecompW θ)
  | .path _ P, ρ, θ => by
      simp only [ATm.rename, ATm.esubst, PEv.rename_esubst, Path.rename_subst, ESub.ecomp_paths]
  | .val v c, ρ, θ => by
      simp only [ATm.rename, ATm.esubst, AVal.rename_esubst v ρ θ, Co.rename_esubst]
  | .app _ _ _ _, ρ, θ => by
      simp only [ATm.rename, ATm.esubst, PEv.rename_esubst, Path.rename_subst, ESub.ecomp_paths]
  | .lett t u, ρ, θ => by
      simp only [ATm.rename, ATm.esubst, ATm.rename_esubst t ρ θ,
        ATm.rename_esubst u ρ.lift θ.lift, ESub.ecomp_lift]
  | .cast t c, ρ, θ => by
      simp only [ATm.rename, ATm.esubst, ATm.rename_esubst t ρ θ, Co.rename_esubst]
  | .valS _ ds _ _, ρ, θ => by
      simp only [ATm.rename, ATm.esubst, ADefs.rename_esubst ds ρ.lift θ.lift, ESub.ecomp_lift,
        Ty.rename_subst, ESub.ecomp_paths, Rename.lift_pathComp, PEv.rename_esubst,
        NestedStoreW.Meta.rename_esubst]
theorem AVal.rename_esubst : ∀ (v : AVal s₁) (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃),
    (v.rename ρ).esubst θ = v.esubst (ρ.ecompW θ)
  | .new _ ds, ρ, θ => by
      simp only [AVal.rename, AVal.esubst, ADefs.rename_esubst ds ρ.lift θ.lift,
        ESub.ecomp_lift, Ty.rename_subst, ESub.ecomp_paths, Rename.lift_pathComp]
  | .lam _ t, ρ, θ => by
      simp only [AVal.rename, AVal.esubst, ATm.rename_esubst t ρ.lift θ.lift,
        ESub.ecomp_lift, Ty.rename_subst, ESub.ecomp_paths]
theorem ADef.rename_esubst : ∀ (d : ADef s₁) (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃),
    (d.rename ρ).esubst θ = d.esubst (ρ.ecompW θ)
  | .typ _ _, ρ, θ => by
      simp only [ADef.rename, ADef.esubst, Ty.rename_subst, ESub.ecomp_paths]
  | .path _ _ _, ρ, θ => by
      simp only [ADef.rename, ADef.esubst, PEv.rename_esubst, Path.rename_subst,
        ESub.ecomp_paths]
  | .lam _ _ t _, ρ, θ => by
      simp only [ADef.rename, ADef.esubst, ATm.rename_esubst t ρ.lift θ.lift, ESub.ecomp_lift,
        Co.rename_esubst, Ty.rename_subst, ESub.ecomp_paths]
  | .new _ _ ds _, ρ, θ => by
      simp only [ADef.rename, ADef.esubst, ADefs.rename_esubst ds ρ.lift θ.lift,
        ESub.ecomp_lift, PEv.rename_esubst, Ty.rename_subst, ESub.ecomp_paths,
        Rename.lift_pathComp]
theorem ADefs.rename_esubst : ∀ (ds : ADefs s₁) (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃),
    (ds.rename ρ).esubst θ = ds.esubst (ρ.ecompW θ)
  | .nil, _, _ => rfl
  | .cons ds d, ρ, θ => by
      simp only [ADefs.rename, ADefs.esubst, ADefs.rename_esubst ds ρ θ,
        ADef.rename_esubst d ρ θ]
end

mutual
theorem ATm.esubst_esubst : ∀ (t : ATm s₁) (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃),
    (t.esubst θ₁).esubst θ₂ = t.esubst (θ₁.comp θ₂)
  | .path _ _, θ₁, θ₂ => by
      simp only [ATm.esubst, PEv.esubst_esubst, Path.subst_subst, ESub.comp_paths]
  | .val v _, θ₁, θ₂ => by
      simp only [ATm.esubst, AVal.esubst_esubst v θ₁ θ₂, Co.esubst_esubst]
  | .app _ _ _ _, θ₁, θ₂ => by
      simp only [ATm.esubst, PEv.esubst_esubst, Path.subst_subst, ESub.comp_paths]
  | .lett t u, θ₁, θ₂ => by
      simp only [ATm.esubst, ATm.esubst_esubst t θ₁ θ₂, ATm.esubst_esubst u θ₁.lift θ₂.lift,
        ESub.comp_lift]
  | .cast t _, θ₁, θ₂ => by
      simp only [ATm.esubst, ATm.esubst_esubst t θ₁ θ₂, Co.esubst_esubst]
  | .valS _ ds _ _, θ₁, θ₂ => by
      simp only [ATm.esubst, ADefs.esubst_esubst ds θ₁.lift θ₂.lift, ESub.comp_lift,
        Ty.subst_subst, ESub.comp_paths, PathSubst.comp_lift, PEv.esubst_esubst,
        NestedStoreW.Meta.esubst_esubst]
theorem AVal.esubst_esubst : ∀ (v : AVal s₁) (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃),
    (v.esubst θ₁).esubst θ₂ = v.esubst (θ₁.comp θ₂)
  | .new _ ds, θ₁, θ₂ => by
      simp only [AVal.esubst, ADefs.esubst_esubst ds θ₁.lift θ₂.lift, ESub.comp_lift,
        Ty.subst_subst, ESub.comp_paths, PathSubst.comp_lift]
  | .lam _ t, θ₁, θ₂ => by
      simp only [AVal.esubst, ATm.esubst_esubst t θ₁.lift θ₂.lift, ESub.comp_lift,
        Ty.subst_subst, ESub.comp_paths]
theorem ADef.esubst_esubst : ∀ (d : ADef s₁) (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃),
    (d.esubst θ₁).esubst θ₂ = d.esubst (θ₁.comp θ₂)
  | .typ _ _, θ₁, θ₂ => by simp only [ADef.esubst, Ty.subst_subst, ESub.comp_paths]
  | .path _ _ _, θ₁, θ₂ => by
      simp only [ADef.esubst, PEv.esubst_esubst, Path.subst_subst, ESub.comp_paths]
  | .lam _ _ t _, θ₁, θ₂ => by
      simp only [ADef.esubst, ATm.esubst_esubst t θ₁.lift θ₂.lift, ESub.comp_lift,
        Co.esubst_esubst, Ty.subst_subst, ESub.comp_paths]
  | .new _ _ ds _, θ₁, θ₂ => by
      simp only [ADef.esubst, ADefs.esubst_esubst ds θ₁.lift θ₂.lift, ESub.comp_lift,
        PEv.esubst_esubst, Ty.subst_subst, ESub.comp_paths, PathSubst.comp_lift]
theorem ADefs.esubst_esubst : ∀ (ds : ADefs s₁) (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃),
    (ds.esubst θ₁).esubst θ₂ = ds.esubst (θ₁.comp θ₂)
  | .nil, _, _ => rfl
  | .cons ds d, θ₁, θ₂ => by
      simp only [ADefs.esubst, ADefs.esubst_esubst ds θ₁ θ₂, ADef.esubst_esubst d θ₁ θ₂]
end

mutual
theorem ATm.esubst_id : ∀ (t : ATm s), t.esubst ESub.id = t
  | .path _ _ => by simp only [ATm.esubst, PEv.esubst_id, ESub.id_paths, Path.subst_id]
  | .val v _ => by simp only [ATm.esubst, AVal.esubst_id v, Co.esubst_id]
  | .valS _ ds _ _ => by
      simp only [ATm.esubst, ESub.lift_id, ADefs.esubst_id ds, ESub.id_paths, PathSubst.lift_id,
        Ty.subst_id, PEv.esubst_id, NestedStoreW.Meta.esubst_id]
  | .app _ _ _ _ => by simp only [ATm.esubst, PEv.esubst_id, ESub.id_paths, Path.subst_id]
  | .lett t u => by simp only [ATm.esubst, ESub.lift_id, ATm.esubst_id t, ATm.esubst_id u]
  | .cast t _ => by simp only [ATm.esubst, ATm.esubst_id t, Co.esubst_id]
theorem AVal.esubst_id : ∀ (v : AVal s), v.esubst ESub.id = v
  | .new _ ds => by
      simp only [AVal.esubst, ESub.lift_id, ADefs.esubst_id ds, ESub.id_paths,
        PathSubst.lift_id, Ty.subst_id]
  | .lam _ t => by
      simp only [AVal.esubst, ESub.lift_id, ATm.esubst_id t, ESub.id_paths, Ty.subst_id]
theorem ADef.esubst_id : ∀ (d : ADef s), d.esubst ESub.id = d
  | .typ _ _ => by simp only [ADef.esubst, ESub.id_paths, Ty.subst_id]
  | .path _ _ _ => by simp only [ADef.esubst, PEv.esubst_id, ESub.id_paths, Path.subst_id]
  | .lam _ _ t _ => by
      simp only [ADef.esubst, ESub.lift_id, ATm.esubst_id t, Co.esubst_id, ESub.id_paths,
        Ty.subst_id]
  | .new _ _ ds _ => by
      simp only [ADef.esubst, ESub.lift_id, ADefs.esubst_id ds, PEv.esubst_id, ESub.id_paths,
        PathSubst.lift_id, Ty.subst_id]
theorem ADefs.esubst_id : ∀ (ds : ADefs s), ds.esubst ESub.id = ds
  | .nil => rfl
  | .cons ds d => by simp only [ADefs.esubst, ADefs.esubst_id ds, ADef.esubst_id d]
end

/-- The composition law of nested opening (`design.md` 4.1): `(X[w := P]) θ = (X θ↑)[w := P θ]`.
`X` is a stored body; nothing is assumed about its typing. -/
theorem ADefs.esubst_one_esubst (ds : ADefs (s₁,x)) (P : PEv s₁) (θ : ESub s₁ s₂) :
    (ds.esubst (ESub.one P)).esubst θ = (ds.esubst θ.lift).esubst (ESub.one (P.esubst θ)) := by
  rw [ADefs.esubst_esubst, ADefs.esubst_esubst, ESub.one_comp]


/-- **The form of a sealed literal before GDOT-20**: under a coercion `c` out of its precise
recursive type.  It is the sealed literal whose certificate is the allocation variable under the
weakened coercion. -/
abbrev ATm.valSc (T : Ty (s,x)) (ds : ADefs (s,x)) (M : NestedStoreW.Meta s) (c : Co s) : ATm s :=
  .valS T ds M (.cast (.var .here) c.weaken)


end CoPDotAnnW


namespace CoPDotStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open CoPDotAnnW (ADef ADefs)

end CoPDotStoreW

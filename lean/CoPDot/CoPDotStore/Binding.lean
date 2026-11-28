import CoPDotAnn.Typing
import Coercions.PDot.Source.Lookup

/-!
# Binding lemmas that the typed theorems of this probe need

Probe 2 proved the composition laws of evidence substitution that annotation uses.  Typed renaming
and typed substitution of the definition rules need a few more, all syntactic:

* `esubst_rename` for annotated terms, values and definitions (substitution, then renaming);
* `ADefs.esubst_one_rename`: renaming an instantiated nested body is instantiating the renamed
  body, the law `D-New` needs under renaming (probe 2's `ADefs.esubst_one_esubst` is the one it
  needs under substitution);
* the laws of the source's `Defs.get` and `Defs.hasnt` under substitution and renaming, for the
  label-freshness premise of `D-Cons`;
* `ADefs.get?`, the definition at a label in an annotated list, with its erasure and substitution
  laws;
* tightness of a `μ` type under renaming and substitution, from the source's `Ty.tight_subst`;
* three commutation laws of the source's type operations that probe 1 derived in its own
  namespace and that are re-derived here.
-/

set_option linter.unusedSimpArgs false

namespace CoPDotStore

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open CoPDotProbe (PRel Conv)
open CoPDotAnn

/-! ## Types -/

theorem Ty.weaken_rename_lift (T : Ty s₁) (ρ : Rename s₁ s₂) :
    T.weaken.rename ρ.lift = (T.rename ρ).weaken := by
  simp only [Ty.weaken, Ty.rename_rename, Rename.succ_lift]

theorem Ty.weaken_subst_lift (T : Ty s₁) (σ : PathSubst s₁ s₂) :
    T.weaken.subst σ.lift = (T.subst σ).weaken := by
  have h : (PathSubst.ofRename (Rename.succ (k := .var))).comp σ.lift
      = σ.comp (PathSubst.ofRename Rename.succ) := by
    apply PathSubst.funext'
    intro y
    show (σ.var y).weaken = (σ.var y).subst (PathSubst.ofRename Rename.succ)
    rw [Path.subst_ofRename]
    rfl
  rw [Ty.weaken, ← Ty.subst_ofRename, Ty.subst_subst, h, ← Ty.subst_subst, Ty.subst_ofRename]
  rfl

theorem Ty.substPath_rename (T : Ty (s₁,x)) (q : Path s₁) (ρ : Rename s₁ s₂) :
    (T.substPath q).rename ρ = (T.rename ρ.lift).substPath (q.rename ρ) := by
  rw [← Ty.subst_ofRename, Ty.substPath_subst, PathSubst.lift_ofRename, Ty.subst_ofRename,
    Path.subst_ofRename]

theorem tight_mu_subst {T : Ty (s₁,x)} (h : (Ty.mu T).tight = true) (σ : PathSubst s₁ s₂) :
    (Ty.mu (T.subst σ.lift)).tight = true :=
  Ty.tight_subst (Ty.mu T) σ h

theorem tight_mu_rename {T : Ty (s₁,x)} (h : (Ty.mu T).tight = true) (ρ : Rename s₁ s₂) :
    (Ty.mu (T.rename ρ.lift)).tight = true := by
  have h' := tight_mu_subst h (PathSubst.ofRename ρ)
  rw [PathSubst.lift_ofRename, Ty.subst_ofRename] at h'
  exact h'

/-! ## The source's definition lists -/

theorem Def.label_subst (d : Def s₁) (σ : PathSubst s₁ s₂) : (d.subst σ).label = d.label := by
  cases d <;> rfl

theorem Defs.get_subst : ∀ (ds : Defs s₁) (σ : PathSubst s₁ s₂) (l : Label),
    (ds.subst σ).get l = (ds.get l).map (·.subst σ)
  | .nil, _, _ => rfl
  | .cons ds d, σ, l => by
      by_cases h : d.label = l
      · simp [Defs.subst, Defs.get, Def.label_subst, h]
      · simp [Defs.subst, Defs.get, Def.label_subst, h, Defs.get_subst ds σ l]

theorem Defs.hasnt_subst {ds : Defs s₁} {l : Label} (h : ds.hasnt l) (σ : PathSubst s₁ s₂) :
    (ds.subst σ).hasnt l := by
  unfold Defs.hasnt at h ⊢
  rw [Defs.get_subst, h]
  rfl

theorem Defs.hasnt_rename {ds : Defs s₁} {l : Label} (h : ds.hasnt l) (ρ : Rename s₁ s₂) :
    (ds.rename ρ).hasnt l := by
  rw [← Defs.subst_ofRename]
  exact Defs.hasnt_subst h _

theorem Def.label_rename (d : Def s₁) (ρ : Rename s₁ s₂) : (d.rename ρ).label = d.label := by
  cases d <;> rfl

/-! ## Annotated definition lists -/

-- GDOT-15: the definitions `ADef.label` and `ADefs.get?` are now in `CoPDotAnn/Terms.lean`, with
-- the same names; the lemmas about them are here.

theorem ADef.erase_label (d : ADef s) : d.erase.label = ADef.label d := by
  cases d <;> rfl

theorem ADef.label_esubst (d : ADef s₁) (θ : ESub s₁ s₂) :
    ADef.label (d.esubst θ) = ADef.label d := by
  cases d <;> rfl

theorem ADef.label_rename (d : ADef s₁) (ρ : Rename s₁ s₂) :
    ADef.label (d.rename ρ) = ADef.label d := by
  cases d <;> rfl

/-- Reading a label commutes with erasure. -/
theorem ADefs.erase_get : ∀ (ds : ADefs s) (l : Label),
    ds.erase.get l = (ADefs.get? ds l).map (·.erase)
  | .nil, _ => rfl
  | .cons ds d, l => by
      by_cases h : ADef.label d = l
      · simp [ADefs.erase, Defs.get, ADefs.get?, ADef.erase_label, h]
      · simp [ADefs.erase, Defs.get, ADefs.get?, ADef.erase_label, h, ADefs.erase_get ds l]

/-- Reading a label commutes with substitution. -/
theorem ADefs.get?_esubst : ∀ (ds : ADefs s₁) (θ : ESub s₁ s₂) (l : Label),
    ADefs.get? (ds.esubst θ) l = (ADefs.get? ds l).map (·.esubst θ)
  | .nil, _, _ => rfl
  | .cons ds d, θ, l => by
      by_cases h : ADef.label d = l
      · simp [ADefs.esubst, ADefs.get?, ADef.label_esubst, h]
      · simp [ADefs.esubst, ADefs.get?, ADef.label_esubst, h, ADefs.get?_esubst ds θ l]

theorem ADefs.get?_rename : ∀ (ds : ADefs s₁) (ρ : Rename s₁ s₂) (l : Label),
    ADefs.get? (ds.rename ρ) l = (ADefs.get? ds l).map (·.rename ρ)
  | .nil, _, _ => rfl
  | .cons ds d, ρ, l => by
      by_cases h : ADef.label d = l
      · simp [ADefs.rename, ADefs.get?, ADef.label_rename, h]
      · simp [ADefs.rename, ADefs.get?, ADef.label_rename, h, ADefs.get?_rename ds ρ l]

/-! ## Substitution, then renaming -/

/-- GDOT-5: substitution, then renaming, on a member seal and on a list of them. -/
theorem ASeal.esubst_rename (e : ASeal s₁) (θ : ESub s₁ s₂) (ρ : Rename s₂ s₃) :
    (e.esubst θ).rename ρ = e.esubst (θ.compRename ρ) := by
  simp only [ASeal.esubst, ASeal.rename, Co.esubst_rename, CoPDotAnn.Ty.subst_rename,
    ESub.compRename_paths]

theorem ASeal.map_esubst_rename (ss : List (ASeal s₁)) (θ : ESub s₁ s₂) (ρ : Rename s₂ s₃) :
    (ss.map (·.esubst θ)).map (·.rename ρ) = ss.map (·.esubst (θ.compRename ρ)) := by
  induction ss with
  | nil => rfl
  | cons e ss ih => simp only [List.map_cons, ih, ASeal.esubst_rename]

mutual
/-- GDOT-15: substitution, then renaming, on seal metadata. -/
theorem _root_.NestedStore.Meta.esubst_rename : ∀ {s₁ s₂ s₃ : Sig} (M : NestedStore.Meta s₁)
    (θ : ESub s₁ s₂) (ρ : Rename s₂ s₃),
    NestedStore.Meta.rename ρ (NestedStore.Meta.esubst θ M)
      = NestedStore.Meta.esubst (θ.compRename ρ) M
  | _, _, _, .node ss kids, θ, ρ => by
      simp only [NestedStore.Meta.rename, NestedStore.Meta.esubst, ASeal.map_esubst_rename,
        NestedStore.Metas.esubst_rename kids θ.lift ρ.lift, ESub.compRename_lift]
theorem _root_.NestedStore.Metas.esubst_rename : ∀ {t₁ t₂ t₃ : Sig} (ks : NestedStore.Metas t₁)
    (θ : ESub t₁ t₂) (ρ : Rename t₂ t₃),
    NestedStore.Metas.rename ρ (NestedStore.Metas.esubst θ ks)
      = NestedStore.Metas.esubst (θ.compRename ρ) ks
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons ks b M, θ, ρ => by
      simp only [NestedStore.Metas.rename, NestedStore.Metas.esubst,
        NestedStore.Metas.esubst_rename ks θ ρ, NestedStore.Meta.esubst_rename M θ ρ]
end

mutual
theorem ATm.esubst_rename : ∀ (t : ATm s₁) (θ : ESub s₁ s₂) (ρ : Rename s₂ s₃),
    (t.esubst θ).rename ρ = t.esubst (θ.compRename ρ)
  | .path _ _, θ, ρ => by
      simp only [ATm.esubst, ATm.rename, PEv.esubst_rename, Path.subst_rename,
        ESub.compRename_paths]
  | .val v _, θ, ρ => by
      simp only [ATm.esubst, ATm.rename, AVal.esubst_rename v θ ρ, Co.esubst_rename]
  | .app _ _ _ _, θ, ρ => by
      simp only [ATm.esubst, ATm.rename, PEv.esubst_rename, Path.subst_rename,
        ESub.compRename_paths]
  | .lett t u, θ, ρ => by
      simp only [ATm.esubst, ATm.rename, ATm.esubst_rename t θ ρ,
        ATm.esubst_rename u θ.lift ρ.lift, ESub.compRename_lift]
  | .cast t _, θ, ρ => by
      simp only [ATm.esubst, ATm.rename, ATm.esubst_rename t θ ρ, Co.esubst_rename]
  | .valS _ ds _ _, θ, ρ => by
      simp only [ATm.esubst, ATm.rename, ADefs.esubst_rename ds θ.lift ρ.lift,
        ESub.compRename_lift, CoPDotAnn.Ty.subst_rename, ESub.compRename_paths,
        PathSubst.lift_compRename, PEv.esubst_rename, NestedStore.Meta.esubst_rename]
theorem AVal.esubst_rename : ∀ (v : AVal s₁) (θ : ESub s₁ s₂) (ρ : Rename s₂ s₃),
    (v.esubst θ).rename ρ = v.esubst (θ.compRename ρ)
  | .new _ ds, θ, ρ => by
      simp only [AVal.esubst, AVal.rename, ADefs.esubst_rename ds θ.lift ρ.lift,
        ESub.compRename_lift, CoPDotAnn.Ty.subst_rename, ESub.compRename_paths,
        PathSubst.lift_compRename]
  | .lam _ t, θ, ρ => by
      simp only [AVal.esubst, AVal.rename, ATm.esubst_rename t θ.lift ρ.lift,
        ESub.compRename_lift, CoPDotAnn.Ty.subst_rename, ESub.compRename_paths]
theorem ADef.esubst_rename : ∀ (d : ADef s₁) (θ : ESub s₁ s₂) (ρ : Rename s₂ s₃),
    (d.esubst θ).rename ρ = d.esubst (θ.compRename ρ)
  | .typ _ _, θ, ρ => by
      simp only [ADef.esubst, ADef.rename, CoPDotAnn.Ty.subst_rename, ESub.compRename_paths]
  | .path _ _ _, θ, ρ => by
      simp only [ADef.esubst, ADef.rename, PEv.esubst_rename, Path.subst_rename,
        ESub.compRename_paths]
  | .lam _ _ t _, θ, ρ => by
      simp only [ADef.esubst, ADef.rename, ATm.esubst_rename t θ.lift ρ.lift,
        ESub.compRename_lift, Co.esubst_rename, CoPDotAnn.Ty.subst_rename,
        ESub.compRename_paths]
  | .new _ _ ds _, θ, ρ => by
      simp only [ADef.esubst, ADef.rename, ADefs.esubst_rename ds θ.lift ρ.lift,
        ESub.compRename_lift, PEv.esubst_rename, CoPDotAnn.Ty.subst_rename,
        ESub.compRename_paths, PathSubst.lift_compRename]
theorem ADefs.esubst_rename : ∀ (ds : ADefs s₁) (θ : ESub s₁ s₂) (ρ : Rename s₂ s₃),
    (ds.esubst θ).rename ρ = ds.esubst (θ.compRename ρ)
  | .nil, _, _ => rfl
  | .cons ds d, θ, ρ => by
      simp only [ADefs.esubst, ADefs.rename, ADefs.esubst_rename ds θ ρ,
        ADef.esubst_rename d θ ρ]
end

theorem ESub.one_compRename (P : PEv s₁) (ρ : Rename s₁ s₂) :
    (ESub.one P).compRename ρ = ρ.lift.ecomp (ESub.one (P.rename ρ)) :=
  ESub.ext (fun y => by cases y <;> rfl)

/-- Renaming an instantiated nested body is instantiating the renamed body. -/
theorem ADefs.esubst_one_rename (ds : ADefs (s₁,x)) (P : PEv s₁) (ρ : Rename s₁ s₂) :
    (ds.esubst (ESub.one P)).rename ρ = (ds.rename ρ.lift).esubst (ESub.one (P.rename ρ)) := by
  rw [ADefs.esubst_rename, ADefs.rename_esubst, ESub.one_compRename]

end CoPDotStore

import Coercions.CoPDot.Core.Rules
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Relation
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Conversion
import Coercions.CoPDot.PDot.ReplU
import Coercions.CoPDot.PDot.TypingU

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotAnn/Evidence.lean` of the frozen GDOT-80 package (sha256 `14fb322c902d0a816004a4543532f3ec82fdd89b0a8aa10c517c6f7456fa1372`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotAnn.Evidence` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe2/CoPDotAnn/Evidence.lean` (sha256 `3c6b8aceea7fe7125ef5bd187aa8cc5568205b5c20abdee627b24d67dbc0d212`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

set_option linter.unusedSimpArgs false


namespace CoPDotAnnW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

theorem PEv.path_rename : ∀ (P : PEv s₁) (ρ : Rename s₁ s₂), (P.rename ρ).path = P.path.rename ρ
  | .var _, _ => rfl
  | .sel P a, ρ => by simp only [PEv.rename, PEv.path, PEv.path_rename P ρ, Path.rename_sel]
  | .fldI _ _ _, _ => rfl
  | .sngl P _, ρ => by simp only [PEv.rename, PEv.path, PEv.path_rename P ρ]
  | .selS P a _, ρ => by simp only [PEv.rename, PEv.path, PEv.path_rename P ρ, Path.rename_sel]
  | .fold _ P, ρ => by simp only [PEv.rename, PEv.path, PEv.path_rename P ρ]
  | .unfold P, ρ => by simp only [PEv.rename, PEv.path, PEv.path_rename P ρ]
  | .srefl P, ρ => by simp only [PEv.rename, PEv.path, PEv.path_rename P ρ]
  | .both P _, ρ => by simp only [PEv.rename, PEv.path, PEv.path_rename P ρ]
  | .cast P _, ρ => by simp only [PEv.rename, PEv.path, PEv.path_rename P ρ]
  | .sld _ _ _ _, _ => rfl


namespace ESub


theorem ext {θ θ' : ESub s₁ s₂} (h : ∀ y, θ.var y = θ'.var y) : θ = θ' := by
  cases θ; cases θ'
  simp only [ESub.mk.injEq]
  funext y
  exact h y


/-- The identity. -/
def id : ESub s s := ⟨PEv.var⟩


/-- A renaming followed by an evidence substitution. -/
-- **GDOT-80**: renamed from `ecomp`, which the frozen `CoPDotAnn.Evidence` declares too
def _root_.Paths.FCdot.Rename.ecompW (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃) : ESub s₁ s₃ :=
  ⟨fun y => θ.var (ρ.var y)⟩


/-- An evidence substitution followed by a renaming. -/
def compRename (θ : ESub s₁ s₂) (ρ : Rename s₂ s₃) : ESub s₁ s₃ :=
  ⟨fun y => (θ.var y).rename ρ⟩


theorem lift_paths (θ : ESub s₁ s₂) : θ.lift.paths = θ.paths.lift := by
  apply PathSubst.funext'
  intro y
  cases y with
  | here => rfl
  | there y => exact PEv.path_rename (θ.var y) Rename.succ


theorem id_paths : (id : ESub s s).paths = PathSubst.ofRename Rename.id :=
  PathSubst.funext' (fun _ => rfl)


theorem one_paths (Q : PEv s) : (one Q).paths = PathSubst.one Q.path := by
  apply PathSubst.funext'
  intro y
  cases y <;> rfl


theorem lift_id : (id : ESub s s).lift = id := by
  apply ext
  intro y
  cases y <;> rfl


theorem ecomp_paths (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃) :
    (ρ.ecompW θ).paths = ρ.pathComp θ.paths :=
  PathSubst.funext' (fun _ => rfl)


theorem ecomp_lift (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃) :
    (ρ.ecompW θ).lift = ρ.lift.ecompW θ.lift := by
  apply ext
  intro y
  cases y <;> rfl


theorem compRename_paths (θ : ESub s₁ s₂) (ρ : Rename s₂ s₃) :
    (θ.compRename ρ).paths = θ.paths.compRename ρ :=
  PathSubst.funext' (fun y => PEv.path_rename (θ.var y) ρ)


end ESub


/-- The path of substituted evidence is the substituted path. -/
theorem PEv.path_esubst : ∀ (P : PEv s₁) (θ : ESub s₁ s₂),
    (P.esubst θ).path = P.path.subst θ.paths
  | .var _, _ => rfl
  | .sel P a, θ => by simp only [PEv.esubst, PEv.path, PEv.path_esubst P θ, Path.subst_sel]
  | .fldI _ _ _, _ => rfl
  | .sngl P _, θ => by simp only [PEv.esubst, PEv.path, PEv.path_esubst P θ]
  | .selS P a _, θ => by simp only [PEv.esubst, PEv.path, PEv.path_esubst P θ, Path.subst_sel]
  | .fold _ P, θ => by simp only [PEv.esubst, PEv.path, PEv.path_esubst P θ]
  | .unfold P, θ => by simp only [PEv.esubst, PEv.path, PEv.path_esubst P θ]
  | .srefl P, θ => by simp only [PEv.esubst, PEv.path, PEv.path_esubst P θ]
  | .both P _, θ => by simp only [PEv.esubst, PEv.path, PEv.path_esubst P θ]
  | .cast P _, θ => by simp only [PEv.esubst, PEv.path, PEv.path_esubst P θ]
  | .sld _ _ _ _, _ => rfl


/-- Evidence substitutions compose. -/
def ESub.comp (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃) : ESub s₁ s₃ :=
  ⟨fun y => (θ₁.var y).esubst θ₂⟩


theorem ESub.comp_paths (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃) :
    (θ₁.comp θ₂).paths = θ₁.paths.comp θ₂.paths :=
  PathSubst.funext' (fun y => PEv.path_esubst (θ₁.var y) θ₂)


theorem Ty.rename_subst (T : Ty s₁) (ρ : Rename s₁ s₂) (σ : PathSubst s₂ s₃) :
    (T.rename ρ).subst σ = T.subst (ρ.pathComp σ) := by
  have h : (PathSubst.ofRename ρ).comp σ = ρ.pathComp σ := PathSubst.funext' (fun _ => rfl)
  rw [← Ty.subst_ofRename, Ty.subst_subst, h]


theorem Ty.subst_rename (T : Ty s₁) (σ : PathSubst s₁ s₂) (ρ : Rename s₂ s₃) :
    (T.subst σ).rename ρ = T.subst (σ.compRename ρ) := by
  have h : σ.comp (PathSubst.ofRename ρ) = σ.compRename ρ :=
    PathSubst.funext' (fun y => Path.subst_ofRename (σ.var y) ρ)
  rw [← Ty.subst_ofRename, Ty.subst_subst, h]


theorem Ty.subst_id (T : Ty s) : T.subst (PathSubst.ofRename Rename.id) = T := by
  rw [Ty.subst_ofRename, Ty.rename_id]


theorem Path.subst_id (p : Path s) : p.subst (PathSubst.ofRename Rename.id) = p := by
  rw [Path.subst_ofRename, Path.rename_id]


theorem PathSubst.lift_id :
    (PathSubst.ofRename (Rename.id : Rename s s)).lift = PathSubst.ofRename Rename.id := by
  rw [PathSubst.lift_ofRename, Rename.lift_id]


mutual
theorem PEv.rename_rename : ∀ (P : PEv s₁) (ρ : Rename s₁ s₂) (ρ' : Rename s₂ s₃),
    (P.rename ρ).rename ρ' = P.rename (ρ.comp ρ')
  | .var _, _, _ => rfl
  | .sel P _, ρ, ρ' => by simp only [PEv.rename, PEv.rename_rename P ρ ρ']
  | .fldI _ _ Q, ρ, ρ' => by simp only [PEv.rename, PEv.rename_rename Q ρ ρ', Path.rename_comp]
  | .sngl P Q, ρ, ρ' => by
      simp only [PEv.rename, PEv.rename_rename P ρ ρ', PEv.rename_rename Q ρ ρ']
  | .selS P _ Q, ρ, ρ' => by
      simp only [PEv.rename, PEv.rename_rename P ρ ρ', PEv.rename_rename Q ρ ρ']
  | .fold _ P, ρ, ρ' => by
      simp only [PEv.rename, PEv.rename_rename P ρ ρ', Ty.rename_rename, Rename.lift_comp]
  | .unfold P, ρ, ρ' => by simp only [PEv.rename, PEv.rename_rename P ρ ρ']
  | .srefl P, ρ, ρ' => by simp only [PEv.rename, PEv.rename_rename P ρ ρ']
  | .both P Q, ρ, ρ' => by
      simp only [PEv.rename, PEv.rename_rename P ρ ρ', PEv.rename_rename Q ρ ρ']
  | .cast P c, ρ, ρ' => by
      simp only [PEv.rename, PEv.rename_rename P ρ ρ', Co.rename_rename c ρ ρ']
  | .sld _ _ _ _, ρ, ρ' => by simp only [PEv.rename, Path.rename_comp, Ty.rename_rename]
theorem Co.rename_rename : ∀ (c : Co s₁) (ρ : Rename s₁ s₂) (ρ' : Rename s₂ s₃),
    (c.rename ρ).rename ρ' = c.rename (ρ.comp ρ')
  | .id, _, _ => rfl
  | .top, _, _ => rfl
  | .bot, _, _ => rfl
  | .seq c d, ρ, ρ' => by
      simp only [Co.rename, Co.rename_rename c ρ ρ', Co.rename_rename d ρ ρ']
  | .case c d, ρ, ρ' => by
      simp only [Co.rename, Co.rename_rename c ρ ρ', Co.rename_rename d ρ ρ']
  | .p1, _, _ => rfl
  | .unmu, _, _ => rfl  -- **GDOT-80-R2**
  | .inl, _, _ => rfl
  | .p2, _, _ => rfl
  | .inr, _, _ => rfl
  | .pair c d, ρ, ρ' => by
      simp only [Co.rename, Co.rename_rename c ρ ρ', Co.rename_rename d ρ ρ']
  | .fld _ c, ρ, ρ' => by simp only [Co.rename, Co.rename_rename c ρ ρ']
  | .typ _ c d, ρ, ρ' => by
      simp only [Co.rename, Co.rename_rename c ρ ρ', Co.rename_rename d ρ ρ']
  | .all c d, ρ, ρ' => by
      simp only [Co.rename, Co.rename_rename c ρ ρ', Co.rename_rename d ρ.lift ρ'.lift,
        Rename.lift_comp]
  | .dn R _, ρ, ρ' => by simp only [Co.rename, PEv.rename_rename R ρ ρ']
  | .sself R, ρ, ρ' => by simp only [Co.rename, PEv.rename_rename R ρ ρ']
  | .up R _, ρ, ρ' => by simp only [Co.rename, PEv.rename_rename R ρ ρ']
  | .rp P Q _, ρ, ρ' => by
      simp only [Co.rename, PEv.rename_rename P ρ ρ', PEv.rename_rename Q ρ ρ',
        Ty.rename_rename, Rename.lift_comp]
  | .rq P Q _, ρ, ρ' => by
      simp only [Co.rename, PEv.rename_rename P ρ ρ', PEv.rename_rename Q ρ ρ',
        Ty.rename_rename, Rename.lift_comp]
  | .mu c, ρ, ρ' => by
      simp only [Co.rename, Co.rename_rename c ρ.lift ρ'.lift, Rename.lift_comp]
  | .dnS _ _ _, ρ, ρ' => by simp only [Co.rename, Path.rename_comp, Ty.rename_rename]
end

mutual
theorem PEv.rename_esubst : ∀ (P : PEv s₁) (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃),
    (P.rename ρ).esubst θ = P.esubst (ρ.ecompW θ)
  | .var _, _, _ => rfl
  | .sel P _, ρ, θ => by simp only [PEv.rename, PEv.esubst, PEv.rename_esubst P ρ θ]
  | .fldI _ _ Q, ρ, θ => by
      simp only [PEv.rename, PEv.esubst, PEv.rename_esubst Q ρ θ, Path.rename_subst,
        ESub.ecomp_paths]
  | .sngl P Q, ρ, θ => by
      simp only [PEv.rename, PEv.esubst, PEv.rename_esubst P ρ θ, PEv.rename_esubst Q ρ θ]
  | .selS P _ Q, ρ, θ => by
      simp only [PEv.rename, PEv.esubst, PEv.rename_esubst P ρ θ, PEv.rename_esubst Q ρ θ]
  | .fold _ P, ρ, θ => by
      simp only [PEv.rename, PEv.esubst, PEv.rename_esubst P ρ θ, Ty.rename_subst,
        ESub.ecomp_paths, Rename.lift_pathComp]
  | .unfold P, ρ, θ => by simp only [PEv.rename, PEv.esubst, PEv.rename_esubst P ρ θ]
  | .srefl P, ρ, θ => by simp only [PEv.rename, PEv.esubst, PEv.rename_esubst P ρ θ]
  | .both P Q, ρ, θ => by
      simp only [PEv.rename, PEv.esubst, PEv.rename_esubst P ρ θ, PEv.rename_esubst Q ρ θ]
  | .cast P c, ρ, θ => by
      simp only [PEv.rename, PEv.esubst, PEv.rename_esubst P ρ θ, Co.rename_esubst c ρ θ]
  | .sld _ _ _ _, ρ, θ => by
      simp only [PEv.rename, PEv.esubst, Path.rename_subst, Ty.rename_subst, ESub.ecomp_paths]
theorem Co.rename_esubst : ∀ (c : Co s₁) (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃),
    (c.rename ρ).esubst θ = c.esubst (ρ.ecompW θ)
  | .id, _, _ => rfl
  | .top, _, _ => rfl
  | .bot, _, _ => rfl
  | .seq c d, ρ, θ => by
      simp only [Co.rename, Co.esubst, Co.rename_esubst c ρ θ, Co.rename_esubst d ρ θ]
  | .case c d, ρ, θ => by
      simp only [Co.rename, Co.esubst, Co.rename_esubst c ρ θ, Co.rename_esubst d ρ θ]
  | .p1, _, _ => rfl
  | .unmu, _, _ => rfl  -- **GDOT-80-R2**
  | .inl, _, _ => rfl
  | .p2, _, _ => rfl
  | .inr, _, _ => rfl
  | .pair c d, ρ, θ => by
      simp only [Co.rename, Co.esubst, Co.rename_esubst c ρ θ, Co.rename_esubst d ρ θ]
  | .fld _ c, ρ, θ => by simp only [Co.rename, Co.esubst, Co.rename_esubst c ρ θ]
  | .typ _ c d, ρ, θ => by
      simp only [Co.rename, Co.esubst, Co.rename_esubst c ρ θ, Co.rename_esubst d ρ θ]
  | .all c d, ρ, θ => by
      simp only [Co.rename, Co.esubst, Co.rename_esubst c ρ θ,
        Co.rename_esubst d ρ.lift θ.lift, ESub.ecomp_lift]
  | .dn R _, ρ, θ => by simp only [Co.rename, Co.esubst, PEv.rename_esubst R ρ θ]
  | .sself R, ρ, θ => by simp only [Co.rename, Co.esubst, PEv.rename_esubst R ρ θ]
  | .up R _, ρ, θ => by simp only [Co.rename, Co.esubst, PEv.rename_esubst R ρ θ]
  | .rp P Q _, ρ, θ => by
      simp only [Co.rename, Co.esubst, PEv.rename_esubst P ρ θ, PEv.rename_esubst Q ρ θ,
        Ty.rename_subst, ESub.ecomp_paths, Rename.lift_pathComp]
  | .rq P Q _, ρ, θ => by
      simp only [Co.rename, Co.esubst, PEv.rename_esubst P ρ θ, PEv.rename_esubst Q ρ θ,
        Ty.rename_subst, ESub.ecomp_paths, Rename.lift_pathComp]
  | .mu c, ρ, θ => by
      simp only [Co.rename, Co.esubst, Co.rename_esubst c ρ.lift θ.lift, ESub.ecomp_lift]
  | .dnS _ _ _, ρ, θ => by
      simp only [Co.rename, Co.esubst, Path.rename_subst, Ty.rename_subst, ESub.ecomp_paths]
end

theorem ESub.compRename_lift (θ : ESub s₁ s₂) (ρ : Rename s₂ s₃) :
    (θ.compRename ρ).lift = θ.lift.compRename ρ.lift := by
  apply ESub.ext
  intro y
  cases y with
  | here => rfl
  | there y =>
      show ((θ.var y).rename ρ).rename Rename.succ = ((θ.var y).rename Rename.succ).rename ρ.lift
      rw [PEv.rename_rename, PEv.rename_rename, Rename.succ_lift]


mutual
theorem PEv.esubst_rename : ∀ (P : PEv s₁) (θ : ESub s₁ s₂) (ρ : Rename s₂ s₃),
    (P.esubst θ).rename ρ = P.esubst (θ.compRename ρ)
  | .var _, _, _ => rfl
  | .sel P _, θ, ρ => by simp only [PEv.rename, PEv.esubst, PEv.esubst_rename P θ ρ]
  | .fldI _ _ Q, θ, ρ => by
      simp only [PEv.rename, PEv.esubst, PEv.esubst_rename Q θ ρ, Path.subst_rename,
        ESub.compRename_paths]
  | .sngl P Q, θ, ρ => by
      simp only [PEv.rename, PEv.esubst, PEv.esubst_rename P θ ρ, PEv.esubst_rename Q θ ρ]
  | .selS P _ Q, θ, ρ => by
      simp only [PEv.rename, PEv.esubst, PEv.esubst_rename P θ ρ, PEv.esubst_rename Q θ ρ]
  | .fold _ P, θ, ρ => by
      simp only [PEv.rename, PEv.esubst, PEv.esubst_rename P θ ρ, Ty.subst_rename,
        ESub.compRename_paths, PathSubst.lift_compRename]
  | .unfold P, θ, ρ => by simp only [PEv.rename, PEv.esubst, PEv.esubst_rename P θ ρ]
  | .srefl P, θ, ρ => by simp only [PEv.rename, PEv.esubst, PEv.esubst_rename P θ ρ]
  | .both P Q, θ, ρ => by
      simp only [PEv.rename, PEv.esubst, PEv.esubst_rename P θ ρ, PEv.esubst_rename Q θ ρ]
  | .cast P c, θ, ρ => by
      simp only [PEv.rename, PEv.esubst, PEv.esubst_rename P θ ρ, Co.esubst_rename c θ ρ]
  | .sld _ _ _ _, θ, ρ => by
      simp only [PEv.rename, PEv.esubst, Path.subst_rename, Ty.subst_rename,
        ESub.compRename_paths]
theorem Co.esubst_rename : ∀ (c : Co s₁) (θ : ESub s₁ s₂) (ρ : Rename s₂ s₃),
    (c.esubst θ).rename ρ = c.esubst (θ.compRename ρ)
  | .id, _, _ => rfl
  | .top, _, _ => rfl
  | .bot, _, _ => rfl
  | .seq c d, θ, ρ => by
      simp only [Co.rename, Co.esubst, Co.esubst_rename c θ ρ, Co.esubst_rename d θ ρ]
  | .case c d, θ, ρ => by
      simp only [Co.rename, Co.esubst, Co.esubst_rename c θ ρ, Co.esubst_rename d θ ρ]
  | .p1, _, _ => rfl
  | .unmu, _, _ => rfl  -- **GDOT-80-R2**
  | .inl, _, _ => rfl
  | .p2, _, _ => rfl
  | .inr, _, _ => rfl
  | .pair c d, θ, ρ => by
      simp only [Co.rename, Co.esubst, Co.esubst_rename c θ ρ, Co.esubst_rename d θ ρ]
  | .fld _ c, θ, ρ => by simp only [Co.rename, Co.esubst, Co.esubst_rename c θ ρ]
  | .typ _ c d, θ, ρ => by
      simp only [Co.rename, Co.esubst, Co.esubst_rename c θ ρ, Co.esubst_rename d θ ρ]
  | .all c d, θ, ρ => by
      simp only [Co.rename, Co.esubst, Co.esubst_rename c θ ρ,
        Co.esubst_rename d θ.lift ρ.lift, ESub.compRename_lift]
  | .dn R _, θ, ρ => by simp only [Co.rename, Co.esubst, PEv.esubst_rename R θ ρ]
  | .sself R, θ, ρ => by simp only [Co.rename, Co.esubst, PEv.esubst_rename R θ ρ]
  | .up R _, θ, ρ => by simp only [Co.rename, Co.esubst, PEv.esubst_rename R θ ρ]
  | .rp P Q _, θ, ρ => by
      simp only [Co.rename, Co.esubst, PEv.esubst_rename P θ ρ, PEv.esubst_rename Q θ ρ,
        Ty.subst_rename, ESub.compRename_paths, PathSubst.lift_compRename]
  | .rq P Q _, θ, ρ => by
      simp only [Co.rename, Co.esubst, PEv.esubst_rename P θ ρ, PEv.esubst_rename Q θ ρ,
        Ty.subst_rename, ESub.compRename_paths, PathSubst.lift_compRename]
  | .mu c, θ, ρ => by
      simp only [Co.rename, Co.esubst, Co.esubst_rename c θ.lift ρ.lift, ESub.compRename_lift]
  | .dnS _ _ _, θ, ρ => by
      simp only [Co.rename, Co.esubst, Path.subst_rename, Ty.subst_rename,
        ESub.compRename_paths]
end

/-- Weakening commutes with a substitution and its lift. -/
theorem PEv.weaken_esubst_lift (P : PEv s₁) (θ : ESub s₁ s₂) :
    P.weaken.esubst θ.lift = (P.esubst θ).weaken := by
  have h : (Rename.succ (k := .var)).ecompW θ.lift = θ.compRename Rename.succ :=
    ESub.ext (fun _ => rfl)
  rw [PEv.weaken, PEv.rename_esubst, h, PEv.weaken, PEv.esubst_rename]


theorem ESub.comp_lift (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃) :
    (θ₁.comp θ₂).lift = θ₁.lift.comp θ₂.lift := by
  apply ESub.ext
  intro y
  cases y with
  | here => rfl
  | there y => exact (PEv.weaken_esubst_lift (θ₁.var y) θ₂).symm


mutual
theorem PEv.esubst_esubst : ∀ (P : PEv s₁) (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃),
    (P.esubst θ₁).esubst θ₂ = P.esubst (θ₁.comp θ₂)
  | .var _, _, _ => rfl
  | .sel P _, θ₁, θ₂ => by simp only [PEv.esubst, PEv.esubst_esubst P θ₁ θ₂]
  | .fldI _ _ Q, θ₁, θ₂ => by
      simp only [PEv.esubst, PEv.esubst_esubst Q θ₁ θ₂, Path.subst_subst, ESub.comp_paths]
  | .sngl P Q, θ₁, θ₂ => by
      simp only [PEv.esubst, PEv.esubst_esubst P θ₁ θ₂, PEv.esubst_esubst Q θ₁ θ₂]
  | .selS P _ Q, θ₁, θ₂ => by
      simp only [PEv.esubst, PEv.esubst_esubst P θ₁ θ₂, PEv.esubst_esubst Q θ₁ θ₂]
  | .fold _ P, θ₁, θ₂ => by
      simp only [PEv.esubst, PEv.esubst_esubst P θ₁ θ₂, Ty.subst_subst, ESub.comp_paths,
        PathSubst.comp_lift]
  | .unfold P, θ₁, θ₂ => by simp only [PEv.esubst, PEv.esubst_esubst P θ₁ θ₂]
  | .srefl P, θ₁, θ₂ => by simp only [PEv.esubst, PEv.esubst_esubst P θ₁ θ₂]
  | .both P Q, θ₁, θ₂ => by
      simp only [PEv.esubst, PEv.esubst_esubst P θ₁ θ₂, PEv.esubst_esubst Q θ₁ θ₂]
  | .cast P c, θ₁, θ₂ => by
      simp only [PEv.esubst, PEv.esubst_esubst P θ₁ θ₂, Co.esubst_esubst c θ₁ θ₂]
  | .sld _ _ _ _, θ₁, θ₂ => by
      simp only [PEv.esubst, Path.subst_subst, Ty.subst_subst, ESub.comp_paths]
theorem Co.esubst_esubst : ∀ (c : Co s₁) (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃),
    (c.esubst θ₁).esubst θ₂ = c.esubst (θ₁.comp θ₂)
  | .id, _, _ => rfl
  | .top, _, _ => rfl
  | .bot, _, _ => rfl
  | .seq c d, θ₁, θ₂ => by
      simp only [Co.esubst, Co.esubst_esubst c θ₁ θ₂, Co.esubst_esubst d θ₁ θ₂]
  | .case c d, θ₁, θ₂ => by
      simp only [Co.esubst, Co.esubst_esubst c θ₁ θ₂, Co.esubst_esubst d θ₁ θ₂]
  | .p1, _, _ => rfl
  | .unmu, _, _ => rfl  -- **GDOT-80-R2**
  | .inl, _, _ => rfl
  | .p2, _, _ => rfl
  | .inr, _, _ => rfl
  | .pair c d, θ₁, θ₂ => by
      simp only [Co.esubst, Co.esubst_esubst c θ₁ θ₂, Co.esubst_esubst d θ₁ θ₂]
  | .fld _ c, θ₁, θ₂ => by simp only [Co.esubst, Co.esubst_esubst c θ₁ θ₂]
  | .typ _ c d, θ₁, θ₂ => by
      simp only [Co.esubst, Co.esubst_esubst c θ₁ θ₂, Co.esubst_esubst d θ₁ θ₂]
  | .all c d, θ₁, θ₂ => by
      simp only [Co.esubst, Co.esubst_esubst c θ₁ θ₂, Co.esubst_esubst d θ₁.lift θ₂.lift,
        ESub.comp_lift]
  | .dn R _, θ₁, θ₂ => by simp only [Co.esubst, PEv.esubst_esubst R θ₁ θ₂]
  | .sself R, θ₁, θ₂ => by simp only [Co.esubst, PEv.esubst_esubst R θ₁ θ₂]
  | .up R _, θ₁, θ₂ => by simp only [Co.esubst, PEv.esubst_esubst R θ₁ θ₂]
  | .rp P Q _, θ₁, θ₂ => by
      simp only [Co.esubst, PEv.esubst_esubst P θ₁ θ₂, PEv.esubst_esubst Q θ₁ θ₂,
        Ty.subst_subst, ESub.comp_paths, PathSubst.comp_lift]
  | .rq P Q _, θ₁, θ₂ => by
      simp only [Co.esubst, PEv.esubst_esubst P θ₁ θ₂, PEv.esubst_esubst Q θ₁ θ₂,
        Ty.subst_subst, ESub.comp_paths, PathSubst.comp_lift]
  | .mu c, θ₁, θ₂ => by
      simp only [Co.esubst, Co.esubst_esubst c θ₁.lift θ₂.lift, ESub.comp_lift]
  | .dnS _ _ _, θ₁, θ₂ => by
      simp only [Co.esubst, Path.subst_subst, Ty.subst_subst, ESub.comp_paths]
end

mutual
theorem PEv.esubst_id : ∀ (P : PEv s), P.esubst ESub.id = P
  | .var _ => rfl
  | .sel P _ => by simp only [PEv.esubst, PEv.esubst_id P]
  | .fldI _ _ Q => by simp only [PEv.esubst, PEv.esubst_id Q, ESub.id_paths, Path.subst_id]
  | .sngl P Q => by simp only [PEv.esubst, PEv.esubst_id P, PEv.esubst_id Q]
  | .selS P _ Q => by simp only [PEv.esubst, PEv.esubst_id P, PEv.esubst_id Q]
  | .fold _ P => by
      simp only [PEv.esubst, PEv.esubst_id P, ESub.id_paths, PathSubst.lift_id, Ty.subst_id]
  | .unfold P => by simp only [PEv.esubst, PEv.esubst_id P]
  | .srefl P => by simp only [PEv.esubst, PEv.esubst_id P]
  | .both P Q => by simp only [PEv.esubst, PEv.esubst_id P, PEv.esubst_id Q]
  | .cast P c => by simp only [PEv.esubst, PEv.esubst_id P, Co.esubst_id c]
  | .sld _ _ _ _ => by simp only [PEv.esubst, ESub.id_paths, Path.subst_id, Ty.subst_id]
theorem Co.esubst_id : ∀ (c : Co s), c.esubst ESub.id = c
  | .id => rfl
  | .top => rfl
  | .bot => rfl
  | .seq c d => by simp only [Co.esubst, Co.esubst_id c, Co.esubst_id d]
  | .case c d => by simp only [Co.esubst, Co.esubst_id c, Co.esubst_id d]
  | .p1 => rfl
  | .unmu => rfl  -- **GDOT-80-R2**
  | .inl => rfl
  | .p2 => rfl
  | .inr => rfl
  | .pair c d => by simp only [Co.esubst, Co.esubst_id c, Co.esubst_id d]
  | .fld _ c => by simp only [Co.esubst, Co.esubst_id c]
  | .typ _ c d => by simp only [Co.esubst, Co.esubst_id c, Co.esubst_id d]
  | .all c d => by simp only [Co.esubst, ESub.lift_id, Co.esubst_id c, Co.esubst_id d]
  | .dn R _ => by simp only [Co.esubst, PEv.esubst_id R]
  | .sself R => by simp only [Co.esubst, PEv.esubst_id R]
  | .up R _ => by simp only [Co.esubst, PEv.esubst_id R]
  | .rp P Q _ => by
      simp only [Co.esubst, PEv.esubst_id P, PEv.esubst_id Q, ESub.id_paths, PathSubst.lift_id,
        Ty.subst_id]
  | .rq P Q _ => by
      simp only [Co.esubst, PEv.esubst_id P, PEv.esubst_id Q, ESub.id_paths, PathSubst.lift_id,
        Ty.subst_id]
  | .mu c => by simp only [Co.esubst, ESub.lift_id, Co.esubst_id c]
  | .dnS _ _ _ => by simp only [Co.esubst, ESub.id_paths, Path.subst_id, Ty.subst_id]
end

/-- Weakening, then instantiating the new variable, is the identity substitution. -/
theorem ESub.succ_ecomp_one (Q : PEv s) : (Rename.succ (k := .var)).ecompW (ESub.one Q) = ESub.id :=
  ESub.ext (fun _ => rfl)


/-- A retraction lifts: if `θ` undoes `ρ`, then `θ↑` undoes `ρ↑`. -/
theorem ESub.ecomp_lift_id {ρ : Rename s₂ s₁} {θ : ESub s₁ s₂} (h : ρ.ecompW θ = ESub.id) :
    (ρ.lift (k := .var)).ecompW θ.lift = ESub.id := by
  rw [← ESub.ecomp_lift, h, ESub.lift_id]


theorem PEv.weaken_inst (P Q : PEv s) : P.weaken.esubst (ESub.one Q) = P := by
  rw [PEv.weaken, PEv.rename_esubst, ESub.succ_ecomp_one, PEv.esubst_id]


/-- The composition law of nested opening, on substitutions:
`[w := P] ; θ = θ↑ ; [w := P θ]`. -/
theorem ESub.one_comp (P : PEv s₁) (θ : ESub s₁ s₂) :
    (ESub.one P).comp θ = θ.lift.comp (ESub.one (P.esubst θ)) := by
  apply ESub.ext
  intro y
  cases y with
  | here => rfl
  | there y => exact (PEv.weaken_inst (θ.var y) (P.esubst θ)).symm


end CoPDotAnnW

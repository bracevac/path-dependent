import Coercions.CoPDot.Core.Proof.EmptyObj.Target

/-!
# M1: the stored body of an opened literal whose body contains sealed literals

`ADefs.reskelSelf k D` rebuilds the stored body of a nested literal from the annotation `D` of its
opened body: the source parts come from the skeleton `k`, the evidence is renamed.  A sealed
literal inside `D` keeps its metadata renamed, so a seal's member type `V` (the opened definition,
at the opened path) no longer equals the type definition of the rebuilt literal (the skeleton's,
at the self).  `fixTm` and its companions set the `V` of every seal from the definitions of its
own literal, and change nothing else.

* `fixDefs_erase`, `fixDefs_esubst`, `fixDefs_id`: erasure is kept; the pass commutes with
  substitution; it is the identity on a backed term.
* `defs_fix_backed`: **the fixed re-skeleton is backed**, for every annotation, sealed literals
  included, whose erasure is an instance of the skeleton.
-/

namespace CoPDot.CoreReview

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)
open CoPDotAnnW
open CoPDotEvalW (SealTab MemSeal SealRen backed_rename_ev backed_rename_co)
open CoPDotStoreW (ADefs.get? ADef.label)
open SealPathsW (consTab)
open SealStoreW (bound bound_rename)
open SealStoreW
open NestedStoreW (Meta Metas MetaOk MetasOk MetaBacked MetasBacked KeyCoh flatTab instSeal
  entries entryOf flatTab_rename)

/-! ## Definitions -/

/-- The definition of the member `A` in `ds` when it is a type definition; `V` otherwise. -/
def tyOf {t : Sig} (ds : ADefs t) (A : Label) (V : Ty t) : Ty t :=
  match ADefs.get? ds A with
  | some (.typ _ U) => U
  | _ => V

/-- The stored body of the literal at the field `b` of `ds`; empty otherwise. -/
def bodyOf {t : Sig} (ds : ADefs t) (b : Label) : ADefs (t,x) :=
  match ADefs.get? ds b with
  | some (.new _ _ ds' _) => ds'
  | _ => .nil

/-- A seal with its member type replaced. -/
def _root_.CoPDotAnnW.ASeal.withV {t : Sig} (e : ASeal t) (V : Ty t) : ASeal t := ⟨e.A, V, e.L, e.U, e.c, e.d⟩

mutual
/-- The metadata of a literal with definitions `ds`, each seal at the member type that `ds`
gives it. -/
def fixMeta {s : Sig} : ADefs (s,x) → Meta s → Meta s
  | ds, .node ss kids => .node (ss.map fun e => e.withV (tyOf ds e.A e.V)) (fixMetas ds kids)
/-- The same for the nested literals, each against its stored body. -/
def fixMetas {t : Sig} : ADefs t → Metas t → Metas t
  | _, .nil => .nil
  | ds, .cons ks b M => .cons (fixMetas ds ks) b (fixMeta (bodyOf ds b) M)
end

mutual
/-- Every sealed literal of a term with its metadata fixed against its own definitions. -/
def fixTm {s : Sig} : ATm s → ATm s
  | .path p P => .path p P
  | .val v c => .val (fixVal v) c
  | .app p P q Q => .app p P q Q
  | .lett t u => .lett (fixTm t) (fixTm u)
  | .cast t c => .cast (fixTm t) c
  | .valS T ds M Q => .valS T (fixDefs ds) (fixMeta (fixDefs ds) M) Q
def fixVal {s : Sig} : AVal s → AVal s
  | .new T ds => .new T (fixDefs ds)
  | .lam S t => .lam S (fixTm t)
def fixDef {s : Sig} : ADef s → ADef s
  | .typ A U => .typ A U
  | .path a q Q => .path a q Q
  | .lam a S t c => .lam a S (fixTm t) c
  | .new a T ds P => .new a T (fixDefs ds) P
def fixDefs {s : Sig} : ADefs s → ADefs s
  | .nil => .nil
  | .cons ds d => .cons (fixDefs ds) (fixDef d)
end

/-! ## Erasure -/

mutual
theorem fixTm_erase : ∀ {s : Sig} (t : ATm s), (fixTm t).erase = t.erase
  | _, .path _ _ => rfl
  | _, .val v _ => by simp only [fixTm, ATm.erase, fixVal_erase v]
  | _, .app _ _ _ _ => rfl
  | _, .lett t u => by simp only [fixTm, ATm.erase, fixTm_erase t, fixTm_erase u]
  | _, .cast t _ => by simp only [fixTm, ATm.erase, fixTm_erase t]
  | _, .valS _ ds _ _ => by simp only [fixTm, ATm.erase, fixDefs_erase ds]
theorem fixVal_erase : ∀ {s : Sig} (v : AVal s), (fixVal v).erase = v.erase
  | _, .new _ ds => by simp only [fixVal, AVal.erase, fixDefs_erase ds]
  | _, .lam _ t => by simp only [fixVal, AVal.erase, fixTm_erase t]
theorem fixDef_erase : ∀ {s : Sig} (d : ADef s), (fixDef d).erase = d.erase
  | _, .typ _ _ => rfl
  | _, .path _ _ _ => rfl
  | _, .lam _ _ t _ => by simp only [fixDef, ADef.erase, fixTm_erase t]
  | _, .new _ _ ds _ => by simp only [fixDef, ADef.erase, fixDefs_erase ds]
theorem fixDefs_erase : ∀ {s : Sig} (ds : ADefs s), (fixDefs ds).erase = ds.erase
  | _, .nil => rfl
  | _, .cons ds d => by simp only [fixDefs, ADefs.erase, fixDefs_erase ds, fixDef_erase d]
end

/-! ## Substitution -/

theorem tyOf_esubst {t₁ t₂ : Sig} (ds : ADefs t₁) (θ : ESub t₁ t₂) (A : Label) (V : Ty t₁) :
    tyOf (ds.esubst θ) A (V.subst θ.paths) = (tyOf ds A V).subst θ.paths := by
  unfold tyOf
  rw [CoPDotStoreW.ADefs.get?_esubst]
  cases ADefs.get? ds A with
  | none => rfl
  | some d => cases d <;> rfl

theorem bodyOf_esubst {t₁ t₂ : Sig} (ds : ADefs t₁) (θ : ESub t₁ t₂) (b : Label) :
    bodyOf (ds.esubst θ) b = (bodyOf ds b).esubst θ.lift := by
  unfold bodyOf
  rw [CoPDotStoreW.ADefs.get?_esubst]
  cases ADefs.get? ds b with
  | none => rfl
  | some d => cases d <;> rfl

mutual
theorem fixMeta_esubst : ∀ {s₁ s₂ : Sig} (ds : ADefs (s₁,x)) (M : Meta s₁) (θ : ESub s₁ s₂),
    fixMeta (ds.esubst θ.lift) (M.esubst θ) = (fixMeta ds M).esubst θ
  | _, _, ds, .node ss kids, θ => by
      simp only [fixMeta, Meta.esubst, List.map_map, fixMetas_esubst ds kids θ.lift]
      congr 1
      apply List.map_congr_left
      intro e _
      simp only [Function.comp, ASeal.esubst, ASeal.withV, tyOf_esubst]
theorem fixMetas_esubst : ∀ {t₁ t₂ : Sig} (ds : ADefs t₁) (ks : Metas t₁) (θ : ESub t₁ t₂),
    fixMetas (ds.esubst θ) (ks.esubst θ) = (fixMetas ds ks).esubst θ
  | _, _, _, .nil, _ => rfl
  | _, _, ds, .cons ks b M, θ => by
      simp only [fixMetas, Metas.esubst, fixMetas_esubst ds ks θ, bodyOf_esubst,
        fixMeta_esubst (bodyOf ds b) M θ]
end

mutual
theorem fixTm_esubst : ∀ {s₁ s₂ : Sig} (t : ATm s₁) (θ : ESub s₁ s₂),
    (fixTm t).esubst θ = fixTm (t.esubst θ)
  | _, _, .path _ _, _ => rfl
  | _, _, .val v _, θ => by simp only [fixTm, ATm.esubst, fixVal_esubst v θ]
  | _, _, .app _ _ _ _, _ => rfl
  | _, _, .lett t u, θ => by
      simp only [fixTm, ATm.esubst, fixTm_esubst t θ, fixTm_esubst u θ.lift]
  | _, _, .cast t _, θ => by simp only [fixTm, ATm.esubst, fixTm_esubst t θ]
  | _, _, .valS _ ds M _, θ => by
      simp only [fixTm, ATm.esubst, fixDefs_esubst ds θ.lift]
      rw [← fixDefs_esubst ds θ.lift, fixMeta_esubst]
theorem fixVal_esubst : ∀ {s₁ s₂ : Sig} (v : AVal s₁) (θ : ESub s₁ s₂),
    (fixVal v).esubst θ = fixVal (v.esubst θ)
  | _, _, .new _ ds, θ => by simp only [fixVal, AVal.esubst, fixDefs_esubst ds θ.lift]
  | _, _, .lam _ t, θ => by simp only [fixVal, AVal.esubst, fixTm_esubst t θ.lift]
theorem fixDef_esubst : ∀ {s₁ s₂ : Sig} (d : ADef s₁) (θ : ESub s₁ s₂),
    (fixDef d).esubst θ = fixDef (d.esubst θ)
  | _, _, .typ _ _, _ => rfl
  | _, _, .path _ _ _, _ => rfl
  | _, _, .lam _ _ t _, θ => by simp only [fixDef, ADef.esubst, fixTm_esubst t θ.lift]
  | _, _, .new _ _ ds _, θ => by simp only [fixDef, ADef.esubst, fixDefs_esubst ds θ.lift]
theorem fixDefs_esubst : ∀ {s₁ s₂ : Sig} (ds : ADefs s₁) (θ : ESub s₁ s₂),
    (fixDefs ds).esubst θ = fixDefs (ds.esubst θ)
  | _, _, .nil, _ => rfl
  | _, _, .cons ds d, θ => by
      simp only [fixDefs, ADefs.esubst, fixDefs_esubst ds θ, fixDef_esubst d θ]
end

/-! ## The identity on backed terms -/

mutual
theorem fixMeta_id {n : Nat} : ∀ {s : Sig} (ds : ADefs (s,x)) (M : Meta s), MetaOk n ds M →
    fixMeta ds M = M
  | _, ds, .node ss kids, h => by
      cases h with
      | node hdef _ _ _ hks =>
          simp only [fixMeta, fixMetas_id ds kids hks]
          congr 1
          conv => rhs; rw [← List.map_id ss]
          apply List.map_congr_left
          intro e he
          simp only [tyOf, hdef e he]
          rfl
theorem fixMetas_id {n : Nat} : ∀ {t : Sig} (ds : ADefs t) (ks : Metas t), MetasOk n ds ks →
    fixMetas ds ks = ks
  | _, _, .nil, _ => rfl
  | _, ds, .cons ks b M, h => by
      cases h with
      | cons hks hg hM =>
          simp only [fixMetas, fixMetas_id ds ks hks, bodyOf, hg, fixMeta_id _ M hM]
end

mutual
theorem fixTm_id : ∀ {s : Sig} (t : ATm s) (Ξ : SealTab s), t.Backed Ξ → fixTm t = t
  | _, .path _ _, _, _ => rfl
  | _, .val v _, Ξ, h => by simp only [fixTm, fixVal_id v Ξ h.1]
  | _, .app _ _ _ _, _, _ => rfl
  | _, .lett t u, Ξ, h => by
      simp only [fixTm, fixTm_id t Ξ h.1, fixTm_id u _ h.2]
  | _, .cast t _, Ξ, h => by simp only [fixTm, fixTm_id t Ξ h.1]
  | _, .valS _ ds M _, Ξ, h => by
      simp only [fixTm, fixDefs_id ds _ h.1, fixMeta_id ds M h.2.1]
theorem fixVal_id : ∀ {s : Sig} (v : AVal s) (Ξ : SealTab s), v.Backed Ξ → fixVal v = v
  | _, .new _ ds, Ξ, h => by simp only [fixVal, fixDefs_id ds _ h]
  | _, .lam _ t, Ξ, h => by simp only [fixVal, fixTm_id t _ h]
theorem fixDef_id : ∀ {s : Sig} (d : ADef s) (Ξ : SealTab s), d.Backed Ξ → fixDef d = d
  | _, .typ _ _, _, _ => rfl
  | _, .path _ _ _, _, _ => rfl
  | _, .lam _ _ t _, Ξ, h => by simp only [fixDef, fixTm_id t _ h.1]
  | _, .new _ _ ds _, Ξ, h => by simp only [fixDef, fixDefs_id ds _ h.1]
theorem fixDefs_id : ∀ {s : Sig} (ds : ADefs s) (Ξ : SealTab s), ds.Backed Ξ → fixDefs ds = ds
  | _, .nil, _, _ => rfl
  | _, .cons ds d, Ξ, h => by simp only [fixDefs, fixDefs_id ds Ξ h.1, fixDef_id d Ξ h.2]
end

/-! ## Flattening and the collected table -/

/-- The member type that the definitions give a flattened seal, at its fields. -/
def tyAt : {s : Sig} → ADefs (s,x) → List Label → Label → Option (Ty (s,x))
  | _, ds, [], A =>
      match ADefs.get? ds A with
      | some (.typ _ U) => some U
      | _ => none
  | _, ds, b :: key, A =>
      match ADefs.get? ds b with
      | some (.new _ _ ds' _) =>
          (tyAt ds' key A).map
            (fun U => U.subst (ESub.one (ofPath ((Path.var .here).sel b))).paths)
      | _ => none

/-- A flattened seal at the member type that the definitions give it. -/
def fixEntry {s : Sig} (ds : ADefs (s,x)) (f : List Label × ASeal (s,x)) :
    List Label × ASeal (s,x) :=
  (f.1, f.2.withV ((tyAt ds f.1 f.2.A).getD f.2.V))

theorem tyOf_eq_tyAt {s : Sig} (ds : ADefs (s,x)) (A : Label) (V : Ty (s,x)) :
    tyOf ds A V = (tyAt ds [] A).getD V := by
  unfold tyOf tyAt
  cases ADefs.get? ds A with
  | none => rfl
  | some d => cases d <;> rfl

theorem tyAt_nil {s : Sig} : ∀ (key : List Label) (A : Label),
    tyAt (s := s) .nil key A = none
  | [], _ => rfl
  | _ :: _, _ => rfl

theorem tyAt_kid {s : Sig} (ds : ADefs (s,x)) (b : Label) (key : List Label) (A : Label)
    (V : Ty ((s,x),x)) :
    ((tyAt (bodyOf ds b) key A).getD V).subst (ESub.one (ofPath ((Path.var .here).sel b))).paths =
      (tyAt ds (b :: key) A).getD
        (V.subst (ESub.one (ofPath ((Path.var .here).sel b))).paths) := by
  unfold bodyOf
  rw [tyAt]
  cases ADefs.get? ds b with
  | none => simp only [tyAt_nil, Option.getD_none]
  | some d =>
      cases d with
      | new a T ds' P =>
          simp only
          cases tyAt ds' key A <;> rfl
      | typ _ _ => simp only [tyAt_nil, Option.getD_none]
      | path _ _ _ => simp only [tyAt_nil, Option.getD_none]
      | lam _ _ _ _ => simp only [tyAt_nil, Option.getD_none]

mutual
theorem flat_fixMeta : ∀ {s : Sig} (ds : ADefs (s,x)) (M : Meta s),
    Meta.flat (fixMeta ds M) = (Meta.flat M).map (fixEntry ds)
  | _, ds, .node ss kids => by
      simp only [fixMeta, Meta.flat, List.map_append, List.map_map, flatWith_fixMetas ds kids]
      congr 1
      apply List.map_congr_left
      intro e _
      simp only [Function.comp, fixEntry, tyOf_eq_tyAt]
theorem flatWith_fixMetas : ∀ {s : Sig} (ds : ADefs (s,x)) (ks : Metas (s,x)),
    Metas.flatWith (.var .here) (fixMetas ds ks) =
      (Metas.flatWith (.var .here) ks).map (fixEntry ds)
  | _, _, .nil => rfl
  | _, ds, .cons ks b M => by
      simp only [fixMetas, Metas.flatWith, List.map_append, List.map_map,
        flatWith_fixMetas ds ks, flat_fixMeta (bodyOf ds b) M]
      congr 1
      apply List.map_congr_left
      intro f _
      simp only [Function.comp, fixEntry, instSeal, ASeal.esubst, ASeal.withV]
      rw [tyAt_kid]
end

/-- **The collected table does not read member types.** -/
theorem flatTab_fixMeta {s : Sig} (ds : ADefs (s,x)) (M : Meta s) :
    flatTab (Meta.flat (fixMeta ds M)) = flatTab (Meta.flat M) := by
  rw [flat_fixMeta]
  unfold flatTab entries
  rw [List.map_map]
  rfl

/-- Key coherence is kept by a map that keeps the fields and the label of each entry. -/
theorem keyCoh_map {t : Sig} {L : List (List Label × ASeal t)} (h : KeyCoh L)
    (g : List Label × ASeal t → List Label × ASeal t) (hg₁ : ∀ f, (g f).1 = f.1)
    (hg₂ : ∀ f, (g f).2.A = f.2.A) : KeyCoh (L.map g) := by
  intro a b ha hb hfs hA
  obtain ⟨f₁, hf₁, rfl⟩ := List.mem_map.mp ha
  obtain ⟨f₂, hf₂, rfl⟩ := List.mem_map.mp hb
  have h₁ : f₁.1 = f₂.1 := by rw [← hg₁ f₁, ← hg₁ f₂]; exact hfs
  have e := h f₁ f₂ hf₁ hf₂ h₁ (by rw [← hg₂ f₁, ← hg₂ f₂]; exact hA)
  have : f₁ = f₂ := Prod.ext h₁ e
  rw [this]

/-! ## The context-free conditions, transported -/

/-- A type definition found in definitions whose erasure is an instance of the erasure of `ds₂`
is found in `ds₂`. -/
theorem typ_transport {t : Sig} {ds₁ ds₂ : ADefs t} {σ : PathSubst t t}
    (he : ds₁.erase = ds₂.erase.subst σ) {A : Label} {V : Ty t}
    (h : ADefs.get? ds₁ A = some (.typ A V)) : ∃ V₀, ADefs.get? ds₂ A = some (.typ A V₀) := by
  have h₁ : ds₁.erase.get A = some (.typ A V) := by
    rw [CoPDotStoreW.ADefs.erase_get, h]; rfl
  rw [he, CoPDotStoreW.Defs.get_subst] at h₁
  cases h₂ : ds₂.erase.get A with
  | none => rw [h₂] at h₁; cases h₁
  | some d₀ =>
      rw [h₂] at h₁
      cases d₀ with
      | typ A₀ V₀ =>
          simp only [Option.map, Def.subst, Option.some.injEq, Def.typ.injEq] at h₁
          obtain ⟨rfl, -⟩ := h₁
          exact ⟨V₀, SealSourceW.get_typ_of_erase rfl h₂⟩
      | trm _ _ => simp [Def.subst] at h₁

/-- The same for a nested literal, with its stored body. -/
theorem new_transport {t : Sig} {ds₁ ds₂ : ADefs t} {σ : PathSubst t t}
    (he : ds₁.erase = ds₂.erase.subst σ) {b : Label} {T : Ty (t,x)} {ds' : ADefs (t,x)}
    {P : PEv t} (h : ADefs.get? ds₁ b = some (.new b T ds' P)) :
    ∃ T₀ dnA P₀, ADefs.get? ds₂ b = some (.new b T₀ dnA P₀) ∧
      ds'.erase = dnA.erase.subst σ.lift := by
  have h₁ : ds₁.erase.get b = some (.trm b (.defv (.new T ds'.erase))) := by
    rw [CoPDotStoreW.ADefs.erase_get, h]; rfl
  rw [he, CoPDotStoreW.Defs.get_subst] at h₁
  cases h₂ : ds₂.erase.get b with
  | none => rw [h₂] at h₁; cases h₁
  | some d₀ =>
      rw [h₂] at h₁
      cases d₀ with
      | typ _ _ => simp [Def.subst] at h₁
      | trm a r =>
          cases r with
          | defp _ => simp [Def.subst, Rhs.subst] at h₁
          | defv v =>
              cases v with
              | lam _ _ => simp [Def.subst, Rhs.subst, Val.subst] at h₁
              | new T₀ k' =>
                  simp only [Option.map, Def.subst, Rhs.subst, Val.subst, Option.some.injEq,
                    Def.trm.injEq, Rhs.defv.injEq, Val.new.injEq] at h₁
                  obtain ⟨rfl, -, hk⟩ := h₁
                  obtain ⟨dnA, P₀, hg, hdn⟩ := SealSourceW.get_new_of_erase rfl h₂
                  exact ⟨T₀, dnA, P₀, hg, by rw [hdn]; exact hk.symm⟩

mutual
/-- **The conditions hold for the fixed metadata** against any definitions whose erasure has an
instance that is the erasure of the definitions the metadata were checked against. -/
theorem MetaOk.fix {n : Nat} : ∀ {s : Sig} (M : Meta s) {ds₁ ds₂ : ADefs (s,x)}
    (σ : PathSubst (s,x) (s,x)), MetaOk n ds₁ M → ds₁.erase = ds₂.erase.subst σ →
      MetaOk n ds₂ (fixMeta ds₂ M)
  | _, .node ss kids, ds₁, ds₂, σ, h, he => by
      have hflat := flat_fixMeta ds₂ (.node ss kids)
      cases h with
      | node hdef hrk hev hcoh hks =>
          refine .node ?_ ?_ ?_ ?_ ?_
          · intro e' he'
            obtain ⟨e, he₀, rfl⟩ := List.mem_map.mp he'
            obtain ⟨V₀, hV₀⟩ := typ_transport he (hdef e he₀)
            show ADefs.get? ds₂ e.A = some (.typ e.A (tyOf ds₂ e.A e.V))
            simp only [tyOf, hV₀]
          · intro e' he'
            obtain ⟨e, he₀, rfl⟩ := List.mem_map.mp he'
            exact hrk e he₀
          · intro e' he'
            obtain ⟨e, he₀, rfl⟩ := List.mem_map.mp he'
            exact hev e he₀
          · have hc : KeyCoh (Meta.flat (fixMeta ds₂ (.node ss kids))) := by
              rw [hflat]
              exact keyCoh_map hcoh _ (fun _ => rfl) (fun _ => rfl)
            exact hc
          · exact MetasOk.fix kids σ hks he
theorem MetasOk.fix {n : Nat} : ∀ {t : Sig} (ks : Metas t) {ds₁ ds₂ : ADefs t}
    (σ : PathSubst t t), MetasOk n ds₁ ks → ds₁.erase = ds₂.erase.subst σ →
      MetasOk n ds₂ (fixMetas ds₂ ks)
  | _, .nil, _, _, _, _, _ => .nil
  | _, .cons ks b M, ds₁, ds₂, σ, h, he => by
      cases h with
      | cons hks hg hM =>
          obtain ⟨T₀, dnA, P₀, hget, hed⟩ := new_transport he hg
          have hb : bodyOf ds₂ b = dnA := by simp only [bodyOf, hget]
          refine .cons (T' := T₀) (ds' := dnA) (P := P₀) (MetasOk.fix ks σ hks he) hget ?_
          show MetaOk n dnA (fixMeta (bodyOf ds₂ b) M)
          rw [hb]
          exact MetaOk.fix M σ.lift hM hed
end

mutual
/-- **Backing of metadata does not read member types.** -/
theorem MetaBacked.fix : ∀ {s : Sig} {Ξ : SealTab s} (ds : ADefs (s,x)) (M : Meta s),
    MetaBacked Ξ M → MetaBacked Ξ (fixMeta ds M)
  | _, Ξ, ds, .node ss kids, h => by
      have hT := flatTab_fixMeta ds (.node ss kids)
      cases h with
      | node hss hkb =>
          refine .node ?_ ?_
          · intro e' he'
            obtain ⟨e, he₀, rfl⟩ := List.mem_map.mp he'
            have h₀ := hss e he₀
            show e.c.Backed (consTab Ξ (flatTab (Meta.flat (fixMeta ds (.node ss kids))))) ∧
              e.d.Backed (consTab Ξ (flatTab (Meta.flat (fixMeta ds (.node ss kids)))))
            rw [hT]
            exact h₀
          · show MetasBacked (consTab Ξ (flatTab (Meta.flat (fixMeta ds (.node ss kids)))))
              (fixMetas ds kids)
            rw [hT]
            exact MetasBacked.fix ds kids hkb
theorem MetasBacked.fix : ∀ {t : Sig} {Ξ : SealTab t} (ds : ADefs t) (ks : Metas t),
    MetasBacked Ξ ks → MetasBacked Ξ (fixMetas ds ks)
  | _, _, _, .nil, _ => .nil
  | _, _, ds, .cons ks b M, h => by
      cases h with
      | cons hks hM => exact .cons (MetasBacked.fix ds ks hks) (MetaBacked.fix _ M hM)
end

/-! ## The table a `let` gives its variable -/

theorem bound_fixTm {s : Sig} (t : ATm s) : bound (fixTm t) = bound t := by
  cases t with
  | valS T ds M Q =>
      show flatTab (Meta.flat (fixMeta (fixDefs ds) M)) = flatTab (Meta.flat M)
      exact flatTab_fixMeta _ _
  | path _ _ => rfl
  | val _ _ => rfl
  | app _ _ _ _ => rfl
  | lett _ _ => rfl
  | cast _ _ => rfl

theorem bound_reskel {s₁ s₂ : Sig} (t : ATm s₂) (ρ : Rename s₂ s₁) (k : Tm s₁) :
    bound (t.reskel ρ k) = bound (t.rename ρ) := by
  cases t with
  | valS T ds M Q =>
      cases k with
      | val v => cases v <;> rfl
      | path _ => rfl
      | app _ _ => rfl
      | lett _ _ => rfl
  | path _ _ => cases k <;> rfl
  | val _ _ => cases k <;> rfl
  | app _ _ _ _ => cases k <;> rfl
  | lett _ _ => cases k <;> rfl
  | cast _ _ => rfl

/-! ## The fixed re-skeleton is backed -/

mutual
/-- **Backing of the fixed re-skeleton**, sealed literals included, for an annotation whose
erasure is an instance of the skeleton. -/
theorem tm_fix_backed : ∀ {s₁ s₂ : Sig} {Ξ₂ : SealTab s₂} {Ξ₁ : SealTab s₁} (t : ATm s₂)
    (ρ : Rename s₂ s₁) (θ : ESub s₁ s₂) (k : Tm s₁), ρ.ecompW θ = ESub.id →
    t.erase = k.subst θ.paths → SealRen ρ Ξ₂ Ξ₁ → t.Backed Ξ₂ →
      (fixTm (t.reskel ρ k)).Backed Ξ₁
  | _, _, _, _, .path _ P, _, _, k, _, he, hρ, hb => by
      cases k with
      | path _ => exact backed_rename_ev P hρ hb
      | val _ => simp [ATm.erase, Tm.subst] at he
      | app _ _ => simp [ATm.erase, Tm.subst] at he
      | lett _ _ => simp [ATm.erase, Tm.subst] at he
  | _, _, _, _, .val v c, ρ, θ, k, hθ, he, hρ, hb => by
      cases k with
      | val v₀ =>
          simp [ATm.erase, Tm.subst] at he
          exact ⟨val_fix_backed v ρ θ v₀ hθ he hρ hb.1, backed_rename_co c hρ hb.2⟩
      | path _ => simp [ATm.erase, Tm.subst] at he
      | app _ _ => simp [ATm.erase, Tm.subst] at he
      | lett _ _ => simp [ATm.erase, Tm.subst] at he
  | _, _, _, _, .app _ P _ Q, _, _, k, _, he, hρ, hb => by
      cases k with
      | app _ _ => exact ⟨backed_rename_ev P hρ hb.1, backed_rename_ev Q hρ hb.2⟩
      | path _ => simp [ATm.erase, Tm.subst] at he
      | val _ => simp [ATm.erase, Tm.subst] at he
      | lett _ _ => simp [ATm.erase, Tm.subst] at he
  | _, _, Ξ₂, Ξ₁, .lett t u, ρ, θ, k, hθ, he, hρ, hb => by
      cases k with
      | lett t₀ u₀ =>
          simp [ATm.erase, Tm.subst] at he
          refine ⟨tm_fix_backed t ρ θ t₀ hθ he.1 hρ hb.1, ?_⟩
          have hS : SealRen ρ.lift (consTab Ξ₂ (bound t))
              (consTab Ξ₁ (bound (fixTm (t.reskel ρ t₀)))) := by
            rw [bound_fixTm, bound_reskel]
            exact SealRen.cons hρ (bound_rename t ρ hb.1)
          exact tm_fix_backed u ρ.lift θ.lift u₀ (ESub.ecomp_lift_id hθ)
            (by rw [ESub.lift_paths]; exact he.2) hS hb.2
      | path _ => simp [ATm.erase, Tm.subst] at he
      | val _ => simp [ATm.erase, Tm.subst] at he
      | app _ _ => simp [ATm.erase, Tm.subst] at he
  | _, _, _, _, .cast t c, ρ, θ, k, hθ, he, hρ, hb =>
      ⟨tm_fix_backed t ρ θ k hθ he hρ hb.1, backed_rename_co c hρ hb.2⟩
  | _, _, _, _, .valS T ds M Q, ρ, θ, k, hθ, he, hρ, hb => by
      cases k with
      | val v₀ =>
          cases v₀ with
          | new T₀ ds₀ =>
              simp [ATm.erase, Tm.subst, Val.subst] at he
              obtain ⟨-, hds⟩ := he
              have hds' : ds.erase = ds₀.subst θ.lift.paths := by
                rw [ESub.lift_paths]; exact hds
              have hS := SealRen.cons hρ (flatTab_rename ρ hb.2.1 (Nat.le_refl _))
              have hθ' := ESub.ecomp_lift_id hθ
              have hD : (fixDefs (ds.reskel ρ.lift ds₀)).erase = ds₀ := by
                rw [fixDefs_erase]
                exact (ADefs.reskel_laws ds ρ.lift θ.lift ds₀ hθ' hds').1
              simp only [ATm.reskel, fixTm, ATm.Backed, flatTab_fixMeta]
              refine ⟨defs_fix_backed ds ρ.lift θ.lift ds₀ hθ' hds' hS hb.1, ?_, ?_,
                backed_rename_ev Q hS hb.2.2.2⟩
              · refine MetaOk.fix _ (θ.lift.paths.comp (PathSubst.ofRename ρ.lift))
                  (hb.2.1.rename_outer ρ) ?_
                rw [hD, CoPDotAnnW.ADefs.erase_rename, hds', ← Defs.subst_ofRename,
                  Defs.subst_subst]
              · exact MetaBacked.fix _ _ (MetaBacked.rename hρ hb.2.1 (Nat.le_refl _) hb.2.2.1)
          | lam _ _ => simp [ATm.erase, Tm.subst, Val.subst] at he
      | path _ => simp [ATm.erase, Tm.subst] at he
      | app _ _ => simp [ATm.erase, Tm.subst] at he
      | lett _ _ => simp [ATm.erase, Tm.subst] at he
theorem val_fix_backed : ∀ {s₁ s₂ : Sig} {Ξ₂ : SealTab s₂} {Ξ₁ : SealTab s₁} (v : AVal s₂)
    (ρ : Rename s₂ s₁) (θ : ESub s₁ s₂) (k : Val s₁), ρ.ecompW θ = ESub.id →
    v.erase = k.subst θ.paths → SealRen ρ Ξ₂ Ξ₁ → v.Backed Ξ₂ →
      (fixVal (v.reskel ρ k)).Backed Ξ₁
  | _, _, _, _, .new _ ds, ρ, θ, k, hθ, he, hρ, hb => by
      cases k with
      | new T₀ ds₀ =>
          simp [AVal.erase, Val.subst] at he
          exact defs_fix_backed ds ρ.lift θ.lift ds₀ (ESub.ecomp_lift_id hθ)
            (by rw [ESub.lift_paths]; exact he.2) hρ.lift hb
      | lam _ _ => simp [AVal.erase, Val.subst] at he
  | _, _, _, _, .lam _ t, ρ, θ, k, hθ, he, hρ, hb => by
      cases k with
      | lam S₀ t₀ =>
          simp [AVal.erase, Val.subst] at he
          exact tm_fix_backed t ρ.lift θ.lift t₀ (ESub.ecomp_lift_id hθ)
            (by rw [ESub.lift_paths]; exact he.2) hρ.lift hb
      | new _ _ => simp [AVal.erase, Val.subst] at he
theorem def_fix_backed : ∀ {s₁ s₂ : Sig} {Ξ₂ : SealTab s₂} {Ξ₁ : SealTab s₁} (d : ADef s₂)
    (ρ : Rename s₂ s₁) (θ : ESub s₁ s₂) (k : Def s₁), ρ.ecompW θ = ESub.id →
    d.erase = k.subst θ.paths → SealRen ρ Ξ₂ Ξ₁ → d.Backed Ξ₂ →
      (fixDef (d.reskel ρ k)).Backed Ξ₁
  | _, _, _, _, .typ _ _, _, _, k, _, he, _, _ => by
      cases k with
      | typ _ _ => exact trivial
      | trm _ _ => simp [ADef.erase, Def.subst] at he
  | _, _, _, _, .path _ _ Q, _, _, k, _, he, hρ, hb => by
      cases k with
      | typ _ _ => simp [ADef.erase, Def.subst] at he
      | trm _ r =>
          cases r with
          | defp _ => exact backed_rename_ev Q hρ hb
          | defv _ => simp [ADef.erase, Def.subst, Rhs.subst] at he
  | _, _, _, _, .lam _ _ t c, ρ, θ, k, hθ, he, hρ, hb => by
      cases k with
      | typ _ _ => simp [ADef.erase, Def.subst] at he
      | trm _ r =>
          cases r with
          | defp _ => simp [ADef.erase, Def.subst, Rhs.subst] at he
          | defv v =>
              cases v with
              | new _ _ => simp [ADef.erase, Def.subst, Rhs.subst, Val.subst] at he
              | lam S₀ t₀ =>
                  simp [ADef.erase, Def.subst, Rhs.subst, Val.subst] at he
                  exact ⟨tm_fix_backed t ρ.lift θ.lift t₀ (ESub.ecomp_lift_id hθ)
                    (by rw [ESub.lift_paths]; exact he.2.2) hρ.lift hb.1,
                    backed_rename_co c hρ hb.2⟩
  | _, _, _, _, .new _ _ ds P, ρ, θ, k, hθ, he, hρ, hb => by
      cases k with
      | typ _ _ => simp [ADef.erase, Def.subst] at he
      | trm _ r =>
          cases r with
          | defp _ => simp [ADef.erase, Def.subst, Rhs.subst] at he
          | defv v =>
              cases v with
              | lam _ _ => simp [ADef.erase, Def.subst, Rhs.subst, Val.subst] at he
              | new T₀ ds₀ =>
                  simp [ADef.erase, Def.subst, Rhs.subst, Val.subst] at he
                  exact ⟨defs_fix_backed ds ρ.lift θ.lift ds₀ (ESub.ecomp_lift_id hθ)
                    (by rw [ESub.lift_paths]; exact he.2.2) hρ.lift hb.1,
                    backed_rename_ev P hρ hb.2⟩
theorem defs_fix_backed : ∀ {s₁ s₂ : Sig} {Ξ₂ : SealTab s₂} {Ξ₁ : SealTab s₁} (ds : ADefs s₂)
    (ρ : Rename s₂ s₁) (θ : ESub s₁ s₂) (k : Defs s₁), ρ.ecompW θ = ESub.id →
    ds.erase = k.subst θ.paths → SealRen ρ Ξ₂ Ξ₁ → ds.Backed Ξ₂ →
      (fixDefs (ds.reskel ρ k)).Backed Ξ₁
  | _, _, _, _, .nil, _, _, _, _, _, _, _ => by
      simp only [ADefs.reskel, fixDefs]
      exact trivial
  | _, _, _, _, .cons ds d, ρ, θ, k, hθ, he, hρ, hb => by
      cases k with
      | nil => simp [ADefs.erase, Defs.subst] at he
      | cons ds₀ d₀ =>
          simp [ADefs.erase, Defs.subst] at he
          exact ⟨defs_fix_backed ds ρ θ ds₀ hθ he.1 hρ hb.1,
            def_fix_backed d ρ θ d₀ hθ he.2 hρ hb.2⟩
end

/-! ## The stored body of an opened literal -/

/-- **The fixed stored body is backed** under the self of the stored literal. -/
theorem reskelSelf_fix_backed {s : Sig} (k : Defs (s,x)) (D : ADefs s) (P : PEv s)
    (he : D.erase = k.substPath P.path) {Ξ : SealTab s} (h : D.Backed Ξ) :
    (fixDefs (ADefs.reskelSelf k D)).Backed Ξ.lift :=
  defs_fix_backed D Rename.succ (ESub.one P) k (ESub.succ_ecomp_one P)
    (by rw [ESub.one_paths]; exact he) (SealRen.succ Ξ) h

/-- **The stored definition of an opened literal**, typed, with exact erasure: as
`DTy.new_of_opened`, at the fixed stored body. -/
theorem new_of_opened_fix {s : Sig} {J : CoPDotProbeW.PRel s} {Γ : Ctx s} {r : Path s}
    {b : Label} {T : Ty (s,x)} {k : Defs (s,x)} {D : ADefs s} {R : PEv s} {X : Ty s} {c : Co s}
    (ht : (Ty.mu T).tight = true)
    (hR : PTy J Γ R X) (hr : R.path = r) (hc : CTy J Γ c X (.rcd (.trm b (.mu T))))
    (hD : DsTy J Γ (r.sel b) D (T.substPath (r.sel b)))
    (he : D.erase = k.substPath (r.sel b)) (hfix : fixDefs D = D) :
    DTy J Γ r (.new b T (fixDefs (ADefs.reskelSelf k D)) (.sel (.cast R c) b)) (.trm b (.mu T)) ∧
    (ADef.new b T (fixDefs (ADefs.reskelSelf k D)) (.sel (.cast R c) b)).erase
      = .trm b (.defv (.new T k)) := by
  have hP : PTy J Γ (.sel (.cast R c) b) (.mu T) := .sel (.cast hR hc)
  have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
  have hl := ADefs.reskel_inst (k := k) (D := D) (.sel (.cast R c) b) (by rw [hpath]; exact he)
  refine ⟨.new ht hP hpath ?_, ?_⟩
  · rw [fixDefs_esubst, hl.2, hfix]
    exact hD
  · simp only [ADef.erase, fixDefs_erase, hl.1]

/-- A table that matches a claim environment: its claims, with identity coercions. -/
def canonTab {s : Sig} (Δ : SealSourceW.SCl s) : SealTab s :=
  fun l A => (Δ l A).map (fun b => ⟨b.1, b.2, .id, .id⟩)

theorem matches_canon {s : Sig} (Δ : SealSourceW.SCl s) : SealSourceW.Matches Δ (canonTab Δ) := by
  intro l A L U h
  exact ⟨⟨L, U, .id, .id⟩, by simp [canonTab, h], rfl, rfl⟩

end CoPDot.CoreReview

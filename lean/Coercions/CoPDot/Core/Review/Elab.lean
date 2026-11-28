import Coercions.CoPDot.Core.Review.Statements
import Coercions.CoPDot.Core.Review.Fix

/-!
# M1: the four results for the absorbed judgment `STyA`

The elaboration of `OptProofW/EmptyObj/Target.lean`, with `STyw` replaced by `STyA`.  Every case
is the accepted one except `ty_def_open`: its premise is now a derivation of `SDefsA` itself,
elaborated by the recursion; its annotation may contain sealed literals, and the stored body is
the re-skeleton fixed by `fixDefs` (`CoPDot/CoreReview/Fix.lean`).

* `aelab`, `aelab_sub`, `aelab_def`, `aelab_defs`: elaboration of the absorbed judgments.
* `tElabA`, `tAdmA`, `tSafetyA`, `tLiftA`, `generalA`: **the obligations of
  `CoPDot/CoreReview/Statements.lean`, proved.**
-/

namespace CoPDot.CoreReview

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl Conf Reds NormForm PathSafe)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW (SealTab MemSeal lvl lvl_lt strengthen)

open CoPDotStoreW (ESub.openRoot)

open CoPDotMachW

open CoPDotBridgeW

open SealPathsW

open SealStoreW

open NestedStoreW (Meta Metas MetaTy MetasTy MetaOk MetasOk MetaBacked MetasBacked OnlyRoot KeyCoh flatTab instSeal selPath)

open LocSealsW (listTab)

open SealSourceW

open OpenedPilotW

open OpenedRecW (FTy FSub FDef FDefs felab_defs)

open OptW

open OptWP


mutual
/-- Elaboration of a term derivation. -/
theorem aelab {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} (d : STyA G Δ t T)
    (J : PRel s) : BAnnot J G Δ t T := by
  match d with
  | .ty_var h =>
      subst h
      exact ⟨.var _, .var, rfl, fun _ _ => trivial⟩
  | .ty_all_intro d₁ =>
      -- the body as it is annotated: a sealed literal stays a sealed literal
      obtain ⟨t', ht, he, hb⟩ := (aelab d₁ J.lift).tm
      exact Or.inl ⟨.lam _ t', _, .id, .lam ht, .id, by simp only [AVal.erase, he],
        fun Ξ hΞ => ⟨hb _ hΞ.lift, trivial⟩⟩
  | .ty_all_elim d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (aelab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (aelab d₂ J).path
      exact ⟨.app _ P _ Q, .app hP hp hQ hq, rfl, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_new_intro d₁ =>
      obtain ⟨ds', hds, he, hb⟩ :=
        aelab_defs d₁ J.lift (R := .var .here) (c := .id) .var rfl .id trivial trivial
      exact Or.inl ⟨.new _ ds', _, .id, .new hds, .id, by simp only [AVal.erase, he],
        fun Ξ hΞ => ⟨hb _ hΞ.lift, trivial⟩⟩
  | .ty_new_elim d₁ =>
      obtain ⟨P, hP, hp, hb⟩ := (aelab d₁ J).path
      exact ⟨.sel P _, .sel hP, by simp only [PEv.path, hp], hb⟩
  | .ty_rcd_intro d₁ =>
      obtain ⟨Q, hQ, hq, hb⟩ := (aelab d₁ J).path
      exact ⟨.fldI _ _ Q, .fldI hQ hq, rfl, hb⟩
  | .ty_let d₁ d₂ =>
      -- the initializer in its ordinary form: a sealed literal is under an identity cast
      obtain ⟨t', ht, het, hbd, htb⟩ := (aelab d₁ J).init
      obtain ⟨u', hu, heu, hub⟩ := (aelab d₂ J.lift).tm
      refine ⟨.lett t' u', .lett ht hu, by simp only [ATm.erase, het, heu], ?_⟩
      intro Ξ hΞ
      refine ⟨htb Ξ hΞ, ?_⟩
      -- the annotated initializer gives the variable no entry, whatever the source initializer is
      rw [hbd, consTab_empty]
      exact hub _ hΞ.lift
  | .ty_sngl d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (aelab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (aelab d₂ J).path
      exact ⟨.sngl P Q, .sngl hP hQ hq, hp, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_path_elim d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (aelab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (aelab d₂ J).path
      exact ⟨.selS P _ Q, .selS hP hQ hq, by simp only [PEv.path, hp],
        fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_rec_intro d₁ =>
      obtain ⟨P, hP, hp, hb⟩ := (aelab d₁ J).path
      subst hp
      exact ⟨.fold _ P, .fold hP, rfl, hb⟩
  | .ty_rec_elim d₁ =>
      obtain ⟨P, hP, hp, hb⟩ := (aelab d₁ J).path
      subst hp
      exact ⟨.unfold P, .unfold hP, rfl, hb⟩
  | .ty_and_intro d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (aelab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (aelab d₂ J).path
      exact ⟨.both P Q, .both hP hQ (hq.trans hp.symm), hp, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_sngl_refl d₁ =>
      -- **GDOT-80**: the evidence of the path, at its own singleton
      obtain ⟨P, hP, hp, hb⟩ := (aelab d₁ J).path
      subst hp
      exact ⟨.srefl P, .srefl hP, rfl, hb⟩
  | .ty_sub d₁ s₁ =>
      obtain ⟨c, hc, hcb⟩ := aelab_sub s₁ J
      exact (aelab d₁ J).sub hc hcb
  | .ty_claim (l := l) (A := A) (L := L) (U := U) h =>
      -- the use of a permission: a sealed claim at the anchor, backed by every table that matches
      exact ⟨.sld l A L U, .sld, rfl, fun Ξ hΞ => hΞ _ _ _ _ h⟩
  | .ty_let_tree (T := T) M dds dtree du =>
      -- the root literal, at its precise type; its definitions may use the claims of the tree
      obtain ⟨ds', hds, he, hdb⟩ :=
        aelab_defs dds J.lift (R := .var .here) (c := .id) .var rfl .id trivial trivial
      -- the metadata of the whole tree, from the source tree and its justification derivations,
      -- against the annotated definitions that are stored
      obtain ⟨M', hsh, hMty, hMok, hMb⟩ := tree_elab dtree J ds' he
      -- the continuation, with the claims of the tree under the bound variable
      obtain ⟨u', hu, heu, hub⟩ := (aelab du J.lift).tm
      -- the literal in the old form: its certificate is the allocation variable under `id`
      refine ⟨.lett (ATm.valSc T ds' M' .id) u', .lett (.valSc (.new hds) hMty .id) hu,
        by simp only [ATm.erase, he, heu], ?_⟩
      intro Ξ hΞ
      -- the table extended by the collected table of the metadata matches the environment
      -- extended by the claims of the source tree
      have hM : Matches (Δ.cons (claims M.flat)) (consTab Ξ (flatTab M'.flat)) := by
        rw [← hsh]
        exact matches_tree hΞ M'
      exact ⟨backed_valSc (hdb _ hM) hMok (hMb Ξ hΞ) trivial, hub _ hM⟩
  | .ty_new_pub (T := T) M dds dtree dp =>
      -- GDOT-21: the sealed literal where it stands, with a certificate.  Its definitions with
      -- the claims of the tree, and the metadata against the annotated definitions that are
      -- stored, as at the `let`
      obtain ⟨ds', hds, he, hdb⟩ :=
        aelab_defs dds J.lift (R := .var .here) (c := .id) .var rfl .id trivial trivial
      obtain ⟨M', hsh, hMty, hMok, hMb⟩ := tree_elab dtree J ds' he
      -- the certificate: the evidence of the third premise, a path derivation for the allocation
      -- variable at the precise type, with the claims of the tree.  It is chosen here, before
      -- any table
      obtain ⟨Q, hQ, hq, hQb⟩ := (aelab dp J.lift).path
      refine Or.inr ⟨T, ds', M', Q, .new hds, hMty, hQ, hq, by simp only [AVal.erase, he], ?_⟩
      intro Ξ hΞ
      -- one table for the definitions and the certificate: the table collected from the
      -- metadata, over the given one; it matches the claims of the source tree
      have hM : Matches (Δ.cons (claims M.flat)) (consTab Ξ (flatTab M'.flat)) := by
        rw [← hsh]
        exact matches_tree hΞ M'
      exact ⟨hdb _ hM, hMok, hMb Ξ hΞ, hQb _ hM⟩
/-- Elaboration of a subtyping derivation. -/
theorem aelab_sub {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} (d : SSubA G Δ S T)
    (J : PRel s) : ∃ c, CTy J G c S T ∧ ∀ Ξ, Matches Δ Ξ → c.Backed Ξ := by
  match d with
  | .subtyp_top => exact ⟨.top, .top, fun _ _ => trivial⟩
  | .subtyp_bot => exact ⟨.bot, .bot, fun _ _ => trivial⟩
  | .subtyp_refl => exact ⟨.id, .id, fun _ _ => trivial⟩
  | .subtyp_trans d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := aelab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := aelab_sub d₂ J
      exact ⟨.seq c₁ c₂, .seq h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ Ξ hΞ⟩⟩
  | .subtyp_and11 => exact ⟨.p1, .p1, fun _ _ => trivial⟩
  | .subtyp_mu_elim => exact ⟨.unmu, .unmu, fun _ _ => trivial⟩  -- **GDOT-80-R2**
  | .subtyp_and12 => exact ⟨.p2, .p2, fun _ _ => trivial⟩
  | .subtyp_and2 d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := aelab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := aelab_sub d₂ J
      exact ⟨.pair c₁ c₂, .pair h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ Ξ hΞ⟩⟩
  | .subtyp_fld d₁ =>
      obtain ⟨c₁, h₁, b₁⟩ := aelab_sub d₁ J
      exact ⟨.fld _ c₁, .fld h₁, b₁⟩
  | .subtyp_typ d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := aelab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := aelab_sub d₂ J
      exact ⟨.typ _ c₁ c₂, .typ h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ Ξ hΞ⟩⟩
  | .subtyp_sngl_pq dp dq r =>
      obtain ⟨P, hP, hp, hPb⟩ := (aelab dp J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (aelab dq J).path
      have h := CTy.rp (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨.rp P Q r.hole, h, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .subtyp_sngl_qp dp dq r =>
      obtain ⟨P, hP, hp, hPb⟩ := (aelab dp J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (aelab dq J).path
      have h := CTy.rq (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨.rq P Q r.hole, h, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .subtyp_sel2 d₁ =>
      obtain ⟨R, hR, hr, hb⟩ := (aelab d₁ J).path
      subst hr
      exact ⟨.dn R _, .dn hR, hb⟩
  | .subtyp_sel1 d₁ =>
      obtain ⟨R, hR, hr, hb⟩ := (aelab d₁ J).path
      subst hr
      exact ⟨.up R _, .up hR, hb⟩
  | .subtyp_all d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := aelab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := aelab_sub d₂ J.lift
      exact ⟨.all c₁ c₂, .all h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ _ hΞ.lift⟩⟩
  | .subtyp_mu d₁ =>
      -- GDOT-10: the body in avoiding mode at its self; one coercion, typed, backed, `NoSelf`
      obtain ⟨c, hc, av, k⟩ := nsub d₁ J.lift
      exact ⟨.mu c, .mu hc (av .here rfl), fun Ξ hΞ => k _ hΞ.lift⟩
  -- **GDOT-80**: the union rules and the singleton rule
  | .subtyp_or1 => exact ⟨.inl, .inl, fun _ _ => trivial⟩
  | .subtyp_or2 => exact ⟨.inr, .inr, fun _ _ => trivial⟩
  | .subtyp_or_elim d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := aelab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := aelab_sub d₂ J
      exact ⟨.case c₁ c₂, .case h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ Ξ hΞ⟩⟩
  | .subtyp_sngl_self d₁ =>
      obtain ⟨P, hP, hp, hb⟩ := (aelab d₁ J).path
      subst hp
      exact ⟨.sself P, .sself hP, hb⟩
/-- Elaboration of a definition, given plain evidence `R` for the index path and a plain coercion
from its type into the declaration being defined. -/
theorem aelab_def {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {dd : Def s} {D : Dec s}
    (d : SDefA G Δ r dd D) (J : PRel s) :
    ∀ {R : PEv s} {X : Ty s} {c : Co s}, PTy J G R X → R.path = r → CTy J G c X (.rcd D) →
      evPlain R → coPlain c →
      ∃ d', DTy J G r d' D ∧ d'.erase = dd ∧ ∀ Ξ, Matches Δ Ξ → d'.Backed Ξ := by
  match d with
  | .ty_def_typ =>
      intro R X c _ _ _ _ _
      exact ⟨.typ _ _, .typ, rfl, fun _ _ => trivial⟩
  | .ty_def_all d₁ =>
      intro R X c _ _ _ _ _
      -- the annotated function itself is needed, with its typed body: `BAnnot.lam`
      obtain ⟨t', V, c₀, hv, hc₀, ht, hb⟩ := (aelab d₁ J).lam
      cases hv with
      | lam hbody =>
          exact ⟨.lam _ _ t' c₀, .lam (.lam hbody) hc₀, by simp only [ADef.erase, ht],
            fun Ξ hΞ => hb Ξ hΞ⟩
  | .ty_def_new (b := b) ht d₁ =>
      -- the body of a nested literal is a pDOT derivation: its plain annotation
      intro R X c hR hr hc hRp hcp
      have hP : PTy J G (.sel (.cast R c) b) (.mu _) := .sel (.cast hR hc)
      have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
      have hU := PTy.unfold hP
      rw [hpath] at hU
      obtain ⟨D', hD, he, hDp⟩ :=
        pannot_defs d₁ J hU hpath .id (show evPlain (.unfold (.sel (.cast R c) b)) from ⟨hRp, hcp⟩)
          trivial
      exact ⟨_, (DTy.new_of_opened ht hR hr hc hD he).1, (DTy.new_of_opened ht hR hr hc hD he).2,
        fun Ξ _ => plain_def_backed _ Ξ ⟨plain_defs_reskel D' Rename.succ _ hDp, hRp, hcp⟩⟩
  | .ty_def_open (b := b) (T := T) (ds := ds) ht d₁ =>
      -- **M1**: the opened premise is a derivation of this judgment, by the recursion.  Its
      -- annotation may contain sealed literals; the stored body is the fixed re-skeleton
      intro R X c hR hr hc hRp hcp
      have hP : PTy J G (.sel (.cast R c) b) (.mu T) := .sel (.cast hR hc)
      have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
      have hU := PTy.unfold hP
      rw [hpath] at hU
      obtain ⟨D', hD, he, hb⟩ :=
        aelab_defs d₁ J hU hpath .id (show evPlain (.unfold (.sel (.cast R c) b)) from ⟨hRp, hcp⟩)
          trivial
      have hfix : fixDefs D' = D' := fixDefs_id D' _ (hb _ (matches_canon Δ))
      have hn := new_of_opened_fix ht hR hr hc hD he hfix
      exact ⟨_, hn.1, hn.2, fun Ξ hΞ =>
        ⟨reskelSelf_fix_backed ds D' (.sel (.cast R c) b) (by rw [hpath]; exact he) (hb Ξ hΞ),
          plain_ev_backed _ Ξ ⟨hRp, hcp⟩⟩⟩
  | .ty_def_path d₁ =>
      intro R X c _ _ _ _ _
      obtain ⟨Q, hQ, hq, hb⟩ := (aelab d₁ J).path
      exact ⟨.path _ _ Q, .path hQ hq, rfl, hb⟩
  | .ty_def_new_fresh (b := b) (T := T) ht d₁ =>
      -- GDOT-9: the body under its fresh self, by the recursion, at the empty alias relation
      intro R X c hR hr hc hRp hcp
      have hP : PTy J G (.sel (.cast R c) b) (.mu T) := .sel (.cast hR hc)
      have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
      obtain ⟨ds', hds, he, hb⟩ :=
        aelab_defs d₁ (fun _ _ => False) (R := .var .here) (c := .id) .var rfl .id trivial trivial
      -- the stored body is that annotation with its self unfolded; no reconstruction
      refine ⟨.new b T (ds'.esubst ESub.openRoot) (.sel (.cast R c) b),
        new_fresh ht hP hpath hds, by simp only [ADef.erase, stored_body_erase, he], ?_⟩
      intro Ξ hΞ
      -- the body under the lifted table: outer claims kept, no entry for the nested self
      exact ⟨stored_body_backed (hb _ hΞ.lift), plain_ev_backed _ Ξ ⟨hRp, hcp⟩⟩
/-- Elaboration of a definition list. -/
theorem aelab_defs {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s}
    (d : SDefsA G Δ r ds T) (J : PRel s) :
    ∀ {R : PEv s} {X : Ty s} {c : Co s}, PTy J G R X → R.path = r → CTy J G c X T →
      evPlain R → coPlain c →
      ∃ ds', DsTy J G r ds' T ∧ ds'.erase = ds ∧ ∀ Ξ, Matches Δ Ξ → ds'.Backed Ξ := by
  match d with
  | .ty_defs_nil =>
      -- the added rule: the empty annotated list, by `DsTy.nil`
      intro R X c _ _ _ _ _
      exact ⟨.nil, .nil, rfl, fun _ _ => trivial⟩
  | .ty_defs_one d₁ =>
      intro R X c hR hr hc hRp hcp
      obtain ⟨d', hd, he, hb⟩ := aelab_def d₁ J hR hr hc hRp hcp
      exact ⟨.cons .nil d', .one hd, by simp only [ADefs.erase, he],
        fun Ξ hΞ => ⟨trivial, hb Ξ hΞ⟩⟩
  | .ty_defs_cons d₁ d₂ hn =>
      intro R X c hR hr hc hRp hcp
      obtain ⟨ds', hds, hes, hsb⟩ := aelab_defs d₁ J hR hr (.seq hc .p1) hRp ⟨hcp, trivial⟩
      obtain ⟨d', hd, he, hb⟩ := aelab_def d₂ J hR hr (.seq hc .p2) hRp ⟨hcp, trivial⟩
      exact ⟨.cons ds' d', .cons hds hd (by rw [hes, he]; exact hn),
        by simp only [ADefs.erase, hes, he], fun Ξ hΞ => ⟨hsb Ξ hΞ, hb Ξ hΞ⟩⟩
end

/-- **T-elab.** -/
theorem tElabA : TElabA := fun d J => (aelab d J).tm


/-- **T-safe, 1**: a closed derivation gives an admissible term with the given erasure. -/
theorem tAdmA : TAdmA := fun d => by
  obtain ⟨a, ha, he, hb⟩ := tElabA d Eq
  exact ⟨a, ⟨ha, hb _ (Matches.empty _)⟩, he⟩


/-- **T-safe, 2**: safety of every configuration that the pinned reduction reaches. -/
theorem tSafetyA : TSafetyA := fun d _ hc => by
  obtain ⟨a, ha, he⟩ := tAdmA d
  subst he
  exact admissible_erasure_safety ha hc


/-- **T-safe, 3**: one admissible annotation, fixed before the executions, lifts every one. -/
theorem tLiftA : TLiftA := fun d => by
  obtain ⟨a, ha, he⟩ := tAdmA d
  subst he
  exact ⟨a, ha, rfl, fun hc => reach_annotated ha hc⟩


/-- **The four together, for the absorbed judgment.** -/
theorem generalA : GeneralA := ⟨tElabA, tAdmA, tSafetyA, tLiftA⟩

end CoPDot.CoreReview

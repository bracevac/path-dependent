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
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Annotation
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
import Coercions.CoPDot.Core.Proof.SealPaths.Rank
import Coercions.CoPDot.Core.Proof.SealPaths.Alloc
import Coercions.CoPDot.Core.Proof.CoPDotStore.Store
import Coercions.CoPDot.Core.Proof.SealStore.Tables
import Coercions.CoPDot.Core.Proof.LocSeals.Finite
import Coercions.CoPDot.Core.Proof.LocSeals.Opening
import Coercions.CoPDot.Core.Proof.NestedStore.Meta
import Coercions.CoPDot.Core.Proof.NestedStore.Collect
import Coercions.CoPDot.Core.Proof.NestedStore.Subst
import Coercions.CoPDot.Core.Proof.SealStore.Static
import Coercions.CoPDot.Core.Proof.CoPDotStore.Open
import Coercions.CoPDot.Core.Proof.CoPDotStore.SourceLookup
import Coercions.CoPDot.Core.Proof.NestedStore.Store
import Coercions.CoPDot.Core.Proof.CoPDotMach.Raw
import Coercions.CoPDot.Core.Proof.CoPDotMach.Runtime
import Coercions.CoPDot.Core.Proof.CoPDotMach.Machine
import Coercions.CoPDot.Core.Proof.CoPDotMach.Erase
import Coercions.CoPDot.Core.Proof.CoPDotMach.Tools
import Coercions.CoPDot.Core.Proof.CoPDotMach.Admin
import Coercions.CoPDot.Core.Proof.CoPDotBridge.Lift
import Coercions.CoPDot.Core.Proof.SealSource.Rules
import Coercions.CoPDot.Core.Proof.SealSource.Plain
import Coercions.CoPDot.Core.Proof.SealSource.Coverage
import Coercions.CoPDot.Core.Proof.SealSource.Fresh
import Coercions.CoPDot.Core.Proof.SealSource.Elab
import Coercions.CoPDot.Core.Proof.OpenedPilot.Reskel
import Coercions.CoPDot.Core.Proof.OpenedFragment.Elab
import Coercions.CoPDot.Core.Proof.OpenedRec.Rules
import Coercions.CoPDot.Core.Proof.OpenedRec.Closure

/-! *Ported for GDOT-80-R2* from `OptProof/OpenedRec/Elab.lean` of the frozen GDOT-80 package (sha256 `954e2c85ee19831588d3f559d093cf770bbf2f55ec2a20d71e5eea6c3041493d`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `OpenedRec.Elab` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/OpenedRec/Elab.lean` (sha256 `74161e3bd1f3bf17784062cd32b71dce303afbb7ca7f226cbce36e84d273f454`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace OpenedRecW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl Conf Reds NormForm PathSafe)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW (SealTab MemSeal)

open CoPDotStoreW (ESub.openRoot)

open CoPDotMachW

open CoPDotBridgeW

open SealPathsW (consTab)

open SealStoreW

open SealSourceW

open OpenedPilotW

open OpenedFragmentW


mutual
/-- **Elaboration of a term derivation of the fragment.** -/
theorem felab {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} (d : FTy G Δ t T)
    (J : PRel s) : NAnnot J G Δ t T := by
  match d with
  | .ty_var h =>
      subst h
      exact ⟨.var _, .var, rfl, fun _ _ => trivial⟩
  | .ty_all_intro d₁ =>
      obtain ⟨t', ht, he, hn, hb⟩ := (felab d₁ J.lift).tm
      exact ⟨.lam _ t', _, .id, .lam ht, .id, by simp only [AVal.erase, he], hn,
        fun Ξ hΞ => ⟨hb _ hΞ.lift, trivial⟩⟩
  | .ty_all_elim d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (felab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (felab d₂ J).path
      exact ⟨.app _ P _ Q, .app hP hp hQ hq, rfl, trivial, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_new_intro d₁ =>
      obtain ⟨ds', hds, he, hn, hb⟩ :=
        felab_defs d₁ J.lift (R := .var .here) (c := .id) .var rfl .id trivial trivial
      exact ⟨.new _ ds', _, .id, .new hds, .id, by simp only [AVal.erase, he], hn,
        fun Ξ hΞ => ⟨hb _ hΞ.lift, trivial⟩⟩
  | .ty_new_elim d₁ =>
      obtain ⟨P, hP, hp, hb⟩ := (felab d₁ J).path
      exact ⟨.sel P _, .sel hP, by simp only [PEv.path, hp], hb⟩
  | .ty_rcd_intro d₁ =>
      obtain ⟨Q, hQ, hq, hb⟩ := (felab d₁ J).path
      exact ⟨.fldI _ _ Q, .fldI hQ hq, rfl, hb⟩
  | .ty_let d₁ d₂ =>
      -- the initializer has no sealed literal term: no entry for the variable, no wrapper
      obtain ⟨t', ht, het, hnt, hbd, htb⟩ := (felab d₁ J).init
      obtain ⟨u', hu, heu, hnu, hub⟩ := (felab d₂ J.lift).tm
      refine ⟨.lett t' u', .lett ht hu, by simp only [ATm.erase, het, heu], ⟨hnt, hnu⟩, ?_⟩
      intro Ξ hΞ
      refine ⟨htb Ξ hΞ, ?_⟩
      rw [hbd, consTab_empty]
      exact hub _ hΞ.lift
  | .ty_sngl d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (felab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (felab d₂ J).path
      exact ⟨.sngl P Q, .sngl hP hQ hq, hp, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_path_elim d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (felab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (felab d₂ J).path
      exact ⟨.selS P _ Q, .selS hP hQ hq, by simp only [PEv.path, hp],
        fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_rec_intro d₁ =>
      obtain ⟨P, hP, hp, hb⟩ := (felab d₁ J).path
      subst hp
      exact ⟨.fold _ P, .fold hP, rfl, hb⟩
  | .ty_rec_elim d₁ =>
      obtain ⟨P, hP, hp, hb⟩ := (felab d₁ J).path
      subst hp
      exact ⟨.unfold P, .unfold hP, rfl, hb⟩
  | .ty_and_intro d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (felab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (felab d₂ J).path
      exact ⟨.both P Q, .both hP hQ (hq.trans hp.symm), hp, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_sub d₁ s₁ =>
      obtain ⟨c, hc, hcb⟩ := felab_sub s₁ J
      exact (felab d₁ J).sub hc hcb
  | .ty_claim (l := l) (A := A) (L := L) (U := U) h =>
      -- a claim of the environment, as evidence
      exact ⟨.sld l A L U, .sld, rfl, fun Ξ hΞ => hΞ _ _ _ _ h⟩
/-- **Elaboration of a subtyping derivation of the fragment**, directly. -/
theorem felab_sub {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} (d : FSub G Δ S T)
    (J : PRel s) : ∃ c, CTy J G c S T ∧ ∀ Ξ, Matches Δ Ξ → c.Backed Ξ := by
  match d with
  | .subtyp_top => exact ⟨.top, .top, fun _ _ => trivial⟩
  | .subtyp_bot => exact ⟨.bot, .bot, fun _ _ => trivial⟩
  | .subtyp_refl => exact ⟨.id, .id, fun _ _ => trivial⟩
  | .subtyp_trans d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := felab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := felab_sub d₂ J
      exact ⟨.seq c₁ c₂, .seq h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ Ξ hΞ⟩⟩
  | .subtyp_and11 => exact ⟨.p1, .p1, fun _ _ => trivial⟩
  | .subtyp_and12 => exact ⟨.p2, .p2, fun _ _ => trivial⟩
  | .subtyp_and2 d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := felab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := felab_sub d₂ J
      exact ⟨.pair c₁ c₂, .pair h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ Ξ hΞ⟩⟩
  | .subtyp_fld d₁ =>
      obtain ⟨c₁, h₁, b₁⟩ := felab_sub d₁ J
      exact ⟨.fld _ c₁, .fld h₁, b₁⟩
  | .subtyp_typ d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := felab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := felab_sub d₂ J
      exact ⟨.typ _ c₁ c₂, .typ h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ Ξ hΞ⟩⟩
  | .subtyp_sngl_pq dp dq r =>
      obtain ⟨P, hP, hp, hPb⟩ := (felab dp J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (felab dq J).path
      have h := CTy.rp (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨.rp P Q r.hole, h, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .subtyp_sngl_qp dp dq r =>
      obtain ⟨P, hP, hp, hPb⟩ := (felab dp J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (felab dq J).path
      have h := CTy.rq (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨.rq P Q r.hole, h, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .subtyp_sel2 d₁ =>
      obtain ⟨R, hR, hr, hb⟩ := (felab d₁ J).path
      subst hr
      exact ⟨.dn R _, .dn hR, hb⟩
  | .subtyp_sel1 d₁ =>
      obtain ⟨R, hR, hr, hb⟩ := (felab d₁ J).path
      subst hr
      exact ⟨.up R _, .up hR, hb⟩
  | .subtyp_all d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := felab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := felab_sub d₂ J.lift
      exact ⟨.all c₁ c₂, .all h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ _ hΞ.lift⟩⟩
  | .subtyp_mu d₁ =>
      -- the accepted premise in avoiding mode: the accepted theorem applies to it as it is
      obtain ⟨c, hc, av, k⟩ := nsub d₁ J.lift
      exact ⟨.mu c, .mu hc (av .here rfl), fun Ξ hΞ => k _ hΞ.lift⟩
/-- **Elaboration of a definition of the fragment**, given typed plain evidence `R` for the
index path and a typed plain coercion from its type into the declaration. -/
theorem felab_def {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {dd : Def s} {D : Dec s}
    (d : FDef G Δ r dd D) (J : PRel s) :
    ∀ {R : PEv s} {X : Ty s} {c : Co s}, PTy J G R X → R.path = r → CTy J G c X (.rcd D) →
      evPlain R → coPlain c →
      ∃ d', DTy J G r d' D ∧ d'.erase = dd ∧ defNoS d' ∧ ∀ Ξ, Matches Δ Ξ → d'.Backed Ξ := by
  match d with
  | .ty_def_typ =>
      intro R X c _ _ _ _ _
      exact ⟨.typ _ _, .typ, rfl, trivial, fun _ _ => trivial⟩
  | .ty_def_all d₁ =>
      intro R X c _ _ _ _ _
      obtain ⟨t', V, c₀, hv, hc₀, ht, hn, hb⟩ := (felab d₁ J).lam
      cases hv with
      | lam hbody =>
          exact ⟨.lam _ _ t' c₀, .lam (.lam hbody) hc₀, by simp only [ADef.erase, ht], hn,
            fun Ξ hΞ => hb Ξ hΞ⟩
  | .ty_def_open (b := b) (T := T) ht d₁ =>
      -- the opened premise, by the recursion, at the unfolded witness for `r.b`
      intro R X c hR hr hc hRp hcp
      have hP : PTy J G (.sel (.cast R c) b) (.mu T) := .sel (.cast hR hc)
      have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
      have hU := PTy.unfold hP
      rw [hpath] at hU
      obtain ⟨D', hD, he, hn, hb⟩ :=
        felab_defs d₁ J hU hpath .id (show evPlain (.unfold (.sel (.cast R c) b)) from ⟨hRp, hcp⟩)
          trivial
      -- the stored definition, rebuilt over the source body: typed, exact erasure; its body has
      -- no sealed literal term and is backed under its self
      exact ⟨_, (DTy.new_of_opened ht hR hr hc hD he).1, (DTy.new_of_opened ht hR hr hc hD he).2,
        noS_reskelSelf _ D' hn,
        fun Ξ hΞ => ⟨reskelSelf_backed _ D' hn (hb Ξ hΞ), plain_ev_backed _ Ξ ⟨hRp, hcp⟩⟩⟩
  | .ty_def_path d₁ =>
      intro R X c _ _ _ _ _
      obtain ⟨Q, hQ, hq, hb⟩ := (felab d₁ J).path
      exact ⟨.path _ _ Q, .path hQ hq, rfl, trivial, hb⟩
  | .ty_def_new_fresh (b := b) (T := T) ht d₁ =>
      -- the body under its fresh self, by the recursion; the stored body by `openRoot`
      intro R X c hR hr hc hRp hcp
      have hP : PTy J G (.sel (.cast R c) b) (.mu T) := .sel (.cast hR hc)
      have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
      obtain ⟨ds', hds, he, hn, hb⟩ :=
        felab_defs d₁ (fun _ _ => False) (R := .var .here) (c := .id) .var rfl .id trivial trivial
      refine ⟨.new b T (ds'.esubst ESub.openRoot) (.sel (.cast R c) b),
        new_fresh ht hP hpath hds, by simp only [ADef.erase, stored_body_erase, he],
        noS_defs_esubst ds' ESub.openRoot hn, ?_⟩
      intro Ξ hΞ
      exact ⟨stored_body_backed (hb _ hΞ.lift), plain_ev_backed _ Ξ ⟨hRp, hcp⟩⟩
/-- **Elaboration of a definition list of the fragment.** -/
theorem felab_defs {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s}
    (d : FDefs G Δ r ds T) (J : PRel s) :
    ∀ {R : PEv s} {X : Ty s} {c : Co s}, PTy J G R X → R.path = r → CTy J G c X T →
      evPlain R → coPlain c →
      ∃ ds', DsTy J G r ds' T ∧ ds'.erase = ds ∧ defsNoS ds' ∧
        ∀ Ξ, Matches Δ Ξ → ds'.Backed Ξ := by
  match d with
  | .ty_defs_one d₁ =>
      intro R X c hR hr hc hRp hcp
      obtain ⟨d', hd', he, hn, hb⟩ := felab_def d₁ J hR hr hc hRp hcp
      exact ⟨.cons .nil d', .one hd', by simp only [ADefs.erase, he], ⟨trivial, hn⟩,
        fun Ξ hΞ => ⟨trivial, hb Ξ hΞ⟩⟩
  | .ty_defs_cons d₁ d₂ hne =>
      intro R X c hR hr hc hRp hcp
      obtain ⟨ds', hds, hes, hns, hsb⟩ :=
        felab_defs d₁ J hR hr (.seq hc .p1) hRp ⟨hcp, trivial⟩
      obtain ⟨d', hd', he, hn, hb⟩ := felab_def d₂ J hR hr (.seq hc .p2) hRp ⟨hcp, trivial⟩
      exact ⟨.cons ds' d', .cons hds hd' (by rw [hes, he]; exact hne),
        by simp only [ADefs.erase, hes, he], ⟨hns, hn⟩, fun Ξ hΞ => ⟨hsb Ξ hΞ, hb Ξ hΞ⟩⟩
end

end OpenedRecW

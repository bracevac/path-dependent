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
import Coercions.CoPDot.Core.Proof.OpenedRec.Elab
import Coercions.CoPDot.Core.SafetyContracts

/-! *Ported for GDOT-80-R2* from `OptProof/EmptyObj/Target.lean` of the frozen GDOT-80 package (sha256 `06979649315db5388fa135ade57a664ec2d015bb3b99a0cb98ee1d7154e7723d`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `EmptyObj.Target` to the candidate (GDOT-80)

**Generated** by a scratch script from `EmptyObj/Target.lean` (sha256 `2e6adae585f0b28ccfeeab044b0ce1c3f5a6ae340d761e3a11acbd7e41649d73`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace OptWP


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


mutual
/-- Elaboration of a term derivation. -/
theorem eelab {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} (d : STyw G Δ t T)
    (J : PRel s) : BAnnot J G Δ t T := by
  match d with
  | .ty_var h =>
      subst h
      exact ⟨.var _, .var, rfl, fun _ _ => trivial⟩
  | .ty_all_intro d₁ =>
      -- the body as it is annotated: a sealed literal stays a sealed literal
      obtain ⟨t', ht, he, hb⟩ := (eelab d₁ J.lift).tm
      exact Or.inl ⟨.lam _ t', _, .id, .lam ht, .id, by simp only [AVal.erase, he],
        fun Ξ hΞ => ⟨hb _ hΞ.lift, trivial⟩⟩
  | .ty_all_elim d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (eelab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (eelab d₂ J).path
      exact ⟨.app _ P _ Q, .app hP hp hQ hq, rfl, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_new_intro d₁ =>
      obtain ⟨ds', hds, he, hb⟩ :=
        eelab_defs d₁ J.lift (R := .var .here) (c := .id) .var rfl .id trivial trivial
      exact Or.inl ⟨.new _ ds', _, .id, .new hds, .id, by simp only [AVal.erase, he],
        fun Ξ hΞ => ⟨hb _ hΞ.lift, trivial⟩⟩
  | .ty_new_elim d₁ =>
      obtain ⟨P, hP, hp, hb⟩ := (eelab d₁ J).path
      exact ⟨.sel P _, .sel hP, by simp only [PEv.path, hp], hb⟩
  | .ty_rcd_intro d₁ =>
      obtain ⟨Q, hQ, hq, hb⟩ := (eelab d₁ J).path
      exact ⟨.fldI _ _ Q, .fldI hQ hq, rfl, hb⟩
  | .ty_let d₁ d₂ =>
      -- the initializer in its ordinary form: a sealed literal is under an identity cast
      obtain ⟨t', ht, het, hbd, htb⟩ := (eelab d₁ J).init
      obtain ⟨u', hu, heu, hub⟩ := (eelab d₂ J.lift).tm
      refine ⟨.lett t' u', .lett ht hu, by simp only [ATm.erase, het, heu], ?_⟩
      intro Ξ hΞ
      refine ⟨htb Ξ hΞ, ?_⟩
      -- the annotated initializer gives the variable no entry, whatever the source initializer is
      rw [hbd, consTab_empty]
      exact hub _ hΞ.lift
  | .ty_sngl d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (eelab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (eelab d₂ J).path
      exact ⟨.sngl P Q, .sngl hP hQ hq, hp, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_path_elim d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (eelab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (eelab d₂ J).path
      exact ⟨.selS P _ Q, .selS hP hQ hq, by simp only [PEv.path, hp],
        fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_rec_intro d₁ =>
      obtain ⟨P, hP, hp, hb⟩ := (eelab d₁ J).path
      subst hp
      exact ⟨.fold _ P, .fold hP, rfl, hb⟩
  | .ty_rec_elim d₁ =>
      obtain ⟨P, hP, hp, hb⟩ := (eelab d₁ J).path
      subst hp
      exact ⟨.unfold P, .unfold hP, rfl, hb⟩
  | .ty_and_intro d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (eelab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (eelab d₂ J).path
      exact ⟨.both P Q, .both hP hQ (hq.trans hp.symm), hp, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_sngl_refl d₁ =>
      -- **GDOT-80**: the evidence of the path, at its own singleton
      obtain ⟨P, hP, hp, hb⟩ := (eelab d₁ J).path
      subst hp
      exact ⟨.srefl P, .srefl hP, rfl, hb⟩
  | .ty_sub d₁ s₁ =>
      obtain ⟨c, hc, hcb⟩ := eelab_sub s₁ J
      exact (eelab d₁ J).sub hc hcb
  | .ty_claim (l := l) (A := A) (L := L) (U := U) h =>
      -- the use of a permission: a sealed claim at the anchor, backed by every table that matches
      exact ⟨.sld l A L U, .sld, rfl, fun Ξ hΞ => hΞ _ _ _ _ h⟩
  | .ty_let_tree (T := T) M dds dtree du =>
      -- the root literal, at its precise type; its definitions may use the claims of the tree
      obtain ⟨ds', hds, he, hdb⟩ :=
        eelab_defs dds J.lift (R := .var .here) (c := .id) .var rfl .id trivial trivial
      -- the metadata of the whole tree, from the source tree and its justification derivations,
      -- against the annotated definitions that are stored
      obtain ⟨M', hsh, hMty, hMok, hMb⟩ := tree_elab dtree J ds' he
      -- the continuation, with the claims of the tree under the bound variable
      obtain ⟨u', hu, heu, hub⟩ := (eelab du J.lift).tm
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
        eelab_defs dds J.lift (R := .var .here) (c := .id) .var rfl .id trivial trivial
      obtain ⟨M', hsh, hMty, hMok, hMb⟩ := tree_elab dtree J ds' he
      -- the certificate: the evidence of the third premise, a path derivation for the allocation
      -- variable at the precise type, with the claims of the tree.  It is chosen here, before
      -- any table
      obtain ⟨Q, hQ, hq, hQb⟩ := (eelab dp J.lift).path
      refine Or.inr ⟨T, ds', M', Q, .new hds, hMty, hQ, hq, by simp only [AVal.erase, he], ?_⟩
      intro Ξ hΞ
      -- one table for the definitions and the certificate: the table collected from the
      -- metadata, over the given one; it matches the claims of the source tree
      have hM : Matches (Δ.cons (claims M.flat)) (consTab Ξ (flatTab M'.flat)) := by
        rw [← hsh]
        exact matches_tree hΞ M'
      exact ⟨hdb _ hM, hMok, hMb Ξ hΞ, hQb _ hM⟩
/-- Elaboration of a subtyping derivation. -/
theorem eelab_sub {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} (d : SSubw G Δ S T)
    (J : PRel s) : ∃ c, CTy J G c S T ∧ ∀ Ξ, Matches Δ Ξ → c.Backed Ξ := by
  match d with
  | .subtyp_top => exact ⟨.top, .top, fun _ _ => trivial⟩
  | .subtyp_bot => exact ⟨.bot, .bot, fun _ _ => trivial⟩
  | .subtyp_refl => exact ⟨.id, .id, fun _ _ => trivial⟩
  | .subtyp_trans d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := eelab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := eelab_sub d₂ J
      exact ⟨.seq c₁ c₂, .seq h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ Ξ hΞ⟩⟩
  | .subtyp_and11 => exact ⟨.p1, .p1, fun _ _ => trivial⟩
  | .subtyp_mu_elim => exact ⟨.unmu, .unmu, fun _ _ => trivial⟩  -- **GDOT-80-R2**
  | .subtyp_and12 => exact ⟨.p2, .p2, fun _ _ => trivial⟩
  | .subtyp_and2 d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := eelab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := eelab_sub d₂ J
      exact ⟨.pair c₁ c₂, .pair h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ Ξ hΞ⟩⟩
  | .subtyp_fld d₁ =>
      obtain ⟨c₁, h₁, b₁⟩ := eelab_sub d₁ J
      exact ⟨.fld _ c₁, .fld h₁, b₁⟩
  | .subtyp_typ d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := eelab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := eelab_sub d₂ J
      exact ⟨.typ _ c₁ c₂, .typ h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ Ξ hΞ⟩⟩
  | .subtyp_sngl_pq dp dq r =>
      obtain ⟨P, hP, hp, hPb⟩ := (eelab dp J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (eelab dq J).path
      have h := CTy.rp (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨.rp P Q r.hole, h, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .subtyp_sngl_qp dp dq r =>
      obtain ⟨P, hP, hp, hPb⟩ := (eelab dp J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (eelab dq J).path
      have h := CTy.rq (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨.rq P Q r.hole, h, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .subtyp_sel2 d₁ =>
      obtain ⟨R, hR, hr, hb⟩ := (eelab d₁ J).path
      subst hr
      exact ⟨.dn R _, .dn hR, hb⟩
  | .subtyp_sel1 d₁ =>
      obtain ⟨R, hR, hr, hb⟩ := (eelab d₁ J).path
      subst hr
      exact ⟨.up R _, .up hR, hb⟩
  | .subtyp_all d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := eelab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := eelab_sub d₂ J.lift
      exact ⟨.all c₁ c₂, .all h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ _ hΞ.lift⟩⟩
  | .subtyp_mu d₁ =>
      -- GDOT-10: the body in avoiding mode at its self; one coercion, typed, backed, `NoSelf`
      obtain ⟨c, hc, av, k⟩ := nsub d₁ J.lift
      exact ⟨.mu c, .mu hc (av .here rfl), fun Ξ hΞ => k _ hΞ.lift⟩
  -- **GDOT-80**: the union rules and the singleton rule
  | .subtyp_or1 => exact ⟨.inl, .inl, fun _ _ => trivial⟩
  | .subtyp_or2 => exact ⟨.inr, .inr, fun _ _ => trivial⟩
  | .subtyp_or_elim d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := eelab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := eelab_sub d₂ J
      exact ⟨.case c₁ c₂, .case h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ Ξ hΞ⟩⟩
  | .subtyp_sngl_self d₁ =>
      obtain ⟨P, hP, hp, hb⟩ := (eelab d₁ J).path
      subst hp
      exact ⟨.sself P, .sself hP, hb⟩
/-- Elaboration of a definition, given plain evidence `R` for the index path and a plain coercion
from its type into the declaration being defined. -/
theorem eelab_def {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {dd : Def s} {D : Dec s}
    (d : SDefw G Δ r dd D) (J : PRel s) :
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
      obtain ⟨t', V, c₀, hv, hc₀, ht, hb⟩ := (eelab d₁ J).lam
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
  | .ty_def_open (b := b) (T := T) ht d₁ =>
      -- the interface: the opened premise is a derivation of the fragment; its annotation has
      -- no sealed literal term, which is what the reconstruction and its backing ask
      intro R X c hR hr hc hRp hcp
      have hP : PTy J G (.sel (.cast R c) b) (.mu T) := .sel (.cast hR hc)
      have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
      have hU := PTy.unfold hP
      rw [hpath] at hU
      obtain ⟨D', hD, he, hn, hb⟩ :=
        felab_defs d₁ J hU hpath .id (show evPlain (.unfold (.sel (.cast R c) b)) from ⟨hRp, hcp⟩)
          trivial
      exact ⟨_, (DTy.new_of_opened ht hR hr hc hD he).1, (DTy.new_of_opened ht hR hr hc hD he).2,
        fun Ξ hΞ => ⟨reskelSelf_backed _ D' hn (hb Ξ hΞ), plain_ev_backed _ Ξ ⟨hRp, hcp⟩⟩⟩
  | .ty_def_path d₁ =>
      intro R X c _ _ _ _ _
      obtain ⟨Q, hQ, hq, hb⟩ := (eelab d₁ J).path
      exact ⟨.path _ _ Q, .path hQ hq, rfl, hb⟩
  | .ty_def_new_fresh (b := b) (T := T) ht d₁ =>
      -- GDOT-9: the body under its fresh self, by the recursion, at the empty alias relation
      intro R X c hR hr hc hRp hcp
      have hP : PTy J G (.sel (.cast R c) b) (.mu T) := .sel (.cast hR hc)
      have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
      obtain ⟨ds', hds, he, hb⟩ :=
        eelab_defs d₁ (fun _ _ => False) (R := .var .here) (c := .id) .var rfl .id trivial trivial
      -- the stored body is that annotation with its self unfolded; no reconstruction
      refine ⟨.new b T (ds'.esubst ESub.openRoot) (.sel (.cast R c) b),
        new_fresh ht hP hpath hds, by simp only [ADef.erase, stored_body_erase, he], ?_⟩
      intro Ξ hΞ
      -- the body under the lifted table: outer claims kept, no entry for the nested self
      exact ⟨stored_body_backed (hb _ hΞ.lift), plain_ev_backed _ Ξ ⟨hRp, hcp⟩⟩
/-- Elaboration of a definition list. -/
theorem eelab_defs {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s}
    (d : SDefsw G Δ r ds T) (J : PRel s) :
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
      obtain ⟨d', hd, he, hb⟩ := eelab_def d₁ J hR hr hc hRp hcp
      exact ⟨.cons .nil d', .one hd, by simp only [ADefs.erase, he],
        fun Ξ hΞ => ⟨trivial, hb Ξ hΞ⟩⟩
  | .ty_defs_cons d₁ d₂ hn =>
      intro R X c hR hr hc hRp hcp
      obtain ⟨ds', hds, hes, hsb⟩ := eelab_defs d₁ J hR hr (.seq hc .p1) hRp ⟨hcp, trivial⟩
      obtain ⟨d', hd, he, hb⟩ := eelab_def d₂ J hR hr (.seq hc .p2) hRp ⟨hcp, trivial⟩
      exact ⟨.cons ds' d', .cons hds hd (by rw [hes, he]; exact hn),
        by simp only [ADefs.erase, hes, he], fun Ξ hΞ => ⟨hsb Ξ hΞ, hb Ξ hΞ⟩⟩
end

/-- **T-elab.** -/
theorem tElab : TElabW := fun d J => (eelab d J).tm


/-- **T-safe, 1**: a closed derivation gives an admissible term with the given erasure. -/
theorem tAdm : TAdmW := fun d => by
  obtain ⟨a, ha, he, hb⟩ := tElab d Eq
  exact ⟨a, ⟨ha, hb _ (Matches.empty _)⟩, he⟩


/-- **T-safe, 2**: safety of every configuration that the pinned reduction reaches. -/
theorem tSafety : TSafetyW := fun d _ hc => by
  obtain ⟨a, ha, he⟩ := tAdm d
  subst he
  exact admissible_erasure_safety ha hc


/-- **T-safe, 3**: one admissible annotation, fixed before the executions, lifts every one. -/
theorem tLift : TLiftW := fun d => by
  obtain ⟨a, ha, he⟩ := tAdm d
  subst he
  exact ⟨a, ha, rfl, fun hc => reach_annotated ha hc⟩


end OptWP

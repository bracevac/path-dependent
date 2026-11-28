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
import Coercions.CoPDot.Core.Proof.SealSource.Plain

/-! *Ported for GDOT-80-R2* from `OptProof/SealSource/Coverage.lean` of the frozen GDOT-80 package (sha256 `c74acc5819b2bbc47480dcf1e1233689644c24f5b042173801b8e2c90b1a869b`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `SealSource.Coverage` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/SealSource/Coverage.lean` (sha256 `3c3c592404cb01e7dfb8af7d627ba7122974227450a15b30be95029745b6b61a`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace SealSourceW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl Conf Reds NormForm PathSafe)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW (SealTab)

open CoPDotMachW

open CoPDotBridgeW

open SealStoreW


/-- The plain annotation of a term typing, by the form of the term. -/
def PAnnot {s : Sig} (J : PRel s) (G : Ctx s) : Tm s → Ty s → Prop
  | .path p, T => ∃ P, PTy J G P T ∧ P.path = p ∧ evPlain P
  | .val v, T => ∃ v' V c, VTy J G v' V ∧ CTy J G c V T ∧ v'.erase = v ∧ valPlain v' ∧ coPlain c
  | .app p q, T => ∃ t', TTy J G t' T ∧ t'.erase = .app p q ∧ tmPlain t'
  | .lett t u, T => ∃ t', TTy J G t' T ∧ t'.erase = .lett t u ∧ tmPlain t'


namespace PAnnot


theorem path {s : Sig} {J : PRel s} {G : Ctx s} {T : Ty s} {p : Path s}
    (h : PAnnot J G (.path p) T) : ∃ P, PTy J G P T ∧ P.path = p ∧ evPlain P := h


theorem val {s : Sig} {J : PRel s} {G : Ctx s} {T : Ty s} {v : Val s}
    (h : PAnnot J G (.val v) T) :
    ∃ v' V c, VTy J G v' V ∧ CTy J G c V T ∧ v'.erase = v ∧ valPlain v' ∧ coPlain c := h


/-- Every form gives a plain annotated term. -/
theorem tm {s : Sig} {J : PRel s} {G : Ctx s} {t : Tm s} {T : Ty s} (h : PAnnot J G t T) :
    ∃ t', TTy J G t' T ∧ t'.erase = t ∧ tmPlain t' := by
  cases t with
  | path p =>
      obtain ⟨P, hP, hp, hpl⟩ := h.path
      exact ⟨.path p P, .path hP hp, rfl, hpl⟩
  | val v =>
      obtain ⟨v', V, c, hv, hc, he, hvp, hcp⟩ := h.val
      exact ⟨.val v' c, .val hv hc, by simp only [ATm.erase, he], hvp, hcp⟩
  | app p q => exact h
  | lett t u => exact h


/-- Subsumption by a plain coercion. -/
theorem sub {s : Sig} {J : PRel s} {G : Ctx s} {t : Tm s} {T U : Ty s} {c : Co s}
    (h : PAnnot J G t T) (hc : CTy J G c T U) (hcp : coPlain c) : PAnnot J G t U := by
  cases t with
  | path p =>
      obtain ⟨P, hP, hp, hpl⟩ := h.path
      exact ⟨.cast P c, .cast hP hc, hp, hpl, hcp⟩
  | val v =>
      obtain ⟨v', V, c₀, hv, hc₀, he, hvp, hc₀p⟩ := h.val
      exact ⟨v', V, .seq c₀ c, hv, .seq hc₀ hc, he, hvp, hc₀p, hcp⟩
  | app p q =>
      obtain ⟨t', ht, he, hp⟩ := h.tm
      exact ⟨.cast t' c, .cast ht hc, he, hp, hcp⟩
  | lett t u =>
      obtain ⟨t', ht, he, hp⟩ := h.tm
      exact ⟨.cast t' c, .cast ht hc, he, hp, hcp⟩


end PAnnot


mutual
/-- Plain annotation of a term derivation. -/
theorem pannot {s : Sig} {G : Ctx s} {t : Tm s} {T : Ty s} (d : HasTy G t T) (J : PRel s) :
    PAnnot J G t T := by
  match d with
  | .ty_var h =>
      subst h
      exact ⟨.var _, .var, rfl, trivial⟩
  | .ty_all_intro d₁ =>
      obtain ⟨t', ht, he, hp⟩ := (pannot d₁ J.lift).tm
      exact ⟨.lam _ t', _, .id, .lam ht, .id, by simp only [AVal.erase, he], hp, trivial⟩
  | .ty_all_elim d₁ d₂ =>
      obtain ⟨P, hP, hp, hPp⟩ := (pannot d₁ J).path
      obtain ⟨Q, hQ, hq, hQp⟩ := (pannot d₂ J).path
      exact ⟨.app _ P _ Q, .app hP hp hQ hq, rfl, hPp, hQp⟩
  | .ty_new_intro d₁ =>
      obtain ⟨ds', hds, he, hp⟩ :=
        pannot_defs d₁ J.lift (R := .var .here) (c := .id) .var rfl .id trivial trivial
      exact ⟨.new _ ds', _, .id, .new hds, .id, by simp only [AVal.erase, he], hp, trivial⟩
  | .ty_new_elim d₁ =>
      obtain ⟨P, hP, hp, hPp⟩ := (pannot d₁ J).path
      exact ⟨.sel P _, .sel hP, by simp only [PEv.path, hp], hPp⟩
  | .ty_rcd_intro d₁ =>
      obtain ⟨Q, hQ, hq, hQp⟩ := (pannot d₁ J).path
      exact ⟨.fldI _ _ Q, .fldI hQ hq, rfl, hQp⟩
  | .ty_let d₁ d₂ =>
      obtain ⟨t', ht, het, htp⟩ := (pannot d₁ J).tm
      obtain ⟨u', hu, heu, hup⟩ := (pannot d₂ J.lift).tm
      exact ⟨.lett t' u', .lett ht hu, by simp only [ATm.erase, het, heu], htp, hup⟩
  | .ty_sngl d₁ d₂ =>
      obtain ⟨P, hP, hp, hPp⟩ := (pannot d₁ J).path
      obtain ⟨Q, hQ, hq, hQp⟩ := (pannot d₂ J).path
      exact ⟨.sngl P Q, .sngl hP hQ hq, hp, hPp, hQp⟩
  | .ty_path_elim d₁ d₂ =>
      obtain ⟨P, hP, hp, hPp⟩ := (pannot d₁ J).path
      obtain ⟨Q, hQ, hq, hQp⟩ := (pannot d₂ J).path
      exact ⟨.selS P _ Q, .selS hP hQ hq, by simp only [PEv.path, hp], hPp, hQp⟩
  | .ty_rec_intro d₁ =>
      obtain ⟨P, hP, hp, hPp⟩ := (pannot d₁ J).path
      subst hp
      exact ⟨.fold _ P, .fold hP, rfl, hPp⟩
  | .ty_rec_elim d₁ =>
      obtain ⟨P, hP, hp, hPp⟩ := (pannot d₁ J).path
      subst hp
      exact ⟨.unfold P, .unfold hP, rfl, hPp⟩
  | .ty_and_intro d₁ d₂ =>
      obtain ⟨P, hP, hp, hPp⟩ := (pannot d₁ J).path
      obtain ⟨Q, hQ, hq, hQp⟩ := (pannot d₂ J).path
      exact ⟨.both P Q, .both hP hQ (hq.trans hp.symm), hp, hPp, hQp⟩
  | .ty_sub d₁ s₁ =>
      obtain ⟨c, hc, hcp⟩ := pannot_sub s₁ J
      exact (pannot d₁ J).sub hc hcp
/-- Plain annotation of a subtyping derivation. -/
theorem pannot_sub {s : Sig} {G : Ctx s} {S T : Ty s} (d : Sub G S T) (J : PRel s) :
    ∃ c, CTy J G c S T ∧ coPlain c := by
  match d with
  | .subtyp_top => exact ⟨.top, .top, trivial⟩
  | .subtyp_bot => exact ⟨.bot, .bot, trivial⟩
  | .subtyp_refl => exact ⟨.id, .id, trivial⟩
  | .subtyp_trans d₁ d₂ =>
      obtain ⟨c₁, h₁, p₁⟩ := pannot_sub d₁ J
      obtain ⟨c₂, h₂, p₂⟩ := pannot_sub d₂ J
      exact ⟨.seq c₁ c₂, .seq h₁ h₂, p₁, p₂⟩
  | .subtyp_and11 => exact ⟨.p1, .p1, trivial⟩
  | .subtyp_and12 => exact ⟨.p2, .p2, trivial⟩
  | .subtyp_and2 d₁ d₂ =>
      obtain ⟨c₁, h₁, p₁⟩ := pannot_sub d₁ J
      obtain ⟨c₂, h₂, p₂⟩ := pannot_sub d₂ J
      exact ⟨.pair c₁ c₂, .pair h₁ h₂, p₁, p₂⟩
  | .subtyp_fld d₁ =>
      obtain ⟨c₁, h₁, p₁⟩ := pannot_sub d₁ J
      exact ⟨.fld _ c₁, .fld h₁, p₁⟩
  | .subtyp_typ d₁ d₂ =>
      obtain ⟨c₁, h₁, p₁⟩ := pannot_sub d₁ J
      obtain ⟨c₂, h₂, p₂⟩ := pannot_sub d₂ J
      exact ⟨.typ _ c₁ c₂, .typ h₁ h₂, p₁, p₂⟩
  | .subtyp_sngl_pq dp dq r =>
      obtain ⟨P, hP, hp, hPp⟩ := (pannot dp J).path
      obtain ⟨Q, hQ, hq, hQp⟩ := (pannot dq J).path
      have h := CTy.rp (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨_, h, hPp, hQp⟩
  | .subtyp_sngl_qp dp dq r =>
      obtain ⟨P, hP, hp, hPp⟩ := (pannot dp J).path
      obtain ⟨Q, hQ, hq, hQp⟩ := (pannot dq J).path
      have h := CTy.rq (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨_, h, hPp, hQp⟩
  | .subtyp_sel2 d₁ =>
      obtain ⟨R, hR, hr, hRp⟩ := (pannot d₁ J).path
      subst hr
      exact ⟨.dn R _, .dn hR, hRp⟩
  | .subtyp_sel1 d₁ =>
      obtain ⟨R, hR, hr, hRp⟩ := (pannot d₁ J).path
      subst hr
      exact ⟨.up R _, .up hR, hRp⟩
  | .subtyp_all d₁ d₂ =>
      obtain ⟨c₁, h₁, p₁⟩ := pannot_sub d₁ J
      obtain ⟨c₂, h₂, p₂⟩ := pannot_sub d₂ J.lift
      exact ⟨.all c₁ c₂, .all h₁ h₂, p₁, p₂⟩
/-- Plain annotation of a definition, given **plain** evidence `R` for the index path and a
**plain** coercion from its type into the declaration being defined. -/
theorem pannot_def {s : Sig} {G : Ctx s} {r : Path s} {dd : Def s} {D : Dec s}
    (d : DefTy G r dd D) (J : PRel s) :
    ∀ {R : PEv s} {X : Ty s} {c : Co s}, PTy J G R X → R.path = r → CTy J G c X (.rcd D) →
      evPlain R → coPlain c →
      ∃ d', DTy J G r d' D ∧ d'.erase = dd ∧ defPlain d' := by
  match d with
  | .ty_def_typ =>
      intro R X c _ _ _ _ _
      exact ⟨.typ _ _, .typ, rfl, trivial⟩
  | .ty_def_all d₁ =>
      intro R X c _ _ _ _ _
      obtain ⟨v', V, c₀, hv, hc₀, he, hvp, hc₀p⟩ := (pannot d₁ J).val
      cases v' with
      | new T ds => simp [AVal.erase] at he
      | lam S t' =>
          simp [AVal.erase] at he
          obtain ⟨hS, ht⟩ := he
          subst hS
          cases hv with
          | lam hbody =>
              exact ⟨.lam _ S t' c₀, .lam (.lam hbody) hc₀, by simp only [ADef.erase, ht],
                hvp, hc₀p⟩
  | .ty_def_new (b := b) ht d₁ =>
      intro R X c hR hr hc hRp hcp
      have hP : PTy J G (.sel (.cast R c) b) (.mu _) := .sel (.cast hR hc)
      have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
      have hU := PTy.unfold hP
      rw [hpath] at hU
      -- the opened body, at plain evidence
      obtain ⟨D', hD, he, hDp⟩ :=
        pannot_defs d₁ J hU hpath .id (show evPlain (.unfold (.sel (.cast R c) b)) from ⟨hRp, hcp⟩)
          trivial
      -- the stored body is the nested reconstruction, which keeps the predicate
      exact ⟨_, (DTy.new_of_opened ht hR hr hc hD he).1, (DTy.new_of_opened ht hR hr hc hD he).2,
        plain_defs_reskel D' Rename.succ _ hDp, hRp, hcp⟩
  | .ty_def_path d₁ =>
      intro R X c _ _ _ _ _
      obtain ⟨Q, hQ, hq, hQp⟩ := (pannot d₁ J).path
      exact ⟨.path _ _ Q, .path hQ hq, rfl, hQp⟩
/-- Plain annotation of a definition list. -/
theorem pannot_defs {s : Sig} {G : Ctx s} {r : Path s} {ds : Defs s} {T : Ty s}
    (d : DefsTy G r ds T) (J : PRel s) :
    ∀ {R : PEv s} {X : Ty s} {c : Co s}, PTy J G R X → R.path = r → CTy J G c X T →
      evPlain R → coPlain c →
      ∃ ds', DsTy J G r ds' T ∧ ds'.erase = ds ∧ defsPlain ds' := by
  match d with
  | .ty_defs_one d₁ =>
      intro R X c hR hr hc hRp hcp
      obtain ⟨d', hd, he, hp⟩ := pannot_def d₁ J hR hr hc hRp hcp
      exact ⟨.cons .nil d', .one hd, by simp only [ADefs.erase, he], trivial, hp⟩
  | .ty_defs_cons d₁ d₂ hn =>
      intro R X c hR hr hc hRp hcp
      obtain ⟨ds', hds, hes, hsp⟩ := pannot_defs d₁ J hR hr (.seq hc .p1) hRp ⟨hcp, trivial⟩
      obtain ⟨d', hd, he, hp⟩ := pannot_def d₂ J hR hr (.seq hc .p2) hRp ⟨hcp, trivial⟩
      exact ⟨.cons ds' d', .cons hds hd (by rw [hes, he]; exact hn),
        by simp only [ADefs.erase, hes, he], hsp, hp⟩
end

end SealSourceW

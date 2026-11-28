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

/-! *Ported for GDOT-80-R2* from `OptProof/OpenedFragment/Elab.lean` of the frozen GDOT-80 package (sha256 `94c1ecd371fea4eaacb4df769583a2d91187d361b7f4edb595bb2df5452947db`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `OpenedFragment.Elab` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/OpenedFragment/Elab.lean` (sha256 `c178c99fd58a8e7c06a968fabf782e7531a543fc5b7a6bbfa79a9b3f9fa9e5d7`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace OpenedFragmentW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW (SealTab MemSeal)

open CoPDotStoreW (ESub.openRoot)

open SealPathsW (consTab)

open SealStoreW

open SealSourceW

open OpenedPilotW


mutual
/-- **A substitution keeps the absence of sealed literal terms.** -/
theorem noS_tm_esubst : ∀ {s₁ s₂ : Sig} (t : ATm s₁) (θ : ESub s₁ s₂),
    tmNoS t → tmNoS (t.esubst θ)
  | _, _, .path _ _, _, _ => trivial
  | _, _, .val v _, θ, h => noS_val_esubst v θ h
  | _, _, .app _ _ _ _, _, _ => trivial
  | _, _, .lett t u, θ, h => ⟨noS_tm_esubst t θ h.1, noS_tm_esubst u θ.lift h.2⟩
  | _, _, .cast t _, θ, h => noS_tm_esubst t θ h
  | _, _, .valS _ _ _ _, _, h => h.elim
theorem noS_val_esubst : ∀ {s₁ s₂ : Sig} (v : AVal s₁) (θ : ESub s₁ s₂),
    valNoS v → valNoS (v.esubst θ)
  | _, _, .new _ ds, θ, h => noS_defs_esubst ds θ.lift h
  | _, _, .lam _ t, θ, h => noS_tm_esubst t θ.lift h
theorem noS_def_esubst : ∀ {s₁ s₂ : Sig} (d : ADef s₁) (θ : ESub s₁ s₂),
    defNoS d → defNoS (d.esubst θ)
  | _, _, .typ _ _, _, _ => trivial
  | _, _, .path _ _ _, _, _ => trivial
  | _, _, .lam _ _ t _, θ, h => noS_tm_esubst t θ.lift h
  | _, _, .new _ _ ds _, θ, h => noS_defs_esubst ds θ.lift h
theorem noS_defs_esubst : ∀ {s₁ s₂ : Sig} (ds : ADefs s₁) (θ : ESub s₁ s₂),
    defsNoS ds → defsNoS (ds.esubst θ)
  | _, _, .nil, _, _ => trivial
  | _, _, .cons ds d, θ, h => ⟨noS_defs_esubst ds θ h.1, noS_def_esubst d θ h.2⟩
end

/-- **The annotation of a term typing in the fragment**, by the form of the term.  A value has
the ordinary form only, with the annotated value itself; every term-level witness has no sealed
literal term. -/
def NAnnot {s : Sig} (J : PRel s) (G : Ctx s) (Δ : SCl s) : Tm s → Ty s → Prop
  | .path p, T => ∃ P, PTy J G P T ∧ P.path = p ∧ ∀ Ξ, Matches Δ Ξ → P.Backed Ξ
  | .val v, T =>
      ∃ v' V c, VTy J G v' V ∧ CTy J G c V T ∧ v'.erase = v ∧ valNoS v' ∧
        ∀ Ξ, Matches Δ Ξ → v'.Backed Ξ ∧ c.Backed Ξ
  | .app p q, T =>
      ∃ t', TTy J G t' T ∧ t'.erase = .app p q ∧ tmNoS t' ∧ ∀ Ξ, Matches Δ Ξ → t'.Backed Ξ
  | .lett t u, T =>
      ∃ t', TTy J G t' T ∧ t'.erase = .lett t u ∧ tmNoS t' ∧ ∀ Ξ, Matches Δ Ξ → t'.Backed Ξ


namespace NAnnot


theorem path {s : Sig} {J : PRel s} {G : Ctx s} {Δ : SCl s} {T : Ty s} {p : Path s}
    (h : NAnnot J G Δ (.path p) T) :
    ∃ P, PTy J G P T ∧ P.path = p ∧ ∀ Ξ, Matches Δ Ξ → P.Backed Ξ := h


theorem val {s : Sig} {J : PRel s} {G : Ctx s} {Δ : SCl s} {T : Ty s} {v : Val s}
    (h : NAnnot J G Δ (.val v) T) :
    ∃ v' V c, VTy J G v' V ∧ CTy J G c V T ∧ v'.erase = v ∧ valNoS v' ∧
      ∀ Ξ, Matches Δ Ξ → v'.Backed Ξ ∧ c.Backed Ξ := h


/-- **The annotated function** of a source function: its typed body, with no sealed literal
term. -/
theorem lam {s : Sig} {J : PRel s} {G : Ctx s} {Δ : SCl s} {T S : Ty s} {t : Tm (s,x)}
    (h : NAnnot J G Δ (.val (.lam S t)) T) :
    ∃ t' V c, VTy J G (.lam S t') V ∧ CTy J G c V T ∧ t'.erase = t ∧ tmNoS t' ∧
      ∀ Ξ, Matches Δ Ξ → (AVal.lam S t').Backed Ξ ∧ c.Backed Ξ := by
  obtain ⟨v', V, c, hv, hc, he, hn, hb⟩ := h.val
  cases v' with
  | new T₁ ds => simp [AVal.erase] at he
  | lam S' t' =>
      simp [AVal.erase] at he
      obtain ⟨hS, ht⟩ := he
      subst hS
      exact ⟨t', V, c, hv, hc, ht, hn, hb⟩


/-- **The annotated term**, in every form: typed, with exact erasure, with no sealed literal
term, backed by every matching table. -/
theorem tm {s : Sig} {J : PRel s} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s}
    (h : NAnnot J G Δ t T) :
    ∃ t', TTy J G t' T ∧ t'.erase = t ∧ tmNoS t' ∧ ∀ Ξ, Matches Δ Ξ → t'.Backed Ξ := by
  cases t with
  | path p =>
      obtain ⟨P, hP, hp, hb⟩ := h.path
      exact ⟨.path p P, .path hP hp, rfl, trivial, hb⟩
  | val v =>
      obtain ⟨v', V, c, hv, hc, he, hn, hb⟩ := h.val
      exact ⟨.val v' c, .val hv hc, by simp only [ATm.erase, he], hn, hb⟩
  | app p q => exact h
  | lett t u => exact h


/-- **The annotation of an initializer**: the annotated term itself.  It has no sealed literal
term, so it gives the variable of its `let` no entry; no wrapper is added. -/
theorem init {s : Sig} {J : PRel s} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s}
    (h : NAnnot J G Δ t T) :
    ∃ t', TTy J G t' T ∧ t'.erase = t ∧ tmNoS t' ∧ (bound t' = fun _ _ => none) ∧
      ∀ Ξ, Matches Δ Ξ → t'.Backed Ξ := by
  obtain ⟨t', ht, he, hn, hb⟩ := h.tm
  exact ⟨t', ht, he, hn, noS_bound t' hn, hb⟩


/-- **Subsumption** by a coercion backed by every matching table. -/
theorem sub {s : Sig} {J : PRel s} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T U : Ty s} {c : Co s}
    (h : NAnnot J G Δ t T) (hc : CTy J G c T U) (hcb : ∀ Ξ, Matches Δ Ξ → c.Backed Ξ) :
    NAnnot J G Δ t U := by
  cases t with
  | path p =>
      obtain ⟨P, hP, hp, hb⟩ := h.path
      exact ⟨.cast P c, .cast hP hc, hp, fun Ξ hΞ => ⟨hb Ξ hΞ, hcb Ξ hΞ⟩⟩
  | val v =>
      obtain ⟨v', V, c₀, hv, hc₀, he, hn, hb⟩ := h.val
      exact ⟨v', V, .seq c₀ c, hv, .seq hc₀ hc, he, hn,
        fun Ξ hΞ => ⟨(hb Ξ hΞ).1, (hb Ξ hΞ).2, hcb Ξ hΞ⟩⟩
  | app p q =>
      obtain ⟨t', ht, he, hn, hb⟩ := h.tm
      exact ⟨.cast t' c, .cast ht hc, he, hn, fun Ξ hΞ => ⟨hb Ξ hΞ, hcb Ξ hΞ⟩⟩
  | lett t u =>
      obtain ⟨t', ht, he, hn, hb⟩ := h.tm
      exact ⟨.cast t' c, .cast ht hc, he, hn, fun Ξ hΞ => ⟨hb Ξ hΞ, hcb Ξ hΞ⟩⟩


end NAnnot


end OpenedFragmentW

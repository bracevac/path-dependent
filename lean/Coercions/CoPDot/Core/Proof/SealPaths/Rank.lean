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

/-! *Ported for GDOT-80-R2* from `OptProof/SealPaths/Rank.lean` of the frozen GDOT-80 package (sha256 `700544158449baf35e6d7c2b025bce113f101ffed7ecd4f65dcf6644f75e9cfc`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `SealPaths.Rank` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/SealPaths/Rank.lean` (sha256 `670d069c05bb26e7eec0d82db676be9f101bb6a33374019d37856dbb0478b984`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace SealPathsW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW (PEv Co PTy CTy ESub)

open CoPDotEvalW


/-- Weakening keeps the level of the root of a path. -/
theorem lvl_root_weaken (p : Path s) :
    lvl (p.rename (Rename.succ (k := .var))).root = lvl p.root := by
  rw [CoPDotEvalW.Path.root_rename]
  rfl


mutual
theorem evBelow_rename_succ {n : Nat} : ∀ {s : Sig} (P : PEv s), evBelow n P →
    evBelow n (P.rename (Rename.succ (k := .var)))
  | _, .var _, _ => trivial
  | _, .sel P _, h => evBelow_rename_succ P h
  | _, .fldI _ _ Q, h => evBelow_rename_succ Q h
  | _, .sngl P Q, h => ⟨evBelow_rename_succ P h.1, evBelow_rename_succ Q h.2⟩
  | _, .selS P _ Q, h => ⟨evBelow_rename_succ P h.1, evBelow_rename_succ Q h.2⟩
  | _, .fold _ P, h => evBelow_rename_succ P h
  | _, .unfold P, h => evBelow_rename_succ P h
  | _, .srefl P, h => evBelow_rename_succ P h
  | _, .both P Q, h => ⟨evBelow_rename_succ P h.1, evBelow_rename_succ Q h.2⟩
  | _, .cast P c, h => ⟨evBelow_rename_succ P h.1, coBelow_rename_succ c h.2⟩
  | _, .sld p _ _ _, h => by
      show lvl (p.rename Rename.succ).root < n
      rw [lvl_root_weaken]
      exact h
theorem coBelow_rename_succ {n : Nat} : ∀ {s : Sig} (c : Co s), coBelow n c →
    coBelow n (c.rename (Rename.succ (k := .var)))
  | _, .id, _ => trivial
  | _, .top, _ => trivial
  | _, .bot, _ => trivial
  | _, .seq c d, h => ⟨coBelow_rename_succ c h.1, coBelow_rename_succ d h.2⟩
  | _, .case c d, h => ⟨coBelow_rename_succ c h.1, coBelow_rename_succ d h.2⟩
  | _, .p1, _ => trivial
  | _, .unmu, _ => trivial  -- **GDOT-80-R2**
  | _, .inl, _ => trivial
  | _, .p2, _ => trivial
  | _, .inr, _ => trivial
  | _, .pair c d, h => ⟨coBelow_rename_succ c h.1, coBelow_rename_succ d h.2⟩
  | _, .fld _ c, h => coBelow_rename_succ c h
  | _, .typ _ c d, h => ⟨coBelow_rename_succ c h.1, coBelow_rename_succ d h.2⟩
  | _, .all _ _, h => h.elim
  | _, .dn R _, h => evBelow_rename_succ R h
  | _, .sself R, h => evBelow_rename_succ R h
  | _, .up R _, h => by
      refine ⟨?_, evBelow_rename_succ R h.2⟩
      show lvl (R.rename Rename.succ).path.root < n
      rw [PEv.path_rename, lvl_root_weaken]
      exact h.1
  | _, .rp P Q _, h => ⟨evBelow_rename_succ P h.1, evBelow_rename_succ Q h.2⟩
  | _, .rq P Q _, h => ⟨evBelow_rename_succ P h.1, evBelow_rename_succ Q h.2⟩
  | _, .mu _, h => h.elim
  | _, .dnS _ _ _, _ => trivial
end

mutual
/-- **The rank under substitution.**  The images are evidence below `n`, and the path part of the
substitution keeps the level of every root. -/
theorem evBelow_esubst {n : Nat} : ∀ {s₁ s₂ : Sig} (P : PEv s₁) (θ : ESub s₁ s₂),
    (∀ y, evBelow n (θ.var y)) → (∀ p : Path s₁, lvl (p.subst θ.paths).root = lvl p.root) →
      evBelow n P → evBelow n (P.esubst θ)
  | _, _, .var y, _, hi, _, _ => hi y
  | _, _, .sel P _, θ, hi, hp, h => evBelow_esubst P θ hi hp h
  | _, _, .fldI _ _ Q, θ, hi, hp, h => evBelow_esubst Q θ hi hp h
  | _, _, .sngl P Q, θ, hi, hp, h => ⟨evBelow_esubst P θ hi hp h.1, evBelow_esubst Q θ hi hp h.2⟩
  | _, _, .selS P _ Q, θ, hi, hp, h => ⟨evBelow_esubst P θ hi hp h.1, evBelow_esubst Q θ hi hp h.2⟩
  | _, _, .fold _ P, θ, hi, hp, h => evBelow_esubst P θ hi hp h
  | _, _, .unfold P, θ, hi, hp, h => evBelow_esubst P θ hi hp h
  | _, _, .srefl P, θ, hi, hp, h => evBelow_esubst P θ hi hp h
  | _, _, .both P Q, θ, hi, hp, h => ⟨evBelow_esubst P θ hi hp h.1, evBelow_esubst Q θ hi hp h.2⟩
  | _, _, .cast P c, θ, hi, hp, h => ⟨evBelow_esubst P θ hi hp h.1, coBelow_esubst c θ hi hp h.2⟩
  | _, _, .sld p _ _ _, θ, _, hp, h => by
      show lvl (p.subst θ.paths).root < n
      rw [hp]
      exact h
theorem coBelow_esubst {n : Nat} : ∀ {s₁ s₂ : Sig} (c : Co s₁) (θ : ESub s₁ s₂),
    (∀ y, evBelow n (θ.var y)) → (∀ p : Path s₁, lvl (p.subst θ.paths).root = lvl p.root) →
      coBelow n c → coBelow n (c.esubst θ)
  | _, _, .id, _, _, _, _ => trivial
  | _, _, .top, _, _, _, _ => trivial
  | _, _, .bot, _, _, _, _ => trivial
  | _, _, .seq c d, θ, hi, hp, h => ⟨coBelow_esubst c θ hi hp h.1, coBelow_esubst d θ hi hp h.2⟩
  | _, _, .case c d, θ, hi, hp, h => ⟨coBelow_esubst c θ hi hp h.1, coBelow_esubst d θ hi hp h.2⟩
  | _, _, .p1, _, _, _, _ => trivial
  | _, _, .unmu, _, _, _, _ => trivial  -- **GDOT-80-R2**
  | _, _, .inl, _, _, _, _ => trivial
  | _, _, .p2, _, _, _, _ => trivial
  | _, _, .inr, _, _, _, _ => trivial
  | _, _, .pair c d, θ, hi, hp, h => ⟨coBelow_esubst c θ hi hp h.1, coBelow_esubst d θ hi hp h.2⟩
  | _, _, .fld _ c, θ, hi, hp, h => coBelow_esubst c θ hi hp h
  | _, _, .typ _ c d, θ, hi, hp, h => ⟨coBelow_esubst c θ hi hp h.1, coBelow_esubst d θ hi hp h.2⟩
  | _, _, .all _ _, _, _, _, h => h.elim
  | _, _, .dn R _, θ, hi, hp, h => evBelow_esubst R θ hi hp h
  | _, _, .sself R, θ, hi, hp, h => evBelow_esubst R θ hi hp h
  | _, _, .up R _, θ, hi, hp, h => by
      refine ⟨?_, evBelow_esubst R θ hi hp h.2⟩
      show lvl (R.esubst θ).path.root < n
      rw [PEv.path_esubst, hp]
      exact h.1
  | _, _, .rp P Q _, θ, hi, hp, h => ⟨evBelow_esubst P θ hi hp h.1, evBelow_esubst Q θ hi hp h.2⟩
  | _, _, .rq P Q _, θ, hi, hp, h => ⟨evBelow_esubst P θ hi hp h.1, evBelow_esubst Q θ hi hp h.2⟩
  | _, _, .mu _, _, _, _, h => h.elim
  | _, _, .dnS _ _ _, _, _, _, _ => trivial
end

mutual
/-- The charge of evidence below `n` reads the potential below `n` only. -/
theorem evCh_congr {φ ψ : Nat → Nat} {n : Nat} (h : ∀ k, k < n → φ k = ψ k) :
    ∀ {s : Sig} (P : PEv s), evBelow n P → evCh φ P = evCh ψ P
  | _, .var _, _ => rfl
  | _, .sel P _, hb => by simp only [evCh, evCh_congr h P hb]
  | _, .fldI _ _ Q, hb => by simp only [evCh, evCh_congr h Q hb]
  | _, .sngl P Q, hb => by simp only [evCh, evCh_congr h P hb.1, evCh_congr h Q hb.2]
  | _, .selS P _ Q, hb => by simp only [evCh, evCh_congr h P hb.1, evCh_congr h Q hb.2]
  | _, .fold _ P, hb => by simp only [evCh, evCh_congr h P hb]
  | _, .unfold P, hb => by simp only [evCh, evCh_congr h P hb]
  | _, .srefl P, hb => by simp only [evCh, evCh_congr h P hb]
  | _, .both P Q, hb => by simp only [evCh, evCh_congr h P hb.1, evCh_congr h Q hb.2]
  | _, .cast P c, hb => by simp only [evCh, evCh_congr h P hb.1, coCh_congr h c hb.2]
  | _, .sld _ _ _ _, hb => by simp only [evCh, h _ hb]
theorem coCh_congr {φ ψ : Nat → Nat} {n : Nat} (h : ∀ k, k < n → φ k = ψ k) :
    ∀ {s : Sig} (c : Co s), coBelow n c → coCh φ c = coCh ψ c
  | _, .id, _ => rfl
  | _, .top, _ => rfl
  | _, .bot, _ => rfl
  | _, .seq c d, hb => by simp only [coCh, coCh_congr h c hb.1, coCh_congr h d hb.2]
  | _, .case c d, hb => by simp only [coCh, coCh_congr h c hb.1, coCh_congr h d hb.2]
  | _, .p1, _ => rfl
  | _, .unmu, _ => rfl  -- **GDOT-80-R2**
  | _, .inl, _ => rfl
  | _, .p2, _ => rfl
  | _, .inr, _ => rfl
  | _, .pair c d, hb => by simp only [coCh, coCh_congr h c hb.1, coCh_congr h d hb.2]
  | _, .fld _ c, hb => by simp only [coCh, coCh_congr h c hb]
  | _, .typ _ c d, hb => by simp only [coCh, coCh_congr h c hb.1, coCh_congr h d hb.2]
  | _, .all _ _, hb => hb.elim
  | _, .dn R _, hb => by simp only [coCh, evCh_congr h R hb]
  | _, .sself R, hb => by simp only [coCh, evCh_congr h R hb]
  | _, .up R _, hb => by simp only [coCh, evCh_congr h R hb.2, h _ hb.1]
  | _, .rp P _ _, hb => by simp only [coCh, evCh_congr h P hb.1]
  | _, .rq P _ _, hb => by simp only [coCh, evCh_congr h P hb.1]
  | _, .mu _, hb => hb.elim
  | _, .dnS _ _ _, _ => rfl
end

mutual
/-- Weakening keeps the charge of ranked evidence. -/
theorem evCh_rename_succ {φ : Nat → Nat} {n : Nat} : ∀ {s : Sig} (P : PEv s), evBelow n P →
    evCh φ (P.rename (Rename.succ (k := .var))) = evCh φ P
  | _, .var _, _ => rfl
  | _, .sel P _, hb => by simp only [PEv.rename, evCh, evCh_rename_succ P hb]
  | _, .fldI _ _ Q, hb => by simp only [PEv.rename, evCh, evCh_rename_succ Q hb]
  | _, .sngl P Q, hb => by
      simp only [PEv.rename, evCh, evCh_rename_succ P hb.1, evCh_rename_succ Q hb.2]
  | _, .selS P _ Q, hb => by
      simp only [PEv.rename, evCh, evCh_rename_succ P hb.1, evCh_rename_succ Q hb.2]
  | _, .fold _ P, hb => by simp only [PEv.rename, evCh, evCh_rename_succ P hb]
  | _, .unfold P, hb => by simp only [PEv.rename, evCh, evCh_rename_succ P hb]
  | _, .srefl P, hb => by simp only [PEv.rename, evCh, evCh_rename_succ P hb]
  | _, .both P Q, hb => by
      simp only [PEv.rename, evCh, evCh_rename_succ P hb.1, evCh_rename_succ Q hb.2]
  | _, .cast P c, hb => by
      simp only [PEv.rename, evCh, evCh_rename_succ P hb.1, coCh_rename_succ c hb.2]
  | _, .sld p _ _ _, _ => by simp only [PEv.rename, evCh, lvl_root_weaken]
theorem coCh_rename_succ {φ : Nat → Nat} {n : Nat} : ∀ {s : Sig} (c : Co s), coBelow n c →
    coCh φ (c.rename (Rename.succ (k := .var))) = coCh φ c
  | _, .id, _ => rfl
  | _, .top, _ => rfl
  | _, .bot, _ => rfl
  | _, .seq c d, hb => by
      simp only [Co.rename, coCh, coCh_rename_succ c hb.1, coCh_rename_succ d hb.2]
  | _, .case c d, hb => by
      simp only [Co.rename, coCh, coCh_rename_succ c hb.1, coCh_rename_succ d hb.2]
  | _, .p1, _ => rfl
  | _, .unmu, _ => rfl  -- **GDOT-80-R2**
  | _, .inl, _ => rfl
  | _, .p2, _ => rfl
  | _, .inr, _ => rfl
  | _, .pair c d, hb => by
      simp only [Co.rename, coCh, coCh_rename_succ c hb.1, coCh_rename_succ d hb.2]
  | _, .fld _ c, hb => by simp only [Co.rename, coCh, coCh_rename_succ c hb]
  | _, .typ _ c d, hb => by
      simp only [Co.rename, coCh, coCh_rename_succ c hb.1, coCh_rename_succ d hb.2]
  | _, .all _ _, hb => hb.elim
  | _, .dn R _, hb => by simp only [Co.rename, coCh, evCh_rename_succ R hb]
  | _, .sself R, hb => by simp only [Co.rename, coCh, evCh_rename_succ R hb]
  | _, .up R _, hb => by
      simp only [Co.rename, coCh, evCh_rename_succ R hb.2, PEv.path_rename, lvl_root_weaken]
  | _, .rp P _ _, hb => by simp only [Co.rename, coCh, evCh_rename_succ P hb.1]
  | _, .rq P _ _, hb => by simp only [Co.rename, coCh, evCh_rename_succ P hb.1]
  | _, .mu _, hb => hb.elim
  | _, .dnS _ _ _, _ => rfl
end

mutual
/-- **The rank under substitution, by occurrence.**  The image of a variable is asked to be below
`m` only where the variable occurs as evidence. -/
theorem evBelow_esubst_occ {n m : Nat} : ∀ {s₁ s₂ : Sig} (P : PEv s₁) (θ : ESub s₁ s₂),
    (∀ y, P.Avoids y ∨ evBelow m (θ.var y)) →
    (∀ p : Path s₁, lvl p.root < n → lvl (p.subst θ.paths).root < m) →
      evBelow n P → evBelow m (P.esubst θ)
  | _, _, .var y, _, hi, _, _ => (hi y).elim (fun h => (h rfl).elim) id
  | _, _, .sel P _, θ, hi, hp, h => evBelow_esubst_occ P θ hi hp h
  | _, _, .fldI _ _ Q, θ, hi, hp, h => evBelow_esubst_occ Q θ hi hp h
  | _, _, .sngl P Q, θ, hi, hp, h =>
      ⟨evBelow_esubst_occ P θ (fun y => (hi y).imp_left (·.1)) hp h.1,
        evBelow_esubst_occ Q θ (fun y => (hi y).imp_left (·.2)) hp h.2⟩
  | _, _, .selS P _ Q, θ, hi, hp, h =>
      ⟨evBelow_esubst_occ P θ (fun y => (hi y).imp_left (·.1)) hp h.1,
        evBelow_esubst_occ Q θ (fun y => (hi y).imp_left (·.2)) hp h.2⟩
  | _, _, .fold _ P, θ, hi, hp, h => evBelow_esubst_occ P θ hi hp h
  | _, _, .unfold P, θ, hi, hp, h => evBelow_esubst_occ P θ hi hp h
  | _, _, .srefl P, θ, hi, hp, h => evBelow_esubst_occ P θ hi hp h
  | _, _, .both P Q, θ, hi, hp, h =>
      ⟨evBelow_esubst_occ P θ (fun y => (hi y).imp_left (·.1)) hp h.1,
        evBelow_esubst_occ Q θ (fun y => (hi y).imp_left (·.2)) hp h.2⟩
  | _, _, .cast P c, θ, hi, hp, h =>
      ⟨evBelow_esubst_occ P θ (fun y => (hi y).imp_left (·.1)) hp h.1,
        coBelow_esubst_occ c θ (fun y => (hi y).imp_left (·.2)) hp h.2⟩
  | _, _, .sld p _ _ _, θ, _, hp, h => by
      show lvl (p.subst θ.paths).root < m
      exact hp p h
theorem coBelow_esubst_occ {n m : Nat} : ∀ {s₁ s₂ : Sig} (c : Co s₁) (θ : ESub s₁ s₂),
    (∀ y, c.Avoids y ∨ evBelow m (θ.var y)) →
    (∀ p : Path s₁, lvl p.root < n → lvl (p.subst θ.paths).root < m) →
      coBelow n c → coBelow m (c.esubst θ)
  | _, _, .id, _, _, _, _ => trivial
  | _, _, .top, _, _, _, _ => trivial
  | _, _, .bot, _, _, _, _ => trivial
  | _, _, .seq c d, θ, hi, hp, h =>
      ⟨coBelow_esubst_occ c θ (fun y => (hi y).imp_left (·.1)) hp h.1,
        coBelow_esubst_occ d θ (fun y => (hi y).imp_left (·.2)) hp h.2⟩
  | _, _, .case c d, θ, hi, hp, h =>
      ⟨coBelow_esubst_occ c θ (fun y => (hi y).imp_left (·.1)) hp h.1,
        coBelow_esubst_occ d θ (fun y => (hi y).imp_left (·.2)) hp h.2⟩
  | _, _, .p1, _, _, _, _ => trivial
  | _, _, .unmu, _, _, _, _ => trivial  -- **GDOT-80-R2**
  | _, _, .inl, _, _, _, _ => trivial
  | _, _, .p2, _, _, _, _ => trivial
  | _, _, .inr, _, _, _, _ => trivial
  | _, _, .pair c d, θ, hi, hp, h =>
      ⟨coBelow_esubst_occ c θ (fun y => (hi y).imp_left (·.1)) hp h.1,
        coBelow_esubst_occ d θ (fun y => (hi y).imp_left (·.2)) hp h.2⟩
  | _, _, .fld _ c, θ, hi, hp, h => coBelow_esubst_occ c θ hi hp h
  | _, _, .typ _ c d, θ, hi, hp, h =>
      ⟨coBelow_esubst_occ c θ (fun y => (hi y).imp_left (·.1)) hp h.1,
        coBelow_esubst_occ d θ (fun y => (hi y).imp_left (·.2)) hp h.2⟩
  | _, _, .all _ _, _, _, _, h => h.elim
  | _, _, .dn R _, θ, hi, hp, h => evBelow_esubst_occ R θ hi hp h
  | _, _, .sself R, θ, hi, hp, h => evBelow_esubst_occ R θ hi hp h
  | _, _, .up R _, θ, hi, hp, h => by
      refine ⟨?_, evBelow_esubst_occ R θ hi hp h.2⟩
      show lvl (R.esubst θ).path.root < m
      rw [PEv.path_esubst]
      exact hp _ h.1
  | _, _, .rp P Q _, θ, hi, hp, h =>
      ⟨evBelow_esubst_occ P θ (fun y => (hi y).imp_left (·.1)) hp h.1,
        evBelow_esubst_occ Q θ (fun y => (hi y).imp_left (·.2)) hp h.2⟩
  | _, _, .rq P Q _, θ, hi, hp, h =>
      ⟨evBelow_esubst_occ P θ (fun y => (hi y).imp_left (·.1)) hp h.1,
        evBelow_esubst_occ Q θ (fun y => (hi y).imp_left (·.2)) hp h.2⟩
  | _, _, .mu _, _, _, _, h => h.elim
  | _, _, .dnS _ _ _, _, _, _, _ => trivial
end

mutual
/-- Occurrence under substitution, by occurrence: the image of a variable is asked to avoid `z'`
only where the variable occurs as evidence. -/
theorem evAvoids_esubst_occ : ∀ {s₁ s₂ : Sig} (P : PEv s₁) (θ : ESub s₁ s₂) (z' : BVar s₂ .var),
    (∀ y, P.Avoids y ∨ (θ.var y).Avoids z') → (P.esubst θ).Avoids z'
  | _, _, .var y, _, _, hi => (hi y).elim (fun h => (h rfl).elim) id
  | _, _, .sel P _, θ, z', hi => evAvoids_esubst_occ P θ z' hi
  | _, _, .fldI _ _ Q, θ, z', hi => evAvoids_esubst_occ Q θ z' hi
  | _, _, .sngl P Q, θ, z', hi =>
      ⟨evAvoids_esubst_occ P θ z' (fun y => (hi y).imp_left (·.1)),
        evAvoids_esubst_occ Q θ z' (fun y => (hi y).imp_left (·.2))⟩
  | _, _, .selS P _ Q, θ, z', hi =>
      ⟨evAvoids_esubst_occ P θ z' (fun y => (hi y).imp_left (·.1)),
        evAvoids_esubst_occ Q θ z' (fun y => (hi y).imp_left (·.2))⟩
  | _, _, .fold _ P, θ, z', hi => evAvoids_esubst_occ P θ z' hi
  | _, _, .unfold P, θ, z', hi => evAvoids_esubst_occ P θ z' hi
  | _, _, .srefl P, θ, z', hi => evAvoids_esubst_occ P θ z' hi
  | _, _, .both P Q, θ, z', hi =>
      ⟨evAvoids_esubst_occ P θ z' (fun y => (hi y).imp_left (·.1)),
        evAvoids_esubst_occ Q θ z' (fun y => (hi y).imp_left (·.2))⟩
  | _, _, .cast P c, θ, z', hi =>
      ⟨evAvoids_esubst_occ P θ z' (fun y => (hi y).imp_left (·.1)),
        coAvoids_esubst_occ c θ z' (fun y => (hi y).imp_left (·.2))⟩
  | _, _, .sld _ _ _ _, _, _, _ => trivial
theorem coAvoids_esubst_occ : ∀ {s₁ s₂ : Sig} (c : Co s₁) (θ : ESub s₁ s₂) (z' : BVar s₂ .var),
    (∀ y, c.Avoids y ∨ (θ.var y).Avoids z') → (c.esubst θ).Avoids z'
  | _, _, .id, _, _, _ => trivial
  | _, _, .top, _, _, _ => trivial
  | _, _, .bot, _, _, _ => trivial
  | _, _, .seq c d, θ, z', hi =>
      ⟨coAvoids_esubst_occ c θ z' (fun y => (hi y).imp_left (·.1)),
        coAvoids_esubst_occ d θ z' (fun y => (hi y).imp_left (·.2))⟩
  | _, _, .case c d, θ, z', hi =>
      ⟨coAvoids_esubst_occ c θ z' (fun y => (hi y).imp_left (·.1)),
        coAvoids_esubst_occ d θ z' (fun y => (hi y).imp_left (·.2))⟩
  | _, _, .p1, _, _, _ => trivial
  | _, _, .unmu, _, _, _ => trivial  -- **GDOT-80-R2**
  | _, _, .inl, _, _, _ => trivial
  | _, _, .p2, _, _, _ => trivial
  | _, _, .inr, _, _, _ => trivial
  | _, _, .pair c d, θ, z', hi =>
      ⟨coAvoids_esubst_occ c θ z' (fun y => (hi y).imp_left (·.1)),
        coAvoids_esubst_occ d θ z' (fun y => (hi y).imp_left (·.2))⟩
  | _, _, .fld _ c, θ, z', hi => coAvoids_esubst_occ c θ z' hi
  | _, _, .typ _ c d, θ, z', hi =>
      ⟨coAvoids_esubst_occ c θ z' (fun y => (hi y).imp_left (·.1)),
        coAvoids_esubst_occ d θ z' (fun y => (hi y).imp_left (·.2))⟩
  | _, _, .all c d, θ, z', hi =>
      ⟨coAvoids_esubst_occ c θ z' (fun y => (hi y).imp_left (·.1)),
        coAvoids_esubst_occ d θ.lift (.there z') (fun y => by
          cases y with
          | here => exact .inr (fun e => nomatch e)
          | there y =>
              exact (hi y).imp (fun h => h.2) (fun h =>
                PEv.avoids_rename (θ.var y) Rename.succ z' (.there z')
                  (fun y' hy' e => hy' (by injection e)) h))⟩
  | _, _, .dn R _, θ, z', hi => evAvoids_esubst_occ R θ z' hi
  | _, _, .sself R, θ, z', hi => evAvoids_esubst_occ R θ z' hi
  | _, _, .up R _, θ, z', hi => evAvoids_esubst_occ R θ z' hi
  | _, _, .rp P Q _, θ, z', hi =>
      ⟨evAvoids_esubst_occ P θ z' (fun y => (hi y).imp_left (·.1)),
        evAvoids_esubst_occ Q θ z' (fun y => (hi y).imp_left (·.2))⟩
  | _, _, .rq P Q _, θ, z', hi =>
      ⟨evAvoids_esubst_occ P θ z' (fun y => (hi y).imp_left (·.1)),
        evAvoids_esubst_occ Q θ z' (fun y => (hi y).imp_left (·.2))⟩
  | _, _, .mu c, θ, z', hi =>
      coAvoids_esubst_occ c θ.lift (.there z') (fun y => by
        cases y with
        | here => exact .inr (fun e => nomatch e)
        | there y =>
            exact (hi y).imp (fun h => h) (fun h =>
              PEv.avoids_rename (θ.var y) Rename.succ z' (.there z')
                (fun y' hy' e => hy' (by injection e)) h))
  | _, _, .dnS _ _ _, _, _, _ => trivial
end

/-- Every seal is below the level of the allocation root of its anchor. -/
def Ranked (Ξ : SealTab s) : Prop :=
  ∀ (l : Path s) (A : Label) (m : MemSeal s), Ξ l A = some m →
    coBelow (lvl l.root) m.c ∧ coBelow (lvl l.root) m.d


end SealPathsW

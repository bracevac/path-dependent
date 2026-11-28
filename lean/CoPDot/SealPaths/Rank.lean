import CoPDotEval.Normal
import CoPDotStore.Corollaries
import CoPDotStore.CtxRename

/-!
# The rank of a seal, and the potential of a ranked store (GDOT-4, new)

**The rank.**  `coBelow n c`: in the coercion `c`

* every projection `up R A` has the root of the path of `R` at a level below `n`;
* every sealed claim `sld p …` has the root of `p` at a level below `n`;
* there is no `all` and no `mu`.

Suspended injections `dnS`, the injection `dn R A` and all evidence formers are allowed, with the
same condition inside them.  The condition goes through evidence: a cast inside the evidence of a
`dn` is checked too.

`Ranked Ξ`: the two coercions of the seal of a member of the anchor `l` are below the level of
**the root of `l`**.  So a seal may inject at its own anchor, by `dnS`, and may neither fetch a
claim nor project at any path rooted at its own allocation root, nor at anything newer.

*Changed for GDOT-13.*  The anchor was a root variable `y` and the bound was `lvl y`.  With
anchors at literal locations the bound is kept at the allocation root: a seal at `o.n` may not
fetch or project at `o`, at `o.n` or at a sibling `o.k`.  Dependencies between two seals of one
allocation root are therefore **not available** in this pilot.  The definitions `evBelow` and
`coBelow` are unchanged: they were already about the root of a path.

The restriction to coercions without `all` and `mu` is the first candidate's restriction on
**seals**.  It does not restrict client evidence.  It is stated here as part of the rank, so
that a seal contains no binder and its weight does not depend on the scope it is read in.

* `coBelow_rename_succ`: the rank is kept by weakening.  The level of a root does not change.
* `coBelow_esubst`: the rank is kept by a substitution whose images are themselves below `n` and
  whose path part does not change the level of a root.  This is the contract on the **images**:
  they are evidence, and their casts are checked.  It is a hypothesis.  It does **not** follow
  from typing and backing of the substitution: `audits/GDOT4Substitution.lean` (Codex) has a
  typed and backed substitution with the identity path map whose image `cast y (mu id)` breaks
  the rank of `dn (unfold y) A`.
* `coBelow_esubst_occ`: the same by **occurrence**.  The image of a variable is asked to be below
  only if the variable occurs as evidence (`Avoids`); the path part sends roots below `n` to
  roots below `m`.
* `SelfOnly c`, for a coercion under one binder: no variable other than the bound one occurs as
  evidence.  Other variables may occur in paths, types and sealed claims.
  `coBelow_esubst_lift`, `selfOnly_esubst_lift`: **the rank of a self-only coercion, and being
  self-only, are kept by every substitution of the outer variables**, with no hypothesis on the
  substitution.  This is the substitution theorem a static rule for sealed literals would need
  if it adopts that restriction; the rule itself is not in this project.
* `coCh_congr`: the charge of a coercion below `n` depends on the potential below `n` only.
* `coCh_rename_succ`, with the accepted `coSize_rename`: weakening keeps the weight of a ranked
  coercion.
-/

namespace SealPaths

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv)
open CoPDotAnn (PEv Co PTy CTy ESub)
open CoPDotEval

mutual
def evBelow (n : Nat) : PEv s → Prop
  | .var _ => True
  | .sel P _ => evBelow n P
  | .fldI _ _ Q => evBelow n Q
  | .sngl P Q => evBelow n P ∧ evBelow n Q
  | .selS P _ Q => evBelow n P ∧ evBelow n Q
  | .fold _ P => evBelow n P
  | .unfold P => evBelow n P
  | .both P Q => evBelow n P ∧ evBelow n Q
  | .cast P c => evBelow n P ∧ coBelow n c
  | .sld p _ _ _ => lvl p.root < n
def coBelow (n : Nat) : Co s → Prop
  | .id => True
  | .top => True
  | .bot => True
  | .seq c d => coBelow n c ∧ coBelow n d
  | .p1 => True
  | .p2 => True
  | .pair c d => coBelow n c ∧ coBelow n d
  | .fld _ c => coBelow n c
  | .typ _ c d => coBelow n c ∧ coBelow n d
  | .all _ _ => False
  | .dn R _ => evBelow n R
  | .up R _ => lvl R.path.root < n ∧ evBelow n R
  | .rp P Q _ => evBelow n P ∧ evBelow n Q
  | .rq P Q _ => evBelow n P ∧ evBelow n Q
  | .mu _ => False
  | .dnS _ _ _ => True
end

/-- Weakening keeps the level of the root of a path. -/
theorem lvl_root_weaken (p : Path s) :
    lvl (p.rename (Rename.succ (k := .var))).root = lvl p.root := by
  rw [CoPDotEval.Path.root_rename]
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
  | _, .p1, _ => trivial
  | _, .p2, _ => trivial
  | _, .pair c d, h => ⟨coBelow_rename_succ c h.1, coBelow_rename_succ d h.2⟩
  | _, .fld _ c, h => coBelow_rename_succ c h
  | _, .typ _ c d, h => ⟨coBelow_rename_succ c h.1, coBelow_rename_succ d h.2⟩
  | _, .all _ _, h => h.elim
  | _, .dn R _, h => evBelow_rename_succ R h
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
  | _, _, .p1, _, _, _, _ => trivial
  | _, _, .p2, _, _, _, _ => trivial
  | _, _, .pair c d, θ, hi, hp, h => ⟨coBelow_esubst c θ hi hp h.1, coBelow_esubst d θ hi hp h.2⟩
  | _, _, .fld _ c, θ, hi, hp, h => coBelow_esubst c θ hi hp h
  | _, _, .typ _ c d, θ, hi, hp, h => ⟨coBelow_esubst c θ hi hp h.1, coBelow_esubst d θ hi hp h.2⟩
  | _, _, .all _ _, _, _, _, h => h.elim
  | _, _, .dn R _, θ, hi, hp, h => evBelow_esubst R θ hi hp h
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
  | _, .both P Q, hb => by simp only [evCh, evCh_congr h P hb.1, evCh_congr h Q hb.2]
  | _, .cast P c, hb => by simp only [evCh, evCh_congr h P hb.1, coCh_congr h c hb.2]
  | _, .sld _ _ _ _, hb => by simp only [evCh, h _ hb]
theorem coCh_congr {φ ψ : Nat → Nat} {n : Nat} (h : ∀ k, k < n → φ k = ψ k) :
    ∀ {s : Sig} (c : Co s), coBelow n c → coCh φ c = coCh ψ c
  | _, .id, _ => rfl
  | _, .top, _ => rfl
  | _, .bot, _ => rfl
  | _, .seq c d, hb => by simp only [coCh, coCh_congr h c hb.1, coCh_congr h d hb.2]
  | _, .p1, _ => rfl
  | _, .p2, _ => rfl
  | _, .pair c d, hb => by simp only [coCh, coCh_congr h c hb.1, coCh_congr h d hb.2]
  | _, .fld _ c, hb => by simp only [coCh, coCh_congr h c hb]
  | _, .typ _ c d, hb => by simp only [coCh, coCh_congr h c hb.1, coCh_congr h d hb.2]
  | _, .all _ _, hb => hb.elim
  | _, .dn R _, hb => by simp only [coCh, evCh_congr h R hb]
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
  | _, .p1, _ => rfl
  | _, .p2, _ => rfl
  | _, .pair c d, hb => by
      simp only [Co.rename, coCh, coCh_rename_succ c hb.1, coCh_rename_succ d hb.2]
  | _, .fld _ c, hb => by simp only [Co.rename, coCh, coCh_rename_succ c hb]
  | _, .typ _ c d, hb => by
      simp only [Co.rename, coCh, coCh_rename_succ c hb.1, coCh_rename_succ d hb.2]
  | _, .all _ _, hb => hb.elim
  | _, .dn R _, hb => by simp only [Co.rename, coCh, evCh_rename_succ R hb]
  | _, .up R _, hb => by
      simp only [Co.rename, coCh, evCh_rename_succ R hb.2, PEv.path_rename, lvl_root_weaken]
  | _, .rp P _ _, hb => by simp only [Co.rename, coCh, evCh_rename_succ P hb.1]
  | _, .rq P _ _, hb => by simp only [Co.rename, coCh, evCh_rename_succ P hb.1]
  | _, .mu _, hb => hb.elim
  | _, .dnS _ _ _, _ => rfl
end

theorem coBelow_mono {n m : Nat} (hnm : n ≤ m) {φ ψ : Nat → Nat} (h : ∀ k, k < m → φ k = ψ k) :
    ∀ k, k < n → φ k = ψ k :=
  fun k hk => h k (Nat.lt_of_lt_of_le hk hnm)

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
  | _, _, .p1, _, _, _, _ => trivial
  | _, _, .p2, _, _, _, _ => trivial
  | _, _, .pair c d, θ, hi, hp, h =>
      ⟨coBelow_esubst_occ c θ (fun y => (hi y).imp_left (·.1)) hp h.1,
        coBelow_esubst_occ d θ (fun y => (hi y).imp_left (·.2)) hp h.2⟩
  | _, _, .fld _ c, θ, hi, hp, h => coBelow_esubst_occ c θ hi hp h
  | _, _, .typ _ c d, θ, hi, hp, h =>
      ⟨coBelow_esubst_occ c θ (fun y => (hi y).imp_left (·.1)) hp h.1,
        coBelow_esubst_occ d θ (fun y => (hi y).imp_left (·.2)) hp h.2⟩
  | _, _, .all _ _, _, _, _, h => h.elim
  | _, _, .dn R _, θ, hi, hp, h => evBelow_esubst_occ R θ hi hp h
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

/-- Under one binder: no variable other than the bound one occurs as evidence.  The other
variables may occur in paths, in types and in sealed claims. -/
def SelfOnly {s : Sig} (c : Co (s,x)) : Prop := ∀ u : BVar s .var, c.Avoids (.there u)

/-- A lifted substitution sends a root other than the bound variable to a root other than the
bound variable. -/
theorem lvl_root_lift {s₁ s₂ : Sig} (θ : ESub s₁ s₂) (p : Path (s₁,x))
    (hp : lvl p.root < s₁.length) : lvl (p.subst θ.lift.paths).root < s₂.length := by
  rw [Path.root_subst]
  cases hr : p.root with
  | here =>
      rw [hr] at hp
      exact absurd hp (Nat.lt_irrefl _)
  | there u =>
      have e : (θ.lift.paths.var (.there u)).root
          = (Rename.succ (k := .var)).var (θ.var u).path.root := by
        show ((θ.var u).rename Rename.succ).path.root = _
        rw [PEv.path_rename, CoPDotEval.Path.root_rename]
      rw [e]
      have h := lvl_lt (θ.var u).path.root
      exact h

/-- **The rank of a self-only coercion is kept by every substitution of the outer variables.**
There is no hypothesis on the substitution: its images are never inserted, and its path part
sends an outer root to an outer root. -/
theorem coBelow_esubst_lift {s₁ s₂ : Sig} (θ : ESub s₁ s₂) {c : Co (s₁,x)} (hso : SelfOnly c)
    (h : coBelow s₁.length c) : coBelow s₂.length (c.esubst θ.lift) := by
  refine coBelow_esubst_occ c θ.lift ?_ (lvl_root_lift θ) h
  intro y
  cases y with
  | here => exact .inr trivial
  | there u => exact .inl (hso u)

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
  | _, _, .p1, _, _, _ => trivial
  | _, _, .p2, _, _, _ => trivial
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

/-- **Being self-only is kept by every substitution of the outer variables.** -/
theorem selfOnly_esubst_lift {s₁ s₂ : Sig} (θ : ESub s₁ s₂) {c : Co (s₁,x)} (hso : SelfOnly c) :
    SelfOnly (c.esubst θ.lift) := by
  intro v
  refine coAvoids_esubst_occ c θ.lift (.there v) ?_
  intro y
  cases y with
  | here => exact .inr (fun e => nomatch e)
  | there u => exact .inl (hso u)

/-- Every seal is below the level of the allocation root of its anchor. -/
def Ranked (Ξ : SealTab s) : Prop :=
  ∀ (l : Path s) (A : Label) (m : MemSeal s), Ξ l A = some m →
    coBelow (lvl l.root) m.c ∧ coBelow (lvl l.root) m.d

end SealPaths

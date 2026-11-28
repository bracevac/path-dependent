import TermSubst.PDot
import TermSubst.Trees

/-!
# Substitution of paths in source typing of terms and definitions (GDOT-31, new)

A theorem about the accepted source judgment.  No rule is added.

**The statement.**  A path substitution `σ : PathSubst s t` carries a derivation `d` of `STy`
for any term, of `SDef` or of `SDefs` over `G₁; Δ₁` to a derivation of the substituted sequent
over `G₂; Δ₂`, under three conditions:

```text
CtxSub  σ G₁ G₂ Δ₂     G₂; Δ₂ ⊢ σ y : (G₁.lookup y)[σ]          extended judgment, every y
ClSub   σ Δ₁ Δ₂        Δ₁ q A = some (L, U)  ⟹  Δ₂ (q[σ]) A = some (L[σ], U[σ])
opened d = true  →  PCtxSub σ G₁ G₂                              pDOT judgment, every y
```

The first two are the conditions of GDOT-29.  The third is asked **only if the derivation `d`
uses the opened rule for a nested literal**, `SDef.ty_def_new`: that rule has a premise in the
pinned pDOT judgment, and its case substitutes that premise by the pDOT theorem of
`TermSubst/PDot.lean`, which needs the images of the variables typed in pDOT.

`tmOpened`, `defOpened`, `defsOpened` say whether a derivation contains the opened rule.  They
are computed from the derivation.  Derivations of subtyping contain no definition, so the
functions do not descend into them; a typing derivation of a path contains none either
(`tmOpened_path`).

**Two theorems from it.**

* **The complete theorem, with a pDOT hypothesis** (`sb_tm_pdot`, `sb_def_pdot`,
  `sb_defs_pdot`): for every derivation, when the images are typed in pDOT (`PCtxSub`).  The
  extended typing of the images follows, by the accepted embedding.
* **The fragment theorem, with the extended hypothesis only** (`sb_tm_frag`, `sb_def_frag`,
  `sb_defs_frag`): for the derivations that do not use the opened rule, when the images are
  typed in the extended judgment (`CtxSub`).

They are different results.  **For a derivation that uses the opened rule and a replacement
typed only in the extended judgment, nothing is proved here, in either direction.**

**The cases**, by one recursion on the derivation.

* Paths, subtyping: as in GDOT-29 (`sb_sub`, with the avoiding-mode case of the rule for
  recursive types).
* `ty_all_intro`, `ty_let`, `ty_new_intro`, `ty_def_new_fresh`: the substitution lifted, with
  the accepted `CtxSub.cons`, `CtxSub.consSelf`, `ClSub.lift`.
* `ty_let_tree`, `ty_new_pub`: with the substituted tree `M.subst σ`.  The definitions and the
  continuation, or the typing of the allocation variable, are transported at the lifted
  substitution with the claim condition `clSub_cons_tree`; their contexts need the images typed
  under the claims of the substituted tree, which is `ctxSub_cons`, `ctxSub_consSelf`: the
  weakening of GDOT-28 with those claims at the new variable.  The tree premise is `sb_tree`
  with `LvSub.outer σ`, which has no hypothesis on `σ`.
* `ty_def_new`: `psb_defs` at the pDOT typing of the images.
* `ty_defs_cons`: the label condition, by `hasnt_label_subst`.

**Removal of the newest variable**, declared by a variable binder or by a precise self, with the
lifted claims at the removed binder.  Each statement in two forms: `subst_tm`, `subst_def`,
`subst_defs`, `subst_self_tm`, `subst_self_def`, `subst_self_defs` for a derivation without the
opened rule and a replacement typed in the extended judgment; and the six with the suffix
`_pdot` for every derivation and a replacement typed in pDOT.

**Opening definitions at a path.**  `open_defs`, `open_defs_pdot`: from `p : μ(z. W)` and the
definitions under the self at `W`, the opened definitions at `p`, in the extended judgment.
`def_new_of_self`: when the definitions under the self are typed in pDOT, their opening is the
premise of the opened rule.

**Scope.**  The source judgment for terms, definitions and lists of definitions, with its tree
and pDOT premises.  Not: certificates, machine states.
-/

namespace TermSubst

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Repl)
open SealSource
open SrcWeaken (weaken_path weaken_self_path)
open SrcSubst (CtxSub ClSub weaken_subst sb_sub)
open NestedRel (retype)
open TermWeaken (pdefs_cast)
open SelfAlloc (IsPath)

/-! ## Derivations that use the opened rule -/

mutual
/-- Whether a typing derivation of a term contains the opened rule for a nested literal. -/
def tmOpened : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    STy G Δ e U → Bool
  | _, _, _, _, _, .ty_var _ => false
  | _, _, _, _, _, .ty_all_intro d => tmOpened d
  | _, _, _, _, _, .ty_all_elim d₁ d₂ => tmOpened d₁ || tmOpened d₂
  | _, _, _, _, _, .ty_new_intro d => defsOpened d
  | _, _, _, _, _, .ty_new_elim d => tmOpened d
  | _, _, _, _, _, .ty_rcd_intro d => tmOpened d
  | _, _, _, _, _, .ty_let d₁ d₂ => tmOpened d₁ || tmOpened d₂
  | _, _, _, _, _, .ty_sngl d₁ d₂ => tmOpened d₁ || tmOpened d₂
  | _, _, _, _, _, .ty_path_elim d₁ d₂ => tmOpened d₁ || tmOpened d₂
  | _, _, _, _, _, .ty_rec_intro d => tmOpened d
  | _, _, _, _, _, .ty_rec_elim d => tmOpened d
  | _, _, _, _, _, .ty_and_intro d₁ d₂ => tmOpened d₁ || tmOpened d₂
  | _, _, _, _, _, .ty_sub d _ => tmOpened d
  | _, _, _, _, _, .ty_claim _ => false
  | _, _, _, _, _, .ty_let_tree _ dd _ du => defsOpened dd || tmOpened du
  | _, _, _, _, _, .ty_new_pub _ dd _ dv => defsOpened dd || tmOpened dv
/-- Whether a typing derivation of a definition contains the opened rule. -/
def defOpened : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {r : Path s} → {d : Def s} →
    {D : Dec s} → SDef G Δ r d D → Bool
  | _, _, _, _, _, _, .ty_def_typ => false
  | _, _, _, _, _, _, .ty_def_all d => tmOpened d
  | _, _, _, _, _, _, .ty_def_new _ _ => true
  | _, _, _, _, _, _, .ty_def_path d => tmOpened d
  | _, _, _, _, _, _, .ty_def_new_fresh _ d => defsOpened d
/-- Whether a typing derivation of a list of definitions contains the opened rule. -/
def defsOpened : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {r : Path s} → {ds : Defs s} →
    {T : Ty s} → SDefs G Δ r ds T → Bool
  | _, _, _, _, _, _, .ty_defs_one d => defOpened d
  | _, _, _, _, _, _, .ty_defs_cons d₁ d₂ _ => defsOpened d₁ || defOpened d₂
end

theorem orl {a b : Bool} (h : a = true) : (a || b) = true := by
  rw [h]
  rfl

theorem orr {a b : Bool} (h : b = true) : (a || b) = true := by
  rw [h]
  cases a <;> rfl

/-- Nothing is asked when the derivation does not use the opened rule. -/
def noPdot {b : Bool} (hd : b = false) {α : Type} (h : b = true) : α :=
  absurd (hd.symm.trans h) Bool.false_ne_true

/-- **A typing derivation of a path contains no definition**, so it does not use the opened
rule. -/
theorem tmOpened_path : ∀ {s : Sig} {G : Ctx s} {Δ : SCl s} {e : Tm s} {U : Ty s}
    (d : STy G Δ e U), IsPath e → tmOpened d = false
  | _, _, _, _, _, .ty_var _, _ => rfl
  | _, _, _, _, _, .ty_all_intro _, h => h.elim
  | _, _, _, _, _, .ty_all_elim _ _, h => h.elim
  | _, _, _, _, _, .ty_new_intro _, h => h.elim
  | _, _, _, _, _, .ty_new_elim d, _ => tmOpened_path d trivial
  | _, _, _, _, _, .ty_rcd_intro d, _ => tmOpened_path d trivial
  | _, _, _, _, _, .ty_let _ _, h => h.elim
  | _, _, _, _, _, .ty_sngl d₁ d₂, _ => by
      show (tmOpened d₁ || tmOpened d₂) = false
      rw [tmOpened_path d₁ trivial, tmOpened_path d₂ trivial]
      rfl
  | _, _, _, _, _, .ty_path_elim d₁ d₂, _ => by
      show (tmOpened d₁ || tmOpened d₂) = false
      rw [tmOpened_path d₁ trivial, tmOpened_path d₂ trivial]
      rfl
  | _, _, _, _, _, .ty_rec_intro d, _ => tmOpened_path d trivial
  | _, _, _, _, _, .ty_rec_elim d, _ => tmOpened_path d trivial
  | _, _, _, _, _, .ty_and_intro d₁ d₂, _ => by
      show (tmOpened d₁ || tmOpened d₂) = false
      rw [tmOpened_path d₁ trivial, tmOpened_path d₂ trivial]
      rfl
  | _, _, _, _, _, .ty_sub d _, h => tmOpened_path d h
  | _, _, _, _, _, .ty_claim _, _ => rfl
  | _, _, _, _, _, .ty_let_tree _ _ _ _, h => h.elim
  | _, _, _, _, _, .ty_new_pub _ _ _ _, h => h.elim

/-! ## The images under the claims of a tree -/

section
variable {s t : Sig} {σ : PathSubst s t}

/-- Under the same variable binder, **with any claims at the new variable**: the images of the
older variables are weakened into that environment. -/
def ctxSub_cons {G₁ : Ctx s} {G₂ : Ctx t} {Δ₂ : SCl t} (h : CtxSub σ G₁ G₂ Δ₂) (S : Ty s)
    (N : Path (t,x) → Label → Option (Ty (t,x) × Ty (t,x))) :
    CtxSub σ.lift (G₁.cons S) (G₂.cons (S.subst σ)) (Δ₂.cons N) := fun y =>
  match y with
  | .here => retype (weaken_subst S σ).symm (.ty_var rfl)
  | .there y' =>
      retype (weaken_subst (G₁.lookup y') σ).symm (weaken_path (S.subst σ) N (h y'))

/-- Under the same self binder, with any claims at the self. -/
def ctxSub_consSelf {G₁ : Ctx s} {G₂ : Ctx t} {Δ₂ : SCl t} (h : CtxSub σ G₁ G₂ Δ₂)
    (T : Ty (s,x)) (N : Path (t,x) → Label → Option (Ty (t,x) × Ty (t,x))) :
    CtxSub σ.lift (G₁.consSelf T) (G₂.consSelf (T.subst σ.lift)) (Δ₂.cons N) := fun y =>
  match y with
  | .here => .ty_var rfl
  | .there y' =>
      retype (weaken_subst (G₁.lookup y') σ).symm
        (weaken_self_path (T.subst σ.lift) N (h y'))

end

/-! ## The transport -/

mutual
/-- **Source typing of any term along a substitution.**  The pDOT typing of the images is asked
only if the derivation uses the opened rule. -/
def sb_tm : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {e : Tm s} → {U : Ty s} →
    (d : STy G₁ Δ₁ e U) → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} →
    CtxSub σ G₁ G₂ Δ₂ → ClSub σ Δ₁ Δ₂ → (tmOpened d = true → PCtxSub σ G₁ G₂) →
    STy G₂ Δ₂ (e.subst σ) (U.subst σ)
  | _, _, _, _, _, .ty_var h, _, σ, _, _, hG, _, _ =>
      retype (congrArg (fun T => T.subst σ) h) (hG _)
  | _, _, _, _, _, .ty_all_intro d, _, σ, _, _, hG, hΔ, hP =>
      .ty_all_intro (sb_tm d σ.lift (hG.cons _) hΔ.lift (fun h => (hP h).cons _))
  | _, _, _, _, _, .ty_all_elim (q := q) (T := T) d₁ d₂, _, σ, _, _, hG, hΔ, hP =>
      retype (Ty.substPath_subst T q σ).symm
        (.ty_all_elim (T := T.subst σ.lift) (sb_tm d₁ σ hG hΔ (fun h => hP (orl h)))
          (sb_tm d₂ σ hG hΔ (fun h => hP (orr h))))
  | _, _, _, _, _, .ty_new_intro d, _, σ, _, _, hG, hΔ, hP =>
      .ty_new_intro (sb_defs d σ.lift (hG.consSelf _) hΔ.lift (fun h => (hP h).consSelf _))
  | _, _, _, _, _, .ty_new_elim d, _, σ, _, _, hG, hΔ, hP => .ty_new_elim (sb_tm d σ hG hΔ hP)
  | _, _, _, _, _, .ty_rcd_intro d, _, σ, _, _, hG, hΔ, hP =>
      .ty_rcd_intro (sb_tm d σ hG hΔ hP)
  | _, _, _, _, _, .ty_let (U := U) d₁ d₂, _, σ, _, _, hG, hΔ, hP =>
      .ty_let (sb_tm d₁ σ hG hΔ (fun h => hP (orl h)))
        (retype (weaken_subst U σ)
          (sb_tm d₂ σ.lift (hG.cons _) hΔ.lift (fun h => (hP (orr h)).cons _)))
  | _, _, _, _, _, .ty_sngl d₁ d₂, _, σ, _, _, hG, hΔ, hP =>
      .ty_sngl (sb_tm d₁ σ hG hΔ (fun h => hP (orl h))) (sb_tm d₂ σ hG hΔ (fun h => hP (orr h)))
  | _, _, _, _, _, .ty_path_elim d₁ d₂, _, σ, _, _, hG, hΔ, hP =>
      .ty_path_elim (sb_tm d₁ σ hG hΔ (fun h => hP (orl h)))
        (sb_tm d₂ σ hG hΔ (fun h => hP (orr h)))
  | _, _, _, _, _, .ty_rec_intro (p := p) (T := T) d, _, σ, _, _, hG, hΔ, hP =>
      .ty_rec_intro (retype (Ty.substPath_subst T p σ) (sb_tm d σ hG hΔ hP))
  | _, _, _, _, _, .ty_rec_elim (p := p) (T := T) d, _, σ, _, _, hG, hΔ, hP =>
      retype (Ty.substPath_subst T p σ).symm
        (.ty_rec_elim (T := T.subst σ.lift) (sb_tm d σ hG hΔ hP))
  | _, _, _, _, _, .ty_and_intro d₁ d₂, _, σ, _, _, hG, hΔ, hP =>
      .ty_and_intro (sb_tm d₁ σ hG hΔ (fun h => hP (orl h)))
        (sb_tm d₂ σ hG hΔ (fun h => hP (orr h)))
  | _, _, _, _, _, .ty_sub d₁ d₂, _, σ, _, _, hG, hΔ, hP =>
      .ty_sub (sb_tm d₁ σ hG hΔ hP) (sb_sub d₂ σ hG hΔ)
  | _, _, _, _, _, .ty_claim h, _, _, _, _, _, hΔ, _ => .ty_claim (hΔ _ _ _ _ h)
  | _, _, _, _, _, .ty_let_tree (U := U) M dd dt du, _, σ, _, _, hG, hΔ, hP =>
      .ty_let_tree (M.subst σ)
        (sb_defs dd σ.lift (ctxSub_consSelf hG _ _) (clSub_cons_tree hΔ M)
          (fun h => (hP (orl h)).consSelf _))
        (sb_tree dt σ hΔ (LvSub.outer σ _ _ _) (Nat.le_refl _))
        (retype (weaken_subst U σ)
          (sb_tm du σ.lift (ctxSub_cons hG _ _) (clSub_cons_tree hΔ M)
            (fun h => (hP (orr h)).cons _)))
  | _, _, _, _, _, .ty_new_pub (V := V) M dd dt dv, _, σ, _, _, hG, hΔ, hP =>
      .ty_new_pub (M.subst σ)
        (sb_defs dd σ.lift (ctxSub_consSelf hG _ _) (clSub_cons_tree hΔ M)
          (fun h => (hP (orl h)).consSelf _))
        (sb_tree dt σ hΔ (LvSub.outer σ _ _ _) (Nat.le_refl _))
        (retype (weaken_subst V σ)
          (sb_tm dv σ.lift (ctxSub_cons hG _ _) (clSub_cons_tree hΔ M)
            (fun h => (hP (orr h)).cons _)))
/-- **Source typing of a definition along a substitution.**  The opened rule substitutes its
pDOT premise at the pDOT typing of the images; the rule under a fresh self needs none. -/
def sb_def : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {r : Path s} → {dd : Def s} →
    {D : Dec s} → (d : SDef G₁ Δ₁ r dd D) → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} →
    {Δ₂ : SCl t} → CtxSub σ G₁ G₂ Δ₂ → ClSub σ Δ₁ Δ₂ → (defOpened d = true → PCtxSub σ G₁ G₂) →
    SDef G₂ Δ₂ (r.subst σ) (dd.subst σ) (D.subst σ)
  | _, _, _, _, _, _, .ty_def_typ, _, _, _, _, _, _, _ => .ty_def_typ
  | _, _, _, _, _, _, .ty_def_all d, _, σ, _, _, hG, hΔ, hP => .ty_def_all (sb_tm d σ hG hΔ hP)
  | _, _, _, _, _, _, .ty_def_new (T := T) (r := r) (b := b) (ds := ds) ht d, _, σ, _, _, _, _,
      hP =>
      .ty_def_new (CoPDotStore.tight_mu_subst ht σ)
        (pdefs_cast (Defs.substPath_subst ds (r.sel b) σ) (Ty.substPath_subst T (r.sel b) σ)
          (psb_defs d σ (hP rfl)))
  | _, _, _, _, _, _, .ty_def_path d, _, σ, _, _, hG, hΔ, hP => .ty_def_path (sb_tm d σ hG hΔ hP)
  | _, _, _, _, _, _, .ty_def_new_fresh ht d, _, σ, _, _, hG, hΔ, hP =>
      .ty_def_new_fresh (CoPDotStore.tight_mu_subst ht σ)
        (sb_defs d σ.lift (hG.consSelf _) hΔ.lift (fun h => (hP h).consSelf _))
/-- **Source typing of a list of definitions along a substitution.** -/
def sb_defs : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {r : Path s} → {ds : Defs s} →
    {T : Ty s} → (d : SDefs G₁ Δ₁ r ds T) → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} →
    {Δ₂ : SCl t} → CtxSub σ G₁ G₂ Δ₂ → ClSub σ Δ₁ Δ₂ →
    (defsOpened d = true → PCtxSub σ G₁ G₂) →
    SDefs G₂ Δ₂ (r.subst σ) (ds.subst σ) (T.subst σ)
  | _, _, _, _, _, _, .ty_defs_one d, _, σ, _, _, hG, hΔ, hP =>
      .ty_defs_one (sb_def d σ hG hΔ hP)
  | _, _, _, _, _, _, .ty_defs_cons d₁ d₂ h, _, σ, _, _, hG, hΔ, hP =>
      .ty_defs_cons (sb_defs d₁ σ hG hΔ (fun e => hP (orl e)))
        (sb_def d₂ σ hG hΔ (fun e => hP (orr e))) (hasnt_label_subst h σ)
end

/-! ## The two theorems -/

section
variable {s t : Sig} {G₁ : Ctx s} {Δ₁ : SCl s} {G₂ : Ctx t} {Δ₂ : SCl t}

/-- **The complete theorem, with a pDOT hypothesis**: every derivation, the images typed in
pDOT. -/
def sb_tm_pdot {e : Tm s} {U : Ty s} (d : STy G₁ Δ₁ e U) (σ : PathSubst s t)
    (hP : PCtxSub σ G₁ G₂) (hΔ : ClSub σ Δ₁ Δ₂) : STy G₂ Δ₂ (e.subst σ) (U.subst σ) :=
  sb_tm d σ (hP.toS Δ₂) hΔ (fun _ => hP)

def sb_def_pdot {r : Path s} {dd : Def s} {D : Dec s} (d : SDef G₁ Δ₁ r dd D)
    (σ : PathSubst s t) (hP : PCtxSub σ G₁ G₂) (hΔ : ClSub σ Δ₁ Δ₂) :
    SDef G₂ Δ₂ (r.subst σ) (dd.subst σ) (D.subst σ) :=
  sb_def d σ (hP.toS Δ₂) hΔ (fun _ => hP)

def sb_defs_pdot {r : Path s} {ds : Defs s} {T : Ty s} (d : SDefs G₁ Δ₁ r ds T)
    (σ : PathSubst s t) (hP : PCtxSub σ G₁ G₂) (hΔ : ClSub σ Δ₁ Δ₂) :
    SDefs G₂ Δ₂ (r.subst σ) (ds.subst σ) (T.subst σ) :=
  sb_defs d σ (hP.toS Δ₂) hΔ (fun _ => hP)

/-- **The fragment theorem, with the extended hypothesis only**: a derivation without the
opened rule, the images typed in the extended judgment. -/
def sb_tm_frag {e : Tm s} {U : Ty s} (d : STy G₁ Δ₁ e U) (hd : tmOpened d = false)
    (σ : PathSubst s t) (hG : CtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) :
    STy G₂ Δ₂ (e.subst σ) (U.subst σ) :=
  sb_tm d σ hG hΔ (noPdot hd)

def sb_def_frag {r : Path s} {dd : Def s} {D : Dec s} (d : SDef G₁ Δ₁ r dd D)
    (hd : defOpened d = false) (σ : PathSubst s t) (hG : CtxSub σ G₁ G₂ Δ₂)
    (hΔ : ClSub σ Δ₁ Δ₂) : SDef G₂ Δ₂ (r.subst σ) (dd.subst σ) (D.subst σ) :=
  sb_def d σ hG hΔ (noPdot hd)

def sb_defs_frag {r : Path s} {ds : Defs s} {T : Ty s} (d : SDefs G₁ Δ₁ r ds T)
    (hd : defsOpened d = false) (σ : PathSubst s t) (hG : CtxSub σ G₁ G₂ Δ₂)
    (hΔ : ClSub σ Δ₁ Δ₂) : SDefs G₂ Δ₂ (r.subst σ) (ds.subst σ) (T.subst σ) :=
  sb_defs d σ hG hΔ (noPdot hd)

end

/-! ## Removal of the newest variable -/

/-- A definition derivation for an equal path. -/
def sdef_repath {s : Sig} {G : Ctx s} {Δ : SCl s} {r r' : Path s} {d : Def s} {D : Dec s}
    (e : r = r') (h : SDef G Δ r d D) : SDef G Δ r' d D := e ▸ h

/-- A definitions derivation for an equal path. -/
def sdefs_repath {s : Sig} {G : Ctx s} {Δ : SCl s} {r r' : Path s} {ds : Defs s} {T : Ty s}
    (e : r = r') (h : SDefs G Δ r ds T) : SDefs G Δ r' ds T := e ▸ h

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s}

/-! ### A variable, the derivation without the opened rule, the path typed in the extended
judgment -/

/-- **Any term, a path for a variable.** -/
def subst_tm {V : Ty s} {e : Tm (s,x)} {U : Ty (s,x)} (hp : STy G Δ (.path p) V)
    (d : STy (G.cons V) Δ.lift e U) (hd : tmOpened d = false) :
    STy G Δ (e.substPath p) (U.substPath p) :=
  sb_tm_frag d hd (PathSubst.one p) (SrcSubst.CtxSub.one_cons hp) (SrcSubst.ClSub.one Δ p)

/-- **A definition, a path for a variable.** -/
def subst_def {V : Ty s} {r : Path (s,x)} {dd : Def (s,x)} {D : Dec (s,x)}
    (hp : STy G Δ (.path p) V) (d : SDef (G.cons V) Δ.lift r dd D) (hd : defOpened d = false) :
    SDef G Δ (r.substPath p) (dd.substPath p) (D.substPath p) :=
  sdef_repath (Path.subst_one r p)
    (sb_def_frag d hd (PathSubst.one p) (SrcSubst.CtxSub.one_cons hp) (SrcSubst.ClSub.one Δ p))

/-- **A list of definitions, a path for a variable.** -/
def subst_defs {V : Ty s} {r : Path (s,x)} {ds : Defs (s,x)} {T : Ty (s,x)}
    (hp : STy G Δ (.path p) V) (d : SDefs (G.cons V) Δ.lift r ds T)
    (hd : defsOpened d = false) :
    SDefs G Δ (r.substPath p) (ds.substPath p) (T.substPath p) :=
  sdefs_repath (Path.subst_one r p)
    (sb_defs_frag d hd (PathSubst.one p) (SrcSubst.CtxSub.one_cons hp) (SrcSubst.ClSub.one Δ p))

/-! ### A variable, any derivation, the path typed in pDOT -/

/-- **Any term, a path typed in pDOT for a variable.** -/
def subst_tm_pdot {V : Ty s} {e : Tm (s,x)} {U : Ty (s,x)} (hp : HasTy G (.path p) V)
    (d : STy (G.cons V) Δ.lift e U) : STy G Δ (e.substPath p) (U.substPath p) :=
  sb_tm_pdot d (PathSubst.one p) (PCtxSub.one_cons hp) (SrcSubst.ClSub.one Δ p)

/-- **A definition, a path typed in pDOT for a variable.** -/
def subst_def_pdot {V : Ty s} {r : Path (s,x)} {dd : Def (s,x)} {D : Dec (s,x)}
    (hp : HasTy G (.path p) V) (d : SDef (G.cons V) Δ.lift r dd D) :
    SDef G Δ (r.substPath p) (dd.substPath p) (D.substPath p) :=
  sdef_repath (Path.subst_one r p)
    (sb_def_pdot d (PathSubst.one p) (PCtxSub.one_cons hp) (SrcSubst.ClSub.one Δ p))

/-- **A list of definitions, a path typed in pDOT for a variable.** -/
def subst_defs_pdot {V : Ty s} {r : Path (s,x)} {ds : Defs (s,x)} {T : Ty (s,x)}
    (hp : HasTy G (.path p) V) (d : SDefs (G.cons V) Δ.lift r ds T) :
    SDefs G Δ (r.substPath p) (ds.substPath p) (T.substPath p) :=
  sdefs_repath (Path.subst_one r p)
    (sb_defs_pdot d (PathSubst.one p) (PCtxSub.one_cons hp) (SrcSubst.ClSub.one Δ p))

/-! ### A precise self, the derivation without the opened rule -/

/-- **Any term, a path for a precise self**: the path is at the recursive type. -/
def subst_self_tm {W : Ty (s,x)} {e : Tm (s,x)} {U : Ty (s,x)}
    (hp : STy G Δ (.path p) (.mu W)) (d : STy (G.consSelf W) Δ.lift e U)
    (hd : tmOpened d = false) : STy G Δ (e.substPath p) (U.substPath p) :=
  sb_tm_frag d hd (PathSubst.one p) (SrcSubst.CtxSub.one_self (.ty_rec_elim hp))
    (SrcSubst.ClSub.one Δ p)

/-- **A definition, a path for a precise self.** -/
def subst_self_def {W : Ty (s,x)} {r : Path (s,x)} {dd : Def (s,x)} {D : Dec (s,x)}
    (hp : STy G Δ (.path p) (.mu W)) (d : SDef (G.consSelf W) Δ.lift r dd D)
    (hd : defOpened d = false) : SDef G Δ (r.substPath p) (dd.substPath p) (D.substPath p) :=
  sdef_repath (Path.subst_one r p)
    (sb_def_frag d hd (PathSubst.one p) (SrcSubst.CtxSub.one_self (.ty_rec_elim hp))
      (SrcSubst.ClSub.one Δ p))

/-- **A list of definitions, a path for a precise self.** -/
def subst_self_defs {W : Ty (s,x)} {r : Path (s,x)} {ds : Defs (s,x)} {T : Ty (s,x)}
    (hp : STy G Δ (.path p) (.mu W)) (d : SDefs (G.consSelf W) Δ.lift r ds T)
    (hd : defsOpened d = false) :
    SDefs G Δ (r.substPath p) (ds.substPath p) (T.substPath p) :=
  sdefs_repath (Path.subst_one r p)
    (sb_defs_frag d hd (PathSubst.one p) (SrcSubst.CtxSub.one_self (.ty_rec_elim hp))
      (SrcSubst.ClSub.one Δ p))

/-! ### A precise self, any derivation, the path typed in pDOT -/

/-- **Any term, a path typed in pDOT for a precise self.** -/
def subst_self_tm_pdot {W : Ty (s,x)} {e : Tm (s,x)} {U : Ty (s,x)}
    (hp : HasTy G (.path p) (.mu W)) (d : STy (G.consSelf W) Δ.lift e U) :
    STy G Δ (e.substPath p) (U.substPath p) :=
  sb_tm_pdot d (PathSubst.one p) (PCtxSub.one_self (.ty_rec_elim hp)) (SrcSubst.ClSub.one Δ p)

/-- **A definition, a path typed in pDOT for a precise self.** -/
def subst_self_def_pdot {W : Ty (s,x)} {r : Path (s,x)} {dd : Def (s,x)} {D : Dec (s,x)}
    (hp : HasTy G (.path p) (.mu W)) (d : SDef (G.consSelf W) Δ.lift r dd D) :
    SDef G Δ (r.substPath p) (dd.substPath p) (D.substPath p) :=
  sdef_repath (Path.subst_one r p)
    (sb_def_pdot d (PathSubst.one p) (PCtxSub.one_self (.ty_rec_elim hp))
      (SrcSubst.ClSub.one Δ p))

/-- **A list of definitions, a path typed in pDOT for a precise self.** -/
def subst_self_defs_pdot {W : Ty (s,x)} {r : Path (s,x)} {ds : Defs (s,x)} {T : Ty (s,x)}
    (hp : HasTy G (.path p) (.mu W)) (d : SDefs (G.consSelf W) Δ.lift r ds T) :
    SDefs G Δ (r.substPath p) (ds.substPath p) (T.substPath p) :=
  sdefs_repath (Path.subst_one r p)
    (sb_defs_pdot d (PathSubst.one p) (PCtxSub.one_self (.ty_rec_elim hp))
      (SrcSubst.ClSub.one Δ p))

/-! ## Opening definitions at a path -/

/-- **The definitions of a literal, opened at a path**: from `p : μ(z. W)` in the extended
judgment and the definitions under the self at `W`, **typed without the opened rule**, the
opened definitions at `p`, in the extended judgment. -/
def open_defs {W : Ty (s,x)} {ds : Defs (s,x)} (hp : STy G Δ (.path p) (.mu W))
    (d : SDefs (G.consSelf W) Δ.lift (.var .here) ds W) (hd : defsOpened d = false) :
    SDefs G Δ p (ds.substPath p) (W.substPath p) :=
  sb_defs_frag d hd (PathSubst.one p) (SrcSubst.CtxSub.one_self (.ty_rec_elim hp))
    (SrcSubst.ClSub.one Δ p)

/-- **The same for every derivation, with `p : μ(z. W)` in pDOT.** -/
def open_defs_pdot {W : Ty (s,x)} {ds : Defs (s,x)} (hp : HasTy G (.path p) (.mu W))
    (d : SDefs (G.consSelf W) Δ.lift (.var .here) ds W) :
    SDefs G Δ p (ds.substPath p) (W.substPath p) :=
  sb_defs_pdot d (PathSubst.one p) (PCtxSub.one_self (.ty_rec_elim hp)) (SrcSubst.ClSub.one Δ p)

/-- **The opened rule from pDOT definitions under the self.**  When the definitions of a nested
literal are typed **in pDOT** under a self at `W`, and pDOT types its path `r.b` at `μ(z. W)`,
the opened premise of `SDef.ty_def_new` is `popen_defs`.  For definitions typed in the extended
judgment the conclusion of `open_defs` is not that premise. -/
def def_new_of_self {r : Path s} {b : Label} {W : Ty (s,x)} {ds : Defs (s,x)} (Δ : SCl s)
    (ht : (Ty.mu W).tight = true) (hp : HasTy G (.path (r.sel b)) (.mu W))
    (d : DefsTy (G.consSelf W) (.var .here) ds W) :
    SDef G Δ r (.trm b (.defv (.new W ds))) (.trm b (.mu W)) :=
  .ty_def_new ht (popen_defs hp d)

end

end TermSubst

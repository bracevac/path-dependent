import OpenedSubst.Paths

/-!
# Substitution of paths in the recursive fragment (GDOT-38, new)

A theorem about the fragment `FTy`, `FSub`, `FDef`, `FDefs` of `OpenedRec/Rules.lean`
(accepted, unchanged).  No rule is added.

**The statement.**  A path substitution `σ : PathSubst s t` carries a derivation of any of the
four judgments over `G₁; Δ₁` to a derivation of the substituted sequent over `G₂; Δ₂`, under
two conditions:

```text
FCtxSub σ G₁ G₂ Δ₂     G₂; Δ₂ ⊢F σ y : (G₁.lookup y)[σ]             in the fragment, every y
ClSub   σ Δ₁ Δ₂        Δ₁ q A = some (L, U)  ⟹  Δ₂ (q[σ]) A = some (L[σ], U[σ])
```

* `sb_fty`: a term at its type.  `sb_fsub`: subtyping.  `sb_fdef`: a definition, with its index
  path and declaration.  `sb_fdefs`: a definition list, with its index path and type.

There is **no other hypothesis**: no pDOT typing of the images, no condition on the derivation,
no assumption about a substituted premise.  An image may be typed through a claim.

**The cases**, by one recursion on the derivation.  Every constructor is kept.

* The variable rule: the variable is replaced by the derivation of its image.
* A claim: fetched at the substituted path, by the claim condition.
* The path rules, application, subsumption: the recursion; the opening equation
  `Ty.substPath_subst` where a type is opened at a path.
* Binders — a function, an ordinary `let`, an ordinary literal, the fresh-self rule for a
  stored literal, the function rule of subtyping: the substitution lifted, with
  `FCtxSub.cons`, `FCtxSub.consSelf` and `ClSub.lift`; under the `let`, the commutation of
  weakening (`weaken_subst`).
* **The opened rule** `ty_def_open`: its premise is a derivation of `FDefs`, so **the recursion
  applies to it**, at the same substitution and the same conditions.  The opened body and type
  commute with the substitution (`Defs.substPath_subst`, `Ty.substPath_subst`); tightness is
  kept (`tight_mu_subst`).  The stored body and its annotations are substituted structurally,
  by the lifted substitution.
* The fresh-self rule `ty_def_new_fresh`: the recursion under the self; tightness.
* A definition list: the label condition, by `hasnt_label_subst`.
* **Recursive subtyping** `subtyp_mu`: its premise is an accepted derivation in avoiding mode,
  under the self, which is avoided.  The accepted `sb_nsub` (GDOT-29) carries it, and asks for
  the images of the readable variables in avoiding mode.  Those are `FCtxSub.toN` (the fragment
  typings of the images, translated to accepted path typings, in avoiding mode with nothing
  avoided) under the avoided self (`NCtxSub.consSelf`, accepted): source and target avoid the
  self alone, and nothing is asked for it.

**Removal of the newest variable.**  With `X[p]` for `X.substPath p`:

* a variable binder with `p : V` in the fragment, and the lifted claims: `fsubst_tm`,
  `fsubst_sub`, `fsubst_def`, `fsubst_defs`;
* a precise self binder with `p : μ(z. W)`: `fsubst_self_tm`, `fsubst_self_sub`,
  `fsubst_self_def`, `fsubst_self_defs`;
* a variable binder **with claims of its own** (`Δ.cons N`): `fsubst_tm_claims`,
  `fsubst_defs_claims`, with the hypothesis of the accepted `ClSub.one_cons` on `N`: every claim
  at a path rooted at the removed variable is present in the outer environment at the
  substituted path with the substituted bounds.

**Opening definitions at a path.**

* `fopen_defs`: from `p : μ(z. W)` and the definitions under the precise self at `W`, the
  opened definitions at `p`.
* `fdef_open_of_self`: **the opened rule from the premise of the fresh-self rule**: a stored
  literal whose definitions are typed under a fresh self is typed by the opened rule, when its
  path has the recursive type.
-/

namespace OpenedSubst

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Repl)
open SealSource
open SrcSubst (CtxSub NCtxSub ClSub weaken_subst sb_nsub)
open TermSubst (hasnt_label_subst)
open OpenedRec

/-! ## The transport -/

mutual
/-- **Fragment typing of any term along a substitution.** -/
def sb_fty : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {e : Tm s} → {U : Ty s} →
    FTy G₁ Δ₁ e U → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} →
    FCtxSub σ G₁ G₂ Δ₂ → ClSub σ Δ₁ Δ₂ → FTy G₂ Δ₂ (e.subst σ) (U.subst σ)
  | _, _, _, _, _, .ty_var h, _, σ, _, _, hG, _ =>
      fretype (congrArg (fun T => T.subst σ) h) (hG _)
  | _, _, _, _, _, .ty_all_intro d, _, σ, _, _, hG, hΔ =>
      .ty_all_intro (sb_fty d σ.lift (hG.cons _) hΔ.lift)
  | _, _, _, _, _, .ty_all_elim (q := q) (T := T) d₁ d₂, _, σ, _, _, hG, hΔ =>
      fretype (Ty.substPath_subst T q σ).symm
        (.ty_all_elim (T := T.subst σ.lift) (sb_fty d₁ σ hG hΔ) (sb_fty d₂ σ hG hΔ))
  | _, _, _, _, _, .ty_new_intro d, _, σ, _, _, hG, hΔ =>
      .ty_new_intro (sb_fdefs d σ.lift (hG.consSelf _) hΔ.lift)
  | _, _, _, _, _, .ty_new_elim d, _, σ, _, _, hG, hΔ => .ty_new_elim (sb_fty d σ hG hΔ)
  | _, _, _, _, _, .ty_rcd_intro d, _, σ, _, _, hG, hΔ => .ty_rcd_intro (sb_fty d σ hG hΔ)
  | _, _, _, _, _, .ty_let (U := U) d₁ d₂, _, σ, _, _, hG, hΔ =>
      .ty_let (sb_fty d₁ σ hG hΔ)
        (fretype (weaken_subst U σ) (sb_fty d₂ σ.lift (hG.cons _) hΔ.lift))
  | _, _, _, _, _, .ty_sngl d₁ d₂, _, σ, _, _, hG, hΔ =>
      .ty_sngl (sb_fty d₁ σ hG hΔ) (sb_fty d₂ σ hG hΔ)
  | _, _, _, _, _, .ty_path_elim d₁ d₂, _, σ, _, _, hG, hΔ =>
      .ty_path_elim (sb_fty d₁ σ hG hΔ) (sb_fty d₂ σ hG hΔ)
  | _, _, _, _, _, .ty_rec_intro (p := p) (T := T) d, _, σ, _, _, hG, hΔ =>
      .ty_rec_intro (fretype (Ty.substPath_subst T p σ) (sb_fty d σ hG hΔ))
  | _, _, _, _, _, .ty_rec_elim (p := p) (T := T) d, _, σ, _, _, hG, hΔ =>
      fretype (Ty.substPath_subst T p σ).symm
        (.ty_rec_elim (T := T.subst σ.lift) (sb_fty d σ hG hΔ))
  | _, _, _, _, _, .ty_and_intro d₁ d₂, _, σ, _, _, hG, hΔ =>
      .ty_and_intro (sb_fty d₁ σ hG hΔ) (sb_fty d₂ σ hG hΔ)
  | _, _, _, _, _, .ty_sub d₁ d₂, _, σ, _, _, hG, hΔ =>
      .ty_sub (sb_fty d₁ σ hG hΔ) (sb_fsub d₂ σ hG hΔ)
  | _, _, _, _, _, .ty_claim h, _, _, _, _, _, hΔ => .ty_claim (hΔ _ _ _ _ h)
/-- **Fragment subtyping along a substitution.**  The rule for recursive types has an accepted
premise in avoiding mode under the avoided self: the images are put in avoiding mode with
nothing avoided (`FCtxSub.toN`) and weakened under that self (`NCtxSub.consSelf`). -/
def sb_fsub : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {S U : Ty s} →
    FSub G₁ Δ₁ S U → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} →
    FCtxSub σ G₁ G₂ Δ₂ → ClSub σ Δ₁ Δ₂ → FSub G₂ Δ₂ (S.subst σ) (U.subst σ)
  | _, _, _, _, _, .subtyp_top, _, _, _, _, _, _ => .subtyp_top
  | _, _, _, _, _, .subtyp_bot, _, _, _, _, _, _ => .subtyp_bot
  | _, _, _, _, _, .subtyp_refl, _, _, _, _, _, _ => .subtyp_refl
  | _, _, _, _, _, .subtyp_trans d₁ d₂, _, σ, _, _, hG, hΔ =>
      .subtyp_trans (sb_fsub d₁ σ hG hΔ) (sb_fsub d₂ σ hG hΔ)
  | _, _, _, _, _, .subtyp_and11, _, _, _, _, _, _ => .subtyp_and11
  | _, _, _, _, _, .subtyp_and12, _, _, _, _, _, _ => .subtyp_and12
  | _, _, _, _, _, .subtyp_and2 d₁ d₂, _, σ, _, _, hG, hΔ =>
      .subtyp_and2 (sb_fsub d₁ σ hG hΔ) (sb_fsub d₂ σ hG hΔ)
  | _, _, _, _, _, .subtyp_fld d, _, σ, _, _, hG, hΔ => .subtyp_fld (sb_fsub d σ hG hΔ)
  | _, _, _, _, _, .subtyp_typ d₁ d₂, _, σ, _, _, hG, hΔ =>
      .subtyp_typ (sb_fsub d₁ σ hG hΔ) (sb_fsub d₂ σ hG hΔ)
  | _, _, _, _, _, .subtyp_sngl_pq dp dq r, _, σ, _, _, hG, hΔ =>
      .subtyp_sngl_pq (sb_fty dp σ hG hΔ) (sb_fty dq σ hG hΔ) (r.subst σ)
  | _, _, _, _, _, .subtyp_sngl_qp dp dq r, _, σ, _, _, hG, hΔ =>
      .subtyp_sngl_qp (sb_fty dp σ hG hΔ) (sb_fty dq σ hG hΔ) (r.subst σ)
  | _, _, _, _, _, .subtyp_sel2 d, _, σ, _, _, hG, hΔ => .subtyp_sel2 (sb_fty d σ hG hΔ)
  | _, _, _, _, _, .subtyp_sel1 d, _, σ, _, _, hG, hΔ => .subtyp_sel1 (sb_fty d σ hG hΔ)
  | _, _, _, _, _, .subtyp_all d₁ d₂, _, σ, _, _, hG, hΔ =>
      .subtyp_all (sb_fsub d₁ σ hG hΔ) (sb_fsub d₂ σ.lift (hG.cons _) hΔ.lift)
  | _, _, _, _, _, .subtyp_mu d, _, σ, _, _, hG, hΔ =>
      .subtyp_mu (sb_nsub d σ.lift (hG.toN.consSelf _) hΔ.lift)
/-- **Fragment typing of a definition along a substitution.**  The opened rule substitutes its
premise by the recursion. -/
def sb_fdef : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {r : Path s} → {dd : Def s} →
    {D : Dec s} → FDef G₁ Δ₁ r dd D → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} →
    {Δ₂ : SCl t} → FCtxSub σ G₁ G₂ Δ₂ → ClSub σ Δ₁ Δ₂ →
    FDef G₂ Δ₂ (r.subst σ) (dd.subst σ) (D.subst σ)
  | _, _, _, _, _, _, .ty_def_typ, _, _, _, _, _, _ => .ty_def_typ
  | _, _, _, _, _, _, .ty_def_all d, _, σ, _, _, hG, hΔ => .ty_def_all (sb_fty d σ hG hΔ)
  | _, _, _, _, _, _, .ty_def_open (T := T) (r := r) (b := b) (ds := ds) ht d, _, σ, _, _, hG,
      hΔ =>
      .ty_def_open (CoPDotStore.tight_mu_subst ht σ)
        (fdefs_cast (Defs.substPath_subst ds (r.sel b) σ) (Ty.substPath_subst T (r.sel b) σ)
          (sb_fdefs d σ hG hΔ))
  | _, _, _, _, _, _, .ty_def_path d, _, σ, _, _, hG, hΔ => .ty_def_path (sb_fty d σ hG hΔ)
  | _, _, _, _, _, _, .ty_def_new_fresh ht d, _, σ, _, _, hG, hΔ =>
      .ty_def_new_fresh (CoPDotStore.tight_mu_subst ht σ)
        (sb_fdefs d σ.lift (hG.consSelf _) hΔ.lift)
/-- **Fragment typing of a definition list along a substitution.** -/
def sb_fdefs : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {r : Path s} → {ds : Defs s} →
    {T : Ty s} → FDefs G₁ Δ₁ r ds T → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} →
    {Δ₂ : SCl t} → FCtxSub σ G₁ G₂ Δ₂ → ClSub σ Δ₁ Δ₂ →
    FDefs G₂ Δ₂ (r.subst σ) (ds.subst σ) (T.subst σ)
  | _, _, _, _, _, _, .ty_defs_one d, _, σ, _, _, hG, hΔ => .ty_defs_one (sb_fdef d σ hG hΔ)
  | _, _, _, _, _, _, .ty_defs_cons d₁ d₂ h, _, σ, _, _, hG, hΔ =>
      .ty_defs_cons (sb_fdefs d₁ σ hG hΔ) (sb_fdef d₂ σ hG hΔ) (hasnt_label_subst h σ)
end

/-! ## Removal of the newest variable -/

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s}

/-! ### A variable binder -/

/-- **Any term, a path for a variable**: the path has the declared type, in the fragment. -/
def fsubst_tm {V : Ty s} {e : Tm (s,x)} {U : Ty (s,x)} (hp : FTy G Δ (.path p) V)
    (d : FTy (G.cons V) Δ.lift e U) : FTy G Δ (e.substPath p) (U.substPath p) :=
  sb_fty d (PathSubst.one p) (FCtxSub.one_cons hp) (ClSub.one Δ p)

/-- **Subtyping, a path for a variable.** -/
def fsubst_sub {V : Ty s} {S U : Ty (s,x)} (hp : FTy G Δ (.path p) V)
    (d : FSub (G.cons V) Δ.lift S U) : FSub G Δ (S.substPath p) (U.substPath p) :=
  sb_fsub d (PathSubst.one p) (FCtxSub.one_cons hp) (ClSub.one Δ p)

/-- **A definition, a path for a variable.** -/
def fsubst_def {V : Ty s} {r : Path (s,x)} {dd : Def (s,x)} {D : Dec (s,x)}
    (hp : FTy G Δ (.path p) V) (d : FDef (G.cons V) Δ.lift r dd D) :
    FDef G Δ (r.substPath p) (dd.substPath p) (D.substPath p) :=
  fdef_repath (Path.subst_one r p)
    (sb_fdef d (PathSubst.one p) (FCtxSub.one_cons hp) (ClSub.one Δ p))

/-- **A definition list, a path for a variable.** -/
def fsubst_defs {V : Ty s} {r : Path (s,x)} {ds : Defs (s,x)} {T : Ty (s,x)}
    (hp : FTy G Δ (.path p) V) (d : FDefs (G.cons V) Δ.lift r ds T) :
    FDefs G Δ (r.substPath p) (ds.substPath p) (T.substPath p) :=
  fdefs_repath (Path.subst_one r p)
    (sb_fdefs d (PathSubst.one p) (FCtxSub.one_cons hp) (ClSub.one Δ p))

/-! ### A variable binder with claims of its own -/

/-- **Any term, a path for a variable that has claims**: every claim at a path rooted at the
removed variable is present outside at the substituted path, with the substituted bounds. -/
def fsubst_tm_claims {V : Ty s} {e : Tm (s,x)} {U : Ty (s,x)}
    {N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))} (hp : FTy G Δ (.path p) V)
    (hN : ∀ (l : Path (s,x)) (A : Label) (L U : Ty (s,x)), unweaken l = none →
      N l A = some (L, U) →
      Δ (l.subst (PathSubst.one p)) A = some (L.substPath p, U.substPath p))
    (d : FTy (G.cons V) (Δ.cons N) e U) : FTy G Δ (e.substPath p) (U.substPath p) :=
  sb_fty d (PathSubst.one p) (FCtxSub.one_cons hp) (ClSub.one_cons Δ N p hN)

/-- **A definition list, a path for a variable that has claims.** -/
def fsubst_defs_claims {V : Ty s} {r : Path (s,x)} {ds : Defs (s,x)} {T : Ty (s,x)}
    {N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))} (hp : FTy G Δ (.path p) V)
    (hN : ∀ (l : Path (s,x)) (A : Label) (L U : Ty (s,x)), unweaken l = none →
      N l A = some (L, U) →
      Δ (l.subst (PathSubst.one p)) A = some (L.substPath p, U.substPath p))
    (d : FDefs (G.cons V) (Δ.cons N) r ds T) :
    FDefs G Δ (r.substPath p) (ds.substPath p) (T.substPath p) :=
  fdefs_repath (Path.subst_one r p)
    (sb_fdefs d (PathSubst.one p) (FCtxSub.one_cons hp) (ClSub.one_cons Δ N p hN))

/-! ### A precise self binder -/

/-- **Any term, a path for a precise self**: the path is at the recursive type. -/
def fsubst_self_tm {W : Ty (s,x)} {e : Tm (s,x)} {U : Ty (s,x)}
    (hp : FTy G Δ (.path p) (.mu W)) (d : FTy (G.consSelf W) Δ.lift e U) :
    FTy G Δ (e.substPath p) (U.substPath p) :=
  sb_fty d (PathSubst.one p) (FCtxSub.one_self (.ty_rec_elim hp)) (ClSub.one Δ p)

/-- **Subtyping, a path for a precise self.** -/
def fsubst_self_sub {W : Ty (s,x)} {S U : Ty (s,x)} (hp : FTy G Δ (.path p) (.mu W))
    (d : FSub (G.consSelf W) Δ.lift S U) : FSub G Δ (S.substPath p) (U.substPath p) :=
  sb_fsub d (PathSubst.one p) (FCtxSub.one_self (.ty_rec_elim hp)) (ClSub.one Δ p)

/-- **A definition, a path for a precise self.** -/
def fsubst_self_def {W : Ty (s,x)} {r : Path (s,x)} {dd : Def (s,x)} {D : Dec (s,x)}
    (hp : FTy G Δ (.path p) (.mu W)) (d : FDef (G.consSelf W) Δ.lift r dd D) :
    FDef G Δ (r.substPath p) (dd.substPath p) (D.substPath p) :=
  fdef_repath (Path.subst_one r p)
    (sb_fdef d (PathSubst.one p) (FCtxSub.one_self (.ty_rec_elim hp)) (ClSub.one Δ p))

/-- **A definition list, a path for a precise self.** -/
def fsubst_self_defs {W : Ty (s,x)} {r : Path (s,x)} {ds : Defs (s,x)} {T : Ty (s,x)}
    (hp : FTy G Δ (.path p) (.mu W)) (d : FDefs (G.consSelf W) Δ.lift r ds T) :
    FDefs G Δ (r.substPath p) (ds.substPath p) (T.substPath p) :=
  fdefs_repath (Path.subst_one r p)
    (sb_fdefs d (PathSubst.one p) (FCtxSub.one_self (.ty_rec_elim hp)) (ClSub.one Δ p))

/-! ## Opening definitions at a path -/

/-- **The definitions of a literal, opened at a path**: from `p : μ(z. W)` and the definitions
under the precise self at `W`, the opened definitions at `p`, in the fragment.  No condition on
the derivation of the definitions. -/
def fopen_defs {W : Ty (s,x)} {ds : Defs (s,x)} (hp : FTy G Δ (.path p) (.mu W))
    (d : FDefs (G.consSelf W) Δ.lift (.var .here) ds W) :
    FDefs G Δ p (ds.substPath p) (W.substPath p) :=
  sb_fdefs d (PathSubst.one p) (FCtxSub.one_self (.ty_rec_elim hp)) (ClSub.one Δ p)

/-- **The opened rule from the premise of the fresh-self rule**: when the path `r.b` of a
stored literal has the recursive type, the definitions typed under a fresh self give the
premise of the opened rule. -/
def fdef_open_of_self {r : Path s} {b : Label} {W : Ty (s,x)} {ds : Defs (s,x)}
    (ht : (Ty.mu W).tight = true) (hp : FTy G Δ (.path (r.sel b)) (.mu W))
    (d : FDefs (G.consSelf W) Δ.lift (.var .here) ds W) :
    FDef G Δ r (.trm b (.defv (.new W ds))) (.trm b (.mu W)) :=
  .ty_def_open ht (fopen_defs hp d)

end

end OpenedSubst

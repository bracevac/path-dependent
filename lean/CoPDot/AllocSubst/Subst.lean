import AllocSubst.Paths

/-!
# Substitution of paths in the outer judgments (GDOT-40, new)

A theorem about the outer judgments `GTy`, `GSub`, `GDef`, `GDefs` of `OpenedAlloc/Rules.lean`
(accepted, unchanged).  No rule is added, and the fragment is unchanged.

**The statement.**  A path substitution `σ : PathSubst s t` carries a derivation of any of the
four outer judgments over `G₁; Δ₁` to a derivation of the substituted sequent over `G₂; Δ₂`,
under two conditions:

```text
GCtxSub σ G₁ G₂ Δ₂     G₂; Δ₂ ⊢G σ y : (G₁.lookup y)[σ]             in the outer judgment, every y
ClSub   σ Δ₁ Δ₂        Δ₁ q A = some (L, U)  ⟹  Δ₂ (q[σ]) A = some (L[σ], U[σ])
```

* `sb_gty`: a term at its type.  `sb_gsub`: subtyping.  `sb_gdef`: a definition, with its index
  path and declaration.  `sb_gdefs`: a definition list, with its index path and type.

There is **no other hypothesis**: no pDOT typing of the images, no exclusion of the allocation
rule or of the opened rule, no assumed substituted premise, no annotation.  An image may be
typed through a claim.

**The cases**, by one recursion on the derivation.  Every constructor is kept.  Those of the
fragment are as in GDOT-38.  The two interfaces:

* **The opened rule** `ty_def_open`.  Its premise is a derivation of the frozen fragment.  The
  accepted `OpenedSubst.sb_fdefs` (GDOT-38) carries it, and asks for the images typed **in the
  fragment**: `hG.toF`, each outer typing of an image translated to a fragment typing of that
  path (`toF`).  The premise stays in the fragment.  Then the opening equations
  (`Defs.substPath_subst`, `Ty.substPath_subst`) and tightness (`tight_mu_subst`).
* **The allocation rule** `ty_let_tree`, with the tree `M`:
  * the tree is substituted: `M.subst σ`;
  * the tree premise by the accepted `TermSubst.sb_tree` (GDOT-31), between the levels
    `s.length` and `t.length`, with `LvSub.outer σ`, which holds for every substitution of the
    outer scope: under the root self the lifted substitution sends the root self to the root
    self and every older variable to a path rooted below the new boundary;
  * the claim environments of the definitions and of the continuation by `clSub_cons_tree`:
    the claims of `M` go to the claims of `M.subst σ`;
  * the definitions by the recursion under the precise self, and the continuation by the
    recursion under the allocation variable, both at the lifted substitution, with the images
    weakened into the environment that has the claims of the substituted tree
    (`GCtxSub.consSelfN`, `GCtxSub.consN`);
  * the result type of the continuation, weakened: `weaken_subst`.

**Recursive subtyping** keeps its accepted premise in avoiding mode: the accepted `sb_nsub`,
with the images in avoiding mode with nothing avoided (`GCtxSub.toN`) under the avoided self on
both sides (`NCtxSub.consSelf`).

**Removal of the newest variable.**

* a variable binder with the lifted claims, `p : V` in the outer judgment: `gsubst_tm`,
  `gsubst_sub`, `gsubst_def`, `gsubst_defs`.  No other premise;
* a variable binder with claims of its own (`Δ.cons N`): `gsubst_tm_claims`,
  `gsubst_defs_claims`, with the hypothesis of the accepted `ClSub.one_cons` on `N`;
* a precise self binder with `p : μ(z. W)`: `gsubst_self_tm`, `gsubst_self_sub`,
  `gsubst_self_def`, `gsubst_self_defs`;
* `gopen_defs`: the definitions of a literal, opened at a path of its recursive type.
-/

namespace AllocSubst

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Repl)
open SealSource
open SrcSubst (CtxSub NCtxSub ClSub weaken_subst sb_nsub)
open TermSubst (hasnt_label_subst clSub_cons_tree sb_tree LvSub)
open OpenedRec
open OpenedSubst
open OpenedAlloc

/-! ## The transport -/

mutual
/-- **Outer typing of any term along a substitution.** -/
def sb_gty : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {e : Tm s} → {U : Ty s} →
    GTy G₁ Δ₁ e U → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} →
    GCtxSub σ G₁ G₂ Δ₂ → ClSub σ Δ₁ Δ₂ → GTy G₂ Δ₂ (e.subst σ) (U.subst σ)
  | _, _, _, _, _, .ty_var h, _, σ, _, _, hG, _ =>
      gretype (congrArg (fun T => T.subst σ) h) (hG _)
  | _, _, _, _, _, .ty_all_intro d, _, σ, _, _, hG, hΔ =>
      .ty_all_intro (sb_gty d σ.lift (hG.cons _) hΔ.lift)
  | _, _, _, _, _, .ty_all_elim (q := q) (T := T) d₁ d₂, _, σ, _, _, hG, hΔ =>
      gretype (Ty.substPath_subst T q σ).symm
        (.ty_all_elim (T := T.subst σ.lift) (sb_gty d₁ σ hG hΔ) (sb_gty d₂ σ hG hΔ))
  | _, _, _, _, _, .ty_new_intro d, _, σ, _, _, hG, hΔ =>
      .ty_new_intro (sb_gdefs d σ.lift (hG.consSelf _) hΔ.lift)
  | _, _, _, _, _, .ty_new_elim d, _, σ, _, _, hG, hΔ => .ty_new_elim (sb_gty d σ hG hΔ)
  | _, _, _, _, _, .ty_rcd_intro d, _, σ, _, _, hG, hΔ => .ty_rcd_intro (sb_gty d σ hG hΔ)
  | _, _, _, _, _, .ty_let (U := U) d₁ d₂, _, σ, _, _, hG, hΔ =>
      .ty_let (sb_gty d₁ σ hG hΔ)
        (gretype (weaken_subst U σ) (sb_gty d₂ σ.lift (hG.cons _) hΔ.lift))
  | _, _, _, _, _, .ty_sngl d₁ d₂, _, σ, _, _, hG, hΔ =>
      .ty_sngl (sb_gty d₁ σ hG hΔ) (sb_gty d₂ σ hG hΔ)
  | _, _, _, _, _, .ty_path_elim d₁ d₂, _, σ, _, _, hG, hΔ =>
      .ty_path_elim (sb_gty d₁ σ hG hΔ) (sb_gty d₂ σ hG hΔ)
  | _, _, _, _, _, .ty_rec_intro (p := p) (T := T) d, _, σ, _, _, hG, hΔ =>
      .ty_rec_intro (gretype (Ty.substPath_subst T p σ) (sb_gty d σ hG hΔ))
  | _, _, _, _, _, .ty_rec_elim (p := p) (T := T) d, _, σ, _, _, hG, hΔ =>
      gretype (Ty.substPath_subst T p σ).symm
        (.ty_rec_elim (T := T.subst σ.lift) (sb_gty d σ hG hΔ))
  | _, _, _, _, _, .ty_and_intro d₁ d₂, _, σ, _, _, hG, hΔ =>
      .ty_and_intro (sb_gty d₁ σ hG hΔ) (sb_gty d₂ σ hG hΔ)
  | _, _, _, _, _, .ty_sub d₁ d₂, _, σ, _, _, hG, hΔ =>
      .ty_sub (sb_gty d₁ σ hG hΔ) (sb_gsub d₂ σ hG hΔ)
  | _, _, _, _, _, .ty_claim h, _, _, _, _, _, hΔ => .ty_claim (hΔ _ _ _ _ h)
  | _, _, _, _, _, .ty_let_tree (U := U) M dd dt du, _, σ, _, _, hG, hΔ =>
      .ty_let_tree (M.subst σ)
        (sb_gdefs dd σ.lift (hG.consSelfN _ _) (clSub_cons_tree hΔ M))
        (sb_tree dt σ hΔ (LvSub.outer σ _ _ _) (Nat.le_refl _))
        (gretype (weaken_subst U σ)
          (sb_gty du σ.lift (hG.consN _ _) (clSub_cons_tree hΔ M)))
/-- **Outer subtyping along a substitution.** -/
def sb_gsub : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {S U : Ty s} →
    GSub G₁ Δ₁ S U → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} →
    GCtxSub σ G₁ G₂ Δ₂ → ClSub σ Δ₁ Δ₂ → GSub G₂ Δ₂ (S.subst σ) (U.subst σ)
  | _, _, _, _, _, .subtyp_top, _, _, _, _, _, _ => .subtyp_top
  | _, _, _, _, _, .subtyp_bot, _, _, _, _, _, _ => .subtyp_bot
  | _, _, _, _, _, .subtyp_refl, _, _, _, _, _, _ => .subtyp_refl
  | _, _, _, _, _, .subtyp_trans d₁ d₂, _, σ, _, _, hG, hΔ =>
      .subtyp_trans (sb_gsub d₁ σ hG hΔ) (sb_gsub d₂ σ hG hΔ)
  | _, _, _, _, _, .subtyp_and11, _, _, _, _, _, _ => .subtyp_and11
  | _, _, _, _, _, .subtyp_and12, _, _, _, _, _, _ => .subtyp_and12
  | _, _, _, _, _, .subtyp_and2 d₁ d₂, _, σ, _, _, hG, hΔ =>
      .subtyp_and2 (sb_gsub d₁ σ hG hΔ) (sb_gsub d₂ σ hG hΔ)
  | _, _, _, _, _, .subtyp_fld d, _, σ, _, _, hG, hΔ => .subtyp_fld (sb_gsub d σ hG hΔ)
  | _, _, _, _, _, .subtyp_typ d₁ d₂, _, σ, _, _, hG, hΔ =>
      .subtyp_typ (sb_gsub d₁ σ hG hΔ) (sb_gsub d₂ σ hG hΔ)
  | _, _, _, _, _, .subtyp_sngl_pq dp dq r, _, σ, _, _, hG, hΔ =>
      .subtyp_sngl_pq (sb_gty dp σ hG hΔ) (sb_gty dq σ hG hΔ) (r.subst σ)
  | _, _, _, _, _, .subtyp_sngl_qp dp dq r, _, σ, _, _, hG, hΔ =>
      .subtyp_sngl_qp (sb_gty dp σ hG hΔ) (sb_gty dq σ hG hΔ) (r.subst σ)
  | _, _, _, _, _, .subtyp_sel2 d, _, σ, _, _, hG, hΔ => .subtyp_sel2 (sb_gty d σ hG hΔ)
  | _, _, _, _, _, .subtyp_sel1 d, _, σ, _, _, hG, hΔ => .subtyp_sel1 (sb_gty d σ hG hΔ)
  | _, _, _, _, _, .subtyp_all d₁ d₂, _, σ, _, _, hG, hΔ =>
      .subtyp_all (sb_gsub d₁ σ hG hΔ) (sb_gsub d₂ σ.lift (hG.cons _) hΔ.lift)
  | _, _, _, _, _, .subtyp_mu d, _, σ, _, _, hG, hΔ =>
      .subtyp_mu (sb_nsub d σ.lift (hG.toN.consSelf _) hΔ.lift)
/-- **Outer typing of a definition along a substitution.**  The opened rule carries its
fragment premise by the accepted substitution theorem of the fragment. -/
def sb_gdef : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {r : Path s} → {dd : Def s} →
    {D : Dec s} → GDef G₁ Δ₁ r dd D → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} →
    {Δ₂ : SCl t} → GCtxSub σ G₁ G₂ Δ₂ → ClSub σ Δ₁ Δ₂ →
    GDef G₂ Δ₂ (r.subst σ) (dd.subst σ) (D.subst σ)
  | _, _, _, _, _, _, .ty_def_typ, _, _, _, _, _, _ => .ty_def_typ
  | _, _, _, _, _, _, .ty_def_all d, _, σ, _, _, hG, hΔ => .ty_def_all (sb_gty d σ hG hΔ)
  | _, _, _, _, _, _, .ty_def_open (T := T) (r := r) (b := b) (ds := ds) ht d, _, σ, _, _, hG,
      hΔ =>
      .ty_def_open (CoPDotStore.tight_mu_subst ht σ)
        (fdefs_cast (Defs.substPath_subst ds (r.sel b) σ) (Ty.substPath_subst T (r.sel b) σ)
          (sb_fdefs d σ hG.toF hΔ))
  | _, _, _, _, _, _, .ty_def_path d, _, σ, _, _, hG, hΔ => .ty_def_path (sb_gty d σ hG hΔ)
  | _, _, _, _, _, _, .ty_def_new_fresh ht d, _, σ, _, _, hG, hΔ =>
      .ty_def_new_fresh (CoPDotStore.tight_mu_subst ht σ)
        (sb_gdefs d σ.lift (hG.consSelf _) hΔ.lift)
/-- **Outer typing of a definition list along a substitution.** -/
def sb_gdefs : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {r : Path s} → {ds : Defs s} →
    {T : Ty s} → GDefs G₁ Δ₁ r ds T → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} →
    {Δ₂ : SCl t} → GCtxSub σ G₁ G₂ Δ₂ → ClSub σ Δ₁ Δ₂ →
    GDefs G₂ Δ₂ (r.subst σ) (ds.subst σ) (T.subst σ)
  | _, _, _, _, _, _, .ty_defs_one d, _, σ, _, _, hG, hΔ => .ty_defs_one (sb_gdef d σ hG hΔ)
  | _, _, _, _, _, _, .ty_defs_cons d₁ d₂ h, _, σ, _, _, hG, hΔ =>
      .ty_defs_cons (sb_gdefs d₁ σ hG hΔ) (sb_gdef d₂ σ hG hΔ) (hasnt_label_subst h σ)
end

/-! ## Removal of the newest variable -/

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s}

/-! ### A variable binder -/

/-- **Any term, a path for a variable**: the path has the declared type, in the outer
judgment. -/
def gsubst_tm {V : Ty s} {e : Tm (s,x)} {U : Ty (s,x)} (hp : GTy G Δ (.path p) V)
    (d : GTy (G.cons V) Δ.lift e U) : GTy G Δ (e.substPath p) (U.substPath p) :=
  sb_gty d (PathSubst.one p) (GCtxSub.one_cons hp) (ClSub.one Δ p)

/-- **Subtyping, a path for a variable.** -/
def gsubst_sub {V : Ty s} {S U : Ty (s,x)} (hp : GTy G Δ (.path p) V)
    (d : GSub (G.cons V) Δ.lift S U) : GSub G Δ (S.substPath p) (U.substPath p) :=
  sb_gsub d (PathSubst.one p) (GCtxSub.one_cons hp) (ClSub.one Δ p)

/-- **A definition, a path for a variable.** -/
def gsubst_def {V : Ty s} {r : Path (s,x)} {dd : Def (s,x)} {D : Dec (s,x)}
    (hp : GTy G Δ (.path p) V) (d : GDef (G.cons V) Δ.lift r dd D) :
    GDef G Δ (r.substPath p) (dd.substPath p) (D.substPath p) :=
  gdef_repath (Path.subst_one r p)
    (sb_gdef d (PathSubst.one p) (GCtxSub.one_cons hp) (ClSub.one Δ p))

/-- **A definition list, a path for a variable.** -/
def gsubst_defs {V : Ty s} {r : Path (s,x)} {ds : Defs (s,x)} {T : Ty (s,x)}
    (hp : GTy G Δ (.path p) V) (d : GDefs (G.cons V) Δ.lift r ds T) :
    GDefs G Δ (r.substPath p) (ds.substPath p) (T.substPath p) :=
  gdefs_repath (Path.subst_one r p)
    (sb_gdefs d (PathSubst.one p) (GCtxSub.one_cons hp) (ClSub.one Δ p))

/-! ### A variable binder with claims of its own -/

/-- **Any term, a path for a variable that has claims**: every claim at a path rooted at the
removed variable is present outside at the substituted path, with the substituted bounds. -/
def gsubst_tm_claims {V : Ty s} {e : Tm (s,x)} {U : Ty (s,x)}
    {N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))} (hp : GTy G Δ (.path p) V)
    (hN : ∀ (l : Path (s,x)) (A : Label) (L U : Ty (s,x)), unweaken l = none →
      N l A = some (L, U) →
      Δ (l.subst (PathSubst.one p)) A = some (L.substPath p, U.substPath p))
    (d : GTy (G.cons V) (Δ.cons N) e U) : GTy G Δ (e.substPath p) (U.substPath p) :=
  sb_gty d (PathSubst.one p) (GCtxSub.one_cons hp) (ClSub.one_cons Δ N p hN)

/-- **A definition list, a path for a variable that has claims.** -/
def gsubst_defs_claims {V : Ty s} {r : Path (s,x)} {ds : Defs (s,x)} {T : Ty (s,x)}
    {N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))} (hp : GTy G Δ (.path p) V)
    (hN : ∀ (l : Path (s,x)) (A : Label) (L U : Ty (s,x)), unweaken l = none →
      N l A = some (L, U) →
      Δ (l.subst (PathSubst.one p)) A = some (L.substPath p, U.substPath p))
    (d : GDefs (G.cons V) (Δ.cons N) r ds T) :
    GDefs G Δ (r.substPath p) (ds.substPath p) (T.substPath p) :=
  gdefs_repath (Path.subst_one r p)
    (sb_gdefs d (PathSubst.one p) (GCtxSub.one_cons hp) (ClSub.one_cons Δ N p hN))

/-! ### A precise self binder -/

/-- **Any term, a path for a precise self**: the path is at the recursive type. -/
def gsubst_self_tm {W : Ty (s,x)} {e : Tm (s,x)} {U : Ty (s,x)}
    (hp : GTy G Δ (.path p) (.mu W)) (d : GTy (G.consSelf W) Δ.lift e U) :
    GTy G Δ (e.substPath p) (U.substPath p) :=
  sb_gty d (PathSubst.one p) (GCtxSub.one_self (.ty_rec_elim hp)) (ClSub.one Δ p)

/-- **Subtyping, a path for a precise self.** -/
def gsubst_self_sub {W : Ty (s,x)} {S U : Ty (s,x)} (hp : GTy G Δ (.path p) (.mu W))
    (d : GSub (G.consSelf W) Δ.lift S U) : GSub G Δ (S.substPath p) (U.substPath p) :=
  sb_gsub d (PathSubst.one p) (GCtxSub.one_self (.ty_rec_elim hp)) (ClSub.one Δ p)

/-- **A definition, a path for a precise self.** -/
def gsubst_self_def {W : Ty (s,x)} {r : Path (s,x)} {dd : Def (s,x)} {D : Dec (s,x)}
    (hp : GTy G Δ (.path p) (.mu W)) (d : GDef (G.consSelf W) Δ.lift r dd D) :
    GDef G Δ (r.substPath p) (dd.substPath p) (D.substPath p) :=
  gdef_repath (Path.subst_one r p)
    (sb_gdef d (PathSubst.one p) (GCtxSub.one_self (.ty_rec_elim hp)) (ClSub.one Δ p))

/-- **A definition list, a path for a precise self.** -/
def gsubst_self_defs {W : Ty (s,x)} {r : Path (s,x)} {ds : Defs (s,x)} {T : Ty (s,x)}
    (hp : GTy G Δ (.path p) (.mu W)) (d : GDefs (G.consSelf W) Δ.lift r ds T) :
    GDefs G Δ (r.substPath p) (ds.substPath p) (T.substPath p) :=
  gdefs_repath (Path.subst_one r p)
    (sb_gdefs d (PathSubst.one p) (GCtxSub.one_self (.ty_rec_elim hp)) (ClSub.one Δ p))

/-! ## Opening definitions at a path -/

/-- **The definitions of a literal, opened at a path**: from `p : μ(z. W)` and the definitions
under the precise self at `W`, in the outer judgment, the opened definitions at `p`. -/
def gopen_defs {W : Ty (s,x)} {ds : Defs (s,x)} (hp : GTy G Δ (.path p) (.mu W))
    (d : GDefs (G.consSelf W) Δ.lift (.var .here) ds W) :
    GDefs G Δ p (ds.substPath p) (W.substPath p) :=
  sb_gdefs d (PathSubst.one p) (GCtxSub.one_self (.ty_rec_elim hp)) (ClSub.one Δ p)

end

end AllocSubst

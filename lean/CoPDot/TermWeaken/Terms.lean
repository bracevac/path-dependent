import TermWeaken.PDot
import TermWeaken.Trees

/-!
# Renaming and weakening of source typing for every term and definition (GDOT-30, new)

A theorem about the accepted source judgment.  No rule is added.

**The statement.**  A renaming `ρ : Rename s t` carries a derivation of `STy` **for any term**,
of `SDef` or of `SDefs` over `G₁; Δ₁` to a derivation of the renamed sequent over `G₂; Δ₂`, when
the two conditions of GDOT-28 hold:

```text
CtxRen ρ G₁ G₂     G₂.lookup (ρ y) = (G₁.lookup y).rename ρ                              for every y
ClRen  ρ Δ₁ Δ₂     Δ₁ p A = some (L, U)  ⟹  Δ₂ (p.rename ρ) A = some (L.rename ρ, U.rename ρ)
```

There is **no condition on levels** in this statement.  The tree rules need one for their
justification-mode premises, from the length of the scope of the rule to the length of the
renamed scope, under the self of the literal; `LvRen.outer` proves it for every renaming.

**The cases**, by recursion on the derivation.

* Paths: as in GDOT-28.  Subtyping premises: the accepted `rn_sub`.
* `ty_all_intro`, `ty_let`: the renaming is lifted under the parameter and under the bound
  variable, with the lifted claims.  `ty_all_elim`: `open_rename`.
* `ty_new_intro`, `ty_def_new_fresh`: the definitions under the self, at the lifted renaming,
  with the lifted claims; tightness by the accepted `tight_mu_rename`.
* **`ty_let_tree`, `ty_new_pub`**: the tree is the renamed tree `M.subst (PathSubst.ofRename ρ)`.
  The definitions are transported at the lifted renaming with the claim condition
  `clRen_cons_tree`, between the claims of the tree and the claims of the renamed tree.  The
  tree premise is `rn_tree`, from `s.length` to `t.length`, with `LvRen.outer ρ`.  The
  continuation, or the typing of the allocation variable, is transported at the lifted renaming
  with the same claim condition; its context has the renamed recursive type.
* **`ty_def_new`**: its premise is a derivation of the pinned pDOT judgment for the definitions
  opened at the path of the literal.  It is transported by `prn_defs` of
  `TermWeaken/PDot.lean`, and identified with the opened renamed definitions.
* `ty_defs_cons`: the label of the new definition is not defined by the renamed list.

**Weakening.**  The instances at `Rename.succ`, under a new variable `G.cons V` with any claims
`N`, and under a new self `G.consSelf W`: `weaken_tm`, `weaken_def`, `weaken_defs`,
`weaken_self_tm`, `weaken_self_def`, `weaken_self_defs`.

**Scope.**  The source judgment for terms, definitions and lists of definitions, with its tree
and pDOT premises.  For every renaming that satisfies the two conditions; they are proved for
the insertion of a binder and under binders in GDOT-28.  Not: substitution of a path for a
variable in terms, definitions or trees; certificates; machine states.
-/

namespace TermWeaken

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Repl)
open SealSource
open SrcWeaken
open NestedRel (retype)

/-! ## The transport -/

mutual
/-- **Source typing of any term along a renaming.** -/
def rn_tm : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {e : Tm s} → {U : Ty s} →
    STy G₁ Δ₁ e U → {t : Sig} → (ρ : Rename s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} →
    CtxRen ρ G₁ G₂ → ClRen ρ Δ₁ Δ₂ → STy G₂ Δ₂ (e.rename ρ) (U.rename ρ)
  | _, _, _, _, _, .ty_var h, _, ρ, _, _, hG, _ =>
      .ty_var ((hG _).trans (congrArg (fun T => T.rename ρ) h))
  | _, _, _, _, _, .ty_all_intro d, _, ρ, _, _, hG, hΔ =>
      .ty_all_intro (rn_tm d ρ.lift (hG.cons _) hΔ.lift)
  | _, _, _, _, _, .ty_all_elim (q := q) (T := T) d₁ d₂, _, ρ, _, _, hG, hΔ =>
      retype (open_rename T q ρ).symm
        (.ty_all_elim (T := T.rename ρ.lift) (rn_tm d₁ ρ hG hΔ) (rn_tm d₂ ρ hG hΔ))
  | _, _, _, _, _, .ty_new_intro d, _, ρ, _, _, hG, hΔ =>
      .ty_new_intro (rn_defs d ρ.lift (hG.consSelf _) hΔ.lift)
  | _, _, _, _, _, .ty_new_elim d, _, ρ, _, _, hG, hΔ => .ty_new_elim (rn_tm d ρ hG hΔ)
  | _, _, _, _, _, .ty_rcd_intro d, _, ρ, _, _, hG, hΔ => .ty_rcd_intro (rn_tm d ρ hG hΔ)
  | _, _, _, _, _, .ty_let (U := U) d₁ d₂, _, ρ, _, _, hG, hΔ =>
      .ty_let (rn_tm d₁ ρ hG hΔ)
        (retype (weaken_rename U ρ) (rn_tm d₂ ρ.lift (hG.cons _) hΔ.lift))
  | _, _, _, _, _, .ty_sngl d₁ d₂, _, ρ, _, _, hG, hΔ =>
      .ty_sngl (rn_tm d₁ ρ hG hΔ) (rn_tm d₂ ρ hG hΔ)
  | _, _, _, _, _, .ty_path_elim d₁ d₂, _, ρ, _, _, hG, hΔ =>
      .ty_path_elim (rn_tm d₁ ρ hG hΔ) (rn_tm d₂ ρ hG hΔ)
  | _, _, _, _, _, .ty_rec_intro (p := p) (T := T) d, _, ρ, _, _, hG, hΔ =>
      .ty_rec_intro (retype (open_rename T p ρ) (rn_tm d ρ hG hΔ))
  | _, _, _, _, _, .ty_rec_elim (p := p) (T := T) d, _, ρ, _, _, hG, hΔ =>
      retype (open_rename T p ρ).symm (.ty_rec_elim (T := T.rename ρ.lift) (rn_tm d ρ hG hΔ))
  | _, _, _, _, _, .ty_and_intro d₁ d₂, _, ρ, _, _, hG, hΔ =>
      .ty_and_intro (rn_tm d₁ ρ hG hΔ) (rn_tm d₂ ρ hG hΔ)
  | _, _, _, _, _, .ty_sub d₁ d₂, _, ρ, _, _, hG, hΔ =>
      .ty_sub (rn_tm d₁ ρ hG hΔ) (rn_sub d₂ ρ hG hΔ)
  | _, _, _, _, _, .ty_claim h, _, _, _, _, _, hΔ => .ty_claim (hΔ _ _ _ _ h)
  | _, _, _, _, _, .ty_let_tree (U := U) M dd dt du, _, ρ, _, _, hG, hΔ =>
      .ty_let_tree (M.subst (PathSubst.ofRename ρ))
        (rn_defs dd ρ.lift (hG.consSelf _) (clRen_cons_tree hΔ M))
        (rn_tree dt ρ hG hΔ (LvRen.outer ρ) (Nat.le_refl _))
        (retype (weaken_rename U ρ) (rn_tm du ρ.lift (hG.cons _) (clRen_cons_tree hΔ M)))
  | _, _, _, _, _, .ty_new_pub (V := V) M dd dt dv, _, ρ, _, _, hG, hΔ =>
      .ty_new_pub (M.subst (PathSubst.ofRename ρ))
        (rn_defs dd ρ.lift (hG.consSelf _) (clRen_cons_tree hΔ M))
        (rn_tree dt ρ hG hΔ (LvRen.outer ρ) (Nat.le_refl _))
        (retype (weaken_rename V ρ) (rn_tm dv ρ.lift (hG.cons _) (clRen_cons_tree hΔ M)))
/-- **Source typing of a definition along a renaming.**  Both rules for a nested literal: the
opened one, whose premise is a pDOT derivation, and the one under a fresh self. -/
def rn_def : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {r : Path s} → {d : Def s} → {D : Dec s} →
    SDef G₁ Δ₁ r d D → {t : Sig} → (ρ : Rename s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} →
    CtxRen ρ G₁ G₂ → ClRen ρ Δ₁ Δ₂ → SDef G₂ Δ₂ (r.rename ρ) (d.rename ρ) (D.rename ρ)
  | _, _, _, _, _, _, .ty_def_typ, _, _, _, _, _, _ => .ty_def_typ
  | _, _, _, _, _, _, .ty_def_all d, _, ρ, _, _, hG, hΔ => .ty_def_all (rn_tm d ρ hG hΔ)
  | _, _, _, _, _, _, .ty_def_new (T := T) (r := r) (b := b) (ds := ds) ht d, _, ρ, _, _, hG, _ =>
      .ty_def_new (CoPDotStore.tight_mu_rename ht ρ)
        (pdefs_cast (defs_open_rename ds (r.sel b) ρ) (open_rename T (r.sel b) ρ)
          (prn_defs d ρ hG))
  | _, _, _, _, _, _, .ty_def_path d, _, ρ, _, _, hG, hΔ => .ty_def_path (rn_tm d ρ hG hΔ)
  | _, _, _, _, _, _, .ty_def_new_fresh ht d, _, ρ, _, _, hG, hΔ =>
      .ty_def_new_fresh (CoPDotStore.tight_mu_rename ht ρ)
        (rn_defs d ρ.lift (hG.consSelf _) hΔ.lift)
/-- **Source typing of a list of definitions along a renaming.** -/
def rn_defs : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {r : Path s} → {ds : Defs s} →
    {T : Ty s} → SDefs G₁ Δ₁ r ds T → {t : Sig} → (ρ : Rename s t) → {G₂ : Ctx t} →
    {Δ₂ : SCl t} → CtxRen ρ G₁ G₂ → ClRen ρ Δ₁ Δ₂ →
    SDefs G₂ Δ₂ (r.rename ρ) (ds.rename ρ) (T.rename ρ)
  | _, _, _, _, _, _, .ty_defs_one d, _, ρ, _, _, hG, hΔ => .ty_defs_one (rn_def d ρ hG hΔ)
  | _, _, _, _, _, _, .ty_defs_cons d₁ d₂ h, _, ρ, _, _, hG, hΔ =>
      .ty_defs_cons (rn_defs d₁ ρ hG hΔ) (rn_def d₂ ρ hG hΔ) (hasnt_label_rename h ρ)
end

/-! ## Weakening under a new variable -/

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- **Source typing of any term under a new variable**, declared at any `V`, with any claims
`N`. -/
def weaken_tm (V : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) {t : Tm s}
    {U : Ty s} (d : STy G Δ t U) : STy (G.cons V) (Δ.cons N) t.weaken U.weaken :=
  rn_tm d Rename.succ (CtxRen.succ_cons G V) (ClRen.succ_cons Δ N)

/-- **A definition under a new variable.** -/
def weaken_def (V : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) {r : Path s}
    {d : Def s} {D : Dec s} (h : SDef G Δ r d D) :
    SDef (G.cons V) (Δ.cons N) r.weaken d.weaken D.weaken :=
  rn_def h Rename.succ (CtxRen.succ_cons G V) (ClRen.succ_cons Δ N)

/-- **A list of definitions under a new variable.** -/
def weaken_defs (V : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) {r : Path s}
    {ds : Defs s} {T : Ty s} (h : SDefs G Δ r ds T) :
    SDefs (G.cons V) (Δ.cons N) r.weaken ds.weaken T.weaken :=
  rn_defs h Rename.succ (CtxRen.succ_cons G V) (ClRen.succ_cons Δ N)

/-! ## Weakening under a new self -/

/-- **Source typing of any term under a new self**, declared at any body `W`, with any claims
`N`. -/
def weaken_self_tm (W : Ty (s,x)) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {t : Tm s} {U : Ty s} (d : STy G Δ t U) :
    STy (G.consSelf W) (Δ.cons N) t.weaken U.weaken :=
  rn_tm d Rename.succ (CtxRen.succ_consSelf G W) (ClRen.succ_cons Δ N)

/-- **A definition under a new self.** -/
def weaken_self_def (W : Ty (s,x)) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {r : Path s} {d : Def s} {D : Dec s} (h : SDef G Δ r d D) :
    SDef (G.consSelf W) (Δ.cons N) r.weaken d.weaken D.weaken :=
  rn_def h Rename.succ (CtxRen.succ_consSelf G W) (ClRen.succ_cons Δ N)

/-- **A list of definitions under a new self.** -/
def weaken_self_defs (W : Ty (s,x)) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {r : Path s} {ds : Defs s} {T : Ty s} (h : SDefs G Δ r ds T) :
    SDefs (G.consSelf W) (Δ.cons N) r.weaken ds.weaken T.weaken :=
  rn_defs h Rename.succ (CtxRen.succ_consSelf G W) (ClRen.succ_cons Δ N)

end

end TermWeaken

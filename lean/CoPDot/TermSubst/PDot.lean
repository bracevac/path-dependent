import TermWeaken.PDot
import SrcSubst.Subst

/-!
# Substitution of paths in the pinned pDOT typing (GDOT-31, new)

The rule `SDef.ty_def_new` of the source judgment has a premise in the **pinned pDOT judgment**
`PDot.Source.DefsTy`.  A substitution theorem for the source judgment cannot be applied to it.
This module proves the substitution theorem for the four pinned judgments.  They are imported
unchanged; no rule is added.

**The statement.**  A path substitution `σ : PathSubst s t` carries a derivation of `HasTy`,
`DefTy`, `DefsTy` or `Sub` over `G₁` to a derivation of the substituted sequent over `G₂`, when

```text
PCtxSub σ G₁ G₂        G₂ ⊢ σ y : (G₁.lookup y)[σ]   in pDOT        for every y
```

a family of **pDOT derivations**, one for the image of each variable.  It is the context
condition of GDOT-29 with the pinned judgment in place of the extended one.  A derivation of the
extended judgment for an image, which may use claims or the rule for recursive types, is not a
derivation of this judgment; the converse holds (`PCtxSub.toS`, by the accepted `embed`).

**The condition under binders.**  `PCtxSub.cons`, `PCtxSub.consSelf`: the new variable is its
own image, and the image of an older variable is weakened by the pDOT renaming theorem of
GDOT-30 (`prn_ty`).

**The cases.**  All rules of the four judgments.  The pinned rule for a nested literal,
`DefTy.ty_def_new`, has its definitions and type opened at the path `r.b`: the substituted
premise is identified with the opened substituted body by the vendored `Defs.substPath_subst`
and `Ty.substPath_subst`; tightness is kept by the accepted `tight_mu_subst`; the label
condition by `hasnt_label_subst`, from the accepted `Defs.hasnt_subst` and `Def.label_subst`.

**Removal of the newest variable.**  `PCtxSub.one_cons`: from a pDOT typing `p : V`.
`PCtxSub.one_self`: from a pDOT typing `p : W[p]`.  `popen_defs`: pDOT definitions under a self,
opened at a path that pDOT types at the recursive type.

**Scope.**  A structural lemma about the pinned source judgment.  No compilation and no safety
argument is involved.
-/

namespace TermSubst

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl)
open SealSource
open SrcWeaken (CtxRen)
open SrcSubst (weaken_subst CtxSub)
open TermWeaken (pretype pdefs_cast prn_ty)

/-! ## The context condition -/

/-- **Contexts, pinned pDOT judgment**: the image of every variable has the substituted
declaration of the variable, by a pDOT derivation in the target context. -/
def PCtxSub {s t : Sig} (σ : PathSubst s t) (G₁ : Ctx s) (G₂ : Ctx t) : Type :=
  (y : BVar s .var) → HasTy G₂ (.path (σ.var y)) ((G₁.lookup y).subst σ)

section
variable {s t : Sig} {σ : PathSubst s t}

/-- Under the same variable binder: the images of the older variables are weakened in pDOT. -/
def PCtxSub.cons {G₁ : Ctx s} {G₂ : Ctx t} (h : PCtxSub σ G₁ G₂) (S : Ty s) :
    PCtxSub σ.lift (G₁.cons S) (G₂.cons (S.subst σ)) := fun y =>
  match y with
  | .here => pretype (weaken_subst S σ).symm (.ty_var rfl)
  | .there y' =>
      pretype (weaken_subst (G₁.lookup y') σ).symm
        (prn_ty (h y') Rename.succ (CtxRen.succ_cons G₂ (S.subst σ)))

/-- Under the same self binder. -/
def PCtxSub.consSelf {G₁ : Ctx s} {G₂ : Ctx t} (h : PCtxSub σ G₁ G₂) (T : Ty (s,x)) :
    PCtxSub σ.lift (G₁.consSelf T) (G₂.consSelf (T.subst σ.lift)) := fun y =>
  match y with
  | .here => .ty_var rfl
  | .there y' =>
      pretype (weaken_subst (G₁.lookup y') σ).symm
        (prn_ty (h y') Rename.succ (CtxRen.succ_consSelf G₂ (T.subst σ.lift)))

/-- **A pDOT typing of the images is an extended typing of the images**, at every claim
environment: the accepted embedding. -/
def PCtxSub.toS {G₁ : Ctx s} {G₂ : Ctx t} (h : PCtxSub σ G₁ G₂) (Δ₂ : SCl t) :
    CtxSub σ G₁ G₂ Δ₂ := fun y => embed (h y) Δ₂

end

/-- A label that a list does not define is not defined by the substituted list. -/
theorem hasnt_label_subst {s t : Sig} {ds : Defs s} {d : Def s} (h : ds.hasnt d.label)
    (σ : PathSubst s t) : (ds.subst σ).hasnt (d.subst σ).label := by
  rw [CoPDotStore.Def.label_subst]
  exact CoPDotStore.Defs.hasnt_subst h σ

/-! ## The transport -/

mutual
/-- **pDOT typing of a term along a substitution.** -/
def psb_ty : {s : Sig} → {G₁ : Ctx s} → {e : Tm s} → {U : Ty s} → HasTy G₁ e U →
    {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} → PCtxSub σ G₁ G₂ →
    HasTy G₂ (e.subst σ) (U.subst σ)
  | _, _, _, _, .ty_var h, _, σ, _, hP => pretype (congrArg (fun T => T.subst σ) h) (hP _)
  | _, _, _, _, .ty_all_intro d, _, σ, _, hP => .ty_all_intro (psb_ty d σ.lift (hP.cons _))
  | _, _, _, _, .ty_all_elim (q := q) (T := T) d₁ d₂, _, σ, _, hP =>
      pretype (Ty.substPath_subst T q σ).symm
        (.ty_all_elim (T := T.subst σ.lift) (psb_ty d₁ σ hP) (psb_ty d₂ σ hP))
  | _, _, _, _, .ty_new_intro d, _, σ, _, hP =>
      .ty_new_intro (psb_defs d σ.lift (hP.consSelf _))
  | _, _, _, _, .ty_new_elim d, _, σ, _, hP => .ty_new_elim (psb_ty d σ hP)
  | _, _, _, _, .ty_rcd_intro d, _, σ, _, hP => .ty_rcd_intro (psb_ty d σ hP)
  | _, _, _, _, .ty_let (U := U) d₁ d₂, _, σ, _, hP =>
      .ty_let (psb_ty d₁ σ hP) (pretype (weaken_subst U σ) (psb_ty d₂ σ.lift (hP.cons _)))
  | _, _, _, _, .ty_sngl d₁ d₂, _, σ, _, hP => .ty_sngl (psb_ty d₁ σ hP) (psb_ty d₂ σ hP)
  | _, _, _, _, .ty_path_elim d₁ d₂, _, σ, _, hP =>
      .ty_path_elim (psb_ty d₁ σ hP) (psb_ty d₂ σ hP)
  | _, _, _, _, .ty_rec_intro (p := p) (T := T) d, _, σ, _, hP =>
      .ty_rec_intro (pretype (Ty.substPath_subst T p σ) (psb_ty d σ hP))
  | _, _, _, _, .ty_rec_elim (p := p) (T := T) d, _, σ, _, hP =>
      pretype (Ty.substPath_subst T p σ).symm
        (.ty_rec_elim (T := T.subst σ.lift) (psb_ty d σ hP))
  | _, _, _, _, .ty_and_intro d₁ d₂, _, σ, _, hP =>
      .ty_and_intro (psb_ty d₁ σ hP) (psb_ty d₂ σ hP)
  | _, _, _, _, .ty_sub d₁ d₂, _, σ, _, hP => .ty_sub (psb_ty d₁ σ hP) (psb_sub d₂ σ hP)
/-- **pDOT typing of a definition along a substitution.**  The rule for a nested literal has its
premise opened at the path of the literal. -/
def psb_def : {s : Sig} → {G₁ : Ctx s} → {r : Path s} → {d : Def s} → {D : Dec s} →
    DefTy G₁ r d D → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} → PCtxSub σ G₁ G₂ →
    DefTy G₂ (r.subst σ) (d.subst σ) (D.subst σ)
  | _, _, _, _, _, .ty_def_typ, _, _, _, _ => .ty_def_typ
  | _, _, _, _, _, .ty_def_all d, _, σ, _, hP => .ty_def_all (psb_ty d σ hP)
  | _, _, _, _, _, .ty_def_new (T := T) (r := r) (b := b) (ds := ds) ht d, _, σ, _, hP =>
      .ty_def_new (CoPDotStore.tight_mu_subst ht σ)
        (pdefs_cast (Defs.substPath_subst ds (r.sel b) σ) (Ty.substPath_subst T (r.sel b) σ)
          (psb_defs d σ hP))
  | _, _, _, _, _, .ty_def_path d, _, σ, _, hP => .ty_def_path (psb_ty d σ hP)
/-- **pDOT typing of a list of definitions along a substitution.** -/
def psb_defs : {s : Sig} → {G₁ : Ctx s} → {r : Path s} → {ds : Defs s} → {T : Ty s} →
    DefsTy G₁ r ds T → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} → PCtxSub σ G₁ G₂ →
    DefsTy G₂ (r.subst σ) (ds.subst σ) (T.subst σ)
  | _, _, _, _, _, .ty_defs_one d, _, σ, _, hP => .ty_defs_one (psb_def d σ hP)
  | _, _, _, _, _, .ty_defs_cons d₁ d₂ h, _, σ, _, hP =>
      .ty_defs_cons (psb_defs d₁ σ hP) (psb_def d₂ σ hP) (hasnt_label_subst h σ)
/-- **pDOT subtyping along a substitution.** -/
def psb_sub : {s : Sig} → {G₁ : Ctx s} → {S U : Ty s} → Sub G₁ S U →
    {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} → PCtxSub σ G₁ G₂ →
    Sub G₂ (S.subst σ) (U.subst σ)
  | _, _, _, _, .subtyp_top, _, _, _, _ => .subtyp_top
  | _, _, _, _, .subtyp_bot, _, _, _, _ => .subtyp_bot
  | _, _, _, _, .subtyp_refl, _, _, _, _ => .subtyp_refl
  | _, _, _, _, .subtyp_trans d₁ d₂, _, σ, _, hP =>
      .subtyp_trans (psb_sub d₁ σ hP) (psb_sub d₂ σ hP)
  | _, _, _, _, .subtyp_and11, _, _, _, _ => .subtyp_and11
  | _, _, _, _, .subtyp_and12, _, _, _, _ => .subtyp_and12
  | _, _, _, _, .subtyp_and2 d₁ d₂, _, σ, _, hP =>
      .subtyp_and2 (psb_sub d₁ σ hP) (psb_sub d₂ σ hP)
  | _, _, _, _, .subtyp_fld d, _, σ, _, hP => .subtyp_fld (psb_sub d σ hP)
  | _, _, _, _, .subtyp_typ d₁ d₂, _, σ, _, hP =>
      .subtyp_typ (psb_sub d₁ σ hP) (psb_sub d₂ σ hP)
  | _, _, _, _, .subtyp_sngl_pq dp dq r, _, σ, _, hP =>
      .subtyp_sngl_pq (psb_ty dp σ hP) (psb_ty dq σ hP) (r.subst σ)
  | _, _, _, _, .subtyp_sngl_qp dp dq r, _, σ, _, hP =>
      .subtyp_sngl_qp (psb_ty dp σ hP) (psb_ty dq σ hP) (r.subst σ)
  | _, _, _, _, .subtyp_sel2 d, _, σ, _, hP => .subtyp_sel2 (psb_ty d σ hP)
  | _, _, _, _, .subtyp_sel1 d, _, σ, _, hP => .subtyp_sel1 (psb_ty d σ hP)
  | _, _, _, _, .subtyp_all d₁ d₂, _, σ, _, hP =>
      .subtyp_all (psb_sub d₁ σ hP) (psb_sub d₂ σ.lift (hP.cons _))
end

/-! ## Removal of the newest variable -/

section
variable {s : Sig} {G : Ctx s}

/-- **Removal of a variable binder, in pDOT**: the replacement has the declared type in pDOT. -/
def PCtxSub.one_cons {p : Path s} {V : Ty s} (hp : HasTy G (.path p) V) :
    PCtxSub (PathSubst.one p) (G.cons V) G := fun y =>
  match y with
  | .here => pretype (Ty.weaken_substPath V p).symm hp
  | .there y' => pretype (Ty.weaken_substPath (G.lookup y') p).symm (.ty_var rfl)

/-- **Removal of a self binder, in pDOT**: the replacement has the body opened at itself, in
pDOT. -/
def PCtxSub.one_self {p : Path s} {W : Ty (s,x)} (hp : HasTy G (.path p) (W.substPath p)) :
    PCtxSub (PathSubst.one p) (G.consSelf W) G := fun y =>
  match y with
  | .here => hp
  | .there y' => pretype (Ty.weaken_substPath (G.lookup y') p).symm (.ty_var rfl)

/-- **pDOT definitions under the self, opened at a path**: from `p : μ(z. W)` in pDOT and the
definitions under the self at `W` in pDOT, the opened definitions at `p`, in pDOT. -/
def popen_defs {p : Path s} {W : Ty (s,x)} {ds : Defs (s,x)} (hp : HasTy G (.path p) (.mu W))
    (d : DefsTy (G.consSelf W) (.var .here) ds W) :
    DefsTy G p (ds.substPath p) (W.substPath p) :=
  psb_defs d (PathSubst.one p) (PCtxSub.one_self (.ty_rec_elim hp))

end

end TermSubst

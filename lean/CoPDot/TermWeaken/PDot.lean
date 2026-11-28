import SrcWeaken.Rename
import CoPDotStore.Binding

/-!
# Renaming of the pinned pDOT typing (GDOT-30, new)

The rule `SDef.ty_def_new` of the source judgment has a premise in the **pinned pDOT judgment**
`PDot.Source.DefsTy`: the definitions of a nested literal, opened at the path of the literal.  It
is not a premise of the source judgment, so a renaming theorem for the source judgment cannot be
applied to it.  This module proves the renaming theorem for the four pinned judgments.  They are
imported unchanged; no rule is added.

**The statement.**  A renaming `ρ : Rename s t` carries a derivation of `HasTy`, `DefTy`,
`DefsTy` or `Sub` over `G₁` to a derivation of the renamed sequent over `G₂`, when the context
condition of GDOT-28 holds:

```text
CtxRen ρ G₁ G₂     G₂.lookup (ρ y) = (G₁.lookup y).rename ρ        for every y
```

The pinned judgments have no claim environment and no avoidance set.

**The cases.**  All rules of the four judgments.  The function rule, the literal rule and `let`
lift the renaming (`CtxRen.cons`, `CtxRen.consSelf`).  Application, opening and unfolding use
`open_rename` of GDOT-28.  The singleton rules use `repl_rename`.  The pinned rule for a nested
literal, `DefTy.ty_def_new`, has its definitions and its type **opened at the path** `r.b`: the
renamed premise is identified with the opened renamed body by `defs_open_rename` and
`open_rename`; tightness is kept by the accepted `tight_mu_rename`; the side condition that a
label is not yet defined is kept by `hasnt_label_rename`, from the accepted `Defs.hasnt_rename`
and `Def.label_rename`.

**Scope.**  A structural lemma about the pinned source judgment.  No compilation and no safety
argument is involved.
-/

namespace TermWeaken

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl)
open SrcWeaken (CtxRen weaken_rename open_rename repl_rename)

/-! ## Binding facts -/

/-- **Renaming opened definitions**: the body by the lifted renaming, the opening path by the
renaming.  From the vendored `Defs.substPath_subst`. -/
theorem defs_open_rename {s t : Sig} (ds : Defs (s,x)) (q : Path s) (ρ : Rename s t) :
    (ds.substPath q).rename ρ = (ds.rename ρ.lift).substPath (q.rename ρ) := by
  rw [← Defs.subst_ofRename, Defs.substPath_subst, PathSubst.lift_ofRename, Defs.subst_ofRename,
    Path.subst_ofRename]

/-- A label that a list does not define is not defined by the renamed list. -/
theorem hasnt_label_rename {s t : Sig} {ds : Defs s} {d : Def s} (h : ds.hasnt d.label)
    (ρ : Rename s t) : (ds.rename ρ).hasnt (d.rename ρ).label := by
  rw [CoPDotStore.Def.label_rename]
  exact CoPDotStore.Defs.hasnt_rename h ρ

/-- A pDOT derivation at an equal type. -/
def pretype {t : Sig} {G : Ctx t} {u : Tm t} {T U : Ty t} (e : T = U) (h : HasTy G u T) :
    HasTy G u U := e ▸ h

/-- A pDOT derivation for equal definitions at an equal type. -/
def pdefs_cast {t : Sig} {G : Ctx t} {r : Path t} {ds ds' : Defs t} {T T' : Ty t} (e₁ : ds = ds')
    (e₂ : T = T') (h : DefsTy G r ds T) : DefsTy G r ds' T' := e₁ ▸ e₂ ▸ h

/-! ## The transport -/

mutual
/-- **pDOT typing of a term along a renaming.** -/
def prn_ty : {s : Sig} → {G₁ : Ctx s} → {e : Tm s} → {U : Ty s} → HasTy G₁ e U →
    {t : Sig} → (ρ : Rename s t) → {G₂ : Ctx t} → CtxRen ρ G₁ G₂ →
    HasTy G₂ (e.rename ρ) (U.rename ρ)
  | _, _, _, _, .ty_var h, _, ρ, _, hG =>
      .ty_var ((hG _).trans (congrArg (fun T => T.rename ρ) h))
  | _, _, _, _, .ty_all_intro d, _, ρ, _, hG => .ty_all_intro (prn_ty d ρ.lift (hG.cons _))
  | _, _, _, _, .ty_all_elim (q := q) (T := T) d₁ d₂, _, ρ, _, hG =>
      pretype (open_rename T q ρ).symm
        (.ty_all_elim (T := T.rename ρ.lift) (prn_ty d₁ ρ hG) (prn_ty d₂ ρ hG))
  | _, _, _, _, .ty_new_intro d, _, ρ, _, hG =>
      .ty_new_intro (prn_defs d ρ.lift (hG.consSelf _))
  | _, _, _, _, .ty_new_elim d, _, ρ, _, hG => .ty_new_elim (prn_ty d ρ hG)
  | _, _, _, _, .ty_rcd_intro d, _, ρ, _, hG => .ty_rcd_intro (prn_ty d ρ hG)
  | _, _, _, _, .ty_let (U := U) d₁ d₂, _, ρ, _, hG =>
      .ty_let (prn_ty d₁ ρ hG) (pretype (weaken_rename U ρ) (prn_ty d₂ ρ.lift (hG.cons _)))
  | _, _, _, _, .ty_sngl d₁ d₂, _, ρ, _, hG => .ty_sngl (prn_ty d₁ ρ hG) (prn_ty d₂ ρ hG)
  | _, _, _, _, .ty_path_elim d₁ d₂, _, ρ, _, hG =>
      .ty_path_elim (prn_ty d₁ ρ hG) (prn_ty d₂ ρ hG)
  | _, _, _, _, .ty_rec_intro (p := p) (T := T) d, _, ρ, _, hG =>
      .ty_rec_intro (pretype (open_rename T p ρ) (prn_ty d ρ hG))
  | _, _, _, _, .ty_rec_elim (p := p) (T := T) d, _, ρ, _, hG =>
      pretype (open_rename T p ρ).symm (.ty_rec_elim (T := T.rename ρ.lift) (prn_ty d ρ hG))
  | _, _, _, _, .ty_and_intro d₁ d₂, _, ρ, _, hG =>
      .ty_and_intro (prn_ty d₁ ρ hG) (prn_ty d₂ ρ hG)
  | _, _, _, _, .ty_sub d₁ d₂, _, ρ, _, hG => .ty_sub (prn_ty d₁ ρ hG) (prn_sub d₂ ρ hG)
/-- **pDOT typing of a definition along a renaming.**  The rule for a nested literal has its
premise opened at the path of the literal. -/
def prn_def : {s : Sig} → {G₁ : Ctx s} → {r : Path s} → {d : Def s} → {D : Dec s} →
    DefTy G₁ r d D → {t : Sig} → (ρ : Rename s t) → {G₂ : Ctx t} → CtxRen ρ G₁ G₂ →
    DefTy G₂ (r.rename ρ) (d.rename ρ) (D.rename ρ)
  | _, _, _, _, _, .ty_def_typ, _, _, _, _ => .ty_def_typ
  | _, _, _, _, _, .ty_def_all d, _, ρ, _, hG => .ty_def_all (prn_ty d ρ hG)
  | _, _, _, _, _, .ty_def_new (T := T) (r := r) (b := b) (ds := ds) ht d, _, ρ, _, hG =>
      .ty_def_new (CoPDotStore.tight_mu_rename ht ρ)
        (pdefs_cast (defs_open_rename ds (r.sel b) ρ) (open_rename T (r.sel b) ρ)
          (prn_defs d ρ hG))
  | _, _, _, _, _, .ty_def_path d, _, ρ, _, hG => .ty_def_path (prn_ty d ρ hG)
/-- **pDOT typing of a list of definitions along a renaming.** -/
def prn_defs : {s : Sig} → {G₁ : Ctx s} → {r : Path s} → {ds : Defs s} → {T : Ty s} →
    DefsTy G₁ r ds T → {t : Sig} → (ρ : Rename s t) → {G₂ : Ctx t} → CtxRen ρ G₁ G₂ →
    DefsTy G₂ (r.rename ρ) (ds.rename ρ) (T.rename ρ)
  | _, _, _, _, _, .ty_defs_one d, _, ρ, _, hG => .ty_defs_one (prn_def d ρ hG)
  | _, _, _, _, _, .ty_defs_cons d₁ d₂ h, _, ρ, _, hG =>
      .ty_defs_cons (prn_defs d₁ ρ hG) (prn_def d₂ ρ hG) (hasnt_label_rename h ρ)
/-- **pDOT subtyping along a renaming.** -/
def prn_sub : {s : Sig} → {G₁ : Ctx s} → {S U : Ty s} → Sub G₁ S U →
    {t : Sig} → (ρ : Rename s t) → {G₂ : Ctx t} → CtxRen ρ G₁ G₂ →
    Sub G₂ (S.rename ρ) (U.rename ρ)
  | _, _, _, _, .subtyp_top, _, _, _, _ => .subtyp_top
  | _, _, _, _, .subtyp_bot, _, _, _, _ => .subtyp_bot
  | _, _, _, _, .subtyp_refl, _, _, _, _ => .subtyp_refl
  | _, _, _, _, .subtyp_trans d₁ d₂, _, ρ, _, hG =>
      .subtyp_trans (prn_sub d₁ ρ hG) (prn_sub d₂ ρ hG)
  | _, _, _, _, .subtyp_and11, _, _, _, _ => .subtyp_and11
  | _, _, _, _, .subtyp_and12, _, _, _, _ => .subtyp_and12
  | _, _, _, _, .subtyp_and2 d₁ d₂, _, ρ, _, hG =>
      .subtyp_and2 (prn_sub d₁ ρ hG) (prn_sub d₂ ρ hG)
  | _, _, _, _, .subtyp_fld d, _, ρ, _, hG => .subtyp_fld (prn_sub d ρ hG)
  | _, _, _, _, .subtyp_typ d₁ d₂, _, ρ, _, hG =>
      .subtyp_typ (prn_sub d₁ ρ hG) (prn_sub d₂ ρ hG)
  | _, _, _, _, .subtyp_sngl_pq dp dq r, _, ρ, _, hG =>
      .subtyp_sngl_pq (prn_ty dp ρ hG) (prn_ty dq ρ hG) (repl_rename r ρ)
  | _, _, _, _, .subtyp_sngl_qp dp dq r, _, ρ, _, hG =>
      .subtyp_sngl_qp (prn_ty dp ρ hG) (prn_ty dq ρ hG) (repl_rename r ρ)
  | _, _, _, _, .subtyp_sel2 d, _, ρ, _, hG => .subtyp_sel2 (prn_ty d ρ hG)
  | _, _, _, _, .subtyp_sel1 d, _, ρ, _, hG => .subtyp_sel1 (prn_ty d ρ hG)
  | _, _, _, _, .subtyp_all d₁ d₂, _, ρ, _, hG =>
      .subtyp_all (prn_sub d₁ ρ hG) (prn_sub d₂ ρ.lift (hG.cons _))
end

end TermWeaken

import ClassSubst.Transport

/-!
# The lifted image families satisfy the condition (GDOT-44, new)

Under a binder the accepted substitution uses the family `GCtxSub.cons` (`AllocSubst/Paths.lean`,
unchanged).  That family is **not** built in the outer judgment.  For an older variable `y` it
is

```text
(hG.consN S N) (y↑)  =  ginc (inclPath (retype _ (weaken_path _ N (toSpath (toFpath (hG y))))))
```

the image `hG y` taken to the fragment (`toF`), to the accepted source judgment (`toS`), renamed
there by the accepted `SrcWeaken.rn_ty` at `Rename.succ` (`weaken_path`), moved along an equation
of types (`retype`), and brought back to the fragment (`incl`) and to the outer judgment
(`ginc`).  The class predicates are defined on outer derivations only.  This file proves that
they hold of the result of that chain, for the chain itself, with no other family put in its
place.

**The chain** (`renG`, `renGsub`): an outer typing of a path, or an outer comparison, through
the five functions, at any renaming `ρ` with the accepted conditions `CtxRen`, `ClRen`.  Names
for the composite of the accepted functions; no function on derivations is defined anew.
`renG_eq`: the composite with any proof that the renamed derivation has no tree introduction is
`renG`.

**The chain sends each rule to the same rule**: one equation per rule of path typing
(`renG_var`, `renG_new_elim`, `renG_rcd_intro`, `renG_sngl`, `renG_path_elim`, `renG_rec_intro`,
`renG_rec_elim`, `renG_and_intro`, `renG_sub`, `renG_claim`) and per rule of subtyping but the
one for recursive types (`renGsub_top` … `renGsub_all`).  Each holds by unfolding the five
functions, except at the two rules for recursive types, where the accepted renaming inserts an
equation of types: there `ginc_incl_retype` moves the two inclusions past it.

**Every class predicate is kept by the chain**, by recursion on the outer derivation and these
equations.  In the recursions the composite is not unfolded; it is rewritten by its equations.

* `dclTy_ren`, `dclSub_ren`, `declOK_ren`, `typOK_ren` (one mutual recursion), `precTy_ren`,
  `isAndProj_ren`.  The variable rule stays the variable rule, so **no condition on images is
  involved, and `declOK` and `precTy` are kept at every type**.  The alias rule by
  `noMuSel_rename`; the replacement rules by `replOK_rename`.
* `imgAt_ren`: so every row of the condition is kept.

**The lifted families satisfy the condition** when the given one does:

* `ImgOK.consN`, `ImgOK.cons`: under a variable binder, with any claims at the new variable
  and with the lifted claims.  The new variable has the variable rule, which satisfies every
  row.  An older variable has the chain applied to its image, at the row of its weakened
  declaration, which is the row of its declaration (`need_weaken`).
* `ImgOK.consSelfN`, `ImgOK.consSelf`: under a precise self binder.

**The families of the accepted corollaries:**

* `imgOK_one_cons`: the removal of the newest variable `GCtxSub.one_cons hp` satisfies the
  condition when `hp` satisfies the row of the declared type of that variable.  Every other
  variable has the variable rule.  `imgOK_one_self`: the same for a precise self.
  `imgOK_self_of_prec`: the family of the accepted `gsubst_self_tm`, which unfolds the
  replacement derivation, satisfies the condition when that derivation is a precise reading in
  `dclTy`.
* `imgOK_gctx_wk`, `imgOK_gctx_wkSelf`: **the weakening families satisfy the condition with no
  hypothesis**: every image is the variable rule.

**Corollaries for the accepted single-variable substitution and weakening:**

* `dclTy_gsubst_tm`, `dclApp_gsubst_tm`, `declOK_gsubst_tm`, `dclSub_gsubst_sub`,
  `typOK_gsubst_sub`: `gsubst_tm`, `gsubst_sub` keep the classes when the replacement derivation
  satisfies the row of the removed variable.
* `dclApp_subst_under`, `dclTy_subst_under`: the substituted derivation of a body under one
  further binder, at the lifted family: the form of the premise of a substituted function
  introduction.
* `dclTy_gweaken`, `dclApp_gweaken`, `declOK_gweaken`, `dclSub_gweakenSub`: weakening keeps the
  classes.
* `dclApp_gweakenUnder`, `dclTy_gweakenUnder`: weakening below a parameter keeps the classes.
  `gweakenUnder` rewrites its indices inside a tactic block; `gweakenUnder_heq` identifies it,
  up to those equations, with the accepted substitution at the lifted weakening family.
-/

namespace ClassSubst

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl ReplDec)
open SealSource
open SelfAlloc (IsPath)
open NestedRel (retype)
open SrcWeaken (CtxRen ClRen rn_ty rn_sub repl_rename open_rename)
open SrcSubst (ClSub weaken_subst)
open OpenedFragment (tyTF subTF tyTF_of_path tyTF_path subTF_all)
open OpenedRec
open OpenedSubst
open OpenedAlloc
open AllocSubst
open OuterStore
open PreciseSel
open DeclSub

/-! ## The equation of types inside the chain -/

section
variable {t : Sig} {G : Ctx t} {Δ : SCl t}

/-- The condition of the inclusion, at an equal type. -/
theorem tyTF_retype {u : Tm t} {T U : Ty t} (e : T = U) (x : STy G Δ u T)
    (h : tyTF (retype e x)) : tyTF x := by
  subst e
  exact h

/-- **The inclusions commute with a move along an equation of types.** -/
theorem ginc_incl_retype {u : Tm t} {T U : Ty t} (e : T = U) (x : STy G Δ u T)
    (h : tyTF (retype e x)) :
    ginc (incl (retype e x) h) = gretype e (ginc (incl x (tyTF_retype e x h))) := by
  subst e
  rfl

end

/-! ## The chain -/

/-- A typing of a path has no tree introduction. -/
theorem tyTF_isPath {s : Sig} {G : Ctx s} {Δ : SCl s} {e : Tm s} {U : Ty s} (x : STy G Δ e U)
    (hp : IsPath e) : tyTF x := by
  cases e with
  | path p => exact tyTF_of_path x p rfl
  | _ => exact hp.elim

/-- A renamed path is a path. -/
theorem isPath_rename {s t : Sig} {e : Tm s} (hp : IsPath e) (ρ : Rename s t) :
    IsPath (e.rename ρ) := by
  cases e with
  | path p => trivial
  | _ => exact hp.elim

section
variable {s t : Sig} {G₁ : Ctx s} {Δ₁ : SCl s} {G₂ : Ctx t} {Δ₂ : SCl t}

/-- **An outer typing of a path through the accepted renaming of the source judgment**: to the
fragment, to the source judgment, renamed, and back. -/
def renG {e : Tm s} {U : Ty s} (d : GTy G₁ Δ₁ e U) (hp : IsPath e) (ρ : Rename s t)
    (hG : CtxRen ρ G₁ G₂) (hΔ : ClRen ρ Δ₁ Δ₂) : GTy G₂ Δ₂ (e.rename ρ) (U.rename ρ) :=
  ginc (incl (rn_ty (toS (toF d hp) hp) hp ρ hG hΔ) (tyTF_isPath _ (isPath_rename hp ρ)))

/-- **An outer comparison through the accepted renaming of the source judgment.** -/
def renGsub {S U : Ty s} (c : GSub G₁ Δ₁ S U) (ρ : Rename s t) (hG : CtxRen ρ G₁ G₂)
    (hΔ : ClRen ρ Δ₁ Δ₂) : GSub G₂ Δ₂ (S.rename ρ) (U.rename ρ) :=
  gincSub (inclSub (rn_sub (toSsub (toFsub c)) ρ hG hΔ) (subTF_all _))

/-- The chain with any proof that the renamed derivation has no tree introduction. -/
theorem renG_eq {e : Tm s} {U : Ty s} (d : GTy G₁ Δ₁ e U) (hp : IsPath e) (ρ : Rename s t)
    (hG : CtxRen ρ G₁ G₂) (hΔ : ClRen ρ Δ₁ Δ₂)
    (h : tyTF (rn_ty (toS (toF d hp) hp) hp ρ hG hΔ)) :
    ginc (incl (rn_ty (toS (toF d hp) hp) hp ρ hG hΔ) h) = renG d hp ρ hG hΔ := rfl

/-! ### The chain sends each rule to the same rule -/

variable (ρ : Rename s t) (hG : CtxRen ρ G₁ G₂) (hΔ : ClRen ρ Δ₁ Δ₂)

theorem renG_var {y : BVar s .var} {T : Ty s} (h : G₁.lookup y = T)
    (hp : IsPath (Tm.path (.var y))) :
    renG (.ty_var h : GTy G₁ Δ₁ _ T) hp ρ hG hΔ
      = .ty_var ((hG _).trans (congrArg (fun T => T.rename ρ) h)) := rfl

theorem renG_new_elim {p : Path s} {a : Label} {T : Ty s}
    (d : GTy G₁ Δ₁ (.path p) (.rcd (.trm a T))) (hp : IsPath (Tm.path (p.sel a))) :
    renG (.ty_new_elim d) hp ρ hG hΔ = .ty_new_elim (renG d trivial ρ hG hΔ) := rfl

theorem renG_rcd_intro {p : Path s} {a : Label} {T : Ty s}
    (d : GTy G₁ Δ₁ (.path (p.sel a)) T) (hp : IsPath (Tm.path p)) :
    renG (.ty_rcd_intro d) hp ρ hG hΔ = .ty_rcd_intro (renG d trivial ρ hG hΔ) := rfl

theorem renG_sngl {p q : Path s} {T : Ty s} (d₁ : GTy G₁ Δ₁ (.path p) (.sngl q))
    (d₂ : GTy G₁ Δ₁ (.path q) T) (hp : IsPath (Tm.path p)) :
    renG (.ty_sngl d₁ d₂) hp ρ hG hΔ
      = .ty_sngl (renG d₁ trivial ρ hG hΔ) (renG d₂ trivial ρ hG hΔ) := rfl

theorem renG_path_elim {p q : Path s} {a : Label} {T : Ty s}
    (d₁ : GTy G₁ Δ₁ (.path p) (.sngl q)) (d₂ : GTy G₁ Δ₁ (.path (q.sel a)) T)
    (hp : IsPath (Tm.path (p.sel a))) :
    renG (.ty_path_elim d₁ d₂) hp ρ hG hΔ
      = .ty_path_elim (renG d₁ trivial ρ hG hΔ) (renG d₂ trivial ρ hG hΔ) := rfl

theorem renG_rec_intro {p : Path s} {T : Ty (s,x)} (d : GTy G₁ Δ₁ (.path p) (T.substPath p))
    (hp : IsPath (Tm.path p)) :
    renG (.ty_rec_intro d) hp ρ hG hΔ
      = .ty_rec_intro (gretype (open_rename T p ρ) (renG d trivial ρ hG hΔ)) := by
  show GTy.ty_rec_intro (ginc (incl (retype (open_rename T p ρ)
      (rn_ty (toS (toF d trivial) trivial) trivial ρ hG hΔ))
      (tyTF_isPath _ (isPath_rename (e := .path p) trivial ρ)))) = _
  rw [ginc_incl_retype]
  rfl

theorem renG_rec_elim {p : Path s} {T : Ty (s,x)} (d : GTy G₁ Δ₁ (.path p) (.mu T))
    (hp : IsPath (Tm.path p)) :
    renG (.ty_rec_elim d) hp ρ hG hΔ
      = gretype (open_rename T p ρ).symm (.ty_rec_elim (renG d trivial ρ hG hΔ)) := by
  show ginc (incl (retype (open_rename T p ρ).symm
      (.ty_rec_elim (T := T.rename ρ.lift)
        (rn_ty (toS (toF d trivial) trivial) trivial ρ hG hΔ)))
      (tyTF_isPath _ (isPath_rename (e := .path p) trivial ρ))) = _
  rw [ginc_incl_retype]
  rfl

theorem renG_and_intro {p : Path s} {T U : Ty s} (d₁ : GTy G₁ Δ₁ (.path p) T)
    (d₂ : GTy G₁ Δ₁ (.path p) U) (hp : IsPath (Tm.path p)) :
    renG (.ty_and_intro d₁ d₂) hp ρ hG hΔ
      = .ty_and_intro (renG d₁ trivial ρ hG hΔ) (renG d₂ trivial ρ hG hΔ) := rfl

theorem renG_sub {e : Tm s} {T U : Ty s} (d : GTy G₁ Δ₁ e T) (c : GSub G₁ Δ₁ T U)
    (hp : IsPath e) :
    renG (.ty_sub d c) hp ρ hG hΔ = .ty_sub (renG d hp ρ hG hΔ) (renGsub c ρ hG hΔ) := rfl

theorem renG_claim {l : Path s} {A : Label} {L U : Ty s} (h : Δ₁ l A = some (L, U))
    (hp : IsPath (Tm.path l)) :
    renG (.ty_claim h : GTy G₁ Δ₁ _ _) hp ρ hG hΔ = .ty_claim (hΔ _ _ _ _ h) := rfl

theorem renGsub_top {T : Ty s} :
    renGsub (.subtyp_top : GSub G₁ Δ₁ T .top) ρ hG hΔ = .subtyp_top := rfl

theorem renGsub_bot {T : Ty s} :
    renGsub (.subtyp_bot : GSub G₁ Δ₁ .bot T) ρ hG hΔ = .subtyp_bot := rfl

theorem renGsub_refl {T : Ty s} :
    renGsub (.subtyp_refl : GSub G₁ Δ₁ T T) ρ hG hΔ = .subtyp_refl := rfl

theorem renGsub_trans {S T U : Ty s} (c₁ : GSub G₁ Δ₁ S T) (c₂ : GSub G₁ Δ₁ T U) :
    renGsub (.subtyp_trans c₁ c₂) ρ hG hΔ
      = .subtyp_trans (renGsub c₁ ρ hG hΔ) (renGsub c₂ ρ hG hΔ) := rfl

theorem renGsub_and11 {T U : Ty s} :
    renGsub (.subtyp_and11 : GSub G₁ Δ₁ (.and T U) T) ρ hG hΔ = .subtyp_and11 := rfl

theorem renGsub_and12 {T U : Ty s} :
    renGsub (.subtyp_and12 : GSub G₁ Δ₁ (.and T U) U) ρ hG hΔ = .subtyp_and12 := rfl

theorem renGsub_and2 {S T U : Ty s} (c₁ : GSub G₁ Δ₁ S T) (c₂ : GSub G₁ Δ₁ S U) :
    renGsub (.subtyp_and2 c₁ c₂) ρ hG hΔ
      = .subtyp_and2 (renGsub c₁ ρ hG hΔ) (renGsub c₂ ρ hG hΔ) := rfl

theorem renGsub_fld {a : Label} {T U : Ty s} (c : GSub G₁ Δ₁ T U) :
    renGsub (.subtyp_fld (a := a) c) ρ hG hΔ = .subtyp_fld (renGsub c ρ hG hΔ) := rfl

theorem renGsub_typ {A : Label} {S₁ S₂ T₁ T₂ : Ty s} (cL : GSub G₁ Δ₁ S₂ S₁)
    (cU : GSub G₁ Δ₁ T₁ T₂) :
    renGsub (.subtyp_typ (A := A) cL cU) ρ hG hΔ
      = .subtyp_typ (renGsub cL ρ hG hΔ) (renGsub cU ρ hG hΔ) := rfl

theorem renGsub_sngl_pq {p q : Path s} {U T T' : Ty s} (dp : GTy G₁ Δ₁ (.path p) (.sngl q))
    (dq : GTy G₁ Δ₁ (.path q) U) (r : Repl p q T T') :
    renGsub (.subtyp_sngl_pq dp dq r) ρ hG hΔ
      = .subtyp_sngl_pq (renG dp trivial ρ hG hΔ) (renG dq trivial ρ hG hΔ)
          (repl_rename r ρ) := rfl

theorem renGsub_sngl_qp {p q : Path s} {U T T' : Ty s} (dp : GTy G₁ Δ₁ (.path p) (.sngl q))
    (dq : GTy G₁ Δ₁ (.path q) U) (r : Repl q p T T') :
    renGsub (.subtyp_sngl_qp dp dq r) ρ hG hΔ
      = .subtyp_sngl_qp (renG dp trivial ρ hG hΔ) (renG dq trivial ρ hG hΔ)
          (repl_rename r ρ) := rfl

theorem renGsub_sel2 {p : Path s} {A : Label} {S T : Ty s}
    (d : GTy G₁ Δ₁ (.path p) (.rcd (.typ A S T))) :
    renGsub (.subtyp_sel2 d) ρ hG hΔ = .subtyp_sel2 (renG d trivial ρ hG hΔ) := rfl

theorem renGsub_sel1 {p : Path s} {A : Label} {S T : Ty s}
    (d : GTy G₁ Δ₁ (.path p) (.rcd (.typ A S T))) :
    renGsub (.subtyp_sel1 d) ρ hG hΔ = .subtyp_sel1 (renG d trivial ρ hG hΔ) := rfl

theorem renGsub_all {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)} (c₁ : GSub G₁ Δ₁ S₂ S₁)
    (c₂ : GSub (G₁.cons S₂) Δ₁.lift T₁ T₂) :
    renGsub (.subtyp_all c₁ c₂) ρ hG hΔ
      = .subtyp_all (renGsub c₁ ρ hG hΔ) (renGsub c₂ ρ.lift (hG.cons _) hΔ.lift) := rfl

end

/-! ## The classes through the chain -/

section
attribute [local irreducible] renG renGsub

/-- The chain sends a projection of an intersection to a projection. -/
theorem isAndProj_ren {s t : Sig} {G₁ : Ctx s} {Δ₁ : SCl s} {G₂ : Ctx t} {Δ₂ : SCl t}
    {S U : Ty s} (c : GSub G₁ Δ₁ S U) (hc : isAndProj c) (ρ : Rename s t)
    (hG : CtxRen ρ G₁ G₂) (hΔ : ClRen ρ Δ₁ Δ₂) : isAndProj (renGsub c ρ hG hΔ) := by
  cases c with
  | subtyp_and11 => rw [renGsub_and11]; trivial
  | subtyp_and12 => rw [renGsub_and12]; trivial
  | _ => exact hc.elim

/-- **A precise reading through the chain is a precise reading.** -/
theorem precTy_ren : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {e : Tm s} → {U : Ty s} →
    (d : GTy G₁ Δ₁ e U) → (hp : IsPath e) → precTy d → {t : Sig} → (ρ : Rename s t) →
    {G₂ : Ctx t} → {Δ₂ : SCl t} → (hG : CtxRen ρ G₁ G₂) → (hΔ : ClRen ρ Δ₁ Δ₂) →
    precTy (renG d hp ρ hG hΔ)
  | _, _, _, _, _, .ty_var _, _, _, _, ρ, _, _, hG, hΔ => by
      rw [renG_var ρ hG hΔ]
      exact precTy_var
  | _, _, _, _, _, .ty_all_intro _, hp, _, _, _, _, _, _, _ => hp.elim
  | _, _, _, _, _, .ty_all_elim _ _, hp, _, _, _, _, _, _, _ => hp.elim
  | _, _, _, _, _, .ty_new_intro _, hp, _, _, _, _, _, _, _ => hp.elim
  | _, _, _, _, _, .ty_new_elim d, _, hd, _, ρ, _, _, hG, hΔ => by
      rw [renG_new_elim ρ hG hΔ]
      exact precTy_new_elim.mpr (precTy_ren d trivial (precTy_new_elim.mp hd) ρ hG hΔ)
  | _, _, _, _, _, .ty_rcd_intro _, _, hd, _, _, _, _, _, _ => by
      rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_let _ _, hp, _, _, _, _, _, _, _ => hp.elim
  | _, _, _, _, _, .ty_sngl _ _, _, hd, _, _, _, _, _, _ => by rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_path_elim _ _, _, hd, _, _, _, _, _, _ => by
      rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_rec_intro _, _, hd, _, _, _, _, _, _ => by
      rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_rec_elim d, _, hd, _, ρ, _, _, hG, hΔ => by
      rw [renG_rec_elim ρ hG hΔ]
      exact (precTy_gretype _ _).mpr
        (precTy_rec_elim.mpr (precTy_ren d trivial (precTy_rec_elim.mp hd) ρ hG hΔ))
  | _, _, _, _, _, .ty_and_intro _ _, _, hd, _, _, _, _, _, _ => by
      rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_sub d c, hp, hd, _, ρ, _, _, hG, hΔ => by
      rw [renG_sub ρ hG hΔ]
      exact precTy_sub.mpr ⟨precTy_ren d hp (precTy_sub.mp hd).1 ρ hG hΔ,
        isAndProj_ren c (precTy_sub.mp hd).2 ρ hG hΔ⟩
  | _, _, _, _, _, .ty_claim _, _, hd, _, _, _, _, _, _ => by rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_let_tree _ _ _ _, hp, _, _, _, _, _, _, _ => hp.elim

mutual
/-- **The spine of a path typing through the chain.** -/
theorem dclTy_ren : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {e : Tm s} → {U : Ty s} →
    (d : GTy G₁ Δ₁ e U) → (hp : IsPath e) → dclTy d → {t : Sig} → (ρ : Rename s t) →
    {G₂ : Ctx t} → {Δ₂ : SCl t} → (hG : CtxRen ρ G₁ G₂) → (hΔ : ClRen ρ Δ₁ Δ₂) →
    dclTy (renG d hp ρ hG hΔ)
  | _, _, _, _, _, .ty_var _, _, _, _, ρ, _, _, hG, hΔ => by
      rw [renG_var ρ hG hΔ]
      trivial
  | _, _, _, _, _, .ty_all_intro _, hp, _, _, _, _, _, _, _ => hp.elim
  | _, _, _, _, _, .ty_all_elim _ _, hp, _, _, _, _, _, _, _ => hp.elim
  | _, _, _, _, _, .ty_new_intro _, hp, _, _, _, _, _, _, _ => hp.elim
  | _, _, _, _, _, .ty_new_elim d, _, hd, _, ρ, _, _, hG, hΔ => by
      rw [renG_new_elim ρ hG hΔ]
      exact dclTy_ren d trivial hd ρ hG hΔ
  | _, _, _, _, _, .ty_rcd_intro d, _, hd, _, ρ, _, _, hG, hΔ => by
      rw [renG_rcd_intro ρ hG hΔ]
      exact dclTy_ren d trivial hd ρ hG hΔ
  | _, _, _, _, _, .ty_let _ _, hp, _, _, _, _, _, _, _ => hp.elim
  | _, _, _, _, U, .ty_sngl d₁ d₂, _, hd, _, ρ, _, _, hG, hΔ => by
      rw [renG_sngl ρ hG hΔ]
      exact ⟨dclTy_ren d₁ trivial hd.1 ρ hG hΔ, dclTy_ren d₂ trivial hd.2.1 ρ hG hΔ,
        noMuSel_rename U ρ hd.2.2⟩
  | _, _, _, _, _, .ty_path_elim d₁ _, _, hd, _, ρ, _, _, hG, hΔ => by
      rw [renG_path_elim ρ hG hΔ]
      exact dclTy_ren d₁ trivial hd ρ hG hΔ
  | _, _, _, _, _, .ty_rec_intro d, _, hd, _, ρ, _, _, hG, hΔ => by
      rw [renG_rec_intro ρ hG hΔ]
      exact (dclTy_gretype _ _).mpr (dclTy_ren d trivial hd ρ hG hΔ)
  | _, _, _, _, _, .ty_rec_elim d, _, hd, _, ρ, _, _, hG, hΔ => by
      rw [renG_rec_elim ρ hG hΔ]
      exact (dclTy_gretype _ _).mpr (dclTy_ren d trivial hd ρ hG hΔ)
  | _, _, _, _, _, .ty_and_intro d₁ d₂, _, hd, _, ρ, _, _, hG, hΔ => by
      rw [renG_and_intro ρ hG hΔ]
      exact ⟨dclTy_ren d₁ trivial hd.1 ρ hG hΔ, dclTy_ren d₂ trivial hd.2 ρ hG hΔ⟩
  | _, _, _, _, _, .ty_sub d c, hp, hd, _, ρ, _, _, hG, hΔ => by
      rw [renG_sub ρ hG hΔ]
      exact ⟨dclTy_ren d hp hd.1 ρ hG hΔ, dclSub_ren c hd.2 ρ hG hΔ⟩
  | _, _, _, _, _, .ty_claim _, _, _, _, ρ, _, _, hG, hΔ => by
      rw [renG_claim ρ hG hΔ]
      trivial
  | _, _, _, _, _, .ty_let_tree _ _ _ _, hp, _, _, _, _, _, _, _ => hp.elim
/-- **The spine of a comparison through the chain.** -/
theorem dclSub_ren : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {S U : Ty s} →
    (c : GSub G₁ Δ₁ S U) → dclSub c → {t : Sig} → (ρ : Rename s t) → {G₂ : Ctx t} →
    {Δ₂ : SCl t} → (hG : CtxRen ρ G₁ G₂) → (hΔ : ClRen ρ Δ₁ Δ₂) →
    dclSub (renGsub c ρ hG hΔ)
  | _, _, _, _, _, .subtyp_top, _, _, ρ, _, _, hG, hΔ => by
      rw [renGsub_top ρ hG hΔ]
      trivial
  | _, _, _, _, _, .subtyp_bot, _, _, ρ, _, _, hG, hΔ => by
      rw [renGsub_bot ρ hG hΔ]
      trivial
  | _, _, _, _, _, .subtyp_refl, _, _, ρ, _, _, hG, hΔ => by
      rw [renGsub_refl ρ hG hΔ]
      trivial
  | _, _, _, _, _, .subtyp_trans c₁ c₂, hc, _, ρ, _, _, hG, hΔ => by
      rw [renGsub_trans ρ hG hΔ]
      exact ⟨dclSub_ren c₁ hc.1 ρ hG hΔ, dclSub_ren c₂ hc.2 ρ hG hΔ⟩
  | _, _, _, _, _, .subtyp_and11, _, _, ρ, _, _, hG, hΔ => by
      rw [renGsub_and11 ρ hG hΔ]
      trivial
  | _, _, _, _, _, .subtyp_and12, _, _, ρ, _, _, hG, hΔ => by
      rw [renGsub_and12 ρ hG hΔ]
      trivial
  | _, _, _, _, _, .subtyp_and2 c₁ c₂, hc, _, ρ, _, _, hG, hΔ => by
      rw [renGsub_and2 ρ hG hΔ]
      exact ⟨dclSub_ren c₁ hc.1 ρ hG hΔ, dclSub_ren c₂ hc.2 ρ hG hΔ⟩
  | _, _, _, _, _, .subtyp_fld c, hc, _, ρ, _, _, hG, hΔ => by
      rw [renGsub_fld ρ hG hΔ]
      exact dclSub_ren c hc ρ hG hΔ
  | _, _, _, _, _, .subtyp_typ _ _, _, _, ρ, _, _, hG, hΔ => by
      rw [renGsub_typ ρ hG hΔ]
      trivial
  | _, _, _, _, _, .subtyp_sngl_pq d _ r, hc, _, ρ, _, _, hG, hΔ => by
      rw [renGsub_sngl_pq ρ hG hΔ]
      exact ⟨dclTy_ren d trivial hc.1 ρ hG hΔ, replOK_rename r ρ hc.2⟩
  | _, _, _, _, _, .subtyp_sngl_qp d _ r, hc, _, ρ, _, _, hG, hΔ => by
      rw [renGsub_sngl_qp ρ hG hΔ]
      exact ⟨dclTy_ren d trivial hc.1 ρ hG hΔ, replOK_rename r ρ hc.2⟩
  | _, _, _, _, _, .subtyp_sel2 d, hc, _, ρ, _, _, hG, hΔ => by
      rw [renGsub_sel2 ρ hG hΔ]
      exact declOK_ren d trivial hc ρ hG hΔ
  | _, _, _, _, _, .subtyp_sel1 d, hc, _, ρ, _, _, hG, hΔ => by
      rw [renGsub_sel1 ρ hG hΔ]
      exact declOK_ren d trivial hc ρ hG hΔ
  | _, _, _, _, _, .subtyp_all _ _, _, _, ρ, _, _, hG, hΔ => by
      rw [renGsub_all ρ hG hΔ]
      trivial
  | _, _, _, _, _, .subtyp_mu _, hc, _, _, _, _, _, _ => hc.elim
/-- **A declaration derivation in the class through the chain**, at every type. -/
theorem declOK_ren : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {e : Tm s} → {U : Ty s} →
    (d : GTy G₁ Δ₁ e U) → (hp : IsPath e) → declOK d → {t : Sig} → (ρ : Rename s t) →
    {G₂ : Ctx t} → {Δ₂ : SCl t} → (hG : CtxRen ρ G₁ G₂) → (hΔ : ClRen ρ Δ₁ Δ₂) →
    declOK (renG d hp ρ hG hΔ)
  | _, _, _, _, _, .ty_var _, _, _, _, ρ, _, _, hG, hΔ => by
      rw [renG_var ρ hG hΔ]
      trivial
  | _, _, _, _, _, .ty_all_intro _, hp, _, _, _, _, _, _, _ => hp.elim
  | _, _, _, _, _, .ty_all_elim _ _, hp, _, _, _, _, _, _, _ => hp.elim
  | _, _, _, _, _, .ty_new_intro _, hp, _, _, _, _, _, _, _ => hp.elim
  | _, _, _, _, _, .ty_new_elim d, _, hd, _, ρ, _, _, hG, hΔ => by
      rw [renG_new_elim ρ hG hΔ]
      exact precTy_ren d trivial hd ρ hG hΔ
  | _, _, _, _, _, .ty_rcd_intro _, _, hd, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_let _ _, hp, _, _, _, _, _, _, _ => hp.elim
  | _, _, _, _, _, .ty_sngl _ _, _, hd, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_path_elim _ _, _, hd, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_rec_intro _, _, hd, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_rec_elim d, _, hd, _, ρ, _, _, hG, hΔ => by
      rw [renG_rec_elim ρ hG hΔ]
      exact (declOK_gretype _ _).mpr (precTy_ren d trivial hd ρ hG hΔ)
  | _, _, _, _, _, .ty_and_intro _ _, _, hd, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_sub d c, hp, hd, _, ρ, _, _, hG, hΔ => by
      rw [renG_sub ρ hG hΔ]
      exact match hd with
        | .inl hd' => Or.inl ⟨precTy_ren d hp hd'.1 ρ hG hΔ, isAndProj_ren c hd'.2 ρ hG hΔ⟩
        | .inr hd' => Or.inr ⟨declOK_ren d hp hd'.1 ρ hG hΔ, typOK_ren c hd'.2 ρ hG hΔ⟩
  | _, _, _, _, _, .ty_claim _, _, _, _, ρ, _, _, hG, hΔ => by
      rw [renG_claim ρ hG hΔ]
      trivial
  | _, _, _, _, _, .ty_let_tree _ _ _ _, hp, _, _, _, _, _, _, _ => hp.elim
/-- **A comparison of type declarations in the class through the chain.** -/
theorem typOK_ren : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {S U : Ty s} →
    (c : GSub G₁ Δ₁ S U) → typOK c → {t : Sig} → (ρ : Rename s t) → {G₂ : Ctx t} →
    {Δ₂ : SCl t} → (hG : CtxRen ρ G₁ G₂) → (hΔ : ClRen ρ Δ₁ Δ₂) →
    typOK (renGsub c ρ hG hΔ)
  | _, _, _, _, _, .subtyp_top, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_bot, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_refl, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_trans _ _, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_and11, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_and12, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_and2 _ _, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_fld _, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_typ cL cU, hc, _, ρ, _, _, hG, hΔ => by
      rw [renGsub_typ ρ hG hΔ]
      exact ⟨dclSub_ren cL hc.1 ρ hG hΔ, dclSub_ren cU hc.2 ρ hG hΔ⟩
  | _, _, _, _, _, .subtyp_sngl_pq _ _ _, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_sngl_qp _ _ _, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_sel2 _, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_sel1 _, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_all _ _, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_mu _, hc, _, _, _, _, _, _ => hc.elim
end

end

/-- **Every row of the condition is kept by the chain.** -/
theorem imgAt_ren {s t : Sig} {G₁ : Ctx s} {Δ₁ : SCl s} {G₂ : Ctx t} {Δ₂ : SCl t} (n : Need)
    {p : Path s} {U : Ty s} (d : GTy G₁ Δ₁ (.path p) U) (hd : imgAt n d) (ρ : Rename s t)
    (hG : CtxRen ρ G₁ G₂) (hΔ : ClRen ρ Δ₁ Δ₂) : imgAt n (renG d trivial ρ hG hΔ) := by
  cases n with
  | plain => exact dclTy_ren d trivial hd ρ hG hΔ
  | decl => exact ⟨dclTy_ren d trivial hd.1 ρ hG hΔ, declOK_ren d trivial hd.2 ρ hG hΔ⟩
  | prec => exact ⟨dclTy_ren d trivial hd.1 ρ hG hΔ, precTy_ren d trivial hd.2 ρ hG hΔ⟩

/-! ## The lifted families -/

section
variable {s t : Sig} {σ : PathSubst s t} {G₁ : Ctx s} {G₂ : Ctx t} {Δ₂ : SCl t}

/-- A row, through the two inclusions and a move along an equation of types. -/
theorem imgAt_incl_retype (n : Need) {u : Tm t} {T U : Ty t} (e : T = U) (x : STy G₂ Δ₂ u T)
    (h : tyTF (retype e x)) :
    imgAt n (ginc (incl (retype e x) h)) ↔ imgAt n (ginc (incl x (tyTF_retype e x h))) := by
  rw [ginc_incl_retype]
  exact imgAt_gretype n e _

/-- **Under a variable binder, with any claims at the new variable**: the accepted lifted
family satisfies the condition. -/
theorem ImgOK.consN {hG : GCtxSub σ G₁ G₂ Δ₂} (hI : ImgOK hG) (S : Ty s)
    (N : Path (t,x) → Label → Option (Ty (t,x) × Ty (t,x))) : ImgOK (hG.consN S N) := by
  intro y
  match y with
  | .here =>
      show imgAt (need S.weaken)
        (ginc (incl (retype (weaken_subst S σ).symm (.ty_var rfl)) (tyTF_path _)))
      exact (imgAt_incl_retype _ _ _ _).mpr (imgAt_var _ _)
  | .there y' =>
      show imgAt (need (G₁.lookup y').weaken)
        (ginc (incl (retype (weaken_subst (G₁.lookup y') σ).symm
          (rn_ty (toS (toF (hG y') trivial) trivial) trivial Rename.succ
            (CtxRen.succ_cons G₂ (S.subst σ)) (ClRen.succ_cons Δ₂ N))) (tyTF_path _)))
      rw [need_weaken]
      exact (imgAt_incl_retype _ _ _ _).mpr (imgAt_ren _ (hG y') (hI y') _ _ _)

/-- **Under a variable binder, with the lifted claims.** -/
theorem ImgOK.cons {hG : GCtxSub σ G₁ G₂ Δ₂} (hI : ImgOK hG) (S : Ty s) : ImgOK (hG.cons S) :=
  hI.consN S _

/-- **Under a precise self binder, with any claims at the self.** -/
theorem ImgOK.consSelfN {hG : GCtxSub σ G₁ G₂ Δ₂} (hI : ImgOK hG) (T : Ty (s,x))
    (N : Path (t,x) → Label → Option (Ty (t,x) × Ty (t,x))) : ImgOK (hG.consSelfN T N) := by
  intro y
  match y with
  | .here => exact imgAt_var _ _
  | .there y' =>
      show imgAt (need (G₁.lookup y').weaken)
        (ginc (incl (retype (weaken_subst (G₁.lookup y') σ).symm
          (rn_ty (toS (toF (hG y') trivial) trivial) trivial Rename.succ
            (CtxRen.succ_consSelf G₂ (T.subst σ.lift)) (ClRen.succ_cons Δ₂ N))) (tyTF_path _)))
      rw [need_weaken]
      exact (imgAt_incl_retype _ _ _ _).mpr (imgAt_ren _ (hG y') (hI y') _ _ _)

/-- **Under a precise self binder, with the lifted claims.** -/
theorem ImgOK.consSelf {hG : GCtxSub σ G₁ G₂ Δ₂} (hI : ImgOK hG) (T : Ty (s,x)) :
    ImgOK (hG.consSelf T) :=
  hI.consSelfN T _

end

/-! ## The families of the accepted corollaries -/

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- **The removal of the newest variable**: the replacement derivation at the row of the
declared type of the variable. -/
theorem imgOK_one_cons {p : Path s} {V : Ty s} (hp : GTy G Δ (.path p) V) (h : imgOK V hp) :
    ImgOK (GCtxSub.one_cons hp) := by
  intro y
  match y with
  | .here =>
      show imgAt (need V.weaken) (gretype (Ty.weaken_substPath V p).symm hp)
      rw [need_weaken]
      exact (imgAt_gretype _ _ _).mpr h
  | .there y' =>
      show imgAt (need (G.lookup y').weaken)
        (gretype (Ty.weaken_substPath (G.lookup y') p).symm (.ty_var rfl))
      exact (imgAt_gretype _ _ _).mpr (imgAt_var _ _)

/-- **The removal of a precise self**: the replacement derivation at the row of the body of
the recursive type. -/
theorem imgOK_one_self {p : Path s} {T : Ty (s,x)} (hp : GTy G Δ (.path p) (T.substPath p))
    (h : imgOK T hp) : ImgOK (GCtxSub.one_self hp) := by
  intro y
  match y with
  | .here => exact h
  | .there y' =>
      show imgAt (need (G.lookup y').weaken)
        (gretype (Ty.weaken_substPath (G.lookup y') p).symm (.ty_var rfl))
      exact (imgAt_gretype _ _ _).mpr (imgAt_var _ _)

/-- **The removal of a precise self, at the unfolding of a precise reading.** -/
theorem imgOK_self_of_prec {p : Path s} {T : Ty (s,x)} (hp : GTy G Δ (.path p) (.mu T))
    (h₁ : dclTy hp) (h₂ : precTy hp) : ImgOK (GCtxSub.one_self (.ty_rec_elim hp)) :=
  imgOK_one_self _ (imgAt_of_prec _ h₁ (precTy_rec_elim.mpr h₂))

/-- **The weakening family satisfies the condition**: every image is the variable rule. -/
theorem imgOK_gctx_wk (G : Ctx s) (W : Ty s) (Δ' : SCl (s,x)) : ImgOK (gctx_wk G W Δ') :=
  fun _ => (imgAt_gretype _ _ _).mpr (imgAt_var _ _)

/-- **The weakening family past a precise self satisfies the condition.** -/
theorem imgOK_gctx_wkSelf (G : Ctx s) (T : Ty (s,x)) (Δ' : SCl (s,x)) :
    ImgOK (gctx_wkSelf G T Δ') :=
  fun _ => (imgAt_gretype _ _ _).mpr (imgAt_var _ _)

/-! ## Single-variable substitution -/

/-- **A typing in the class, a path for a variable.** -/
theorem dclTy_gsubst_tm {p : Path s} {V : Ty s} {e : Tm (s,x)} {U : Ty (s,x)}
    (hp : GTy G Δ (.path p) V) (hI : imgOK V hp) (d : GTy (G.cons V) Δ.lift e U)
    (hd : dclTy d) : dclTy (gsubst_tm hp d) :=
  dclTy_subst d hd _ _ _ (imgOK_one_cons hp hI)

/-- **A typing of an application in the class, a path for a variable.** -/
theorem dclApp_gsubst_tm {p : Path s} {V : Ty s} {e : Tm (s,x)} {U : Ty (s,x)}
    (hp : GTy G Δ (.path p) V) (hI : imgOK V hp) (d : GTy (G.cons V) Δ.lift e U)
    (hd : dclApp d) : dclApp (gsubst_tm hp d) :=
  dclApp_subst d hd _ _ _ (imgOK_one_cons hp hI)

/-- **A declaration derivation in the class, a path for a variable.** -/
theorem declOK_gsubst_tm {p : Path s} {V : Ty s} {q : Path (s,x)} {A : Label}
    {L U : Ty (s,x)} (hp : GTy G Δ (.path p) V) (hI : imgOK V hp)
    (d : GTy (G.cons V) Δ.lift (.path q) (.rcd (.typ A L U))) (hd : declOK d) :
    declOK (gsubst_tm hp d) :=
  declOK_subst d hd _ _ _ (imgOK_one_cons hp hI) A L U rfl

/-- **A comparison in the class, a path for a variable.** -/
theorem dclSub_gsubst_sub {p : Path s} {V : Ty s} {S U : Ty (s,x)} (hp : GTy G Δ (.path p) V)
    (hI : imgOK V hp) (c : GSub (G.cons V) Δ.lift S U) (hc : dclSub c) :
    dclSub (gsubst_sub hp c) :=
  dclSub_subst c hc _ _ _ (imgOK_one_cons hp hI)

/-- **A comparison of type declarations in the class, a path for a variable.** -/
theorem typOK_gsubst_sub {p : Path s} {V : Ty s} {S U : Ty (s,x)} (hp : GTy G Δ (.path p) V)
    (hI : imgOK V hp) (c : GSub (G.cons V) Δ.lift S U) (hc : typOK c) :
    typOK (gsubst_sub hp c) :=
  typOK_subst c hc _ _ _ (imgOK_one_cons hp hI)

/-- **A typing of an application under one further binder, a path for the outer variable**: the
accepted substitution at the lifted family. -/
theorem dclApp_subst_under {p : Path s} {V : Ty s} (S : Ty (s,x)) {e : Tm ((s,x),x)}
    {U : Ty ((s,x),x)} (hp : GTy G Δ (.path p) V) (hI : imgOK V hp)
    (d : GTy ((G.cons V).cons S) Δ.lift.lift e U) (hd : dclApp d) :
    dclApp (sb_gty d (PathSubst.one p).lift ((GCtxSub.one_cons hp).cons S)
      (ClSub.one Δ p).lift) :=
  dclApp_subst d hd _ _ _ ((imgOK_one_cons hp hI).cons S)

/-- **A typing under one further binder, a path for the outer variable.** -/
theorem dclTy_subst_under {p : Path s} {V : Ty s} (S : Ty (s,x)) {e : Tm ((s,x),x)}
    {U : Ty ((s,x),x)} (hp : GTy G Δ (.path p) V) (hI : imgOK V hp)
    (d : GTy ((G.cons V).cons S) Δ.lift.lift e U) (hd : dclTy d) :
    dclTy (sb_gty d (PathSubst.one p).lift ((GCtxSub.one_cons hp).cons S)
      (ClSub.one Δ p).lift) :=
  dclTy_subst d hd _ _ _ ((imgOK_one_cons hp hI).cons S)

/-! ## Weakening -/

/-- **Weakening keeps the spine of a typing.** -/
theorem dclTy_gweaken (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {e : Tm s} {U : Ty s} (d : GTy G Δ e U) (hd : dclTy d) : dclTy (gweaken W N d) :=
  (dclTy_gtm_cast _ _ _).mpr (dclTy_subst d hd _ _ _ (imgOK_gctx_wk G W _))

/-- **Weakening keeps the spine of a typing of an application.** -/
theorem dclApp_gweaken (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {e : Tm s} {U : Ty s} (d : GTy G Δ e U) (hd : dclApp d) : dclApp (gweaken W N d) :=
  (dclApp_gtm_cast _ _ _).mpr (dclApp_subst d hd _ _ _ (imgOK_gctx_wk G W _))

/-- **Weakening keeps a declaration derivation in the class.** -/
theorem declOK_gweaken (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {p : Path s} {A : Label} {L U : Ty s} (d : GTy G Δ (.path p) (.rcd (.typ A L U)))
    (hd : declOK d) : declOK (gweaken W N d) :=
  (declOK_gtm_cast _ _ _).mpr (declOK_subst d hd _ _ _ (imgOK_gctx_wk G W _) A L U rfl)

/-- **Weakening keeps the spine of a comparison.** -/
theorem dclSub_gweakenSub (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {S U : Ty s} (c : GSub G Δ S U) (hc : dclSub c) : dclSub (gweakenSub W N c) :=
  (dclSub_gsubCast _ _ _).mpr (dclSub_subst c hc _ _ _ (imgOK_gctx_wk G W _))

/-- **Weakening below a parameter is the accepted substitution at the lifted weakening
family**, up to the equations of its indices. -/
theorem gweakenUnder_heq (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {S : Ty s} {e : Tm (s,x)} {U : Ty (s,x)} (d : GTy (G.cons S) Δ.lift e U) :
    HEq (gweakenUnder W N d)
      (sb_gty d wkS.lift ((gctx_wk G W (Δ.cons N)).cons S) (clSub_wk Δ N).lift) := by
  unfold gweakenUnder
  repeat (first | exact HEq.rfl | apply HEq.trans (heq_mp _ _))

/-- **Weakening below a parameter keeps the spine of a typing of an application.** -/
theorem dclApp_gweakenUnder (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {S : Ty s} {e : Tm (s,x)} {U : Ty (s,x)} (d : GTy (G.cons S) Δ.lift e U) (hd : dclApp d) :
    dclApp (gweakenUnder W N d) :=
  (dclApp_heq (by rw [ty_wk]) rfl
    (by rw [PathSubst.lift_ofRename, PDot.Source.Tm.subst_ofRename])
    (by rw [PathSubst.lift_ofRename, PDot.Source.Ty.subst_ofRename])
    (gweakenUnder_heq W N d)).mpr
    (dclApp_subst d hd _ _ _ ((imgOK_gctx_wk G W _).cons S))

/-- **Weakening below a parameter keeps the spine of a typing.** -/
theorem dclTy_gweakenUnder (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {S : Ty s} {e : Tm (s,x)} {U : Ty (s,x)} (d : GTy (G.cons S) Δ.lift e U) (hd : dclTy d) :
    dclTy (gweakenUnder W N d) :=
  (dclTy_heq (by rw [ty_wk]) rfl
    (by rw [PathSubst.lift_ofRename, PDot.Source.Tm.subst_ofRename])
    (by rw [PathSubst.lift_ofRename, PDot.Source.Ty.subst_ofRename])
    (gweakenUnder_heq W N d)).mpr
    (dclTy_subst d hd _ _ _ ((imgOK_gctx_wk G W _).cons S))

end

end ClassSubst

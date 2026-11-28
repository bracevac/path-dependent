import ClassSubst.Syntax

/-!
# The condition on the images of the variables, and the indexed precision lemma (GDOT-44, new)

The accepted substitution `AllocSubst.sb_gty`, `sb_gsub` takes a family
`hG : GCtxSub σ G₁ G₂ Δ₂`: for every variable `y`, an outer derivation `hG y` that the image of
`y` has the substituted declaration of `y`.  The condition of this file is a condition on
**those derivations**.  It is classified by the outer constructor of the declared type
`G₁.lookup y`, a type of the source scope:

```text
need (G₁.lookup y)        asked of  hG y

{A : L..U}     decl       dclTy (hG y)  and  declOK (hG y)
μ(z. T)        prec       dclTy (hG y)  and  precTy (hG y)
T ∧ U          prec       dclTy (hG y)  and  precTy (hG y)
{a : T}        prec       dclTy (hG y)  and  precTy (hG y)
⊤, ⊥, p.A, ∀(z : S) T, p.type
               plain      dclTy (hG y)
```

* `Need`, `need`: the three rows, and the row of a type.
* `imgAt`: what a row asks of a derivation.  `imgOK T d`: the row of `T`, asked of `d`.
* `ImgOK hG`: every image satisfies the row of its variable.  **A condition on the family that
  is given**: it has no existential quantifier, and it does not ask for another typing of the
  images.  It assumes no canonical form, no transport of bounds and no conclusion about a
  substituted derivation.

The row of a type is that of its renamings and substitutions (`need_rename`, `need_subst`,
`need_weaken`): they keep the outer constructor.

**A precise reading satisfies every row** (`imgAt_of_prec`): `declOK_of_prec` of GDOT-43.

**The indexed precision lemma** (`prec_subst`).  For a precise reading `d` of a path at a type
`U` of the source scope (`precTy d`: the variable rule, then unfoldings, field selections and
projections of intersections):

```text
precTy d        ImgOK hG
──────────────────────────────────────────
imgOK U (sb_gty d σ hG hΔ)
```

The substituted reading satisfies **the row of the type `U` it is read at**.  So:

* a reading that **ends at a recursive type, an intersection or a field declaration** is
  precise after substitution.  These are the premises that the composite rules of `declOK` ask
  to be precise: the unfolding `ty_rec_elim`, the field selection `ty_new_elim`, and the
  projection of an intersection;
* a reading that **ends at a type-member declaration** is a declaration derivation in the class
  after substitution.  It is **not** claimed precise: the reading that is the variable rule at
  `y : {A : L..U}` becomes the image `hG y`, which may be a subsumed declaration;
* a reading at any other type is in `dclTy`.

The proof is by recursion on `d`.  **The variable rule** becomes the image, moved along an
equation of types: the row of the declared type holds of it by `ImgOK`.  **Every composite
rule** has a premise at a recursive type, a field declaration or an intersection; the induction
hypothesis at that row gives a precise reading, and the rule applied to a precise reading is
precise, so it satisfies every row.  No step assumes that a precise reading stays precise.

`prec_subst_mu`, `prec_subst_trm`, `prec_subst_and`, `prec_subst_typ`: the lemma at each of the
four rows that have more than `dclTy`.
-/

namespace ClassSubst

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl ReplDec)
open SealSource
open SrcSubst (ClSub)
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore
open PreciseSel
open DeclSub

/-! ## The rows -/

/-- What the condition asks of the image of a variable, beyond `dclTy`. -/
inductive Need where
  /-- Nothing more. -/
  | plain
  /-- A declaration derivation in the class. -/
  | decl
  /-- A precise reading. -/
  | prec

/-- **The row of a declared type**, by its outer constructor. -/
def need {s : Sig} : Ty s → Need
  | .top => .plain
  | .bot => .plain
  | .rcd (.typ _ _ _) => .decl
  | .rcd (.trm _ _) => .prec
  | .and _ _ => .prec
  | .sel _ _ => .plain
  | .mu _ => .prec
  | .all _ _ => .plain
  | .sngl _ => .plain

/-- The row of a renamed type. -/
theorem need_rename {s t : Sig} (T : Ty s) (ρ : Rename s t) : need (T.rename ρ) = need T := by
  cases T with
  | rcd D => cases D <;> rfl
  | _ => rfl

/-- The row of a weakened type. -/
theorem need_weaken {s : Sig} (T : Ty s) : need T.weaken = need T := need_rename T _

/-- The row of a substituted type. -/
theorem need_subst {s t : Sig} (T : Ty s) (σ : PathSubst s t) : need (T.subst σ) = need T := by
  cases T with
  | rcd D => cases D <;> rfl
  | _ => rfl

section
variable {t : Sig} {G : Ctx t} {Δ : SCl t}

/-- **What a row asks of a derivation.** -/
def imgAt : Need → {e : Tm t} → {W : Ty t} → GTy G Δ e W → Prop
  | .plain, _, _, d => dclTy d
  | .decl, _, _, d => dclTy d ∧ declOK d
  | .prec, _, _, d => dclTy d ∧ precTy d

/-- **The condition on one image**: the row of the declared type `T`, a type of the source
scope, asked of the derivation `d` for the image. -/
def imgOK {s : Sig} (T : Ty s) {e : Tm t} {W : Ty t} (d : GTy G Δ e W) : Prop :=
  imgAt (need T) d

/-- Every row asks for `dclTy`. -/
theorem imgAt.dcl {n : Need} {e : Tm t} {W : Ty t} {d : GTy G Δ e W} (h : imgAt n d) :
    dclTy d := by
  cases n with
  | plain => exact h
  | decl => exact h.1
  | prec => exact h.1

/-- **A precise reading in `dclTy` satisfies every row.** -/
theorem imgAt_of_prec (n : Need) {e : Tm t} {W : Ty t} {d : GTy G Δ e W} (h₁ : dclTy d)
    (h₂ : precTy d) : imgAt n d := by
  cases n with
  | plain => exact h₁
  | decl => exact ⟨h₁, declOK_of_prec d h₂⟩
  | prec => exact ⟨h₁, h₂⟩

/-- A row at an equal type. -/
theorem imgAt_gretype (n : Need) {e : Tm t} {T U : Ty t} (h : T = U) (d : GTy G Δ e T) :
    imgAt n (gretype h d) ↔ imgAt n d := by
  subst h
  exact Iff.rfl

/-- The condition at an equal declared type. -/
theorem imgOK_congr {s : Sig} {T T' : Ty s} (h : T = T') {e : Tm t} {W : Ty t}
    {d : GTy G Δ e W} (hd : imgOK T d) : imgOK T' d := by
  subst h
  exact hd

/-- At a type-member declaration the condition gives a declaration derivation in the class. -/
theorem imgOK.decl {s : Sig} {A : Label} {L U : Ty s} {e : Tm t} {W : Ty t} {d : GTy G Δ e W}
    (h : imgOK (.rcd (.typ A L U)) d) : declOK d := h.2

/-- The variable rule satisfies every row. -/
theorem imgAt_var (n : Need) {y : BVar t .var} {T : Ty t} (h : G.lookup y = T) :
    imgAt n (.ty_var h : GTy G Δ (.path (.var y)) T) :=
  imgAt_of_prec n trivial precTy_var

end

/-- **The condition on the images**: for every variable, the row of its declared type holds of
the derivation that the family gives for its image. -/
def ImgOK {s t : Sig} {σ : PathSubst s t} {G₁ : Ctx s} {G₂ : Ctx t} {Δ₂ : SCl t}
    (hG : GCtxSub σ G₁ G₂ Δ₂) : Prop :=
  ∀ y : BVar s .var, imgOK (G₁.lookup y) (hG y)

/-! ## The indexed precision lemma -/

/-- **A substituted precise reading satisfies the row of the type it is read at.** -/
theorem prec_subst : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {e : Tm s} → {U : Ty s} →
    (d : GTy G₁ Δ₁ e U) → precTy d → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} →
    {Δ₂ : SCl t} → (hG : GCtxSub σ G₁ G₂ Δ₂) → (hΔ : ClSub σ Δ₁ Δ₂) → ImgOK hG →
    imgOK U (sb_gty d σ hG hΔ)
  | _, _, _, _, _, .ty_var h, _, _, _, _, _, hG, _, hI =>
      (imgAt_gretype _ _ _).mpr (imgOK_congr h (hI _))
  | _, _, _, _, _, .ty_all_intro _, hd, _, _, _, _, _, _, _ => by rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_all_elim _ _, hd, _, _, _, _, _, _, _ => by rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_new_intro _, hd, _, _, _, _, _, _, _ => by rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_new_elim d, hd, _, σ, _, _, hG, hΔ, hI =>
      have ih := prec_subst d (precTy_new_elim.mp hd) σ hG hΔ hI
      imgAt_of_prec _ ih.1 (precTy_new_elim.mpr ih.2)
  | _, _, _, _, _, .ty_rcd_intro _, hd, _, _, _, _, _, _, _ => by rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_let _ _, hd, _, _, _, _, _, _, _ => by rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_sngl _ _, hd, _, _, _, _, _, _, _ => by rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_path_elim _ _, hd, _, _, _, _, _, _, _ => by
      rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_rec_intro _, hd, _, _, _, _, _, _, _ => by rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_rec_elim d, hd, _, σ, _, _, hG, hΔ, hI =>
      have ih := prec_subst d (precTy_rec_elim.mp hd) σ hG hΔ hI
      (imgAt_gretype _ _ _).mpr (imgAt_of_prec _ ih.1 (precTy_rec_elim.mpr ih.2))
  | _, _, _, _, _, .ty_and_intro _ _, hd, _, _, _, _, _, _, _ => by
      rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_sub (T := S) d c, hd, _, σ, _, _, hG, hΔ, hI => by
      have hd' := precTy_sub.mp hd
      have ih := prec_subst d hd'.1 σ hG hΔ hI
      have hn : need S = .prec := by
        obtain ⟨T₁, T₂, e⟩ := isAndProj_and c hd'.2
        rw [e]
        rfl
      unfold imgOK at ih
      rw [hn] at ih
      have hc := isAndProj_subst c hd'.2 σ hG hΔ
      exact imgAt_of_prec _ ⟨ih.1, isAndProj_dcl _ hc⟩ (precTy_sub.mpr ⟨ih.2, hc⟩)
  | _, _, _, _, _, .ty_claim _, hd, _, _, _, _, _, _, _ => by rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_let_tree _ _ _ _, hd, _, _, _, _, _, _, _ => by
      rw [precTy] at hd; exact hd.elim

/-! ## The lemma at each row -/

section
variable {s t : Sig} {G₁ : Ctx s} {Δ₁ : SCl s} {σ : PathSubst s t} {G₂ : Ctx t} {Δ₂ : SCl t}

/-- **A precise reading at a recursive type is precise after substitution**: the premise of an
unfolding. -/
theorem prec_subst_mu {e : Tm s} {T : Ty (s,x)} (d : GTy G₁ Δ₁ e (.mu T)) (hd : precTy d)
    (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) (hI : ImgOK hG) :
    precTy (sb_gty d σ hG hΔ) :=
  (prec_subst d hd σ hG hΔ hI).2

/-- **A precise reading at a field declaration is precise after substitution**: the premise of
a field selection. -/
theorem prec_subst_trm {e : Tm s} {a : Label} {T : Ty s} (d : GTy G₁ Δ₁ e (.rcd (.trm a T)))
    (hd : precTy d) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) (hI : ImgOK hG) :
    precTy (sb_gty d σ hG hΔ) :=
  (prec_subst d hd σ hG hΔ hI).2

/-- **A precise reading at an intersection is precise after substitution**: the premise of a
projection. -/
theorem prec_subst_and {e : Tm s} {T U : Ty s} (d : GTy G₁ Δ₁ e (.and T U)) (hd : precTy d)
    (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) (hI : ImgOK hG) :
    precTy (sb_gty d σ hG hΔ) :=
  (prec_subst d hd σ hG hΔ hI).2

/-- **A precise reading at a type-member declaration is a declaration derivation in the class
after substitution.**  It need not be precise. -/
theorem prec_subst_typ {e : Tm s} {A : Label} {L U : Ty s}
    (d : GTy G₁ Δ₁ e (.rcd (.typ A L U))) (hd : precTy d) (hG : GCtxSub σ G₁ G₂ Δ₂)
    (hΔ : ClSub σ Δ₁ Δ₂) (hI : ImgOK hG) : declOK (sb_gty d σ hG hΔ) :=
  (prec_subst d hd σ hG hΔ hI).2

end

end ClassSubst

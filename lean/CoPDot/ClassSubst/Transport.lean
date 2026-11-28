import ClassSubst.Image

/-!
# The classes are kept by the accepted path substitution (GDOT-44, new)

Statements about **the derivations that the accepted functions `AllocSubst.sb_gty` and
`sb_gsub` return** (GDOT-40, unchanged), for the family `hG` and the claim condition `hΔ` that
they are given.  No other derivation of the substituted sequent is chosen.

```text
d : GTy G₁ Δ₁ e U             dclTy d     ImgOK hG
──────────────────────────────────────────────────────  dclTy_subst
dclTy (sb_gty d σ hG hΔ)

c : GSub G₁ Δ₁ S U            dclSub c    ImgOK hG
──────────────────────────────────────────────────────  dclSub_subst
dclSub (sb_gsub c σ hG hΔ)

d : GTy G₁ Δ₁ e {A : L..U}    declOK d    ImgOK hG
──────────────────────────────────────────────────────  declOK_subst
declOK (sb_gty d σ hG hΔ)

c : GSub G₁ Δ₁ S U            typOK c     ImgOK hG
──────────────────────────────────────────────────────  typOK_subst
typOK (sb_gsub c σ hG hΔ)
```

`hΔ : ClSub σ Δ₁ Δ₂` is the explicit claim premise of the accepted substitution; the class
proofs do not inspect it.  The substitution is arbitrary: no renaming, no injectivity, images
that are paths with fields.

**One mutual recursion on the source derivations**, with the same calls as the definition of
the four classes:

* `dclTy_subst`.  The variable rule becomes the image of the variable: `dclTy` of it is in
  every row of the condition.  The alias rule keeps its restriction by `noMuSel_subst`.  The
  rules for a function, a literal and a `let` are in the class whatever their premises are, so
  the recursion does not go under a binder.
* `dclSub_subst`.  The two replacement rules keep their restriction by `replOK_subst`.  **The
  two selection rules** ask `declOK` of the substituted declaration premise: `declOK_subst`,
  at the type-member declaration that the premise is at.  The comparison of two type
  declarations and of two function types is in the class whatever its premises are.  The rule
  for recursive types is outside the class.
* `declOK_subst`, **stated at a type-member declaration**.  `declOK` of the variable rule is
  `True` at every type; the substituted variable rule is the image, and the condition gives
  `declOK` of the image only in the row of a type-member declaration.  So the statement keeps
  the declaration in its hypothesis `W = {A : L..U}`.
  * The variable rule: the image, by the row `decl`.
  * Field selection, unfolding, and subsumption by a projection: the premise is a precise
    reading at a field declaration, a recursive type or an intersection; the indexed precision
    lemma `prec_subst` gives a precise reading after substitution.
  * Subsumption by a comparison of type declarations (`typOK`): the premise is at a type-member
    declaration again (`typOK_src`), so the recursion applies to it, and `typOK_subst` to the
    comparison.
  * The claim rule stays the claim rule.
* `typOK_subst`: the two bound comparisons, by `dclSub_subst`.

**The application** (`dclApp_subst`): the substituted typing of an application is in `dclApp`,
including under outer subsumption.  The argument typing and the outer comparisons stay
unrestricted, as in `dclApp`.

**The row of the type of a derivation** (`imgOK_subst`): a derivation that satisfies the row of
its own type satisfies that row after the accepted substitution.  At the row `decl` this is
`declOK_subst`, at the row `prec` the indexed precision lemma.  So the condition on images is
itself kept when an image is substituted further.

`declOK_subst_path`, `dclTy_subst_path`: the forms for a path.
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

/-- A comparison in `typOK` starts at a type-member declaration. -/
theorem typOK_src {s : Sig} {G : Ctx s} {Δ : SCl s} {S U : Ty s} (c : GSub G Δ S U)
    (h : typOK c) : ∃ (A : Label) (L₀ U₀ : Ty s), S = .rcd (.typ A L₀ U₀) := by
  cases c with
  | subtyp_typ _ _ => exact ⟨_, _, _, rfl⟩
  | _ => exact h.elim

mutual
/-- **The spine of a typing, after the accepted substitution.** -/
theorem dclTy_subst : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {e : Tm s} → {U : Ty s} →
    (d : GTy G₁ Δ₁ e U) → dclTy d → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} →
    {Δ₂ : SCl t} → (hG : GCtxSub σ G₁ G₂ Δ₂) → (hΔ : ClSub σ Δ₁ Δ₂) → ImgOK hG →
    dclTy (sb_gty d σ hG hΔ)
  | _, _, _, _, _, .ty_var _, _, _, _, _, _, _, _, hI => (dclTy_gretype _ _).mpr (hI _).dcl
  | _, _, _, _, _, .ty_all_intro _, _, _, _, _, _, _, _, _ => trivial
  | _, _, _, _, _, .ty_all_elim _ _, _, _, _, _, _, _, _, _ => (dclTy_gretype _ _).mpr trivial
  | _, _, _, _, _, .ty_new_intro _, _, _, _, _, _, _, _, _ => trivial
  | _, _, _, _, _, .ty_new_elim d, hd, _, σ, _, _, hG, hΔ, hI => dclTy_subst d hd σ hG hΔ hI
  | _, _, _, _, _, .ty_rcd_intro d, hd, _, σ, _, _, hG, hΔ, hI => dclTy_subst d hd σ hG hΔ hI
  | _, _, _, _, _, .ty_let _ _, _, _, _, _, _, _, _, _ => trivial
  | _, _, _, _, U, .ty_sngl d₁ d₂, hd, _, σ, _, _, hG, hΔ, hI =>
      ⟨dclTy_subst d₁ hd.1 σ hG hΔ hI, dclTy_subst d₂ hd.2.1 σ hG hΔ hI,
        noMuSel_subst U σ hd.2.2⟩
  | _, _, _, _, _, .ty_path_elim d₁ _, hd, _, σ, _, _, hG, hΔ, hI =>
      dclTy_subst d₁ hd σ hG hΔ hI
  | _, _, _, _, _, .ty_rec_intro d, hd, _, σ, _, _, hG, hΔ, hI =>
      (dclTy_gretype _ _).mpr (dclTy_subst d hd σ hG hΔ hI)
  | _, _, _, _, _, .ty_rec_elim d, hd, _, σ, _, _, hG, hΔ, hI =>
      (dclTy_gretype _ _).mpr (dclTy_subst d hd σ hG hΔ hI)
  | _, _, _, _, _, .ty_and_intro d₁ d₂, hd, _, σ, _, _, hG, hΔ, hI =>
      ⟨dclTy_subst d₁ hd.1 σ hG hΔ hI, dclTy_subst d₂ hd.2 σ hG hΔ hI⟩
  | _, _, _, _, _, .ty_sub d c, hd, _, σ, _, _, hG, hΔ, hI =>
      ⟨dclTy_subst d hd.1 σ hG hΔ hI, dclSub_subst c hd.2 σ hG hΔ hI⟩
  | _, _, _, _, _, .ty_claim _, _, _, _, _, _, _, _, _ => trivial
  | _, _, _, _, _, .ty_let_tree _ _ _ _, _, _, _, _, _, _, _, _ => trivial
/-- **The spine of a comparison, after the accepted substitution.** -/
theorem dclSub_subst : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {S U : Ty s} →
    (c : GSub G₁ Δ₁ S U) → dclSub c → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} →
    {Δ₂ : SCl t} → (hG : GCtxSub σ G₁ G₂ Δ₂) → (hΔ : ClSub σ Δ₁ Δ₂) → ImgOK hG →
    dclSub (sb_gsub c σ hG hΔ)
  | _, _, _, _, _, .subtyp_top, _, _, _, _, _, _, _, _ => trivial
  | _, _, _, _, _, .subtyp_bot, _, _, _, _, _, _, _, _ => trivial
  | _, _, _, _, _, .subtyp_refl, _, _, _, _, _, _, _, _ => trivial
  | _, _, _, _, _, .subtyp_trans c₁ c₂, hc, _, σ, _, _, hG, hΔ, hI =>
      ⟨dclSub_subst c₁ hc.1 σ hG hΔ hI, dclSub_subst c₂ hc.2 σ hG hΔ hI⟩
  | _, _, _, _, _, .subtyp_and11, _, _, _, _, _, _, _, _ => trivial
  | _, _, _, _, _, .subtyp_and12, _, _, _, _, _, _, _, _ => trivial
  | _, _, _, _, _, .subtyp_and2 c₁ c₂, hc, _, σ, _, _, hG, hΔ, hI =>
      ⟨dclSub_subst c₁ hc.1 σ hG hΔ hI, dclSub_subst c₂ hc.2 σ hG hΔ hI⟩
  | _, _, _, _, _, .subtyp_fld c, hc, _, σ, _, _, hG, hΔ, hI => dclSub_subst c hc σ hG hΔ hI
  | _, _, _, _, _, .subtyp_typ _ _, _, _, _, _, _, _, _, _ => trivial
  | _, _, _, _, _, .subtyp_sngl_pq d _ r, hc, _, σ, _, _, hG, hΔ, hI =>
      ⟨dclTy_subst d hc.1 σ hG hΔ hI, replOK_subst r σ hc.2⟩
  | _, _, _, _, _, .subtyp_sngl_qp d _ r, hc, _, σ, _, _, hG, hΔ, hI =>
      ⟨dclTy_subst d hc.1 σ hG hΔ hI, replOK_subst r σ hc.2⟩
  | _, _, _, _, _, .subtyp_sel2 d, hc, _, σ, _, _, hG, hΔ, hI =>
      declOK_subst d hc σ hG hΔ hI _ _ _ rfl
  | _, _, _, _, _, .subtyp_sel1 d, hc, _, σ, _, _, hG, hΔ, hI =>
      declOK_subst d hc σ hG hΔ hI _ _ _ rfl
  | _, _, _, _, _, .subtyp_all _ _, _, _, _, _, _, _, _, _ => trivial
  | _, _, _, _, _, .subtyp_mu _, hc, _, _, _, _, _, _, _ => hc.elim
/-- **A declaration derivation in the class, after the accepted substitution**: at a
type-member declaration. -/
theorem declOK_subst : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {e : Tm s} → {W : Ty s} →
    (d : GTy G₁ Δ₁ e W) → declOK d → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} →
    {Δ₂ : SCl t} → (hG : GCtxSub σ G₁ G₂ Δ₂) → (hΔ : ClSub σ Δ₁ Δ₂) → ImgOK hG →
    (A : Label) → (L U : Ty s) → W = .rcd (.typ A L U) → declOK (sb_gty d σ hG hΔ)
  | _, _, _, _, _, .ty_var h, _, _, _, _, _, _, _, hI, _, _, _, e =>
      (declOK_gretype _ _).mpr (imgOK_congr (h.trans e) (hI _)).decl
  | _, _, _, _, _, .ty_all_intro _, hd, _, _, _, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_all_elim _ _, hd, _, _, _, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_new_intro _, hd, _, _, _, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_new_elim d, hd, _, σ, _, _, hG, hΔ, hI, _, _, _, _ =>
      (prec_subst d hd σ hG hΔ hI).2
  | _, _, _, _, _, .ty_rcd_intro _, hd, _, _, _, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_let _ _, hd, _, _, _, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_sngl _ _, hd, _, _, _, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_path_elim _ _, hd, _, _, _, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_rec_intro _, hd, _, _, _, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_rec_elim d, hd, _, σ, _, _, hG, hΔ, hI, _, _, _, _ =>
      (declOK_gretype _ _).mpr (prec_subst d hd σ hG hΔ hI).2
  | _, _, _, _, _, .ty_and_intro _ _, hd, _, _, _, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_sub (T := S) d c, hd, _, σ, _, _, hG, hΔ, hI, _, _, _, _ =>
      match hd with
      | .inl h => by
          have ih := prec_subst d h.1 σ hG hΔ hI
          have hn : need S = .prec := by
            obtain ⟨T₁, T₂, e⟩ := isAndProj_and c h.2
            rw [e]
            rfl
          unfold imgOK at ih
          rw [hn] at ih
          exact Or.inl ⟨ih.2, isAndProj_subst c h.2 σ hG hΔ⟩
      | .inr h =>
          match typOK_src c h.2 with
          | ⟨A₀, L₀, U₀, e₀⟩ =>
              Or.inr ⟨declOK_subst d h.1 σ hG hΔ hI A₀ L₀ U₀ e₀, typOK_subst c h.2 σ hG hΔ hI⟩
  | _, _, _, _, _, .ty_claim _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _, _, _, _, _, .ty_let_tree _ _ _ _, hd, _, _, _, _, _, _, _, _, _, _, _ => hd.elim
/-- **A comparison of type declarations in the class, after the accepted substitution.** -/
theorem typOK_subst : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {S U : Ty s} →
    (c : GSub G₁ Δ₁ S U) → typOK c → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} →
    {Δ₂ : SCl t} → (hG : GCtxSub σ G₁ G₂ Δ₂) → (hΔ : ClSub σ Δ₁ Δ₂) → ImgOK hG →
    typOK (sb_gsub c σ hG hΔ)
  | _, _, _, _, _, .subtyp_top, hc, _, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_bot, hc, _, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_refl, hc, _, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_trans _ _, hc, _, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_and11, hc, _, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_and12, hc, _, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_and2 _ _, hc, _, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_fld _, hc, _, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_typ cL cU, hc, _, σ, _, _, hG, hΔ, hI =>
      ⟨dclSub_subst cL hc.1 σ hG hΔ hI, dclSub_subst cU hc.2 σ hG hΔ hI⟩
  | _, _, _, _, _, .subtyp_sngl_pq _ _ _, hc, _, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_sngl_qp _ _ _, hc, _, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_sel2 _, hc, _, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_sel1 _, hc, _, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_all _ _, hc, _, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_mu _, hc, _, _, _, _, _, _, _ => hc.elim
end

/-! ## The application, and the forms for a path -/

/-- **The spine of a typing of an application, after the accepted substitution**, including
under outer subsumption. -/
theorem dclApp_subst : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {e : Tm s} → {U : Ty s} →
    (d : GTy G₁ Δ₁ e U) → dclApp d → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} →
    {Δ₂ : SCl t} → (hG : GCtxSub σ G₁ G₂ Δ₂) → (hΔ : ClSub σ Δ₁ Δ₂) → ImgOK hG →
    dclApp (sb_gty d σ hG hΔ)
  | _, _, _, _, _, .ty_var _, hd, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_all_intro _, hd, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_all_elim d _, hd, _, σ, _, _, hG, hΔ, hI =>
      (dclApp_gretype _ _).mpr (dclTy_subst d hd σ hG hΔ hI)
  | _, _, _, _, _, .ty_new_intro _, hd, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_new_elim _, hd, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_rcd_intro _, hd, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_let _ _, hd, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_sngl _ _, hd, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_path_elim _ _, hd, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_rec_intro _, hd, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_rec_elim _, hd, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_and_intro _ _, hd, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_sub d _, hd, _, σ, _, _, hG, hΔ, hI => dclApp_subst d hd σ hG hΔ hI
  | _, _, _, _, _, .ty_claim _, hd, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_let_tree _ _ _ _, hd, _, _, _, _, _, _, _ => hd.elim

section
variable {s t : Sig} {G₁ : Ctx s} {Δ₁ : SCl s} {σ : PathSubst s t} {G₂ : Ctx t} {Δ₂ : SCl t}

/-- **The row of the type of a derivation is kept**: a derivation that satisfies the row of its
own type satisfies that row after the accepted substitution. -/
theorem imgOK_subst {e : Tm s} {U : Ty s} (d : GTy G₁ Δ₁ e U) (hd : imgOK U d)
    (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) (hI : ImgOK hG) :
    imgOK U (sb_gty d σ hG hΔ) := by
  cases U with
  | top => exact dclTy_subst d hd σ hG hΔ hI
  | bot => exact dclTy_subst d hd σ hG hΔ hI
  | rcd D =>
      cases D with
      | typ A L U' =>
          exact ⟨dclTy_subst d hd.1 σ hG hΔ hI, declOK_subst d hd.2 σ hG hΔ hI A L U' rfl⟩
      | trm a T => exact ⟨dclTy_subst d hd.1 σ hG hΔ hI, (prec_subst d hd.2 σ hG hΔ hI).2⟩
  | and T₁ T₂ => exact ⟨dclTy_subst d hd.1 σ hG hΔ hI, (prec_subst d hd.2 σ hG hΔ hI).2⟩
  | sel p A => exact dclTy_subst d hd σ hG hΔ hI
  | mu T => exact ⟨dclTy_subst d hd.1 σ hG hΔ hI, (prec_subst d hd.2 σ hG hΔ hI).2⟩
  | all S T => exact dclTy_subst d hd σ hG hΔ hI
  | sngl p => exact dclTy_subst d hd σ hG hΔ hI

/-- **A path typing in the class, after the accepted substitution.** -/
theorem dclTy_subst_path {p : Path s} {T : Ty s} (d : GTy G₁ Δ₁ (.path p) T) (hd : dclTy d)
    (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) (hI : ImgOK hG) :
    dclTy (sb_gty d σ hG hΔ) :=
  dclTy_subst d hd σ hG hΔ hI

/-- **A declaration derivation of a path in the class, after the accepted substitution.** -/
theorem declOK_subst_path {p : Path s} {A : Label} {L U : Ty s}
    (d : GTy G₁ Δ₁ (.path p) (.rcd (.typ A L U))) (hd : declOK d) (hG : GCtxSub σ G₁ G₂ Δ₂)
    (hΔ : ClSub σ Δ₁ Δ₂) (hI : ImgOK hG) : declOK (sb_gty d σ hG hΔ) :=
  declOK_subst d hd σ hG hΔ hI A L U rfl

end

end ClassSubst

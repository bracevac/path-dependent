import TermClass.Class

/-!
# The certificate is kept by the accepted path substitution (GDOT-45, new)

A statement about **the derivation that the accepted function `AllocSubst.sb_gty` returns**
(GDOT-40, unchanged), for the family `hG` and the claim condition `hΔ` that it is given:

```text
d : GTy G₁ Δ₁ e U          tmOK d
hG : GCtxSub σ G₁ G₂ Δ₂    ImgOK hG
hΔ : ClSub σ Δ₁ Δ₂
──────────────────────────────────────  tmOK_subst
tmOK (sb_gty d σ hG hΔ)
```

No other typing of the substituted term is chosen, no substitution function is defined, and no
class is changed.  `ImgOK` is the condition of GDOT-44 on the derivations of the given family.

**The recursion** is structural on `d`, with the calls of the definition of `tmOK`:

* **A path** (`tmOK_subst_path`): the certificate is `dclTy`, and `dclTy_subst` of GDOT-44
  applies.  The substituted term is a path, so the result is a certificate again.
* **An application** `ty_all_elim d₁ d₂` with domain `S`.  The accepted substitution returns
  `ty_all_elim` at the substituted premises, moved along an equation of types (`tmOK_gretype`).
  The function typing by `dclTy_subst`.  **The argument**: `d₂` satisfies the row of `S`, the
  type it is at, so the substituted `d₂` satisfies the row of `S` (`imgOK_subst`, GDOT-44).  The
  certificate of the substituted application asks the row of **its** domain, `S.subst σ`.
  **The two rows are the same row** (`need_subst`): a substitution keeps the outer constructor
  of a type.  `imgOK_subst_ty` states this.
* **A function**: the accepted substitution goes under the parameter with the lifted
  substitution and the family `hG.cons S`.  That family satisfies the condition
  (`ImgOK.cons`, GDOT-44), so the recursion applies to the body.
* **An ordinary `let`**: the initializer by the recursion; the body under the variable with
  `hG.cons T`, and the result moved along the equation for its weakened type (`weaken_subst`),
  by `tmOK_gretype`.
* **Subsumption**: at a path, the path case; at another term, the recursion on the premise.
  The comparison is not read, before or after.
* **The two excluded rules** have no certificate, so there is nothing to transport.  That the
  accepted substitution has cases for them is not used.

**Corollaries for the accepted lemmas** (none of them is changed):

* `tmOK_gsubst_tm`: **a certified body and a replacement derivation that satisfies the row of
  the declared type of the removed variable give a certificate of the substituted body**,
  `gsubst_tm hp d`.  The certificate is recursive: it covers the calls inside the body, the
  bodies of the functions in it and the parts of its `let`s.
* `tmOK_beta`: the same from a certified call.  If `ty_all_elim d₁ d₂` is certified and `d` is a
  certified typing of a term under a variable declared at the domain of that call, then
  `gsubst_tm d₂ d` is certified.  The row of the argument, which the certificate of the call
  carries, is the row that the substitution asks.  This is a statement about a substitution.
  It is not a statement about reduction: the body that a call reduces to is the stored one, and
  its typing at the domain of the call is not addressed here.
* `tmOK_subst_under`: a certified typing under one further binder, at the lifted family.
* `tmOK_gweaken`, `tmOK_gweakenUnder`: weakening, and weakening below a parameter, keep the
  certificate.
-/

namespace TermClass

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl)
open SealSource
open SelfAlloc (IsPath)
open SrcSubst (ClSub)
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore
open PreciseSel
open DeclSub
open ClassSubst

section
variable {s t : Sig} {G₁ : Ctx s} {Δ₁ : SCl s} {σ : PathSubst s t} {G₂ : Ctx t} {Δ₂ : SCl t}

/-- **The row of a substituted type is the row of the type**: the condition on a derivation is
the same at `S.subst σ` and at `S`. -/
theorem imgOK_subst_ty (S : Ty s) (σ : PathSubst s t) {e : Tm t} {W : Ty t}
    (d : GTy G₂ Δ₂ e W) : imgOK (S.subst σ) d ↔ imgOK S d := by
  unfold imgOK
  rw [need_subst]

/-- **A certified typing of a path, after the accepted substitution.** -/
theorem tmOK_subst_path {p : Path s} {U : Ty s} (d : GTy G₁ Δ₁ (.path p) U) (hd : tmOK d)
    (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) (hI : ImgOK hG) :
    tmOK (sb_gty d σ hG hΔ) :=
  (tmOK_path _).mpr (dclTy_subst d ((tmOK_path d).mp hd) σ hG hΔ hI)

end

/-- **The certificate of a term typing, after the accepted substitution.** -/
theorem tmOK_subst : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {e : Tm s} → {U : Ty s} →
    (d : GTy G₁ Δ₁ e U) → tmOK d → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} →
    {Δ₂ : SCl t} → (hG : GCtxSub σ G₁ G₂ Δ₂) → (hΔ : ClSub σ Δ₁ Δ₂) → ImgOK hG →
    tmOK (sb_gty d σ hG hΔ)
  | _, _, _, _, _, .ty_var h, hd, _, _, _, _, hG, hΔ, hI =>
      tmOK_subst_path (.ty_var h) hd hG hΔ hI
  | _, _, _, _, _, .ty_all_intro d, hd, _, σ, _, _, hG, hΔ, hI =>
      tmOK_subst d hd σ.lift (hG.cons _) hΔ.lift (hI.cons _)
  | _, _, _, _, _, .ty_all_elim (S := S) d₁ d₂, hd, _, σ, _, _, hG, hΔ, hI =>
      (tmOK_gretype _ _).mpr
        ⟨dclTy_subst d₁ hd.1 σ hG hΔ hI, (imgOK_subst_ty S σ _).mpr (imgOK_subst d₂ hd.2 hG hΔ hI)⟩
  | _, _, _, _, _, .ty_new_intro _, hd, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_new_elim d, hd, _, _, _, _, hG, hΔ, hI =>
      tmOK_subst_path (.ty_new_elim d) hd hG hΔ hI
  | _, _, _, _, _, .ty_rcd_intro d, hd, _, _, _, _, hG, hΔ, hI =>
      tmOK_subst_path (.ty_rcd_intro d) hd hG hΔ hI
  | _, _, _, _, _, .ty_let d₁ d₂, hd, _, σ, _, _, hG, hΔ, hI =>
      ⟨tmOK_subst d₁ hd.1 σ hG hΔ hI,
        (tmOK_gretype _ _).mpr (tmOK_subst d₂ hd.2 σ.lift (hG.cons _) hΔ.lift (hI.cons _))⟩
  | _, _, _, _, _, .ty_sngl d₁ d₂, hd, _, _, _, _, hG, hΔ, hI =>
      tmOK_subst_path (.ty_sngl d₁ d₂) hd hG hΔ hI
  | _, _, _, _, _, .ty_path_elim d₁ d₂, hd, _, _, _, _, hG, hΔ, hI =>
      tmOK_subst_path (.ty_path_elim d₁ d₂) hd hG hΔ hI
  | _, _, _, _, _, .ty_rec_intro d, hd, _, _, _, _, hG, hΔ, hI =>
      tmOK_subst_path (.ty_rec_intro d) hd hG hΔ hI
  | _, _, _, _, _, .ty_rec_elim d, hd, _, _, _, _, hG, hΔ, hI =>
      tmOK_subst_path (.ty_rec_elim d) hd hG hΔ hI
  | _, _, _, _, _, .ty_and_intro d₁ d₂, hd, _, _, _, _, hG, hΔ, hI =>
      tmOK_subst_path (.ty_and_intro d₁ d₂) hd hG hΔ hI
  | _, _, _, .path _, _, .ty_sub d c, hd, _, _, _, _, hG, hΔ, hI =>
      tmOK_subst_path (.ty_sub d c) hd hG hΔ hI
  | _, _, _, .val _, _, .ty_sub d _, hd, _, σ, _, _, hG, hΔ, hI => tmOK_subst d hd σ hG hΔ hI
  | _, _, _, .app _ _, _, .ty_sub d _, hd, _, σ, _, _, hG, hΔ, hI => tmOK_subst d hd σ hG hΔ hI
  | _, _, _, .lett _ _, _, .ty_sub d _, hd, _, σ, _, _, hG, hΔ, hI =>
      tmOK_subst d hd σ hG hΔ hI
  | _, _, _, _, _, .ty_claim h, hd, _, _, _, _, hG, hΔ, hI =>
      tmOK_subst_path (.ty_claim h) hd hG hΔ hI
  | _, _, _, _, _, .ty_let_tree _ _ _ _, hd, _, _, _, _, _, _, _ => hd.elim

/-! ## Corollaries for the accepted lemmas -/

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- **A certified body, a path for its variable**: the replacement derivation at the row of the
declared type of the variable. -/
theorem tmOK_gsubst_tm {p : Path s} {V : Ty s} {e : Tm (s,x)} {U : Ty (s,x)}
    (hp : GTy G Δ (.path p) V) (hI : imgOK V hp) (d : GTy (G.cons V) Δ.lift e U)
    (hd : tmOK d) : tmOK (gsubst_tm hp d) :=
  tmOK_subst d hd _ _ _ (imgOK_one_cons hp hI)

/-- **From a certified call**: the argument typing of a certified call, substituted in a
certified typing under a variable declared at the domain of the call. -/
theorem tmOK_beta {p q : Path s} {S : Ty s} {T : Ty (s,x)} {d₁ : GTy G Δ (.path p) (.all S T)}
    {d₂ : GTy G Δ (.path q) S} (hc : tmOK (.ty_all_elim d₁ d₂)) {e : Tm (s,x)} {U : Ty (s,x)}
    (d : GTy (G.cons S) Δ.lift e U) (hd : tmOK d) : tmOK (gsubst_tm d₂ d) :=
  tmOK_gsubst_tm d₂ hc.2 d hd

/-- **A certified typing under one further binder, a path for the outer variable.** -/
theorem tmOK_subst_under {p : Path s} {V : Ty s} (S : Ty (s,x)) {e : Tm ((s,x),x)}
    {U : Ty ((s,x),x)} (hp : GTy G Δ (.path p) V) (hI : imgOK V hp)
    (d : GTy ((G.cons V).cons S) Δ.lift.lift e U) (hd : tmOK d) :
    tmOK (sb_gty d (PathSubst.one p).lift ((GCtxSub.one_cons hp).cons S)
      (ClSub.one Δ p).lift) :=
  tmOK_subst d hd _ _ _ ((imgOK_one_cons hp hI).cons S)

/-- **Weakening keeps the certificate.** -/
theorem tmOK_gweaken (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {e : Tm s} {U : Ty s} (d : GTy G Δ e U) (hd : tmOK d) : tmOK (gweaken W N d) :=
  (tmOK_gtm_cast _ _ _).mpr (tmOK_subst d hd _ _ _ (imgOK_gctx_wk G W _))

/-- **Weakening below a parameter keeps the certificate.** -/
theorem tmOK_gweakenUnder (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {S : Ty s} {e : Tm (s,x)} {U : Ty (s,x)} (d : GTy (G.cons S) Δ.lift e U) (hd : tmOK d) :
    tmOK (gweakenUnder W N d) :=
  (tmOK_heq (by rw [ty_wk]) rfl
    (by rw [PathSubst.lift_ofRename, PDot.Source.Tm.subst_ofRename])
    (by rw [PathSubst.lift_ofRename, PDot.Source.Ty.subst_ofRename])
    (gweakenUnder_heq W N d)).mpr
    (tmOK_subst d hd _ _ _ ((imgOK_gctx_wk G W _).cons S))

end

end TermClass

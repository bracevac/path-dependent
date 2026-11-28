import CoPDot.Benchmarks
import CoPDot.CoreReview.Absorbed

/-!
# M1: where `ty_let_tree` can occur at all

`ty_let_tree` types only a `let` whose initializer is syntactically a literal.

* `letLitTm` (with `letLitVal`, `letLitDef`, `letLitRhs`, `letLitDefs`): the term has such a
  `let` somewhere, inside function bodies and stored literals included.  It is invariant under
  path substitution (`letLitDefs_subst`), so it is the same for an opened body.
* `NoLT` (with `NoLTDef`, `NoLTDefs`, `NoLTSub`): a derivation of the absorbed judgment uses no
  `ty_let_tree`.
* `noLT_of`: **every derivation of a term with no such `let` uses no `ty_let_tree`.**
* `ret_noLT`, `four_noLT`, `option_noLT` (checked): the returned factory, the four-member object
  and the Option module have no such `let`, so every derivation of them, in every context and
  claim environment, uses no `ty_let_tree`.  `cyc_letLit`, `list_letLit`, `fig2_letLit`: the
  cyclic method, the covariant lists and Figure 2 do have one.  For the cyclic method
  `CoPDot.ClaimScope.cyclic_via_public_let` is a derivation with no `ty_let_tree`.
-/

namespace CoPDot.ClaimScope

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSourceW
open CoPDot.CoreReview (STyA SDefA SDefsA SSubA)

/-- The term is syntactically a literal. -/
def isLit {s : Sig} : Tm s → Bool
  | .val (.new _ _) => true
  | _ => false

mutual
/-- The term has a `let` whose initializer is a literal. -/
def letLitTm {s : Sig} : Tm s → Bool
  | .val v => letLitVal v
  | .app _ _ => false
  | .lett t u => isLit t || letLitTm t || letLitTm u
  | .path _ => false
def letLitVal {s : Sig} : Val s → Bool
  | .new _ ds => letLitDefs ds
  | .lam _ t => letLitTm t
def letLitDef {s : Sig} : Def s → Bool
  | .typ _ _ => false
  | .trm _ r => letLitRhs r
def letLitDefs {s : Sig} : Defs s → Bool
  | .nil => false
  | .cons ds d => letLitDefs ds || letLitDef d
def letLitRhs {s : Sig} : Rhs s → Bool
  | .defp _ => false
  | .defv v => letLitVal v
end

theorem isLit_subst {s₁ s₂ : Sig} (t : Tm s₁) (σ : PathSubst s₁ s₂) :
    isLit (t.subst σ) = isLit t := by
  cases t with
  | val v => cases v <;> rfl
  | app _ _ => rfl
  | lett _ _ => rfl
  | path _ => rfl

mutual
theorem letLitTm_subst : ∀ {s₁ s₂ : Sig} (t : Tm s₁) (σ : PathSubst s₁ s₂),
    letLitTm (t.subst σ) = letLitTm t
  | _, _, .val v, σ => by simp only [Tm.subst, letLitTm, letLitVal_subst v σ]
  | _, _, .app _ _, _ => rfl
  | _, _, .lett t u, σ => by
      simp only [Tm.subst, letLitTm, isLit_subst, letLitTm_subst t σ, letLitTm_subst u σ.lift]
  | _, _, .path _, _ => rfl
theorem letLitVal_subst : ∀ {s₁ s₂ : Sig} (v : Val s₁) (σ : PathSubst s₁ s₂),
    letLitVal (v.subst σ) = letLitVal v
  | _, _, .new _ ds, σ => by simp only [Val.subst, letLitVal, letLitDefs_subst ds σ.lift]
  | _, _, .lam _ t, σ => by simp only [Val.subst, letLitVal, letLitTm_subst t σ.lift]
theorem letLitDef_subst : ∀ {s₁ s₂ : Sig} (d : Def s₁) (σ : PathSubst s₁ s₂),
    letLitDef (d.subst σ) = letLitDef d
  | _, _, .typ _ _, _ => rfl
  | _, _, .trm _ r, σ => by simp only [Def.subst, letLitDef, letLitRhs_subst r σ]
theorem letLitDefs_subst : ∀ {s₁ s₂ : Sig} (ds : Defs s₁) (σ : PathSubst s₁ s₂),
    letLitDefs (ds.subst σ) = letLitDefs ds
  | _, _, .nil, _ => rfl
  | _, _, .cons ds d, σ => by
      simp only [Defs.subst, letLitDefs, letLitDefs_subst ds σ, letLitDef_subst d σ]
theorem letLitRhs_subst : ∀ {s₁ s₂ : Sig} (r : Rhs s₁) (σ : PathSubst s₁ s₂),
    letLitRhs (r.subst σ) = letLitRhs r
  | _, _, .defp _, _ => rfl
  | _, _, .defv v, σ => by simp only [Rhs.subst, letLitRhs, letLitVal_subst v σ]
end

mutual
/-- The derivation uses no `ty_let_tree`. -/
def NoLT {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} : STyA G Δ t T → Prop
  | .ty_var _ => True
  | .ty_all_intro d => NoLT d
  | .ty_all_elim d₁ d₂ => NoLT d₁ ∧ NoLT d₂
  | .ty_new_intro d => NoLTDefs d
  | .ty_new_elim d => NoLT d
  | .ty_rcd_intro d => NoLT d
  | .ty_let d₁ d₂ => NoLT d₁ ∧ NoLT d₂
  | .ty_sngl d₁ d₂ => NoLT d₁ ∧ NoLT d₂
  | .ty_path_elim d₁ d₂ => NoLT d₁ ∧ NoLT d₂
  | .ty_rec_intro d => NoLT d
  | .ty_rec_elim d => NoLT d
  | .ty_and_intro d₁ d₂ => NoLT d₁ ∧ NoLT d₂
  | .ty_sngl_refl d => NoLT d
  | .ty_sub d c => NoLT d ∧ NoLTSub c
  | .ty_claim _ => True
  | .ty_let_tree _ _ _ _ => False
  | .ty_new_pub _ d _ a => NoLTDefs d ∧ NoLT a
def NoLTDef {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {d : Def s} {D : Dec s} :
    SDefA G Δ r d D → Prop
  | .ty_def_typ => True
  | .ty_def_all d => NoLT d
  | .ty_def_new _ _ => True
  | .ty_def_path d => NoLT d
  | .ty_def_new_fresh _ d => NoLTDefs d
  | .ty_def_open _ d => NoLTDefs d
def NoLTDefs {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s} :
    SDefsA G Δ r ds T → Prop
  | .ty_defs_nil => True
  | .ty_defs_one d => NoLTDef d
  | .ty_defs_cons ds d _ => NoLTDefs ds ∧ NoLTDef d
def NoLTSub {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} : SSubA G Δ S T → Prop
  | .subtyp_top => True
  | .subtyp_bot => True
  | .subtyp_refl => True
  | .subtyp_trans c₁ c₂ => NoLTSub c₁ ∧ NoLTSub c₂
  | .subtyp_and11 => True
  | .subtyp_and12 => True
  | .subtyp_and2 c₁ c₂ => NoLTSub c₁ ∧ NoLTSub c₂
  | .subtyp_or1 => True
  | .subtyp_or2 => True
  | .subtyp_or_elim c₁ c₂ => NoLTSub c₁ ∧ NoLTSub c₂
  | .subtyp_sngl_self d => NoLT d
  | .subtyp_fld c => NoLTSub c
  | .subtyp_typ c₁ c₂ => NoLTSub c₁ ∧ NoLTSub c₂
  | .subtyp_sngl_pq d₁ d₂ _ => NoLT d₁ ∧ NoLT d₂
  | .subtyp_sngl_qp d₁ d₂ _ => NoLT d₁ ∧ NoLT d₂
  | .subtyp_sel2 d => NoLT d
  | .subtyp_sel1 d => NoLT d
  | .subtyp_all c₁ c₂ => NoLTSub c₁ ∧ NoLTSub c₂
  | .subtyp_mu _ => True
  | .subtyp_mu_elim => True
end

mutual
/-- **A term with no `let` of a literal has no derivation that uses `ty_let_tree`.** -/
theorem noLT_of {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} :
    (d : STyA G Δ t T) → letLitTm t = false → NoLT d
  | .ty_var _, _ => trivial
  | .ty_all_intro d, h => noLT_of d h
  | .ty_all_elim d₁ d₂, _ => ⟨noLT_of d₁ rfl, noLT_of d₂ rfl⟩
  | .ty_new_intro d, h => noLTDefs_of d h
  | .ty_new_elim d, _ => noLT_of d rfl
  | .ty_rcd_intro d, _ => noLT_of d rfl
  | .ty_let d₁ d₂, h => by
      simp only [letLitTm, Bool.or_eq_false_iff] at h
      exact ⟨noLT_of d₁ h.1.2, noLT_of d₂ h.2⟩
  | .ty_sngl d₁ d₂, _ => ⟨noLT_of d₁ rfl, noLT_of d₂ rfl⟩
  | .ty_path_elim d₁ d₂, _ => ⟨noLT_of d₁ rfl, noLT_of d₂ rfl⟩
  | .ty_rec_intro d, _ => noLT_of d rfl
  | .ty_rec_elim d, _ => noLT_of d rfl
  | .ty_and_intro d₁ d₂, _ => ⟨noLT_of d₁ rfl, noLT_of d₂ rfl⟩
  | .ty_sngl_refl d, _ => noLT_of d rfl
  | .ty_sub d c, h => ⟨noLT_of d h, noLTSub_of c⟩
  | .ty_claim _, _ => trivial
  | .ty_let_tree _ _ _ _, h => by simp [letLitTm, isLit] at h
  | .ty_new_pub _ d _ a, h => ⟨noLTDefs_of d h, noLT_of a rfl⟩
theorem noLTDef_of {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {d : Def s} {D : Dec s} :
    (e : SDefA G Δ r d D) → letLitDef d = false → NoLTDef e
  | .ty_def_typ, _ => trivial
  | .ty_def_all d, h => noLT_of d h
  | .ty_def_new _ _, _ => trivial
  | .ty_def_path d, _ => noLT_of d rfl
  | .ty_def_new_fresh _ d, h => noLTDefs_of d h
  | .ty_def_open _ d, h => noLTDefs_of d (by rw [Defs.substPath, letLitDefs_subst]; exact h)
theorem noLTDefs_of {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s} :
    (e : SDefsA G Δ r ds T) → letLitDefs ds = false → NoLTDefs e
  | .ty_defs_nil, _ => trivial
  | .ty_defs_one d, h => noLTDef_of d (by simpa only [letLitDefs, Bool.false_or] using h)
  | .ty_defs_cons ds d _, h => by
      simp only [letLitDefs, Bool.or_eq_false_iff] at h
      exact ⟨noLTDefs_of ds h.1, noLTDef_of d h.2⟩
theorem noLTSub_of {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} :
    (c : SSubA G Δ S T) → NoLTSub c
  | .subtyp_top => trivial
  | .subtyp_bot => trivial
  | .subtyp_refl => trivial
  | .subtyp_trans c₁ c₂ => ⟨noLTSub_of c₁, noLTSub_of c₂⟩
  | .subtyp_and11 => trivial
  | .subtyp_and12 => trivial
  | .subtyp_and2 c₁ c₂ => ⟨noLTSub_of c₁, noLTSub_of c₂⟩
  | .subtyp_or1 => trivial
  | .subtyp_or2 => trivial
  | .subtyp_or_elim c₁ c₂ => ⟨noLTSub_of c₁, noLTSub_of c₂⟩
  | .subtyp_sngl_self d => noLT_of d rfl
  | .subtyp_fld c => noLTSub_of c
  | .subtyp_typ c₁ c₂ => ⟨noLTSub_of c₁, noLTSub_of c₂⟩
  | .subtyp_sngl_pq d₁ d₂ _ => ⟨noLT_of d₁ rfl, noLT_of d₂ rfl⟩
  | .subtyp_sngl_qp d₁ d₂ _ => ⟨noLT_of d₁ rfl, noLT_of d₂ rfl⟩
  | .subtyp_sel2 d => noLT_of d rfl
  | .subtyp_sel1 d => noLT_of d rfl
  | .subtyp_all c₁ c₂ => ⟨noLTSub_of c₁, noLTSub_of c₂⟩
  | .subtyp_mu _ => trivial
  | .subtyp_mu_elim => trivial
end

/-! ## The benchmarks -/

theorem ret_letLit : letLitTm (PDotU.ofTm NestedValues.Interface.ret_prog) = false := by decide
theorem four_letLit : letLitTm FourQ.PFour = false := by decide
theorem option_letLit : letLitTm (.val OptQ.modP : Tm []) = false := by decide
theorem cyc_letLit : letLitTm SurfQ.cycW = true := by decide
theorem list_letLit : letLitTm (PDotU.ofTm ListIface.prog) = true := by decide
theorem fig2_letLit : letLitTm (PDotU.ofTm Fig2Q.Figure2.progFS) = true := by decide

/-- **The returned factory**: no derivation uses `ty_let_tree`. -/
theorem ret_noLT {Δ : SCl []} {T : Ty []}
    (d : STyA .nil Δ (PDotU.ofTm NestedValues.Interface.ret_prog) T) : NoLT d :=
  noLT_of d ret_letLit

/-- **The four-member object**: no derivation uses `ty_let_tree`. -/
theorem four_noLT {Δ : SCl []} {T : Ty []} (d : STyA .nil Δ FourQ.PFour T) : NoLT d :=
  noLT_of d four_letLit

/-- **The Option module**: no derivation uses `ty_let_tree`. -/
theorem option_noLT {Δ : SCl []} {T : Ty []} (d : STyA .nil Δ (.val OptQ.modP) T) : NoLT d :=
  noLT_of d option_letLit

end CoPDot.ClaimScope

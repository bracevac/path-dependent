import Coercions.CoPDot.Core.Review.Absorbed
import Coercions.CoPDot.PDot.Embed
import Coercions.CoPDot.Separation.Positive
import Coercions.CoPDot.Benchmarks.FourMember
import Coercions.CoPDot.Benchmarks.ReturnedFactory
import Coercions.CoPDot.Benchmarks.Option
import Coercions.CoPDot.Benchmarks.CovariantLists
import Coercions.CoPDot.Benchmarks.Figure2

/-!
# Syntactic scope of `ty_let_tree`

`ty_let_tree` applies only to a `let` whose initializer is syntactically an object literal.
`noLT_of` proves that any term without such a `let` has no derivation using `ty_let_tree`.
-/

namespace CoPDot.ClaimScope

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSourceW
open CoPDot.CoreReview (STyA SDefA SDefsA SSubA)

def isLit {s : Sig} : Tm s → Bool
  | .val (.new _ _) => true
  | _ => false

mutual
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

theorem ret_letLit : letLitTm (PDotU.ofTm CoPDot.Benchmarks.ReturnedFactory.ret_prog) = false := by decide
theorem four_letLit : letLitTm FourQ.PFour = false := by decide
theorem option_letLit : letLitTm (.val CoPDot.Benchmarks.OptionMod.modP : Tm []) = false := by decide
theorem cyc_letLit : letLitTm (PDotU.ofTm SourceSeparation.cyc_prog) = true := by decide
theorem list_letLit : letLitTm (PDotU.ofTm CoPDot.Benchmarks.CovariantLists.prog) = true := by decide
theorem fig2_letLit : letLitTm (PDotU.ofTm Fig2Q.Figure2.progFS) = true := by decide

theorem ret_noLT {Δ : SCl []} {T : Ty []}
    (d : STyA .nil Δ (PDotU.ofTm CoPDot.Benchmarks.ReturnedFactory.ret_prog) T) : NoLT d :=
  noLT_of d ret_letLit

theorem four_noLT {Δ : SCl []} {T : Ty []} (d : STyA .nil Δ FourQ.PFour T) : NoLT d :=
  noLT_of d four_letLit

theorem option_noLT {Δ : SCl []} {T : Ty []}
    (d : STyA .nil Δ (.val CoPDot.Benchmarks.OptionMod.modP) T) : NoLT d :=
  noLT_of d option_letLit

end CoPDot.ClaimScope

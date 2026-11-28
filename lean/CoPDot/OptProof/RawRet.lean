import OptContracts

/-!
# GDOT-80: the accepted raw transcription inside gDOT∨

Written by hand.  `rawRetention : OptQ.RawRetentionU`: every derivation of the five accepted raw
judgments of `CovOpen/Raw.lean` is a derivation of the candidate ones of `OptGdot.lean`, at the
embedded context, subject and type and at the same index.
-/

namespace OptVP

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open RuleAudit (GTy GDec GCtx)
open Coverage (GTm GVl GDm GDms)
open OptQ (GTyU GDecU GCtxU GTmU GVlU GDmU GDmsU ofG ofGDec ofGCtx ofGTm ofGVl ofGDm ofGDms)

/-! ## The embedding against the operations of the transcription -/

mutual
theorem ofG_rename : ∀ {s₁ s₂ : Sig} (T : GTy s₁) (ρ : Rename s₁ s₂),
    ofG (T.rename ρ) = (ofG T).rename ρ
  | _, _, .top, _ => rfl
  | _, _, .bot, _ => rfl
  | _, _, .rcd D, ρ => by simp only [GTy.rename, ofG, GTyU.rename, ofGDec_rename D ρ]
  | _, _, .and T U, ρ => by
      simp only [GTy.rename, ofG, GTyU.rename, ofG_rename T ρ, ofG_rename U ρ]
  | _, _, .sel _ _, _ => rfl
  | _, _, .mu T, ρ => by simp only [GTy.rename, ofG, GTyU.rename, ofG_rename T ρ.lift]
  | _, _, .all S T, ρ => by
      simp only [GTy.rename, ofG, GTyU.rename, ofG_rename S ρ, ofG_rename T ρ.lift]
  | _, _, .sngl _, _ => rfl
  | _, _, .later T, ρ => by simp only [GTy.rename, ofG, GTyU.rename, ofG_rename T ρ]
theorem ofGDec_rename : ∀ {s₁ s₂ : Sig} (D : GDec s₁) (ρ : Rename s₁ s₂),
    ofGDec (D.rename ρ) = (ofGDec D).rename ρ
  | _, _, .typ _ S U, ρ => by
      simp only [GDec.rename, ofGDec, GDecU.rename, ofG_rename S ρ, ofG_rename U ρ]
  | _, _, .trm _ T, ρ => by simp only [GDec.rename, ofGDec, GDecU.rename, ofG_rename T ρ]
end

mutual
theorem ofG_subst : ∀ {s₁ s₂ : Sig} (T : GTy s₁) (σ : PathSubst s₁ s₂),
    ofG (T.subst σ) = (ofG T).subst σ
  | _, _, .top, _ => rfl
  | _, _, .bot, _ => rfl
  | _, _, .rcd D, σ => by simp only [GTy.subst, ofG, GTyU.subst, ofGDec_subst D σ]
  | _, _, .and T U, σ => by
      simp only [GTy.subst, ofG, GTyU.subst, ofG_subst T σ, ofG_subst U σ]
  | _, _, .sel _ _, _ => rfl
  | _, _, .mu T, σ => by simp only [GTy.subst, ofG, GTyU.subst, ofG_subst T σ.lift]
  | _, _, .all S T, σ => by
      simp only [GTy.subst, ofG, GTyU.subst, ofG_subst S σ, ofG_subst T σ.lift]
  | _, _, .sngl _, _ => rfl
  | _, _, .later T, σ => by simp only [GTy.subst, ofG, GTyU.subst, ofG_subst T σ]
theorem ofGDec_subst : ∀ {s₁ s₂ : Sig} (D : GDec s₁) (σ : PathSubst s₁ s₂),
    ofGDec (D.subst σ) = (ofGDec D).subst σ
  | _, _, .typ _ S U, σ => by
      simp only [GDec.subst, ofGDec, GDecU.subst, ofG_subst S σ, ofG_subst U σ]
  | _, _, .trm _ T, σ => by simp only [GDec.subst, ofGDec, GDecU.subst, ofG_subst T σ]
end

theorem ofG_weaken {s : Sig} (T : GTy s) : ofG T.weaken = (ofG T).weaken := ofG_rename T _

theorem ofG_substPath {s : Sig} (T : GTy (s,x)) (p : Path s) :
    ofG (T.substPath p) = (ofG T).substPath p := ofG_subst T _

theorem ofG_laterN {s : Sig} : ∀ (n : Nat) (T : GTy s), ofG (GTy.laterN n T) = GTyU.laterN n (ofG T)
  | 0, _ => rfl
  | n + 1, T => by simp only [GTy.laterN, GTyU.laterN, ofG, ofG_laterN n T]

theorem ofGCtx_lookup {s : Sig} : ∀ (Γ : GCtx s) (y : BVar s .var),
    (ofGCtx Γ).lookup y = ofG (Γ.lookup y)
  | .cons _ T, .here => (ofG_weaken T).symm
  | .consSelf _ _, .here => rfl
  | .cons Γ _, .there y => by
      simp only [ofGCtx, GCtxU.lookup, RuleAudit.GCtx.lookup, ofGCtx_lookup Γ y, ofG_weaken]
  | .consSelf Γ _, .there y => by
      simp only [ofGCtx, GCtxU.lookup, RuleAudit.GCtx.lookup, ofGCtx_lookup Γ y, ofG_weaken]

theorem ofGTm_path2tm {s : Sig} : ∀ (p : Path s), ofGTm (Coverage.path2tm p) = OptQ.path2tmU p
  | .var _ => rfl
  | .sel p l => by simp only [Coverage.path2tm, OptQ.path2tmU, ofGTm, ofGTm_path2tm p]

theorem ofGDms_lookup {s : Sig} : ∀ (ds : GDms s) (l : Label),
    (ofGDms ds).lookup l = (ds.lookup l).map ofGDm
  | .nil, _ => rfl
  | .cons l' d ds, l => by
      simp only [ofGDms, GDmsU.lookup, GDms.lookup]
      by_cases h : l = l'
      · simp [h]
      · simp only [h, if_false]; exact ofGDms_lookup ds l

theorem ofGDms_hasnt {s : Sig} {ds : GDms s} {l : Label} (h : ds.hasnt l) : (ofGDms ds).hasnt l := by
  simp only [GDmsU.hasnt, GDms.hasnt, ofGDms_lookup] at h ⊢
  rw [h]; rfl

/-! ## The propositional auxiliaries -/

theorem strip_ret {s : Sig} {T U : GTy s} (h : RuleAudit.Strip T U) : OptQ.StripU (ofG T) (ofG U) := by
  induction h with
  | id => exact .id
  | later => exact .later
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | cong _ ih => exact .cong ih

theorem ctxStrip_ret {s : Sig} {Γ Γ' : GCtx s} (h : RuleAudit.CtxStrip Γ Γ') :
    OptQ.CtxStripU (ofGCtx Γ) (ofGCtx Γ') := by
  induction h with
  | nil => exact .nil
  | cons _ hT ih => exact .cons ih (strip_ret hT)
  | consSelf _ hT ih => exact .consSelf ih (strip_ret hT)

theorem geq_ret {s : Sig} {T U : GTy s} (h : Coverage.GEq T U) : OptQ.GEqU (ofG T) (ofG U) := by
  induction h with
  | later_and => exact .later_and
  | later_mu => exact .later_mu
  | top => exact .top
  | bot => exact .bot
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | later _ ih => exact .later ih
  | all _ _ ih₁ ih₂ => exact .all ih₁ ih₂
  | mu _ ih => exact .mu ih
  | vmem _ ih => exact .vmem ih
  | tmem _ _ ih₁ ih₂ => exact .tmem ih₁ ih₂
  | sel => exact .sel
  | sing => exact .sing
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

mutual
theorem trepl_ret : ∀ {s : Sig} {p q : Path s} {T U : GTy s}, CovOpen.TRepl p q T U →
    OptQ.TReplU p q (ofG T) (ofG U)
  | _, _, _, _, _, .and1 h => .and1 (trepl_ret h)
  | _, _, _, _, _, .and2 h => .and2 (trepl_ret h)
  | _, _, _, _, _, .later h => .later (trepl_ret h)
  | _, _, _, _, _, .all1 h => .all1 (trepl_ret h)
  | _, _, _, _, _, .all2 h => .all2 (trepl_ret h)
  | _, _, _, _, _, .mu h => .mu (trepl_ret h)
  | _, _, _, _, _, .rcd h => .rcd (drepl_ret h)
  | _, _, _, _, _, .sel h => .sel h
  | _, _, _, _, _, .sngl h => .sngl h
theorem drepl_ret : ∀ {s : Sig} {p q : Path s} {D E : GDec s}, CovOpen.DRepl p q D E →
    OptQ.DReplU p q (ofGDec D) (ofGDec E)
  | _, _, _, _, _, .trm h => .trm (trepl_ret h)
  | _, _, _, _, _, .typ1 h => .typ1 (trepl_ret h)
  | _, _, _, _, _, .typ2 h => .typ2 (trepl_ret h)
end

theorem replStar_ret {s : Sig} {p q : Path s} {T U : GTy s} (h : CovOpen.ReplStar p q T U) :
    OptQ.ReplStarU p q (ofG T) (ofG U) := by
  induction h with
  | refl => exact .refl
  | step h₁ _ ih => exact .step (trepl_ret h₁) ih

/-! ## The five judgments -/

mutual
def rawPathRet {s : Sig} {Γ : GCtx s} {p : Path s} {T : GTy s} {i : Nat} :
    CovOpen.GPatho Γ p T i → OptQ.GPathU (ofGCtx Γ) p (ofG T) i
  | .iP_Var h => .iP_Var (by rw [ofGCtx_lookup, h])
  | .iP_Fld_E d => .iP_Fld_E (rawPathRet d)
  | .iP_ISub s₁ d => .iP_ISub (rawSubRet s₁) (rawPathRet d)
  | .iP_Later d => .iP_Later (rawPathRet d)
  | .iP_Mu_I d => by
      have h := rawPathRet d
      rw [ofG_substPath] at h
      exact .iP_Mu_I h
  | .iP_Mu_E d => by
      rw [ofG_substPath]; exact .iP_Mu_E (rawPathRet d)
  | .iP_Fld_I d => .iP_Fld_I (rawPathRet d)
  | .iP_Sngl_Refl d => .iP_Sngl_Refl (rawPathRet d)
  | .iP_Sngl_Inv d => .iP_Sngl_Inv (rawPathRet d)
  | .iP_Sngl_Trans d₁ d₂ => .iP_Sngl_Trans (rawPathRet d₁) (rawPathRet d₂)
  | .iP_Sngl_E d₁ d₂ => .iP_Sngl_E (rawPathRet d₁) (rawPathRet d₂)
def rawSubRet {s : Sig} {Γ : GCtx s} {i : Nat} {T₁ T₂ : GTy s} :
    CovOpen.GSubo Γ i T₁ T₂ → OptQ.GSubU (ofGCtx Γ) i (ofG T₁) (ofG T₂)
  | .iStp_Refl => .iStp_Refl
  | .iStp_Trans s₁ s₂ => .iStp_Trans (rawSubRet s₁) (rawSubRet s₂)
  | .iLater_Idx_Stp s₁ => .iLater_Idx_Stp (rawSubRet s₁)
  | .iIdx_Later_Stp s₁ => .iIdx_Later_Stp (rawSubRet s₁)
  | .iStp_Add_Later => .iStp_Add_Later
  | .iStp_Top => .iStp_Top
  | .iBot_Stp => .iBot_Stp
  | .iAnd1_Stp => .iAnd1_Stp
  | .iAnd2_Stp => .iAnd2_Stp
  | .iStp_And s₁ s₂ => .iStp_And (rawSubRet s₁) (rawSubRet s₂)
  | .iSel_Stp d => .iSel_Stp (rawPathRet d)
  | .iStp_Sel d => .iStp_Sel (rawPathRet d)
  | .iSngl_pq_Stp h d => .iSngl_pq_Stp (replStar_ret h) (rawPathRet d)
  | .iSngl_Stp_Sym d s₁ => .iSngl_Stp_Sym (rawPathRet d) (rawSubRet s₁)
  | .iSngl_Stp_Self d => .iSngl_Stp_Self (rawPathRet d)
  | .iMu_Stp_Mu (i := i) (T₁ := T₁) s₁ => by
      have h := rawSubRet s₁
      simp only [ofGCtx, ofG_laterN] at h
      exact .iMu_Stp_Mu h
  | .iMu_Stp (T := T) => by
      show OptQ.GSubU _ _ (.mu (ofG T.weaken)) _
      rw [ofG_weaken]; exact .iMu_Stp
  | .iStp_Mu (T := T) => by
      show OptQ.GSubU _ _ _ (.mu (ofG T.weaken))
      rw [ofG_weaken]; exact .iStp_Mu
  | .iAll_Stp_All s₁ s₂ => by
      have h := rawSubRet s₂
      simp only [ofGCtx, ofG_laterN, ofG] at h
      exact .iAll_Stp_All (rawSubRet s₁) h
  | .iFld_Stp_Fld s₁ => .iFld_Stp_Fld (rawSubRet s₁)
  | .iTyp_Stp_Typ s₁ s₂ => .iTyp_Stp_Typ (rawSubRet s₁) (rawSubRet s₂)
  | .iStp_Eq h => .iStp_Eq (geq_ret h)
end

mutual
def rawTypRet {s : Sig} {Γ : GCtx s} {e : GTm s} {T : GTy s} :
    CovOpen.GTypo Γ e T → OptQ.GTypU (ofGCtx Γ) (ofGTm e) (ofG T)
  | .iT_All_E_p (p₂ := p₂) d₁ d₂ => by
      rw [ofG_substPath]
      show OptQ.GTypU _ (.app _ (ofGTm (Coverage.path2tm p₂))) _
      rw [ofGTm_path2tm]
      exact .iT_All_E_p (rawTypRet d₁) (rawPathRet d₂)
  | .iT_All_E (T₂ := T₂) d₁ d₂ => by
      have h := rawTypRet d₁
      simp only [ofG, ofG_weaken] at h
      exact .iT_All_E h (rawTypRet d₂)
  | .iT_Obj_E d => .iT_Obj_E (rawTypRet d)
  | .iT_All_I_Strong hs d => .iT_All_I_Strong (ctxStrip_ret hs) (rawTypRet d)
  | .iT_Obj_I d => .iT_Obj_I (rawDmsRet d)
  | .iT_ISub s₁ d => .iT_ISub (rawSubRet s₁) (rawTypRet d)
  | .iT_Skip d => .iT_Skip (rawTypRet d)
  | .iT_Path (p := p) d => by
      rw [ofGTm_path2tm]; exact .iT_Path (rawPathRet d)
def rawDmsRet {s : Sig} {Γ : GCtx s} {ds : GDms s} {T : GTy s} :
    CovOpen.GDmsTyo Γ ds T → OptQ.GDmsTyU (ofGCtx Γ) (ofGDms ds) (ofG T)
  | .iD_Nil => .iD_Nil
  | .iD_Cons d₁ d₂ h => .iD_Cons (rawDmRet d₁) (rawDmsRet d₂) (ofGDms_hasnt h)
def rawDmRet {s : Sig} {Γ : GCtx s} {l : Label} {d : GDm s} {T : GTy s} :
    CovOpen.GDmTyo Γ l d T → OptQ.GDmTyU (ofGCtx Γ) l (ofGDm d) (ofG T)
  | .iD_Typ_Abs s₁ s₂ => .iD_Typ_Abs (rawSubRet s₁) (rawSubRet s₂)
  | .iD_Val_fn d => .iD_Val_fn (rawTypRet d)
  | .iD_Val_ob d => .iD_Val_ob (rawTypRet d)
  | .iD_Val_var d => .iD_Val_var (rawTypRet d)
  | .iD_Path d => .iD_Path (rawPathRet d)
  | .iD_Val_New d => .iD_Val_New (rawDmsRet d)
  | .iD_Path_Sub s₁ d => .iD_Path_Sub (rawSubRet s₁) (rawDmRet d)
end

/-- **The accepted transcription inside gDOT∨.** -/
def rawRetention : OptQ.RawRetentionU where
  path := rawPathRet
  sub := rawSubRet
  typ := rawTypRet
  dms := rawDmsRet
  dm := rawDmRet

end OptVP

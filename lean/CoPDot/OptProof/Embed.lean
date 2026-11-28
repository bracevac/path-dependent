import OptEmbed
import CoPDot.PathRules

/-!
# GDOT-80: the embedding of the pinned pDOT syntax commutes with the binding operations

Written by hand.  `PDotU.ofTy` and the other embeddings of `OptEmbed.lean` against renaming,
path substitution, weakening, opening, tightness, labels, context lookup and store lookup.
-/

namespace PDotU

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

mutual
theorem ofTy_rename : ∀ {s₁ s₂ : Sig} (T : PDot.Source.Ty s₁) (ρ : Rename s₁ s₂),
    ofTy (T.rename ρ) = (ofTy T).rename ρ
  | _, _, .top, _ => rfl
  | _, _, .bot, _ => rfl
  | _, _, .rcd D, ρ => by
      simp only [PDot.Source.Ty.rename, ofTy, Ty.rename, ofDec_rename D ρ]
  | _, _, .and T U, ρ => by
      simp only [PDot.Source.Ty.rename, ofTy, Ty.rename, ofTy_rename T ρ, ofTy_rename U ρ]
  | _, _, .sel _ _, _ => rfl
  | _, _, .mu T, ρ => by simp only [PDot.Source.Ty.rename, ofTy, Ty.rename, ofTy_rename T ρ.lift]
  | _, _, .all S T, ρ => by
      simp only [PDot.Source.Ty.rename, ofTy, Ty.rename, ofTy_rename S ρ, ofTy_rename T ρ.lift]
  | _, _, .sngl _, _ => rfl
theorem ofDec_rename : ∀ {s₁ s₂ : Sig} (D : PDot.Source.Dec s₁) (ρ : Rename s₁ s₂),
    ofDec (D.rename ρ) = (ofDec D).rename ρ
  | _, _, .typ _ S U, ρ => by
      simp only [PDot.Source.Dec.rename, ofDec, Dec.rename, ofTy_rename S ρ, ofTy_rename U ρ]
  | _, _, .trm _ T, ρ => by simp only [PDot.Source.Dec.rename, ofDec, Dec.rename, ofTy_rename T ρ]
end

mutual
theorem ofTy_subst : ∀ {s₁ s₂ : Sig} (T : PDot.Source.Ty s₁) (σ : PathSubst s₁ s₂),
    ofTy (T.subst σ) = (ofTy T).subst σ
  | _, _, .top, _ => rfl
  | _, _, .bot, _ => rfl
  | _, _, .rcd D, σ => by
      simp only [PDot.Source.Ty.subst, ofTy, Ty.subst, ofDec_subst D σ]
  | _, _, .and T U, σ => by
      simp only [PDot.Source.Ty.subst, ofTy, Ty.subst, ofTy_subst T σ, ofTy_subst U σ]
  | _, _, .sel _ _, _ => rfl
  | _, _, .mu T, σ => by simp only [PDot.Source.Ty.subst, ofTy, Ty.subst, ofTy_subst T σ.lift]
  | _, _, .all S T, σ => by
      simp only [PDot.Source.Ty.subst, ofTy, Ty.subst, ofTy_subst S σ, ofTy_subst T σ.lift]
  | _, _, .sngl _, _ => rfl
theorem ofDec_subst : ∀ {s₁ s₂ : Sig} (D : PDot.Source.Dec s₁) (σ : PathSubst s₁ s₂),
    ofDec (D.subst σ) = (ofDec D).subst σ
  | _, _, .typ _ S U, σ => by
      simp only [PDot.Source.Dec.subst, ofDec, Dec.subst, ofTy_subst S σ, ofTy_subst U σ]
  | _, _, .trm _ T, σ => by simp only [PDot.Source.Dec.subst, ofDec, Dec.subst, ofTy_subst T σ]
end

theorem ofTy_weaken {s : Sig} (T : PDot.Source.Ty s) : ofTy T.weaken = (ofTy T).weaken :=
  ofTy_rename T _

theorem ofDec_weaken {s : Sig} (D : PDot.Source.Dec s) : ofDec D.weaken = (ofDec D).weaken :=
  ofDec_rename D _

theorem ofTy_substPath {s : Sig} (T : PDot.Source.Ty (s,x)) (p : Path s) :
    ofTy (T.substPath p) = (ofTy T).substPath p :=
  ofTy_subst T _

theorem ofDec_substPath {s : Sig} (D : PDot.Source.Dec (s,x)) (p : Path s) :
    ofDec (D.substPath p) = (ofDec D).substPath p :=
  ofDec_subst D _

mutual
theorem ofTm_rename : ∀ {s₁ s₂ : Sig} (t : PDot.Source.Tm s₁) (ρ : Rename s₁ s₂),
    ofTm (t.rename ρ) = (ofTm t).rename ρ
  | _, _, .val v, ρ => by simp only [PDot.Source.Tm.rename, ofTm, Tm.rename, ofVal_rename v ρ]
  | _, _, .app _ _, _ => rfl
  | _, _, .lett t u, ρ => by
      simp only [PDot.Source.Tm.rename, ofTm, Tm.rename, ofTm_rename t ρ, ofTm_rename u ρ.lift]
  | _, _, .path _, _ => rfl
theorem ofVal_rename : ∀ {s₁ s₂ : Sig} (v : PDot.Source.Val s₁) (ρ : Rename s₁ s₂),
    ofVal (v.rename ρ) = (ofVal v).rename ρ
  | _, _, .new T ds, ρ => by
      simp only [PDot.Source.Val.rename, ofVal, Val.rename, ofTy_rename T ρ.lift,
        ofDefs_rename ds ρ.lift]
  | _, _, .lam T t, ρ => by
      simp only [PDot.Source.Val.rename, ofVal, Val.rename, ofTy_rename T ρ, ofTm_rename t ρ.lift]
theorem ofDef_rename : ∀ {s₁ s₂ : Sig} (d : PDot.Source.Def s₁) (ρ : Rename s₁ s₂),
    ofDef (d.rename ρ) = (ofDef d).rename ρ
  | _, _, .typ _ T, ρ => by simp only [PDot.Source.Def.rename, ofDef, Def.rename, ofTy_rename T ρ]
  | _, _, .trm _ r, ρ => by simp only [PDot.Source.Def.rename, ofDef, Def.rename, ofRhs_rename r ρ]
theorem ofDefs_rename : ∀ {s₁ s₂ : Sig} (ds : PDot.Source.Defs s₁) (ρ : Rename s₁ s₂),
    ofDefs (ds.rename ρ) = (ofDefs ds).rename ρ
  | _, _, .nil, _ => rfl
  | _, _, .cons ds d, ρ => by
      simp only [PDot.Source.Defs.rename, ofDefs, Defs.rename, ofDefs_rename ds ρ, ofDef_rename d ρ]
theorem ofRhs_rename : ∀ {s₁ s₂ : Sig} (r : PDot.Source.Rhs s₁) (ρ : Rename s₁ s₂),
    ofRhs (r.rename ρ) = (ofRhs r).rename ρ
  | _, _, .defp _, _ => rfl
  | _, _, .defv v, ρ => by simp only [PDot.Source.Rhs.rename, ofRhs, Rhs.rename, ofVal_rename v ρ]
end

mutual
theorem ofTm_subst : ∀ {s₁ s₂ : Sig} (t : PDot.Source.Tm s₁) (σ : PathSubst s₁ s₂),
    ofTm (t.subst σ) = (ofTm t).subst σ
  | _, _, .val v, σ => by simp only [PDot.Source.Tm.subst, ofTm, Tm.subst, ofVal_subst v σ]
  | _, _, .app _ _, _ => rfl
  | _, _, .lett t u, σ => by
      simp only [PDot.Source.Tm.subst, ofTm, Tm.subst, ofTm_subst t σ, ofTm_subst u σ.lift]
  | _, _, .path _, _ => rfl
theorem ofVal_subst : ∀ {s₁ s₂ : Sig} (v : PDot.Source.Val s₁) (σ : PathSubst s₁ s₂),
    ofVal (v.subst σ) = (ofVal v).subst σ
  | _, _, .new T ds, σ => by
      simp only [PDot.Source.Val.subst, ofVal, Val.subst, ofTy_subst T σ.lift,
        ofDefs_subst ds σ.lift]
  | _, _, .lam T t, σ => by
      simp only [PDot.Source.Val.subst, ofVal, Val.subst, ofTy_subst T σ, ofTm_subst t σ.lift]
theorem ofDef_subst : ∀ {s₁ s₂ : Sig} (d : PDot.Source.Def s₁) (σ : PathSubst s₁ s₂),
    ofDef (d.subst σ) = (ofDef d).subst σ
  | _, _, .typ _ T, σ => by simp only [PDot.Source.Def.subst, ofDef, Def.subst, ofTy_subst T σ]
  | _, _, .trm _ r, σ => by simp only [PDot.Source.Def.subst, ofDef, Def.subst, ofRhs_subst r σ]
theorem ofDefs_subst : ∀ {s₁ s₂ : Sig} (ds : PDot.Source.Defs s₁) (σ : PathSubst s₁ s₂),
    ofDefs (ds.subst σ) = (ofDefs ds).subst σ
  | _, _, .nil, _ => rfl
  | _, _, .cons ds d, σ => by
      simp only [PDot.Source.Defs.subst, ofDefs, Defs.subst, ofDefs_subst ds σ, ofDef_subst d σ]
theorem ofRhs_subst : ∀ {s₁ s₂ : Sig} (r : PDot.Source.Rhs s₁) (σ : PathSubst s₁ s₂),
    ofRhs (r.subst σ) = (ofRhs r).subst σ
  | _, _, .defp _, _ => rfl
  | _, _, .defv v, σ => by simp only [PDot.Source.Rhs.subst, ofRhs, Rhs.subst, ofVal_subst v σ]
end

theorem ofTm_weaken {s : Sig} (t : PDot.Source.Tm s) : ofTm t.weaken = (ofTm t).weaken :=
  ofTm_rename t _
theorem ofVal_weaken {s : Sig} (v : PDot.Source.Val s) : ofVal v.weaken = (ofVal v).weaken :=
  ofVal_rename v _
theorem ofTm_substPath {s : Sig} (t : PDot.Source.Tm (s,x)) (p : Path s) :
    ofTm (t.substPath p) = (ofTm t).substPath p :=
  ofTm_subst t _
theorem ofVal_substPath {s : Sig} (v : PDot.Source.Val (s,x)) (p : Path s) :
    ofVal (v.substPath p) = (ofVal v).substPath p :=
  ofVal_subst v _
theorem ofDefs_substPath {s : Sig} (ds : PDot.Source.Defs (s,x)) (p : Path s) :
    ofDefs (ds.substPath p) = (ofDefs ds).substPath p :=
  ofDefs_subst ds _

mutual
theorem ofTy_inj : ∀ {s : Sig} {T U : PDot.Source.Ty s}, ofTy T = ofTy U → T = U
  | _, .top, U, h => by cases U <;> first | rfl | cases h
  | _, .bot, U, h => by cases U <;> first | rfl | cases h
  | _, .rcd D, U, h => by
      cases U <;> first | cases h | (simp only [ofTy, Ty.rcd.injEq] at h; rw [ofDec_inj h])
  | _, .and T₁ T₂, U, h => by
      cases U <;> first | cases h |
        (simp only [ofTy, Ty.and.injEq] at h; rw [ofTy_inj h.1, ofTy_inj h.2])
  | _, .sel p A, U, h => by
      cases U <;> (cases h <;> rfl)
  | _, .mu T, U, h => by
      cases U <;> first | cases h | (simp only [ofTy, Ty.mu.injEq] at h; rw [ofTy_inj h])
  | _, .all S T, U, h => by
      cases U <;> first | cases h |
        (simp only [ofTy, Ty.all.injEq] at h; rw [ofTy_inj h.1, ofTy_inj h.2])
  | _, .sngl p, U, h => by
      cases U <;> (cases h <;> rfl)
theorem ofDec_inj : ∀ {s : Sig} {D E : PDot.Source.Dec s}, ofDec D = ofDec E → D = E
  | _, .typ A S U, E, h => by
      cases E <;> first | cases h |
        (simp only [ofDec, Dec.typ.injEq] at h; rw [h.1, ofTy_inj h.2.1, ofTy_inj h.2.2])
  | _, .trm a T, E, h => by
      cases E <;> first | cases h | (simp only [ofDec, Dec.trm.injEq] at h; rw [h.1, ofTy_inj h.2])
end

theorem ofTy_injective {s : Sig} {T U : PDot.Source.Ty s} (h : ofTy T = ofTy U) : T = U :=
  ofTy_inj h

mutual
theorem ofTy_tight : ∀ {s : Sig} (T : PDot.Source.Ty s), (ofTy T).tight = T.tight
  | _, .top => rfl
  | _, .bot => rfl
  | _, .rcd D => by simp only [ofTy, Ty.tight, PDot.Source.Ty.tight, ofDec_tight D]
  | _, .and T U => by simp only [ofTy, Ty.tight, PDot.Source.Ty.tight, ofTy_tight T, ofTy_tight U]
  | _, .sel _ _ => rfl
  | _, .mu T => by simp only [ofTy, Ty.tight, PDot.Source.Ty.tight, ofTy_tight T]
  | _, .all _ _ => rfl
  | _, .sngl _ => rfl
theorem ofDec_tight : ∀ {s : Sig} (D : PDot.Source.Dec s), (ofDec D).tight = D.tight
  | _, .typ _ S U => by
      simp only [ofDec, Dec.tight, PDot.Source.Dec.tight]
      by_cases h : S = U
      · subst h; simp
      · have h' : ofTy S ≠ ofTy U := fun e => h (ofTy_injective e)
        simp [h, h']
  | _, .trm _ T => by simp only [ofDec, Dec.tight, PDot.Source.Dec.tight, ofTy_tight T]
end

theorem ofDef_label {s : Sig} (d : PDot.Source.Def s) : (ofDef d).label = d.label := by
  cases d <;> rfl

theorem ofDefs_get {s : Sig} : ∀ (ds : PDot.Source.Defs s) (l : Label),
    (ofDefs ds).get l = (ds.get l).map ofDef
  | .nil, _ => rfl
  | .cons ds d, l => by
      simp only [ofDefs, Defs.get, PDot.Source.Defs.get, ofDef_label]
      by_cases h : d.label = l
      · simp [h]
      · simp only [h, if_false]; exact ofDefs_get ds l

theorem ofDefs_hasnt {s : Sig} (ds : PDot.Source.Defs s) (l : Label) :
    (ofDefs ds).hasnt l ↔ ds.hasnt l := by
  simp only [Defs.hasnt, PDot.Source.Defs.hasnt, ofDefs_get]
  cases ds.get l <;> simp

theorem ofCtx_lookup {s : Sig} : ∀ (G : PDot.Source.Ctx s) (y : BVar s .var),
    (ofCtx G).lookup y = ofTy (G.lookup y)
  | .cons _ T, .here => (ofTy_weaken T).symm
  | .consSelf _ _, .here => rfl
  | .cons G _, .there y => by
      simp only [ofCtx, Ctx.lookup, PDot.Source.Ctx.lookup, ofCtx_lookup G y, ofTy_weaken]
  | .consSelf G _, .there y => by
      simp only [ofCtx, Ctx.lookup, PDot.Source.Ctx.lookup, ofCtx_lookup G y, ofTy_weaken]

theorem ofStore_get {s : Sig} : ∀ (γ : PDot.Source.Store s) (y : BVar s .var),
    (ofStore γ).get y = ofVal (γ.get y)
  | .cons _ v, .here => (ofVal_weaken v).symm
  | .cons γ _, .there y => by
      simp only [ofStore, Store.get, PDot.Source.Store.get, ofStore_get γ y, ofVal_weaken]

end PDotU

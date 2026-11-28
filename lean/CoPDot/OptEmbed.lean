import OptGdot

/-!
# Query for GDOT-79: the accepted syntaxes inside the candidate ones; the syntax gap, exactly

Not a module of a project.  Written by hand.

* `PDotU.ofTy`, …, `PDotU.ofConf`: the pinned pDOT syntax inside pDOT∨, constructor to
  constructor.  `OptQ.ofG`, …: the accepted gDOT transcription syntax (`RuleAudit.GTy`,
  `Coverage.GTm`, …) inside gDOT∨.
* `noOr`: the type, term or context has no union.
* **The syntax gap, exactly** (`PDotU.rep_iff`, `OptQ.rep_iff`, `OptQ.repTm_iff`): a type of a
  candidate syntax is the image of a type of the accepted syntax **if and only if** it has no
  union; a gDOT∨ term is the image of an accepted gDOT term if and only if none of its type
  definitions has a union.  So the accepted syntaxes are exactly the union-free parts.  This is
  a statement about the literal syntax; it says nothing about encodings.
* `OptQ.erase_ofG`: the erasure of gDOT∨ agrees with the accepted erasure on the accepted types.
-/

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

namespace PDotU

/-! ## The pinned pDOT inside pDOT∨ -/

mutual
def ofTy : PDot.Source.Ty s → Ty s
  | .top => .top
  | .bot => .bot
  | .rcd D => .rcd (ofDec D)
  | .and T U => .and (ofTy T) (ofTy U)
  | .sel p A => .sel p A
  | .mu T => .mu (ofTy T)
  | .all S T => .all (ofTy S) (ofTy T)
  | .sngl p => .sngl p
def ofDec : PDot.Source.Dec s → Dec s
  | .typ A S U => .typ A (ofTy S) (ofTy U)
  | .trm a T => .trm a (ofTy T)
end

mutual
def ofTm : PDot.Source.Tm s → Tm s
  | .val v => .val (ofVal v)
  | .app p q => .app p q
  | .lett t u => .lett (ofTm t) (ofTm u)
  | .path p => .path p
def ofVal : PDot.Source.Val s → Val s
  | .new T ds => .new (ofTy T) (ofDefs ds)
  | .lam T t => .lam (ofTy T) (ofTm t)
def ofDef : PDot.Source.Def s → Def s
  | .typ A T => .typ A (ofTy T)
  | .trm a r => .trm a (ofRhs r)
def ofDefs : PDot.Source.Defs s → Defs s
  | .nil => .nil
  | .cons ds d => .cons (ofDefs ds) (ofDef d)
def ofRhs : PDot.Source.Rhs s → Rhs s
  | .defp p => .defp p
  | .defv v => .defv (ofVal v)
end

def ofCtx : PDot.Source.Ctx s → Ctx s
  | .nil => .nil
  | .cons G T => .cons (ofCtx G) (ofTy T)
  | .consSelf G T => .consSelf (ofCtx G) (ofTy T)

def ofStore : PDot.Source.Store s → Store s
  | .nil => .nil
  | .cons γ v => .cons (ofStore γ) (ofVal v)

def ofConf (c : PDot.Source.Conf) : Conf := ⟨c.s, ofStore c.store, ofTm c.tm⟩

/-! ## No union -/

mutual
def Ty.noOr : Ty s → Bool
  | .top => true
  | .bot => true
  | .rcd D => D.noOr
  | .and T U => T.noOr && U.noOr
  | .or _ _ => false
  | .sel _ _ => true
  | .mu T => T.noOr
  | .all S T => S.noOr && T.noOr
  | .sngl _ => true
def Dec.noOr : Dec s → Bool
  | .typ _ S U => S.noOr && U.noOr
  | .trm _ T => T.noOr
end

mutual
theorem noOr_ofTy : ∀ {s : Sig} (T : PDot.Source.Ty s), (ofTy T).noOr = true
  | _, .top => rfl
  | _, .bot => rfl
  | _, .rcd D => by simp only [ofTy, Ty.noOr, noOr_ofDec D]
  | _, .and T U => by simp only [ofTy, Ty.noOr, noOr_ofTy T, noOr_ofTy U, Bool.and_self]
  | _, .sel _ _ => rfl
  | _, .mu T => by simp only [ofTy, Ty.noOr, noOr_ofTy T]
  | _, .all S T => by simp only [ofTy, Ty.noOr, noOr_ofTy S, noOr_ofTy T, Bool.and_self]
  | _, .sngl _ => rfl
theorem noOr_ofDec : ∀ {s : Sig} (D : PDot.Source.Dec s), (ofDec D).noOr = true
  | _, .typ _ S U => by simp only [ofDec, Dec.noOr, noOr_ofTy S, noOr_ofTy U, Bool.and_self]
  | _, .trm _ T => by simp only [ofDec, Dec.noOr, noOr_ofTy T]
end

mutual
theorem rep_of_noOr : ∀ {s : Sig} (T : Ty s), T.noOr = true → ∃ P, ofTy P = T
  | _, .top, _ => ⟨.top, rfl⟩
  | _, .bot, _ => ⟨.bot, rfl⟩
  | _, .rcd D, h => by
      obtain ⟨E, hE⟩ := repDec_of_noOr D (by simpa only [Ty.noOr] using h)
      exact ⟨.rcd E, by simp only [ofTy, hE]⟩
  | _, .and T U, h => by
      simp only [Ty.noOr, Bool.and_eq_true] at h
      obtain ⟨P, hP⟩ := rep_of_noOr T h.1
      obtain ⟨Q, hQ⟩ := rep_of_noOr U h.2
      exact ⟨.and P Q, by simp only [ofTy, hP, hQ]⟩
  | _, .or _ _, h => nomatch h
  | _, .sel p A, _ => ⟨.sel p A, rfl⟩
  | _, .mu T, h => by
      obtain ⟨P, hP⟩ := rep_of_noOr T (by simpa only [Ty.noOr] using h)
      exact ⟨.mu P, by simp only [ofTy, hP]⟩
  | _, .all S T, h => by
      simp only [Ty.noOr, Bool.and_eq_true] at h
      obtain ⟨P, hP⟩ := rep_of_noOr S h.1
      obtain ⟨Q, hQ⟩ := rep_of_noOr T h.2
      exact ⟨.all P Q, by simp only [ofTy, hP, hQ]⟩
  | _, .sngl p, _ => ⟨.sngl p, rfl⟩
theorem repDec_of_noOr : ∀ {s : Sig} (D : Dec s), D.noOr = true → ∃ E, ofDec E = D
  | _, .typ A S U, h => by
      simp only [Dec.noOr, Bool.and_eq_true] at h
      obtain ⟨P, hP⟩ := rep_of_noOr S h.1
      obtain ⟨Q, hQ⟩ := rep_of_noOr U h.2
      exact ⟨.typ A P Q, by simp only [ofDec, hP, hQ]⟩
  | _, .trm a T, h => by
      obtain ⟨P, hP⟩ := rep_of_noOr T (by simpa only [Dec.noOr] using h)
      exact ⟨.trm a P, by simp only [ofDec, hP]⟩
end

/-- **A pDOT∨ type is a pinned pDOT type exactly when it has no union.** -/
theorem rep_iff {s : Sig} (T : Ty s) : (∃ P, ofTy P = T) ↔ T.noOr = true :=
  ⟨fun ⟨P, hP⟩ => hP ▸ noOr_ofTy P, rep_of_noOr T⟩

end PDotU

namespace OptQ

open PDotU (Ty Dec Ctx)
open RuleAudit (GTy GDec GCtx)
open Coverage (GTm GVl GDm GDms)

/-! ## The accepted gDOT transcription syntax inside gDOT∨ -/

mutual
def ofG : GTy s → GTyU s
  | .top => .top
  | .bot => .bot
  | .rcd D => .rcd (ofGDec D)
  | .and T U => .and (ofG T) (ofG U)
  | .sel p A => .sel p A
  | .mu T => .mu (ofG T)
  | .all S T => .all (ofG S) (ofG T)
  | .sngl p => .sngl p
  | .later T => .later (ofG T)
def ofGDec : GDec s → GDecU s
  | .typ A S U => .typ A (ofG S) (ofG U)
  | .trm a T => .trm a (ofG T)
end

mutual
def ofGTm : GTm s → GTmU s
  | .tv v => .tv (ofGVl v)
  | .app e₁ e₂ => .app (ofGTm e₁) (ofGTm e₂)
  | .proj e l => .proj (ofGTm e) l
  | .skip e => .skip (ofGTm e)
def ofGVl : GVl s → GVlU s
  | .var x => .var x
  | .abs e => .abs (ofGTm e)
  | .obj ds => .obj (ofGDms ds)
def ofGDm : GDm s → GDmU s
  | .tysyn T => .tysyn (ofG T)
  | .fn e => .fn (ofGTm e)
  | .ob ds => .ob (ofGDms ds)
  | .pt p => .pt p
def ofGDms : GDms s → GDmsU s
  | .nil => .nil
  | .cons l d ds => .cons l (ofGDm d) (ofGDms ds)
end

def ofGCtx : GCtx s → GCtxU s
  | .nil => .nil
  | .cons Γ T => .cons (ofGCtx Γ) (ofG T)
  | .consSelf Γ T => .consSelf (ofGCtx Γ) (ofG T)

/-! ## No union -/

mutual
def GTyU.noOr : GTyU s → Bool
  | .top => true
  | .bot => true
  | .rcd D => D.noOr
  | .and T U => T.noOr && U.noOr
  | .or _ _ => false
  | .sel _ _ => true
  | .mu T => T.noOr
  | .all S T => S.noOr && T.noOr
  | .sngl _ => true
  | .later T => T.noOr
def GDecU.noOr : GDecU s → Bool
  | .typ _ S U => S.noOr && U.noOr
  | .trm _ T => T.noOr
end

mutual
/-- Terms have types in their type definitions only. -/
def GTmU.noOr : GTmU s → Bool
  | .tv v => v.noOr
  | .app e₁ e₂ => e₁.noOr && e₂.noOr
  | .proj e _ => e.noOr
  | .skip e => e.noOr
def GVlU.noOr : GVlU s → Bool
  | .var _ => true
  | .abs e => e.noOr
  | .obj ds => ds.noOr
def GDmU.noOr : GDmU s → Bool
  | .tysyn T => T.noOr
  | .fn e => e.noOr
  | .ob ds => ds.noOr
  | .pt _ => true
def GDmsU.noOr : GDmsU s → Bool
  | .nil => true
  | .cons _ d ds => d.noOr && ds.noOr
end

mutual
theorem noOr_ofG : ∀ {s : Sig} (T : GTy s), (ofG T).noOr = true
  | _, .top => rfl
  | _, .bot => rfl
  | _, .rcd D => by simp only [ofG, GTyU.noOr, noOr_ofGDec D]
  | _, .and T U => by simp only [ofG, GTyU.noOr, noOr_ofG T, noOr_ofG U, Bool.and_self]
  | _, .sel _ _ => rfl
  | _, .mu T => by simp only [ofG, GTyU.noOr, noOr_ofG T]
  | _, .all S T => by simp only [ofG, GTyU.noOr, noOr_ofG S, noOr_ofG T, Bool.and_self]
  | _, .sngl _ => rfl
  | _, .later T => by simp only [ofG, GTyU.noOr, noOr_ofG T]
theorem noOr_ofGDec : ∀ {s : Sig} (D : GDec s), (ofGDec D).noOr = true
  | _, .typ _ S U => by simp only [ofGDec, GDecU.noOr, noOr_ofG S, noOr_ofG U, Bool.and_self]
  | _, .trm _ T => by simp only [ofGDec, GDecU.noOr, noOr_ofG T]
end

mutual
theorem rep_of_noOr : ∀ {s : Sig} (T : GTyU s), T.noOr = true → ∃ G, ofG G = T
  | _, .top, _ => ⟨.top, rfl⟩
  | _, .bot, _ => ⟨.bot, rfl⟩
  | _, .rcd D, h => by
      obtain ⟨E, hE⟩ := repDec_of_noOr D (by simpa only [GTyU.noOr] using h)
      exact ⟨.rcd E, by simp only [ofG, hE]⟩
  | _, .and T U, h => by
      simp only [GTyU.noOr, Bool.and_eq_true] at h
      obtain ⟨P, hP⟩ := rep_of_noOr T h.1
      obtain ⟨Q, hQ⟩ := rep_of_noOr U h.2
      exact ⟨.and P Q, by simp only [ofG, hP, hQ]⟩
  | _, .or _ _, h => nomatch h
  | _, .sel p A, _ => ⟨.sel p A, rfl⟩
  | _, .mu T, h => by
      obtain ⟨P, hP⟩ := rep_of_noOr T (by simpa only [GTyU.noOr] using h)
      exact ⟨.mu P, by simp only [ofG, hP]⟩
  | _, .all S T, h => by
      simp only [GTyU.noOr, Bool.and_eq_true] at h
      obtain ⟨P, hP⟩ := rep_of_noOr S h.1
      obtain ⟨Q, hQ⟩ := rep_of_noOr T h.2
      exact ⟨.all P Q, by simp only [ofG, hP, hQ]⟩
  | _, .sngl p, _ => ⟨.sngl p, rfl⟩
  | _, .later T, h => by
      obtain ⟨P, hP⟩ := rep_of_noOr T (by simpa only [GTyU.noOr] using h)
      exact ⟨.later P, by simp only [ofG, hP]⟩
theorem repDec_of_noOr : ∀ {s : Sig} (D : GDecU s), D.noOr = true → ∃ E, ofGDec E = D
  | _, .typ A S U, h => by
      simp only [GDecU.noOr, Bool.and_eq_true] at h
      obtain ⟨P, hP⟩ := rep_of_noOr S h.1
      obtain ⟨Q, hQ⟩ := rep_of_noOr U h.2
      exact ⟨.typ A P Q, by simp only [ofGDec, hP, hQ]⟩
  | _, .trm a T, h => by
      obtain ⟨P, hP⟩ := rep_of_noOr T (by simpa only [GDecU.noOr] using h)
      exact ⟨.trm a P, by simp only [ofGDec, hP]⟩
end

/-- **A gDOT∨ type is an accepted transcription type exactly when it has no union.** -/
theorem rep_iff {s : Sig} (T : GTyU s) : (∃ G, ofG G = T) ↔ T.noOr = true :=
  ⟨fun ⟨G, hG⟩ => hG ▸ noOr_ofG G, rep_of_noOr T⟩

mutual
theorem noOr_ofGTm : ∀ {s : Sig} (e : GTm s), (ofGTm e).noOr = true
  | _, .tv v => by simp only [ofGTm, GTmU.noOr, noOr_ofGVl v]
  | _, .app e₁ e₂ => by simp only [ofGTm, GTmU.noOr, noOr_ofGTm e₁, noOr_ofGTm e₂, Bool.and_self]
  | _, .proj e _ => by simp only [ofGTm, GTmU.noOr, noOr_ofGTm e]
  | _, .skip e => by simp only [ofGTm, GTmU.noOr, noOr_ofGTm e]
theorem noOr_ofGVl : ∀ {s : Sig} (v : GVl s), (ofGVl v).noOr = true
  | _, .var _ => rfl
  | _, .abs e => by simp only [ofGVl, GVlU.noOr, noOr_ofGTm e]
  | _, .obj ds => by simp only [ofGVl, GVlU.noOr, noOr_ofGDms ds]
theorem noOr_ofGDm : ∀ {s : Sig} (d : GDm s), (ofGDm d).noOr = true
  | _, .tysyn T => by simp only [ofGDm, GDmU.noOr, noOr_ofG T]
  | _, .fn e => by simp only [ofGDm, GDmU.noOr, noOr_ofGTm e]
  | _, .ob ds => by simp only [ofGDm, GDmU.noOr, noOr_ofGDms ds]
  | _, .pt _ => rfl
theorem noOr_ofGDms : ∀ {s : Sig} (ds : GDms s), (ofGDms ds).noOr = true
  | _, .nil => rfl
  | _, .cons _ d ds => by simp only [ofGDms, GDmsU.noOr, noOr_ofGDm d, noOr_ofGDms ds, Bool.and_self]
end

mutual
theorem repTm_of_noOr : ∀ {s : Sig} (e : GTmU s), e.noOr = true → ∃ g, ofGTm g = e
  | _, .tv v, h => by
      obtain ⟨w, hw⟩ := repVl_of_noOr v (by simpa only [GTmU.noOr] using h)
      exact ⟨.tv w, by simp only [ofGTm, hw]⟩
  | _, .app e₁ e₂, h => by
      simp only [GTmU.noOr, Bool.and_eq_true] at h
      obtain ⟨g₁, h₁⟩ := repTm_of_noOr e₁ h.1
      obtain ⟨g₂, h₂⟩ := repTm_of_noOr e₂ h.2
      exact ⟨.app g₁ g₂, by simp only [ofGTm, h₁, h₂]⟩
  | _, .proj e l, h => by
      obtain ⟨g, hg⟩ := repTm_of_noOr e (by simpa only [GTmU.noOr] using h)
      exact ⟨.proj g l, by simp only [ofGTm, hg]⟩
  | _, .skip e, h => by
      obtain ⟨g, hg⟩ := repTm_of_noOr e (by simpa only [GTmU.noOr] using h)
      exact ⟨.skip g, by simp only [ofGTm, hg]⟩
theorem repVl_of_noOr : ∀ {s : Sig} (v : GVlU s), v.noOr = true → ∃ w, ofGVl w = v
  | _, .var x, _ => ⟨.var x, rfl⟩
  | _, .abs e, h => by
      obtain ⟨g, hg⟩ := repTm_of_noOr e (by simpa only [GVlU.noOr] using h)
      exact ⟨.abs g, by simp only [ofGVl, hg]⟩
  | _, .obj ds, h => by
      obtain ⟨g, hg⟩ := repDms_of_noOr ds (by simpa only [GVlU.noOr] using h)
      exact ⟨.obj g, by simp only [ofGVl, hg]⟩
theorem repDm_of_noOr : ∀ {s : Sig} (d : GDmU s), d.noOr = true → ∃ g, ofGDm g = d
  | _, .tysyn T, h => by
      obtain ⟨G, hG⟩ := rep_of_noOr T (by simpa only [GDmU.noOr] using h)
      exact ⟨.tysyn G, by simp only [ofGDm, hG]⟩
  | _, .fn e, h => by
      obtain ⟨g, hg⟩ := repTm_of_noOr e (by simpa only [GDmU.noOr] using h)
      exact ⟨.fn g, by simp only [ofGDm, hg]⟩
  | _, .ob ds, h => by
      obtain ⟨g, hg⟩ := repDms_of_noOr ds (by simpa only [GDmU.noOr] using h)
      exact ⟨.ob g, by simp only [ofGDm, hg]⟩
  | _, .pt p, _ => ⟨.pt p, rfl⟩
theorem repDms_of_noOr : ∀ {s : Sig} (ds : GDmsU s), ds.noOr = true → ∃ g, ofGDms g = ds
  | _, .nil, _ => ⟨.nil, rfl⟩
  | _, .cons l d ds, h => by
      simp only [GDmsU.noOr, Bool.and_eq_true] at h
      obtain ⟨g, hg⟩ := repDm_of_noOr d h.1
      obtain ⟨gs, hgs⟩ := repDms_of_noOr ds h.2
      exact ⟨.cons l g gs, by simp only [ofGDms, hg, hgs]⟩
end

/-- **A gDOT∨ term is an accepted transcription term exactly when no type definition in it has
a union.** -/
theorem repTm_iff {s : Sig} (e : GTmU s) : (∃ g, ofGTm g = e) ↔ e.noOr = true :=
  ⟨fun ⟨g, hg⟩ => hg ▸ noOr_ofGTm g, repTm_of_noOr e⟩

/-! ## Erasure agrees on the accepted types -/

mutual
theorem erase_ofG : ∀ {s : Sig} (T : GTy s), (ofG T).erase = PDotU.ofTy T.erase
  | _, .top => rfl
  | _, .bot => rfl
  | _, .rcd D => by simp only [ofG, GTyU.erase, GTy.erase, PDotU.ofTy, erase_ofGDec D]
  | _, .and T U => by simp only [ofG, GTyU.erase, GTy.erase, PDotU.ofTy, erase_ofG T, erase_ofG U]
  | _, .sel _ _ => rfl
  | _, .mu T => by simp only [ofG, GTyU.erase, GTy.erase, PDotU.ofTy, erase_ofG T]
  | _, .all S T => by simp only [ofG, GTyU.erase, GTy.erase, PDotU.ofTy, erase_ofG S, erase_ofG T]
  | _, .sngl _ => rfl
  | _, .later T => by simp only [ofG, GTyU.erase, GTy.erase, erase_ofG T]
theorem erase_ofGDec : ∀ {s : Sig} (D : GDec s), (ofGDec D).erase = PDotU.ofDec D.erase
  | _, .typ _ S U => by
      simp only [ofGDec, GDecU.erase, GDec.erase, PDotU.ofDec, erase_ofG S, erase_ofG U]
  | _, .trm _ T => by simp only [ofGDec, GDecU.erase, GDec.erase, PDotU.ofDec, erase_ofG T]
end

end OptQ

#print axioms PDotU.rep_iff
#print axioms OptQ.rep_iff
#print axioms OptQ.repTm_iff
#print axioms OptQ.erase_ofG

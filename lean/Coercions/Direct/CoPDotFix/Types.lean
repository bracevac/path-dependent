import Coercions.FC.PDot.Source.Repl

/-!
# CoPDot-Fix Types: pDOT types extended with union types (`Ty.or`)

Extends `PDot.Source.{Ty, Dec, Repl}` with union types `Ty.or S T` while keeping
`PDot.Source` completely untouched. Provides:
- `Ty`, `Dec` with `rename`, `subst`, `weaken`, `substPath`, and standard binding laws;
- `Ty.tight` and `Repl` / `ReplDec` (with `ror1`, `ror2`) + `Repl.swap`;
- exact embedding `Ty.ofPDot : PDot.Source.Ty s → Ty s` and erasure `Ty.eraseToPDot : Ty s → PDot.Source.Ty s`
  satisfying `(Ty.ofPDot T).eraseToPDot = T`.
-/

namespace CoPDotFix

open Paths.FCdot (Kind Sig BVar Rename Label Path PathSubst)

/-! ## 1. Types and declarations with unions -/

mutual

inductive Ty : Sig → Type where
  | top : Ty s
  | bot : Ty s
  | rcd : Dec s → Ty s
  | and : Ty s → Ty s → Ty s
  | or : Ty s → Ty s → Ty s
  | sel : Path s → Label → Ty s
  | mu : Ty (s,x) → Ty s
  | all : Ty s → Ty (s,x) → Ty s
  | sngl : Path s → Ty s

inductive Dec : Sig → Type where
  | typ : Label → Ty s → Ty s → Dec s
  | trm : Label → Ty s → Dec s

end

deriving instance DecidableEq for Ty, Dec

/-! ## 2. Renaming, path substitution, weakening, and opening -/

mutual

def Ty.rename : Ty s1 → Rename s1 s2 → Ty s2
  | .top, _ => .top
  | .bot, _ => .bot
  | .rcd D, ρ => .rcd (D.rename ρ)
  | .and T U, ρ => .and (T.rename ρ) (U.rename ρ)
  | .or T U, ρ => .or (T.rename ρ) (U.rename ρ)
  | .sel p A, ρ => .sel (p.rename ρ) A
  | .mu T, ρ => .mu (T.rename ρ.lift)
  | .all S T, ρ => .all (S.rename ρ) (T.rename ρ.lift)
  | .sngl p, ρ => .sngl (p.rename ρ)

def Dec.rename : Dec s1 → Rename s1 s2 → Dec s2
  | .typ A S U, ρ => .typ A (S.rename ρ) (U.rename ρ)
  | .trm a T, ρ => .trm a (T.rename ρ)

end

mutual

def Ty.subst : Ty s1 → PathSubst s1 s2 → Ty s2
  | .top, _ => .top
  | .bot, _ => .bot
  | .rcd D, σ => .rcd (D.subst σ)
  | .and T U, σ => .and (T.subst σ) (U.subst σ)
  | .or T U, σ => .or (T.subst σ) (U.subst σ)
  | .sel p A, σ => .sel (p.subst σ) A
  | .mu T, σ => .mu (T.subst σ.lift)
  | .all S T, σ => .all (S.subst σ) (T.subst σ.lift)
  | .sngl p, σ => .sngl (p.subst σ)

def Dec.subst : Dec s1 → PathSubst s1 s2 → Dec s2
  | .typ A S U, σ => .typ A (S.subst σ) (U.subst σ)
  | .trm a T, σ => .trm a (T.subst σ)

end

def Ty.weaken (T : Ty s) : Ty (s,x) := T.rename Rename.succ
def Dec.weaken (D : Dec s) : Dec (s,x) := D.rename Rename.succ

def Ty.substPath (T : Ty (s,x)) (p : Path s) : Ty s := T.subst (PathSubst.one p)
def Dec.substPath (D : Dec (s,x)) (p : Path s) : Dec s := D.subst (PathSubst.one p)

/-! ### Standard binding laws -/

mutual

theorem Ty.rename_id : ∀ (T : Ty s), T.rename Rename.id = T
  | .top => rfl
  | .bot => rfl
  | .rcd D => by simp only [Ty.rename, Dec.rename_id D]
  | .and T U => by simp only [Ty.rename, Ty.rename_id T, Ty.rename_id U]
  | .or T U => by simp only [Ty.rename, Ty.rename_id T, Ty.rename_id U]
  | .sel p A => by simp only [Ty.rename, Path.rename_id]
  | .mu T => by simp only [Ty.rename, Rename.lift_id, Ty.rename_id T]
  | .all S T => by simp only [Ty.rename, Rename.lift_id, Ty.rename_id S, Ty.rename_id T]
  | .sngl p => by simp only [Ty.rename, Path.rename_id]

theorem Dec.rename_id : ∀ (D : Dec s), D.rename Rename.id = D
  | .typ A S U => by simp only [Dec.rename, Ty.rename_id S, Ty.rename_id U]
  | .trm a T => by simp only [Dec.rename, Ty.rename_id T]

end

mutual

theorem Ty.rename_rename : ∀ (T : Ty s1) (ρ : Rename s1 s2) (ρ' : Rename s2 s3),
    (T.rename ρ).rename ρ' = T.rename (ρ.comp ρ')
  | .top, _, _ => rfl
  | .bot, _, _ => rfl
  | .rcd D, ρ, ρ' => by simp only [Ty.rename, Dec.rename_rename D ρ ρ']
  | .and T U, ρ, ρ' => by simp only [Ty.rename, Ty.rename_rename T ρ ρ', Ty.rename_rename U ρ ρ']
  | .or T U, ρ, ρ' => by simp only [Ty.rename, Ty.rename_rename T ρ ρ', Ty.rename_rename U ρ ρ']
  | .sel p A, ρ, ρ' => by simp only [Ty.rename, Path.rename_comp]
  | .mu T, ρ, ρ' => by simp only [Ty.rename, Ty.rename_rename T ρ.lift ρ'.lift, Rename.lift_comp]
  | .all S T, ρ, ρ' => by
      simp only [Ty.rename, Ty.rename_rename S ρ ρ', Ty.rename_rename T ρ.lift ρ'.lift, Rename.lift_comp]
  | .sngl p, ρ, ρ' => by simp only [Ty.rename, Path.rename_comp]

theorem Dec.rename_rename : ∀ (D : Dec s1) (ρ : Rename s1 s2) (ρ' : Rename s2 s3),
    (D.rename ρ).rename ρ' = D.rename (ρ.comp ρ')
  | .typ A S U, ρ, ρ' => by simp only [Dec.rename, Ty.rename_rename S ρ ρ', Ty.rename_rename U ρ ρ']
  | .trm a T, ρ, ρ' => by simp only [Dec.rename, Ty.rename_rename T ρ ρ']

end

mutual

theorem Ty.subst_ofRename : ∀ (T : Ty s1) (ρ : Rename s1 s2),
    T.subst (PathSubst.ofRename ρ) = T.rename ρ
  | .top, _ => rfl
  | .bot, _ => rfl
  | .rcd D, ρ => by simp only [Ty.subst, Ty.rename, Dec.subst_ofRename D ρ]
  | .and T U, ρ => by simp only [Ty.subst, Ty.rename, Ty.subst_ofRename T ρ, Ty.subst_ofRename U ρ]
  | .or T U, ρ => by simp only [Ty.subst, Ty.rename, Ty.subst_ofRename T ρ, Ty.subst_ofRename U ρ]
  | .sel p A, ρ => by simp only [Ty.subst, Ty.rename, Path.subst_ofRename]
  | .mu T, ρ => by simp only [Ty.subst, Ty.rename, PathSubst.lift_ofRename, Ty.subst_ofRename T ρ.lift]
  | .all S T, ρ => by
      simp only [Ty.subst, Ty.rename, PathSubst.lift_ofRename, Ty.subst_ofRename S ρ, Ty.subst_ofRename T ρ.lift]
  | .sngl p, ρ => by simp only [Ty.subst, Ty.rename, Path.subst_ofRename]

theorem Dec.subst_ofRename : ∀ (D : Dec s1) (ρ : Rename s1 s2),
    D.subst (PathSubst.ofRename ρ) = D.rename ρ
  | .typ A S U, ρ => by simp only [Dec.subst, Dec.rename, Ty.subst_ofRename S ρ, Ty.subst_ofRename U ρ]
  | .trm a T, ρ => by simp only [Dec.subst, Dec.rename, Ty.subst_ofRename T ρ]

end

mutual

theorem Ty.subst_subst : ∀ (T : Ty s1) (σ : PathSubst s1 s2) (τ : PathSubst s2 s3),
    (T.subst σ).subst τ = T.subst (σ.comp τ)
  | .top, _, _ => rfl
  | .bot, _, _ => rfl
  | .rcd D, σ, τ => by simp only [Ty.subst, Dec.subst_subst D σ τ]
  | .and T U, σ, τ => by simp only [Ty.subst, Ty.subst_subst T σ τ, Ty.subst_subst U σ τ]
  | .or T U, σ, τ => by simp only [Ty.subst, Ty.subst_subst T σ τ, Ty.subst_subst U σ τ]
  | .sel p A, σ, τ => by simp only [Ty.subst, Path.subst_subst]
  | .mu T, σ, τ => by simp only [Ty.subst, Ty.subst_subst T σ.lift τ.lift, PathSubst.comp_lift]
  | .all S T, σ, τ => by
      simp only [Ty.subst, Ty.subst_subst S σ τ, Ty.subst_subst T σ.lift τ.lift, PathSubst.comp_lift]
  | .sngl p, σ, τ => by simp only [Ty.subst, Path.subst_subst]

theorem Dec.subst_subst : ∀ (D : Dec s1) (σ : PathSubst s1 s2) (τ : PathSubst s2 s3),
    (D.subst σ).subst τ = D.subst (σ.comp τ)
  | .typ A S U, σ, τ => by simp only [Dec.subst, Ty.subst_subst S σ τ, Ty.subst_subst U σ τ]
  | .trm a T, σ, τ => by simp only [Dec.subst, Ty.subst_subst T σ τ]

end

theorem Ty.weaken_substPath (X : Ty s) (p : Path s) : X.weaken.substPath p = X := by
  rw [Ty.weaken, ← Ty.subst_ofRename, Ty.substPath, Ty.subst_subst,
    PDot.Source.PathSubst.ofRename_succ_comp_one, Ty.subst_ofRename, Ty.rename_id]

theorem Ty.substPath_subst (X : Ty (s1,x)) (q : Path s1) (σ : PathSubst s1 s2) :
    (X.substPath q).subst σ = (X.subst σ.lift).substPath (q.subst σ) := by
  rw [Ty.substPath, Ty.substPath, Ty.subst_subst, Ty.subst_subst, PathSubst.one_comp]

/-! ## 3. Tight bounds and replacement (`Repl`) with union cases -/

mutual

def Ty.tight : Ty s → Bool
  | .top => true
  | .bot => true
  | .rcd D => D.tight
  | .and T U => T.tight && U.tight
  | .or T U => T.tight && U.tight
  | .sel _ _ => true
  | .mu T => T.tight
  | .all _ _ => true
  | .sngl _ => true

def Dec.tight : Dec s → Bool
  | .typ _ S U => decide (S = U)
  | .trm _ T => T.tight

end

mutual

theorem Ty.tight_subst : ∀ (T : Ty s1) (σ : PathSubst s1 s2),
    T.tight = true → (T.subst σ).tight = true
  | .top, _, _ | .bot, _, _ | .sel _ _, _, _ | .all _ _, _, _ | .sngl _, _, _ => rfl
  | .rcd D, σ, h => Dec.tight_subst D σ h
  | .and T U, σ, h => by
      simp only [Ty.tight, Bool.and_eq_true] at h
      simp only [Ty.subst, Ty.tight, Ty.tight_subst T σ h.1, Ty.tight_subst U σ h.2, Bool.and_self]
  | .or T U, σ, h => by
      simp only [Ty.tight, Bool.and_eq_true] at h
      simp only [Ty.subst, Ty.tight, Ty.tight_subst T σ h.1, Ty.tight_subst U σ h.2, Bool.and_self]
  | .mu T, σ, h => Ty.tight_subst T σ.lift h

theorem Dec.tight_subst : ∀ (D : Dec s1) (σ : PathSubst s1 s2),
    D.tight = true → (D.subst σ).tight = true
  | .typ _ S U, σ, h => by
      simp only [Dec.tight, decide_eq_true_eq] at h; subst h
      simp only [Dec.subst, Dec.tight, decide_true]
  | .trm _ T, σ, h => Ty.tight_subst T σ h

end

mutual

inductive Repl : Path s → Path s → Ty s → Ty s → Type where
  | rrcd : ReplDec p q D1 D2 → Repl p q (.rcd D1) (.rcd D2)
  | rand1 : Repl p q T1 T2 → Repl p q (.and T1 U) (.and T2 U)
  | rand2 : Repl p q T1 T2 → Repl p q (.and U T1) (.and U T2)
  | ror1 : Repl p q T1 T2 → Repl p q (.or T1 U) (.or T2 U)
  | ror2 : Repl p q T1 T2 → Repl p q (.or U T1) (.or U T2)
  | rpath : Repl p q (.sel (p.ext bs) A) (.sel (q.ext bs) A)
  | rbnd : Repl p.weaken q.weaken T1 T2 → Repl p q (.mu T1) (.mu T2)
  | rall1 : Repl p q T1 T2 → Repl p q (.all T1 U) (.all T2 U)
  | rall2 : Repl p.weaken q.weaken T1 T2 → Repl p q (.all U T1) (.all U T2)
  | rsngl : Repl p q (.sngl (p.ext bs)) (.sngl (q.ext bs))

inductive ReplDec : Path s → Path s → Dec s → Dec s → Type where
  | rdtyp1 : Repl p q T1 T2 → ReplDec p q (.typ A T1 U) (.typ A T2 U)
  | rdtyp2 : Repl p q T1 T2 → ReplDec p q (.typ A U T1) (.typ A U T2)
  | rdtrm : Repl p q T1 T2 → ReplDec p q (.trm a T1) (.trm a T2)

end

mutual

def Repl.swap : Repl p q T1 T2 → Repl q p T2 T1
  | .rrcd h => .rrcd h.swap
  | .rand1 h => .rand1 h.swap
  | .rand2 h => .rand2 h.swap
  | .ror1 h => .ror1 h.swap
  | .ror2 h => .ror2 h.swap
  | .rpath => .rpath
  | .rbnd h => .rbnd h.swap
  | .rall1 h => .rall1 h.swap
  | .rall2 h => .rall2 h.swap
  | .rsngl => .rsngl

def ReplDec.swap : ReplDec p q D1 D2 → ReplDec q p D2 D1
  | .rdtyp1 h => .rdtyp1 h.swap
  | .rdtyp2 h => .rdtyp2 h.swap
  | .rdtrm h => .rdtrm h.swap

end

/-! ## 4. Embedding `PDot.Source.{Ty, Dec, Repl}` and erasure `eraseToPDot` -/

mutual

def Ty.ofPDot : PDot.Source.Ty s → Ty s
  | .top => .top
  | .bot => .bot
  | .rcd D => .rcd (Dec.ofPDot D)
  | .and T U => .and (Ty.ofPDot T) (Ty.ofPDot U)
  | .sel p A => .sel p A
  | .mu T => .mu (Ty.ofPDot T)
  | .all S T => .all (Ty.ofPDot S) (Ty.ofPDot T)
  | .sngl p => .sngl p

def Dec.ofPDot : PDot.Source.Dec s → Dec s
  | .typ A S U => .typ A (Ty.ofPDot S) (Ty.ofPDot U)
  | .trm a T => .trm a (Ty.ofPDot T)

end

mutual

def Ty.eraseToPDot : Ty s → PDot.Source.Ty s
  | .top => .top
  | .bot => .bot
  | .rcd D => .rcd D.eraseToPDot
  | .and T U => .and T.eraseToPDot U.eraseToPDot
  | .or _ _ => .top
  | .sel p A => .sel p A
  | .mu T => .mu T.eraseToPDot
  | .all S T => .all S.eraseToPDot T.eraseToPDot
  | .sngl p => .sngl p

def Dec.eraseToPDot : Dec s → PDot.Source.Dec s
  | .typ A S U => .typ A S.eraseToPDot U.eraseToPDot
  | .trm a T => .trm a T.eraseToPDot

end

mutual

theorem Ty.eraseToPDot_ofPDot : ∀ (T : PDot.Source.Ty s), (Ty.ofPDot T).eraseToPDot = T
  | .top => rfl
  | .bot => rfl
  | .rcd D => by simp only [Ty.ofPDot, Ty.eraseToPDot, Dec.eraseToPDot_ofPDot D]
  | .and T U => by simp only [Ty.ofPDot, Ty.eraseToPDot, Ty.eraseToPDot_ofPDot T, Ty.eraseToPDot_ofPDot U]
  | .sel _ _ => rfl
  | .mu T => by simp only [Ty.ofPDot, Ty.eraseToPDot, Ty.eraseToPDot_ofPDot T]
  | .all S T => by simp only [Ty.ofPDot, Ty.eraseToPDot, Ty.eraseToPDot_ofPDot S, Ty.eraseToPDot_ofPDot T]
  | .sngl _ => rfl

theorem Dec.eraseToPDot_ofPDot : ∀ (D : PDot.Source.Dec s), (Dec.ofPDot D).eraseToPDot = D
  | .typ _ S U => by simp only [Dec.ofPDot, Dec.eraseToPDot, Ty.eraseToPDot_ofPDot S, Ty.eraseToPDot_ofPDot U]
  | .trm _ T => by simp only [Dec.ofPDot, Dec.eraseToPDot, Ty.eraseToPDot_ofPDot T]

end

mutual

theorem Ty.ofPDot_rename : ∀ (T : PDot.Source.Ty s1) (ρ : Rename s1 s2),
    Ty.ofPDot (T.rename ρ) = (Ty.ofPDot T).rename ρ
  | .top, _ | .bot, _ | .sel _ _, _ | .sngl _, _ => rfl
  | .rcd D, ρ => by simp only [PDot.Source.Ty.rename, Ty.ofPDot, Ty.rename, Dec.ofPDot_rename D ρ]
  | .and T U, ρ => by simp only [PDot.Source.Ty.rename, Ty.ofPDot, Ty.rename, Ty.ofPDot_rename T ρ, Ty.ofPDot_rename U ρ]
  | .mu T, ρ => by simp only [PDot.Source.Ty.rename, Ty.ofPDot, Ty.rename, Ty.ofPDot_rename T ρ.lift]
  | .all S T, ρ => by simp only [PDot.Source.Ty.rename, Ty.ofPDot, Ty.rename, Ty.ofPDot_rename S ρ, Ty.ofPDot_rename T ρ.lift]

theorem Dec.ofPDot_rename : ∀ (D : PDot.Source.Dec s1) (ρ : Rename s1 s2),
    Dec.ofPDot (D.rename ρ) = (Dec.ofPDot D).rename ρ
  | .typ _ S U, ρ => by simp only [PDot.Source.Dec.rename, Dec.ofPDot, Dec.rename, Ty.ofPDot_rename S ρ, Ty.ofPDot_rename U ρ]
  | .trm _ T, ρ => by simp only [PDot.Source.Dec.rename, Dec.ofPDot, Dec.rename, Ty.ofPDot_rename T ρ]

end

mutual

theorem Ty.ofPDot_subst : ∀ (T : PDot.Source.Ty s1) (σ : PathSubst s1 s2),
    Ty.ofPDot (T.subst σ) = (Ty.ofPDot T).subst σ
  | .top, _ | .bot, _ | .sel _ _, _ | .sngl _, _ => rfl
  | .rcd D, σ => by simp only [PDot.Source.Ty.subst, Ty.ofPDot, Ty.subst, Dec.ofPDot_subst D σ]
  | .and T U, σ => by simp only [PDot.Source.Ty.subst, Ty.ofPDot, Ty.subst, Ty.ofPDot_subst T σ, Ty.ofPDot_subst U σ]
  | .mu T, σ => by simp only [PDot.Source.Ty.subst, Ty.ofPDot, Ty.subst, Ty.ofPDot_subst T σ.lift]
  | .all S T, σ => by simp only [PDot.Source.Ty.subst, Ty.ofPDot, Ty.subst, Ty.ofPDot_subst S σ, Ty.ofPDot_subst T σ.lift]

theorem Dec.ofPDot_subst : ∀ (D : PDot.Source.Dec s1) (σ : PathSubst s1 s2),
    Dec.ofPDot (D.subst σ) = (Dec.ofPDot D).subst σ
  | .typ _ S U, σ => by simp only [PDot.Source.Dec.subst, Dec.ofPDot, Dec.subst, Ty.ofPDot_subst S σ, Ty.ofPDot_subst U σ]
  | .trm _ T, σ => by simp only [PDot.Source.Dec.subst, Dec.ofPDot, Dec.subst, Ty.ofPDot_subst T σ]

end

theorem Ty.ofPDot_weaken (T : PDot.Source.Ty s) : Ty.ofPDot T.weaken = (Ty.ofPDot T).weaken :=
  Ty.ofPDot_rename T Rename.succ

theorem Ty.ofPDot_substPath (T : PDot.Source.Ty (s,x)) (p : Path s) :
    Ty.ofPDot (T.substPath p) = (Ty.ofPDot T).substPath p :=
  Ty.ofPDot_subst T (PathSubst.one p)

mutual

theorem Ty.ofPDot_tight : ∀ (T : PDot.Source.Ty s),
    T.tight = true → (Ty.ofPDot T).tight = true
  | .top, _ | .bot, _ | .sel _ _, _ | .all _ _, _ | .sngl _, _ => rfl
  | .rcd D, h => Dec.ofPDot_tight D h
  | .and T U, h => by
      simp only [PDot.Source.Ty.tight, Bool.and_eq_true] at h
      simp only [Ty.ofPDot, Ty.tight, Ty.ofPDot_tight T h.1, Ty.ofPDot_tight U h.2, Bool.and_self]
  | .mu T, h => Ty.ofPDot_tight T h

theorem Dec.ofPDot_tight : ∀ (D : PDot.Source.Dec s),
    D.tight = true → (Dec.ofPDot D).tight = true
  | .typ _ S U, h => by
      simp only [PDot.Source.Dec.tight, decide_eq_true_eq] at h; subst h
      simp only [Dec.ofPDot, Dec.tight, decide_true]
  | .trm _ T, h => Ty.ofPDot_tight T h

end

mutual

theorem Ty.eraseToPDot_rename : ∀ (T : Ty s1) (ρ : Rename s1 s2),
    (T.rename ρ).eraseToPDot = T.eraseToPDot.rename ρ
  | .top, _ | .bot, _ | .or _ _, _ | .sel _ _, _ | .sngl _, _ => rfl
  | .rcd D, ρ => by simp only [Ty.rename, Ty.eraseToPDot, PDot.Source.Ty.rename, Dec.eraseToPDot_rename D ρ]
  | .and T U, ρ => by simp only [Ty.rename, Ty.eraseToPDot, PDot.Source.Ty.rename, Ty.eraseToPDot_rename T ρ, Ty.eraseToPDot_rename U ρ]
  | .mu T, ρ => by simp only [Ty.rename, Ty.eraseToPDot, PDot.Source.Ty.rename, Ty.eraseToPDot_rename T ρ.lift]
  | .all S T, ρ => by simp only [Ty.rename, Ty.eraseToPDot, PDot.Source.Ty.rename, Ty.eraseToPDot_rename S ρ, Ty.eraseToPDot_rename T ρ.lift]

theorem Dec.eraseToPDot_rename : ∀ (D : Dec s1) (ρ : Rename s1 s2),
    (D.rename ρ).eraseToPDot = D.eraseToPDot.rename ρ
  | .typ _ S U, ρ => by simp only [Dec.rename, Dec.eraseToPDot, PDot.Source.Dec.rename, Ty.eraseToPDot_rename S ρ, Ty.eraseToPDot_rename U ρ]
  | .trm _ T, ρ => by simp only [Dec.rename, Dec.eraseToPDot, PDot.Source.Dec.rename, Ty.eraseToPDot_rename T ρ]

end

mutual

theorem Ty.eraseToPDot_subst : ∀ (T : Ty s1) (σ : PathSubst s1 s2),
    (T.subst σ).eraseToPDot = T.eraseToPDot.subst σ
  | .top, _ | .bot, _ | .or _ _, _ | .sel _ _, _ | .sngl _, _ => rfl
  | .rcd D, σ => by simp only [Ty.subst, Ty.eraseToPDot, PDot.Source.Ty.subst, Dec.eraseToPDot_subst D σ]
  | .and T U, σ => by simp only [Ty.subst, Ty.eraseToPDot, PDot.Source.Ty.subst, Ty.eraseToPDot_subst T σ, Ty.eraseToPDot_subst U σ]
  | .mu T, σ => by simp only [Ty.subst, Ty.eraseToPDot, PDot.Source.Ty.subst, Ty.eraseToPDot_subst T σ.lift]
  | .all S T, σ => by simp only [Ty.subst, Ty.eraseToPDot, PDot.Source.Ty.subst, Ty.eraseToPDot_subst S σ, Ty.eraseToPDot_subst T σ.lift]

theorem Dec.eraseToPDot_subst : ∀ (D : Dec s1) (σ : PathSubst s1 s2),
    (D.subst σ).eraseToPDot = D.eraseToPDot.subst σ
  | .typ _ S U, σ => by simp only [Dec.subst, Dec.eraseToPDot, PDot.Source.Dec.subst, Ty.eraseToPDot_subst S σ, Ty.eraseToPDot_subst U σ]
  | .trm _ T, σ => by simp only [Dec.subst, Dec.eraseToPDot, PDot.Source.Dec.subst, Ty.eraseToPDot_subst T σ]

end

mutual

def Repl.ofPDot : PDot.Source.Repl p q T1 T2 → Repl p q (Ty.ofPDot T1) (Ty.ofPDot T2)
  | .rrcd h => .rrcd (ReplDec.ofPDot h)
  | .rand1 h => .rand1 (Repl.ofPDot h)
  | .rand2 h => .rand2 (Repl.ofPDot h)
  | .rpath => .rpath
  | .rbnd h => .rbnd (Repl.ofPDot h)
  | .rall1 h => .rall1 (Repl.ofPDot h)
  | .rall2 h => .rall2 (Repl.ofPDot h)
  | .rsngl => .rsngl

def ReplDec.ofPDot : PDot.Source.ReplDec p q D1 D2 → ReplDec p q (Dec.ofPDot D1) (Dec.ofPDot D2)
  | .rdtyp1 h => .rdtyp1 (Repl.ofPDot h)
  | .rdtyp2 h => .rdtyp2 (Repl.ofPDot h)
  | .rdtrm h => .rdtrm (Repl.ofPDot h)

end

end CoPDotFix

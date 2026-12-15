import Coercions.Direct.CoPDotSimp.Norm
import Coercions.FC.PDot.Source.Reduction

/-!
# CoPDotSimp Term & Safety: coercion-annotated pDOT syntax, `PathSafe`, and direct safety on `PDot.Source.Red`

No `View`, no `Wrap`, no `Ev`, no `PathCo`, no `StoreOracle`, no `TyEq.toCo`, no `consSelf`:
- `Tm`, `Val`, `Def`, `Defs`, `Rhs` mirror `PDot.Source` literally, carrying only `Co s 0`.
- `Val.new T ds` types its body under `Γ.cons (.mu T) true` (so self-instantiation in the store
  is just a `Rename`, eliminating `consSelf` and `unfoldSelf`/`unfoldVar`).
- `CoTy.normalizes` / `CoTy.normalizes_all` peel function coercions directly in `Γ`.
- Direct Progress, Preservation, `PathSafe`, and Type Safety on unmodified `PDot.Source.{Red, Reds, ExtRed}`.
-/

namespace CoPDotSimp

open Paths.FCdot (Kind Sig BVar Rename Label Path PathSubst)
open CoPDotFix (Ty Dec)

/-! ## 1. Annotated pDOT syntax & erasure to `PDot.Source` -/

mutual

inductive Tm : Sig → Type where
  | val : Val s → Co (s,x) 0 → Tm s
  | app : Path s → Co s 0 → Path s → Co s 0 → Tm s
  | appLam : Path s → Ty s → Tm (s,x) → Co s 0 → Path s → Co s 0 → Tm s
  | lett : Tm s → Tm (s,x) → Tm s
  | path : Path s → Co s 0 → Tm s
  | cast : Tm s → Co s 0 → Tm s

inductive Val : Sig → Type where
  | new : Ty (s,x) → Defs (s,x) → Val s
  | lam : Ty s → Tm (s,x) → Val s

inductive Def : Sig → Type where
  | typ : Label → Ty s → Def s
  | trm : Label → Rhs s → Def s

inductive Defs : Sig → Type where
  | nil : Defs s
  | cons : Defs s → Def s → Defs s

inductive Rhs : Sig → Type where
  | defp : Path s → Co s 0 → Rhs s
  | deflam : Ty s → Tm (s,x) → Co s 0 → Rhs s
  | defnew : Ty (s,x) → PDot.Source.Defs (s,x) → Defs s → Rhs s

end

mutual

def Tm.erase : Tm s → PDot.Source.Tm s
  | .val v _ => .val v.erase
  | .app p _ q _ => .app p q
  | .appLam p _ _ _ q _ => .app p q
  | .lett t u => .lett t.erase u.erase
  | .path p _ => .path p
  | .cast t _ => t.erase

def Val.erase : Val s → PDot.Source.Val s
  | .new T ds => .new T.eraseToPDot ds.erase
  | .lam S t => .lam S.eraseToPDot t.erase

def Def.erase : Def s → PDot.Source.Def s
  | .typ A T => .typ A T.eraseToPDot
  | .trm a r => .trm a r.erase

def Defs.erase : Defs s → PDot.Source.Defs s
  | .nil => .nil
  | .cons ds d => .cons ds.erase d.erase

def Rhs.erase : Rhs s → PDot.Source.Rhs s
  | .defp p _ => .defp p
  | .deflam S t _ => .defv (.lam S.eraseToPDot t.erase)
  | .defnew T raw _ => .defv (.new T.eraseToPDot raw)

end

def Def.label : Def s → Label
  | .typ A _ => A
  | .trm a _ => a

def Defs.get : Defs s → Label → Option (Def s)
  | .nil, _ => none
  | .cons ds d, ℓ => if d.label = ℓ then some d else ds.get ℓ

def Defs.hasnt (ds : Defs s) (ℓ : Label) : Prop := ds.get ℓ = none

theorem Def.erase_label : ∀ (d : Def s), d.erase.label = d.label
  | .typ _ _ => rfl
  | .trm _ _ => rfl

theorem Defs.erase_get : ∀ (ds : Defs s) (ℓ : Label),
    ds.erase.get ℓ = (ds.get ℓ).map Def.erase
  | .nil, _ => rfl
  | .cons ds d, ℓ => by
      simp only [Defs.erase, PDot.Source.Defs.get, Defs.get, Def.erase_label]
      by_cases h : d.label = ℓ
      · simp [h]
      · simp [h, Defs.erase_get ds ℓ]

theorem Defs.erase_hasnt (ds : Defs s) (ℓ : Label) :
    ds.erase.hasnt ℓ ↔ ds.hasnt ℓ := by
  simp only [PDot.Source.Defs.hasnt, Defs.hasnt, Defs.erase_get]
  cases ds.get ℓ <;> simp

/-! ## 2. Renaming and `CoSub` substitution on terms -/

mutual

def Tm.rename : Tm s1 → Rename s1 s2 → Tm s2
  | .val v c, ρ => .val (v.rename ρ) (c.rename ρ.lift)
  | .app p cP q cQ, ρ => .app (p.rename ρ) (cP.rename ρ) (q.rename ρ) (cQ.rename ρ)
  | .appLam p S0 t0 cF q cQ, ρ =>
      .appLam (p.rename ρ) (S0.rename ρ) (t0.rename ρ.lift) (cF.rename ρ) (q.rename ρ) (cQ.rename ρ)
  | .lett t u, ρ => .lett (t.rename ρ) (u.rename ρ.lift)
  | .path p c, ρ => .path (p.rename ρ) (c.rename ρ)
  | .cast t c, ρ => .cast (t.rename ρ) (c.rename ρ)

def Val.rename : Val s1 → Rename s1 s2 → Val s2
  | .new T ds, ρ => .new (T.rename ρ.lift) (ds.rename ρ.lift)
  | .lam S t, ρ => .lam (S.rename ρ) (t.rename ρ.lift)

def Def.rename : Def s1 → Rename s1 s2 → Def s2
  | .typ A T, ρ => .typ A (T.rename ρ)
  | .trm a r, ρ => .trm a (r.rename ρ)

def Defs.rename : Defs s1 → Rename s1 s2 → Defs s2
  | .nil, _ => .nil
  | .cons ds d, ρ => .cons (ds.rename ρ) (d.rename ρ)

def Rhs.rename : Rhs s1 → Rename s1 s2 → Rhs s2
  | .defp p c, ρ => .defp (p.rename ρ) (c.rename ρ)
  | .deflam S t c, ρ => .deflam (S.rename ρ) (t.rename ρ.lift) (c.rename ρ)
  | .defnew T raw opened, ρ => .defnew (T.rename ρ.lift) (raw.rename ρ.lift) (opened.rename ρ)

end

def Tm.weaken (t : Tm s) : Tm (s,x) := t.rename Rename.succ
def Val.weaken (v : Val s) : Val (s,x) := v.rename Rename.succ
def Defs.weaken (ds : Defs s) : Defs (s,x) := ds.rename Rename.succ

mutual

def Tm.csubst : Tm s1 → CoSub s1 s2 → Tm s2
  | .val v c, S => .val (v.csubst S) (c.csubst S.lift)
  | .app p cP q cQ, S => .app (p.subst S.σ) (cP.csubst S) (q.subst S.σ) (cQ.csubst S)
  | .appLam p S0 t0 cF q cQ, S =>
      .appLam (p.subst S.σ) (S0.subst S.σ) (t0.csubst S.lift) (cF.csubst S) (q.subst S.σ) (cQ.csubst S)
  | .lett t u, S => .lett (t.csubst S) (u.csubst S.lift)
  | .path p c, S => .path (p.subst S.σ) (c.csubst S)
  | .cast t c, S => .cast (t.csubst S) (c.csubst S)

def Val.csubst : Val s1 → CoSub s1 s2 → Val s2
  | .new T ds, S => .new (T.subst S.σ.lift) (ds.csubst S.lift)
  | .lam S0 t, S => .lam (S0.subst S.σ) (t.csubst S.lift)

def Def.csubst : Def s1 → CoSub s1 s2 → Def s2
  | .typ A T, S => .typ A (T.subst S.σ)
  | .trm a r, S => .trm a (r.csubst S)

def Defs.csubst : Defs s1 → CoSub s1 s2 → Defs s2
  | .nil, _ => .nil
  | .cons ds d, S => .cons (ds.csubst S) (d.csubst S)

def Rhs.csubst : Rhs s1 → CoSub s1 s2 → Rhs s2
  | .defp p c, S => .defp (p.subst S.σ) (c.csubst S)
  | .deflam S0 t c, S => .deflam (S0.subst S.σ) (t.csubst S.lift) (c.csubst S)
  | .defnew T raw opened, S => .defnew (T.subst S.σ.lift) (raw.subst S.σ.lift) (opened.csubst S)

end

mutual

theorem Tm.erase_rename : ∀ (t : Tm s1) (ρ : Rename s1 s2), (t.rename ρ).erase = t.erase.rename ρ
  | .val v _, ρ => by simp only [Tm.rename, Tm.erase, PDot.Source.Tm.rename, Val.erase_rename v ρ]
  | .app _ _ _ _, _ => rfl
  | .appLam _ _ _ _ _ _, _ => rfl
  | .lett t u, ρ => by
      simp only [Tm.rename, Tm.erase, PDot.Source.Tm.rename, Tm.erase_rename t ρ, Tm.erase_rename u ρ.lift]
  | .path _ _, _ => rfl
  | .cast t _, ρ => Tm.erase_rename t ρ

theorem Val.erase_rename : ∀ (v : Val s1) (ρ : Rename s1 s2), (v.rename ρ).erase = v.erase.rename ρ
  | .new T ds, ρ => by
      simp only [Val.rename, Val.erase, PDot.Source.Val.rename, Ty.eraseToPDot_rename T ρ.lift, Defs.erase_rename ds ρ.lift]
  | .lam S t, ρ => by
      simp only [Val.rename, Val.erase, PDot.Source.Val.rename, Ty.eraseToPDot_rename S ρ, Tm.erase_rename t ρ.lift]

theorem Def.erase_rename : ∀ (d : Def s1) (ρ : Rename s1 s2), (d.rename ρ).erase = d.erase.rename ρ
  | .typ _ T, ρ => by simp only [Def.rename, Def.erase, PDot.Source.Def.rename, Ty.eraseToPDot_rename T ρ]
  | .trm _ r, ρ => by simp only [Def.rename, Def.erase, PDot.Source.Def.rename, Rhs.erase_rename r ρ]

theorem Defs.erase_rename : ∀ (ds : Defs s1) (ρ : Rename s1 s2), (ds.rename ρ).erase = ds.erase.rename ρ
  | .nil, _ => rfl
  | .cons ds d, ρ => by
      simp only [Defs.rename, Defs.erase, PDot.Source.Defs.rename, Defs.erase_rename ds ρ, Def.erase_rename d ρ]

theorem Rhs.erase_rename : ∀ (r : Rhs s1) (ρ : Rename s1 s2), (r.rename ρ).erase = r.erase.rename ρ
  | .defp _ _, _ => rfl
  | .deflam S t _, ρ => by
      simp only [Rhs.rename, Rhs.erase, PDot.Source.Rhs.rename, PDot.Source.Val.rename,
        Ty.eraseToPDot_rename S ρ, Tm.erase_rename t ρ.lift]
  | .defnew T _ _, ρ => by
      simp only [Rhs.rename, Rhs.erase, PDot.Source.Rhs.rename, PDot.Source.Val.rename, Ty.eraseToPDot_rename T ρ.lift]

end

mutual

theorem Tm.erase_csubst : ∀ (t : Tm s1) (S : CoSub s1 s2), (t.csubst S).erase = t.erase.subst S.σ
  | .val v _, S => by simp only [Tm.csubst, Tm.erase, PDot.Source.Tm.subst, Val.erase_csubst v S]
  | .app _ _ _ _, _ => rfl
  | .appLam _ _ _ _ _ _, _ => rfl
  | .lett t u, S => by
      simp only [Tm.csubst, Tm.erase, PDot.Source.Tm.subst, Tm.erase_csubst t S, Tm.erase_csubst u S.lift]; rfl
  | .path _ _, _ => rfl
  | .cast t _, S => Tm.erase_csubst t S

theorem Val.erase_csubst : ∀ (v : Val s1) (S : CoSub s1 s2), (v.csubst S).erase = v.erase.subst S.σ
  | .new T ds, S => by
      simp only [Val.csubst, Val.erase, PDot.Source.Val.subst, Ty.eraseToPDot_subst T S.σ.lift, Defs.erase_csubst ds S.lift]; rfl
  | .lam S0 t, S => by
      simp only [Val.csubst, Val.erase, PDot.Source.Val.subst, Ty.eraseToPDot_subst S0 S.σ, Tm.erase_csubst t S.lift]; rfl

theorem Def.erase_csubst : ∀ (d : Def s1) (S : CoSub s1 s2), (d.csubst S).erase = d.erase.subst S.σ
  | .typ _ T, S => by simp only [Def.csubst, Def.erase, PDot.Source.Def.subst, Ty.eraseToPDot_subst T S.σ]
  | .trm _ r, S => by simp only [Def.csubst, Def.erase, PDot.Source.Def.subst, Rhs.erase_csubst r S]

theorem Defs.erase_csubst : ∀ (ds : Defs s1) (S : CoSub s1 s2), (ds.csubst S).erase = ds.erase.subst S.σ
  | .nil, _ => rfl
  | .cons ds d, S => by
      simp only [Defs.csubst, Defs.erase, PDot.Source.Defs.subst, Defs.erase_csubst ds S, Def.erase_csubst d S]

theorem Rhs.erase_csubst : ∀ (r : Rhs s1) (S : CoSub s1 s2), (r.csubst S).erase = r.erase.subst S.σ
  | .defp _ _, _ => rfl
  | .deflam S0 t _, S => by
      simp only [Rhs.csubst, Rhs.erase, PDot.Source.Rhs.subst, PDot.Source.Val.subst,
        Ty.eraseToPDot_subst S0 S.σ, Tm.erase_csubst t S.lift]; rfl
  | .defnew T _ _, S => by
      simp only [Rhs.csubst, Rhs.erase, PDot.Source.Rhs.subst, PDot.Source.Val.subst, Ty.eraseToPDot_subst T S.σ.lift]

end

theorem Def.label_rename : ∀ (d : Def s1) (ρ : Rename s1 s2), (d.rename ρ).label = d.label
  | .typ _ _, _ => rfl
  | .trm _ _, _ => rfl

theorem Def.label_csubst : ∀ (d : Def s1) (S : CoSub s1 s2), (d.csubst S).label = d.label
  | .typ _ _, _ => rfl
  | .trm _ _, _ => rfl

theorem Defs.get_rename : ∀ (ds : Defs s1) (ρ : Rename s1 s2) (ℓ : Label),
    (ds.rename ρ).get ℓ = (ds.get ℓ).map (·.rename ρ)
  | .nil, _, _ => rfl
  | .cons ds d, ρ, ℓ => by
      simp only [Defs.rename, Defs.get, Def.label_rename]
      by_cases h : d.label = ℓ
      · simp [h]
      · simp [h, Defs.get_rename ds ρ ℓ]

theorem Defs.get_csubst : ∀ (ds : Defs s1) (S : CoSub s1 s2) (ℓ : Label),
    (ds.csubst S).get ℓ = (ds.get ℓ).map (·.csubst S)
  | .nil, _, _ => rfl
  | .cons ds d, S, ℓ => by
      simp only [Defs.csubst, Defs.get, Def.label_csubst]
      by_cases h : d.label = ℓ
      · simp [h]
      · simp [h, Defs.get_csubst ds S ℓ]

theorem Defs.hasnt_rename {ds : Defs s1} {ρ : Rename s1 s2} {ℓ : Label}
    (h : ds.hasnt ℓ) : (ds.rename ρ).hasnt ℓ := by
  simp only [Defs.hasnt] at h ⊢; rw [Defs.get_rename, h]; rfl

theorem Defs.hasnt_csubst {ds : Defs s1} {S : CoSub s1 s2} {ℓ : Label}
    (h : ds.hasnt ℓ) : (ds.csubst S).hasnt ℓ := by
  simp only [Defs.hasnt] at h ⊢; rw [Defs.get_csubst, h]; rfl

/-! ## 3. Additional `CoSub` helpers (`liftBare`, `narrow`) -/

theorem CoSub.Ok.liftBare {Γ1 : Ctx s1} {Γ2 : Ctx s2} {S : CoSub s1 s2}
    (hok : CoSub.Ok Γ1 Γ2 S) (U : Ty s1) :
    CoSub.Ok (Γ1.cons U true) (Γ2.cons (U.subst S.σ) true) S.lift := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · cases x with
    | here =>
        change CoTy false (Γ2.cons (U.subst S.σ) true) CoEnv.empty (some (.var .here)) (.var .here)
          (.path (.var .here)) (U.weaken.subst S.σ.lift)
        rw [Ty.weaken_subst]; exact .var
    | there y =>
        have h := (hok.1 y).weaken (U.subst S.σ) true
        rw [CoEnv.empty_weaken_eq] at h
        change CoTy false (Γ2.cons (U.subst S.σ) true) CoEnv.empty (some (S.σ.var y).weaken) (S.co y).weaken
          (.path (S.σ.var y).weaken) ((Γ1.lookup y).weaken.subst S.σ.lift)
        rw [Ty.weaken_subst]; exact h
  · cases x with
    | here =>
        refine ⟨.here, rfl, rfl, rfl, ?_⟩
        change (U.subst S.σ).weaken = U.weaken.subst S.σ.lift
        rw [Ty.weaken_subst]
    | there y =>
        obtain ⟨z, hz, hco, hb, hl⟩ := hok.2 y hx
        refine ⟨.there z, ?_, ?_, hb, ?_⟩
        · change (S.σ.var y).weaken = .var (.there z); rw [hz]; rfl
        · change (S.co y).weaken = .var (.there z); rw [hco]; rfl
        · change (Γ2.lookup z).weaken = (Γ1.lookup y).weaken.subst S.σ.lift
          rw [hl, Ty.weaken_subst]

def CoSub.narrow (c : Co (s,x) 0) : CoSub (s,x) (s,x) where
  σ := PathSubst.ofRename Rename.id
  co
    | .here => c
    | .there y => .var (.there y)

theorem CoSub.Ok.narrow {Γ : Ctx s} {P T : Ty s} {c : Co (s,x) 0}
    (hc : CoTy false (Γ.cons P true) CoEnv.empty (some (.var .here)) c (.path (.var .here)) T.weaken) :
    CoSub.Ok (Γ.cons T false) (Γ.cons P true) (CoSub.narrow c) := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · cases x with
    | here =>
        change CoTy false (Γ.cons P true) CoEnv.empty (some (.var .here)) c (.path (.var .here))
          (T.weaken.subst (PathSubst.ofRename Rename.id))
        rw [Ty.subst_ofRename, Ty.rename_id]; exact hc
    | there y =>
        change CoTy false (Γ.cons P true) CoEnv.empty (some (.var (.there y))) (.var (.there y))
          (.path (.var (.there y))) ((Γ.lookup y).weaken.subst (PathSubst.ofRename Rename.id))
        rw [Ty.subst_ofRename, Ty.rename_id]; exact .var
  · cases x with
    | here => cases hx
    | there y =>
        refine ⟨.there y, rfl, rfl, hx, ?_⟩
        change (Γ.lookup y).weaken = (Γ.lookup y).weaken.subst (PathSubst.ofRename Rename.id)
        rw [Ty.subst_ofRename, Ty.rename_id]

/-! ## 4. Typing of annotated terms, values, and definitions -/

mutual

inductive TypedTm : {s : Sig} → Ctx s → Tm s → Ty s → Prop where
  | val : TypedVal Γ v P →
      CoTy false (Γ.cons P true) CoEnv.empty (some (.var .here)) c (.path (.var .here)) T.weaken →
      TypedTm Γ (.val v c) T
  | app : CoTy false Γ CoEnv.empty (some p) cP (.path p) (.all S T) →
      CoTy false Γ CoEnv.empty (some q) cQ (.path q) S →
      TypedTm Γ (.app p cP q cQ) (T.substPath q)
  | lett : TypedTm Γ t T →
      TypedTm (Γ.cons T false) u U.weaken →
      TypedTm Γ (.lett t u) U
  | path : CoTy false Γ CoEnv.empty (some p) c (.path p) T →
      TypedTm Γ (.path p c) T
  | cast : TypedTm Γ t S →
      CoTy false Γ CoEnv.empty none c (.ty S) T →
      TypedTm Γ (.cast t c) T

inductive TypedVal : {s : Sig} → Ctx s → Val s → Ty s → Prop where
  | new : TypedDefs (Γ.cons (.mu T) true) (.var .here) ds T →
      TypedVal Γ (.new T ds) (.mu T)
  | lam : TypedTm (Γ.cons S false) t U →
      TypedVal Γ (.lam S t) (.all S U)

inductive TypedDef : {s : Sig} → Ctx s → Path s → Def s → Dec s → Prop where
  | typ : TypedDef Γ r (.typ A T) (.typ A T T)
  | all : TypedTm (Γ.cons S false) t T0 →
      CoTy false Γ CoEnv.empty none c (.ty (.all S T0)) (.all U V) →
      TypedDef Γ r (.trm b (.deflam S t c)) (.trm b (.all U V))
  | new : (Ty.mu T).tight = true →
      opened.erase = raw.substPath (r.sel b) →
      TypedDefs Γ (r.sel b) opened (T.substPath (r.sel b)) →
      TypedDef Γ r (.trm b (.defnew T raw opened)) (.trm b (.mu T))
  | path : CoTy false Γ CoEnv.empty (some q) cQ (.path q) T →
      TypedDef Γ r (.trm b (.defp q cQ)) (.trm b (.sngl q))

inductive TypedDefs : {s : Sig} → Ctx s → Path s → Defs s → Ty s → Prop where
  | one : TypedDef Γ r d D → TypedDefs Γ r (.cons .nil d) (.rcd D)
  | cons : TypedDefs Γ r ds T → TypedDef Γ r d D → ds.hasnt d.label →
      TypedDefs Γ r (.cons ds d) (.and T (.rcd D))

end

theorem TypedDef.label_eq {Γ : Ctx s} {r : Path s} {d : Def s} {D : Dec s}
    (h : TypedDef Γ r d D) : labels (.rcd D) = [d.label] := by
  cases h <;> rfl

theorem TypedDefs.labels_get_iff {Γ : Ctx s} {r : Path s} {ds : Defs s} {T : Ty s} :
    TypedDefs Γ r ds T → ∀ ℓ, ℓ ∈ labels T ↔ ds.get ℓ ≠ none
  | .one (d := d) hd => fun ℓ => by
      rw [hd.label_eq]
      simp only [List.mem_singleton, Defs.get]
      by_cases hℓ : d.label = ℓ
      · simp [hℓ]
      · simp [hℓ, Ne.symm hℓ]
  | .cons (d := d) hds hd _ => fun ℓ => by
      simp only [labels, List.mem_append, hd.label_eq, List.mem_singleton, Defs.get,
        hds.labels_get_iff ℓ]
      by_cases hℓ : d.label = ℓ
      · simp [hℓ]
      · simp [hℓ, Ne.symm hℓ]

mutual

theorem ValShape.of_tight_subst : ∀ {s1 s2 : Sig} (T : Ty s1) (σ : PathSubst s1 s2),
    T.tight = true → ValShape (T.subst σ) → ValShape T
  | _, _, .mu T, σ, ht, hv => by
      cases hv with | mu hr => exact .mu (Record.of_tight_subst T σ.lift ht hr)
  | _, _, .all _ _, _, _, _ => .all
  | _, _, .top, _, _, hv | _, _, .bot, _, _, hv | _, _, .rcd _, _, _, hv
  | _, _, .and _ _, _, _, hv | _, _, .or _ _, _, _, hv | _, _, .sel _ _, _, _, hv
  | _, _, .sngl _, _, _, hv => by cases hv

theorem Record.of_tight_subst : ∀ {s1 s2 : Sig} (T : Ty s1) (σ : PathSubst s1 s2),
    T.tight = true → Record (T.subst σ) → Record T
  | _, _, .rcd (.typ A S U), _, ht, _ => by
      simp only [Ty.tight, Dec.tight, decide_eq_true_eq] at ht
      subst ht; exact .typ
  | _, _, .rcd (.trm a T), σ, ht, hrec => by
      generalize hR : (Ty.rcd (.trm a T)).subst σ = R at hrec
      cases hrec with
      | fldVal hv =>
          simp only [Ty.subst, Dec.subst, Ty.rcd.injEq, Dec.trm.injEq] at hR
          rcases hR with ⟨_, hT⟩
          rw [← hT] at hv
          exact .fldVal (ValShape.of_tight_subst T σ ht hv)
      | fldSngl =>
          simp only [Ty.subst, Dec.subst, Ty.rcd.injEq, Dec.trm.injEq] at hR
          cases T with
          | sngl _ => exact .fldSngl
          | _ => simp [Ty.subst] at hR
      | typ | and _ _ _ => simp [Ty.subst, Dec.subst] at hR
  | _, _, .and T1 T2, σ, ht, hrec => by
      simp only [Ty.tight, Bool.and_eq_true] at ht
      cases hrec with
      | and h1 h2 hdis =>
          refine .and (Record.of_tight_subst T1 σ ht.1 h1)
            (Record.of_tight_subst T2 σ ht.2 h2) ?_
          intro ℓ m1 m2
          exact hdis ℓ (by simp only [labels_subst]; exact m1)
            (by simp only [labels_subst]; exact m2)
  | _, _, .top, _, _, hrec | _, _, .bot, _, _, hrec | _, _, .or _ _, _, _, hrec
  | _, _, .sel _ _, _, _, hrec | _, _, .mu _, _, _, hrec | _, _, .all _ _, _, _, hrec
  | _, _, .sngl _, _, _, hrec => by cases hrec

end

theorem Ty.record_of_tight_substPath (T : Ty (s,x)) (p : Path s)
    (ht : T.tight = true) (hrec : Record (T.substPath p)) : Record T :=
  Record.of_tight_subst T (PathSubst.one p) ht hrec

mutual

theorem TypedDef.record {Γ : Ctx s} {r : Path s} {d : Def s} {D : Dec s} :
    TypedDef Γ r d D → Record (.rcd D)
  | .typ => .typ
  | .all _ _ => .fldVal .all
  | .new htight _ hop => .fldVal (.mu (Ty.record_of_tight_substPath _ _ htight hop.record))
  | .path _ => .fldSngl

theorem TypedDefs.record {Γ : Ctx s} {r : Path s} {ds : Defs s} {T : Ty s} :
    TypedDefs Γ r ds T → Record T
  | .one hd => hd.record
  | .cons hds hd hnt => by
      refine .and hds.record hd.record ?_
      intro ℓ h1 h2
      rw [hd.label_eq, List.mem_singleton] at h2
      subst h2
      exact ((hds.labels_get_iff _).mp h1) hnt

end

theorem TypedDefs.field_shapes {Γ : Ctx s} {r : Path s} {ds : Defs s} {T : Ty s} :
    TypedDefs Γ r ds T →
    ∀ a F, fieldMember T a = some F →
      (∃ T1, F = .mu T1) ∨ (∃ S T1, F = .all S T1) ∨ (∃ q, F = .sngl q)
  | .one hd => fun a F hf => by
      cases hd with
      | typ => simp [fieldMember] at hf
      | all =>
          simp only [fieldMember] at hf
          split at hf
          · cases hf; exact .inr (.inl ⟨_, _, rfl⟩)
          · cases hf
      | new =>
          simp only [fieldMember] at hf
          split at hf
          · cases hf; exact .inl ⟨_, rfl⟩
          · cases hf
      | path =>
          simp only [fieldMember] at hf
          split at hf
          · cases hf; exact .inr (.inr ⟨_, rfl⟩)
          · cases hf
  | .cons hds hd _ => fun a F hf => by
      simp only [fieldMember] at hf
      cases h2 : fieldMember (.rcd _) a with
      | some F2 =>
          rw [h2] at hf; cases hf
          cases hd with
          | typ => simp [fieldMember] at h2
          | all =>
              simp only [fieldMember] at h2
              split at h2
              · cases h2; exact .inr (.inl ⟨_, _, rfl⟩)
              · cases h2
          | new =>
              simp only [fieldMember] at h2
              split at h2
              · cases h2; exact .inl ⟨_, rfl⟩
              · cases h2
          | path =>
              simp only [fieldMember] at h2
              split at h2
              · cases h2; exact .inr (.inr ⟨_, rfl⟩)
              · cases h2
      | none => rw [h2] at hf; exact hds.field_shapes a F hf

theorem TypedDefs.get_of_fieldMember {Γ : Ctx s} {r : Path s} {ds : Defs s} {T : Ty s} :
    TypedDefs Γ r ds T →
    ∀ {a : Label} {F : Ty s}, fieldMember T a = some F →
      ∃ d, ds.get a = some d ∧ TypedDef Γ r d (.trm a F)
  | .one hd, a, F, hf => by
      cases hd with
      | typ => simp [fieldMember] at hf
      | all ht hc =>
          simp only [fieldMember] at hf
          split at hf
          · next hab => subst hab; cases hf; exact ⟨_, if_pos rfl, .all ht hc⟩
          · cases hf
      | new htight her hop =>
          simp only [fieldMember] at hf
          split at hf
          · next hab => subst hab; cases hf; exact ⟨_, if_pos rfl, .new htight her hop⟩
          · cases hf
      | path hQ =>
          simp only [fieldMember] at hf
          split at hf
          · next hab => subst hab; cases hf; exact ⟨_, if_pos rfl, .path hQ⟩
          · cases hf
  | .cons (d := d) (D := D) hds hd hnt, a, F, hf => by
      simp only [fieldMember] at hf
      cases h2 : fieldMember (.rcd D) a with
      | some F2 =>
          rw [h2] at hf; cases hf
          cases hd with
          | typ => simp [fieldMember] at h2
          | all ht hc =>
              simp only [fieldMember] at h2
              split at h2
              · next hab => subst hab; cases h2; exact ⟨_, if_pos rfl, .all ht hc⟩
              · cases h2
          | new htight her hop =>
              simp only [fieldMember] at h2
              split at h2
              · next hab => subst hab; cases h2; exact ⟨_, if_pos rfl, .new htight her hop⟩
              · cases h2
          | path hQ =>
              simp only [fieldMember] at h2
              split at h2
              · next hab => subst hab; cases h2; exact ⟨_, if_pos rfl, .path hQ⟩
              · cases h2
      | none =>
          rw [h2] at hf
          obtain ⟨d0, hg0, hd0⟩ := hds.get_of_fieldMember hf
          have hne : d.label ≠ a := by
            intro heq; subst heq
            simp only [Defs.hasnt] at hnt
            rw [hnt] at hg0; cases hg0
          exact ⟨d0, by simp only [Defs.get, if_neg hne, hg0], hd0⟩

theorem TypedDefs.fieldMember_of_get {Γ : Ctx s} {r : Path s} {ds : Defs s} {T : Ty s} :
    TypedDefs Γ r ds T →
    ∀ {a : Label} {rh : Rhs s}, ds.get a = some (.trm a rh) →
      ∃ F, fieldMember T a = some F ∧ TypedDef Γ r (.trm a rh) (.trm a F)
  | .one (d := d) hd, a, rh, hg => by
      simp only [Defs.get] at hg
      by_cases hlab : d.label = a
      · rw [if_pos hlab] at hg; cases hg
        cases hd with
        | all ht hc => exact ⟨_, by simp [fieldMember], .all ht hc⟩
        | new htight her hop => exact ⟨_, by simp [fieldMember], .new htight her hop⟩
        | path hQ => exact ⟨_, by simp [fieldMember], .path hQ⟩
      · rw [if_neg hlab] at hg; cases hg
  | .cons (d := d) (D := D) hds hd _, a, rh, hg => by
      simp only [Defs.get] at hg
      by_cases hlab : d.label = a
      · rw [if_pos hlab] at hg; cases hg
        cases hd with
        | all ht hc => exact ⟨_, by simp [fieldMember], .all ht hc⟩
        | new htight her hop => exact ⟨_, by simp [fieldMember], .new htight her hop⟩
        | path hQ => exact ⟨_, by simp [fieldMember], .path hQ⟩
      · rw [if_neg hlab] at hg
        obtain ⟨F, hf, hd0⟩ := hds.fieldMember_of_get hg
        have hnone : fieldMember (.rcd D) a = none := by
          cases hd with
          | typ => rfl
          | all | new | path =>
              simp only [Def.label] at hlab
              simp [fieldMember, Ne.symm hlab]
        exact ⟨F, by simp [fieldMember, hnone, hf], hd0⟩

/-! ## 5. Renaming and `CoSub` substitution theorems for `Typed*` -/

theorem Ctx.cons_lookup_rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hρ : ∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ) (S : Ty s1) (b : Bool) :
    ∀ x, (Γ2.cons (S.rename ρ) b).lookup (ρ.lift.var x) = ((Γ1.cons S b).lookup x).rename ρ.lift := by
  intro x; cases x with
  | here => exact (Ty.weaken_rename S ρ).symm
  | there y => show (Γ2.lookup (ρ.var y)).weaken = (Γ1.lookup y).weaken.rename ρ.lift; rw [hρ y, Ty.weaken_rename]

theorem Ctx.cons_bare_rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hb : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true) (S : Ty s1) (b : Bool) :
    ∀ x, (Γ1.cons S b).bare x = true → (Γ2.cons (S.rename ρ) b).bare (ρ.lift.var x) = true := by
  intro x hx; cases x with | here => exact hx | there y => exact hb y hx

private theorem ctx_of_rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hρ : ∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    (hb : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true) :
    ∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ ∧
         (Γ1.bare x = true → Γ2.bare (ρ.var x) = true) :=
  fun x => ⟨hρ x, hb x⟩

mutual

theorem TypedTm.rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hρ : ∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    (hb : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true)
    {t : Tm s1} {T : Ty s1} :
    TypedTm Γ1 t T → TypedTm Γ2 (t.rename ρ) (T.rename ρ)
  | .val hv hc => by
      have hc' := hc.rename (ctx_of_rename (Ctx.cons_lookup_rename hρ _ true) (Ctx.cons_bare_rename hb _ true))
      rw [CoEnv.empty_rename_eq, Ty.weaken_rename] at hc'
      exact .val (hv.rename hρ hb) hc'
  | .app (q := q) (T := T) hP hQ => by
      have hP' := hP.rename (ctx_of_rename hρ hb); rw [CoEnv.empty_rename_eq] at hP'
      have hQ' := hQ.rename (ctx_of_rename hρ hb); rw [CoEnv.empty_rename_eq] at hQ'
      show TypedTm Γ2 (.app _ _ _ _) ((T.substPath q).rename ρ)
      rw [Ty.substPath_rename]
      exact .app hP' hQ'
  | .lett ht hu => by
      have hu' := hu.rename (Ctx.cons_lookup_rename hρ _ false) (Ctx.cons_bare_rename hb _ false)
      rw [Ty.weaken_rename] at hu'
      exact .lett (ht.rename hρ hb) hu'
  | .path hP => by
      have hP' := hP.rename (ctx_of_rename hρ hb); rw [CoEnv.empty_rename_eq] at hP'
      exact .path hP'
  | .cast ht hc => by
      have hc' := hc.rename (ctx_of_rename hρ hb); rw [CoEnv.empty_rename_eq] at hc'
      exact .cast (ht.rename hρ hb) hc'

theorem TypedVal.rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hρ : ∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    (hb : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true)
    {v : Val s1} {T : Ty s1} :
    TypedVal Γ1 v T → TypedVal Γ2 (v.rename ρ) (T.rename ρ)
  | .new hds => .new (hds.rename (Ctx.cons_lookup_rename hρ _ true) (Ctx.cons_bare_rename hb _ true))
  | .lam ht => .lam (ht.rename (Ctx.cons_lookup_rename hρ _ false) (Ctx.cons_bare_rename hb _ false))

theorem TypedDef.rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hρ : ∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    (hb : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true)
    {r : Path s1} {d : Def s1} {D : Dec s1} :
    TypedDef Γ1 r d D → TypedDef Γ2 (r.rename ρ) (d.rename ρ) (D.rename ρ)
  | .typ => .typ
  | .all ht hc => by
      have hc' := hc.rename (ctx_of_rename hρ hb); rw [CoEnv.empty_rename_eq] at hc'
      exact .all (ht.rename (Ctx.cons_lookup_rename hρ _ false) (Ctx.cons_bare_rename hb _ false)) hc'
  | .new htight her hds => by
      refine .new ?_ ?_ ?_
      · rw [← Ty.subst_ofRename]; exact Ty.tight_subst _ _ htight
      · rw [Defs.erase_rename, her, ← PDot.Source.Defs.subst_ofRename, PDot.Source.Defs.substPath_subst,
          PathSubst.lift_ofRename, PDot.Source.Defs.subst_ofRename, Path.subst_ofRename]; rfl
      · have hds' := hds.rename hρ hb
        rw [Ty.substPath_rename] at hds'; exact hds'
  | .path hQ => by
      have hQ' := hQ.rename (ctx_of_rename hρ hb); rw [CoEnv.empty_rename_eq] at hQ'
      exact .path hQ'

theorem TypedDefs.rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hρ : ∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    (hb : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true)
    {r : Path s1} {ds : Defs s1} {T : Ty s1} :
    TypedDefs Γ1 r ds T → TypedDefs Γ2 (r.rename ρ) (ds.rename ρ) (T.rename ρ)
  | .one hd => .one (hd.rename hρ hb)
  | .cons hds hd hnt => .cons (hds.rename hρ hb) (hd.rename hρ hb)
      (by rw [Def.label_rename]; exact Defs.hasnt_rename hnt)

end

mutual

theorem TypedTm.csubst {Γ1 : Ctx s1} {Γ2 : Ctx s2} {S : CoSub s1 s2}
    (hok : CoSub.Ok Γ1 Γ2 S) {t : Tm s1} {T : Ty s1} :
    TypedTm Γ1 t T → TypedTm Γ2 (t.csubst S) (T.subst S.σ)
  | .val (P := P) (c := c) hv hc => by
      have hc' := hc.csubst (hok.liftBare P)
      rw [CoEnv.empty_psubst_eq] at hc'
      refine .val (hv.csubst hok) ?_
      change CoTy false (Γ2.cons (P.subst S.σ) true) CoEnv.empty (some (.var .here))
        (c.csubst S.lift) (.path (.var .here)) (T.subst S.σ).weaken
      rw [← Ty.weaken_subst]
      exact hc'
  | .app (q := q) (T := T) hP hQ => by
      have hP' := hP.csubst hok; rw [CoEnv.empty_psubst_eq] at hP'
      have hQ' := hQ.csubst hok; rw [CoEnv.empty_psubst_eq] at hQ'
      show TypedTm Γ2 (.app _ _ _ _) ((T.substPath q).subst S.σ)
      rw [Ty.substPath_subst]
      exact .app hP' hQ'
  | .lett ht hu => by
      have hu' := hu.csubst (hok.lift _)
      simp only [CoSub.lift, Ty.weaken_subst] at hu'
      exact .lett (ht.csubst hok) hu'
  | .path hP => by
      have hP' := hP.csubst hok; rw [CoEnv.empty_psubst_eq] at hP'
      exact .path hP'
  | .cast ht hc => by
      have hc' := hc.csubst hok; rw [CoEnv.empty_psubst_eq] at hc'
      exact .cast (ht.csubst hok) hc'

theorem TypedVal.csubst {Γ1 : Ctx s1} {Γ2 : Ctx s2} {S : CoSub s1 s2}
    (hok : CoSub.Ok Γ1 Γ2 S) {v : Val s1} {T : Ty s1} :
    TypedVal Γ1 v T → TypedVal Γ2 (v.csubst S) (T.subst S.σ)
  | .new hds => .new (hds.csubst (hok.liftBare _))
  | .lam ht => .lam (ht.csubst (hok.lift _))

theorem TypedDef.csubst {Γ1 : Ctx s1} {Γ2 : Ctx s2} {S : CoSub s1 s2}
    (hok : CoSub.Ok Γ1 Γ2 S) {r : Path s1} {d : Def s1} {D : Dec s1} :
    TypedDef Γ1 r d D → TypedDef Γ2 (r.subst S.σ) (d.csubst S) (D.subst S.σ)
  | .typ => .typ
  | .all ht hc => by
      have hc' := hc.csubst hok; rw [CoEnv.empty_psubst_eq] at hc'
      exact .all (ht.csubst (hok.lift _)) hc'
  | .new htight her hds => by
      refine .new (Ty.tight_subst _ _ htight) ?_ ?_
      · rw [Defs.erase_csubst, her, PDot.Source.Defs.substPath_subst]; rfl
      · have hds' := hds.csubst hok
        rw [Ty.substPath_subst] at hds'; exact hds'
  | .path hQ => by
      have hQ' := hQ.csubst hok; rw [CoEnv.empty_psubst_eq] at hQ'
      exact .path hQ'

theorem TypedDefs.csubst {Γ1 : Ctx s1} {Γ2 : Ctx s2} {S : CoSub s1 s2}
    (hok : CoSub.Ok Γ1 Γ2 S) {r : Path s1} {ds : Defs s1} {T : Ty s1} :
    TypedDefs Γ1 r ds T → TypedDefs Γ2 (r.subst S.σ) (ds.csubst S) (T.subst S.σ)
  | .one hd => .one (hd.csubst hok)
  | .cons hds hd hnt => .cons (hds.csubst hok) (hd.csubst hok)
      (by rw [Def.label_csubst]; exact Defs.hasnt_csubst hnt)

end

theorem TypedTm.inst {Γ : Ctx s} {S : Ty s} {U : Ty (s,x)} {u : Tm (s,x)}
    {q : Path s} {cQ : Co s 0}
    (hu : TypedTm (Γ.cons S false) u U)
    (hQ : CoTy false Γ CoEnv.empty (some q) cQ (.path q) S) :
    TypedTm Γ (u.csubst (CoSub.one q cQ)) (U.substPath q) :=
  hu.csubst (CoSub.Ok.one hQ)

theorem TypedTm.narrow {Γ : Ctx s} {P T : Ty s} {U : Ty (s,x)} {u : Tm (s,x)} {c : Co (s,x) 0}
    (hu : TypedTm (Γ.cons T false) u U)
    (hc : CoTy false (Γ.cons P true) CoEnv.empty (some (.var .here)) c (.path (.var .here)) T.weaken) :
    TypedTm (Γ.cons P true) (u.csubst (CoSub.narrow c)) U := by
  have h := hu.csubst (CoSub.Ok.narrow hc)
  simp only [CoSub.narrow, Ty.subst_ofRename, Ty.rename_id] at h
  exact h

/-! ## 6. Store, `StoreTy`, `NodeAt`, and `LStep` ↔ `AliasStep` -/

inductive AStore : Sig → Type where
  | nil : AStore []
  | cons : AStore s → Val s → AStore (s,x)

def AStore.erase : AStore s → PDot.Source.Store s
  | .nil => .nil
  | .cons σ v => .cons σ.erase v.erase

def AStore.get : AStore s → BVar s .var → Val s
  | .cons _ v, .here => v.weaken
  | .cons σ _, .there y => (σ.get y).weaken

theorem AStore.erase_get : ∀ (σ : AStore s) (x : BVar s .var),
    σ.erase.get x = (σ.get x).erase
  | .cons _ v, .here => by
      simp only [AStore.erase, AStore.get, PDot.Source.Store.get,
        PDot.Source.Val.weaken, Val.weaken, Val.erase_rename]
  | .cons σ _, .there y => by
      simp only [AStore.erase, AStore.get, PDot.Source.Store.get,
        PDot.Source.Val.weaken, Val.weaken, Val.erase_rename, AStore.erase_get σ y]

inductive StoreTy : {s : Sig} → AStore s → Ctx s → Prop where
  | nil : StoreTy .nil Ctx.nil
  | cons : StoreTy σ Γ → TypedVal Γ v P → StoreTy (.cons σ v) (Γ.cons P true)

theorem StoreTy.allBare {σ : AStore s} {Γ : Ctx s} (h : StoreTy σ Γ) :
    ∀ x, Γ.bare x = true := by
  induction h with
  | nil => intro x; nomatch x
  | cons _ _ ih =>
      intro x; cases x with
      | here => rfl
      | there y => exact ih y

theorem StoreTy.lookup {σ : AStore s} {Γ : Ctx s} (h : StoreTy σ Γ) :
    ∀ x, TypedVal Γ (σ.get x) (Γ.lookup x) := by
  induction h with
  | nil => intro x; nomatch x
  | cons _ hv ih =>
      intro x; cases x with
      | here => exact hv.rename (fun _ => rfl) (fun _ hx => hx)
      | there y => exact (ih y).rename (fun _ => rfl) (fun _ hx => hx)

theorem StoreTy.var_nodeTy {σ : AStore s} {Γ : Ctx s} (h : StoreTy σ Γ) (x : BVar s .var) :
    Γ.nodeTy (.var x) = some (Γ.lookup x) := by
  have hbx := h.allBare x
  have hv := h.lookup x
  generalize hv_eq : σ.get x = v at hv
  generalize hlu_eq : Γ.lookup x = T at hv
  cases hv <;> simp only [Ctx.nodeTy, hbx, ↓reduceIte, hlu_eq]

private def Rename.inst (x : BVar s .var) : Rename (s,x) s where
  var
    | .here => x
    | .there y => y

private theorem PathSubst.ofRename_inst (x : BVar s .var) :
    PathSubst.ofRename (Rename.inst x) = PathSubst.one (.var x) := by
  apply PathSubst.funext'; intro y; cases y <;> rfl

theorem Defs.get_subst_source : ∀ (ds : PDot.Source.Defs s1) (σ : PathSubst s1 s2) (ℓ : Label),
    (ds.subst σ).get ℓ = (ds.get ℓ).map (·.subst σ)
  | .nil, _, _ => rfl
  | .cons ds d, σ, ℓ => by
      have hlab : (d.subst σ).label = d.label := by cases d <;> rfl
      simp only [PDot.Source.Defs.subst, PDot.Source.Defs.get, hlab]
      by_cases h : d.label = ℓ
      · simp [h]
      · simp [h, Defs.get_subst_source ds σ ℓ]

inductive NodeAt (σ : AStore s) (Γ : Ctx s) (r : Path s) : Ty s → Prop where
  | new {T : Ty (s,x)} {raw : PDot.Source.Defs (s,x)} {opened : Defs s} :
      PDot.Source.LStep σ.erase (.defp r) (.defv (.new T.eraseToPDot raw)) →
      opened.erase = raw.substPath r →
      TypedDefs Γ r opened (T.substPath r) →
      Record T →
      NodeAt σ Γ r (.mu T)
  | lam {S0 : Ty s} {t : Tm (s,x)} {T0 : Ty (s,x)} {U0 : Ty s} {V0 : Ty (s,x)} {c : Co s 0} :
      PDot.Source.LStep σ.erase (.defp r) (.defv (.lam S0.eraseToPDot t.erase)) →
      TypedTm (Γ.cons S0 false) t T0 →
      CoTy false Γ CoEnv.empty none c (.ty (.all S0 T0)) (.all U0 V0) →
      NodeAt σ Γ r (.all U0 V0)

theorem StoreTy.nodeAt {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ) :
    ∀ {r : Path s} {U : Ty s}, Γ.nodeTy r = some U → NodeAt σ Γ r U
  | .var x, U, hn => by
      have hvn := hst.var_nodeTy x
      rw [hvn] at hn; cases hn
      have hv := hst.lookup x
      have hstep : PDot.Source.LStep σ.erase (.defp (.var x)) (.defv (σ.get x).erase) :=
        .var_of_get (AStore.erase_get σ x)
      generalize hv_eq : σ.get x = v at hv hstep
      generalize hlu_eq : Γ.lookup x = U' at hv
      cases hv with
      | new hds =>
          rename_i ds T
          have hsub := hds.rename (Γ2 := Γ) (ρ := Rename.inst x)
            (fun y => by
              cases y with
              | here =>
                  change Γ.lookup x = (Ty.mu T).weaken.rename (Rename.inst x)
                  rw [← Ty.subst_ofRename, PathSubst.ofRename_inst, ← Ty.substPath, Ty.weaken_substPath, hlu_eq]
              | there z =>
                  change Γ.lookup z = (Γ.lookup z).weaken.rename (Rename.inst x)
                  rw [← Ty.subst_ofRename, PathSubst.ofRename_inst, ← Ty.substPath, Ty.weaken_substPath])
            (fun y _ => by
              cases y with
              | here => exact hst.allBare x
              | there z => exact hst.allBare z)
          have hT : T.rename (Rename.inst x) = T.substPath (.var x) := by
            rw [← Ty.subst_ofRename, PathSubst.ofRename_inst]; rfl
          rw [hT] at hsub
          have her : (ds.rename (Rename.inst x)).erase = ds.erase.substPath (.var x) := by
            rw [Defs.erase_rename, ← PDot.Source.Defs.subst_ofRename, PathSubst.ofRename_inst]; rfl
          exact .new hstep her hsub hds.record
      | lam ht =>
          exact .lam hstep ht .id
  | .sel p a, U, hn => by
      simp only [Ctx.nodeTy] at hn
      cases hn0 : Γ.nodeTy p with
      | none => rw [hn0] at hn; cases hn
      | some U0 =>
          rw [hn0] at hn
          cases U0 with
          | mu T0 =>
              dsimp only at hn
              cases hnode : hst.nodeAt hn0 with
              | @new _ raw opened hlp her hop _ =>
                  cases hf : fieldMember (T0.substPath p) a with
                  | none => rw [hf] at hn; cases hn
                  | some F =>
                      rw [hf] at hn
                      obtain ⟨d, hg, hd⟩ := hop.get_of_fieldMember hf
                      have her_g : (raw.substPath p).get a = some d.erase := by
                        rw [← her, Defs.erase_get, hg]; rfl
                      rw [PDot.Source.Defs.substPath, Defs.get_subst_source] at her_g
                      cases hraw : raw.get a with
                      | none => rw [hraw] at her_g; cases her_g
                      | some d0 =>
                          rw [hraw] at her_g
                          simp only [Option.map, Option.some.injEq] at her_g
                          cases hd with
                          | all ht hc =>
                              dsimp only at hn; cases hn
                              cases d0 with
                              | typ _ _ => simp [PDot.Source.Def.subst, Def.erase] at her_g
                              | trm b r0 =>
                                  simp only [PDot.Source.Def.subst, Def.erase, Rhs.erase, PDot.Source.Def.trm.injEq] at her_g
                                  rcases her_g with ⟨rfl, hr0⟩
                                  exact .lam (.sel_v hlp hraw hr0) ht hc
                          | new htight her1 hop1 =>
                              dsimp only at hn; cases hn
                              cases d0 with
                              | typ _ _ => simp [PDot.Source.Def.subst, Def.erase] at her_g
                              | trm b r0 =>
                                  simp only [PDot.Source.Def.subst, Def.erase, Rhs.erase, PDot.Source.Def.trm.injEq] at her_g
                                  rcases her_g with ⟨rfl, hr0⟩
                                  exact .new (.sel_v hlp hraw hr0) her1 hop1
                                    (Ty.record_of_tight_substPath _ (p.sel b) htight hop1.record)
                          | path _ => simp at hn
          | _ => cases hn

theorem StoreTy.wf {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ) : Γ.WF := by
  intro x
  refine ⟨hst.allBare x, ?_⟩
  have hv := hst.lookup x
  generalize hv_eq : σ.get x = v at hv
  generalize hlu_eq : Γ.lookup x = U at hv ⊢
  cases hv with
  | new hds => exact .mu hds.record
  | lam _ => exact .all

theorem StoreTy.aliasStep_to_lstep {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ)
    {p q : Path s} (h : AliasStep Γ p q) :
    PDot.Source.LStep σ.erase (.defp p) (.defp q) := by
  induction h with
  | @base r T0 a q0 hn hf =>
      cases hst.nodeAt hn with
      | @new _ raw opened hlp her hop _ =>
          obtain ⟨d, hg, hd⟩ := hop.get_of_fieldMember hf
          have her_g : (raw.substPath r).get a = some d.erase := by
            rw [← her, Defs.erase_get, hg]; rfl
          rw [PDot.Source.Defs.substPath, Defs.get_subst_source] at her_g
          cases hraw : raw.get a with
          | none => rw [hraw] at her_g; cases her_g
          | some d0 =>
              rw [hraw] at her_g
              simp only [Option.map, Option.some.injEq] at her_g
              cases hd with
              | path _ =>
                  cases d0 with
                  | typ _ _ => simp [PDot.Source.Def.subst, Def.erase] at her_g
                  | trm b r0 =>
                      simp only [PDot.Source.Def.subst, Def.erase, Rhs.erase, PDot.Source.Def.trm.injEq] at her_g
                      rcases her_g with ⟨rfl, hr0⟩
                      exact .sel_v hlp hraw hr0
  | sel _ ih => exact .lookup_sel_p ih

theorem StoreTy.aliasStar_to_lookups {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ)
    {p q : Path s} (h : AliasStar Γ p q) :
    PDot.Source.Lookups σ.erase (.defp p) (.defp q) := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (hst.aliasStep_to_lstep hs) ih

theorem StoreTy.lstep_cases {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ)
    {r1 r2 : PDot.Source.Rhs s} (h : PDot.Source.LStep σ.erase r1 r2) :
    ∀ {p : Path s}, r1 = .defp p →
      (∃ q, r2 = .defp q ∧ AliasStep Γ p q) ∨
      (∃ U v, Γ.nodeTy p = some U ∧ r2 = .defv v) := by
  induction h with
  | @lookup_var x =>
      intro p heq; cases heq
      exact .inr ⟨Γ.lookup x, _, hst.var_nodeTy x, rfl⟩
  | @lookup_sel_p p0 q0 a _ ih =>
      intro p heq; cases heq
      rcases ih rfl with ⟨q', hq', hs⟩ | ⟨_, _, _, hfv⟩
      · cases hq'; exact .inl ⟨q0.sel a, rfl, .sel hs⟩
      · cases hfv
  | @lookup_sel_v p0 T0 ds0 a r0 hlp hraw ih =>
      intro p heq; cases heq
      rcases ih rfl with ⟨_, hfv, _⟩ | ⟨U0, _, hn0, _⟩
      · cases hfv
      · cases hst.nodeAt hn0 with
        | lam hlp' _ _ => cases PDot.Source.LStep.det hlp hlp'
        | @new T1 raw1 opened1 hlp' her1 hop1 _ =>
            cases PDot.Source.LStep.det hlp hlp'
            have hget_er : opened1.erase.get a = some (.trm a (r0.substPath p0)) := by
              rw [her1, PDot.Source.Defs.substPath, Defs.get_subst_source, hraw]; rfl
            rw [Defs.erase_get] at hget_er
            cases hg : opened1.get a with
            | none => rw [hg] at hget_er; cases hget_er
            | some d1 =>
                rw [hg] at hget_er
                simp only [Option.map, Option.some.injEq] at hget_er
                cases d1 with
                | typ _ _ => simp [Def.erase] at hget_er
                | trm b rh1 =>
                    simp only [Def.erase, PDot.Source.Def.trm.injEq] at hget_er
                    rcases hget_er with ⟨rfl, hr1⟩
                    obtain ⟨F, hf, hd1⟩ := hop1.fieldMember_of_get hg
                    cases hd1 with
                    | path _ =>
                        simp only [Rhs.erase] at hr1
                        exact .inl ⟨_, hr1.symm, .base hn0 hf⟩
                    | new _ _ _ =>
                        simp only [Rhs.erase] at hr1
                        exact .inr ⟨_, _, by simp only [Ctx.nodeTy, hn0, hf]; rfl, hr1.symm⟩
                    | all _ _ =>
                        simp only [Rhs.erase] at hr1
                        exact .inr ⟨_, _, by simp only [Ctx.nodeTy, hn0, hf]; rfl, hr1.symm⟩

/-! ## 7. `FieldOk`, `Live`, `AllFldI`, and `StoreTy.path_safe` -/

def FieldOk (Γ : Ctx s) (p : Path s) (a : Label) : Prop :=
  (∀ r T0, AliasStar Γ p r → Γ.nodeTy r = some (.mu T0) → ∃ F, fieldMember (T0.substPath r) a = some F) ∧
  (∀ r S T, AliasStar Γ p r → Γ.nodeTy r = some (.all S T) → False)

theorem FieldOk.of_aliasEq {Γ : Ctx s} {p q : Path s} {a : Label}
    (ha : AliasEq Γ p q) (hf : FieldOk Γ p a) : FieldOk Γ q a :=
  ⟨fun r T0 hst hn => hf.1 r T0 ((ha.reaches_node_iff hn).mpr hst) hn,
   fun r S T hst hn => hf.2 r S T ((ha.reaches_node_iff hn).mpr hst) hn⟩

theorem FieldOk.of_node_fld {Γ : Ctx s} {p r : Path s} {T0 : Ty (s,x)} {a : Label} {F : Ty s}
    (hst : AliasStar Γ p r) (hn : Γ.nodeTy r = some (.mu T0))
    (hf : fieldMember (T0.substPath r) a = some F) : FieldOk Γ p a :=
  ⟨fun r' T0' hst' hn' => by
     have hreq := AliasStar.det_node hst' hst hn' hn
     subst hreq; rw [hn] at hn'; cases hn'; exact ⟨F, hf⟩,
   fun r' S' T' hst' hn' => by
     have hreq := AliasStar.det_node hst' hst hn' hn
     subst hreq; rw [hn] at hn'; cases hn'⟩

theorem FieldOk.of_bareMap {Γ1 : Ctx s1} {Γ2 : Ctx s2} {σ : PathSubst s1 s2}
    (hbm : BareMap Γ1 Γ2 σ) {p : Path s1} {a : Label}
    (hf : FieldOk Γ2 (p.subst σ) a) : FieldOk Γ1 p a := by
  refine ⟨fun r T0 hst hn => ?_, fun r S0 T0 hst hn => ?_⟩
  · have hst' := hst.bareMap hbm
    have hn' := Ctx.nodeTy_bareMap hbm hn
    obtain ⟨F, hfm⟩ := hf.1 _ _ hst' hn'
    have hfm_eq : fieldMember ((T0.subst σ.lift).substPath (r.subst σ)) a =
        (fieldMember (T0.substPath r) a).map (·.subst σ) := by
      rw [← Ty.substPath_subst, fieldMember_subst]
    rw [hfm_eq] at hfm
    cases h0 : fieldMember (T0.substPath r) a with
    | none => rw [h0] at hfm; cases hfm
    | some F0 => exact ⟨F0, rfl⟩
  · exact hf.2 _ _ _ (hst.bareMap hbm) (Ctx.nodeTy_bareMap hbm hn)

inductive Live (Γ : Ctx s) : Path s → Prop where
  | var : Live Γ (.var x)
  | sel : Live Γ p → FieldOk Γ p a → Live Γ (.sel p a)

theorem Live.of_bareMap {Γ1 : Ctx s1} {Γ2 : Ctx s2} {σ : PathSubst s1 s2}
    (hbm : BareMap Γ1 Γ2 σ) : ∀ {p : Path s1}, Live Γ2 (p.subst σ) → Live Γ1 p
  | .var _, _ => .var
  | .sel p a, h => by
      cases h with
      | sel hp hf => exact .sel (Live.of_bareMap hbm hp) (FieldOk.of_bareMap hbm hf)

theorem Live.steps {Γ : Ctx s} (wf : Γ.WF) (hvar : ∀ x, ∃ U, Γ.nodeTy (.var x) = some U)
    {p : Path s} (h : Live Γ p) :
    (∃ U, Γ.nodeTy p = some U) ∨ (∃ p', AliasStep Γ p p') := by
  induction h with
  | var => exact .inl (hvar _)
  | @sel p a _ hfld ih =>
      rcases ih with ⟨U, hn⟩ | ⟨p', hs⟩
      · have hsh := Ctx.nodeTy_valShape wf hn
        cases U with
        | mu T0 =>
            cases hsh with | mu hr0 =>
            obtain ⟨F, hf⟩ := hfld.1 p T0 .refl hn
            rcases Record.fieldMember_shape (hr0.subst (PathSubst.one p)) hf with hv | ⟨q, rfl⟩
            · cases F with
              | mu T1 => exact .inl ⟨.mu T1, by simp [Ctx.nodeTy, hn, hf]⟩
              | all S1 T1 => exact .inl ⟨.all S1 T1, by simp [Ctx.nodeTy, hn, hf]⟩
              | _ => cases hv
            · exact .inr ⟨q, .base hn hf⟩
        | all S T => exact (hfld.2 p S T .refl hn).elim
        | _ => cases hsh
      · exact .inr ⟨.sel p' a, .sel hs⟩

theorem Live.of_nodeTy {Γ : Ctx s} : ∀ {r : Path s} {U : Ty s}, Γ.nodeTy r = some U → Live Γ r
  | .var _, _, _ => .var
  | .sel r0 a, U, hn => by
      simp only [Ctx.nodeTy] at hn
      cases hn0 : Γ.nodeTy r0 with
      | none => rw [hn0] at hn; cases hn
      | some U0 =>
          rw [hn0] at hn
          cases U0 with
          | mu T0 =>
              dsimp only at hn
              cases hf : fieldMember (T0.substPath r0) a with
              | none => rw [hf] at hn; cases hn
              | some F =>
                  exact .sel (Live.of_nodeTy hn0) (FieldOk.of_node_fld .refl hn0 hf)
          | _ => cases hn

def TargetsLive (Γ : Ctx s) : Prop :=
  ∀ r T0 a q, Γ.nodeTy r = some (.mu T0) → fieldMember (T0.substPath r) a = some (.sngl q) → Live Γ q

theorem Live.step_of_targets {Γ : Ctx s} (ht : TargetsLive Γ)
    {p p' : Path s} (hs : AliasStep Γ p p') (hl : Live Γ p) : Live Γ p' := by
  induction hs with
  | base hn hf => exact ht _ _ _ _ hn hf
  | sel hs ih =>
      cases hl with
      | sel hp hfld => exact .sel (ih hp) (FieldOk.of_aliasEq (.step hs) hfld)

theorem Live.of_aliasStep_rev {Γ : Ctx s} {p p' : Path s}
    (hs : AliasStep Γ p p') (hl : Live Γ p') : Live Γ p := by
  induction hs with
  | base hn hf => exact .sel (Live.of_nodeTy hn) (FieldOk.of_node_fld .refl hn hf)
  | sel hs ih =>
      cases hl with
      | sel hp' hfld => exact .sel (ih hp') (FieldOk.of_aliasEq (.symm (.step hs)) hfld)

theorem Live.of_aliasEq {Γ : Ctx s} (ht : TargetsLive Γ)
    {p q : Path s} (ha : AliasEq Γ p q) : (Live Γ p → Live Γ q) ∧ (Live Γ q → Live Γ p) := by
  induction ha with
  | refl => exact ⟨id, id⟩
  | step hs => exact ⟨Live.step_of_targets ht hs, Live.of_aliasStep_rev hs⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨fun h => ih2.1 (ih1.1 h), fun h => ih1.2 (ih2.2 h)⟩

mutual

def Co.AllFldI (Γ : Ctx s) : Co s n → Prop
  | .id | .var _ => True
  | .both c1 c2 | .distBoth c1 c2 => c1.AllFldI Γ ∧ c2.AllFldI Γ
  | .sngl _ c2 => c2.AllFldI Γ
  | .fldI p a Q => FieldOk Γ p a ∧ Q.AllFldI Γ
  | .snoc c e => c.AllFldI Γ ∧ e.AllFldI Γ

def Elem.AllFldI (Γ : Ctx s) : Elem s n → Prop
  | .pair d1 d2 | .case d1 d2 | .typ _ d1 d2 => d1.AllFldI Γ ∧ d2.AllFldI Γ
  | .dn _ k d => (PureK0 k = true ∨ k.AllFldI Γ) ∧ d.AllFldI Γ
  | .fld _ d | .up _ d | .inC _ d | .fix d => d.AllFldI Γ
  | .mu d => d.AllFldI (Γ.cons .top false)
  | .top | .bot | .unfold | .unfoldFree | .fold | .andL | .andR | .inl | .inr
  | .distL | .prj _ | .selS _ _ | .all _ _ | .outC _ | .conv _ | .cvar _ => True

end

theorem Co.AllFldI_append {Γ : Ctx s} {c d : Co s n}
    (hc : c.AllFldI Γ) (hd : d.AllFldI Γ) : (c.append d).AllFldI Γ := by
  cases d with
  | id => exact hc
  | var _ | both _ _ | distBoth _ _ | fldI _ _ _ | sngl _ _ => exact hd
  | snoc d e => exact ⟨Co.AllFldI_append hc hd.1, hd.2⟩

mutual

theorem Co.AllFldI_crename {Γ : Ctx s} {f : Fin n1 → Fin n2} :
    ∀ (c : Co s n1), c.AllFldI Γ → (c.crename f).AllFldI Γ
  | .id, _ | .var _, _ => trivial
  | .both c1 c2, h | .distBoth c1 c2, h =>
      ⟨Co.AllFldI_crename c1 h.1, Co.AllFldI_crename c2 h.2⟩
  | .sngl _ c2, h => Co.AllFldI_crename c2 h
  | .fldI _ _ Q, h => ⟨h.1, Co.AllFldI_crename Q h.2⟩
  | .snoc c e, h => ⟨Co.AllFldI_crename c h.1, Elem.AllFldI_crename e h.2⟩

theorem Elem.AllFldI_crename {Γ : Ctx s} {f : Fin n1 → Fin n2} :
    ∀ (e : Elem s n1), e.AllFldI Γ → (e.crename f).AllFldI Γ
  | .pair d1 d2, h | .case d1 d2, h | .typ _ d1 d2, h =>
      ⟨Co.AllFldI_crename d1 h.1, Co.AllFldI_crename d2 h.2⟩
  | .dn _ k d, h =>
      ⟨h.1.elim (fun hp => .inl (by simp only [PureK0, PureK_crename]; exact hp))
          (fun hk => .inr (Co.AllFldI_crename k hk)),
       Co.AllFldI_crename d h.2⟩
  | .fld _ d, h | .up _ d, h | .inC _ d, h | .fix d, h => Co.AllFldI_crename d h
  | .mu d, h => Co.AllFldI_crename d h
  | .top, _ | .bot, _ | .unfold, _ | .unfoldFree, _ | .fold, _ | .andL, _ | .andR, _
  | .inl, _ | .inr, _ | .distL, _ | .prj _, _ | .selS _ _, _ | .all _ _, _
  | .outC _, _ | .conv _, _ | .cvar _, _ => trivial

end

private theorem Path.rename_inj {ρ : Rename s1 s2}
    (hinj : ∀ (x y : BVar s1 .var), ρ.var x = ρ.var y → x = y) :
    ∀ {p q : Path s1}, p.rename ρ = q.rename ρ → p = q
  | .var x, .var y, h => congrArg Path.var (hinj x y (Path.var.inj h))
  | .sel p a, .sel q b, h => by
      injection h with hp ha; subst ha
      exact congrArg (fun r => Path.sel r a) (Path.rename_inj hinj hp)
  | .var _, .sel _ _, h | .sel _ _, .var _, h => by cases h

private theorem FieldOk.rename_iso {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hinj : ∀ (x y : BVar s1 .var), ρ.var x = ρ.var y → x = y)
    (hbm : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true ∧ Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    (hsurj : ∀ y, Γ2.bare y = true → ∃ x, ρ.var x = y ∧ Γ1.bare x = true)
    {p : Path s1} {a : Label} (h : FieldOk Γ1 p a) : FieldOk Γ2 (p.rename ρ) a := by
  have hwf_rev : ∀ r U, Γ2.nodeTy r = some U →
      ∃ r0 U0, r = r0.rename ρ ∧ Γ1.nodeTy r0 = some U0 ∧ U = U0.rename ρ := by
    intro r; induction r with
    | var y =>
        intro U hn; simp only [Ctx.nodeTy] at hn
        cases hby : Γ2.bare y with
        | false => rw [hby] at hn; cases hn
        | true =>
            rw [hby] at hn; simp only [↓reduceIte] at hn
            obtain ⟨x, rfl, hbx⟩ := hsurj y hby
            have hlu := (hbm x hbx).2
            rw [hlu] at hn
            cases hl : Γ1.lookup x with
            | mu T0 =>
                rw [hl] at hn; simp only [Ty.rename, Option.some.injEq] at hn
                exact ⟨.var x, .mu T0, rfl, by simp [Ctx.nodeTy, hbx, hl], hn.symm⟩
            | all S0 T0 =>
                rw [hl] at hn; simp only [Ty.rename, Option.some.injEq] at hn
                exact ⟨.var x, .all S0 T0, rfl, by simp [Ctx.nodeTy, hbx, hl], hn.symm⟩
            | _ => rw [hl] at hn; simp [Ty.rename] at hn
    | sel r b ih =>
        intro U hn; simp only [Ctx.nodeTy] at hn
        cases h1 : Γ2.nodeTy r with
        | none => rw [h1] at hn; cases hn
        | some U1 =>
            rw [h1] at hn
            obtain ⟨r0, U0, rfl, hn0, rfl⟩ := ih U1 h1
            cases U0 with
            | mu T0 =>
                dsimp only [Ty.rename] at hn
                have hsub : (T0.rename ρ.lift).substPath (r0.rename ρ) = (T0.substPath r0).rename ρ :=
                  (Ty.substPath_rename T0 r0 ρ).symm
                rw [hsub, fieldMember_rename] at hn
                cases hfm : fieldMember (T0.substPath r0) b with
                | none => rw [hfm] at hn; cases hn
                | some F0 =>
                    rw [hfm] at hn
                    cases F0 with
                    | mu T1 =>
                        simp only [Option.map, Ty.rename, Option.some.injEq] at hn
                        exact ⟨.sel r0 b, .mu T1, rfl, by simp [Ctx.nodeTy, hn0, hfm], hn.symm⟩
                    | all S1 T1 =>
                        simp only [Option.map, Ty.rename, Option.some.injEq] at hn
                        exact ⟨.sel r0 b, .all S1 T1, rfl, by simp [Ctx.nodeTy, hn0, hfm], hn.symm⟩
                    | _ => simp [Option.map, Ty.rename] at hn
            | _ => simp [Ty.rename] at hn
  have has_rev : ∀ {p1 p2 : Path s2}, AliasStep Γ2 p1 p2 →
      ∃ q1 q2, p1 = q1.rename ρ ∧ p2 = q2.rename ρ ∧ AliasStep Γ1 q1 q2 := by
    intro p1 p2 hs; induction hs with
    | base hn hf =>
        obtain ⟨r0, U0, rfl, hn0, hU⟩ := hwf_rev _ _ hn
        cases U0 with
        | mu T0 =>
            simp only [Ty.rename, Ty.mu.injEq] at hU; subst hU
            have hsub : (T0.rename ρ.lift).substPath (r0.rename ρ) = (T0.substPath r0).rename ρ :=
              (Ty.substPath_rename T0 r0 ρ).symm
            rw [hsub, fieldMember_rename] at hf
            cases h0 : fieldMember (T0.substPath r0) _ with
            | none => rw [h0] at hf; cases hf
            | some F0 =>
                rw [h0] at hf; cases F0 with
                | sngl q0 =>
                    simp only [Option.map, Ty.rename, Option.some.injEq, Ty.sngl.injEq] at hf
                    subst hf; exact ⟨.sel r0 _, q0, rfl, rfl, .base hn0 h0⟩
                | _ => simp [Option.map, Ty.rename] at hf
        | _ => simp [Ty.rename] at hU
    | sel _ ih =>
        obtain ⟨q1, q2, rfl, rfl, hs0⟩ := ih
        exact ⟨.sel q1 _, .sel q2 _, rfl, rfl, .sel hs0⟩
  have hstar_rev : ∀ {p1 p2 : Path s2}, AliasStar Γ2 p1 p2 →
      ∀ q1, p1 = q1.rename ρ → ∃ q2, p2 = q2.rename ρ ∧ AliasStar Γ1 q1 q2 := by
    intro p1 p2 hst; induction hst with
    | refl => intro q1 heq; exact ⟨q1, heq, .refl⟩
    | step hs _ ih =>
        intro q1 heq; subst heq
        obtain ⟨r1, r2, h1, rfl, hs0⟩ := has_rev hs
        have : q1 = r1 := Path.rename_inj hinj h1
        subst this
        obtain ⟨q3, rfl, hst0⟩ := ih r2 rfl
        exact ⟨q3, rfl, .step hs0 hst0⟩
  refine ⟨fun r T0 hst hn => ?_, fun r S0 T0 hst hn => ?_⟩
  · obtain ⟨r0, rfl, hst0⟩ := hstar_rev hst p rfl
    obtain ⟨r1, U1, h1, hn1, hU⟩ := hwf_rev _ _ hn
    have : r0 = r1 := Path.rename_inj hinj h1
    subst this
    cases U1 with
    | mu T1 =>
        simp only [Ty.rename, Ty.mu.injEq] at hU; subst hU
        obtain ⟨F, hf⟩ := h.1 r0 T1 hst0 hn1
        have hsub : (T1.rename ρ.lift).substPath (r0.rename ρ) = (T1.substPath r0).rename ρ :=
          (Ty.substPath_rename T1 r0 ρ).symm
        rw [hsub, fieldMember_rename, hf]
        exact ⟨_, rfl⟩
    | _ => simp [Ty.rename] at hU
  · obtain ⟨r0, rfl, hst0⟩ := hstar_rev hst p rfl
    obtain ⟨r1, U1, h1, hn1, hU⟩ := hwf_rev _ _ hn
    have : r0 = r1 := Path.rename_inj hinj h1
    subst this
    cases U1 with
    | all S1 T1 => exact h.2 r0 S1 T1 hst0 hn1
    | _ => simp [Ty.rename] at hU

mutual

theorem Co.AllFldI_rename_iso {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hinj : ∀ (x y : BVar s1 .var), ρ.var x = ρ.var y → x = y)
    (hbm : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true ∧ Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    (hsurj : ∀ y, Γ2.bare y = true → ∃ x, ρ.var x = y ∧ Γ1.bare x = true) :
    ∀ (c : Co s1 n), c.AllFldI Γ1 → (c.rename ρ).AllFldI Γ2
  | .id, _ | .var _, _ => trivial
  | .both c1 c2, h | .distBoth c1 c2, h =>
      ⟨Co.AllFldI_rename_iso hinj hbm hsurj c1 h.1, Co.AllFldI_rename_iso hinj hbm hsurj c2 h.2⟩
  | .sngl _ c2, h => Co.AllFldI_rename_iso hinj hbm hsurj c2 h
  | .fldI _ _ Q, h => ⟨FieldOk.rename_iso hinj hbm hsurj h.1, Co.AllFldI_rename_iso hinj hbm hsurj Q h.2⟩
  | .snoc c e, h => ⟨Co.AllFldI_rename_iso hinj hbm hsurj c h.1, Elem.AllFldI_rename_iso hinj hbm hsurj e h.2⟩

theorem Elem.AllFldI_rename_iso {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hinj : ∀ (x y : BVar s1 .var), ρ.var x = ρ.var y → x = y)
    (hbm : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true ∧ Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    (hsurj : ∀ y, Γ2.bare y = true → ∃ x, ρ.var x = y ∧ Γ1.bare x = true) :
    ∀ (e : Elem s1 n), e.AllFldI Γ1 → (e.rename ρ).AllFldI Γ2
  | .pair d1 d2, h | .case d1 d2, h | .typ _ d1 d2, h =>
      ⟨Co.AllFldI_rename_iso hinj hbm hsurj d1 h.1, Co.AllFldI_rename_iso hinj hbm hsurj d2 h.2⟩
  | .dn _ k d, h =>
      ⟨h.1.elim
          (fun hp => .inl (PureK_rename (fun _ _ => rfl) k hp))
          (fun hk => .inr (Co.AllFldI_rename_iso hinj hbm hsurj k hk)),
       Co.AllFldI_rename_iso hinj hbm hsurj d h.2⟩
  | .fld _ d, h | .up _ d, h | .inC _ d, h | .fix d, h => Co.AllFldI_rename_iso hinj hbm hsurj d h
  | .mu d, h =>
      Co.AllFldI_rename_iso
        (fun x y hxy => by
          cases x <;> cases y
          · rfl
          · cases hxy
          · cases hxy
          · exact congrArg BVar.there (hinj _ _ (BVar.there.inj hxy)))
        (fun x hx => by
          cases x with
          | here => cases hx
          | there z =>
              obtain ⟨hbz, hlz⟩ := hbm z hx
              refine ⟨hbz, ?_⟩
              change (Γ2.lookup (ρ.var z)).weaken = (Γ1.lookup z).weaken.rename ρ.lift
              rw [hlz, Ty.weaken_rename])
        (fun y hy => by
          cases y with
          | here => cases hy
          | there z =>
              obtain ⟨x, rfl, hbx⟩ := hsurj z hy
              exact ⟨.there x, rfl, hbx⟩) d h
  | .top, _ | .bot, _ | .unfold, _ | .unfoldFree, _ | .fold, _ | .andL, _ | .andR, _
  | .inl, _ | .inr, _ | .distL, _ | .prj _, _ | .selS _ _, _ | .all _ _, _
  | .outC _, _ | .conv _, _ | .cvar _, _ => trivial

end

theorem Co.AllFldI_weaken_false {Γ : Ctx s} {S : Ty s} (c : Co s n) (h : c.AllFldI Γ) :
    c.weaken.AllFldI (Γ.cons S false) :=
  Co.AllFldI_rename_iso
    (fun _ _ hxy => BVar.there.inj hxy)
    (fun _ hx => ⟨hx, rfl⟩)
    (fun y hy => by cases y with | here => cases hy | there x => exact ⟨x, rfl, hy⟩) c h

private theorem Path.subst_rename_eq_of_retract {ok : BVar s1 .var → Bool}
    {σ : PathSubst s1 s2} {ρ : Rename s2 s1}
    (hret : ∀ x, ok x = true → ∃ y, σ.var x = .var y ∧ ρ.var y = x) :
    ∀ (p : Path s1), pathOkRoots ok p = true → (p.subst σ).rename ρ = p
  | .var x, hok => by
      obtain ⟨y, hy, hry⟩ := hret x hok
      simp only [Path.subst, hy, Path.rename, hry]
  | .sel p a, hok => by
      simp only [Path.subst, Path.rename, Path.subst_rename_eq_of_retract hret p hok]

private theorem FieldOk.psubst_retract {Γ1 : Ctx s1} {Γ2 : Ctx s2}
    {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2} {ρ : Rename s2 s1}
    (hret : ∀ x, ok x = true → ∃ y, σ.var x = .var y ∧ ρ.var y = x)
    (hbm : ∀ y, Γ2.bare y = true → Γ1.bare (ρ.var y) = true ∧ Γ1.lookup (ρ.var y) = (Γ2.lookup y).rename ρ)
    {p : Path s1} {a : Label} (hok : pathOkRoots ok p = true) (h : FieldOk Γ1 p a) :
    FieldOk Γ2 (p.subst σ) a := by
  have heq : (p.subst σ).rename ρ = p := Path.subst_rename_eq_of_retract hret p hok
  have hbm' := BareMap.ofRename hbm
  refine FieldOk.of_bareMap hbm' ?_
  rw [Path.subst_ofRename, heq]
  exact h

mutual

theorem Co.AllFldI_psubst_retract {Γ1 : Ctx s1} {Γ2 : Ctx s2}
    {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2} {ρ : Rename s2 s1}
    (hret : ∀ x, ok x = true → ∃ y, σ.var x = .var y ∧ ρ.var y = x)
    (hbm : ∀ y, Γ2.bare y = true → Γ1.bare (ρ.var y) = true ∧ Γ1.lookup (ρ.var y) = (Γ2.lookup y).rename ρ) :
    ∀ (c : Co s1 n), c.okRoots ok = true → c.AllFldI Γ1 → (c.psubst σ).AllFldI Γ2
  | .id, _, _ => trivial
  | .var x, hok, _ => by
      obtain ⟨y, hy, _⟩ := hret x hok
      simp only [Co.psubst, hy, Co.ofPath, Co.AllFldI]
  | .both c1 c2, hok, h | .distBoth c1 c2, hok, h => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      exact ⟨Co.AllFldI_psubst_retract hret hbm c1 hok.1 h.1,
             Co.AllFldI_psubst_retract hret hbm c2 hok.2 h.2⟩
  | .sngl _ c2, hok, h => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      exact Co.AllFldI_psubst_retract hret hbm c2 hok.2 h
  | .fldI _ _ Q, hok, h => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      exact ⟨FieldOk.psubst_retract hret hbm hok.1 h.1, Co.AllFldI_psubst_retract hret hbm Q hok.2 h.2⟩
  | .snoc c e, hok, h => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      exact ⟨Co.AllFldI_psubst_retract hret hbm c hok.1 h.1,
             Elem.AllFldI_psubst_retract hret hbm e hok.2 h.2⟩

theorem Elem.AllFldI_psubst_retract {Γ1 : Ctx s1} {Γ2 : Ctx s2}
    {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2} {ρ : Rename s2 s1}
    (hret : ∀ x, ok x = true → ∃ y, σ.var x = .var y ∧ ρ.var y = x)
    (hbm : ∀ y, Γ2.bare y = true → Γ1.bare (ρ.var y) = true ∧ Γ1.lookup (ρ.var y) = (Γ2.lookup y).rename ρ) :
    ∀ (e : Elem s1 n), e.okRoots ok = true → e.AllFldI Γ1 → (e.psubst σ).AllFldI Γ2
  | .pair d1 d2, hok, h | .case d1 d2, hok, h | .typ _ d1 d2, hok, h => by
      simp only [Elem.okRoots, Bool.and_eq_true] at hok
      exact ⟨Co.AllFldI_psubst_retract hret hbm d1 hok.1 h.1,
             Co.AllFldI_psubst_retract hret hbm d2 hok.2 h.2⟩
  | .dn _ k d, hok, h => by
      simp only [Elem.okRoots, Bool.and_eq_true] at hok
      have hvo : VarOnly ok σ := fun x hx => let ⟨y, hy, _⟩ := hret x hx; ⟨y, hy⟩
      refine ⟨h.1.elim
          (fun hp => .inl (by rw [PureK0_psubst_eq hvo k hok.1]; exact hp))
          (fun hk => .inr (Co.AllFldI_psubst_retract hret hbm k hok.1 hk)),
        Co.AllFldI_psubst_retract hret hbm d hok.2 h.2⟩
  | .fld _ d, hok, h | .up _ d, hok, h | .inC _ d, hok, h | .fix d, hok, h =>
      Co.AllFldI_psubst_retract hret hbm d hok h
  | .mu d, hok, h =>
      Co.AllFldI_psubst_retract (ok := liftAllow ok) (σ := σ.lift) (ρ := ρ.lift)
        (fun x hx => by
          cases x with
          | here => exact ⟨.here, rfl, rfl⟩
          | there z =>
              obtain ⟨y, hy, hry⟩ := hret z hx
              exact ⟨.there y, by change (σ.var z).weaken = _; rw [hy]; rfl, congrArg BVar.there hry⟩)
        (fun y hy => by
          cases y with
          | here => cases hy
          | there z =>
              obtain ⟨hbz, hlz⟩ := hbm z hy
              refine ⟨hbz, ?_⟩
              change (Γ1.lookup (ρ.var z)).weaken = (Γ2.lookup z).weaken.rename ρ.lift
              rw [hlz, Ty.weaken_rename]) d hok h
  | .top, _, _ | .bot, _, _ | .unfold, _, _ | .unfoldFree, _, _ | .fold, _, _
  | .andL, _, _ | .andR, _, _ | .inl, _, _ | .inr, _, _ | .distL, _, _
  | .prj _, _, _ | .selS _ _, _, _ | .all _ _, _, _ | .outC _, _, _ | .conv _, _, _ | .cvar _, _, _ => trivial

end

theorem Co.AllFldI_psubst_cons_top {Γ : Ctx s} {p0 : Path s} {d : Co (s,x) n}
    (hok : d.okRoots blockHere = true) (h : d.AllFldI (Γ.cons .top false)) :
    (d.psubst (PathSubst.one p0)).AllFldI Γ :=
  Co.AllFldI_psubst_retract (ρ := Rename.succ)
    (fun x hx => by cases x with | here => cases hx | there y => exact ⟨y, rfl, rfl⟩)
    (fun _ hy => ⟨hy, rfl⟩) d hok h

theorem PureK0_csubstCo {f : Fin n1 → Co s n2} (c : Co s n1) (h : PureK0 c = true) :
    PureK0 (c.csubstCo f) = true := PureK_csubstCo (fun _ => true) f c h

mutual

theorem Co.AllFldI_csubstCo {Γ : Ctx s} {f : Fin n1 → Co s n2}
    (hf : ∀ i, (f i).AllFldI Γ) :
    ∀ (c : Co s n1), c.AllFldI Γ → (c.csubstCo f).AllFldI Γ
  | .id, _ | .var _, _ => trivial
  | .both c1 c2, h | .distBoth c1 c2, h =>
      ⟨Co.AllFldI_csubstCo hf c1 h.1, Co.AllFldI_csubstCo hf c2 h.2⟩
  | .sngl _ c2, h => Co.AllFldI_csubstCo hf c2 h
  | .fldI _ _ Q, h => ⟨h.1, Co.AllFldI_csubstCo hf Q h.2⟩
  | .snoc c (.cvar i), h => Co.AllFldI_append (Co.AllFldI_csubstCo hf c h.1) (hf i)
  | .snoc c .top, h | .snoc c .bot, h | .snoc c .unfold, h | .snoc c .unfoldFree, h
  | .snoc c .fold, h | .snoc c .andL, h | .snoc c .andR, h | .snoc c (.pair _ _), h
  | .snoc c .inl, h | .snoc c .inr, h | .snoc c (.case _ _), h | .snoc c .distL, h
  | .snoc c (.fld _ _), h | .snoc c (.prj _), h | .snoc c (.selS _ _), h
  | .snoc c (.typ _ _ _), h | .snoc c (.all _ _), h | .snoc c (.mu _), h
  | .snoc c (.up _ _), h | .snoc c (.dn _ _ _), h | .snoc c (.inC _ _), h
  | .snoc c (.outC _), h | .snoc c (.conv _), h | .snoc c (.fix _), h =>
      ⟨Co.AllFldI_csubstCo hf c h.1, Elem.AllFldI_csubstCo hf _ h.2⟩

theorem Elem.AllFldI_csubstCo {Γ : Ctx s} {f : Fin n1 → Co s n2}
    (hf : ∀ i, (f i).AllFldI Γ) :
    ∀ (e : Elem s n1), e.AllFldI Γ → (e.csubstCo f).AllFldI Γ
  | .pair d1 d2, h | .case d1 d2, h | .typ _ d1 d2, h =>
      ⟨Co.AllFldI_csubstCo hf d1 h.1, Co.AllFldI_csubstCo hf d2 h.2⟩
  | .dn _ k d, h =>
      ⟨h.1.elim (fun hp => .inl (PureK0_csubstCo k hp)) (fun hk => .inr (Co.AllFldI_csubstCo hf k hk)),
       Co.AllFldI_csubstCo hf d h.2⟩
  | .fld _ d, h | .up _ d, h | .inC _ d, h => Co.AllFldI_csubstCo hf d h
  | .mu d, h => Co.AllFldI_csubstCo (fun i => Co.AllFldI_weaken_false (f i) (hf i)) d h
  | .fix body, h =>
      Co.AllFldI_csubstCo (Fin.cases ⟨trivial, trivial⟩ (fun i => Co.AllFldI_crename (f i) (hf i))) body h
  | .top, _ | .bot, _ | .unfold, _ | .unfoldFree, _ | .fold, _ | .andL, _ | .andR, _
  | .inl, _ | .inr, _ | .distL, _ | .prj _, _ | .selS _ _, _ | .all _ _, _
  | .outC _, _ | .conv _, _ | .cvar _, _ => trivial

end

mutual

theorem Co.AllFldI_of_prodSpine {Γ : Ctx s} {b : BVar s .var → Bool} :
    ∀ (c : Co s n), ProdSpine b c = true → c.AllFldI Γ
  | .id, _ => trivial
  | .var _, h | .both _ _, h | .distBoth _ _, h | .fldI _ _ _, h | .sngl _ _, h => by cases h
  | .snoc c e, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact ⟨Co.AllFldI_of_prodSpine c h.1, Elem.AllFldI_of_prodSpine e h.2⟩

theorem Elem.AllFldI_of_prodSpine {Γ : Ctx s} {b : BVar s .var → Bool} :
    ∀ (e : Elem s n), ProdSpineElem b e = true → e.AllFldI Γ
  | .top, _ | .bot, _ | .unfold, _ | .unfoldFree, _ | .fold, _ | .inl, _ | .inr, _
  | .all _ _, _ | .conv _, _ => trivial
  | .andL, h | .andR, h | .case _ _, h | .distL, h | .prj _, h | .selS _ _, h
  | .typ _ _ _, h | .up _ _, h | .outC _, h | .cvar _, h => by cases h
  | .pair d1 d2, h => by
      simp only [ProdSpineElem, Bool.and_eq_true] at h
      exact ⟨Co.AllFldI_of_prodPair d1 h.1, Co.AllFldI_of_prodPair d2 h.2⟩
  | .fld _ d, h | .inC _ d, h => Co.AllFldI_of_prodPair d h
  | .mu d, h => Co.AllFldI_of_prodSpine d h
  | .dn _ k d, h => by
      simp only [ProdSpineElem, Bool.and_eq_true] at h
      exact ⟨.inl (PureK_mono (fun _ _ => rfl) k h.1), Co.AllFldI_of_prodPair d h.2⟩
  | .fix body, h => Co.AllFldI_of_prodSpine body h

theorem Co.AllFldI_of_prodPair {Γ : Ctx s} {b : BVar s .var → Bool} :
    ∀ (c : Co s n), ProdPair b c = true → c.AllFldI Γ
  | .id, _ => trivial
  | .var _, h | .both _ _, h | .distBoth _ _, h | .fldI _ _ _, h | .sngl _ _, h => by cases h
  | .snoc c e, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact ⟨Co.AllFldI_of_prodPair c h.1, Elem.AllFldI_of_prodPair e h.2⟩

theorem Elem.AllFldI_of_prodPair {Γ : Ctx s} {b : BVar s .var → Bool} :
    ∀ (e : Elem s n), ProdPairElem b e = true → e.AllFldI Γ
  | .top, _ | .bot, _ | .unfold, _ | .unfoldFree, _ | .fold, _ | .inl, _ | .inr, _
  | .all _ _, _ | .conv _, _ | .cvar _, _ => trivial
  | .andL, h | .andR, h | .case _ _, h | .distL, h | .prj _, h | .selS _ _, h
  | .typ _ _ _, h | .up _ _, h | .outC _, h => by cases h
  | .pair d1 d2, h => by
      simp only [ProdPairElem, Bool.and_eq_true] at h
      exact ⟨Co.AllFldI_of_prodPair d1 h.1, Co.AllFldI_of_prodPair d2 h.2⟩
  | .fld _ d, h | .inC _ d, h => Co.AllFldI_of_prodPair d h
  | .mu d, h => Co.AllFldI_of_prodPair d h
  | .dn _ k d, h => by
      simp only [ProdPairElem, Bool.and_eq_true] at h
      exact ⟨.inl (PureK_mono (fun _ _ => rfl) k h.1), Co.AllFldI_of_prodPair d h.2⟩
  | .fix body, h => Co.AllFldI_of_prodSpine body h

end

theorem Step.allFldI {Γ : Ctx s} {c c' : Co s 0} (st : Step c c') (h : c.AllFldI Γ) :
    c'.AllFldI Γ := by
  induction st with
  | snocL _ ih => exact ⟨ih h.1, h.2⟩
  | distStep _ ih => exact ⟨ih h.1, h.2⟩
  | snglK _ _ => exact h
  | upK _ _ ih => exact ⟨h.1, ih h.2⟩
  | dnK _ st0 ih =>
      exact ⟨h.1, ⟨h.2.1.elim (fun hp => .inl (PureK0_step st0 hp).1) (fun hk => .inr (ih hk)), h.2.2⟩⟩
  | convK _ _ => exact ⟨h.1, trivial⟩
  | foldUnfold _ => exact h.1.1
  | foldUnfoldFree _ => exact h.1.1
  | muUnfold _ _ hok =>
      exact Co.AllFldI_append ⟨h.1.1, trivial⟩ (Co.AllFldI_psubst_cons_top hok h.1.2)
  | muUnfoldFree _ _ hok =>
      exact Co.AllFldI_append ⟨h.1.1, trivial⟩ (Co.AllFldI_psubst_cons_top hok h.1.2)
  | baseUnfoldFree _ => exact ⟨h.1, trivial⟩
  | pairAndL _ => exact Co.AllFldI_append h.1.1 h.1.2.1
  | pairAndR _ => exact Co.AllFldI_append h.1.1 h.1.2.2
  | bothAndL => exact h.1.1
  | bothAndR => exact h.1.2
  | inlCase _ => exact Co.AllFldI_append h.1.1 h.2.1
  | inrCase _ => exact Co.AllFldI_append h.1.1 h.2.2
  | pairDistL _ => exact ⟨Co.AllFldI_append h.1.1 h.1.2.1, Co.AllFldI_append h.1.1 h.1.2.2⟩
  | bothDistL => exact h.1
  | distInl _ => exact ⟨⟨h.1.1, h.2⟩, trivial⟩
  | distInr _ => exact ⟨⟨h.1.1, h.2⟩, trivial⟩
  | fldPrj _ => exact Co.AllFldI_append ⟨h.1.1, trivial⟩ h.1.2
  | fldIPrj => exact h.1.2
  | snglDone _ => exact h
  | convDone _ _ => exact h.1
  | upTyp _ _ => exact Co.AllFldI_append ⟨h.1, h.2.1⟩ h.2.2.2
  | upBase _ _ => exact ⟨h.1, trivial⟩
  | dnTyp _ _ =>
      rcases h.2.1 with hp | hk
      · simp [PureK, PureKElem] at hp
      · exact ⟨h.1, ⟨.inr hk.1, Co.AllFldI_append h.2.2 hk.2.1⟩⟩
  | dnBase _ _ => exact ⟨h.1, h.2.2⟩
  | inOut _ => exact Co.AllFldI_append h.1.1 h.1.2
  | fix _ _ =>
      exact Co.AllFldI_append h.1
        (Co.AllFldI_csubstCo (Fin.cases ⟨trivial, h.2⟩ (fun i => Fin.elim0 i)) _ h.2)

theorem Steps.allFldI {Γ : Ctx s} {c c' : Co s 0} (hs : Steps c c') (h : c.AllFldI Γ) :
    c'.AllFldI Γ := by
  induction hs with
  | refl => exact h
  | step st _ ih => exact ih (st.allFldI h)

private theorem NF.fieldOk_of_trm {Γ : Ctx s} (hwf : Γ.WF) :
    ∀ {c : Co s 0} {p : Path s} {a : Label} {T : Ty s},
    NF c → CoTy true Γ CoEnv.empty (some p) c (.path p) (.rcd (.trm a T)) → c.AllFldI Γ → FieldOk Γ p a
  | .snoc c0 _, p, a, T, hn, hc, hall => by
      rcases NF.of_fld hn hc with hb | ⟨_, _, heq⟩ | ⟨c1, d, heq, hn1⟩
      · cases Base.of_wf hwf hb hc with
        | node _ _ _ _ hsh hte => obtain ⟨_, h, _⟩ := hte.inv_trm; subst h; cases hsh
        | comp r R C hs hn0 hr hcomp hte =>
            obtain ⟨Tf, rfl, _⟩ := hte.inv_trm
            obtain ⟨hfm, _⟩ := fieldMember_of_comp_fld (hr.subst (PathSubst.one r)) hcomp
            exact FieldOk.of_node_fld hs hn0 hfm
        | sngl _ _ hte => obtain ⟨_, h, _⟩ := hte.inv_trm; cases h
      · cases heq
      · cases heq
        obtain ⟨q, S, ha, hc1, _⟩ := hc.inv_fld
        exact (NF.fieldOk_of_trm hwf hn1 hc1 hall.1).of_aliasEq ha.symm
  | .fldI p0 b Q, p, a, T, hn, hc, hall => by
      rcases NF.of_fld hn hc with hb | ⟨p1, Q1, heq⟩ | ⟨_, _, heq, _⟩
      · cases hb
      · cases heq
        obtain ⟨ha, _⟩ := hc.inv_fldI
        exact hall.1.of_aliasEq ha.symm
      · cases heq
  | .id, _, _, _, hn, hc, _ | .var _, _, _, _, hn, hc, _ | .both _ _, _, _, _, hn, hc, _
  | .distBoth _ _, _, _, _, hn, hc, _ | .sngl _ _, _, _, _, hn, hc, _ => by
      rcases NF.of_fld hn hc with hb | ⟨_, _, heq⟩ | ⟨_, _, heq, _⟩
      · cases Base.of_wf hwf hb hc with
        | node _ _ _ _ hsh hte => obtain ⟨_, h, _⟩ := hte.inv_trm; subst h; cases hsh
        | comp r R C hs hn0 hr hcomp hte =>
            obtain ⟨Tf, rfl, _⟩ := hte.inv_trm
            obtain ⟨hfm, _⟩ := fieldMember_of_comp_fld (hr.subst (PathSubst.one r)) hcomp
            exact FieldOk.of_node_fld hs hn0 hfm
        | sngl _ _ hte => obtain ⟨_, h, _⟩ := hte.inv_trm; cases h
      · cases heq
      · cases heq

private theorem Path.psubst_eq_of_okRoots {ok : BVar s1 .var → Bool}
    {σ1 σ2 : PathSubst s1 s2} (h : ∀ x, ok x = true → σ1.var x = σ2.var x) :
    ∀ (p : Path s1), pathOkRoots ok p = true → p.subst σ1 = p.subst σ2
  | .var x, hok => h x hok
  | .sel p a, hok => congrArg (fun r => Path.sel r a) (Path.psubst_eq_of_okRoots h p hok)

mutual

private theorem Co.psubst_eq_of_okRoots {ok : BVar s1 .var → Bool}
    {σ1 σ2 : PathSubst s1 s2} (h : ∀ x, ok x = true → σ1.var x = σ2.var x) :
    ∀ (c : Co s1 n), c.okRoots ok = true → c.psubst σ1 = c.psubst σ2
  | .id, _ => rfl
  | .var x, hok => by simp only [Co.psubst, h x hok]
  | .both c1 c2, hok | .distBoth c1 c2, hok | .sngl c1 c2, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      simp only [Co.psubst, Co.psubst_eq_of_okRoots h c1 hok.1, Co.psubst_eq_of_okRoots h c2 hok.2]
  | .fldI p a Q, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      simp only [Co.psubst, Path.psubst_eq_of_okRoots h p hok.1, Co.psubst_eq_of_okRoots h Q hok.2]
  | .snoc c e, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      simp only [Co.psubst, Co.psubst_eq_of_okRoots h c hok.1, Elem.psubst_eq_of_okRoots h e hok.2]

private theorem Elem.psubst_eq_of_okRoots {ok : BVar s1 .var → Bool}
    {σ1 σ2 : PathSubst s1 s2} (h : ∀ x, ok x = true → σ1.var x = σ2.var x) :
    ∀ (e : Elem s1 n), e.okRoots ok = true → e.psubst σ1 = e.psubst σ2
  | .top, _ | .bot, _ | .unfold, _ | .unfoldFree, _ | .fold, _ | .andL, _ | .andR, _
  | .inl, _ | .inr, _ | .distL, _ | .prj _, _ | .outC _, _ | .cvar _, _ => rfl
  | .pair c d, hok | .case c d, hok | .typ _ c d, hok | .dn _ c d, hok => by
      simp only [Elem.okRoots, Bool.and_eq_true] at hok
      simp only [Elem.psubst, Co.psubst_eq_of_okRoots h c hok.1, Co.psubst_eq_of_okRoots h d hok.2]
  | .fld _ c, hok | .selS _ c, hok | .up _ c, hok | .inC _ c, hok | .conv c, hok | .fix c, hok => by
      simp only [Elem.psubst, Co.psubst_eq_of_okRoots h c hok]
  | .all c d, hok => by
      simp only [Elem.okRoots, Bool.and_eq_true] at hok
      simp only [Elem.psubst, Co.psubst_eq_of_okRoots h c hok.1]
      congr 1
      refine Co.psubst_eq_of_okRoots (fun x hx => ?_) d hok.2
      cases x with | here => rfl | there y => exact congrArg Path.weaken (h y hx)
  | .mu c, hok => by
      simp only [Elem.psubst]
      congr 1
      refine Co.psubst_eq_of_okRoots (fun x hx => ?_) c hok
      cases x with | here => rfl | there y => exact congrArg Path.weaken (h y hx)

end

private def PathSubst.cons (σ : PathSubst s1 s2) (p : Path s2) : PathSubst (s1,x) s2 where
  var
    | .here => p
    | .there y => σ.var y

private theorem Co.ofPath_rename (p : Path s1) (ρ : Rename s1 s2) :
    (Co.ofPath p : Co s1 n).rename ρ = Co.ofPath (p.rename ρ) := by
  induction p with
  | var _ => rfl
  | sel p a ih => simp only [Co.ofPath, Co.rename, Elem.rename, Path.rename, ih]

mutual

private theorem Co.psubst_rename {σ : PathSubst s1 s2} {ρ : Rename s2 s3} :
    ∀ (c : Co s1 n), (c.psubst σ).rename ρ = c.psubst (σ.comp (PathSubst.ofRename ρ))
  | .id => rfl
  | .var x => by
      simp only [Co.psubst, Co.ofPath_rename, PathSubst.comp, Path.subst_ofRename]
  | .both c1 c2 | .distBoth c1 c2 | .sngl c1 c2 => by
      simp only [Co.psubst, Co.rename, Co.psubst_rename c1, Co.psubst_rename c2]
  | .fldI p a Q => by
      simp only [Co.psubst, Co.rename, Co.psubst_rename Q]
      rw [← Path.subst_ofRename, Path.subst_subst]
  | .snoc c e => by
      simp only [Co.psubst, Co.rename, Co.psubst_rename c, Elem.psubst_rename e]

private theorem Elem.psubst_rename {σ : PathSubst s1 s2} {ρ : Rename s2 s3} :
    ∀ (e : Elem s1 n), (e.psubst σ).rename ρ = e.psubst (σ.comp (PathSubst.ofRename ρ))
  | .top | .bot | .unfold | .unfoldFree | .fold | .andL | .andR | .inl | .inr
  | .distL | .prj _ | .outC _ | .cvar _ => rfl
  | .pair c d | .case c d | .typ _ c d | .dn _ c d => by
      simp only [Elem.psubst, Elem.rename, Co.psubst_rename c, Co.psubst_rename d]
  | .fld _ c | .selS _ c | .up _ c | .inC _ c | .conv c | .fix c => by
      simp only [Elem.psubst, Elem.rename, Co.psubst_rename c]
  | .all c d => by
      simp only [Elem.psubst, Elem.rename, Co.psubst_rename c, Co.psubst_rename d,
        PathSubst.lift_ofRename, PathSubst.comp_lift]
  | .mu c => by
      simp only [Elem.psubst, Elem.rename, Co.psubst_rename c,
        PathSubst.lift_ofRename, PathSubst.comp_lift]

end

private theorem Co.psubst_lift_eq_weaken_cons {σ : PathSubst s1 s2} {p0 : Path s2}
    {d : Co (s1,x) n} (hok : d.okRoots blockHere = true) :
    d.psubst σ.lift = (d.psubst (PathSubst.cons σ p0)).weaken := by
  rw [Co.weaken, Co.psubst_rename]
  refine Co.psubst_eq_of_okRoots (fun x hx => ?_) d hok
  cases x with
  | here => cases hx
  | there y =>
      show (σ.var y).weaken = (σ.var y).subst (PathSubst.ofRename Rename.succ)
      rw [Path.subst_ofRename]; rfl

private theorem CoTy.live_and_allFldI_aux {Γw : Ctx sw} (hwf : Γw.WF) (p_dummy : Path sw) :
    ∀ {rt : Bool} {s : Sig} {n : Nat} {Γ : Ctx s} {Φ : CoEnv s n} {o : Option (Path s)} {c : Co s n}
      {src : Src s} {T : Ty s}, CoTy rt Γ Φ o c src T →
    ∀ (_ : rt = false) (_ : n = 0) {ok : BVar s .var → Bool} {σ : PathSubst s sw},
      (∀ x, ok x = true → ∃ y, σ.var x = .var y ∧
        Γw.lookup y = (Γ.lookup x).subst σ ∧ (Γ.bare x = true → Γw.bare y = true)) →
      BareMap Γ Γw σ →
      c.okRoots ok = true →
      (c.psubst σ).AllFldI Γw ∧ (∀ p, o = some p → src = .path p → Live Γw (p.subst σ)) := by
  intro rt s n Γ Φ o c src T hc
  induction hc with
  | id => intro _ _ _ _ _ _ _; exact ⟨trivial, fun _ _ h => nomatch h⟩
  | var =>
      intro _ _ _ _ hvar _ hok
      obtain ⟨y, hy, _, _⟩ := hvar _ hok
      refine ⟨by simp only [Co.psubst, hy, Co.ofPath, Co.AllFldI], fun p ho hsrc => ?_⟩
      cases hsrc; simp only [Path.subst, hy]; exact .var
  | both _ _ ih1 ih2 =>
      intro hrt h0 _ _ hvar hbm hok
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      obtain ⟨ha1, hl1⟩ := ih1 hrt h0 hvar hbm hok.1
      obtain ⟨ha2, _⟩ := ih2 hrt h0 hvar hbm hok.2
      exact ⟨⟨ha1, ha2⟩, hl1⟩
  | fldI _ ih =>
      intro hrt h0 _ _ hvar hbm hok
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      obtain ⟨ha, hl⟩ := ih hrt h0 hvar hbm hok.2
      have hsel := hl _ rfl rfl
      cases hsel with
      | sel hlp hfld => exact ⟨⟨hfld, ha⟩, fun p ho hsrc => by cases hsrc; exact hlp⟩
  | sngl _ _ ih1 ih2 =>
      intro hrt h0 _ _ hvar hbm hok
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      obtain ⟨_, hl1⟩ := ih1 hrt h0 hvar hbm hok.1
      obtain ⟨ha2, _⟩ := ih2 hrt h0 hvar hbm hok.2
      exact ⟨ha2, hl1⟩
  | top _ ih | bot _ ih | unfold _ ih | unfoldFree _ ih | fold _ ih
  | andL _ ih | andR _ ih | inl _ ih | inr _ ih | distL _ ih | outC _ _ ih =>
      intro hrt h0 _ _ hvar hbm hok
      simp only [Co.okRoots, Elem.okRoots, Bool.and_true] at hok
      obtain ⟨ha, hl⟩ := ih hrt h0 hvar hbm hok
      exact ⟨⟨ha, trivial⟩, hl⟩
  | pair _ _ _ ih1 ih2 ih3 | case _ _ _ ih1 ih2 ih3 | typ _ _ _ ih1 ih2 ih3 =>
      intro hrt h0 _ _ hvar hbm hok
      simp only [Co.okRoots, Elem.okRoots, Bool.and_eq_true] at hok
      obtain ⟨ha1, hl1⟩ := ih1 hrt h0 hvar hbm hok.1
      obtain ⟨ha2, _⟩ := ih2 rfl h0 hvar hbm hok.2.1
      obtain ⟨ha3, _⟩ := ih3 rfl h0 hvar hbm hok.2.2
      exact ⟨⟨ha1, ⟨ha2, ha3⟩⟩, hl1⟩
  | dn _ _ _ ih1 ih2 ih3 =>
      intro hrt h0 _ _ hvar hbm hok
      simp only [Co.okRoots, Elem.okRoots, Bool.and_eq_true] at hok
      obtain ⟨ha1, hl1⟩ := ih1 hrt h0 hvar hbm hok.1
      obtain ⟨ha2, _⟩ := ih2 hrt h0 hvar hbm hok.2.1
      obtain ⟨ha3, _⟩ := ih3 rfl h0 hvar hbm hok.2.2
      exact ⟨⟨ha1, ⟨.inr ha2, ha3⟩⟩, hl1⟩
  | fld _ _ ih1 ih2 | inC _ _ _ ih1 ih2 =>
      intro hrt h0 _ _ hvar hbm hok
      simp only [Co.okRoots, Elem.okRoots, Bool.and_eq_true] at hok
      obtain ⟨ha1, hl1⟩ := ih1 hrt h0 hvar hbm hok.1
      obtain ⟨ha2, _⟩ := ih2 rfl h0 hvar hbm hok.2
      exact ⟨⟨ha1, ha2⟩, hl1⟩
  | up _ _ ih1 ih2 =>
      intro hrt h0 _ _ hvar hbm hok
      simp only [Co.okRoots, Elem.okRoots, Bool.and_eq_true] at hok
      obtain ⟨ha1, hl1⟩ := ih1 hrt h0 hvar hbm hok.1
      obtain ⟨ha2, _⟩ := ih2 hrt h0 hvar hbm hok.2
      exact ⟨⟨ha1, ha2⟩, hl1⟩
  | conv _ _ _ ih1 _ =>
      intro hrt h0 _ _ hvar hbm hok
      simp only [Co.okRoots, Elem.okRoots, Bool.and_eq_true] at hok
      obtain ⟨ha1, hl1⟩ := ih1 hrt h0 hvar hbm hok.1
      exact ⟨⟨ha1, trivial⟩, hl1⟩
  | all _ _ _ ih1 _ _ =>
      intro hrt h0 _ _ hvar hbm hok
      simp only [Co.okRoots, Elem.okRoots, Bool.and_eq_true] at hok
      obtain ⟨ha1, hl1⟩ := ih1 hrt h0 hvar hbm hok.1
      exact ⟨⟨ha1, trivial⟩, hl1⟩
  | @mu _ s0 Γ0 _ _ _ _ _ _ _ _ _ hokd _ ih1 ih2 =>
      intro hrt h0 ok σ hvar hbm hok
      simp only [Co.okRoots, Elem.okRoots, Bool.and_eq_true] at hok
      obtain ⟨ha1, hl1⟩ := ih1 hrt h0 hvar hbm hok.1
      let ok' : BVar (s0,x) .var → Bool := fun x => liftAllow ok x && blockHere x
      let σ' : PathSubst (s0,x) sw := PathSubst.cons σ p_dummy
      have hvar' : ∀ x, ok' x = true → ∃ y, σ'.var x = .var y ∧
          Γw.lookup y = ((Γ0.cons .top false).lookup x).subst σ' ∧
          ((Γ0.cons .top false).bare x = true → Γw.bare y = true) := by
        intro x hx; simp only [ok', Bool.and_eq_true] at hx
        cases x with
        | here => cases hx.2
        | there z =>
            obtain ⟨y, hy, hl, hb⟩ := hvar z hx.1
            refine ⟨y, hy, ?_, hb⟩
            simp only [Ctx.cons, σ']
            have hw : (Γ0.lookup z).weaken.subst (PathSubst.cons σ p_dummy) = (Γ0.lookup z).subst σ := by
              rw [Ty.weaken, ← Ty.subst_ofRename, Ty.subst_subst]
              congr 1
            rw [hw]; exact hl
      have hbm' : BareMap (Γ0.cons .top false) Γw σ' := by
        intro x hx; cases x with
        | here => cases hx
        | there z =>
            obtain ⟨y, hy, hby, hly⟩ := hbm z hx
            refine ⟨y, hy, hby, ?_⟩
            simp only [Ctx.cons, σ']
            have hw : (Γ0.lookup z).weaken.subst (PathSubst.cons σ p_dummy) = (Γ0.lookup z).subst σ := by
              rw [Ty.weaken, ← Ty.subst_ofRename, Ty.subst_subst]
              congr 1
            rw [hw]; exact hly
      have hok_both := Co.okRoots_and (liftAllow ok) blockHere _ hok.2 hokd
      obtain ⟨ha2, _⟩ := ih2 rfl h0 hvar' hbm' hok_both
      refine ⟨⟨ha1, ?_⟩, hl1⟩
      show (Co.psubst _ σ.lift).AllFldI (Γw.cons .top false)
      rw [Co.psubst_lift_eq_weaken_cons (p0 := p_dummy) hokd]
      exact Co.AllFldI_weaken_false _ ha2
  | fix _ hsp _ _ ih1 _ =>
      intro hrt h0 _ _ hvar hbm hok
      simp only [Co.okRoots, Elem.okRoots, Bool.and_eq_true] at hok
      obtain ⟨ha1, hl1⟩ := ih1 hrt h0 hvar hbm hok.1
      have hsp' := ProdSpine_psubst
        (fun x hx => let ⟨y, hy, _, hb⟩ := hvar x hx; ⟨y, hy, hb⟩) _ hok.2 hsp
      exact ⟨⟨ha1, Co.AllFldI_of_prodSpine _ hsp'⟩, hl1⟩
  | @cvar _ _ _ _ _ _ _ _ _ i _ _ _ _ _ _ =>
      intro _ h0 _ _ _ _ _; subst h0; exact Fin.elim0 i
  | prj hc0 ih =>
      intro hrt h0 ok σ hvar hbm hok
      subst h0
      simp only [Co.okRoots, Elem.okRoots, Bool.and_true] at hok
      obtain ⟨ha, hl⟩ := ih hrt rfl hvar hbm hok
      refine ⟨⟨ha, trivial⟩, fun p ho hsrc => ?_⟩
      cases ho; cases hsrc
      have hlp := hl _ rfl rfl
      have hcs := (hc0.psubst hvar hbm hok).to_true
      have hΦ : ∀ (Φ0 : CoEnv _ 0), Φ0.psubst σ = CoEnv.empty := fun _ => funext (fun i => Fin.elim0 i)
      rw [hΦ] at hcs
      obtain ⟨c', hsteps, hnf, hc'⟩ := hcs.normalizes hwf
      have hfld := hnf.fieldOk_of_trm hwf hc' (hsteps.allFldI ha)
      exact .sel hlp hfld
  | selS hk0 _ ih1 ih2 =>
      intro hrt h0 ok σ hvar hbm hok
      subst h0
      simp only [Co.okRoots, Elem.okRoots, Bool.and_eq_true] at hok
      obtain ⟨ha1, hl1⟩ := ih1 hrt rfl hvar hbm hok.1
      obtain ⟨_, hl2⟩ := ih2 hrt rfl hvar hbm hok.2
      refine ⟨⟨ha1, trivial⟩, fun p ho hsrc => ?_⟩
      cases ho; cases hsrc
      have hlp := hl1 _ rfl rfl
      have hlqa := hl2 _ rfl rfl
      cases hlqa with
      | sel _ hfq =>
          have hks := (hk0.psubst hvar hbm hok.1).to_true
          have hΦ : ∀ (Φ0 : CoEnv _ 0), Φ0.psubst σ = CoEnv.empty := fun _ => funext (fun i => Fin.elim0 i)
          rw [hΦ] at hks
          obtain ⟨k', _, hnf, hk'⟩ := hks.normalizes hwf
          have ha_pq := hnf.of_sngl hwf hk'
          exact .sel hlp (hfq.of_aliasEq ha_pq.symm)
  | tyEq _ _ ih =>
      intro hrt h0 _ _ hvar hbm hok
      exact ih hrt h0 hvar hbm hok
  | bothRT _ _ _ _ | distBoth _ _ _ _ | pathEq _ _ _ => intro hrt; cases hrt

theorem Ctx.WF.cons_all {Γ : Ctx s} (hwf : Γ.WF) (S : Ty s) (T : Ty (s,x)) :
    (Γ.cons (.all S T) true).WF := by
  intro x; cases x with
  | here => exact ⟨rfl, .all⟩
  | there y =>
      obtain ⟨hb, hsh⟩ := hwf y
      exact ⟨hb, hsh.rename Rename.succ⟩

theorem CoTy.live {Γ : Ctx s} (hwf : Γ.WF)
    {p : Path s} {c : Co s 0} {T : Ty s}
    (hc : CoTy false Γ CoEnv.empty (some p) c (.path p) T) : Live Γ p := by
  let Γw := Γ.cons (.all .top .top) true
  have hbm : BareMap Γ Γw (PathSubst.ofRename Rename.succ) :=
    BareMap.ofRename (fun _ hx => ⟨hx, rfl⟩)
  have hvar : ∀ x, (fun _ => true) x = true →
      ∃ y, (PathSubst.ofRename Rename.succ).var x = .var y ∧
        Γw.lookup y = (Γ.lookup x).subst (PathSubst.ofRename Rename.succ) ∧
        (Γ.bare x = true → Γw.bare y = true) :=
    fun x _ => ⟨.there x, rfl, by rw [Ty.subst_ofRename]; rfl, fun hx => hx⟩
  obtain ⟨_, hl⟩ := CoTy.live_and_allFldI_aux (hwf.cons_all .top .top)
    (.var .here) hc rfl rfl hvar hbm (Co.okRoots_all_true c)
  exact Live.of_bareMap hbm (hl p rfl rfl)

theorem StoreTy.targetsLive {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ) : TargetsLive Γ := by
  intro r T0 a q hn hf
  cases hst.nodeAt hn with
  | new _ _ hop _ =>
      obtain ⟨d, _, hd⟩ := hop.get_of_fieldMember hf
      cases hd with
      | path hQ => exact hQ.live hst.wf

private theorem StoreTy.live_pathSafe {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ)
    {r1 r2 : PDot.Source.Rhs s} (hlk : PDot.Source.Lookups σ.erase r1 r2) :
    ∀ {p : Path s}, r1 = .defp p → Live Γ p →
      (∃ v, r2 = .defv v) ∨ ∃ r', PDot.Source.LStep σ.erase r2 r' := by
  induction hlk with
  | refl =>
      intro p heq hlp; subst heq
      rcases hlp.steps hst.wf (fun x => ⟨Γ.lookup x, hst.var_nodeTy x⟩) with ⟨U, hn⟩ | ⟨p', hs⟩
      · right
        cases hst.nodeAt hn with
        | new hstep _ _ _ => exact ⟨_, hstep⟩
        | lam hstep _ _ => exact ⟨_, hstep⟩
      · exact .inr ⟨.defp p', hst.aliasStep_to_lstep hs⟩
  | step hstep hrest ih =>
      intro p heq hlp
      rcases hst.lstep_cases hstep heq with ⟨q, rfl, has⟩ | ⟨_, v, _, rfl⟩
      · exact ih rfl (Live.step_of_targets hst.targetsLive has hlp)
      · cases hrest with
        | refl => exact .inl ⟨v, rfl⟩
        | step hcontra _ => cases hcontra

theorem StoreTy.path_safe {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ)
    {p : Path s} {c : Co s 0} {T : Ty s}
    (hc : CoTy false Γ CoEnv.empty (some p) c (.path p) T) :
    PDot.Source.PathSafe σ.erase p :=
  fun _ hlk => hst.live_pathSafe hlk rfl (hc.live hst.wf)

/-! ## 8. Coerced lookup (`ALStep`), runtime typing (`RTypedTm`), and coerced operational semantics (`CoRed`) -/

/-- Coerced right-hand side produced by store lookup. -/
inductive ARhs : Sig → Type where
  | path : Path s → ARhs s
  | obj : Ty (s,x) → PDot.Source.Defs (s,x) → Defs s → ARhs s
  | lam : Ty s → Tm (s,x) → Co s 0 → ARhs s

def ARhs.erase : ARhs s → PDot.Source.Rhs s
  | .path p => .defp p
  | .obj T raw _ => .defv (.new T.eraseToPDot raw)
  | .lam S t _ => .defv (.lam S.eraseToPDot t.erase)

def Rhs.toARhs : Rhs s → ARhs s
  | .defp p _ => .path p
  | .deflam S t c => .lam S t c
  | .defnew T raw opened => .obj T raw opened

theorem Rhs.toARhs_erase : ∀ (r : Rhs s), r.toARhs.erase = r.erase
  | .defp _ _ => rfl
  | .deflam _ _ _ => rfl
  | .defnew _ _ _ => rfl

/-- One-step coerced store lookup `σ ⊢ r ⤳_c r'`. -/
inductive ALStep (σ : AStore s) : ARhs s → ARhs s → Prop where
  | var_new {x : BVar s .var} {T : Ty (s,x)} {ds : Defs (s,x)} :
      σ.get x = .new T ds →
      ALStep σ (.path (.var x)) (.obj T ds.erase (ds.rename (Rename.inst x)))
  | var_lam {x : BVar s .var} {S : Ty s} {t : Tm (s,x)} :
      σ.get x = .lam S t →
      ALStep σ (.path (.var x)) (.lam S t .id)
  | sel_p {p q : Path s} {a : Label} :
      ALStep σ (.path p) (.path q) →
      ALStep σ (.path (.sel p a)) (.path (.sel q a))
  | sel_v {p : Path s} {T : Ty (s,x)} {raw : PDot.Source.Defs (s,x)} {opened : Defs s}
      {a : Label} {r : Rhs s} :
      ALStep σ (.path p) (.obj T raw opened) →
      opened.get a = some (.trm a r) →
      ALStep σ (.path (.sel p a)) r.toARhs

/-- Multi-step coerced store lookup `σ ⊢ r ⤳_c* r'`. -/
inductive ALookups (σ : AStore s) : ARhs s → ARhs s → Prop where
  | refl : ALookups σ r r
  | step : ALStep σ r1 r2 → ALookups σ r2 r3 → ALookups σ r1 r3

theorem ALookups.trans {σ : AStore s} {r1 r2 r3 : ARhs s}
    (h1 : ALookups σ r1 r2) (h2 : ALookups σ r2 r3) : ALookups σ r1 r3 := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem ALStep.det {σ : AStore s} {r r1 r2 : ARhs s}
    (h1 : ALStep σ r r1) (h2 : ALStep σ r r2) : r1 = r2 := by
  induction h1 generalizing r2 with
  | var_new hg1 =>
      cases h2 with
      | var_new hg2 => rw [hg1] at hg2; cases hg2; rfl
      | var_lam hg2 => rw [hg1] at hg2; cases hg2
  | var_lam hg1 =>
      cases h2 with
      | var_new hg2 => rw [hg1] at hg2; cases hg2
      | var_lam hg2 => rw [hg1] at hg2; cases hg2; rfl
  | sel_p hs1 ih =>
      cases h2 with
      | sel_p hs2 => cases ih hs2; rfl
      | sel_v hs2 _ => cases ih hs2
  | sel_v hs1 hg1 ih =>
      cases h2 with
      | sel_p hs2 => cases ih hs2
      | sel_v hs2 hg2 =>
          cases ih hs2
          rw [hg1] at hg2; cases hg2; rfl

theorem ALookups.lam_unique {σ : AStore s} {r : ARhs s}
    {S1 S2 : Ty s} {t1 t2 : Tm (s,x)} {c1 c2 : Co s 0}
    (h1 : ALookups σ r (.lam S1 t1 c1)) (h2 : ALookups σ r (.lam S2 t2 c2)) :
    S1 = S2 ∧ t1 = t2 ∧ c1 = c2 := by
  generalize heq : ARhs.lam S1 t1 c1 = r' at h1
  induction h1 with
  | refl =>
      subst heq
      cases h2 with
      | refl => exact ⟨rfl, rfl, rfl⟩
      | step hs _ => cases hs
  | step hs1 _ ih =>
      cases h2 with
      | refl => cases hs1
      | step hs2 hrest2 =>
          cases ALStep.det hs1 hs2
          exact ih hrest2 heq

/-- Store-typing bridge for coerced lookup: every bare node `Γ.nodeTy r = some U` takes one
`ALStep` matching `NodeAt`. -/
theorem StoreTy.nodeAt_alstep {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ) :
    ∀ {r : Path s} {U : Ty s}, Γ.nodeTy r = some U →
      (∀ T, U = .mu T → ∃ raw opened,
        ALStep σ (.path r) (.obj T raw opened) ∧
        PDot.Source.LStep σ.erase (.defp r) (.defv (.new T.eraseToPDot raw)) ∧
        opened.erase = raw.substPath r ∧ TypedDefs Γ r opened (T.substPath r) ∧ Record T) ∧
      (∀ U0 V0, U = .all U0 V0 → ∃ S0 t0 T0 c,
        ALStep σ (.path r) (.lam S0 t0 c) ∧
        PDot.Source.LStep σ.erase (.defp r) (.defv (.lam S0.eraseToPDot t0.erase)) ∧
        TypedTm (Γ.cons S0 false) t0 T0 ∧
        CoTy false Γ CoEnv.empty none c (.ty (.all S0 T0)) (.all U0 V0))
  | .var x, U, hn => by
      have hvn := hst.var_nodeTy x
      rw [hvn] at hn; cases hn
      have hv := hst.lookup x
      have hstep : PDot.Source.LStep σ.erase (.defp (.var x)) (.defv (σ.get x).erase) :=
        .var_of_get (AStore.erase_get σ x)
      generalize hv_eq : σ.get x = v at hv hstep
      generalize hlu_eq : Γ.lookup x = U' at hv
      cases hv with
      | new hds =>
          rename_i ds T
          have hsub := hds.rename (Γ2 := Γ) (ρ := Rename.inst x)
            (fun y => by
              cases y with
              | here =>
                  change Γ.lookup x = (Ty.mu T).weaken.rename (Rename.inst x)
                  rw [← Ty.subst_ofRename, PathSubst.ofRename_inst, ← Ty.substPath, Ty.weaken_substPath, hlu_eq]
              | there z =>
                  change Γ.lookup z = (Γ.lookup z).weaken.rename (Rename.inst x)
                  rw [← Ty.subst_ofRename, PathSubst.ofRename_inst, ← Ty.substPath, Ty.weaken_substPath])
            (fun y _ => by
              cases y with
              | here => exact hst.allBare x
              | there z => exact hst.allBare z)
          have hT : T.rename (Rename.inst x) = T.substPath (.var x) := by
            rw [← Ty.subst_ofRename, PathSubst.ofRename_inst]; rfl
          rw [hT] at hsub
          have her : (ds.rename (Rename.inst x)).erase = ds.erase.substPath (.var x) := by
            rw [Defs.erase_rename, ← PDot.Source.Defs.subst_ofRename, PathSubst.ofRename_inst]; rfl
          refine ⟨fun T' h => ?_, fun _ _ h => (by cases h)⟩
          cases h
          exact ⟨ds.erase, ds.rename (Rename.inst x), .var_new hv_eq, hstep, her, hsub, hds.record⟩
      | lam ht =>
          refine ⟨fun _ h => (by cases h), fun U0 V0 h => ?_⟩
          cases h
          exact ⟨_, _, _, .id, .var_lam hv_eq, hstep, ht, .id⟩
  | .sel p a, U, hn => by
      simp only [Ctx.nodeTy] at hn
      cases hn0 : Γ.nodeTy p with
      | none => rw [hn0] at hn; cases hn
      | some U0 =>
          rw [hn0] at hn
          cases U0 with
          | mu T0 =>
              dsimp only at hn
              obtain ⟨raw, opened, hal0, hlp0, her0, hop0, _⟩ := (hst.nodeAt_alstep hn0).1 T0 rfl
              cases hf : fieldMember (T0.substPath p) a with
              | none => rw [hf] at hn; cases hn
              | some F =>
                  rw [hf] at hn
                  obtain ⟨d, hg, hd⟩ := hop0.get_of_fieldMember hf
                  have her_g : (raw.substPath p).get a = some d.erase := by
                    rw [← her0, Defs.erase_get, hg]; rfl
                  rw [PDot.Source.Defs.substPath, Defs.get_subst_source] at her_g
                  cases hraw : raw.get a with
                  | none => rw [hraw] at her_g; cases her_g
                  | some d0 =>
                      rw [hraw] at her_g
                      simp only [Option.map, Option.some.injEq] at her_g
                      cases hd with
                      | all ht hc =>
                          dsimp only at hn; cases hn
                          cases d0 with
                          | typ _ _ => simp [PDot.Source.Def.subst, Def.erase] at her_g
                          | trm b r0 =>
                              simp only [PDot.Source.Def.subst, Def.erase, Rhs.erase, PDot.Source.Def.trm.injEq] at her_g
                              rcases her_g with ⟨rfl, hr0⟩
                              refine ⟨fun _ h => (by cases h), fun U1 V1 h => ?_⟩
                              cases h
                              exact ⟨_, _, _, _, .sel_v hal0 hg, .sel_v hlp0 hraw hr0, ht, hc⟩
                      | new htight her1 hop1 =>
                          dsimp only at hn; cases hn
                          cases d0 with
                          | typ _ _ => simp [PDot.Source.Def.subst, Def.erase] at her_g
                          | trm b r0 =>
                              simp only [PDot.Source.Def.subst, Def.erase, Rhs.erase, PDot.Source.Def.trm.injEq] at her_g
                              rcases her_g with ⟨rfl, hr0⟩
                              refine ⟨fun T1 h => ?_, fun _ _ h => (by cases h)⟩
                              cases h
                              exact ⟨_, _, .sel_v hal0 hg, .sel_v hlp0 hraw hr0, her1, hop1,
                                Ty.record_of_tight_substPath _ (p.sel b) htight hop1.record⟩
                      | path _ => simp at hn
          | _ => cases hn

theorem StoreTy.aliasStep_to_alstep {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ)
    {p q : Path s} (h : AliasStep Γ p q) :
    ALStep σ (.path p) (.path q) := by
  induction h with
  | @base r T0 a q0 hn hf =>
      obtain ⟨_, opened, hal, _, _, hop, _⟩ := (hst.nodeAt_alstep hn).1 T0 rfl
      obtain ⟨d, hg, hd⟩ := hop.get_of_fieldMember hf
      cases hd with
      | path _ => exact .sel_v hal hg
  | sel _ ih => exact .sel_p ih

theorem StoreTy.aliasStar_to_alookups {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ)
    {p q : Path s} (h : AliasStar Γ p q) :
    ALookups σ (.path p) (.path q) := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (hst.aliasStep_to_alstep hs) ih

private theorem StoreTy.alstep_ok {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ) :
    ∀ {p : Path s} {r : ARhs s}, ALStep σ (.path p) r →
      PDot.Source.LStep σ.erase (.defp p) r.erase ∧
      (∀ T raw opened, r = .obj T raw opened →
        opened.erase = raw.substPath p ∧ TypedDefs Γ p opened (T.substPath p)) := by
  intro p r hs
  generalize hp : ARhs.path p = r0 at hs
  induction hs generalizing p with
  | @var_new x T ds hg =>
      cases hp
      have hvn := hst.var_nodeTy x
      have hv := hst.lookup x
      rw [hg] at hv
      generalize hlu : Γ.lookup x = U at hv hvn
      cases hv with
      | new hds =>
          obtain ⟨raw', opened', hal', hlp', her', hop', _⟩ := (hst.nodeAt_alstep hvn).1 T rfl
          have heq := ALStep.det (.var_new hg) hal'
          cases heq
          exact ⟨hlp', fun _ _ _ h => by cases h; exact ⟨her', hop'⟩⟩
  | @var_lam x S t hg =>
      cases hp
      have hstep : PDot.Source.LStep σ.erase (.defp (.var x)) (.defv (σ.get x).erase) :=
        .var_of_get (AStore.erase_get σ x)
      rw [hg] at hstep
      exact ⟨hstep, fun _ _ _ h => by cases h⟩
  | @sel_p p0 q0 a _ ih =>
      cases hp
      obtain ⟨hlp, _⟩ := ih rfl
      exact ⟨.lookup_sel_p hlp, fun _ _ _ h => by cases h⟩
  | @sel_v p0 T0 raw0 opened0 a r_a _ hg ih =>
      cases hp
      obtain ⟨hlp0, hobj0⟩ := ih rfl
      obtain ⟨her0, hop0⟩ := hobj0 T0 raw0 opened0 rfl
      have her_g : (raw0.substPath p0).get a = some (Def.trm a r_a).erase := by
        rw [← her0, Defs.erase_get, hg]; rfl
      rw [PDot.Source.Defs.substPath, Defs.get_subst_source] at her_g
      cases hraw : raw0.get a with
      | none => rw [hraw] at her_g; cases her_g
      | some d0 =>
          rw [hraw] at her_g
          simp only [Option.map, Option.some.injEq] at her_g
          cases d0 with
          | typ _ _ => simp [PDot.Source.Def.subst, Def.erase] at her_g
          | trm b r0 =>
              simp only [PDot.Source.Def.subst, Def.erase, PDot.Source.Def.trm.injEq] at her_g
              rcases her_g with ⟨rfl, hr0⟩
              have hstep : PDot.Source.LStep σ.erase (.defp (.sel p0 b)) r_a.toARhs.erase := by
                rw [Rhs.toARhs_erase]; exact .sel_v hlp0 hraw hr0
              refine ⟨hstep, fun T1 raw1 opened1 heq => ?_⟩
              obtain ⟨F, _, hd⟩ := hop0.fieldMember_of_get hg
              cases hd with
              | path _ => cases heq
              | all _ _ => cases heq
              | new _ her1 hop1 =>
                  simp only [Rhs.toARhs, ARhs.obj.injEq] at heq
                  rcases heq with ⟨rfl, rfl, rfl⟩
                  exact ⟨her1, hop1⟩

theorem StoreTy.alookups_erase {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ)
    {r1 r2 : ARhs s} (h : ALookups σ r1 r2) :
    PDot.Source.Lookups σ.erase r1.erase r2.erase := by
  induction h with
  | refl => exact .refl
  | step hs _ ih =>
      cases hs with
      | var_new hg => exact .step (hst.alstep_ok (.var_new hg)).1 ih
      | var_lam hg => exact .step (hst.alstep_ok (.var_lam hg)).1 ih
      | sel_p hs0 => exact .step (hst.alstep_ok (.sel_p hs0)).1 ih
      | sel_v hs0 hg => exact .step (hst.alstep_ok (.sel_v hs0 hg)).1 ih

/-- Runtime term typing `Γ ⊢_run t : T`: extends static `TypedTm` with runtime callee coercions
(`CoTy true`), runtime coerced-lambda applications (`appLam`), and runtime type equivalence (`tyEq`). -/
inductive RTypedTm : {s : Sig} → Ctx s → Tm s → Ty s → Prop where
  | val {Γ : Ctx s} {v : Val s} {P T : Ty s} {c : Co (s,x) 0} :
      TypedVal Γ v P →
      CoTy false (Γ.cons P true) CoEnv.empty (some (.var .here)) c (.path (.var .here)) T.weaken →
      RTypedTm Γ (.val v c) T
  | app {Γ : Ctx s} {p q : Path s} {cP cQ : Co s 0} {S : Ty s} {T : Ty (s,x)} :
      CoTy true Γ CoEnv.empty (some p) cP (.path p) (.all S T) →
      CoTy false Γ CoEnv.empty (some q) cQ (.path q) S →
      RTypedTm Γ (.app p cP q cQ) (T.substPath q)
  | appLam {Γ : Ctx s} {p q : Path s} {S0 : Ty s} {t0 : Tm (s,x)} {T0 : Ty (s,x)}
      {cF : Co s 0} {U : Ty s} {V : Ty (s,x)} {cQ : Co s 0} :
      TypedTm (Γ.cons S0 false) t0 T0 →
      CoTy true Γ CoEnv.empty none cF (.ty (.all S0 T0)) (.all U V) →
      CoTy false Γ CoEnv.empty (some q) cQ (.path q) U →
      RTypedTm Γ (.appLam p S0 t0 cF q cQ) (V.substPath q)
  | lett {Γ : Ctx s} {t : Tm s} {T U : Ty s} {u : Tm (s,x)} :
      RTypedTm Γ t T →
      TypedTm (Γ.cons T false) u U.weaken →
      RTypedTm Γ (.lett t u) U
  | path {Γ : Ctx s} {p : Path s} {c : Co s 0} {T : Ty s} :
      CoTy false Γ CoEnv.empty (some p) c (.path p) T →
      RTypedTm Γ (.path p c) T
  | cast {Γ : Ctx s} {t : Tm s} {S T : Ty s} {c : Co s 0} :
      RTypedTm Γ t S →
      CoTy false Γ CoEnv.empty none c (.ty S) T →
      RTypedTm Γ (.cast t c) T
  | tyEq {Γ : Ctx s} {t : Tm s} {S T : Ty s} :
      RTypedTm Γ t S → TyEq Γ S T → RTypedTm Γ t T

theorem TypedTm.toRT {Γ : Ctx s} {t : Tm s} {T : Ty s} : TypedTm Γ t T → RTypedTm Γ t T
  | .val hv hc => .val hv hc
  | .app hP hQ => .app hP.toRT hQ
  | .lett ht hu => .lett ht.toRT hu
  | .path hP => .path hP
  | .cast ht hc => .cast ht.toRT hc

/-- Static terms contain no runtime `appLam` nodes. -/
inductive Tm.NoAppLam : {s : Sig} → Tm s → Prop where
  | val : Tm.NoAppLam (.val v c)
  | app : Tm.NoAppLam (.app p cP q cQ)
  | path : Tm.NoAppLam (.path p c)
  | lett : Tm.NoAppLam t → Tm.NoAppLam u → Tm.NoAppLam (.lett t u)
  | cast : Tm.NoAppLam t → Tm.NoAppLam (.cast t c)

theorem TypedTm.noAppLam {Γ : Ctx s} {t : Tm s} {T : Ty s} : TypedTm Γ t T → t.NoAppLam
  | .val _ _ => .val
  | .app _ _ => .app
  | .path _ => .path
  | .lett ht hu => .lett ht.noAppLam hu.noAppLam
  | .cast ht _ => .cast ht.noAppLam

mutual

theorem Co.rename_id : ∀ (c : Co s n), c.rename Rename.id = c
  | .id => rfl
  | .var _ => rfl
  | .both c1 c2 => by simp only [Co.rename, Co.rename_id c1, Co.rename_id c2]
  | .distBoth c1 c2 => by simp only [Co.rename, Co.rename_id c1, Co.rename_id c2]
  | .fldI p _ Q => by simp only [Co.rename, Path.rename_id, Co.rename_id Q]
  | .sngl k c => by simp only [Co.rename, Co.rename_id k, Co.rename_id c]
  | .snoc c e => by simp only [Co.rename, Co.rename_id c, Elem.rename_id e]

theorem Elem.rename_id : ∀ (e : Elem s n), e.rename Rename.id = e
  | .top | .bot | .unfold | .unfoldFree | .fold | .andL | .andR | .inl | .inr
  | .distL | .prj _ | .outC _ | .cvar _ => rfl
  | .pair c d => by simp only [Elem.rename, Co.rename_id c, Co.rename_id d]
  | .case c d => by simp only [Elem.rename, Co.rename_id c, Co.rename_id d]
  | .typ _ c d => by simp only [Elem.rename, Co.rename_id c, Co.rename_id d]
  | .dn _ c d => by simp only [Elem.rename, Co.rename_id c, Co.rename_id d]
  | .fld _ c => by simp only [Elem.rename, Co.rename_id c]
  | .selS _ c => by simp only [Elem.rename, Co.rename_id c]
  | .up _ c => by simp only [Elem.rename, Co.rename_id c]
  | .inC _ c => by simp only [Elem.rename, Co.rename_id c]
  | .conv c => by simp only [Elem.rename, Co.rename_id c]
  | .fix c => by simp only [Elem.rename, Co.rename_id c]
  | .all c d => by simp only [Elem.rename, Rename.lift_id, Co.rename_id c, Co.rename_id d]
  | .mu c => by simp only [Elem.rename, Rename.lift_id, Co.rename_id c]

end

mutual

theorem Tm.rename_id : ∀ (t : Tm s), t.rename Rename.id = t
  | .val v c => by simp only [Tm.rename, Rename.lift_id, Val.rename_id v, Co.rename_id c]
  | .app p cP q cQ => by simp only [Tm.rename, Path.rename_id, Co.rename_id cP, Co.rename_id cQ]
  | .appLam p S0 t0 cF q cQ => by
      simp only [Tm.rename, Rename.lift_id, Path.rename_id, Ty.rename_id,
        Tm.rename_id t0, Co.rename_id cF, Co.rename_id cQ]
  | .lett t u => by simp only [Tm.rename, Rename.lift_id, Tm.rename_id t, Tm.rename_id u]
  | .path p c => by simp only [Tm.rename, Path.rename_id, Co.rename_id c]
  | .cast t c => by simp only [Tm.rename, Tm.rename_id t, Co.rename_id c]

theorem Val.rename_id : ∀ (v : Val s), v.rename Rename.id = v
  | .new T ds => by simp only [Val.rename, Rename.lift_id, Ty.rename_id, Defs.rename_id ds]
  | .lam S t => by simp only [Val.rename, Rename.lift_id, Ty.rename_id, Tm.rename_id t]

theorem Def.rename_id : ∀ (d : Def s), d.rename Rename.id = d
  | .typ _ T => by simp only [Def.rename, Ty.rename_id]
  | .trm _ r => by simp only [Def.rename, Rhs.rename_id r]

theorem Defs.rename_id : ∀ (ds : Defs s), ds.rename Rename.id = ds
  | .nil => rfl
  | .cons ds d => by simp only [Defs.rename, Defs.rename_id ds, Def.rename_id d]

theorem Rhs.rename_id : ∀ (r : Rhs s), r.rename Rename.id = r
  | .defp p c => by simp only [Rhs.rename, Path.rename_id, Co.rename_id c]
  | .deflam S t c => by simp only [Rhs.rename, Rename.lift_id, Ty.rename_id, Tm.rename_id t, Co.rename_id c]
  | .defnew T raw opened => by
      simp only [Rhs.rename, Rename.lift_id, Ty.rename_id, PDot.Source.Defs.rename_id, Defs.rename_id opened]

end

theorem Tm.NoAppLam.rename {s1 s2 : Sig} {t : Tm s1} (h : t.NoAppLam) (ρ : Rename s1 s2) :
    (t.rename ρ).NoAppLam := by
  induction h generalizing s2 with
  | val => exact .val
  | app => exact .app
  | path => exact .path
  | lett _ _ ih1 ih2 => exact .lett (ih1 ρ) (ih2 ρ.lift)
  | cast _ ih => exact .cast (ih ρ)

/-- Every runtime `appLam p S0 t0 _ q _` node in `t` originates from a coerced lookup of `p` in `σ`. -/
def AppLamOk (σ : AStore s) : Tm s → Prop
  | .val _ _ | .app _ _ _ _ | .path _ _ => True
  | .appLam p S0 t0 _ _ _ => ∃ c_lam, ALookups σ (.path p) (.lam S0 t0 c_lam)
  | .lett t u => AppLamOk σ t ∧ u.NoAppLam
  | .cast t _ => AppLamOk σ t

theorem AppLamOk.of_noAppLam {σ : AStore s} {t : Tm s} (h : t.NoAppLam) : AppLamOk σ t := by
  induction h with
  | val | app | path => trivial
  | lett _ hu ih1 _ => exact ⟨ih1, hu⟩
  | cast _ ih => exact ih

/-- Coerced configuration `⟨σ, t⟩`. -/
structure CoConf where
  s : Sig
  store : AStore s
  tm : Tm s

def CoConf.erase (c : CoConf) : PDot.Source.Conf :=
  ⟨c.s, c.store.erase, c.tm.erase⟩

/-- Coerced normal forms (answers): coerced values `v ▷_x c` and coerced paths `p ▷ c`. -/
inductive CoAnswer : Tm s → Prop where
  | val : CoAnswer (.val v c)
  | path : CoAnswer (.path p c)

/-- Coerced small-step operational semantics `⟨σ, t⟩ ⟶[ρ, sil] ⟨σ', t'⟩` of `CoPDotSimp`:
`sil = true` marks a silent coercion/cast/peeling step (erasing to identity); `sil = false` marks
a real computational step (`letVal`, `letPath`, `lamBeta`) matching unmodified `PDot.Source.Red` 1-to-1. -/
inductive CoRed : (c1 c2 : CoConf) → Rename c1.s c2.s → Bool → Prop where
  | letCtx {s s' : Sig} {σ : AStore s} {σ' : AStore s'} {t0 : Tm s} {t0' : Tm s'}
      {u : Tm (s,x)} {ρ : Rename s s'} {sil : Bool} :
      CoRed ⟨s, σ, t0⟩ ⟨s', σ', t0'⟩ ρ sil →
      CoRed ⟨s, σ, .lett t0 u⟩ ⟨s', σ', .lett t0' (u.rename ρ.lift)⟩ ρ sil
  | castCtx {s s' : Sig} {σ : AStore s} {σ' : AStore s'} {t0 : Tm s} {t0' : Tm s'}
      {c : Co s 0} {ρ : Rename s s'} {sil : Bool} :
      CoRed ⟨s, σ, t0⟩ ⟨s', σ', t0'⟩ ρ sil →
      CoRed ⟨s, σ, .cast t0 c⟩ ⟨s', σ', .cast t0' (c.rename ρ)⟩ ρ sil
  | castVal {s : Sig} {σ : AStore s} {v : Val s} {c0 : Co (s,x) 0} {c : Co s 0} :
      CoRed ⟨s, σ, .cast (.val v c0) c⟩ ⟨s, σ, .val v (c0.append c.weaken)⟩ Rename.id true
  | castPath {s : Sig} {σ : AStore s} {p : Path s} {c0 c : Co s 0} :
      CoRed ⟨s, σ, .cast (.path p c0) c⟩ ⟨s, σ, .path p (c0.append c)⟩ Rename.id true
  | letVal {s : Sig} {σ : AStore s} {v : Val s} {c0 : Co (s,x) 0} {u : Tm (s,x)} :
      CoRed ⟨s, σ, .lett (.val v c0) u⟩ ⟨(s,x), .cons σ v, u.csubst (CoSub.narrow c0)⟩ Rename.succ false
  | letPath {s : Sig} {σ : AStore s} {p : Path s} {c0 : Co s 0} {u : Tm (s,x)} :
      CoRed ⟨s, σ, .lett (.path p c0) u⟩ ⟨s, σ, u.csubst (CoSub.one p c0)⟩ Rename.id false
  | appCo {s : Sig} {σ : AStore s} {p q : Path s} {cP cP' cQ : Co s 0} :
      Step cP cP' →
      CoRed ⟨s, σ, .app p cP q cQ⟩ ⟨s, σ, .app p cP' q cQ⟩ Rename.id true
  | appAll {s : Sig} {σ : AStore s} {p q : Path s} {c d1 cQ : Co s 0} {d2 : Co (s,x) 0} :
      NF c →
      CoRed ⟨s, σ, .app p (.snoc c (.all d1 d2)) q cQ⟩
        ⟨s, σ, .cast (.app p c q (cQ.append d1)) (d2.csubst (CoSub.one q cQ))⟩ Rename.id true
  | appLookup {s : Sig} {σ : AStore s} {p q : Path s} {b cQ c_lam : Co s 0}
      {S0 : Ty s} {t0 : Tm (s,x)} :
      Base b →
      ALookups σ (.path p) (.lam S0 t0 c_lam) →
      CoRed ⟨s, σ, .app p b q cQ⟩
        ⟨s, σ, .appLam p S0 t0 c_lam q cQ⟩ Rename.id true
  | lamCo {s : Sig} {σ : AStore s} {p q : Path s} {S0 : Ty s} {t0 : Tm (s,x)}
      {cF cF' cQ : Co s 0} :
      Step cF cF' →
      CoRed ⟨s, σ, .appLam p S0 t0 cF q cQ⟩ ⟨s, σ, .appLam p S0 t0 cF' q cQ⟩ Rename.id true
  | lamAll {s : Sig} {σ : AStore s} {p q : Path s} {S0 : Ty s} {t0 : Tm (s,x)}
      {c d1 cQ : Co s 0} {d2 : Co (s,x) 0} :
      NF c →
      CoRed ⟨s, σ, .appLam p S0 t0 (.snoc c (.all d1 d2)) q cQ⟩
        ⟨s, σ, .cast (.appLam p S0 t0 c q (cQ.append d1)) (d2.csubst (CoSub.one q cQ))⟩ Rename.id true
  | lamBeta {s : Sig} {σ : AStore s} {p q : Path s} {S0 : Ty s} {t0 : Tm (s,x)} {cQ : Co s 0} :
      CoRed ⟨s, σ, .appLam p S0 t0 .id q cQ⟩ ⟨s, σ, t0.csubst (CoSub.one q cQ)⟩ Rename.id false

/-- Multi-step coerced reduction `c1 ⟶* c2`. -/
inductive CoReds : CoConf → CoConf → Prop where
  | refl : CoReds c c
  | step : CoRed c1 c2 ρ sil → CoReds c2 c3 → CoReds c1 c3

theorem CoReds.trans {c1 c2 c3 : CoConf} (h1 : CoReds c1 c2) (h2 : CoReds c2 c3) : CoReds c1 c3 := by
  induction h1 with
  | refl => exact h2
  | step hr _ ih => exact .step hr (ih h2)

/-- Zero or more silent coerced steps on a fixed store `σ`. -/
inductive SilentReds (σ : AStore s) : Tm s → Tm s → Prop where
  | refl : SilentReds σ t t
  | step : CoRed ⟨s, σ, t1⟩ ⟨s, σ, t2⟩ Rename.id true → SilentReds σ t2 t3 → SilentReds σ t1 t3

theorem SilentReds.trans {σ : AStore s} {t1 t2 t3 : Tm s}
    (h1 : SilentReds σ t1 t2) (h2 : SilentReds σ t2 t3) : SilentReds σ t1 t3 := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact .step h (ih h2)

theorem SilentReds.toCoReds {σ : AStore s} {t1 t2 : Tm s} (h : SilentReds σ t1 t2) :
    CoReds ⟨s, σ, t1⟩ ⟨s, σ, t2⟩ := by
  induction h with
  | refl => exact .refl
  | step h _ ih => exact .step h ih

theorem CoAnswer.no_red {s : Sig} {σ : AStore s} {t : Tm s} {c2 : CoConf} {ρ : Rename s c2.s} {sil : Bool}
    (ha : CoAnswer t) (hr : CoRed ⟨s, σ, t⟩ c2 ρ sil) : False := by
  cases ha <;> cases hr

/-- Determinism of coerced small-step reduction `CoRed`. -/
theorem CoRed.det {c1 c2 c3 : CoConf} {ρ1 : Rename c1.s c2.s} {ρ2 : Rename c1.s c3.s} {sil1 sil2 : Bool}
    (h1 : CoRed c1 c2 ρ1 sil1) (h2 : CoRed c1 c3 ρ2 sil2) : c2 = c3 ∧ HEq ρ1 ρ2 ∧ sil1 = sil2 := by
  induction h1 generalizing c3 sil2 with
  | letCtx h1 ih =>
      cases h2 with
      | letCtx h2 =>
          obtain ⟨hc, hr, rfl⟩ := ih h2
          cases hc; cases hr; exact ⟨rfl, HEq.rfl, rfl⟩
      | letVal => cases h1
      | letPath => cases h1
  | castCtx h1 ih =>
      cases h2 with
      | castCtx h2 =>
          obtain ⟨hc, hr, rfl⟩ := ih h2
          cases hc; cases hr; exact ⟨rfl, HEq.rfl, rfl⟩
      | castVal => cases h1
      | castPath => cases h1
  | castVal =>
      cases h2 with
      | castCtx h2 => cases h2
      | castVal => exact ⟨rfl, HEq.rfl, rfl⟩
  | castPath =>
      cases h2 with
      | castCtx h2 => cases h2
      | castPath => exact ⟨rfl, HEq.rfl, rfl⟩
  | letVal =>
      cases h2 with
      | letCtx h2 => cases h2
      | letVal => exact ⟨rfl, HEq.rfl, rfl⟩
  | letPath =>
      cases h2 with
      | letCtx h2 => cases h2
      | letPath => exact ⟨rfl, HEq.rfl, rfl⟩
  | appCo st1 =>
      cases h2 with
      | appCo st2 => rw [Step.det st1 st2]; exact ⟨rfl, HEq.rfl, rfl⟩
      | appAll hn => exact ((NF.all hn).not_step st1).elim
      | appLookup hb _ => exact (hb.not_step st1).elim
  | appAll hn =>
      cases h2 with
      | appCo st2 => exact ((NF.all hn).not_step st2).elim
      | appAll _ => exact ⟨rfl, HEq.rfl, rfl⟩
      | appLookup hb _ => cases hb
  | appLookup hb1 hl1 =>
      cases h2 with
      | appCo st2 => exact (hb1.not_step st2).elim
      | appAll _ => cases hb1
      | appLookup _ hl2 =>
          obtain ⟨rfl, rfl, rfl⟩ := ALookups.lam_unique hl1 hl2
          exact ⟨rfl, HEq.rfl, rfl⟩
  | lamCo st1 =>
      cases h2 with
      | lamCo st2 => rw [Step.det st1 st2]; exact ⟨rfl, HEq.rfl, rfl⟩
      | lamAll hn => exact ((NF.all hn).not_step st1).elim
      | lamBeta => cases st1
  | lamAll hn =>
      cases h2 with
      | lamCo st2 => exact ((NF.all hn).not_step st2).elim
      | lamAll _ => exact ⟨rfl, HEq.rfl, rfl⟩
  | lamBeta =>
      cases h2 with
      | lamCo st2 => cases st2
      | lamBeta => exact ⟨rfl, HEq.rfl, rfl⟩

/-- Well-typed coerced runtime configuration invariant. -/
structure ConfTy (c : CoConf) (Γ : Ctx c.s) (T : Ty c.s) : Prop where
  storeTy : StoreTy c.store Γ
  tmTy : RTypedTm Γ c.tm T
  appLamOk : AppLamOk c.store c.tm

/-! ## 9. Coerced Preservation, Progress, Erasure Simulation, and Silent-Step Termination -/

private theorem RTypedTm.inv_val {Γ : Ctx s} {v : Val s} {c0 : Co (s,x) 0} {A : Ty s}
    (h : RTypedTm Γ (.val v c0) A) :
    ∃ P, TypedVal Γ v P ∧
      CoTy false (Γ.cons P true) CoEnv.empty (some (.var .here)) c0 (.path (.var .here)) A.weaken := by
  generalize ht_eq : Tm.val v c0 = t at h
  induction h with
  | val hv hc0 => cases ht_eq; exact ⟨_, hv, hc0⟩
  | tyEq _ hte ih =>
      obtain ⟨P, hv, hc0⟩ := ih ht_eq
      have hbm : BareMap Γ (Γ.cons P true) (PathSubst.ofRename Rename.succ) :=
        BareMap.ofRename (fun _ hx => ⟨hx, rfl⟩)
      have hte' := hte.bareMap hbm
      rw [Ty.subst_ofRename, Ty.subst_ofRename] at hte'
      exact ⟨P, hv, .tyEq hc0 hte'⟩
  | app _ _ | appLam _ _ _ | lett _ _ | path _ | cast _ _ => cases ht_eq

private theorem RTypedTm.inv_path {Γ : Ctx s} {p : Path s} {c0 : Co s 0} {A : Ty s}
    (h : RTypedTm Γ (.path p c0) A) :
    CoTy false Γ CoEnv.empty (some p) c0 (.path p) A := by
  generalize ht_eq : Tm.path p c0 = t at h
  induction h with
  | path hP => cases ht_eq; exact hP
  | tyEq _ hte ih => exact .tyEq (ih ht_eq) hte
  | val _ _ | app _ _ | appLam _ _ _ | lett _ _ | cast _ _ => cases ht_eq

private theorem RTypedTm.inv_lett {Γ : Ctx s} {t0 : Tm s} {u : Tm (s,x)} {A : Ty s}
    (h : RTypedTm Γ (.lett t0 u) A) : ∃ T0, RTypedTm Γ t0 T0 := by
  generalize ht_eq : Tm.lett t0 u = t at h
  induction h with
  | lett ht0 _ => cases ht_eq; exact ⟨_, ht0⟩
  | tyEq _ _ ih => exact ih ht_eq
  | val _ _ | app _ _ | appLam _ _ _ | path _ | cast _ _ => cases ht_eq

private theorem RTypedTm.inv_cast {Γ : Ctx s} {t0 : Tm s} {c0 : Co s 0} {A : Ty s}
    (h : RTypedTm Γ (.cast t0 c0) A) : ∃ S, RTypedTm Γ t0 S := by
  generalize ht_eq : Tm.cast t0 c0 = t at h
  induction h with
  | cast ht0 _ => cases ht_eq; exact ⟨_, ht0⟩
  | tyEq _ _ ih => exact ih ht_eq
  | val _ _ | app _ _ | appLam _ _ _ | lett _ _ | path _ => cases ht_eq

/-- Single-step Preservation for coerced `CoPDotSimp` reduction `CoRed`. -/
theorem CoRed.preservation {c1 c2 : CoConf} {ρ : Rename c1.s c2.s} {sil : Bool}
    (hr : CoRed c1 c2 ρ sil) {Γ : Ctx c1.s} {T : Ty c1.s} (hct : ConfTy c1 Γ T) :
    ∃ Γ' : Ctx c2.s,
      ConfTy c2 Γ' (T.rename ρ) ∧
      (∀ x, Γ'.lookup (ρ.var x) = (Γ.lookup x).rename ρ) ∧
      (∀ x, Γ.bare x = true → Γ'.bare (ρ.var x) = true) := by
  cases c1 with | mk s σ t =>
  rcases hct with ⟨hst, htm, hok⟩
  dsimp only at hst htm hok
  induction htm generalizing c2 with
  | val _ _ => cases hr
  | path _ => cases hr
  | @tyEq _ _ _ _ hte ih =>
      obtain ⟨Γ', ⟨hst', htm', hok'⟩, hlu', hb'⟩ := ih hr hok
      have hbm : BareMap Γ Γ' (PathSubst.ofRename ρ) := by
        intro x hbx
        exact ⟨ρ.var x, rfl, hb' x hbx, by rw [Ty.subst_ofRename]; exact hlu' x⟩
      have hte' := hte.bareMap hbm
      rw [Ty.subst_ofRename, Ty.subst_ofRename] at hte'
      exact ⟨Γ', ⟨hst', .tyEq htm' hte', hok'⟩, hlu', hb'⟩
  | @cast t0 S T' c0 ht0 hc ih =>
      cases hr with
      | castCtx hr0 =>
          obtain ⟨Γ', ⟨hst', ht0', hok'⟩, hlu', hb'⟩ := ih hr0 hok
          have hc' := hc.rename (ctx_of_rename hlu' hb')
          rw [CoEnv.empty_rename_eq] at hc'
          exact ⟨Γ', ⟨hst', .cast ht0' hc', hok'⟩, hlu', hb'⟩
      | castVal =>
          obtain ⟨P, hv, hc_val⟩ := ht0.inv_val
          have hc' : CoTy false (Γ.cons P true) CoEnv.empty (some (.var .here)) c0.weaken
              (.ty S.weaken) T'.weaken := by
            have h := hc.weaken P true
            rw [CoEnv.empty_weaken_eq] at h
            exact h.subj_mono (.inl rfl)
          refine ⟨Γ, ⟨hst, ?_, trivial⟩, fun _ => (Ty.rename_id _).symm, fun _ hx => hx⟩
          rw [Ty.rename_id]
          exact .val hv (hc_val.append hc')
      | castPath =>
          have hP := ht0.inv_path
          refine ⟨Γ, ⟨hst, ?_, trivial⟩, fun _ => (Ty.rename_id _).symm, fun _ hx => hx⟩
          rw [Ty.rename_id]
          exact .path (hP.append (hc.subj_mono (.inl rfl)))
  | @lett t0 T0 U u ht0 hu ih =>
      cases hr with
      | letCtx hr0 =>
          obtain ⟨Γ', ⟨hst', ht0', hok0'⟩, hlu', hb'⟩ := ih hr0 hok.1
          have hu' := hu.rename (Ctx.cons_lookup_rename hlu' T0 false) (Ctx.cons_bare_rename hb' T0 false)
          rw [Ty.weaken_rename] at hu'
          exact ⟨Γ', ⟨hst', .lett ht0' hu', ⟨hok0', hok.2.rename _⟩⟩, hlu', hb'⟩
      | letVal =>
          obtain ⟨P, hv, hc_val⟩ := ht0.inv_val
          have hu' := hu.narrow hc_val
          exact ⟨Γ.cons P true, ⟨.cons hst hv, hu'.toRT, AppLamOk.of_noAppLam hu'.noAppLam⟩,
            fun _ => rfl, fun _ hx => hx⟩
      | letPath =>
          have hu' := hu.inst ht0.inv_path
          rw [Ty.weaken_substPath] at hu'
          refine ⟨Γ, ⟨hst, ?_, AppLamOk.of_noAppLam hu'.noAppLam⟩,
            fun _ => (Ty.rename_id _).symm, fun _ hx => hx⟩
          rw [Ty.rename_id]; exact hu'.toRT
  | @app p q cP cQ S T' hP hQ =>
      cases hr with
      | appCo st =>
          refine ⟨Γ, ⟨hst, ?_, trivial⟩, fun _ => (Ty.rename_id _).symm, fun _ hx => hx⟩
          rw [Ty.rename_id]
          exact .app (st.preservation hst.wf hP) hQ
      | @appAll _ _ _ _ c1 d1 _ d2 _ =>
          obtain ⟨S1, T1, hc1, hd1, hd2⟩ := hP.inv_all
          have hQ1 : CoTy false Γ CoEnv.empty (some q) (cQ.append d1) (.path q) S1 :=
            hQ.append (hd1.subj_mono (.inl rfl))
          have hd2' := hd2.csubst (CoSub.Ok.one hQ)
          rw [CoEnv.empty_psubst_eq] at hd2'
          refine ⟨Γ, ⟨hst, ?_, trivial⟩, fun _ => (Ty.rename_id _).symm, fun _ hx => hx⟩
          rw [Ty.rename_id]
          exact .cast (.app hc1 hQ1) hd2'
      | @appLookup _ _ _ _ _ _ c_lam S0 t0 hb hl =>
          cases Base.of_wf hst.wf hb hP with
          | node r U hs hn0 _ hte =>
              obtain ⟨U0, V0, rfl, hteU, hteV⟩ := hte.inv_all
              obtain ⟨S0', t0', T0', c_lam', hal', _, ht0', hclam'⟩ := (hst.nodeAt_alstep hn0).2 U0 V0 rfl
              have hl' : ALookups σ (.path p) (.lam S0' t0' c_lam') :=
                (hst.aliasStar_to_alookups hs).trans (.step hal' .refl)
              obtain ⟨rfl, rfl, rfl⟩ := ALookups.lam_unique hl hl'
              have hcF : CoTy true Γ CoEnv.empty none c_lam (.ty (.all S0 T0')) (.all S T') :=
                .tyEq hclam'.toRT (.all hteU hteV)
              refine ⟨Γ, ⟨hst, ?_, ⟨c_lam, hl⟩⟩, fun _ => (Ty.rename_id _).symm, fun _ hx => hx⟩
              rw [Ty.rename_id]
              exact .appLam ht0' hcF hQ
          | comp r _ _ _ _ hr hcomp hte =>
              obtain ⟨_, _, h, _, _⟩ := hte.inv_all; subst h
              rcases Record.comp_shape (hr.subst (PathSubst.one r)) hcomp with
                ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
          | sngl _ _ hte => obtain ⟨_, _, h, _, _⟩ := hte.inv_all; cases h
  | @appLam p q S0 t0 T0 cF U V cQ ht0 hcF hQ =>
      cases hr with
      | lamCo st =>
          have hcF' := st.preservation_all hst.wf hcF
          refine ⟨Γ, ⟨hst, ?_, hok⟩, fun _ => (Ty.rename_id _).symm, fun _ hx => hx⟩
          rw [Ty.rename_id]
          exact .appLam ht0 hcF' hQ
      | @lamAll _ _ _ _ _ _ c1 d1 _ d2 _ =>
          obtain ⟨S1, T1, hc1, hd1, hd2⟩ := hcF.inv_all
          have hQ1 : CoTy false Γ CoEnv.empty (some q) (cQ.append d1) (.path q) S1 :=
            hQ.append (hd1.subj_mono (.inl rfl))
          have hd2' := hd2.csubst (CoSub.Ok.one hQ)
          rw [CoEnv.empty_psubst_eq] at hd2'
          refine ⟨Γ, ⟨hst, ?_, hok⟩, fun _ => (Ty.rename_id _).symm, fun _ hx => hx⟩
          rw [Ty.rename_id]
          exact .cast (.appLam ht0 hc1 hQ1) hd2'
      | lamBeta =>
          rcases NF.of_all_id .id hcF with ⟨_, hte⟩ | ⟨_, _, _, heq, _⟩
          · obtain ⟨_, _, hEq, hteS, hteT⟩ := hte.inv_all
            cases hEq
            have ht1 := ht0.inst (.tyEq hQ hteS.symm)
            refine ⟨Γ, ⟨hst, ?_, AppLamOk.of_noAppLam ht1.noAppLam⟩,
              fun _ => (Ty.rename_id _).symm, fun _ hx => hx⟩
            rw [Ty.rename_id]
            exact .tyEq ht1.toRT (TyEq.substPath_both hteT .refl)
          · cases heq

/-- Single-step Progress for coerced `CoPDotSimp` configurations (with `PathSafe` on path answers). -/
theorem CoRed.progress {c : CoConf} {Γ : Ctx c.s} {T : Ty c.s} (hct : ConfTy c Γ T) :
    (∃ v c0, c.tm = .val v c0) ∨
    (∃ p c0, c.tm = .path p c0 ∧ PDot.Source.PathSafe c.store.erase p) ∨
    (∃ c' ρ sil, CoRed c c' ρ sil) := by
  cases c with | mk s σ t =>
  rcases hct with ⟨hst, htm, hok⟩
  dsimp only at hst htm hok
  induction htm with
  | val _ _ => exact .inl ⟨_, _, rfl⟩
  | path hP => exact .inr (.inl ⟨_, _, rfl, hst.path_safe hP⟩)
  | tyEq _ _ ih => exact ih hok
  | cast _ _ ih =>
      rcases ih hok with ⟨v, c1, h1⟩ | ⟨p, c1, h1, _⟩ | ⟨c', ρ, sil, hr⟩
      · dsimp only at h1; rw [h1]; exact .inr (.inr ⟨_, _, _, .castVal⟩)
      · dsimp only at h1; rw [h1]; exact .inr (.inr ⟨_, _, _, .castPath⟩)
      · exact .inr (.inr ⟨_, _, _, .castCtx hr⟩)
  | lett _ _ ih =>
      rcases ih hok.1 with ⟨v, c1, h1⟩ | ⟨p, c1, h1, _⟩ | ⟨c', ρ, sil, hr⟩
      · dsimp only at h1; rw [h1]; exact .inr (.inr ⟨_, _, _, .letVal⟩)
      · dsimp only at h1; rw [h1]; exact .inr (.inr ⟨_, _, _, .letPath⟩)
      · exact .inr (.inr ⟨_, _, _, .letCtx hr⟩)
  | @app p q _ cQ _ _ hP _ =>
      rcases Step.progress hst.wf hP with hnf | ⟨cP', st⟩
      · rcases NF.of_all hnf hP with hb | ⟨c1, d1, d2, rfl, hn1⟩
        · cases Base.of_wf hst.wf hb hP with
          | node r U hs hn0 _ hte =>
              obtain ⟨U0, V0, rfl, _, _⟩ := hte.inv_all
              obtain ⟨S0, t0, _, c_lam, hal, _, _, _⟩ := (hst.nodeAt_alstep hn0).2 U0 V0 rfl
              have hl : ALookups σ (.path p) (.lam S0 t0 c_lam) :=
                (hst.aliasStar_to_alookups hs).trans (.step hal .refl)
              exact .inr (.inr ⟨_, _, _, .appLookup hb hl⟩)
          | comp r _ _ _ _ hr hcomp hte =>
              obtain ⟨_, _, h, _, _⟩ := hte.inv_all; subst h
              rcases Record.comp_shape (hr.subst (PathSubst.one r)) hcomp with
                ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
          | sngl _ _ hte => obtain ⟨_, _, h, _, _⟩ := hte.inv_all; cases h
        · exact .inr (.inr ⟨_, _, _, .appAll hn1⟩)
      · exact .inr (.inr ⟨⟨s, σ, .app p cP' q cQ⟩, Rename.id, true, .appCo st⟩)
  | @appLam p q S0 t0 _ _ _ _ cQ _ hcF _ =>
      rcases Step.progress_all hst.wf hcF with hnf | ⟨cF', st⟩
      · rcases NF.of_all_id hnf hcF with ⟨rfl, _⟩ | ⟨c1, d1, d2, rfl, hn1⟩
        · exact .inr (.inr ⟨_, _, _, .lamBeta⟩)
        · exact .inr (.inr ⟨_, _, _, .lamAll hn1⟩)
      · exact .inr (.inr ⟨⟨s, σ, .appLam p S0 t0 cF' q cQ⟩, Rename.id, true, .lamCo st⟩)

/-- Every silent coerced step leaves the signature, renaming (`Rename.id`), store, and erased
bare term unchanged. -/
theorem CoRed.silent_eq {c1 c2 : CoConf} {ρ : Rename c1.s c2.s}
    (hr : CoRed c1 c2 ρ true) :
    ∃ (_ : c1.s = c2.s), HEq ρ (Rename.id (s := c1.s)) ∧
      HEq c1.store c2.store ∧ HEq c1.tm.erase c2.tm.erase := by
  generalize hsil : true = sil at hr
  induction hr with
  | letCtx hr0 ih =>
      obtain ⟨heq, hrid, hst, htm⟩ := ih hsil
      cases heq; cases hrid; cases hst
      have htm' := eq_of_heq htm
      dsimp only [Tm.erase]
      rw [htm', Tm.erase_rename, Rename.lift_id, PDot.Source.Tm.rename_id]
      exact ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | castCtx hr0 ih =>
      obtain ⟨heq, hrid, hst, htm⟩ := ih hsil
      cases heq; cases hrid; cases hst
      have htm' := eq_of_heq htm
      dsimp only [Tm.erase]
      rw [htm']
      exact ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | castVal | castPath | appCo _ | appAll _ | appLookup _ _ | lamCo _ | lamAll _ =>
      exact ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | letVal | letPath | lamBeta => cases hsil

theorem SilentReds.erase_eq {σ : AStore s} {t1 t2 : Tm s} (h : SilentReds σ t1 t2) :
    t1.erase = t2.erase := by
  induction h with
  | refl => rfl
  | step hr _ ih =>
      obtain ⟨_, _, _, htm⟩ := hr.silent_eq
      exact (eq_of_heq htm).trans ih

/-- Erasure simulation for real (`sil = false`) coerced steps: every non-silent `CoRed` step
erases 1-to-1 to a bare `PDot.Source.Red` step. -/
theorem CoRed.real_erasure {c1 c2 : CoConf} {ρ : Rename c1.s c2.s}
    (hr : CoRed c1 c2 ρ false) {Γ : Ctx c1.s} {T : Ty c1.s} (hct : ConfTy c1 Γ T) :
    PDot.Source.Red c1.erase c2.erase ρ := by
  rcases hct with ⟨hst, htm, hok⟩
  generalize hsil : false = sil at hr
  induction hr with
  | letCtx hr0 ih =>
      dsimp only at hst htm hok
      obtain ⟨_, ht0⟩ := htm.inv_lett
      have hred0 := ih hst ht0 hok.1 hsil
      dsimp only [CoConf.erase, Tm.erase]
      rw [Tm.erase_rename]
      exact .red_let_tgt hred0
  | castCtx hr0 ih =>
      dsimp only at hst htm hok
      obtain ⟨_, ht0⟩ := htm.inv_cast
      exact ih hst ht0 hok hsil
  | castVal | castPath | appCo _ | appAll _ | appLookup _ _ | lamCo _ | lamAll _ => cases hsil
  | letVal =>
      dsimp only [CoConf.erase, Tm.erase, AStore.erase]
      rw [Tm.erase_csubst]
      change PDot.Source.Red ⟨_, _, .lett (.val _) _⟩
        ⟨_, _, PDot.Source.Tm.subst _ (PathSubst.ofRename Rename.id)⟩ Rename.succ
      rw [PDot.Source.Tm.subst_ofRename, PDot.Source.Tm.rename_id]
      exact .red_let_val
  | letPath =>
      dsimp only [CoConf.erase, Tm.erase]
      rw [Tm.erase_csubst]
      exact .red_let_path
  | lamBeta =>
      obtain ⟨c_lam, hl⟩ := hok
      dsimp only [CoConf.erase, Tm.erase]
      rw [Tm.erase_csubst]
      exact .red_app (hst.alookups_erase hl)

private theorem SilentReds.castCtx {s : Sig} {σ : AStore s} {t0 t0' : Tm s} {c : Co s 0}
    (h : SilentReds σ t0 t0') : SilentReds σ (.cast t0 c) (.cast t0' c) := by
  induction h with
  | refl => exact .refl
  | @step t1 t2 t3 hr _ ih =>
      have hcr : CoRed ⟨s, σ, .cast t1 c⟩ ⟨s, σ, .cast t2 c⟩ Rename.id true := by
        have h' := CoRed.castCtx (c := c) hr
        rwa [Co.rename_id] at h'
      exact .step hcr ih

private theorem SilentReds.letCtx {s : Sig} {σ : AStore s} {t0 t0' : Tm s} {u : Tm (s,x)}
    (h : SilentReds σ t0 t0') : SilentReds σ (.lett t0 u) (.lett t0' u) := by
  induction h with
  | refl => exact .refl
  | @step t1 t2 t3 hr _ ih =>
      have hcr : CoRed ⟨s, σ, .lett t1 u⟩ ⟨s, σ, .lett t2 u⟩ Rename.id true := by
        have h' := CoRed.letCtx (u := u) hr
        rw [Rename.lift_id, Tm.rename_id] at h'
        exact h'
      exact .step hcr ih

private theorem SilentReds.appCo {s : Sig} {σ : AStore s} {p q : Path s} {cP cP' cQ : Co s 0}
    (hs : Steps cP cP') : SilentReds σ (.app p cP q cQ) (.app p cP' q cQ) := by
  induction hs with
  | refl => exact .refl
  | step st _ ih => exact .step (.appCo st) ih

private theorem SilentReds.lamCo {s : Sig} {σ : AStore s} {p q : Path s} {S0 : Ty s}
    {t0 : Tm (s,x)} {cF cF' cQ : Co s 0}
    (hs : Steps cF cF') : SilentReds σ (.appLam p S0 t0 cF q cQ) (.appLam p S0 t0 cF' q cQ) := by
  induction hs with
  | refl => exact .refl
  | step st _ ih => exact .step (.lamCo st) ih

/-- Termination of silent steps on `appLam`: every well-typed `appLam` reaches a real `lamBeta`
step after finitely many silent coerced steps. -/
private theorem silent_appLam_nf {s : Sig} {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ)
    {p q : Path s} {S0 : Ty s} {t0 : Tm (s,x)} {T0 : Ty (s,x)}
    (ht0 : TypedTm (Γ.cons S0 false) t0 T0)
    (hok : ∃ c_lam, ALookups σ (.path p) (.lam S0 t0 c_lam)) :
    ∀ {cF : Co s 0} {U : Ty s} {V : Ty (s,x)} {cQ : Co s 0},
      NF cF →
      CoTy true Γ CoEnv.empty none cF (.ty (.all S0 T0)) (.all U V) →
      CoTy false Γ CoEnv.empty (some q) cQ (.path q) U →
      ∃ (t' : Tm s) (c2 : CoConf) (ρ : Rename s c2.s),
        SilentReds σ (.appLam p S0 t0 cF q cQ) t' ∧ CoRed ⟨s, σ, t'⟩ c2 ρ false
  | .snoc c0 _, U, V, cQ, hnf, hcF, hQ => by
      rcases NF.of_all_id hnf hcF with ⟨heq, _⟩ | ⟨c1, d1, d2, heq, hn1⟩
      · cases heq
      · cases heq
        obtain ⟨S1, T1, hc1, hd1, _⟩ := hcF.inv_all
        have hQ1 : CoTy false Γ CoEnv.empty (some q) (cQ.append d1) (.path q) S1 :=
          hQ.append (hd1.subj_mono (.inl rfl))
        obtain ⟨t1', c2, ρ, hsil, hr⟩ := silent_appLam_nf hst ht0 hok hn1 hc1 hQ1
        let d2' := d2.csubst (CoSub.one q cQ)
        cases c2 with | mk s2 σ2 t2 =>
        exact ⟨.cast t1' d2', ⟨s2, σ2, .cast t2 (d2'.rename ρ)⟩, ρ,
          .step (.lamAll hn1) (SilentReds.castCtx hsil), .castCtx hr⟩
  | .id, _, _, _, _, _, _ => ⟨_, _, _, .refl, .lamBeta⟩
  | .var _, _, _, _, hnf, hcF, _ | .both _ _, _, _, _, hnf, hcF, _
  | .distBoth _ _, _, _, _, hnf, hcF, _ | .fldI _ _ _, _, _, _, hnf, hcF, _
  | .sngl _ _, _, _, _, hnf, hcF, _ => by
      rcases NF.of_all_id hnf hcF with ⟨heq, _⟩ | ⟨_, _, _, heq, _⟩ <;> cases heq

/-- Termination of silent steps on `app` after `cP` is normalized to `NF`. -/
private theorem silent_app_nf {s : Sig} {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ)
    {p q : Path s} :
    ∀ {cP : Co s 0} {S : Ty s} {T : Ty (s,x)} {cQ : Co s 0},
      NF cP →
      CoTy true Γ CoEnv.empty (some p) cP (.path p) (.all S T) →
      CoTy false Γ CoEnv.empty (some q) cQ (.path q) S →
      ∃ (t' : Tm s) (c2 : CoConf) (ρ : Rename s c2.s),
        SilentReds σ (.app p cP q cQ) t' ∧ CoRed ⟨s, σ, t'⟩ c2 ρ false
  | .snoc c0 _, S, T, cQ, hnf, hP, hQ => by
      rcases NF.of_all hnf hP with hb | ⟨c1, d1, d2, heq, hn1⟩
      · cases Base.of_wf hst.wf hb hP with
        | node r U hs hn0 _ hte =>
            obtain ⟨U0, V0, rfl, hteU, hteV⟩ := hte.inv_all
            obtain ⟨S0, t0, T0, c_lam, hal, _, ht0, hclam⟩ := (hst.nodeAt_alstep hn0).2 U0 V0 rfl
            have hl : ALookups σ (.path p) (.lam S0 t0 c_lam) :=
              (hst.aliasStar_to_alookups hs).trans (.step hal .refl)
            have hcF : CoTy true Γ CoEnv.empty none c_lam (.ty (.all S0 T0)) (.all S T) :=
              .tyEq hclam.toRT (.all hteU hteV)
            obtain ⟨cF', hstepsF, hnfF, hcF'⟩ := hcF.normalizes_all hst.wf
            obtain ⟨t', c2, ρ, hsil2, hr⟩ := silent_appLam_nf hst ht0 ⟨c_lam, hl⟩ hnfF hcF' hQ
            exact ⟨t', c2, ρ, .step (.appLookup hb hl) ((SilentReds.lamCo hstepsF).trans hsil2), hr⟩
        | comp r _ _ _ _ hr hcomp hte =>
            obtain ⟨_, _, h, _, _⟩ := hte.inv_all; subst h
            rcases Record.comp_shape (hr.subst (PathSubst.one r)) hcomp with
              ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
        | sngl _ _ hte => obtain ⟨_, _, h, _, _⟩ := hte.inv_all; cases h
      · cases heq
        obtain ⟨S1, T1, hc1, hd1, _⟩ := hP.inv_all
        have hQ1 : CoTy false Γ CoEnv.empty (some q) (cQ.append d1) (.path q) S1 :=
          hQ.append (hd1.subj_mono (.inl rfl))
        obtain ⟨t1', c2, ρ, hsil, hr⟩ := silent_app_nf hst hn1 hc1 hQ1
        let d2' := d2.csubst (CoSub.one q cQ)
        cases c2 with | mk s2 σ2 t2 =>
        exact ⟨.cast t1' d2', ⟨s2, σ2, .cast t2 (d2'.rename ρ)⟩, ρ,
          .step (.appAll hn1) (SilentReds.castCtx hsil), .castCtx hr⟩
  | .id, S, T, cQ, hnf, hP, hQ | .var _, S, T, cQ, hnf, hP, hQ
  | .both _ _, S, T, cQ, hnf, hP, hQ | .distBoth _ _, S, T, cQ, hnf, hP, hQ
  | .fldI _ _ _, S, T, cQ, hnf, hP, hQ | .sngl _ _, S, T, cQ, hnf, hP, hQ => by
      rcases NF.of_all hnf hP with hb | ⟨_, _, _, heq, _⟩
      · cases Base.of_wf hst.wf hb hP with
        | node r U hs hn0 _ hte =>
            obtain ⟨U0, V0, rfl, hteU, hteV⟩ := hte.inv_all
            obtain ⟨S0, t0, T0, c_lam, hal, _, ht0, hclam⟩ := (hst.nodeAt_alstep hn0).2 U0 V0 rfl
            have hl : ALookups σ (.path p) (.lam S0 t0 c_lam) :=
              (hst.aliasStar_to_alookups hs).trans (.step hal .refl)
            have hcF : CoTy true Γ CoEnv.empty none c_lam (.ty (.all S0 T0)) (.all S T) :=
              .tyEq hclam.toRT (.all hteU hteV)
            obtain ⟨cF', hstepsF, hnfF, hcF'⟩ := hcF.normalizes_all hst.wf
            obtain ⟨t', c2, ρ, hsil2, hr⟩ := silent_appLam_nf hst ht0 ⟨c_lam, hl⟩ hnfF hcF' hQ
            exact ⟨t', c2, ρ, .step (.appLookup hb hl) ((SilentReds.lamCo hstepsF).trans hsil2), hr⟩
        | comp r _ _ _ _ hr hcomp hte =>
            obtain ⟨_, _, h, _, _⟩ := hte.inv_all; subst h
            rcases Record.comp_shape (hr.subst (PathSubst.one r)) hcomp with
              ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
        | sngl _ _ hte => obtain ⟨_, _, h, _, _⟩ := hte.inv_all; cases h
      · cases heq

/-- Silent-step termination for coerced `CoPDotSimp`: every well-typed coerced configuration
reaches either a coerced answer (`val` or `path`) or a real (`sil = false`) `CoRed` step in
finitely many silent steps. -/
theorem ConfTy.silent_terminates {s : Sig} {σ : AStore s} {t : Tm s} {Γ : Ctx s} {T : Ty s}
    (hct : ConfTy ⟨s, σ, t⟩ Γ T) :
    (∃ v c0, SilentReds σ t (.val v c0)) ∨
    (∃ p c0, SilentReds σ t (.path p c0) ∧ PDot.Source.PathSafe σ.erase p) ∨
    (∃ (t' : Tm s) (c2 : CoConf) (ρ : Rename s c2.s),
      SilentReds σ t t' ∧ CoRed ⟨s, σ, t'⟩ c2 ρ false) := by
  rcases hct with ⟨hst, htm, hok⟩
  dsimp only at hst htm hok
  induction htm with
  | val _ _ => exact .inl ⟨_, _, .refl⟩
  | path hP => exact .inr (.inl ⟨_, _, .refl, hst.path_safe hP⟩)
  | tyEq _ _ ih => exact ih hok
  | @cast _ _ _ c0 _ _ ih =>
      rcases ih hok with ⟨v, c1, hsil⟩ | ⟨p, c1, hsil, hps⟩ | ⟨t1', c2, ρ, hsil, hr⟩
      · exact .inl ⟨v, c1.append c0.weaken,
          (SilentReds.castCtx hsil).trans (.step .castVal .refl)⟩
      · exact .inr (.inl ⟨p, c1.append c0,
          (SilentReds.castCtx hsil).trans (.step .castPath .refl), hps⟩)
      · cases c2 with | mk s2 σ2 t2 =>
        exact .inr (.inr ⟨.cast t1' c0, ⟨s2, σ2, .cast t2 (c0.rename ρ)⟩, ρ,
          SilentReds.castCtx hsil, .castCtx hr⟩)
  | @lett _ _ _ u _ _ ih =>
      rcases ih hok.1 with ⟨v, c1, hsil⟩ | ⟨p, c1, hsil, _⟩ | ⟨t1', c2, ρ, hsil, hr⟩
      · exact .inr (.inr ⟨.lett (.val v c1) u, ⟨(s,x), .cons σ v, u.csubst (CoSub.narrow c1)⟩,
          Rename.succ, SilentReds.letCtx hsil, .letVal⟩)
      · exact .inr (.inr ⟨.lett (.path p c1) u, ⟨s, σ, u.csubst (CoSub.one p c1)⟩,
          Rename.id, SilentReds.letCtx hsil, .letPath⟩)
      · cases c2 with | mk s2 σ2 t2 =>
        exact .inr (.inr ⟨.lett t1' u, ⟨s2, σ2, .lett t2 (u.rename ρ.lift)⟩, ρ,
          SilentReds.letCtx hsil, .letCtx hr⟩)
  | app hP hQ =>
      obtain ⟨cP', hsteps, hnf, hP'⟩ := hP.normalizes hst.wf
      obtain ⟨t', c2, ρ, hsil2, hr⟩ := silent_app_nf hst hnf hP' hQ
      exact .inr (.inr ⟨t', c2, ρ, (SilentReds.appCo hsteps).trans hsil2, hr⟩)
  | @appLam _ _ _ _ _ _ _ _ _ ht0 hcF hQ =>
      obtain ⟨cF', hsteps, hnf, hcF'⟩ := hcF.normalizes_all hst.wf
      obtain ⟨t', c2, ρ, hsil2, hr⟩ := silent_appLam_nf hst ht0 hok hnf hcF' hQ
      exact .inr (.inr ⟨t', c2, ρ, (SilentReds.lamCo hsteps).trans hsil2, hr⟩)

/-- Preservation across multi-step silent reduction `SilentReds`. -/
theorem SilentReds.preservation {s : Sig} {σ : AStore s} {t1 t2 : Tm s}
    (h : SilentReds σ t1 t2) {Γ : Ctx s} {T : Ty s} (hct : ConfTy ⟨s, σ, t1⟩ Γ T) :
    ConfTy ⟨s, σ, t2⟩ Γ T := by
  induction h with
  | refl => exact hct
  | step hr _ ih =>
      obtain ⟨Γ', hct', hlu', _⟩ := hr.preservation hct
      have hΓeq : Γ' = Γ := by
        cases Γ; cases Γ'
        congr 1
        · funext x; exact (hlu' x).trans (Ty.rename_id _)
        · funext x; exact (hct'.storeTy.allBare x).trans (hct.storeTy.allBare x).symm
      subst hΓeq
      rw [Ty.rename_id] at hct'
      exact ih hct'

/-! ## 10. Coerced Type Safety and Unmodified Bare `pDOT` Safety via Erasure Simulation -/

/-- Type safety for the coerced `CoPDotSimp` calculus itself (`CoReds`). -/
theorem CoReds.safety {a : Tm []} {T : Ty []} (ha : TypedTm Ctx.nil a T)
    {c' : CoConf} (hreds : CoReds ⟨[], .nil, a⟩ c') :
    (∃ v c0, c'.tm = .val v c0) ∨
    (∃ p c0, c'.tm = .path p c0 ∧ PDot.Source.PathSafe c'.store.erase p) ∨
    (∃ c'' ρ sil, CoRed c' c'' ρ sil) := by
  have hpres : ∀ {c1 c2 : CoConf} (h : CoReds c1 c2),
      ∀ {Γ : Ctx c1.s} {T : Ty c1.s}, ConfTy c1 Γ T →
        ∃ (Γ' : Ctx c2.s) (T' : Ty c2.s), ConfTy c2 Γ' T' := by
    intro c1 c2 h
    induction h with
    | refl => intro Γ T hct; exact ⟨Γ, T, hct⟩
    | step hr _ ih =>
        intro Γ T hct
        obtain ⟨Γ', hct', _, _⟩ := hr.preservation hct
        exact ih hct'
  obtain ⟨Γ', T', hct'⟩ := hpres hreds ⟨.nil, ha.toRT, AppLamOk.of_noAppLam ha.noAppLam⟩
  exact CoRed.progress hct'

/-- Simulation of unmodified bare `PDot.Source.Reds` by coerced `CoPDotSimp` configurations. -/
theorem ConfTy.bare_reds_simulation {b1 b2 : PDot.Source.Conf} (h : PDot.Source.Reds b1 b2) :
    ∀ {c1 : CoConf} {Γ : Ctx c1.s} {T : Ty c1.s},
    b1 = c1.erase → ConfTy c1 Γ T →
    ∃ (c2 : CoConf) (Γ2 : Ctx c2.s) (T2 : Ty c2.s),
      b2 = c2.erase ∧ CoReds c1 c2 ∧ ConfTy c2 Γ2 T2 := by
  induction h with
  | refl =>
      intro c1 Γ T hb hct
      exact ⟨c1, Γ, T, hb, .refl, hct⟩
  | @step b1 b' b2 hstep _ ih =>
      intro c1 Γ T hb hct
      rcases hstep with ⟨ρ1, hred1⟩
      cases c1 with | mk s σ t =>
      rcases hct.silent_terminates with ⟨v, c0, hsil⟩ | ⟨p, c0, hsil, _⟩ | ⟨t', c_next, ρ2, hsil, hr⟩
      · have hnf : PDot.Source.NormForm b1.tm := by
          cases hb; dsimp only [CoConf.erase]; rw [hsil.erase_eq]; exact .nf_val
        exact absurd hred1 hnf.no_red
      · have hnf : PDot.Source.NormForm b1.tm := by
          cases hb; dsimp only [CoConf.erase]; rw [hsil.erase_eq]; exact .nf_path
        exact absurd hred1 hnf.no_red
      · have hct' := hsil.preservation hct
        have hred2 := hr.real_erasure hct'
        have hb_eq_t' : b1 = (CoConf.mk s σ t').erase := by
          cases hb; dsimp only [CoConf.erase]; rw [hsil.erase_eq]
        cases hb_eq_t'
        obtain ⟨hb_eq, _⟩ := PDot.Source.Red.det hred1 hred2
        obtain ⟨Γ_next, hct_next, _, _⟩ := hr.preservation hct'
        obtain ⟨c2, Γ2, T2, hb2, hreds2, hct2⟩ := ih hb_eq hct_next
        exact ⟨c2, Γ2, T2, hb2, hsil.toCoReds.trans (.step hr hreds2), hct2⟩

/-- Direct Type Safety for any closed well-typed `CoPDotSimp` program on unmodified
`PDot.Source.Reds` (with `PathSafe` on path normal forms), proved via coerced `CoRed` erasure simulation. -/
theorem TypedTm.safety {a : Tm []} {T : Ty []} (ha : TypedTm Ctx.nil a T)
    {c' : PDot.Source.Conf} (hreds : PDot.Source.Reds ⟨[], .nil, a.erase⟩ c') :
    (∃ c'', PDot.Source.Step c' c'') ∨
    (∃ v, c'.tm = .val v) ∨
    (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p) := by
  have hct0 : ConfTy ⟨[], .nil, a⟩ Ctx.nil T := ⟨.nil, ha.toRT, AppLamOk.of_noAppLam ha.noAppLam⟩
  obtain ⟨c2, Γ2, T2, hc2_eq, _, hct2⟩ := hct0.bare_reds_simulation hreds rfl
  cases c2 with | mk s σ t =>
  rcases hct2.silent_terminates with ⟨v, c0, hsil⟩ | ⟨p, c0, hsil, hps⟩ | ⟨t', c_next, ρ, hsil, hr⟩
  · cases hc2_eq; dsimp only [CoConf.erase]; rw [hsil.erase_eq]; exact .inr (.inl ⟨v.erase, rfl⟩)
  · cases hc2_eq; dsimp only [CoConf.erase]; rw [hsil.erase_eq]; exact .inr (.inr ⟨p, rfl, hps⟩)
  · have hct' := hsil.preservation hct2
    have hred := hr.real_erasure hct'
    have hc_eq : c' = (CoConf.mk s σ t').erase := by
      cases hc2_eq; dsimp only [CoConf.erase]; rw [hsil.erase_eq]
    cases hc_eq
    exact .inl ⟨c_next.erase, ρ, hred⟩

/-- Extended reduction progress (`PDot.Source.ExtRed`): every reachable configuration from a
closed well-typed `CoPDotSimp` program either is a value or takes an `ExtRed` step. -/
theorem TypedTm.ext_safety {a : Tm []} {T : Ty []} (ha : TypedTm Ctx.nil a T)
    {c' : PDot.Source.Conf} (hreds : PDot.Source.Reds ⟨[], .nil, a.erase⟩ c') :
    (∃ v, c'.tm = .val v) ∨ ∃ c'', PDot.Source.ExtRed c' c'' := by
  rcases ha.safety hreds with ⟨c'', hst⟩ | ⟨v, hv⟩ | ⟨p, hp, hps⟩
  · exact .inr ⟨c'', .er_red hst⟩
  · exact .inl ⟨v, hv⟩
  · rcases hps (.defp p) .refl with ⟨_, hcontra⟩ | ⟨r', hl⟩
    · cases hcontra
    · right
      exact ⟨⟨c'.s, c'.store, r'.toTm⟩, by
        have h : PDot.Source.ExtRed ⟨c'.s, c'.store, .path p⟩ ⟨c'.s, c'.store, r'.toTm⟩ := .er_lookup hl
        rw [← hp] at h; exact h⟩

end CoPDotSimp

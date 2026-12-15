import Coercions.Direct.Archive.CoPDotFix.Eval

/-!
# CoPDot-Fix Term: coercion-annotated pDOT syntax, erasure, `ESub` substitution, and typing

`ATm`, `AVal`, `ADef`, `ADefs`, `ARhs` mirror `PDot.Source.{Tm, Val, Def, Defs, Rhs}`,
attaching `PathCo` evidence to paths/applications and `Co` coercions to terms/values/lambda fields.
Erasure `erase` forgets all coercions and path evidence, matching `PDot.Source` literally.
-/

namespace CoPDotFix

open Paths.FCdot (Kind Sig BVar Rename Label Path PathSubst)

/-! ## 1. Annotated syntax -/

mutual

inductive ATm : Sig → Type where
  | val : AVal s → Co (s,x) 0 → ATm s
  | app : PathCo s 0 → PathCo s 0 → ATm s
  | lett : ATm s → ATm (s,x) → ATm s
  | path : PathCo s 0 → ATm s
  | cast : ATm s → Co s 0 → ATm s

inductive AVal : Sig → Type where
  | new : Ty (s,x) → ADefs (s,x) → AVal s
  | lam : Ty s → ATm (s,x) → AVal s

inductive ADef : Sig → Type where
  | typ : Label → Ty s → ADef s
  | trm : Label → ARhs s → ADef s

inductive ADefs : Sig → Type where
  | nil : ADefs s
  | cons : ADefs s → ADef s → ADefs s

inductive ARhs : Sig → Type where
  | defp : PathCo s 0 → ARhs s
  | deflam : Ty s → ATm (s,x) → Co s 0 → ARhs s
  | defnew : Ty (s,x) → PDot.Source.Defs (s,x) → ADefs s → ARhs s

end

/-! ## 2. Erasure to `PDot.Source` -/

mutual

def ATm.erase : ATm s → PDot.Source.Tm s
  | .val v _ => .val v.erase
  | .app P Q => .app P.path Q.path
  | .lett t u => .lett t.erase u.erase
  | .path P => .path P.path
  | .cast t _ => t.erase

def AVal.erase : AVal s → PDot.Source.Val s
  | .new T ds => .new T.eraseToPDot ds.erase
  | .lam S t => .lam S.eraseToPDot t.erase

def ADef.erase : ADef s → PDot.Source.Def s
  | .typ A T => .typ A T.eraseToPDot
  | .trm a r => .trm a r.erase

def ADefs.erase : ADefs s → PDot.Source.Defs s
  | .nil => .nil
  | .cons ds d => .cons ds.erase d.erase

def ARhs.erase : ARhs s → PDot.Source.Rhs s
  | .defp P => .defp P.path
  | .deflam S t _ => .defv (.lam S.eraseToPDot t.erase)
  | .defnew T raw _ => .defv (.new T.eraseToPDot raw)

end

def ADef.label : ADef s → Label
  | .typ A _ => A
  | .trm a _ => a

def ADefs.get : ADefs s → Label → Option (ADef s)
  | .nil, _ => none
  | .cons ds d, ℓ => if d.label = ℓ then some d else ds.get ℓ

def ADefs.hasnt (ds : ADefs s) (ℓ : Label) : Prop := ds.get ℓ = none

theorem ADef.erase_label : ∀ (d : ADef s), d.erase.label = d.label
  | .typ _ _ => rfl
  | .trm _ _ => rfl

theorem ADefs.erase_get : ∀ (ds : ADefs s) (ℓ : Label),
    ds.erase.get ℓ = (ds.get ℓ).map ADef.erase
  | .nil, _ => rfl
  | .cons ds d, ℓ => by
      simp only [ADefs.erase, PDot.Source.Defs.get, ADefs.get, ADef.erase_label]
      by_cases h : d.label = ℓ
      · simp [h]
      · simp [h, ADefs.erase_get ds ℓ]

theorem ADefs.erase_hasnt (ds : ADefs s) (ℓ : Label) :
    ds.erase.hasnt ℓ ↔ ds.hasnt ℓ := by
  simp only [PDot.Source.Defs.hasnt, ADefs.hasnt, ADefs.erase_get]
  cases ds.get ℓ <;> simp

/-! ## 3. Renaming and `ESub` substitution on annotated syntax -/

mutual

def ATm.rename : ATm s1 → Rename s1 s2 → ATm s2
  | .val v c, ρ => .val (v.rename ρ) (c.rename ρ.lift)
  | .app P Q, ρ => .app (P.rename ρ) (Q.rename ρ)
  | .lett t u, ρ => .lett (t.rename ρ) (u.rename ρ.lift)
  | .path P, ρ => .path (P.rename ρ)
  | .cast t c, ρ => .cast (t.rename ρ) (c.rename ρ)

def AVal.rename : AVal s1 → Rename s1 s2 → AVal s2
  | .new T ds, ρ => .new (T.rename ρ.lift) (ds.rename ρ.lift)
  | .lam S t, ρ => .lam (S.rename ρ) (t.rename ρ.lift)

def ADef.rename : ADef s1 → Rename s1 s2 → ADef s2
  | .typ A T, ρ => .typ A (T.rename ρ)
  | .trm a r, ρ => .trm a (r.rename ρ)

def ADefs.rename : ADefs s1 → Rename s1 s2 → ADefs s2
  | .nil, _ => .nil
  | .cons ds d, ρ => .cons (ds.rename ρ) (d.rename ρ)

def ARhs.rename : ARhs s1 → Rename s1 s2 → ARhs s2
  | .defp P, ρ => .defp (P.rename ρ)
  | .deflam S t c, ρ => .deflam (S.rename ρ) (t.rename ρ.lift) (c.rename ρ)
  | .defnew T raw opened, ρ => .defnew (T.rename ρ.lift) (raw.rename ρ.lift) (opened.rename ρ)

end

def ATm.weaken (t : ATm s) : ATm (s,x) := t.rename Rename.succ
def AVal.weaken (v : AVal s) : AVal (s,x) := v.rename Rename.succ
def ADefs.weaken (ds : ADefs s) : ADefs (s,x) := ds.rename Rename.succ

mutual

def ATm.esubst : ATm s1 → ESub s1 s2 → ATm s2
  | .val v c, θ => .val (v.esubst θ) (c.esubst θ.lift)
  | .app P Q, θ => .app (P.esubst θ) (Q.esubst θ)
  | .lett t u, θ => .lett (t.esubst θ) (u.esubst θ.lift)
  | .path P, θ => .path (P.esubst θ)
  | .cast t c, θ => .cast (t.esubst θ) (c.esubst θ)

def AVal.esubst : AVal s1 → ESub s1 s2 → AVal s2
  | .new T ds, θ => .new (T.subst θ.paths.lift) (ds.esubst θ.lift)
  | .lam S t, θ => .lam (S.subst θ.paths) (t.esubst θ.lift)

def ADef.esubst : ADef s1 → ESub s1 s2 → ADef s2
  | .typ A T, θ => .typ A (T.subst θ.paths)
  | .trm a r, θ => .trm a (r.esubst θ)

def ADefs.esubst : ADefs s1 → ESub s1 s2 → ADefs s2
  | .nil, _ => .nil
  | .cons ds d, θ => .cons (ds.esubst θ) (d.esubst θ)

def ARhs.esubst : ARhs s1 → ESub s1 s2 → ARhs s2
  | .defp P, θ => .defp (P.esubst θ)
  | .deflam S t c, θ => .deflam (S.subst θ.paths) (t.esubst θ.lift) (c.esubst θ)
  | .defnew T raw opened, θ => .defnew (T.subst θ.paths.lift) (raw.subst θ.paths.lift) (opened.esubst θ)

end

/-! ### Commutation of `erase` and `label`/`get` with `rename` and `esubst` -/

mutual

theorem ATm.erase_rename : ∀ (t : ATm s1) (ρ : Rename s1 s2), (t.rename ρ).erase = t.erase.rename ρ
  | .val v _, ρ => by simp only [ATm.rename, ATm.erase, PDot.Source.Tm.rename, AVal.erase_rename v ρ]
  | .app P Q, ρ => by simp only [ATm.rename, ATm.erase, PDot.Source.Tm.rename, PathCo.path_rename]
  | .lett t u, ρ => by
      simp only [ATm.rename, ATm.erase, PDot.Source.Tm.rename, ATm.erase_rename t ρ, ATm.erase_rename u ρ.lift]
  | .path P, ρ => by simp only [ATm.rename, ATm.erase, PDot.Source.Tm.rename, PathCo.path_rename]
  | .cast t _, ρ => ATm.erase_rename t ρ

theorem AVal.erase_rename : ∀ (v : AVal s1) (ρ : Rename s1 s2), (v.rename ρ).erase = v.erase.rename ρ
  | .new T ds, ρ => by
      simp only [AVal.rename, AVal.erase, PDot.Source.Val.rename, Ty.eraseToPDot_rename T ρ.lift, ADefs.erase_rename ds ρ.lift]
  | .lam S t, ρ => by
      simp only [AVal.rename, AVal.erase, PDot.Source.Val.rename, Ty.eraseToPDot_rename S ρ, ATm.erase_rename t ρ.lift]

theorem ADef.erase_rename : ∀ (d : ADef s1) (ρ : Rename s1 s2), (d.rename ρ).erase = d.erase.rename ρ
  | .typ _ T, ρ => by simp only [ADef.rename, ADef.erase, PDot.Source.Def.rename, Ty.eraseToPDot_rename T ρ]
  | .trm _ r, ρ => by simp only [ADef.rename, ADef.erase, PDot.Source.Def.rename, ARhs.erase_rename r ρ]

theorem ADefs.erase_rename : ∀ (ds : ADefs s1) (ρ : Rename s1 s2), (ds.rename ρ).erase = ds.erase.rename ρ
  | .nil, _ => rfl
  | .cons ds d, ρ => by
      simp only [ADefs.rename, ADefs.erase, PDot.Source.Defs.rename, ADefs.erase_rename ds ρ, ADef.erase_rename d ρ]

theorem ARhs.erase_rename : ∀ (r : ARhs s1) (ρ : Rename s1 s2), (r.rename ρ).erase = r.erase.rename ρ
  | .defp P, ρ => by simp only [ARhs.rename, ARhs.erase, PDot.Source.Rhs.rename, PathCo.path_rename]
  | .deflam S t _, ρ => by
      simp only [ARhs.rename, ARhs.erase, PDot.Source.Rhs.rename, PDot.Source.Val.rename,
        Ty.eraseToPDot_rename S ρ, ATm.erase_rename t ρ.lift]
  | .defnew T _ _, ρ => by
      simp only [ARhs.rename, ARhs.erase, PDot.Source.Rhs.rename, PDot.Source.Val.rename, Ty.eraseToPDot_rename T ρ.lift]

end

mutual

theorem ATm.erase_esubst : ∀ (t : ATm s1) (θ : ESub s1 s2), (t.esubst θ).erase = t.erase.subst θ.paths
  | .val v _, θ => by simp only [ATm.esubst, ATm.erase, PDot.Source.Tm.subst, AVal.erase_esubst v θ]
  | .app P Q, θ => by simp only [ATm.esubst, ATm.erase, PDot.Source.Tm.subst, PathCo.path_esubst]
  | .lett t u, θ => by
      simp only [ATm.esubst, ATm.erase, PDot.Source.Tm.subst, ATm.erase_esubst t θ,
        ATm.erase_esubst u θ.lift, ESub.lift_paths]
  | .path P, θ => by simp only [ATm.esubst, ATm.erase, PDot.Source.Tm.subst, PathCo.path_esubst]
  | .cast t _, θ => ATm.erase_esubst t θ

theorem AVal.erase_esubst : ∀ (v : AVal s1) (θ : ESub s1 s2), (v.esubst θ).erase = v.erase.subst θ.paths
  | .new T ds, θ => by
      simp only [AVal.esubst, AVal.erase, PDot.Source.Val.subst, Ty.eraseToPDot_subst T θ.paths.lift,
        ADefs.erase_esubst ds θ.lift, ESub.lift_paths]
  | .lam S t, θ => by
      simp only [AVal.esubst, AVal.erase, PDot.Source.Val.subst, Ty.eraseToPDot_subst S θ.paths,
        ATm.erase_esubst t θ.lift, ESub.lift_paths]

theorem ADef.erase_esubst : ∀ (d : ADef s1) (θ : ESub s1 s2), (d.esubst θ).erase = d.erase.subst θ.paths
  | .typ _ T, θ => by simp only [ADef.esubst, ADef.erase, PDot.Source.Def.subst, Ty.eraseToPDot_subst T θ.paths]
  | .trm _ r, θ => by simp only [ADef.esubst, ADef.erase, PDot.Source.Def.subst, ARhs.erase_esubst r θ]

theorem ADefs.erase_esubst : ∀ (ds : ADefs s1) (θ : ESub s1 s2), (ds.esubst θ).erase = ds.erase.subst θ.paths
  | .nil, _ => rfl
  | .cons ds d, θ => by
      simp only [ADefs.esubst, ADefs.erase, PDot.Source.Defs.subst, ADefs.erase_esubst ds θ, ADef.erase_esubst d θ]

theorem ARhs.erase_esubst : ∀ (r : ARhs s1) (θ : ESub s1 s2), (r.esubst θ).erase = r.erase.subst θ.paths
  | .defp P, θ => by simp only [ARhs.esubst, ARhs.erase, PDot.Source.Rhs.subst, PathCo.path_esubst]
  | .deflam S t _, θ => by
      simp only [ARhs.esubst, ARhs.erase, PDot.Source.Rhs.subst, PDot.Source.Val.subst,
        Ty.eraseToPDot_subst S θ.paths, ATm.erase_esubst t θ.lift, ESub.lift_paths]
  | .defnew T _ _, θ => by
      simp only [ARhs.esubst, ARhs.erase, PDot.Source.Rhs.subst, PDot.Source.Val.subst,
        Ty.eraseToPDot_subst T θ.paths.lift]

end

theorem ADef.label_rename : ∀ (d : ADef s1) (ρ : Rename s1 s2), (d.rename ρ).label = d.label
  | .typ _ _, _ | .trm _ _, _ => rfl

theorem ADef.label_esubst : ∀ (d : ADef s1) (θ : ESub s1 s2), (d.esubst θ).label = d.label
  | .typ _ _, _ | .trm _ _, _ => rfl

theorem ADefs.get_rename : ∀ (ds : ADefs s1) (ρ : Rename s1 s2) (ℓ : Label),
    (ds.rename ρ).get ℓ = (ds.get ℓ).map (·.rename ρ)
  | .nil, _, _ => rfl
  | .cons ds d, ρ, ℓ => by
      simp only [ADefs.rename, ADefs.get, ADef.label_rename]
      by_cases h : d.label = ℓ
      · simp [h]
      · simp [h, ADefs.get_rename ds ρ ℓ]

theorem ADefs.get_esubst : ∀ (ds : ADefs s1) (θ : ESub s1 s2) (ℓ : Label),
    (ds.esubst θ).get ℓ = (ds.get ℓ).map (·.esubst θ)
  | .nil, _, _ => rfl
  | .cons ds d, θ, ℓ => by
      simp only [ADefs.esubst, ADefs.get, ADef.label_esubst]
      by_cases h : d.label = ℓ
      · simp [h]
      · simp [h, ADefs.get_esubst ds θ ℓ]

theorem ADefs.hasnt_rename {ds : ADefs s1} {ρ : Rename s1 s2} {ℓ : Label}
    (h : ds.hasnt ℓ) : (ds.rename ρ).hasnt ℓ := by
  simp only [ADefs.hasnt] at h ⊢; rw [ADefs.get_rename, h]; rfl

theorem ADefs.hasnt_esubst {ds : ADefs s1} {θ : ESub s1 s2} {ℓ : Label}
    (h : ds.hasnt ℓ) : (ds.esubst θ).hasnt ℓ := by
  simp only [ADefs.hasnt] at h ⊢; rw [ADefs.get_esubst, h]; rfl

/-! ## 4. Additional `ESub` constructors: `liftBare`, `liftSelf`, `narrow`, `unfoldSelf` -/

theorem ESub.Ok.liftBare {Γ1 : Ctx s1} {Γ2 : Ctx s2} {θ : ESub s1 s2}
    (hθ : ESub.Ok Γ1 Γ2 θ) (S : Ty s1) :
    ESub.Ok (Γ1.cons S true) (Γ2.cons (S.subst θ.paths) true) θ.lift where
  typed x := by
    rw [ESub.lift_paths]
    cases x with
    | here =>
        show PathCoTy _ _ (.var .here) (S.weaken.subst θ.paths.lift)
        rw [Ty.weaken_subst_lift]; exact .var
    | there y =>
        show PathCoTy _ _ (θ.var y).weaken ((Γ1.lookup y).weaken.subst θ.paths.lift)
        rw [Ty.weaken_subst_lift]
        have h := (hθ.typed y).rename (Γ2 := Γ2.cons (S.subst θ.paths) true) (ρ := Rename.succ)
          (fun _ => rfl) (fun _ hx => hx)
        have hΦ : CoEnv.empty.rename (Rename.succ (s := s2) (k := .var)) = CoEnv.empty :=
          funext (fun i => Fin.elim0 i)
        rw [hΦ] at h
        exact h
  barePres x hx := by
    cases x with
    | here => rfl
    | there y => exact PurePath_rename (fun _ h => h) _ (hθ.barePres y hx)

theorem ESub.Ok.liftSelf {Γ1 : Ctx s1} {Γ2 : Ctx s2} {θ : ESub s1 s2}
    (hθ : ESub.Ok Γ1 Γ2 θ) (T : Ty (s1,x)) :
    ESub.Ok (Γ1.consSelf T true) (Γ2.consSelf (T.subst θ.paths.lift) true) θ.lift where
  typed x := by
    rw [ESub.lift_paths]
    cases x with
    | here => exact .var
    | there y =>
        show PathCoTy _ _ (θ.var y).weaken ((Γ1.lookup y).weaken.subst θ.paths.lift)
        rw [Ty.weaken_subst_lift]
        have h := (hθ.typed y).rename (Γ2 := Γ2.consSelf (T.subst θ.paths.lift) true) (ρ := Rename.succ)
          (fun _ => rfl) (fun _ hx => hx)
        have hΦ : CoEnv.empty.rename (Rename.succ (s := s2) (k := .var)) = CoEnv.empty :=
          funext (fun i => Fin.elim0 i)
        rw [hΦ] at h
        exact h
  barePres x hx := by
    cases x with
    | here => rfl
    | there y => exact PurePath_rename (fun _ h => h) _ (hθ.barePres y hx)

def ESub.narrow (c : Co (s,x) 0) : ESub (s,x) (s,x) where
  var
    | .here => .cast (.var .here) c
    | .there y => .var (.there y)

theorem ESub.narrow_paths (c : Co (s,x) 0) :
    (ESub.narrow c).paths = PathSubst.ofRename Rename.id := by
  apply PathSubst.funext'; intro x; cases x <;> rfl

theorem ESub.Ok.narrow {Γ : Ctx s} {P T : Ty s} {c : Co (s,x) 0}
    (hc : CoTy (Γ.cons P true) CoEnv.empty (some (.var .here)) c P.weaken T.weaken) :
    ESub.Ok (Γ.cons T false) (Γ.cons P true) (ESub.narrow c) where
  typed x := by
    rw [ESub.narrow_paths, Ty.subst_ofRename, Ty.rename_id]
    cases x with
    | here => exact .cast .var hc
    | there y => exact .var
  barePres x hx := by
    cases x with
    | here => cases hx
    | there y => exact hx

def ESub.unfoldSelf : ESub (s,x) (s,x) := ESub.narrow .unfold

theorem ESub.unfoldSelf_paths :
    (ESub.unfoldSelf (s := s)).paths = PathSubst.ofRename Rename.id :=
  ESub.narrow_paths .unfold

theorem ESub.Ok.unfoldSelf {Γ : Ctx s} {T : Ty (s,x)} :
    ESub.Ok (Γ.consSelf T true) (Γ.cons (.mu T) true) ESub.unfoldSelf where
  typed x := by
    rw [ESub.unfoldSelf_paths, Ty.subst_ofRename, Ty.rename_id]
    cases x with
    | here =>
        have h : CoTy (Γ.cons (.mu T) true) CoEnv.empty (some (.var .here)) .unfold (Ty.mu T).weaken T := by
          have hu : CoTy (Γ.cons (.mu T) true) CoEnv.empty (some (.var .here)) .unfold
              (.mu (T.rename Rename.succ.lift)) ((T.rename Rename.succ.lift).substPath (.var .here)) := .unfold
          have heq : (T.rename Rename.succ.lift).substPath (.var .here) = T := by
            rw [Ty.substPath, ← Ty.subst_ofRename, Ty.subst_subst]
            have hcomp : (PathSubst.ofRename (Rename.succ (s := s) (k := .var)).lift).comp
                (PathSubst.one (.var .here)) = PathSubst.ofRename Rename.id := by
              apply PathSubst.funext'; intro y; cases y <;> rfl
            rw [hcomp, Ty.subst_ofRename, Ty.rename_id]
          rw [heq] at hu
          exact hu
        exact .cast .var h
    | there y => exact .var
  barePres x hx := by
    cases x with
    | here => rfl
    | there y => exact hx

/-! ## 5. Typing of annotated terms, values, and definitions -/

mutual

inductive TypedTm : {s : Sig} → Ctx s → ATm s → Ty s → Prop where
  | val : TypedVal Γ v P →
      CoTy (Γ.cons P true) CoEnv.empty (some (.var .here)) c P.weaken T.weaken →
      TypedTm Γ (.val v c) T
  | app : PathCoTy Γ CoEnv.empty P (.all S T) →
      PathCoTy Γ CoEnv.empty Q S →
      TypedTm Γ (.app P Q) (T.substPath Q.path)
  | lett : TypedTm Γ t T →
      TypedTm (Γ.cons T false) u U.weaken →
      TypedTm Γ (.lett t u) U
  | path : PathCoTy Γ CoEnv.empty P T →
      TypedTm Γ (.path P) T
  | cast : TypedTm Γ t S →
      CoTy Γ CoEnv.empty none c S T →
      TypedTm Γ (.cast t c) T

inductive TypedVal : {s : Sig} → Ctx s → AVal s → Ty s → Prop where
  | new : TypedDefs (Γ.consSelf T true) (.var .here) ds T →
      TypedVal Γ (.new T ds) (.mu T)
  | lam : TypedTm (Γ.cons S false) t U →
      TypedVal Γ (.lam S t) (.all S U)

inductive TypedDef : {s : Sig} → Ctx s → Path s → ADef s → Dec s → Prop where
  | typ : TypedDef Γ r (.typ A T) (.typ A T T)
  | all : TypedTm (Γ.cons S false) t T0 →
      CoTy Γ CoEnv.empty none c (.all S T0) (.all U V) →
      TypedDef Γ r (.trm b (.deflam S t c)) (.trm b (.all U V))
  | new : (Ty.mu T).tight = true →
      opened.erase = raw.substPath (r.sel b) →
      TypedDefs Γ (r.sel b) opened (T.substPath (r.sel b)) →
      TypedDef Γ r (.trm b (.defnew T raw opened)) (.trm b (.mu T))
  | path : PathCoTy Γ CoEnv.empty Q T →
      TypedDef Γ r (.trm b (.defp Q)) (.trm b (.sngl Q.path))

inductive TypedDefs : {s : Sig} → Ctx s → Path s → ADefs s → Ty s → Prop where
  | one : TypedDef Γ r d D → TypedDefs Γ r (.cons .nil d) (.rcd D)
  | cons : TypedDefs Γ r ds T → TypedDef Γ r d D → ds.hasnt d.label →
      TypedDefs Γ r (.cons ds d) (.and T (.rcd D))

end

/-! ## 6. Record structure and label invariants of `TypedDefs` -/

theorem TypedDef.label_eq {Γ : Ctx s} {r : Path s} {d : ADef s} {D : Dec s}
    (h : TypedDef Γ r d D) : labels (.rcd D) = [d.label] := by
  cases h <;> rfl

theorem TypedDefs.labels_get_iff {Γ : Ctx s} {r : Path s} {ds : ADefs s} {T : Ty s} :
    TypedDefs Γ r ds T → ∀ ℓ, ℓ ∈ labels T ↔ ds.get ℓ ≠ none
  | .one (d := d) hd => fun ℓ => by
      rw [hd.label_eq]
      simp only [List.mem_singleton, ADefs.get]
      by_cases hℓ : d.label = ℓ
      · simp [hℓ]
      · simp [hℓ, Ne.symm hℓ]
  | .cons (d := d) hds hd _ => fun ℓ => by
      simp only [labels, List.mem_append, hd.label_eq, List.mem_singleton, ADefs.get,
        hds.labels_get_iff ℓ]
      by_cases hℓ : d.label = ℓ
      · simp [hℓ]
      · simp [hℓ, Ne.symm hℓ]

theorem TypedDefs.record {Γ : Ctx s} {r : Path s} {ds : ADefs s} {T : Ty s} :
    TypedDefs Γ r ds T → Record T
  | .one hd => by cases hd <;> first | exact .typ | exact .fld
  | .cons hds hd hnt => by
      refine .and hds.record (by cases hd <;> first | exact .typ | exact .fld) ?_
      intro ℓ h1 h2
      rw [hd.label_eq, List.mem_singleton] at h2
      subst h2
      exact ((hds.labels_get_iff _).mp h1) hnt

theorem Ty.record_of_tight_substPath : ∀ {s : Sig} (T : Ty (s,x)) (p : Path s),
    T.tight = true → Record (T.substPath p) → Record T
  | _, .rcd (.typ A S U), _, ht, _ => by
      simp only [Ty.tight, Dec.tight, decide_eq_true_eq] at ht
      subst ht; exact .typ
  | _, .rcd (.trm a T), _, _, _ => .fld
  | _, .and T1 T2, p, ht, hrec => by
      simp only [Ty.tight, Bool.and_eq_true] at ht
      cases hrec with
      | and h1 h2 hdis =>
          refine .and (Ty.record_of_tight_substPath T1 p ht.1 h1)
            (Ty.record_of_tight_substPath T2 p ht.2 h2) ?_
          intro ℓ m1 m2
          exact hdis ℓ (by simp only [labels_subst]; exact m1)
            (by simp only [labels_subst]; exact m2)
  | _, .top, _, _, hrec | _, .bot, _, _, hrec | _, .or _ _, _, _, hrec | _, .sel _ _, _, _, hrec
  | _, .mu _, _, _, hrec | _, .all _ _, _, _, hrec | _, .sngl _, _, _, hrec => by cases hrec

theorem TypedDefs.field_shapes {Γ : Ctx s} {r : Path s} {ds : ADefs s} {T : Ty s} :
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

/-! ## 7. Renaming and `ESub` substitution theorems for `Typed*` -/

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

theorem Ctx.consSelf_lookup_rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hρ : ∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ) (T : Ty (s1,x)) (b : Bool) :
    ∀ x, (Γ2.consSelf (T.rename ρ.lift) b).lookup (ρ.lift.var x) = ((Γ1.consSelf T b).lookup x).rename ρ.lift := by
  intro x; cases x with
  | here => rfl
  | there y => show (Γ2.lookup (ρ.var y)).weaken = (Γ1.lookup y).weaken.rename ρ.lift; rw [hρ y, Ty.weaken_rename]

theorem Ctx.consSelf_bare_rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hb : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true) (T : Ty (s1,x)) (b : Bool) :
    ∀ x, (Γ1.consSelf T b).bare x = true → (Γ2.consSelf (T.rename ρ.lift) b).bare (ρ.lift.var x) = true := by
  intro x hx; cases x with | here => exact hx | there y => exact hb y hx

private theorem CoEnv.empty_rename_eq (ρ : Rename s1 s2) :
    CoEnv.empty.rename ρ = CoEnv.empty := funext (fun i => Fin.elim0 i)

private theorem CoEnv.empty_psubst_eq (σ : PathSubst s1 s2) :
    CoEnv.empty.psubst σ = CoEnv.empty := funext (fun i => Fin.elim0 i)

mutual

theorem TypedTm.rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hρ : ∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    (hb : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true)
    {t : ATm s1} {T : Ty s1} :
    TypedTm Γ1 t T → TypedTm Γ2 (t.rename ρ) (T.rename ρ)
  | .val hv hc => by
      have hc' := hc.rename (Ctx.cons_lookup_rename hρ _ true) (Ctx.cons_bare_rename hb _ true)
      rw [CoEnv.empty_rename_eq, Ty.weaken_rename, Ty.weaken_rename] at hc'
      exact .val (hv.rename hρ hb) hc'
  | .app (P := P) (Q := Q) (T := T) hP hQ => by
      have hP' := hP.rename hρ hb; rw [CoEnv.empty_rename_eq] at hP'
      have hQ' := hQ.rename hρ hb; rw [CoEnv.empty_rename_eq] at hQ'
      show TypedTm Γ2 (.app (P.rename ρ) (Q.rename ρ)) ((T.substPath Q.path).rename ρ)
      rw [Ty.substPath_rename, ← PathCo.path_rename]
      exact .app hP' hQ'
  | .lett ht hu => by
      have hu' := hu.rename (Ctx.cons_lookup_rename hρ _ false) (Ctx.cons_bare_rename hb _ false)
      rw [Ty.weaken_rename] at hu'
      exact .lett (ht.rename hρ hb) hu'
  | .path hP => by
      have hP' := hP.rename hρ hb; rw [CoEnv.empty_rename_eq] at hP'
      exact .path hP'
  | .cast ht hc => by
      have hc' := hc.rename hρ hb; rw [CoEnv.empty_rename_eq] at hc'
      exact .cast (ht.rename hρ hb) hc'

theorem TypedVal.rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hρ : ∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    (hb : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true)
    {v : AVal s1} {T : Ty s1} :
    TypedVal Γ1 v T → TypedVal Γ2 (v.rename ρ) (T.rename ρ)
  | .new hds => .new (hds.rename (Ctx.consSelf_lookup_rename hρ _ true) (Ctx.consSelf_bare_rename hb _ true))
  | .lam ht => .lam (ht.rename (Ctx.cons_lookup_rename hρ _ false) (Ctx.cons_bare_rename hb _ false))

theorem TypedDef.rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hρ : ∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    (hb : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true)
    {r : Path s1} {d : ADef s1} {D : Dec s1} :
    TypedDef Γ1 r d D → TypedDef Γ2 (r.rename ρ) (d.rename ρ) (D.rename ρ)
  | .typ => .typ
  | .all ht hc => by
      have hc' := hc.rename hρ hb; rw [CoEnv.empty_rename_eq] at hc'
      exact .all (ht.rename (Ctx.cons_lookup_rename hρ _ false) (Ctx.cons_bare_rename hb _ false)) hc'
  | .new htight her hds => by
      refine .new ?_ ?_ ?_
      · rw [← Ty.subst_ofRename]; exact Ty.tight_subst _ _ htight
      · rw [ADefs.erase_rename, her, ← PDot.Source.Defs.subst_ofRename, PDot.Source.Defs.substPath_subst,
          PathSubst.lift_ofRename, PDot.Source.Defs.subst_ofRename, Path.subst_ofRename]; rfl
      · have hds' := hds.rename hρ hb
        rw [Ty.substPath_rename] at hds'; exact hds'
  | .path hQ => by
      have hQ' := hQ.rename hρ hb; rw [CoEnv.empty_rename_eq] at hQ'
      simpa only [ADef.rename, ARhs.rename, Dec.rename, Ty.rename, ← PathCo.path_rename] using TypedDef.path hQ'

theorem TypedDefs.rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hρ : ∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    (hb : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true)
    {r : Path s1} {ds : ADefs s1} {T : Ty s1} :
    TypedDefs Γ1 r ds T → TypedDefs Γ2 (r.rename ρ) (ds.rename ρ) (T.rename ρ)
  | .one hd => .one (hd.rename hρ hb)
  | .cons hds hd hnt => .cons (hds.rename hρ hb) (hd.rename hρ hb)
      (by rw [ADef.label_rename]; exact ADefs.hasnt_rename hnt)

end

mutual

theorem TypedTm.esubst {Γ1 : Ctx s1} {Γ2 : Ctx s2} {θ : ESub s1 s2} (hθ : ESub.Ok Γ1 Γ2 θ)
    {t : ATm s1} {T : Ty s1} :
    TypedTm Γ1 t T → TypedTm Γ2 (t.esubst θ) (T.subst θ.paths)
  | .val hv hc => by
      have hc' := hc.esubst (hθ.liftBare _)
      rw [CoEnv.empty_psubst_eq, ESub.lift_paths, Ty.weaken_subst_lift, Ty.weaken_subst_lift] at hc'
      exact .val (hv.esubst hθ) hc'
  | .app (P := P) (Q := Q) (T := T) hP hQ => by
      have hP' := hP.esubst hθ; rw [CoEnv.empty_psubst_eq] at hP'
      have hQ' := hQ.esubst hθ; rw [CoEnv.empty_psubst_eq] at hQ'
      show TypedTm Γ2 (.app (P.esubst θ) (Q.esubst θ)) ((T.substPath Q.path).subst θ.paths)
      rw [Ty.substPath_subst, ← PathCo.path_esubst]
      exact .app hP' hQ'
  | .lett ht hu => by
      have hu' := hu.esubst (hθ.lift _)
      rw [ESub.lift_paths, Ty.weaken_subst_lift] at hu'
      exact .lett (ht.esubst hθ) hu'
  | .path hP => by
      have hP' := hP.esubst hθ; rw [CoEnv.empty_psubst_eq] at hP'
      exact .path hP'
  | .cast ht hc => by
      have hc' := hc.esubst hθ; rw [CoEnv.empty_psubst_eq] at hc'
      exact .cast (ht.esubst hθ) hc'

theorem TypedVal.esubst {Γ1 : Ctx s1} {Γ2 : Ctx s2} {θ : ESub s1 s2} (hθ : ESub.Ok Γ1 Γ2 θ)
    {v : AVal s1} {T : Ty s1} :
    TypedVal Γ1 v T → TypedVal Γ2 (v.esubst θ) (T.subst θ.paths)
  | .new hds => by
      have hds' := hds.esubst (hθ.liftSelf _)
      rw [ESub.lift_paths] at hds'
      exact .new hds'
  | .lam ht => by
      have ht' := ht.esubst (hθ.lift _)
      rw [ESub.lift_paths] at ht'
      exact .lam ht'

theorem TypedDef.esubst {Γ1 : Ctx s1} {Γ2 : Ctx s2} {θ : ESub s1 s2} (hθ : ESub.Ok Γ1 Γ2 θ)
    {r : Path s1} {d : ADef s1} {D : Dec s1} :
    TypedDef Γ1 r d D → TypedDef Γ2 (r.subst θ.paths) (d.esubst θ) (D.subst θ.paths)
  | .typ => .typ
  | .all ht hc => by
      have hc' := hc.esubst hθ; rw [CoEnv.empty_psubst_eq] at hc'
      have ht' := ht.esubst (hθ.lift _); rw [ESub.lift_paths] at ht'
      exact .all ht' hc'
  | .new htight her hds => by
      refine .new (Ty.tight_subst _ _ htight) ?_ ?_
      · rw [ADefs.erase_esubst, her, PDot.Source.Defs.substPath_subst]; rfl
      · have hds' := hds.esubst hθ
        rw [Ty.substPath_subst] at hds'; exact hds'
  | .path hQ => by
      have hQ' := hQ.esubst hθ; rw [CoEnv.empty_psubst_eq] at hQ'
      simpa only [ADef.esubst, ARhs.esubst, Dec.subst, Ty.subst, ← PathCo.path_esubst] using TypedDef.path hQ'

theorem TypedDefs.esubst {Γ1 : Ctx s1} {Γ2 : Ctx s2} {θ : ESub s1 s2} (hθ : ESub.Ok Γ1 Γ2 θ)
    {r : Path s1} {ds : ADefs s1} {T : Ty s1} :
    TypedDefs Γ1 r ds T → TypedDefs Γ2 (r.subst θ.paths) (ds.esubst θ) (T.subst θ.paths)
  | .one hd => .one (hd.esubst hθ)
  | .cons hds hd hnt => .cons (hds.esubst hθ) (hd.esubst hθ)
      (by rw [ADef.label_esubst]; exact ADefs.hasnt_esubst hnt)

end

theorem TypedTm.inst {Γ : Ctx s} {S : Ty s} {t : ATm (s,x)} {T : Ty (s,x)} {Q : PathCo s 0}
    (ht : TypedTm (Γ.cons S false) t T) (hQ : PathCoTy Γ CoEnv.empty Q S) :
    TypedTm Γ (t.esubst (ESub.one Q)) (T.substPath Q.path) := by
  have h := ht.esubst (ESub.Ok.one hQ)
  rw [ESub.one_paths] at h
  exact h

theorem TypedTm.narrow {Γ : Ctx s} {P S : Ty s} {u : ATm (s,x)} {U : Ty s} {c : Co (s,x) 0}
    (hu : TypedTm (Γ.cons S false) u U.weaken)
    (hc : CoTy (Γ.cons P true) CoEnv.empty (some (.var .here)) c P.weaken S.weaken) :
    TypedTm (Γ.cons P true) (u.esubst (ESub.narrow c)) U.weaken := by
  have h := hu.esubst (ESub.Ok.narrow hc)
  rw [ESub.narrow_paths, Ty.subst_ofRename, Ty.rename_id] at h
  exact h

end CoPDotFix

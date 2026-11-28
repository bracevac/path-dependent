import CovOpenProof.Rename

/-!
# Applications and projections of images, in the extended target and in the fragment (GDOT-74, new)

The accepted proof types the image of an application or of a projection by `appPathTy`,
`appTmTy`, `projTmTy` (`CovProof/Terms.lean`), with the derived rules `app_let`, `pathAppLet`,
`app2_let`.  This module has the same statements for the two judgments that the new proof
uses for terms:

* for `CovOpen.STyo`: `app_letO`, `pathAppLetO`, `app2_letO`, `appPathTyO`, `appTmTyO`,
  `projTmTyO`;
* for the frozen fragment `OpenedRec.FTy`: `app_letF`, `pathAppLetF`, `app2_letF`, `appPathTyF`,
  `appTmTyF`, `projTmTyF`.

A premise that types a path is taken in the accepted judgment `STy`, and weakened there by the
accepted `weaken_path`; a term is weakened by `oweaken_tm` and `fweaken_tm`.

**The image commutes with a path substitution**: `App_subst`, `Proj_subst`, with
`tm_weaken_subst`, the commutation of weakening with a lifted substitution for a term.
-/

namespace CovOpenProof

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Repl)
open SealSource
open Coverage (App Proj)
open SrcWeaken
open TermWeaken (app2_type)
open NestedRel (retype)
open RelBounds (open_lift)
open OpenedRec (FTy FSub FDef FDefs inclPath)
open OpenedSubst (fretype toSpath)
open CovOpen

/-! ## Weakening against a lifted substitution, for a term -/

theorem succ_comp_lift {s t : Sig} (σ : PathSubst s t) :
    (PathSubst.ofRename (Rename.succ (k := .var))).comp σ.lift
      = σ.comp (PathSubst.ofRename (Rename.succ (k := .var))) :=
  PathSubst.funext' (fun _ => (Path.subst_ofRename _ _).symm)

/-- **Weakening commutes with a substitution and its lift**, for a term. -/
theorem tm_weaken_subst {s t : Sig} (e : Tm s) (σ : PathSubst s t) :
    e.weaken.subst σ.lift = (e.subst σ).weaken := by
  show (e.rename Rename.succ).subst σ.lift = (e.subst σ).rename Rename.succ
  rw [← Tm.subst_ofRename, ← Tm.subst_ofRename, Tm.subst_subst, Tm.subst_subst, succ_comp_lift]

/-! ## The image of an application and of a projection, under a substitution -/

/-- **The image of an application commutes with a path substitution.** -/
theorem App_subst {s t : Sig} (σ : PathSubst s t) : ∀ (a b : Tm s),
    (App a b).subst σ = App (a.subst σ) (b.subst σ)
  | .path _, .path _ => rfl
  | .path p, .val _ => by
      show Tm.lett _ (Tm.app (p.weaken.subst σ.lift) _) = Tm.lett _ (Tm.app (p.subst σ).weaken _)
      rw [Path.weaken_subst_lift]; rfl
  | .path p, .app _ _ => by
      show Tm.lett _ (Tm.app (p.weaken.subst σ.lift) _) = Tm.lett _ (Tm.app (p.subst σ).weaken _)
      rw [Path.weaken_subst_lift]; rfl
  | .path p, .lett _ _ => by
      show Tm.lett _ (Tm.app (p.weaken.subst σ.lift) _) = Tm.lett _ (Tm.app (p.subst σ).weaken _)
      rw [Path.weaken_subst_lift]; rfl
  | .val _, .path q => by
      show Tm.lett _ (Tm.app _ (q.weaken.subst σ.lift)) = Tm.lett _ (Tm.app _ (q.subst σ).weaken)
      rw [Path.weaken_subst_lift]; rfl
  | .app _ _, .path q => by
      show Tm.lett _ (Tm.app _ (q.weaken.subst σ.lift)) = Tm.lett _ (Tm.app _ (q.subst σ).weaken)
      rw [Path.weaken_subst_lift]; rfl
  | .lett _ _, .path q => by
      show Tm.lett _ (Tm.app _ (q.weaken.subst σ.lift)) = Tm.lett _ (Tm.app _ (q.subst σ).weaken)
      rw [Path.weaken_subst_lift]; rfl
  | .val v, .val w => by
      show Tm.lett _ (Tm.lett ((Tm.val w).weaken.subst σ.lift) _)
        = Tm.lett _ (Tm.lett ((Tm.val w).subst σ).weaken _)
      rw [tm_weaken_subst]; rfl
  | .val v, .app p q => by
      show Tm.lett _ (Tm.lett ((Tm.app p q).weaken.subst σ.lift) _)
        = Tm.lett _ (Tm.lett ((Tm.app p q).subst σ).weaken _)
      rw [tm_weaken_subst]; rfl
  | .val v, .lett t u => by
      show Tm.lett _ (Tm.lett ((Tm.lett t u).weaken.subst σ.lift) _)
        = Tm.lett _ (Tm.lett ((Tm.lett t u).subst σ).weaken _)
      rw [tm_weaken_subst]; rfl
  | .app _ _, .val w => by
      show Tm.lett _ (Tm.lett ((Tm.val w).weaken.subst σ.lift) _)
        = Tm.lett _ (Tm.lett ((Tm.val w).subst σ).weaken _)
      rw [tm_weaken_subst]; rfl
  | .app _ _, .app p q => by
      show Tm.lett _ (Tm.lett ((Tm.app p q).weaken.subst σ.lift) _)
        = Tm.lett _ (Tm.lett ((Tm.app p q).subst σ).weaken _)
      rw [tm_weaken_subst]; rfl
  | .app _ _, .lett t u => by
      show Tm.lett _ (Tm.lett ((Tm.lett t u).weaken.subst σ.lift) _)
        = Tm.lett _ (Tm.lett ((Tm.lett t u).subst σ).weaken _)
      rw [tm_weaken_subst]; rfl
  | .lett _ _, .val w => by
      show Tm.lett _ (Tm.lett ((Tm.val w).weaken.subst σ.lift) _)
        = Tm.lett _ (Tm.lett ((Tm.val w).subst σ).weaken _)
      rw [tm_weaken_subst]; rfl
  | .lett _ _, .app p q => by
      show Tm.lett _ (Tm.lett ((Tm.app p q).weaken.subst σ.lift) _)
        = Tm.lett _ (Tm.lett ((Tm.app p q).subst σ).weaken _)
      rw [tm_weaken_subst]; rfl
  | .lett _ _, .lett t u => by
      show Tm.lett _ (Tm.lett ((Tm.lett t u).weaken.subst σ.lift) _)
        = Tm.lett _ (Tm.lett ((Tm.lett t u).subst σ).weaken _)
      rw [tm_weaken_subst]; rfl

/-- **The image of a projection commutes with a path substitution.** -/
theorem Proj_subst {s t : Sig} (σ : PathSubst s t) (l : Label) : ∀ (a : Tm s),
    (Proj a l).subst σ = Proj (a.subst σ) l
  | .path _ => rfl
  | .val _ => rfl
  | .app _ _ => rfl
  | .lett _ _ => rfl

/-! ## In the extended target -/

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- `let f = t in f q↑ : T[q]`. -/
def app_letO {t : Tm s} {q : Path s} {S : Ty s} {T : Ty (s,x)}
    (ht : STyo G Δ t (.all S T)) (hq : STy G Δ (.path q) S) :
    STyo G Δ (.lett t (.app (.var .here) q.weaken)) (T.substPath q) :=
  .ty_let ht
    (oretype (open_weaken T q)
      (.ty_all_elim (S := S.weaken) (T := T.rename (Rename.succ (k := .var)).lift)
        (.ty_var rfl) (sincl (weaken_path (.all S T) (fun _ _ => none) hq))))

/-- `let x = u in p↑ x : R`. -/
def pathAppLetO {p : Path s} {u : Tm s} {S R : Ty s}
    (hp : STy G Δ (.path p) (.all S R.weaken)) (hu : STyo G Δ u S) :
    STyo G Δ (.lett u (.app p.weaken (.var .here))) R :=
  .ty_let hu
    (oretype (open_lift R.weaken)
      (.ty_all_elim (S := S.weaken) (T := R.weaken.rename (Rename.succ (k := .var)).lift)
        (sincl (weaken_path S (fun _ _ => none) hp)) (.ty_var rfl)))

/-- `let f = t in let x = u↑ in f↑ x : R`. -/
def app2_letO {t u : Tm s} {S R : Ty s}
    (ht : STyo G Δ t (.all S R.weaken)) (hu : STyo G Δ u S) :
    STyo G Δ (.lett t (.lett u.weaken (.app (.var (.there .here)) (.var .here)))) R :=
  .ty_let ht
    (.ty_let (oweaken_tm (.all S R.weaken) (fun _ _ => none) hu)
      (oretype (app2_type R)
        (.ty_all_elim (S := S.weaken.weaken)
          (T := (R.weaken.rename (Rename.succ (k := .var)).lift).rename
            (Rename.succ (k := .var)).lift)
          (.ty_var rfl) (.ty_var rfl))))

/-- The image of an application at a path. -/
def appPathTyO : {t₁ : Tm s} → {q : Path s} → {S : Ty s} → {T : Ty (s,x)} →
    STyo G Δ t₁ (.all S T) → STy G Δ (.path q) S → STyo G Δ (App t₁ (.path q)) (T.substPath q)
  | .path _, _, _, _, h₁, h₂ => .ty_all_elim h₁ (sincl h₂)
  | .val _, _, _, _, h₁, h₂ => app_letO h₁ h₂
  | .app _ _, _, _, _, h₁, h₂ => app_letO h₁ h₂
  | .lett _ _, _, _, _, h₁, h₂ => app_letO h₁ h₂

/-- The image of a non-dependent application. -/
def appTmTyO : {t₁ t₂ : Tm s} → {S R : Ty s} →
    STyo G Δ t₁ (.all S R.weaken) → STyo G Δ t₂ S → STyo G Δ (App t₁ t₂) R
  | .path _, .path q, _, R, h₁, h₂ => oretype (Ty.weaken_substPath R q) (.ty_all_elim h₁ h₂)
  | .path _, .val _, _, _, h₁, h₂ => pathAppLetO (toSpathO h₁) h₂
  | .path _, .app _ _, _, _, h₁, h₂ => pathAppLetO (toSpathO h₁) h₂
  | .path _, .lett _ _, _, _, h₁, h₂ => pathAppLetO (toSpathO h₁) h₂
  | .val _, .path q, _, R, h₁, h₂ =>
      oretype (Ty.weaken_substPath R q) (app_letO h₁ (toSpathO h₂))
  | .app _ _, .path q, _, R, h₁, h₂ =>
      oretype (Ty.weaken_substPath R q) (app_letO h₁ (toSpathO h₂))
  | .lett _ _, .path q, _, R, h₁, h₂ =>
      oretype (Ty.weaken_substPath R q) (app_letO h₁ (toSpathO h₂))
  | .val _, .val _, _, _, h₁, h₂ => app2_letO h₁ h₂
  | .val _, .app _ _, _, _, h₁, h₂ => app2_letO h₁ h₂
  | .val _, .lett _ _, _, _, h₁, h₂ => app2_letO h₁ h₂
  | .app _ _, .val _, _, _, h₁, h₂ => app2_letO h₁ h₂
  | .app _ _, .app _ _, _, _, h₁, h₂ => app2_letO h₁ h₂
  | .app _ _, .lett _ _, _, _, h₁, h₂ => app2_letO h₁ h₂
  | .lett _ _, .val _, _, _, h₁, h₂ => app2_letO h₁ h₂
  | .lett _ _, .app _ _, _, _, h₁, h₂ => app2_letO h₁ h₂
  | .lett _ _, .lett _ _, _, _, h₁, h₂ => app2_letO h₁ h₂

/-- The image of a projection. -/
def projTmTyO : {t : Tm s} → {a : Label} → {T : Ty s} →
    STyo G Δ t (.rcd (.trm a T)) → STyo G Δ (Proj t a) T
  | .path _, _, _, h => .ty_new_elim h
  | .val _, _, _, h => .ty_let h (.ty_new_elim (.ty_var rfl))
  | .app _ _, _, _, h => .ty_let h (.ty_new_elim (.ty_var rfl))
  | .lett _ _, _, _, h => .ty_let h (.ty_new_elim (.ty_var rfl))

/-! ## In the fragment -/

/-- `let f = t in f q↑ : T[q]`. -/
def app_letF {t : Tm s} {q : Path s} {S : Ty s} {T : Ty (s,x)}
    (ht : FTy G Δ t (.all S T)) (hq : STy G Δ (.path q) S) :
    FTy G Δ (.lett t (.app (.var .here) q.weaken)) (T.substPath q) :=
  .ty_let ht
    (fretype (open_weaken T q)
      (.ty_all_elim (S := S.weaken) (T := T.rename (Rename.succ (k := .var)).lift)
        (.ty_var rfl) (inclPath (weaken_path (.all S T) (fun _ _ => none) hq))))

/-- `let x = u in p↑ x : R`. -/
def pathAppLetF {p : Path s} {u : Tm s} {S R : Ty s}
    (hp : STy G Δ (.path p) (.all S R.weaken)) (hu : FTy G Δ u S) :
    FTy G Δ (.lett u (.app p.weaken (.var .here))) R :=
  .ty_let hu
    (fretype (open_lift R.weaken)
      (.ty_all_elim (S := S.weaken) (T := R.weaken.rename (Rename.succ (k := .var)).lift)
        (inclPath (weaken_path S (fun _ _ => none) hp)) (.ty_var rfl)))

/-- `let f = t in let x = u↑ in f↑ x : R`. -/
def app2_letF {t u : Tm s} {S R : Ty s}
    (ht : FTy G Δ t (.all S R.weaken)) (hu : FTy G Δ u S) :
    FTy G Δ (.lett t (.lett u.weaken (.app (.var (.there .here)) (.var .here)))) R :=
  .ty_let ht
    (.ty_let (fweaken_tm (.all S R.weaken) (fun _ _ => none) hu)
      (fretype (app2_type R)
        (.ty_all_elim (S := S.weaken.weaken)
          (T := (R.weaken.rename (Rename.succ (k := .var)).lift).rename
            (Rename.succ (k := .var)).lift)
          (.ty_var rfl) (.ty_var rfl))))

/-- The image of an application at a path. -/
def appPathTyF : {t₁ : Tm s} → {q : Path s} → {S : Ty s} → {T : Ty (s,x)} →
    FTy G Δ t₁ (.all S T) → STy G Δ (.path q) S → FTy G Δ (App t₁ (.path q)) (T.substPath q)
  | .path _, _, _, _, h₁, h₂ => .ty_all_elim h₁ (inclPath h₂)
  | .val _, _, _, _, h₁, h₂ => app_letF h₁ h₂
  | .app _ _, _, _, _, h₁, h₂ => app_letF h₁ h₂
  | .lett _ _, _, _, _, h₁, h₂ => app_letF h₁ h₂

/-- The image of a non-dependent application. -/
def appTmTyF : {t₁ t₂ : Tm s} → {S R : Ty s} →
    FTy G Δ t₁ (.all S R.weaken) → FTy G Δ t₂ S → FTy G Δ (App t₁ t₂) R
  | .path _, .path q, _, R, h₁, h₂ => fretype (Ty.weaken_substPath R q) (.ty_all_elim h₁ h₂)
  | .path _, .val _, _, _, h₁, h₂ => pathAppLetF (toSpath h₁) h₂
  | .path _, .app _ _, _, _, h₁, h₂ => pathAppLetF (toSpath h₁) h₂
  | .path _, .lett _ _, _, _, h₁, h₂ => pathAppLetF (toSpath h₁) h₂
  | .val _, .path q, _, R, h₁, h₂ =>
      fretype (Ty.weaken_substPath R q) (app_letF h₁ (toSpath h₂))
  | .app _ _, .path q, _, R, h₁, h₂ =>
      fretype (Ty.weaken_substPath R q) (app_letF h₁ (toSpath h₂))
  | .lett _ _, .path q, _, R, h₁, h₂ =>
      fretype (Ty.weaken_substPath R q) (app_letF h₁ (toSpath h₂))
  | .val _, .val _, _, _, h₁, h₂ => app2_letF h₁ h₂
  | .val _, .app _ _, _, _, h₁, h₂ => app2_letF h₁ h₂
  | .val _, .lett _ _, _, _, h₁, h₂ => app2_letF h₁ h₂
  | .app _ _, .val _, _, _, h₁, h₂ => app2_letF h₁ h₂
  | .app _ _, .app _ _, _, _, h₁, h₂ => app2_letF h₁ h₂
  | .app _ _, .lett _ _, _, _, h₁, h₂ => app2_letF h₁ h₂
  | .lett _ _, .val _, _, _, h₁, h₂ => app2_letF h₁ h₂
  | .lett _ _, .app _ _, _, _, h₁, h₂ => app2_letF h₁ h₂
  | .lett _ _, .lett _ _, _, _, h₁, h₂ => app2_letF h₁ h₂

/-- The image of a projection. -/
def projTmTyF : {t : Tm s} → {a : Label} → {T : Ty s} →
    FTy G Δ t (.rcd (.trm a T)) → FTy G Δ (Proj t a) T
  | .path _, _, _, h => .ty_new_elim h
  | .val _, _, _, h => .ty_let h (.ty_new_elim (.ty_var rfl))
  | .app _ _, _, _, h => .ty_let h (.ty_new_elim (.ty_var rfl))
  | .lett _ _, _, _, h => .ty_let h (.ty_new_elim (.ty_var rfl))

end

end CovOpenProof

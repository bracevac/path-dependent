import EmptyObj.Rename

/-!
# Port of `CovOpenProof/Apps.lean` to the candidate judgments (GDOT-78)

**Generated.**  From `namespace EmptyP` to the end, this file is the text of the accepted module
`CovOpenProof/Apps.lean` of GDOT-74 (sha256
f9033d811981c57640d38c230d8500ddeab39c5f6d39f33246e1aa8ebb6bb6be; the same bytes in the package
`tower/`), from its `namespace` line, with these names replaced everywhere: `STyo`, `SDefo`,
`SDefso`, `SSubo` by `STye`, `SDefe`, `SDefse`, `SSube`; `F1o`, `Memso`, `F1otop` by `F1e`, `Memse`,
`F1etop`; `sincl…` by `esincl…`; the contract names by those of `EmptyObj/Contracts.lean`; `oelab…`
by `eelab…`.  The namespace is `EmptyP`, and `CovOpenProof` is opened for the accepted declarations
that are not ported: the inner contracts and their helpers.  A declaration of this file hides the
accepted one of the same short name.

**Added to the accepted text:** nothing.

Copied comments speak of GDOT-74 and of "the frozen contracts"; here the contracts are those of the
candidate.
-/

namespace EmptyP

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
open CovOpenProof
open EmptyQ
open EmptyC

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
    (ht : STye G Δ t (.all S T)) (hq : STy G Δ (.path q) S) :
    STye G Δ (.lett t (.app (.var .here) q.weaken)) (T.substPath q) :=
  .ty_let ht
    (oretype (open_weaken T q)
      (.ty_all_elim (S := S.weaken) (T := T.rename (Rename.succ (k := .var)).lift)
        (.ty_var rfl) (esincl (weaken_path (.all S T) (fun _ _ => none) hq))))

/-- `let x = u in p↑ x : R`. -/
def pathAppLetO {p : Path s} {u : Tm s} {S R : Ty s}
    (hp : STy G Δ (.path p) (.all S R.weaken)) (hu : STye G Δ u S) :
    STye G Δ (.lett u (.app p.weaken (.var .here))) R :=
  .ty_let hu
    (oretype (open_lift R.weaken)
      (.ty_all_elim (S := S.weaken) (T := R.weaken.rename (Rename.succ (k := .var)).lift)
        (esincl (weaken_path S (fun _ _ => none) hp)) (.ty_var rfl)))

/-- `let f = t in let x = u↑ in f↑ x : R`. -/
def app2_letO {t u : Tm s} {S R : Ty s}
    (ht : STye G Δ t (.all S R.weaken)) (hu : STye G Δ u S) :
    STye G Δ (.lett t (.lett u.weaken (.app (.var (.there .here)) (.var .here)))) R :=
  .ty_let ht
    (.ty_let (oweaken_tm (.all S R.weaken) (fun _ _ => none) hu)
      (oretype (app2_type R)
        (.ty_all_elim (S := S.weaken.weaken)
          (T := (R.weaken.rename (Rename.succ (k := .var)).lift).rename
            (Rename.succ (k := .var)).lift)
          (.ty_var rfl) (.ty_var rfl))))

/-- The image of an application at a path. -/
def appPathTyO : {t₁ : Tm s} → {q : Path s} → {S : Ty s} → {T : Ty (s,x)} →
    STye G Δ t₁ (.all S T) → STy G Δ (.path q) S → STye G Δ (App t₁ (.path q)) (T.substPath q)
  | .path _, _, _, _, h₁, h₂ => .ty_all_elim h₁ (esincl h₂)
  | .val _, _, _, _, h₁, h₂ => app_letO h₁ h₂
  | .app _ _, _, _, _, h₁, h₂ => app_letO h₁ h₂
  | .lett _ _, _, _, _, h₁, h₂ => app_letO h₁ h₂

/-- The image of a non-dependent application. -/
def appTmTyO : {t₁ t₂ : Tm s} → {S R : Ty s} →
    STye G Δ t₁ (.all S R.weaken) → STye G Δ t₂ S → STye G Δ (App t₁ t₂) R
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
    STye G Δ t (.rcd (.trm a T)) → STye G Δ (Proj t a) T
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

end EmptyP

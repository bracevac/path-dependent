import Coercions.Direct.Archive.CoPDotFix.Core

/-!
# CoPDot-Fix Subst: renaming, coercion substitution, `psubst`, `Repl.elab`, and evidence substitution `ESub`
-/

namespace CoPDotFix

open Paths.FCdot (Kind Sig BVar Rename Label Path PathSubst)

/-! ## 1. Path & Type helper laws -/

theorem Path.ext_rename (p : Path s1) (bs : List Label) (ρ : Rename s1 s2) :
    (p.ext bs).rename ρ = (p.rename ρ).ext bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons a bs ih => exact ih (.sel p a)

theorem Path.ext_subst_eq (p : Path s1) (bs : List Label) (σ : PathSubst s1 s2) :
    (p.ext bs).subst σ = (p.subst σ).ext bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons a bs ih => exact ih (.sel p a)

theorem Path.weaken_rename (p : Path s1) (ρ : Rename s1 s2) :
    (p.rename (Rename.succ (k := .var))).rename (ρ.lift (k := .var)) =
      (p.rename ρ).rename (Rename.succ (k := .var)) := by
  induction p with
  | var x => rfl
  | sel p a ih => simp only [Path.rename, ih]

theorem Ty.weaken_rename (T : Ty s1) (ρ : Rename s1 s2) :
    T.weaken.rename ρ.lift = (T.rename ρ).weaken := by
  simp only [Ty.weaken, Ty.rename_rename]; congr 1

theorem Ty.weaken_subst_lift (T : Ty s1) (σ : PathSubst s1 s2) :
    T.weaken.subst σ.lift = (T.subst σ).weaken := by
  rw [Ty.weaken, Ty.weaken, ← Ty.subst_ofRename, ← Ty.subst_ofRename, Ty.subst_subst, Ty.subst_subst]
  congr 1; apply PathSubst.funext'; intro y
  exact (Path.subst_ofRename (σ.var y) Rename.succ).symm

theorem Ty.substPath_rename (T : Ty (s1,x)) (p : Path s1) (ρ : Rename s1 s2) :
    (T.substPath p).rename ρ = (T.rename ρ.lift).substPath (p.rename ρ) := by
  rw [← Ty.subst_ofRename, Ty.substPath, Ty.substPath, Ty.subst_subst,
    ← Ty.subst_ofRename, Ty.subst_subst]
  congr 1; apply PathSubst.funext'; intro y
  cases y with
  | here => exact Path.subst_ofRename p ρ
  | there _ => rfl

theorem CoEnv.weaken_rename (Φ : CoEnv s1 n) (ρ : Rename s1 s2) :
    Φ.weaken.rename ρ.lift = (Φ.rename ρ).weaken := by
  funext i; simp only [CoEnv.weaken, CoEnv.rename]
  rcases Φ i with ⟨o', S', T'⟩
  have ho : Option.map (fun p : Path (s1,x) => p.rename (ρ.lift (k := .var)))
        (Option.map (fun p : Path s1 => p.rename (Rename.succ (k := .var))) o') =
      Option.map (fun p : Path s2 => p.rename (Rename.succ (k := .var)))
        (Option.map (fun p : Path s1 => p.rename ρ) o') := by
    cases o' with
    | none => rfl
    | some p => exact congrArg some (Path.weaken_rename p ρ)
  exact Prod.ext ho (Prod.ext (Ty.weaken_rename S' ρ) (Ty.weaken_rename T' ρ))

theorem CoEnv.cons_rename (Φ : CoEnv s1 n) (o : Option (Path s1)) (S T : Ty s1) (ρ : Rename s1 s2) :
    (Φ.cons (o, S, T)).rename ρ = (Φ.rename ρ).cons (o.map (·.rename ρ), S.rename ρ, T.rename ρ) := by
  funext i; cases i using Fin.cases <;> rfl

def CoEnv.psubst (Φ : CoEnv s1 n) (σ : PathSubst s1 s2) : CoEnv s2 n :=
  fun i => let (o, S, T) := Φ i; (o.map (·.subst σ), S.subst σ, T.subst σ)

theorem CoEnv.weaken_psubst (Φ : CoEnv s1 n) (σ : PathSubst s1 s2) :
    Φ.weaken.psubst σ.lift = (Φ.psubst σ).weaken := by
  funext i; simp only [CoEnv.weaken, CoEnv.rename, CoEnv.psubst]
  rcases Φ i with ⟨o', S', T'⟩
  have ho : Option.map (fun p : Path (s1,x) => p.subst σ.lift)
        (Option.map (fun p : Path s1 => p.rename (Rename.succ (k := .var))) o') =
      Option.map (fun p : Path s2 => p.rename (Rename.succ (k := .var)))
        (Option.map (fun p : Path s1 => p.subst σ) o') := by
    cases o' with
    | none => rfl
    | some p => exact congrArg some (Path.weaken_subst_lift p σ)
  exact Prod.ext ho (Prod.ext (Ty.weaken_subst_lift S' σ) (Ty.weaken_subst_lift T' σ))

theorem CoEnv.cons_psubst (Φ : CoEnv s1 n) (o : Option (Path s1)) (S T : Ty s1) (σ : PathSubst s1 s2) :
    (Φ.cons (o, S, T)).psubst σ = (Φ.psubst σ).cons (o.map (·.subst σ), S.subst σ, T.subst σ) := by
  funext i; cases i using Fin.cases <;> rfl

theorem PathCo.path_rename : ∀ (P : PathCo s1 n) (ρ : Rename s1 s2),
    (P.rename ρ).path = P.path.rename ρ
  | .var _, _ => rfl
  | .sel P _, ρ => by simp only [PathCo.rename, PathCo.path, Path.rename, PathCo.path_rename P ρ]
  | .fldI _ _ _, _ => rfl
  | .sngl P _, ρ => PathCo.path_rename P ρ
  | .selS P _ _, ρ => by simp only [PathCo.rename, PathCo.path, Path.rename, PathCo.path_rename P ρ]
  | .both P _, ρ => PathCo.path_rename P ρ
  | .cast P _, ρ => PathCo.path_rename P ρ

theorem PathCo.path_crename : ∀ (P : PathCo s n1) (f : Fin n1 → Fin n2), (P.crename f).path = P.path
  | .var _, _ => rfl
  | .sel P _, f => by simp only [PathCo.crename, PathCo.path, PathCo.path_crename P f]
  | .fldI _ _ _, _ => rfl
  | .sngl P _, f => PathCo.path_crename P f
  | .selS P _ _, f => by simp only [PathCo.crename, PathCo.path, PathCo.path_crename P f]
  | .both P _, f => PathCo.path_crename P f
  | .cast P _, f => PathCo.path_crename P f

theorem PathCo.path_csubstCo : ∀ (P : PathCo s n1) (f : Fin n1 → Co s n2), (P.csubstCo f).path = P.path
  | .var _, _ => rfl
  | .sel P _, f => by simp only [PathCo.csubstCo, PathCo.path, PathCo.path_csubstCo P f]
  | .fldI _ _ _, _ => rfl
  | .sngl P _, f => PathCo.path_csubstCo P f
  | .selS P _ _, f => by simp only [PathCo.csubstCo, PathCo.path, PathCo.path_csubstCo P f]
  | .both P _, f => PathCo.path_csubstCo P f
  | .cast P _, f => PathCo.path_csubstCo P f

/-! ## 2. `okRoots` laws -/

mutual

theorem Co.okRoots_mono : ∀ {s n} {ok1 ok2 : BVar s .var → Bool},
    (∀ x, ok1 x = true → ok2 x = true) → (c : Co s n) → c.okRoots ok1 = true → c.okRoots ok2 = true
  | _, _, _, _, _, .id, _ | _, _, _, _, _, .top, _ | _, _, _, _, _, .bot, _
  | _, _, _, _, _, .unfold, _ | _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, .fold, _
  | _, _, _, _, _, .distL, _ | _, _, _, _, _, .cvar _, _ => rfl
  | _, _, _, _, h, .seq c d, hc | _, _, _, _, h, .pair c d, hc | _, _, _, _, h, .case c d, hc
  | _, _, _, _, h, .typ _ c d, hc => by
      simp only [Co.okRoots, Bool.and_eq_true] at hc ⊢
      exact ⟨Co.okRoots_mono h c hc.1, Co.okRoots_mono h d hc.2⟩
  | _, _, _, _, h, .andL c, hc | _, _, _, _, h, .andR c, hc | _, _, _, _, h, .inl c, hc
  | _, _, _, _, h, .inr c, hc | _, _, _, _, h, .fld _ c, hc
  | _, _, _, _, h, .fix c, hc => Co.okRoots_mono h c hc
  | _, _, _, _, h, .all c d, hc => by
      simp only [Co.okRoots, Bool.and_eq_true] at hc ⊢
      exact ⟨Co.okRoots_mono h c hc.1,
        Co.okRoots_mono (fun x hx => by cases x with | here => rfl | there y => exact h y hx) d hc.2⟩
  | _, _, _, _, h, .mu c, hc =>
      Co.okRoots_mono (fun x hx => by cases x with | here => rfl | there y => exact h y hx) c hc
  | _, _, _, _, h, .up P _, hc | _, _, _, _, h, .down P _, hc
  | _, _, _, _, h, .convSel _ P _ _ _, hc | _, _, _, _, h, .convSngl _ P _ _, hc =>
      PathCo.okRoots_mono h P hc
  | _, _, _, _, h, .boxDown P _ c, hc => by
      simp only [Co.okRoots, Bool.and_eq_true] at hc ⊢
      exact ⟨PathCo.okRoots_mono h P hc.1, Co.okRoots_mono h c hc.2⟩

theorem PathCo.okRoots_mono : ∀ {s n} {ok1 ok2 : BVar s .var → Bool},
    (∀ x, ok1 x = true → ok2 x = true) → (P : PathCo s n) → P.okRoots ok1 = true → P.okRoots ok2 = true
  | _, _, _, _, h, .var x, hp => h x hp
  | _, _, _, _, h, .sel P _, hp | _, _, _, _, h, .fldI _ _ P, hp => PathCo.okRoots_mono h P hp
  | _, _, _, _, h, .sngl P Q, hp | _, _, _, _, h, .selS P _ Q, hp | _, _, _, _, h, .both P Q, hp => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hp ⊢
      exact ⟨PathCo.okRoots_mono h P hp.1, PathCo.okRoots_mono h Q hp.2⟩
  | _, _, _, _, h, .cast P c, hp => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hp ⊢
      exact ⟨PathCo.okRoots_mono h P hp.1, Co.okRoots_mono h c hp.2⟩

end

mutual

theorem Co.okRoots_true : ∀ {s n} (c : Co s n), c.okRoots (fun _ => true) = true
  | _, _, .id | _, _, .top | _, _, .bot | _, _, .unfold | _, _, .unfoldFree | _, _, .fold
  | _, _, .distL | _, _, .cvar _ => rfl
  | _, _, .seq c d | _, _, .pair c d | _, _, .case c d | _, _, .typ _ c d => by
      simp only [Co.okRoots, Co.okRoots_true c, Co.okRoots_true d, Bool.and_true]
  | _, _, .andL c | _, _, .andR c | _, _, .inl c | _, _, .inr c | _, _, .fld _ c | _, _, .fix c => Co.okRoots_true c
  | _, _, .all c d => by
      simp only [Co.okRoots, Co.okRoots_true c, Bool.true_and]
      exact Co.okRoots_mono (fun x _ => by cases x <;> rfl) d (Co.okRoots_true d)
  | _, _, .mu c => Co.okRoots_mono (fun x _ => by cases x <;> rfl) c (Co.okRoots_true c)
  | _, _, .up P _ | _, _, .down P _ | _, _, .convSel _ P _ _ _ | _, _, .convSngl _ P _ _ =>
      PathCo.okRoots_true P
  | _, _, .boxDown P _ c => by
      simp only [Co.okRoots, PathCo.okRoots_true P, Co.okRoots_true c, Bool.and_true]

theorem PathCo.okRoots_true : ∀ {s n} (P : PathCo s n), P.okRoots (fun _ => true) = true
  | _, _, .var _ => rfl
  | _, _, .sel P _ | _, _, .fldI _ _ P => PathCo.okRoots_true P
  | _, _, .sngl P Q | _, _, .selS P _ Q | _, _, .both P Q => by
      simp only [PathCo.okRoots, PathCo.okRoots_true P, PathCo.okRoots_true Q, Bool.and_true]
  | _, _, .cast P c => by
      simp only [PathCo.okRoots, PathCo.okRoots_true P, Co.okRoots_true c, Bool.and_true]

end

mutual

theorem Co.okRoots_rename : ∀ {s1 s2 n} {ρ : Rename s1 s2} {ok1 : BVar s1 .var → Bool} {ok2 : BVar s2 .var → Bool},
    (∀ x, ok1 x = true → ok2 (ρ.var x) = true) → (c : Co s1 n) → c.okRoots ok1 = true →
    (c.rename ρ).okRoots ok2 = true
  | _, _, _, _, _, _, _, .id, _ | _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, _, _, .fold, _
  | _, _, _, _, _, _, _, .distL, _ | _, _, _, _, _, _, _, .cvar _, _ => rfl
  | _, _, _, _, _, _, h, .seq c d, hc | _, _, _, _, _, _, h, .pair c d, hc
  | _, _, _, _, _, _, h, .case c d, hc | _, _, _, _, _, _, h, .typ _ c d, hc => by
      simp only [Co.rename, Co.okRoots, Bool.and_eq_true] at hc ⊢
      exact ⟨Co.okRoots_rename h c hc.1, Co.okRoots_rename h d hc.2⟩
  | _, _, _, _, _, _, h, .andL c, hc | _, _, _, _, _, _, h, .andR c, hc
  | _, _, _, _, _, _, h, .inl c, hc | _, _, _, _, _, _, h, .inr c, hc
  | _, _, _, _, _, _, h, .fld _ c, hc | _, _, _, _, _, _, h, .fix c, hc =>
      Co.okRoots_rename h c hc
  | _, _, _, _, _, _, h, .all c d, hc => by
      simp only [Co.rename, Co.okRoots, Bool.and_eq_true] at hc ⊢
      exact ⟨Co.okRoots_rename h c hc.1,
        Co.okRoots_rename (fun x hx => by cases x with | here => rfl | there y => exact h y hx) d hc.2⟩
  | _, _, _, _, _, _, h, .mu c, hc =>
      Co.okRoots_rename (fun x hx => by cases x with | here => rfl | there y => exact h y hx) c hc
  | _, _, _, _, _, _, h, .up P _, hc | _, _, _, _, _, _, h, .down P _, hc
  | _, _, _, _, _, _, h, .convSel _ P _ _ _, hc | _, _, _, _, _, _, h, .convSngl _ P _ _, hc =>
      PathCo.okRoots_rename h P hc
  | _, _, _, _, _, _, h, .boxDown P _ c, hc => by
      simp only [Co.rename, Co.okRoots, Bool.and_eq_true] at hc ⊢
      exact ⟨PathCo.okRoots_rename h P hc.1, Co.okRoots_rename h c hc.2⟩

theorem PathCo.okRoots_rename : ∀ {s1 s2 n} {ρ : Rename s1 s2} {ok1 : BVar s1 .var → Bool} {ok2 : BVar s2 .var → Bool},
    (∀ x, ok1 x = true → ok2 (ρ.var x) = true) → (P : PathCo s1 n) → P.okRoots ok1 = true →
    (P.rename ρ).okRoots ok2 = true
  | _, _, _, _, _, _, h, .var x, hp => h x hp
  | _, _, _, _, _, _, h, .sel P _, hp | _, _, _, _, _, _, h, .fldI _ _ P, hp =>
      PathCo.okRoots_rename h P hp
  | _, _, _, _, _, _, h, .sngl P Q, hp | _, _, _, _, _, _, h, .selS P _ Q, hp | _, _, _, _, _, _, h, .both P Q, hp => by
      simp only [PathCo.rename, PathCo.okRoots, Bool.and_eq_true] at hp ⊢
      exact ⟨PathCo.okRoots_rename h P hp.1, PathCo.okRoots_rename h Q hp.2⟩
  | _, _, _, _, _, _, h, .cast P c, hp => by
      simp only [PathCo.rename, PathCo.okRoots, Bool.and_eq_true] at hp ⊢
      exact ⟨PathCo.okRoots_rename h P hp.1, Co.okRoots_rename h c hp.2⟩

end

theorem Co.okRoots_weaken_blockHere (c : Co s n) : c.weaken.okRoots blockHere = true :=
  Co.okRoots_rename (ok1 := fun _ => true) (ok2 := blockHere) (fun _ _ => rfl) c (Co.okRoots_true c)

theorem PathCo.okRoots_weaken_blockHere (P : PathCo s n) : P.weaken.okRoots blockHere = true :=
  PathCo.okRoots_rename (ok1 := fun _ => true) (ok2 := blockHere) (fun _ _ => rfl) P (PathCo.okRoots_true P)

mutual

theorem Co.okRoots_crename : ∀ {s n1 n2} (ok : BVar s .var → Bool) (c : Co s n1) (f : Fin n1 → Fin n2),
    (c.crename f).okRoots ok = c.okRoots ok
  | _, _, _, _, .id, _ | _, _, _, _, .top, _ | _, _, _, _, .bot, _
  | _, _, _, _, .unfold, _ | _, _, _, _, .unfoldFree, _ | _, _, _, _, .fold, _
  | _, _, _, _, .distL, _ | _, _, _, _, .cvar _, _ => rfl
  | _, _, _, ok, .seq c d, f | _, _, _, ok, .pair c d, f | _, _, _, ok, .case c d, f
  | _, _, _, ok, .typ _ c d, f => by
      simp only [Co.crename, Co.okRoots, Co.okRoots_crename ok c f, Co.okRoots_crename ok d f]
  | _, _, _, ok, .andL c, f | _, _, _, ok, .andR c, f | _, _, _, ok, .inl c, f
  | _, _, _, ok, .inr c, f | _, _, _, ok, .fld _ c, f =>
      Co.okRoots_crename ok c f
  | _, _, _, ok, .fix c, f => Co.okRoots_crename ok c (liftFin f)
  | _, _, _, ok, .all c d, f => by
      simp only [Co.crename, Co.okRoots, Co.okRoots_crename ok c f, Co.okRoots_crename (liftAllow ok) d f]
  | _, _, _, ok, .mu c, f => Co.okRoots_crename (liftAllow ok) c f
  | _, _, _, ok, .up P _, f | _, _, _, ok, .down P _, f | _, _, _, ok, .convSel _ P _ _ _, f
  | _, _, _, ok, .convSngl _ P _ _, f => PathCo.okRoots_crename ok P f
  | _, _, _, ok, .boxDown P _ c, f => by
      simp only [Co.crename, Co.okRoots, PathCo.okRoots_crename ok P f, Co.okRoots_crename ok c f]

theorem PathCo.okRoots_crename : ∀ {s n1 n2} (ok : BVar s .var → Bool) (P : PathCo s n1) (f : Fin n1 → Fin n2),
    (P.crename f).okRoots ok = P.okRoots ok
  | _, _, _, _, .var _, _ => rfl
  | _, _, _, ok, .sel P _, f | _, _, _, ok, .fldI _ _ P, f =>
      PathCo.okRoots_crename ok P f
  | _, _, _, ok, .selS P _ Q, f => by
      simp only [PathCo.crename, PathCo.okRoots, PathCo.okRoots_crename ok P f]
  | _, _, _, ok, .sngl P Q, f | _, _, _, ok, .both P Q, f => by
      simp only [PathCo.crename, PathCo.okRoots, PathCo.okRoots_crename ok P f, PathCo.okRoots_crename ok Q f]
  | _, _, _, ok, .cast P c, f => by
      simp only [PathCo.crename, PathCo.okRoots, PathCo.okRoots_crename ok P f, Co.okRoots_crename ok c f]

end

mutual

theorem Co.okRoots_csubstCo : ∀ {s n1 n2} (ok : BVar s .var → Bool) (c : Co s n1) (f : Fin n1 → Co s n2),
    c.okRoots ok = true → (∀ i, (f i).okRoots ok = true) → (c.csubstCo f).okRoots ok = true
  | _, _, _, _, .id, _, _, _ | _, _, _, _, .top, _, _, _ | _, _, _, _, .bot, _, _, _
  | _, _, _, _, .unfold, _, _, _ | _, _, _, _, .unfoldFree, _, _, _ | _, _, _, _, .fold, _, _, _
  | _, _, _, _, .distL, _, _, _ => rfl
  | _, _, _, _, .cvar i, _, _, hf => hf i
  | _, _, _, ok, .seq c d, f, h, hf | _, _, _, ok, .pair c d, f, h, hf
  | _, _, _, ok, .case c d, f, h, hf | _, _, _, ok, .typ _ c d, f, h, hf => by
      simp only [Co.okRoots, Bool.and_eq_true] at h
      exact band_intro (Co.okRoots_csubstCo ok c f h.1 hf) (Co.okRoots_csubstCo ok d f h.2 hf)
  | _, _, _, ok, .andL c, f, h, hf | _, _, _, ok, .andR c, f, h, hf
  | _, _, _, ok, .inl c, f, h, hf | _, _, _, ok, .inr c, f, h, hf | _, _, _, ok, .fld _ c, f, h, hf =>
      Co.okRoots_csubstCo ok c f h hf
  | _, _, _, ok, .all c d, f, h, hf => by
      simp only [Co.okRoots, Bool.and_eq_true] at h
      have hfw : ∀ i, (f i).weaken.okRoots (liftAllow ok) = true :=
        fun i => Co.okRoots_rename (fun _ hx => hx) (f i) (hf i)
      exact band_intro (Co.okRoots_csubstCo ok c f h.1 hf) (Co.okRoots_csubstCo (liftAllow ok) d _ h.2 hfw)
  | _, _, _, ok, .mu c, f, h, hf =>
      Co.okRoots_csubstCo (liftAllow ok) c _ h
        (fun i => Co.okRoots_rename (fun _ hx => hx) (f i) (hf i))
  | _, _, _, ok, .up P _, f, h, hf | _, _, _, ok, .down P _, f, h, hf
  | _, _, _, ok, .convSel _ P _ _ _, f, h, hf | _, _, _, ok, .convSngl _ P _ _, f, h, hf =>
      PathCo.okRoots_csubstCo ok P f h hf
  | _, _, _, ok, .boxDown P _ c, f, h, hf => by
      simp only [Co.okRoots, Bool.and_eq_true] at h
      exact band_intro (PathCo.okRoots_csubstCo ok P f h.1 hf) (Co.okRoots_csubstCo ok c f h.2 hf)
  | _, _, _, ok, .fix c, f, h, hf =>
      Co.okRoots_csubstCo ok c (liftCoSub f) h (fun i => by
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rw [liftCoSub, Fin.cases_succ, Co.cweaken, Co.okRoots_crename]; exact hf j)

theorem PathCo.okRoots_csubstCo : ∀ {s n1 n2} (ok : BVar s .var → Bool) (P : PathCo s n1) (f : Fin n1 → Co s n2),
    P.okRoots ok = true → (∀ i, (f i).okRoots ok = true) → (P.csubstCo f).okRoots ok = true
  | _, _, _, _, .var _, _, h, _ => h
  | _, _, _, ok, .sel P _, f, h, hf | _, _, _, ok, .fldI _ _ P, f, h, hf =>
      PathCo.okRoots_csubstCo ok P f h hf
  | _, _, _, ok, .selS P _ Q, f, h, hf => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at h
      exact band_intro (PathCo.okRoots_csubstCo ok P f h.1 hf) h.2
  | _, _, _, ok, .sngl P Q, f, h, hf | _, _, _, ok, .both P Q, f, h, hf => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at h
      exact band_intro (PathCo.okRoots_csubstCo ok P f h.1 hf) (PathCo.okRoots_csubstCo ok Q f h.2 hf)
  | _, _, _, ok, .cast P c, f, h, hf => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at h
      exact band_intro (PathCo.okRoots_csubstCo ok P f h.1 hf) (Co.okRoots_csubstCo ok c f h.2 hf)

end

/-! ## 3. Productivity guard laws via `CoSkel` (`PureK`, `ProdSpine`, `ProdPair`, `ProdValid`) -/

mutual

inductive CoSkel : Type where
  | id | top | bot | unfold | unfoldFree | fold | distL | cvar
  | seq (c d : CoSkel) | pair (c d : CoSkel) | case (c d : CoSkel)
  | andL (c : CoSkel) | andR (c : CoSkel) | inl (c : CoSkel) | inr (c : CoSkel)
  | fld (c : CoSkel) | typ (c d : CoSkel) | all (c d : CoSkel) | mu (c : CoSkel) | fix (c : CoSkel)
  | up (P : PathSkel) | down (P : PathSkel) | conv (P : PathSkel)
  | boxDown (P : PathSkel) (c : CoSkel)

inductive PathSkel : Type where
  | var (isBare : Bool)
  | sel (P : PathSkel)
  | fldI (P : PathSkel)
  | sngl (P Q : PathSkel)
  | selS (P : PathSkel)
  | both (P Q : PathSkel)
  | cast (P : PathSkel) (c : CoSkel)

end

mutual

def Co.skel : {s : Sig} → {n : Nat} → (BVar s .var → Bool) → Co s n → CoSkel
  | _, _, _, .id => .id
  | _, _, _, .top => .top
  | _, _, _, .bot => .bot
  | _, _, _, .unfold => .unfold
  | _, _, _, .unfoldFree => .unfoldFree
  | _, _, _, .fold => .fold
  | _, _, _, .distL => .distL
  | _, _, _, .cvar _ => .cvar
  | _, _, b, .seq c d => .seq (c.skel b) (d.skel b)
  | _, _, b, .pair c d => .pair (c.skel b) (d.skel b)
  | _, _, b, .case c d => .case (c.skel b) (d.skel b)
  | _, _, b, .andL c => .andL (c.skel b)
  | _, _, b, .andR c => .andR (c.skel b)
  | _, _, b, .inl c => .inl (c.skel b)
  | _, _, b, .inr c => .inr (c.skel b)
  | _, _, b, .fld _ c => .fld (c.skel b)
  | _, _, b, .typ _ c d => .typ (c.skel b) (d.skel b)
  | _, _, b, .all c d => .all (c.skel b) (d.skel (liftCoerced b))
  | _, _, b, .mu c => .mu (c.skel (liftCoerced b))
  | _, _, b, .fix c => .fix (c.skel b)
  | _, _, b, .up P _ => .up (P.skel b)
  | _, _, b, .down P _ => .down (P.skel b)
  | _, _, b, .convSel _ P _ _ _ | _, _, b, .convSngl _ P _ _ => .conv (P.skel b)
  | _, _, b, .boxDown P _ c => .boxDown (P.skel b) (c.skel b)

def PathCo.skel : {s : Sig} → {n : Nat} → (BVar s .var → Bool) → PathCo s n → PathSkel
  | _, _, b, .var x => .var (b x)
  | _, _, b, .sel P _ => .sel (P.skel b)
  | _, _, b, .fldI _ _ P => .fldI (P.skel b)
  | _, _, b, .sngl P Q => .sngl (P.skel b) (Q.skel b)
  | _, _, b, .selS P _ _ => .selS (P.skel b)
  | _, _, b, .both P Q => .both (P.skel b) (Q.skel b)
  | _, _, b, .cast P c => .cast (P.skel b) (c.skel b)

end

mutual

def CoSkel.pure : CoSkel → Bool
  | .id | .top | .bot | .unfold | .unfoldFree | .fold => true
  | .seq c d | .pair c d | .case c d | .all c d => c.pure && d.pure
  | .andL c | .andR c | .inl c | .inr c | .fld c | .mu c => c.pure
  | .up P | .down P | .conv P => P.pure
  | .distL | .typ _ _ | .boxDown _ _ | .cvar | .fix _ => false

def PathSkel.pure : PathSkel → Bool
  | .var b => b
  | .sel P | .fldI P | .selS P => P.pure
  | .sngl P Q | .both P Q => P.pure && Q.pure
  | .cast P c => P.pure && c.pure

end

mutual

def CoSkel.prodSpine : CoSkel → Bool
  | .id | .top | .bot | .unfold | .unfoldFree | .fold => true
  | .seq c d => c.prodSpine && d.prodSpine
  | .pair c d => c.prodPair && d.prodPair
  | .inl c | .inr c | .fld c => c.prodPair
  | .all c d => c.prodValid && d.prodValid
  | .mu c | .fix c => c.prodSpine
  | .down P | .conv P => P.pure
  | .boxDown P c => P.pure && c.prodPair
  | .cvar | .andL _ | .andR _ | .case _ _ | .distL | .typ _ _ | .up _ => false

def CoSkel.prodPair : CoSkel → Bool
  | .id | .top | .bot | .unfold | .unfoldFree | .fold | .cvar => true
  | .seq c d | .pair c d => c.prodPair && d.prodPair
  | .inl c | .inr c | .fld c | .mu c => c.prodPair
  | .all c d => c.prodValid && d.prodValid
  | .down P | .conv P => P.pure
  | .boxDown P c => P.pure && c.prodPair
  | .fix c => c.prodSpine
  | .andL _ | .andR _ | .case _ _ | .distL | .typ _ _ | .up _ => false

def CoSkel.prodValid : CoSkel → Bool
  | .id | .top | .bot | .unfold | .unfoldFree | .fold | .distL | .cvar => true
  | .seq c d | .pair c d | .case c d | .typ c d | .all c d => c.prodValid && d.prodValid
  | .andL c | .andR c | .inl c | .inr c | .fld c | .mu c => c.prodValid
  | .up P | .down P | .conv P => P.prodValid
  | .boxDown P c => P.prodValid && c.prodValid
  | .fix c => c.prodSpine

def PathSkel.prodValid : PathSkel → Bool
  | .var _ => true
  | .sel P | .fldI P | .selS P => P.prodValid
  | .sngl P Q | .both P Q => P.prodValid && Q.prodValid
  | .cast P c => P.prodValid && c.prodValid

end

mutual

theorem PureK_eq_skel : ∀ {s n} (b : BVar s .var → Bool) (c : Co s n), PureK b c = (c.skel b).pure
  | _, _, _, .id | _, _, _, .top | _, _, _, .bot | _, _, _, .unfold | _, _, _, .unfoldFree
  | _, _, _, .fold | _, _, _, .distL | _, _, _, .typ _ _ _ | _, _, _, .boxDown _ _ _
  | _, _, _, .cvar _ | _, _, _, .fix _ => rfl
  | _, _, b, .seq c d | _, _, b, .pair c d | _, _, b, .case c d => by
      simp only [PureK, Co.skel, CoSkel.pure, PureK_eq_skel b c, PureK_eq_skel b d]
  | _, _, b, .all c d => by
      simp only [PureK, Co.skel, CoSkel.pure, PureK_eq_skel b c, PureK_eq_skel (liftCoerced b) d]
  | _, _, b, .andL c | _, _, b, .andR c | _, _, b, .inl c | _, _, b, .inr c | _, _, b, .fld _ c =>
      PureK_eq_skel b c
  | _, _, b, .mu c => PureK_eq_skel (liftCoerced b) c
  | _, _, b, .up P _ | _, _, b, .down P _ | _, _, b, .convSel _ P _ _ _ | _, _, b, .convSngl _ P _ _ =>
      PurePath_eq_skel b P

theorem PurePath_eq_skel : ∀ {s n} (b : BVar s .var → Bool) (P : PathCo s n), PurePath b P = (P.skel b).pure
  | _, _, _, .var _ => rfl
  | _, _, b, .sel P _ | _, _, b, .fldI _ _ P | _, _, b, .selS P _ _ => PurePath_eq_skel b P
  | _, _, b, .sngl P Q | _, _, b, .both P Q => by
      simp only [PurePath, PathCo.skel, PathSkel.pure, PurePath_eq_skel b P, PurePath_eq_skel b Q]
  | _, _, b, .cast P c => by
      simp only [PurePath, PathCo.skel, PathSkel.pure, PurePath_eq_skel b P, PureK_eq_skel b c]

end

mutual

theorem ProdSpine_eq_skel : ∀ {s n} (b : BVar s .var → Bool) (c : Co s n), ProdSpine b c = (c.skel b).prodSpine
  | _, _, _, .id | _, _, _, .top | _, _, _, .bot | _, _, _, .unfold | _, _, _, .unfoldFree
  | _, _, _, .fold | _, _, _, .cvar _ | _, _, _, .andL _ | _, _, _, .andR _ | _, _, _, .case _ _
  | _, _, _, .distL | _, _, _, .typ _ _ _ | _, _, _, .up _ _ => rfl
  | _, _, b, .seq c d => by
      simp only [ProdSpine, Co.skel, CoSkel.prodSpine, ProdSpine_eq_skel b c, ProdSpine_eq_skel b d]
  | _, _, b, .pair c d => by
      simp only [ProdSpine, Co.skel, CoSkel.prodSpine, ProdPair_eq_skel b c, ProdPair_eq_skel b d]
  | _, _, b, .inl c | _, _, b, .inr c | _, _, b, .fld _ c => ProdPair_eq_skel b c
  | _, _, b, .all c d => by
      simp only [ProdSpine, Co.skel, CoSkel.prodSpine, ProdValid_eq_skel b c, ProdValid_eq_skel (liftCoerced b) d]
  | _, _, b, .mu c => ProdSpine_eq_skel (liftCoerced b) c
  | _, _, b, .fix c => ProdSpine_eq_skel b c
  | _, _, b, .down P _ | _, _, b, .convSel _ P _ _ _ | _, _, b, .convSngl _ P _ _ => PurePath_eq_skel b P
  | _, _, b, .boxDown P _ c => by
      simp only [ProdSpine, Co.skel, CoSkel.prodSpine, PurePath_eq_skel b P, ProdPair_eq_skel b c]

theorem ProdPair_eq_skel : ∀ {s n} (b : BVar s .var → Bool) (c : Co s n), ProdPair b c = (c.skel b).prodPair
  | _, _, _, .id | _, _, _, .top | _, _, _, .bot | _, _, _, .unfold | _, _, _, .unfoldFree
  | _, _, _, .fold | _, _, _, .cvar _ | _, _, _, .andL _ | _, _, _, .andR _ | _, _, _, .case _ _
  | _, _, _, .distL | _, _, _, .typ _ _ _ | _, _, _, .up _ _ => rfl
  | _, _, b, .seq c d | _, _, b, .pair c d => by
      simp only [ProdPair, Co.skel, CoSkel.prodPair, ProdPair_eq_skel b c, ProdPair_eq_skel b d]
  | _, _, b, .inl c | _, _, b, .inr c | _, _, b, .fld _ c => ProdPair_eq_skel b c
  | _, _, b, .all c d => by
      simp only [ProdPair, Co.skel, CoSkel.prodPair, ProdValid_eq_skel b c, ProdValid_eq_skel (liftCoerced b) d]
  | _, _, b, .mu c => ProdPair_eq_skel (liftCoerced b) c
  | _, _, b, .fix c => ProdSpine_eq_skel b c
  | _, _, b, .down P _ | _, _, b, .convSel _ P _ _ _ | _, _, b, .convSngl _ P _ _ => PurePath_eq_skel b P
  | _, _, b, .boxDown P _ c => by
      simp only [ProdPair, Co.skel, CoSkel.prodPair, PurePath_eq_skel b P, ProdPair_eq_skel b c]

theorem ProdValid_eq_skel : ∀ {s n} (b : BVar s .var → Bool) (c : Co s n), ProdValid b c = (c.skel b).prodValid
  | _, _, _, .id | _, _, _, .top | _, _, _, .bot | _, _, _, .unfold | _, _, _, .unfoldFree
  | _, _, _, .fold | _, _, _, .distL | _, _, _, .cvar _ => rfl
  | _, _, b, .seq c d | _, _, b, .pair c d | _, _, b, .case c d | _, _, b, .typ _ c d => by
      simp only [ProdValid, Co.skel, CoSkel.prodValid, ProdValid_eq_skel b c, ProdValid_eq_skel b d]
  | _, _, b, .all c d => by
      simp only [ProdValid, Co.skel, CoSkel.prodValid, ProdValid_eq_skel b c, ProdValid_eq_skel (liftCoerced b) d]
  | _, _, b, .andL c | _, _, b, .andR c | _, _, b, .inl c | _, _, b, .inr c | _, _, b, .fld _ c =>
      ProdValid_eq_skel b c
  | _, _, b, .mu c => ProdValid_eq_skel (liftCoerced b) c
  | _, _, b, .fix c => ProdSpine_eq_skel b c
  | _, _, b, .up P _ | _, _, b, .down P _ | _, _, b, .convSel _ P _ _ _ | _, _, b, .convSngl _ P _ _ =>
      ProdValidPath_eq_skel b P
  | _, _, b, .boxDown P _ c => by
      simp only [ProdValid, Co.skel, CoSkel.prodValid, ProdValidPath_eq_skel b P, ProdValid_eq_skel b c]

theorem ProdValidPath_eq_skel : ∀ {s n} (b : BVar s .var → Bool) (P : PathCo s n),
    ProdValidPath b P = (P.skel b).prodValid
  | _, _, _, .var _ => rfl
  | _, _, b, .sel P _ | _, _, b, .fldI _ _ P | _, _, b, .selS P _ _ => ProdValidPath_eq_skel b P
  | _, _, b, .sngl P Q | _, _, b, .both P Q => by
      simp only [ProdValidPath, PathCo.skel, PathSkel.prodValid, ProdValidPath_eq_skel b P, ProdValidPath_eq_skel b Q]
  | _, _, b, .cast P c => by
      simp only [ProdValidPath, PathCo.skel, PathSkel.prodValid, ProdValidPath_eq_skel b P, ProdValid_eq_skel b c]

end

mutual

def CoSkel.Le : CoSkel → CoSkel → Prop
  | .id, .id | .top, .top | .bot, .bot | .unfold, .unfold | .unfoldFree, .unfoldFree
  | .fold, .fold | .distL, .distL | .cvar, .cvar => True
  | .seq c1 d1, .seq c2 d2 | .pair c1 d1, .pair c2 d2 | .case c1 d1, .case c2 d2
  | .typ c1 d1, .typ c2 d2 | .all c1 d1, .all c2 d2 => c1.Le c2 ∧ d1.Le d2
  | .andL c1, .andL c2 | .andR c1, .andR c2 | .inl c1, .inl c2 | .inr c1, .inr c2
  | .fld c1, .fld c2 | .mu c1, .mu c2 | .fix c1, .fix c2 => c1.Le c2
  | .up P1, .up P2 | .down P1, .down P2 | .conv P1, .conv P2 => P1.Le P2
  | .boxDown P1 c1, .boxDown P2 c2 => P1.Le P2 ∧ c1.Le c2
  | _, _ => False

def PathSkel.Le : PathSkel → PathSkel → Prop
  | .var b1, .var b2 => b1 = true → b2 = true
  | .sel P1, .sel P2 | .fldI P1, .fldI P2 | .selS P1, .selS P2 => P1.Le P2
  | .sngl P1 Q1, .sngl P2 Q2 | .both P1 Q1, .both P2 Q2 => P1.Le P2 ∧ Q1.Le Q2
  | .cast P1 c1, .cast P2 c2 => P1.Le P2 ∧ c1.Le c2
  | _, _ => False

end

mutual

theorem CoSkel.Le.pure : ∀ {c1 c2 : CoSkel}, c1.Le c2 → c1.pure = true → c2.pure = true
  | .id, .id, _, _ | .top, .top, _, _ | .bot, .bot, _, _ | .unfold, .unfold, _, _
  | .unfoldFree, .unfoldFree, _, _ | .fold, .fold, _, _ => rfl
  | .seq c1 d1, .seq c2 d2, h, hc | .pair c1 d1, .pair c2 d2, h, hc | .case c1 d1, .case c2 d2, h, hc
  | .all c1 d1, .all c2 d2, h, hc => by
      simp only [CoSkel.pure, Bool.and_eq_true] at hc ⊢
      exact ⟨CoSkel.Le.pure (c1 := c1) (c2 := c2) h.1 hc.1, CoSkel.Le.pure (c1 := d1) (c2 := d2) h.2 hc.2⟩
  | .andL c1, .andL c2, h, hc | .andR c1, .andR c2, h, hc | .inl c1, .inl c2, h, hc
  | .inr c1, .inr c2, h, hc | .fld c1, .fld c2, h, hc | .mu c1, .mu c2, h, hc =>
      CoSkel.Le.pure (c1 := c1) (c2 := c2) h hc
  | .up P1, .up P2, h, hc | .down P1, .down P2, h, hc | .conv P1, .conv P2, h, hc =>
      PathSkel.Le.pure (P1 := P1) (P2 := P2) h hc
  | .distL, .distL, _, hc | .typ _ _, .typ _ _, _, hc | .boxDown _ _, .boxDown _ _, _, hc
  | .cvar, .cvar, _, hc | .fix _, .fix _, _, hc => by simp [CoSkel.pure] at hc

theorem PathSkel.Le.pure : ∀ {P1 P2 : PathSkel}, P1.Le P2 → P1.pure = true → P2.pure = true
  | .var _, .var _, h, hp => h hp
  | .sel P1, .sel P2, h, hp | .fldI P1, .fldI P2, h, hp | .selS P1, .selS P2, h, hp =>
      PathSkel.Le.pure (P1 := P1) (P2 := P2) h hp
  | .sngl P1 Q1, .sngl P2 Q2, h, hp | .both P1 Q1, .both P2 Q2, h, hp => by
      simp only [PathSkel.pure, Bool.and_eq_true] at hp ⊢
      exact ⟨PathSkel.Le.pure (P1 := P1) (P2 := P2) h.1 hp.1, PathSkel.Le.pure (P1 := Q1) (P2 := Q2) h.2 hp.2⟩
  | .cast P1 c1, .cast P2 c2, h, hp => by
      simp only [PathSkel.pure, Bool.and_eq_true] at hp ⊢
      exact ⟨PathSkel.Le.pure (P1 := P1) (P2 := P2) h.1 hp.1, CoSkel.Le.pure (c1 := c1) (c2 := c2) h.2 hp.2⟩

end

mutual

theorem CoSkel.Le.prodSpine : ∀ {c1 c2 : CoSkel}, c1.Le c2 → c1.prodSpine = true → c2.prodSpine = true
  | .id, .id, _, _ | .top, .top, _, _ | .bot, .bot, _, _ | .unfold, .unfold, _, _
  | .unfoldFree, .unfoldFree, _, _ | .fold, .fold, _, _ => rfl
  | .seq c1 d1, .seq c2 d2, h, hc => by
      simp only [CoSkel.prodSpine, Bool.and_eq_true] at hc ⊢
      exact ⟨CoSkel.Le.prodSpine (c1 := c1) (c2 := c2) h.1 hc.1, CoSkel.Le.prodSpine (c1 := d1) (c2 := d2) h.2 hc.2⟩
  | .pair c1 d1, .pair c2 d2, h, hc => by
      simp only [CoSkel.prodSpine, Bool.and_eq_true] at hc ⊢
      exact ⟨CoSkel.Le.prodPair (c1 := c1) (c2 := c2) h.1 hc.1, CoSkel.Le.prodPair (c1 := d1) (c2 := d2) h.2 hc.2⟩
  | .inl c1, .inl c2, h, hc | .inr c1, .inr c2, h, hc | .fld c1, .fld c2, h, hc =>
      CoSkel.Le.prodPair (c1 := c1) (c2 := c2) h hc
  | .all c1 d1, .all c2 d2, h, hc => by
      simp only [CoSkel.prodSpine, Bool.and_eq_true] at hc ⊢
      exact ⟨CoSkel.Le.prodValid (c1 := c1) (c2 := c2) h.1 hc.1, CoSkel.Le.prodValid (c1 := d1) (c2 := d2) h.2 hc.2⟩
  | .mu c1, .mu c2, h, hc | .fix c1, .fix c2, h, hc =>
      CoSkel.Le.prodSpine (c1 := c1) (c2 := c2) h hc
  | .down P1, .down P2, h, hc | .conv P1, .conv P2, h, hc =>
      PathSkel.Le.pure (P1 := P1) (P2 := P2) h hc
  | .boxDown P1 c1, .boxDown P2 c2, h, hc => by
      simp only [CoSkel.prodSpine, Bool.and_eq_true] at hc ⊢
      exact ⟨PathSkel.Le.pure (P1 := P1) (P2 := P2) h.1 hc.1, CoSkel.Le.prodPair (c1 := c1) (c2 := c2) h.2 hc.2⟩
  | .cvar, .cvar, _, hc | .andL _, .andL _, _, hc | .andR _, .andR _, _, hc
  | .case _ _, .case _ _, _, hc | .distL, .distL, _, hc | .typ _ _, .typ _ _, _, hc
  | .up _, .up _, _, hc => by simp [CoSkel.prodSpine] at hc

theorem CoSkel.Le.prodPair : ∀ {c1 c2 : CoSkel}, c1.Le c2 → c1.prodPair = true → c2.prodPair = true
  | .id, .id, _, _ | .top, .top, _, _ | .bot, .bot, _, _ | .unfold, .unfold, _, _
  | .unfoldFree, .unfoldFree, _, _ | .fold, .fold, _, _ | .cvar, .cvar, _, _ => rfl
  | .seq c1 d1, .seq c2 d2, h, hc | .pair c1 d1, .pair c2 d2, h, hc => by
      simp only [CoSkel.prodPair, Bool.and_eq_true] at hc ⊢
      exact ⟨CoSkel.Le.prodPair (c1 := c1) (c2 := c2) h.1 hc.1, CoSkel.Le.prodPair (c1 := d1) (c2 := d2) h.2 hc.2⟩
  | .inl c1, .inl c2, h, hc | .inr c1, .inr c2, h, hc | .fld c1, .fld c2, h, hc | .mu c1, .mu c2, h, hc =>
      CoSkel.Le.prodPair (c1 := c1) (c2 := c2) h hc
  | .all c1 d1, .all c2 d2, h, hc => by
      simp only [CoSkel.prodPair, Bool.and_eq_true] at hc ⊢
      exact ⟨CoSkel.Le.prodValid (c1 := c1) (c2 := c2) h.1 hc.1, CoSkel.Le.prodValid (c1 := d1) (c2 := d2) h.2 hc.2⟩
  | .down P1, .down P2, h, hc | .conv P1, .conv P2, h, hc =>
      PathSkel.Le.pure (P1 := P1) (P2 := P2) h hc
  | .boxDown P1 c1, .boxDown P2 c2, h, hc => by
      simp only [CoSkel.prodPair, Bool.and_eq_true] at hc ⊢
      exact ⟨PathSkel.Le.pure (P1 := P1) (P2 := P2) h.1 hc.1, CoSkel.Le.prodPair (c1 := c1) (c2 := c2) h.2 hc.2⟩
  | .fix c1, .fix c2, h, hc => CoSkel.Le.prodSpine (c1 := c1) (c2 := c2) h hc
  | .andL _, .andL _, _, hc | .andR _, .andR _, _, hc | .case _ _, .case _ _, _, hc
  | .distL, .distL, _, hc | .typ _ _, .typ _ _, _, hc | .up _, .up _, _, hc => by
      simp [CoSkel.prodPair] at hc

theorem CoSkel.Le.prodValid : ∀ {c1 c2 : CoSkel}, c1.Le c2 → c1.prodValid = true → c2.prodValid = true
  | .id, .id, _, _ | .top, .top, _, _ | .bot, .bot, _, _ | .unfold, .unfold, _, _
  | .unfoldFree, .unfoldFree, _, _ | .fold, .fold, _, _ | .distL, .distL, _, _ | .cvar, .cvar, _, _ => rfl
  | .seq c1 d1, .seq c2 d2, h, hc | .pair c1 d1, .pair c2 d2, h, hc | .case c1 d1, .case c2 d2, h, hc
  | .typ c1 d1, .typ c2 d2, h, hc | .all c1 d1, .all c2 d2, h, hc => by
      simp only [CoSkel.prodValid, Bool.and_eq_true] at hc ⊢
      exact ⟨CoSkel.Le.prodValid (c1 := c1) (c2 := c2) h.1 hc.1, CoSkel.Le.prodValid (c1 := d1) (c2 := d2) h.2 hc.2⟩
  | .andL c1, .andL c2, h, hc | .andR c1, .andR c2, h, hc | .inl c1, .inl c2, h, hc
  | .inr c1, .inr c2, h, hc | .fld c1, .fld c2, h, hc | .mu c1, .mu c2, h, hc =>
      CoSkel.Le.prodValid (c1 := c1) (c2 := c2) h hc
  | .up P1, .up P2, h, hc | .down P1, .down P2, h, hc | .conv P1, .conv P2, h, hc =>
      PathSkel.Le.prodValid (P1 := P1) (P2 := P2) h hc
  | .boxDown P1 c1, .boxDown P2 c2, h, hc => by
      simp only [CoSkel.prodValid, Bool.and_eq_true] at hc ⊢
      exact ⟨PathSkel.Le.prodValid (P1 := P1) (P2 := P2) h.1 hc.1, CoSkel.Le.prodValid (c1 := c1) (c2 := c2) h.2 hc.2⟩
  | .fix c1, .fix c2, h, hc => CoSkel.Le.prodSpine (c1 := c1) (c2 := c2) h hc

theorem PathSkel.Le.prodValid : ∀ {P1 P2 : PathSkel}, P1.Le P2 → P1.prodValid = true → P2.prodValid = true
  | .var _, .var _, _, _ => rfl
  | .sel P1, .sel P2, h, hp | .fldI P1, .fldI P2, h, hp | .selS P1, .selS P2, h, hp =>
      PathSkel.Le.prodValid (P1 := P1) (P2 := P2) h hp
  | .sngl P1 Q1, .sngl P2 Q2, h, hp | .both P1 Q1, .both P2 Q2, h, hp => by
      simp only [PathSkel.prodValid, Bool.and_eq_true] at hp ⊢
      exact ⟨PathSkel.Le.prodValid (P1 := P1) (P2 := P2) h.1 hp.1, PathSkel.Le.prodValid (P1 := Q1) (P2 := Q2) h.2 hp.2⟩
  | .cast P1 c1, .cast P2 c2, h, hp => by
      simp only [PathSkel.prodValid, Bool.and_eq_true] at hp ⊢
      exact ⟨PathSkel.Le.prodValid (P1 := P1) (P2 := P2) h.1 hp.1, CoSkel.Le.prodValid (c1 := c1) (c2 := c2) h.2 hp.2⟩

end

theorem CoSkel.prodSpine_imp_prodPair : ∀ (c : CoSkel), c.prodSpine = true → c.prodPair = true
  | .id, _ | .top, _ | .bot, _ | .unfold, _ | .unfoldFree, _ | .fold, _ => rfl
  | .seq c d, h => by
      simp only [CoSkel.prodSpine, CoSkel.prodPair, Bool.and_eq_true] at h ⊢
      exact ⟨c.prodSpine_imp_prodPair h.1, d.prodSpine_imp_prodPair h.2⟩
  | .pair _ _, h | .inl _, h | .inr _, h | .fld _, h | .all _ _, h
  | .down _, h | .conv _, h | .boxDown _ _, h | .fix _, h => h
  | .mu c, h => c.prodSpine_imp_prodPair h
  | .cvar, h | .andL _, h | .andR _, h | .case _ _, h | .distL, h | .typ _ _, h | .up _, h => by
      simp [CoSkel.prodSpine] at h

mutual

theorem CoSkel.pure_imp_prodValid : ∀ (c : CoSkel), c.pure = true → c.prodValid = true
  | .id, _ | .top, _ | .bot, _ | .unfold, _ | .unfoldFree, _ | .fold, _ => rfl
  | .seq c d, h | .pair c d, h | .case c d, h | .all c d, h => by
      simp only [CoSkel.pure, CoSkel.prodValid, Bool.and_eq_true] at h ⊢
      exact ⟨c.pure_imp_prodValid h.1, d.pure_imp_prodValid h.2⟩
  | .andL c, h | .andR c, h | .inl c, h | .inr c, h | .fld c, h | .mu c, h => c.pure_imp_prodValid h
  | .up P, h | .down P, h | .conv P, h => P.pure_imp_prodValid h
  | .distL, h | .typ _ _, h | .boxDown _ _, h | .cvar, h | .fix _, h => by simp [CoSkel.pure] at h

theorem PathSkel.pure_imp_prodValid : ∀ (P : PathSkel), P.pure = true → P.prodValid = true
  | .var _, _ => rfl
  | .sel P, h | .fldI P, h | .selS P, h => P.pure_imp_prodValid h
  | .sngl P Q, h | .both P Q, h => by
      simp only [PathSkel.pure, PathSkel.prodValid, Bool.and_eq_true] at h ⊢
      exact ⟨P.pure_imp_prodValid h.1, Q.pure_imp_prodValid h.2⟩
  | .cast P c, h => by
      simp only [PathSkel.pure, PathSkel.prodValid, Bool.and_eq_true] at h ⊢
      exact ⟨P.pure_imp_prodValid h.1, c.pure_imp_prodValid h.2⟩

end

theorem CoSkel.prodPair_imp_prodValid : ∀ (c : CoSkel), c.prodPair = true → c.prodValid = true
  | .id, _ | .top, _ | .bot, _ | .unfold, _ | .unfoldFree, _ | .fold, _ | .cvar, _ => rfl
  | .seq c d, h | .pair c d, h => by
      simp only [CoSkel.prodPair, CoSkel.prodValid, Bool.and_eq_true] at h ⊢
      exact ⟨c.prodPair_imp_prodValid h.1, d.prodPair_imp_prodValid h.2⟩
  | .inl c, h | .inr c, h | .fld c, h | .mu c, h => c.prodPair_imp_prodValid h
  | .all _ _, h | .fix _, h => h
  | .down P, h | .conv P, h => P.pure_imp_prodValid h
  | .boxDown P c, h => by
      simp only [CoSkel.prodPair, CoSkel.prodValid, Bool.and_eq_true] at h ⊢
      exact ⟨P.pure_imp_prodValid h.1, c.prodPair_imp_prodValid h.2⟩
  | .andL _, h | .andR _, h | .case _ _, h | .distL, h | .typ _ _, h | .up _, h => by
      simp [CoSkel.prodPair] at h

mutual

theorem Co.skel_mono : ∀ {s n} {b1 b2 : BVar s .var → Bool},
    (∀ x, b1 x = true → b2 x = true) → (c : Co s n) → (c.skel b1).Le (c.skel b2)
  | _, _, _, _, _, .id | _, _, _, _, _, .top | _, _, _, _, _, .bot | _, _, _, _, _, .unfold
  | _, _, _, _, _, .unfoldFree | _, _, _, _, _, .fold | _, _, _, _, _, .distL | _, _, _, _, _, .cvar _ => trivial
  | _, _, _, _, h, .seq c d | _, _, _, _, h, .pair c d | _, _, _, _, h, .case c d | _, _, _, _, h, .typ _ c d =>
      ⟨Co.skel_mono h c, Co.skel_mono h d⟩
  | _, _, _, _, h, .all c d =>
      ⟨Co.skel_mono h c, Co.skel_mono (fun x hx => by cases x with | here => cases hx | there y => exact h y hx) d⟩
  | _, _, _, _, h, .andL c | _, _, _, _, h, .andR c | _, _, _, _, h, .inl c
  | _, _, _, _, h, .inr c | _, _, _, _, h, .fld _ c | _, _, _, _, h, .fix c => Co.skel_mono h c
  | _, _, _, _, h, .mu c =>
      Co.skel_mono (fun x hx => by cases x with | here => cases hx | there y => exact h y hx) c
  | _, _, _, _, h, .up P _ | _, _, _, _, h, .down P _ | _, _, _, _, h, .convSel _ P _ _ _
  | _, _, _, _, h, .convSngl _ P _ _ => PathCo.skel_mono h P
  | _, _, _, _, h, .boxDown P _ c => ⟨PathCo.skel_mono h P, Co.skel_mono h c⟩

theorem PathCo.skel_mono : ∀ {s n} {b1 b2 : BVar s .var → Bool},
    (∀ x, b1 x = true → b2 x = true) → (P : PathCo s n) → (P.skel b1).Le (P.skel b2)
  | _, _, _, _, h, .var x => h x
  | _, _, _, _, h, .sel P _ | _, _, _, _, h, .fldI _ _ P | _, _, _, _, h, .selS P _ _ => PathCo.skel_mono h P
  | _, _, _, _, h, .sngl P Q | _, _, _, _, h, .both P Q => ⟨PathCo.skel_mono h P, PathCo.skel_mono h Q⟩
  | _, _, _, _, h, .cast P c => ⟨PathCo.skel_mono h P, Co.skel_mono h c⟩

end

mutual

theorem Co.skel_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool} {ρ : Rename s1 s2},
    (∀ x, b1 x = true → b2 (ρ.var x) = true) → (c : Co s1 n) → (c.skel b1).Le ((c.rename ρ).skel b2)
  | _, _, _, _, _, _, _, .id | _, _, _, _, _, _, _, .top | _, _, _, _, _, _, _, .bot | _, _, _, _, _, _, _, .unfold
  | _, _, _, _, _, _, _, .unfoldFree | _, _, _, _, _, _, _, .fold | _, _, _, _, _, _, _, .distL
  | _, _, _, _, _, _, _, .cvar _ => trivial
  | _, _, _, _, _, _, h, .seq c d | _, _, _, _, _, _, h, .pair c d | _, _, _, _, _, _, h, .case c d
  | _, _, _, _, _, _, h, .typ _ c d => ⟨Co.skel_rename h c, Co.skel_rename h d⟩
  | _, _, _, _, _, _, h, .all c d =>
      ⟨Co.skel_rename h c, Co.skel_rename (fun x hx => by cases x with | here => cases hx | there y => exact h y hx) d⟩
  | _, _, _, _, _, _, h, .andL c | _, _, _, _, _, _, h, .andR c | _, _, _, _, _, _, h, .inl c
  | _, _, _, _, _, _, h, .inr c | _, _, _, _, _, _, h, .fld _ c | _, _, _, _, _, _, h, .fix c => Co.skel_rename h c
  | _, _, _, _, _, _, h, .mu c =>
      Co.skel_rename (fun x hx => by cases x with | here => cases hx | there y => exact h y hx) c
  | _, _, _, _, _, _, h, .up P _ | _, _, _, _, _, _, h, .down P _ | _, _, _, _, _, _, h, .convSel _ P _ _ _
  | _, _, _, _, _, _, h, .convSngl _ P _ _ => PathCo.skel_rename h P
  | _, _, _, _, _, _, h, .boxDown P _ c => ⟨PathCo.skel_rename h P, Co.skel_rename h c⟩

theorem PathCo.skel_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool} {ρ : Rename s1 s2},
    (∀ x, b1 x = true → b2 (ρ.var x) = true) → (P : PathCo s1 n) → (P.skel b1).Le ((P.rename ρ).skel b2)
  | _, _, _, _, _, _, h, .var x => h x
  | _, _, _, _, _, _, h, .sel P _ | _, _, _, _, _, _, h, .fldI _ _ P | _, _, _, _, _, _, h, .selS P _ _ =>
      PathCo.skel_rename h P
  | _, _, _, _, _, _, h, .sngl P Q | _, _, _, _, _, _, h, .both P Q => ⟨PathCo.skel_rename h P, PathCo.skel_rename h Q⟩
  | _, _, _, _, _, _, h, .cast P c => ⟨PathCo.skel_rename h P, Co.skel_rename h c⟩

end

mutual

theorem Co.skel_crename : ∀ {s n1 n2} (b : BVar s .var → Bool) (c : Co s n1) (f : Fin n1 → Fin n2),
    (c.crename f).skel b = c.skel b
  | _, _, _, _, .id, _ | _, _, _, _, .top, _ | _, _, _, _, .bot, _ | _, _, _, _, .unfold, _
  | _, _, _, _, .unfoldFree, _ | _, _, _, _, .fold, _ | _, _, _, _, .distL, _ | _, _, _, _, .cvar _, _ => rfl
  | _, _, _, b, .seq c d, f | _, _, _, b, .pair c d, f | _, _, _, b, .case c d, f | _, _, _, b, .typ _ c d, f => by
      simp only [Co.crename, Co.skel, Co.skel_crename b c f, Co.skel_crename b d f]
  | _, _, _, b, .all c d, f => by
      simp only [Co.crename, Co.skel, Co.skel_crename b c f, Co.skel_crename (liftCoerced b) d f]
  | _, _, _, b, .andL c, f | _, _, _, b, .andR c, f | _, _, _, b, .inl c, f | _, _, _, b, .inr c, f
  | _, _, _, b, .fld _ c, f => by simp only [Co.crename, Co.skel, Co.skel_crename b c f]
  | _, _, _, b, .mu c, f => by simp only [Co.crename, Co.skel, Co.skel_crename (liftCoerced b) c f]
  | _, _, _, b, .fix c, f => by simp only [Co.crename, Co.skel, Co.skel_crename b c (liftFin f)]
  | _, _, _, b, .up P _, f | _, _, _, b, .down P _, f | _, _, _, b, .convSel _ P _ _ _, f
  | _, _, _, b, .convSngl _ P _ _, f => by simp only [Co.crename, Co.skel, PathCo.skel_crename b P f]
  | _, _, _, b, .boxDown P _ c, f => by
      simp only [Co.crename, Co.skel, PathCo.skel_crename b P f, Co.skel_crename b c f]

theorem PathCo.skel_crename : ∀ {s n1 n2} (b : BVar s .var → Bool) (P : PathCo s n1) (f : Fin n1 → Fin n2),
    (P.crename f).skel b = P.skel b
  | _, _, _, _, .var _, _ => rfl
  | _, _, _, b, .sel P _, f | _, _, _, b, .fldI _ _ P, f | _, _, _, b, .selS P _ _, f => by
      simp only [PathCo.crename, PathCo.skel, PathCo.skel_crename b P f]
  | _, _, _, b, .sngl P Q, f | _, _, _, b, .both P Q, f => by
      simp only [PathCo.crename, PathCo.skel, PathCo.skel_crename b P f, PathCo.skel_crename b Q f]
  | _, _, _, b, .cast P c, f => by
      simp only [PathCo.crename, PathCo.skel, PathCo.skel_crename b P f, Co.skel_crename b c f]

end

-- 1-line corollaries: monotonicity, implication hierarchy, `rename`, and `crename`
theorem PureK_mono {s n} {b1 b2 : BVar s .var → Bool}
    (h : ∀ x, b1 x = true → b2 x = true) (c : Co s n) (hc : PureK b1 c = true) : PureK b2 c = true := by
  rw [PureK_eq_skel] at hc ⊢; exact CoSkel.Le.pure (Co.skel_mono h c) hc

theorem PurePath_mono {s n} {b1 b2 : BVar s .var → Bool}
    (h : ∀ x, b1 x = true → b2 x = true) (P : PathCo s n) (hp : PurePath b1 P = true) : PurePath b2 P = true := by
  rw [PurePath_eq_skel] at hp ⊢; exact PathSkel.Le.pure (PathCo.skel_mono h P) hp

theorem ProdSpine_mono {s n} {b1 b2 : BVar s .var → Bool}
    (h : ∀ x, b1 x = true → b2 x = true) (c : Co s n) (hc : ProdSpine b1 c = true) : ProdSpine b2 c = true := by
  rw [ProdSpine_eq_skel] at hc ⊢; exact CoSkel.Le.prodSpine (Co.skel_mono h c) hc

theorem ProdPair_mono {s n} {b1 b2 : BVar s .var → Bool}
    (h : ∀ x, b1 x = true → b2 x = true) (c : Co s n) (hc : ProdPair b1 c = true) : ProdPair b2 c = true := by
  rw [ProdPair_eq_skel] at hc ⊢; exact CoSkel.Le.prodPair (Co.skel_mono h c) hc

theorem ProdValid_mono {s n} {b1 b2 : BVar s .var → Bool}
    (h : ∀ x, b1 x = true → b2 x = true) (c : Co s n) (hc : ProdValid b1 c = true) : ProdValid b2 c = true := by
  rw [ProdValid_eq_skel] at hc ⊢; exact CoSkel.Le.prodValid (Co.skel_mono h c) hc

theorem ProdValidPath_mono {s n} {b1 b2 : BVar s .var → Bool}
    (h : ∀ x, b1 x = true → b2 x = true) (P : PathCo s n) (hp : ProdValidPath b1 P = true) : ProdValidPath b2 P = true := by
  rw [ProdValidPath_eq_skel] at hp ⊢; exact PathSkel.Le.prodValid (PathCo.skel_mono h P) hp

theorem ProdSpine_imp_SpineSafe (b : BVar s .var → Bool) (c : Co s n) (h : ProdSpine b c = true) :
    SpineSafe c = true :=
  ProdSpine_mono (fun _ _ => rfl) c h

theorem ProdSpine_imp_ProdPair (b : BVar s .var → Bool) (c : Co s n) (h : ProdSpine b c = true) :
    ProdPair b c = true := by
  rw [ProdSpine_eq_skel] at h; rw [ProdPair_eq_skel]; exact (c.skel b).prodSpine_imp_prodPair h

theorem SpineSafe_imp_UnderPair (c : Co s n) (h : SpineSafe c = true) : UnderPair c = true :=
  ProdSpine_imp_ProdPair _ c h

theorem PureK_imp_ProdValid (b : BVar s .var → Bool) (c : Co s n) (h : PureK b c = true) :
    ProdValid b c = true := by
  rw [PureK_eq_skel] at h; rw [ProdValid_eq_skel]; exact (c.skel b).pure_imp_prodValid h

theorem PurePath_imp_ProdValidPath (b : BVar s .var → Bool) (P : PathCo s n) (h : PurePath b P = true) :
    ProdValidPath b P = true := by
  rw [PurePath_eq_skel] at h; rw [ProdValidPath_eq_skel]; exact (P.skel b).pure_imp_prodValid h

theorem ProdPair_imp_ProdValid (b : BVar s .var → Bool) (c : Co s n) (h : ProdPair b c = true) :
    ProdValid b c = true := by
  rw [ProdPair_eq_skel] at h; rw [ProdValid_eq_skel]; exact (c.skel b).prodPair_imp_prodValid h

theorem UnderPair_imp_ValidCo (c : Co s n) (h : UnderPair c = true) : ValidCo c = true :=
  ProdPair_imp_ProdValid _ c h

/-! ### Guards under `rename`, `crename`, `csubstCo` -/

theorem PureK_rename {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool} {ρ : Rename s1 s2}
    (hb : ∀ x, b1 x = true → b2 (ρ.var x) = true) (c : Co s1 n) (h : PureK b1 c = true) :
    PureK b2 (c.rename ρ) = true := by
  rw [PureK_eq_skel] at h ⊢; exact CoSkel.Le.pure (Co.skel_rename hb c) h

theorem PurePath_rename {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool} {ρ : Rename s1 s2}
    (hb : ∀ x, b1 x = true → b2 (ρ.var x) = true) (P : PathCo s1 n) (h : PurePath b1 P = true) :
    PurePath b2 (P.rename ρ) = true := by
  rw [PurePath_eq_skel] at h ⊢; exact PathSkel.Le.pure (PathCo.skel_rename hb P) h

theorem ProdSpine_rename {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool} {ρ : Rename s1 s2}
    (hb : ∀ x, b1 x = true → b2 (ρ.var x) = true) (c : Co s1 n) (h : ProdSpine b1 c = true) :
    ProdSpine b2 (c.rename ρ) = true := by
  rw [ProdSpine_eq_skel] at h ⊢; exact CoSkel.Le.prodSpine (Co.skel_rename hb c) h

theorem ProdPair_rename {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool} {ρ : Rename s1 s2}
    (hb : ∀ x, b1 x = true → b2 (ρ.var x) = true) (c : Co s1 n) (h : ProdPair b1 c = true) :
    ProdPair b2 (c.rename ρ) = true := by
  rw [ProdPair_eq_skel] at h ⊢; exact CoSkel.Le.prodPair (Co.skel_rename hb c) h

theorem ProdValid_rename {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool} {ρ : Rename s1 s2}
    (hb : ∀ x, b1 x = true → b2 (ρ.var x) = true) (c : Co s1 n) (h : ProdValid b1 c = true) :
    ProdValid b2 (c.rename ρ) = true := by
  rw [ProdValid_eq_skel] at h ⊢; exact CoSkel.Le.prodValid (Co.skel_rename hb c) h

theorem ProdValidPath_rename {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool} {ρ : Rename s1 s2}
    (hb : ∀ x, b1 x = true → b2 (ρ.var x) = true) (P : PathCo s1 n) (h : ProdValidPath b1 P = true) :
    ProdValidPath b2 (P.rename ρ) = true := by
  rw [ProdValidPath_eq_skel] at h ⊢; exact PathSkel.Le.prodValid (PathCo.skel_rename hb P) h

theorem PureK_crename {s n1 n2} (b : BVar s .var → Bool) (c : Co s n1) (f : Fin n1 → Fin n2) :
    PureK b (c.crename f) = PureK b c := by
  rw [PureK_eq_skel, PureK_eq_skel, Co.skel_crename]

theorem PurePath_crename {s n1 n2} (b : BVar s .var → Bool) (P : PathCo s n1) (f : Fin n1 → Fin n2) :
    PurePath b (P.crename f) = PurePath b P := by
  rw [PurePath_eq_skel, PurePath_eq_skel, PathCo.skel_crename]

theorem ProdSpine_crename {s n1 n2} (b : BVar s .var → Bool) (c : Co s n1) (f : Fin n1 → Fin n2) :
    ProdSpine b (c.crename f) = ProdSpine b c := by
  rw [ProdSpine_eq_skel, ProdSpine_eq_skel, Co.skel_crename]

theorem ProdPair_crename {s n1 n2} (b : BVar s .var → Bool) (c : Co s n1) (f : Fin n1 → Fin n2) :
    ProdPair b (c.crename f) = ProdPair b c := by
  rw [ProdPair_eq_skel, ProdPair_eq_skel, Co.skel_crename]

theorem ProdValid_crename {s n1 n2} (b : BVar s .var → Bool) (c : Co s n1) (f : Fin n1 → Fin n2) :
    ProdValid b (c.crename f) = ProdValid b c := by
  rw [ProdValid_eq_skel, ProdValid_eq_skel, Co.skel_crename]

theorem ProdValidPath_crename {s n1 n2} (b : BVar s .var → Bool) (P : PathCo s n1) (f : Fin n1 → Fin n2) :
    ProdValidPath b (P.crename f) = ProdValidPath b P := by
  rw [ProdValidPath_eq_skel, ProdValidPath_eq_skel, PathCo.skel_crename]

mutual

theorem PureK_csubstCo : ∀ {s n1 n2} (b : BVar s .var → Bool) (c : Co s n1) (f : Fin n1 → Co s n2),
    PureK b c = true → PureK b (c.csubstCo f) = true
  | _, _, _, _, .id, _, _ | _, _, _, _, .top, _, _ | _, _, _, _, .bot, _, _
  | _, _, _, _, .unfold, _, _ | _, _, _, _, .unfoldFree, _, _ | _, _, _, _, .fold, _, _ => rfl
  | _, _, _, b, .seq c d, f, h | _, _, _, b, .pair c d, f, h | _, _, _, b, .case c d, f, h => by
      simp only [PureK, Bool.and_eq_true] at h
      exact band_intro (PureK_csubstCo b c f h.1) (PureK_csubstCo b d f h.2)
  | _, _, _, b, .all c d, f, h => by
      simp only [PureK, Bool.and_eq_true] at h
      exact band_intro (PureK_csubstCo b c f h.1) (PureK_csubstCo (liftCoerced b) d _ h.2)
  | _, _, _, b, .andL c, f, h | _, _, _, b, .andR c, f, h
  | _, _, _, b, .inl c, f, h | _, _, _, b, .inr c, f, h | _, _, _, b, .fld _ c, f, h =>
      PureK_csubstCo b c f h
  | _, _, _, b, .mu c, f, h => PureK_csubstCo (liftCoerced b) c _ h
  | _, _, _, b, .up P _, f, h | _, _, _, b, .down P _, f, h | _, _, _, b, .convSel _ P _ _ _, f, h
  | _, _, _, b, .convSngl _ P _ _, f, h => PurePath_csubstCo b P f h
  | _, _, _, _, .distL, _, h | _, _, _, _, .typ _ _ _, _, h | _, _, _, _, .boxDown _ _ _, _, h
  | _, _, _, _, .cvar _, _, h | _, _, _, _, .fix _, _, h => by simp [PureK] at h

theorem PurePath_csubstCo : ∀ {s n1 n2} (b : BVar s .var → Bool) (P : PathCo s n1) (f : Fin n1 → Co s n2),
    PurePath b P = true → PurePath b (P.csubstCo f) = true
  | _, _, _, _, .var _, _, h => h
  | _, _, _, b, .sel P _, f, h | _, _, _, b, .fldI _ _ P, f, h | _, _, _, b, .selS P _ _, f, h =>
      PurePath_csubstCo b P f h
  | _, _, _, b, .sngl P Q, f, h | _, _, _, b, .both P Q, f, h => by
      simp only [PurePath, Bool.and_eq_true] at h
      exact band_intro (PurePath_csubstCo b P f h.1) (PurePath_csubstCo b Q f h.2)
  | _, _, _, b, .cast P c, f, h => by
      simp only [PurePath, Bool.and_eq_true] at h
      exact band_intro (PurePath_csubstCo b P f h.1) (PureK_csubstCo b c f h.2)

end

mutual

theorem ProdSpine_csubstCo : ∀ {s n1 n2} (b : BVar s .var → Bool) (c : Co s n1) (f : Fin n1 → Co s n2),
    ProdSpine b c = true → (∀ i, ProdPair b (f i) = true) → ProdSpine b (c.csubstCo f) = true
  | _, _, _, _, .id, _, _, _ | _, _, _, _, .top, _, _, _ | _, _, _, _, .bot, _, _, _
  | _, _, _, _, .unfold, _, _, _ | _, _, _, _, .unfoldFree, _, _, _ | _, _, _, _, .fold, _, _, _ => rfl
  | _, _, _, b, .seq c d, f, h, hf => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (ProdSpine_csubstCo b c f h.1 hf) (ProdSpine_csubstCo b d f h.2 hf)
  | _, _, _, b, .pair c d, f, h, hf => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (ProdPair_csubstCo b c f h.1 hf) (ProdPair_csubstCo b d f h.2 hf)
  | _, _, _, b, .inl c, f, h, hf | _, _, _, b, .inr c, f, h, hf | _, _, _, b, .fld _ c, f, h, hf => ProdPair_csubstCo b c f h hf
  | _, _, _, b, .all c d, f, h, hf => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      have hfw : ∀ i, ProdPair (liftCoerced b) (f i).weaken = true :=
        fun i => ProdPair_rename (fun _ hx => hx) (f i) (hf i)
      exact band_intro (ProdValid_csubstCo b c f h.1 hf) (ProdValid_csubstCo (liftCoerced b) d _ h.2 hfw)
  | _, _, _, b, .mu c, f, h, hf =>
      ProdSpine_csubstCo (liftCoerced b) c _ h
        (fun i => ProdPair_rename (fun _ hx => hx) (f i) (hf i))
  | _, _, _, b, .down P _, f, h, _ | _, _, _, b, .convSel _ P _ _ _, f, h, _
  | _, _, _, b, .convSngl _ P _ _, f, h, _ => PurePath_csubstCo b P f h
  | _, _, _, b, .boxDown P _ c, f, h, hf => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (PurePath_csubstCo b P f h.1) (ProdPair_csubstCo b c f h.2 hf)
  | _, _, _, b, .fix c, f, h, hf =>
      ProdSpine_csubstCo b c (liftCoSub f) h (fun i => by
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rw [liftCoSub, Fin.cases_succ, Co.cweaken, ProdPair_crename]; exact hf j)
  | _, _, _, _, .cvar _, _, h, _ | _, _, _, _, .andL _, _, h, _ | _, _, _, _, .andR _, _, h, _
  | _, _, _, _, .case _ _, _, h, _ | _, _, _, _, .distL, _, h, _ | _, _, _, _, .typ _ _ _, _, h, _
  | _, _, _, _, .up _ _, _, h, _ => by
      simp [ProdSpine] at h

theorem ProdPair_csubstCo : ∀ {s n1 n2} (b : BVar s .var → Bool) (c : Co s n1) (f : Fin n1 → Co s n2),
    ProdPair b c = true → (∀ i, ProdPair b (f i) = true) → ProdPair b (c.csubstCo f) = true
  | _, _, _, _, .id, _, _, _ | _, _, _, _, .top, _, _, _ | _, _, _, _, .bot, _, _, _
  | _, _, _, _, .unfold, _, _, _ | _, _, _, _, .unfoldFree, _, _, _ | _, _, _, _, .fold, _, _, _ => rfl
  | _, _, _, _, .cvar i, _, _, hf => hf i
  | _, _, _, b, .seq c d, f, h, hf | _, _, _, b, .pair c d, f, h, hf => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro (ProdPair_csubstCo b c f h.1 hf) (ProdPair_csubstCo b d f h.2 hf)
  | _, _, _, b, .inl c, f, h, hf | _, _, _, b, .inr c, f, h, hf | _, _, _, b, .fld _ c, f, h, hf => ProdPair_csubstCo b c f h hf
  | _, _, _, b, .all c d, f, h, hf => by
      simp only [ProdPair, Bool.and_eq_true] at h
      have hfw : ∀ i, ProdPair (liftCoerced b) (f i).weaken = true :=
        fun i => ProdPair_rename (fun _ hx => hx) (f i) (hf i)
      exact band_intro (ProdValid_csubstCo b c f h.1 hf) (ProdValid_csubstCo (liftCoerced b) d _ h.2 hfw)
  | _, _, _, b, .mu c, f, h, hf =>
      ProdPair_csubstCo (liftCoerced b) c _ h
        (fun i => ProdPair_rename (fun _ hx => hx) (f i) (hf i))
  | _, _, _, b, .down P _, f, h, _ | _, _, _, b, .convSel _ P _ _ _, f, h, _
  | _, _, _, b, .convSngl _ P _ _, f, h, _ => PurePath_csubstCo b P f h
  | _, _, _, b, .boxDown P _ c, f, h, hf => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro (PurePath_csubstCo b P f h.1) (ProdPair_csubstCo b c f h.2 hf)
  | _, _, _, b, .fix c, f, h, hf =>
      ProdSpine_csubstCo b c (liftCoSub f) h (fun i => by
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rw [liftCoSub, Fin.cases_succ, Co.cweaken, ProdPair_crename]; exact hf j)
  | _, _, _, _, .andL _, _, h, _ | _, _, _, _, .andR _, _, h, _ | _, _, _, _, .case _ _, _, h, _
  | _, _, _, _, .distL, _, h, _ | _, _, _, _, .typ _ _ _, _, h, _ | _, _, _, _, .up _ _, _, h, _ => by simp [ProdPair] at h

theorem ProdValid_csubstCo : ∀ {s n1 n2} (b : BVar s .var → Bool) (c : Co s n1) (f : Fin n1 → Co s n2),
    ProdValid b c = true → (∀ i, ProdPair b (f i) = true) → ProdValid b (c.csubstCo f) = true
  | _, _, _, _, .id, _, _, _ | _, _, _, _, .top, _, _, _ | _, _, _, _, .bot, _, _, _
  | _, _, _, _, .unfold, _, _, _ | _, _, _, _, .unfoldFree, _, _, _ | _, _, _, _, .fold, _, _, _
  | _, _, _, _, .distL, _, _, _ => rfl
  | _, _, _, b, .cvar i, _, _, hf => ProdPair_imp_ProdValid b _ (hf i)
  | _, _, _, b, .seq c d, f, h, hf | _, _, _, b, .pair c d, f, h, hf
  | _, _, _, b, .case c d, f, h, hf | _, _, _, b, .typ _ c d, f, h, hf => by
      simp only [ProdValid, Bool.and_eq_true] at h
      exact band_intro (ProdValid_csubstCo b c f h.1 hf) (ProdValid_csubstCo b d f h.2 hf)
  | _, _, _, b, .all c d, f, h, hf => by
      simp only [ProdValid, Bool.and_eq_true] at h
      have hfw : ∀ i, ProdPair (liftCoerced b) (f i).weaken = true :=
        fun i => ProdPair_rename (fun _ hx => hx) (f i) (hf i)
      exact band_intro (ProdValid_csubstCo b c f h.1 hf) (ProdValid_csubstCo (liftCoerced b) d _ h.2 hfw)
  | _, _, _, b, .andL c, f, h, hf | _, _, _, b, .andR c, f, h, hf
  | _, _, _, b, .inl c, f, h, hf | _, _, _, b, .inr c, f, h, hf | _, _, _, b, .fld _ c, f, h, hf =>
      ProdValid_csubstCo b c f h hf
  | _, _, _, b, .mu c, f, h, hf =>
      ProdValid_csubstCo (liftCoerced b) c _ h
        (fun i => ProdPair_rename (fun _ hx => hx) (f i) (hf i))
  | _, _, _, b, .up P _, f, h, hf | _, _, _, b, .down P _, f, h, hf
  | _, _, _, b, .convSel _ P _ _ _, f, h, hf | _, _, _, b, .convSngl _ P _ _, f, h, hf =>
      ProdValidPath_csubstCo b P f h hf
  | _, _, _, b, .boxDown P _ c, f, h, hf => by
      simp only [ProdValid, Bool.and_eq_true] at h
      exact band_intro (ProdValidPath_csubstCo b P f h.1 hf) (ProdValid_csubstCo b c f h.2 hf)
  | _, _, _, b, .fix c, f, h, hf =>
      ProdSpine_csubstCo b c (liftCoSub f) h (fun i => by
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rw [liftCoSub, Fin.cases_succ, Co.cweaken, ProdPair_crename]; exact hf j)

theorem ProdValidPath_csubstCo : ∀ {s n1 n2} (b : BVar s .var → Bool) (P : PathCo s n1) (f : Fin n1 → Co s n2),
    ProdValidPath b P = true → (∀ i, ProdPair b (f i) = true) → ProdValidPath b (P.csubstCo f) = true
  | _, _, _, _, .var _, _, _, _ => rfl
  | _, _, _, b, .sel P _, f, h, hf | _, _, _, b, .fldI _ _ P, f, h, hf | _, _, _, b, .selS P _ _, f, h, hf =>
      ProdValidPath_csubstCo b P f h hf
  | _, _, _, b, .sngl P Q, f, h, hf | _, _, _, b, .both P Q, f, h, hf => by
      simp only [ProdValidPath, Bool.and_eq_true] at h
      exact band_intro (ProdValidPath_csubstCo b P f h.1 hf) (ProdValidPath_csubstCo b Q f h.2 hf)
  | _, _, _, b, .cast P c, f, h, hf => by
      simp only [ProdValidPath, Bool.and_eq_true] at h
      exact band_intro (ProdValidPath_csubstCo b P f h.1 hf) (ProdValid_csubstCo b c f h.2 hf)

end

theorem SpineSafe_subst0 {c : Co s (n + 1)} (hc : SpineSafe c = true) :
    SpineSafe (c.subst0 (.fix c)) = true :=
  ProdSpine_csubstCo _ c _ hc (fun i => by cases i using Fin.cases with | zero => exact hc | succ _ => rfl)

/-! ## 4. `VarOnly` and `psubst` invariance (for `Step.mu`) -/

def VarOnly (ok : BVar s1 .var → Bool) (σ : PathSubst s1 s2) : Prop :=
  ∀ x, ok x = true → ∃ y, σ.var x = .var y

theorem VarOnly.lift {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2}
    (h : VarOnly ok σ) : VarOnly (liftAllow ok) σ.lift := by
  intro x hx
  cases x with
  | here => exact ⟨.here, rfl⟩
  | there z =>
      obtain ⟨y, hy⟩ := h z hx
      exact ⟨.there y, by show (σ.var z).weaken = _; rw [hy]; rfl⟩

theorem VarOnly.one (p : Path s) : VarOnly blockHere (PathSubst.one p) := by
  intro x hx
  cases x with
  | here => cases hx
  | there y => exact ⟨y, rfl⟩

theorem PathCo.path_psubst : ∀ {s1 s2 n} {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2},
    VarOnly ok σ → (P : PathCo s1 n) → P.okRoots ok = true → (P.psubst σ).path = P.path.subst σ
  | _, _, _, _, _, hvar, .var x, hok => by
      obtain ⟨y, hy⟩ := hvar x hok
      simp only [PathCo.psubst, hy, PathCo.ofPath, PathCo.path, Path.subst]
  | _, _, _, _, _, hvar, .sel P a, hok => by
      simp only [PathCo.psubst, PathCo.path, Path.subst, PathCo.path_psubst hvar P hok]
  | _, _, _, _, _, _, .fldI _ _ _, _ => rfl
  | _, _, _, _, _, hvar, .sngl P _, hok => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hok
      exact PathCo.path_psubst hvar P hok.1
  | _, _, _, _, _, hvar, .selS P a _, hok => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hok
      simp only [PathCo.psubst, PathCo.path, Path.subst, PathCo.path_psubst hvar P hok.1]
  | _, _, _, _, _, hvar, .both P _, hok => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hok
      exact PathCo.path_psubst hvar P hok.1
  | _, _, _, _, _, hvar, .cast P _, hok => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hok
      exact PathCo.path_psubst hvar P hok.1

mutual

theorem Co.okRoots_psubst : ∀ {s1 s2 n} {ok1 ok2 : BVar s1 .var → Bool} {ok3 : BVar s2 .var → Bool}
    {σ : PathSubst s1 s2},
    VarOnly ok1 σ → (∀ x y, ok1 x = true → ok2 x = true → σ.var x = .var y → ok3 y = true) →
    (c : Co s1 n) → c.okRoots ok1 = true → c.okRoots ok2 = true → (c.psubst σ).okRoots ok3 = true
  | _, _, _, _, _, _, _, _, _, .id, _, _ | _, _, _, _, _, _, _, _, _, .top, _, _
  | _, _, _, _, _, _, _, _, _, .bot, _, _ | _, _, _, _, _, _, _, _, _, .unfold, _, _
  | _, _, _, _, _, _, _, _, _, .unfoldFree, _, _ | _, _, _, _, _, _, _, _, _, .fold, _, _
  | _, _, _, _, _, _, _, _, _, .distL, _, _ | _, _, _, _, _, _, _, _, _, .cvar _, _, _ => rfl
  | _, _, _, _, _, _, _, hvar, hok, .seq c d, h1, h2 | _, _, _, _, _, _, _, hvar, hok, .pair c d, h1, h2
  | _, _, _, _, _, _, _, hvar, hok, .case c d, h1, h2 | _, _, _, _, _, _, _, hvar, hok, .typ _ c d, h1, h2 => by
      simp only [Co.okRoots, Bool.and_eq_true] at h1 h2
      exact band_intro (Co.okRoots_psubst hvar hok c h1.1 h2.1) (Co.okRoots_psubst hvar hok d h1.2 h2.2)
  | _, _, _, _, _, _, _, hvar, hok, .andL c, h1, h2 | _, _, _, _, _, _, _, hvar, hok, .andR c, h1, h2
  | _, _, _, _, _, _, _, hvar, hok, .inl c, h1, h2 | _, _, _, _, _, _, _, hvar, hok, .inr c, h1, h2
  | _, _, _, _, _, _, _, hvar, hok, .fld _ c, h1, h2 | _, _, _, _, _, _, _, hvar, hok, .fix c, h1, h2 =>
      Co.okRoots_psubst hvar hok c h1 h2
  | _, _, _, _, _, _, σ, hvar, hok, .all c d, h1, h2 => by
      simp only [Co.okRoots, Bool.and_eq_true] at h1 h2
      exact band_intro (Co.okRoots_psubst hvar hok c h1.1 h2.1)
        (Co.okRoots_psubst hvar.lift (fun x y hx1 hx2 hxy => by
          cases x with
          | here => cases hxy; rfl
          | there z =>
              obtain ⟨y', hy'⟩ := hvar z hx1
              have h' : (σ.var z).weaken = .var y := hxy
              rw [hy'] at h'; cases h'
              exact hok z y' hx1 hx2 hy') d h1.2 h2.2)
  | _, _, _, _, _, _, σ, hvar, hok, .mu c, h1, h2 =>
      Co.okRoots_psubst hvar.lift (fun x y hx1 hx2 hxy => by
        cases x with
        | here => cases hxy; rfl
        | there z =>
            obtain ⟨y', hy'⟩ := hvar z hx1
            have h' : (σ.var z).weaken = .var y := hxy
            rw [hy'] at h'; cases h'
            exact hok z y' hx1 hx2 hy') c h1 h2
  | _, _, _, _, _, _, _, hvar, hok, .up P _, h1, h2 | _, _, _, _, _, _, _, hvar, hok, .down P _, h1, h2
  | _, _, _, _, _, _, _, hvar, hok, .convSel _ P _ _ _, h1, h2
  | _, _, _, _, _, _, _, hvar, hok, .convSngl _ P _ _, h1, h2 =>
      PathCo.okRoots_psubst hvar hok P h1 h2
  | _, _, _, _, _, _, _, hvar, hok, .boxDown P _ c, h1, h2 => by
      simp only [Co.okRoots, Bool.and_eq_true] at h1 h2
      exact band_intro (PathCo.okRoots_psubst hvar hok P h1.1 h2.1) (Co.okRoots_psubst hvar hok c h1.2 h2.2)

theorem PathCo.okRoots_psubst : ∀ {s1 s2 n} {ok1 ok2 : BVar s1 .var → Bool} {ok3 : BVar s2 .var → Bool}
    {σ : PathSubst s1 s2},
    VarOnly ok1 σ → (∀ x y, ok1 x = true → ok2 x = true → σ.var x = .var y → ok3 y = true) →
    (P : PathCo s1 n) → P.okRoots ok1 = true → P.okRoots ok2 = true → (P.psubst σ).okRoots ok3 = true
  | _, _, _, _, _, _, _, hvar, hok, .var x, h1, h2 => by
      obtain ⟨y, hy⟩ := hvar x h1
      simp only [PathCo.psubst, hy, PathCo.ofPath, PathCo.okRoots]
      exact hok x y h1 h2 hy
  | _, _, _, _, _, _, _, hvar, hok, .sel P _, h1, h2 | _, _, _, _, _, _, _, hvar, hok, .fldI _ _ P, h1, h2 =>
      PathCo.okRoots_psubst hvar hok P h1 h2
  | _, _, _, _, _, _, _, hvar, hok, .sngl P Q, h1, h2 | _, _, _, _, _, _, _, hvar, hok, .selS P _ Q, h1, h2
  | _, _, _, _, _, _, _, hvar, hok, .both P Q, h1, h2 => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at h1 h2
      exact band_intro (PathCo.okRoots_psubst hvar hok P h1.1 h2.1) (PathCo.okRoots_psubst hvar hok Q h1.2 h2.2)
  | _, _, _, _, _, _, _, hvar, hok, .cast P c, h1, h2 => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at h1 h2
      exact band_intro (PathCo.okRoots_psubst hvar hok P h1.1 h2.1) (Co.okRoots_psubst hvar hok c h1.2 h2.2)

end

private theorem liftCoerced_varOnly_le {s1 s2 : Sig} {ok b1 : BVar s1 .var → Bool}
    {b2 : BVar s2 .var → Bool} {σ : PathSubst s1 s2}
    (hvar : VarOnly ok σ) (hb : ∀ x y, ok x = true → b1 x = true → σ.var x = .var y → b2 y = true) :
    ∀ x y, liftAllow ok x = true → liftCoerced b1 x = true → σ.lift.var x = .var y → liftCoerced b2 y = true := by
  intro x y hx1 hx2 hxy
  cases x with
  | here => cases hx2
  | there z =>
      obtain ⟨y', hy'⟩ := hvar z hx1
      have h' : (σ.var z).weaken = .var y := hxy
      rw [hy'] at h'; cases h'; exact hb z y' hx1 hx2 hy'

private theorem liftCoerced_varOnly {s1 s2 : Sig} {ok b1 : BVar s1 .var → Bool}
    {b2 : BVar s2 .var → Bool} {σ : PathSubst s1 s2}
    (h : VarOnly ok σ) (hb : ∀ x y, ok x = true → σ.var x = .var y → b2 y = b1 x) :
    ∀ x y, liftAllow ok x = true → σ.lift.var x = .var y → liftCoerced b2 y = liftCoerced b1 x := by
  intro x y hx hxy
  cases x with
  | here => cases hxy; rfl
  | there z =>
      obtain ⟨y', hy'⟩ := h z hx
      have h' : (σ.var z).weaken = .var y := hxy
      rw [hy'] at h'; cases h'; exact hb z y' hx hy'

mutual

theorem Co.skel_psubst_le : ∀ {s1 s2 n} {ok b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {σ : PathSubst s1 s2}, VarOnly ok σ →
    (∀ x y, ok x = true → b1 x = true → σ.var x = .var y → b2 y = true) →
    (c : Co s1 n) → c.okRoots ok = true → (c.skel b1).Le ((c.psubst σ).skel b2)
  | _, _, _, _, _, _, _, _, _, .id, _ | _, _, _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, _, _, _, .unfoldFree, _
  | _, _, _, _, _, _, _, _, _, .fold, _ | _, _, _, _, _, _, _, _, _, .distL, _
  | _, _, _, _, _, _, _, _, _, .cvar _, _ => trivial
  | _, _, _, _, _, _, _, h, hb, .seq c d, hok | _, _, _, _, _, _, _, h, hb, .pair c d, hok
  | _, _, _, _, _, _, _, h, hb, .case c d, hok | _, _, _, _, _, _, _, h, hb, .typ _ c d, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      exact ⟨Co.skel_psubst_le h hb c hok.1, Co.skel_psubst_le h hb d hok.2⟩
  | _, _, _, _, _, _, _, h, hb, .andL c, hok | _, _, _, _, _, _, _, h, hb, .andR c, hok
  | _, _, _, _, _, _, _, h, hb, .inl c, hok | _, _, _, _, _, _, _, h, hb, .inr c, hok
  | _, _, _, _, _, _, _, h, hb, .fld _ c, hok | _, _, _, _, _, _, _, h, hb, .fix c, hok =>
      Co.skel_psubst_le h hb c hok
  | _, _, _, _, _, _, _, h, hb, .all c d, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      exact ⟨Co.skel_psubst_le h hb c hok.1, Co.skel_psubst_le h.lift (liftCoerced_varOnly_le h hb) d hok.2⟩
  | _, _, _, _, _, _, _, h, hb, .mu c, hok =>
      Co.skel_psubst_le h.lift (liftCoerced_varOnly_le h hb) c hok
  | _, _, _, _, _, _, _, h, hb, .up P _, hok | _, _, _, _, _, _, _, h, hb, .down P _, hok
  | _, _, _, _, _, _, _, h, hb, .convSel _ P _ _ _, hok | _, _, _, _, _, _, _, h, hb, .convSngl _ P _ _, hok =>
      PathCo.skel_psubst_le h hb P hok
  | _, _, _, _, _, _, _, h, hb, .boxDown P _ c, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      exact ⟨PathCo.skel_psubst_le h hb P hok.1, Co.skel_psubst_le h hb c hok.2⟩

theorem PathCo.skel_psubst_le : ∀ {s1 s2 n} {ok b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {σ : PathSubst s1 s2}, VarOnly ok σ →
    (∀ x y, ok x = true → b1 x = true → σ.var x = .var y → b2 y = true) →
    (P : PathCo s1 n) → P.okRoots ok = true → (P.skel b1).Le ((P.psubst σ).skel b2)
  | _, _, _, _, _, _, _, h, hb, .var x, hok => by
      obtain ⟨y, hy⟩ := h x hok
      simp only [PathCo.psubst, hy, PathCo.ofPath, PathCo.skel, PathSkel.Le]
      intro hx; exact hb x y hok hx hy
  | _, _, _, _, _, _, _, h, hb, .sel P _, hok | _, _, _, _, _, _, _, h, hb, .fldI _ _ P, hok =>
      PathCo.skel_psubst_le h hb P hok
  | _, _, _, _, _, _, _, h, hb, .selS P _ _, hok => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hok
      exact PathCo.skel_psubst_le h hb P hok.1
  | _, _, _, _, _, _, _, h, hb, .sngl P Q, hok | _, _, _, _, _, _, _, h, hb, .both P Q, hok => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hok
      exact ⟨PathCo.skel_psubst_le h hb P hok.1, PathCo.skel_psubst_le h hb Q hok.2⟩
  | _, _, _, _, _, _, _, h, hb, .cast P c, hok => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hok
      exact ⟨PathCo.skel_psubst_le h hb P hok.1, Co.skel_psubst_le h hb c hok.2⟩

end

mutual

theorem Co.skel_psubst : ∀ {s1 s2 n} {ok b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {σ : PathSubst s1 s2}, VarOnly ok σ → (∀ x y, ok x = true → σ.var x = .var y → b2 y = b1 x) →
    (c : Co s1 n) → c.okRoots ok = true → (c.psubst σ).skel b2 = c.skel b1
  | _, _, _, _, _, _, _, _, _, .id, _ | _, _, _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, _, _, _, .unfoldFree, _
  | _, _, _, _, _, _, _, _, _, .fold, _ | _, _, _, _, _, _, _, _, _, .distL, _
  | _, _, _, _, _, _, _, _, _, .cvar _, _ => rfl
  | _, _, _, _, _, _, _, h, hb, .seq c d, hok | _, _, _, _, _, _, _, h, hb, .pair c d, hok
  | _, _, _, _, _, _, _, h, hb, .case c d, hok | _, _, _, _, _, _, _, h, hb, .typ _ c d, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      simp only [Co.psubst, Co.skel, Co.skel_psubst h hb c hok.1, Co.skel_psubst h hb d hok.2]
  | _, _, _, _, _, _, _, h, hb, .andL c, hok | _, _, _, _, _, _, _, h, hb, .andR c, hok
  | _, _, _, _, _, _, _, h, hb, .inl c, hok | _, _, _, _, _, _, _, h, hb, .inr c, hok
  | _, _, _, _, _, _, _, h, hb, .fld _ c, hok | _, _, _, _, _, _, _, h, hb, .fix c, hok => by
      simp only [Co.psubst, Co.skel, Co.skel_psubst h hb c hok]
  | _, _, _, _, _, _, _, h, hb, .all c d, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      simp only [Co.psubst, Co.skel, Co.skel_psubst h hb c hok.1,
        Co.skel_psubst h.lift (liftCoerced_varOnly h hb) d hok.2]
  | _, _, _, _, _, _, _, h, hb, .mu c, hok => by
      simp only [Co.psubst, Co.skel, Co.skel_psubst h.lift (liftCoerced_varOnly h hb) c hok]
  | _, _, _, _, _, _, _, h, hb, .up P _, hok | _, _, _, _, _, _, _, h, hb, .down P _, hok
  | _, _, _, _, _, _, _, h, hb, .convSel _ P _ _ _, hok
  | _, _, _, _, _, _, _, h, hb, .convSngl _ P _ _, hok => by
      simp only [Co.psubst, Co.skel, PathCo.skel_psubst h hb P hok]
  | _, _, _, _, _, _, _, h, hb, .boxDown P _ c, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      simp only [Co.psubst, Co.skel, PathCo.skel_psubst h hb P hok.1, Co.skel_psubst h hb c hok.2]

theorem PathCo.skel_psubst : ∀ {s1 s2 n} {ok b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {σ : PathSubst s1 s2}, VarOnly ok σ → (∀ x y, ok x = true → σ.var x = .var y → b2 y = b1 x) →
    (P : PathCo s1 n) → P.okRoots ok = true → (P.psubst σ).skel b2 = P.skel b1
  | _, _, _, _, _, _, _, h, hb, .var x, hok => by
      obtain ⟨y, hy⟩ := h x hok
      simp only [PathCo.psubst, hy, PathCo.ofPath, PathCo.skel, hb x y hok hy]
  | _, _, _, _, _, _, _, h, hb, .sel P _, hok | _, _, _, _, _, _, _, h, hb, .fldI _ _ P, hok => by
      simp only [PathCo.psubst, PathCo.skel, PathCo.skel_psubst h hb P hok]
  | _, _, _, _, _, _, _, h, hb, .selS P _ _, hok => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hok
      simp only [PathCo.psubst, PathCo.skel, PathCo.skel_psubst h hb P hok.1]
  | _, _, _, _, _, _, _, h, hb, .sngl P Q, hok | _, _, _, _, _, _, _, h, hb, .both P Q, hok => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hok
      simp only [PathCo.psubst, PathCo.skel, PathCo.skel_psubst h hb P hok.1, PathCo.skel_psubst h hb Q hok.2]
  | _, _, _, _, _, _, _, h, hb, .cast P c, hok => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hok
      simp only [PathCo.psubst, PathCo.skel, PathCo.skel_psubst h hb P hok.1, Co.skel_psubst h hb c hok.2]

end

theorem PurePath0_psubst_eq {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2}
    (h : VarOnly ok σ) (P : PathCo s1 n) (hok : P.okRoots ok = true) :
    PurePath0 (P.psubst σ) = PurePath0 P := by
  rw [PurePath0, PurePath0, PurePath_eq_skel, PurePath_eq_skel,
    PathCo.skel_psubst h (fun _ _ _ _ => rfl) P hok]

theorem UnderPair_psubst_eq {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2}
    (h : VarOnly ok σ) (c : Co s1 n) (hok : c.okRoots ok = true) :
    UnderPair (c.psubst σ) = UnderPair c := by
  rw [UnderPair, UnderPair, ProdPair_eq_skel, ProdPair_eq_skel,
    Co.skel_psubst h (fun _ _ _ _ => rfl) c hok]

-- 1-line corollaries: guards under `psubst`
theorem PureK_psubst {s1 s2 n} {ok b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {σ : PathSubst s1 s2} (hvar : VarOnly ok σ)
    (hb : ∀ x y, ok x = true → b1 x = true → σ.var x = .var y → b2 y = true)
    (c : Co s1 n) (hok : c.okRoots ok = true) (hp : PureK b1 c = true) : PureK b2 (c.psubst σ) = true := by
  rw [PureK_eq_skel] at hp ⊢; exact CoSkel.Le.pure (Co.skel_psubst_le hvar hb c hok) hp

theorem PurePath_psubst {s1 s2 n} {ok b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {σ : PathSubst s1 s2} (hvar : VarOnly ok σ)
    (hb : ∀ x y, ok x = true → b1 x = true → σ.var x = .var y → b2 y = true)
    (P : PathCo s1 n) (hok : P.okRoots ok = true) (hp : PurePath b1 P = true) : PurePath b2 (P.psubst σ) = true := by
  rw [PurePath_eq_skel] at hp ⊢; exact PathSkel.Le.pure (PathCo.skel_psubst_le hvar hb P hok) hp

theorem ProdSpine_psubst {s1 s2 n} {ok b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {σ : PathSubst s1 s2} (hvar : VarOnly ok σ)
    (hb : ∀ x y, ok x = true → b1 x = true → σ.var x = .var y → b2 y = true)
    (c : Co s1 n) (hok : c.okRoots ok = true) (hp : ProdSpine b1 c = true) : ProdSpine b2 (c.psubst σ) = true := by
  rw [ProdSpine_eq_skel] at hp ⊢; exact CoSkel.Le.prodSpine (Co.skel_psubst_le hvar hb c hok) hp

theorem ProdPair_psubst {s1 s2 n} {ok b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {σ : PathSubst s1 s2} (hvar : VarOnly ok σ)
    (hb : ∀ x y, ok x = true → b1 x = true → σ.var x = .var y → b2 y = true)
    (c : Co s1 n) (hok : c.okRoots ok = true) (hp : ProdPair b1 c = true) : ProdPair b2 (c.psubst σ) = true := by
  rw [ProdPair_eq_skel] at hp ⊢; exact CoSkel.Le.prodPair (Co.skel_psubst_le hvar hb c hok) hp

theorem ProdValid_psubst {s1 s2 n} {ok b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {σ : PathSubst s1 s2} (hvar : VarOnly ok σ)
    (hb : ∀ x y, ok x = true → b1 x = true → σ.var x = .var y → b2 y = true)
    (c : Co s1 n) (hok : c.okRoots ok = true) (hp : ProdValid b1 c = true) : ProdValid b2 (c.psubst σ) = true := by
  rw [ProdValid_eq_skel] at hp ⊢; exact CoSkel.Le.prodValid (Co.skel_psubst_le hvar hb c hok) hp

theorem ProdValidPath_psubst {s1 s2 n} {ok b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {σ : PathSubst s1 s2} (hvar : VarOnly ok σ)
    (hb : ∀ x y, ok x = true → b1 x = true → σ.var x = .var y → b2 y = true)
    (P : PathCo s1 n) (hok : P.okRoots ok = true) (hp : ProdValidPath b1 P = true) :
    ProdValidPath b2 (P.psubst σ) = true := by
  rw [ProdValidPath_eq_skel] at hp ⊢; exact PathSkel.Le.prodValid (PathCo.skel_psubst_le hvar hb P hok) hp

/-! ## 5. `CoTy` / `PathCoTy` structural theorems -/

mutual

theorem CoTy.prodValid : ∀ {s n} {Γ : Ctx s} {Φ : CoEnv s n} {o} {c : Co s n} {S T : Ty s},
    CoTy Γ Φ o c S T → ProdValid Γ.bare c = true
  | _, _, _, _, _, _, _, _, .id | _, _, _, _, _, _, _, _, .top | _, _, _, _, _, _, _, _, .bot
  | _, _, _, _, _, _, _, _, .unfold | _, _, _, _, _, _, _, _, .unfoldFree | _, _, _, _, _, _, _, _, .fold
  | _, _, _, _, _, _, _, _, .distL | _, _, _, _, _, _, _, _, .cvar _ _ => rfl
  | _, _, _, _, _, _, _, _, .seq h1 h2 | _, _, _, _, _, _, _, _, .pair h1 h2
  | _, _, _, _, _, _, _, _, .case h1 h2 | _, _, _, _, _, _, _, _, .typ h1 h2
  | _, _, _, _, _, _, _, _, .all h1 h2 =>
      band_intro h1.prodValid h2.prodValid
  | _, _, _, _, _, _, _, _, .andL h1 | _, _, _, _, _, _, _, _, .andR h1
  | _, _, _, _, _, _, _, _, .inl h1 | _, _, _, _, _, _, _, _, .inr h1
  | _, _, _, _, _, _, _, _, .fld h1 | _, _, _, _, _, _, _, _, .mu _ h1 => h1.prodValid
  | _, _, _, _, _, _, _, _, .up hP | _, _, _, _, _, _, _, _, .down hP
  | _, _, _, _, _, _, _, _, .convSelF hP | _, _, _, _, _, _, _, _, .convSelB hP
  | _, _, _, _, _, _, _, _, .convSnglF hP | _, _, _, _, _, _, _, _, .convSnglB hP => hP.prodValid
  | _, _, _, _, _, _, _, _, .boxDown hP hc => band_intro hP.prodValid hc.prodValid
  | _, _, _, _, _, _, _, _, .fix hp _ _ => hp

theorem PathCoTy.prodValid : ∀ {s n} {Γ : Ctx s} {Φ : CoEnv s n} {P : PathCo s n} {T : Ty s},
    PathCoTy Γ Φ P T → ProdValidPath Γ.bare P = true
  | _, _, _, _, _, _, .var => rfl
  | _, _, _, _, _, _, .sel hP | _, _, _, _, _, _, .fldI hP _ | _, _, _, _, _, _, .selS hP _ _ => hP.prodValid
  | _, _, _, _, _, _, .sngl hP hQ | _, _, _, _, _, _, .both hP hQ _ => band_intro hP.prodValid hQ.prodValid
  | _, _, _, _, _, _, .cast hP hc => band_intro hP.prodValid hc.prodValid

end

theorem CoTy.anySubject_aux {Γ : Ctx s} {Φ : CoEnv s n} {o} {c : Co s n} {S T : Ty s} :
    CoTy Γ Φ o c S T → o = none → ∀ o', CoTy Γ Φ o' c S T
  | .id, _, _ => .id
  | .top, _, _ => .top
  | .bot, _, _ => .bot
  | .seq h1 h2, e, o' => .seq (h1.anySubject_aux e o') (h2.anySubject_aux e o')
  | .unfold, e, _ => by cases e
  | .unfoldFree, _, _ => .unfoldFree
  | .fold, e, _ => by cases e
  | .andL h1, e, o' => .andL (h1.anySubject_aux e o')
  | .andR h1, e, o' => .andR (h1.anySubject_aux e o')
  | .pair h1 h2, e, o' => .pair (h1.anySubject_aux e o') (h2.anySubject_aux e o')
  | .inl h1, e, o' => .inl (h1.anySubject_aux e o')
  | .inr h1, e, o' => .inr (h1.anySubject_aux e o')
  | .case h1 h2, e, o' => .case (h1.anySubject_aux e o') (h2.anySubject_aux e o')
  | .distL, _, _ => .distL
  | .fld (a := a) h1, e, o' => by
      subst e; exact .fld (h1.anySubject_aux rfl (o'.map (fun p => Path.sel p a)))
  | .typ h1 h2, _, _ => .typ h1 h2
  | .all h1 h2, _, _ => .all h1 h2
  | .mu hok h1, _, _ => .mu hok h1
  | .up hP, _, _ => .up hP
  | .down hP, _, _ => .down hP
  | .boxDown hP hc, e, o' => .boxDown hP (hc.anySubject_aux e o')
  | .convSelF hP, _, _ => .convSelF hP
  | .convSelB hP, _, _ => .convSelB hP
  | .convSnglF hP, _, _ => .convSnglF hP
  | .convSnglB hP, _, _ => .convSnglB hP
  | .cvar heq hor, e, _ => by subst e; rcases hor with rfl | rfl <;> exact .cvar heq (.inl rfl)
  | .fix hs hc hor, e, _ => by subst e; rcases hor with rfl | rfl <;> exact .fix hs hc (.inl rfl)

theorem CoTy.anySubject {Γ : Ctx s} {Φ : CoEnv s n} {c : Co s n} {S T : Ty s}
    (h : CoTy Γ Φ none c S T) (o' : Option (Path s)) : CoTy Γ Φ o' c S T :=
  h.anySubject_aux rfl o'

theorem Ctx.cons_renames {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hρ : ∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ) (S : Ty s1) (b : Bool) :
    ∀ x, (Γ2.cons (S.rename ρ) b).lookup (ρ.lift.var x) = ((Γ1.cons S b).lookup x).rename ρ.lift := by
  intro x; cases x with
  | here => exact (Ty.weaken_rename S ρ).symm
  | there y => show (Γ2.lookup (ρ.var y)).weaken = (Γ1.lookup y).weaken.rename ρ.lift; rw [hρ y, Ty.weaken_rename]

mutual

theorem CoTy.rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {Φ : CoEnv s1 n} {ρ : Rename s1 s2}
    (hρ : ∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    (hb : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true)
    {o} {c : Co s1 n} {S T : Ty s1} :
    CoTy Γ1 Φ o c S T →
    CoTy Γ2 (Φ.rename ρ) (o.map (·.rename ρ)) (c.rename ρ) (S.rename ρ) (T.rename ρ)
  | .id => .id
  | .top => .top
  | .bot => .bot
  | .seq h1 h2 => .seq (h1.rename hρ hb) (h2.rename hρ hb)
  | .unfold => by rw [Ty.substPath_rename]; exact .unfold
  | .unfoldFree => by simp only [Co.rename, Ty.rename, Ty.weaken_rename]; exact .unfoldFree
  | .fold => by rw [Ty.substPath_rename]; exact .fold
  | .andL h => .andL (h.rename hρ hb)
  | .andR h => .andR (h.rename hρ hb)
  | .pair h1 h2 => .pair (h1.rename hρ hb) (h2.rename hρ hb)
  | .inl h => .inl (h.rename hρ hb)
  | .inr h => .inr (h.rename hρ hb)
  | .case h1 h2 => .case (h1.rename hρ hb) (h2.rename hρ hb)
  | .distL => .distL
  | .fld (a := a) h => by
      have h' := h.rename hρ hb
      have hm : (o.map (·.sel a)).map (·.rename ρ) = (o.map (·.rename ρ)).map (·.sel a) := by
        cases o <;> rfl
      rw [hm] at h'
      exact .fld h'
  | .typ h1 h2 => .typ (h1.rename hρ hb) (h2.rename hρ hb)
  | .all h1 h2 => by
      have h2' := h2.rename (Ctx.cons_renames hρ _ false)
        (fun x hx => by cases x with | here => cases hx | there y => exact hb y hx)
      rw [CoEnv.weaken_rename] at h2'
      exact .all (h1.rename hρ hb) h2'
  | .mu hok h => by
      have h' := h.rename (Ctx.cons_renames hρ .top false)
        (fun x hx => by cases x with | here => cases hx | there y => exact hb y hx)
      rw [CoEnv.weaken_rename] at h'
      refine .mu (Co.okRoots_rename (fun x hx => ?_) _ hok) h'
      cases x with | here => cases hx | there _ => rfl
  | .up hP => by
      have hP' := hP.rename hρ hb
      simp only [Co.rename, Ty.rename, ← PathCo.path_rename]; exact .up hP'
  | .down hP => by
      have hP' := hP.rename hρ hb
      simp only [Co.rename, Ty.rename, ← PathCo.path_rename]; exact .down hP'
  | .boxDown hP hc => by
      have hP' := hP.rename hρ hb
      simp only [Co.rename, Ty.rename, ← PathCo.path_rename]; exact .boxDown hP' (hc.rename hρ hb)
  | .convSelF hP => by
      have hP' := hP.rename hρ hb
      simp only [Co.rename, Ty.rename, Path.ext_rename, ← PathCo.path_rename]; exact .convSelF hP'
  | .convSelB hP => by
      have hP' := hP.rename hρ hb
      simp only [Co.rename, Ty.rename, Path.ext_rename, ← PathCo.path_rename]; exact .convSelB hP'
  | .convSnglF hP => by
      have hP' := hP.rename hρ hb
      simp only [Co.rename, Ty.rename, Path.ext_rename, ← PathCo.path_rename]; exact .convSnglF hP'
  | .convSnglB hP => by
      have hP' := hP.rename hρ hb
      simp only [Co.rename, Ty.rename, Path.ext_rename, ← PathCo.path_rename]; exact .convSnglB hP'
  | .cvar heq hor => by
      rcases hor with rfl | rfl
      · exact .cvar (by simp only [CoEnv.rename, heq, Option.map]) (.inl rfl)
      · exact .cvar (by simp only [CoEnv.rename, heq]) (.inr rfl)
  | .fix hs h hor => by
      have h' := h.rename hρ hb
      rw [CoEnv.cons_rename] at h'
      refine .fix (ProdSpine_rename hb _ hs) h' ?_
      rcases hor with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl

theorem PathCoTy.rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {Φ : CoEnv s1 n} {ρ : Rename s1 s2}
    (hρ : ∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    (hb : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true)
    {P : PathCo s1 n} {T : Ty s1} :
    PathCoTy Γ1 Φ P T → PathCoTy Γ2 (Φ.rename ρ) (P.rename ρ) (T.rename ρ)
  | .var => by rw [← hρ _]; exact .var
  | .sel hP => .sel (hP.rename hρ hb)
  | .fldI hQ heq => .fldI (hQ.rename hρ hb) (by rw [PathCo.path_rename, heq]; rfl)
  | .sngl hP hQ => by
      have hP' := hP.rename hρ hb
      simp only [Ty.rename, ← PathCo.path_rename] at hP'
      exact .sngl hP' (hQ.rename hρ hb)
  | .selS hP hQ heq => by
      have hQ' := hQ.rename hρ hb
      have hΦ : CoEnv.empty.rename ρ = CoEnv.empty := funext (fun i => Fin.elim0 i)
      rw [hΦ] at hQ'
      exact .selS (hP.rename hρ hb) hQ' (by rw [PathCo.path_rename, heq]; rfl)
  | .both hP hQ heq => .both (hP.rename hρ hb) (hQ.rename hρ hb) (by rw [PathCo.path_rename, PathCo.path_rename, heq])
  | .cast hP hc => by
      have hc' := hc.rename hρ hb
      simp only [Option.map, ← PathCo.path_rename] at hc'
      exact .cast (hP.rename hρ hb) hc'

end

mutual

theorem CoTy.crename {Γ : Ctx s} {Φ1 : CoEnv s n1} {Φ2 : CoEnv s n2} {f : Fin n1 → Fin n2}
    (hf : ∀ i, Φ2 (f i) = Φ1 i) {o} {c : Co s n1} {S T : Ty s} :
    CoTy Γ Φ1 o c S T → CoTy Γ Φ2 o (c.crename f) S T
  | .id => .id
  | .top => .top
  | .bot => .bot
  | .seq h1 h2 => .seq (h1.crename hf) (h2.crename hf)
  | .unfold => .unfold
  | .unfoldFree => .unfoldFree
  | .fold => .fold
  | .andL h1 => .andL (h1.crename hf)
  | .andR h1 => .andR (h1.crename hf)
  | .pair h1 h2 => .pair (h1.crename hf) (h2.crename hf)
  | .inl h1 => .inl (h1.crename hf)
  | .inr h1 => .inr (h1.crename hf)
  | .case h1 h2 => .case (h1.crename hf) (h2.crename hf)
  | .distL => .distL
  | .fld h1 => .fld (h1.crename hf)
  | .typ h1 h2 => .typ (h1.crename hf) (h2.crename hf)
  | .all h1 h2 => .all (h1.crename hf) (h2.crename (fun i => by simp only [CoEnv.weaken, CoEnv.rename, hf]))
  | .mu hok h1 =>
      .mu (by rw [Co.okRoots_crename]; exact hok)
          (h1.crename (fun i => by simp only [CoEnv.weaken, CoEnv.rename, hf]))
  | .up hP => by
      have hP' := hP.crename hf; simp only [Co.crename, ← PathCo.path_crename _ f]; exact .up hP'
  | .down hP => by
      have hP' := hP.crename hf; simp only [Co.crename, ← PathCo.path_crename _ f]; exact .down hP'
  | .boxDown hP hc => by
      have hP' := hP.crename hf; simp only [Co.crename, ← PathCo.path_crename _ f]; exact .boxDown hP' (hc.crename hf)
  | .convSelF hP => by
      have hP' := hP.crename hf; simp only [Co.crename, ← PathCo.path_crename _ f]; exact .convSelF hP'
  | .convSelB hP => by
      have hP' := hP.crename hf; simp only [Co.crename, ← PathCo.path_crename _ f]; exact .convSelB hP'
  | .convSnglF hP => by
      have hP' := hP.crename hf; simp only [Co.crename, ← PathCo.path_crename _ f]; exact .convSnglF hP'
  | .convSnglB hP => by
      have hP' := hP.crename hf; simp only [Co.crename, ← PathCo.path_crename _ f]; exact .convSnglB hP'
  | .cvar heq hor => .cvar (by rw [hf, heq]) hor
  | .fix hs h1 hor =>
      .fix (by rw [ProdSpine_crename]; exact hs) (h1.crename (fun i => by
        cases i using Fin.cases with | zero => rfl | succ j => exact hf j)) hor

theorem PathCoTy.crename {Γ : Ctx s} {Φ1 : CoEnv s n1} {Φ2 : CoEnv s n2} {f : Fin n1 → Fin n2}
    (hf : ∀ i, Φ2 (f i) = Φ1 i) {P : PathCo s n1} {T : Ty s} :
    PathCoTy Γ Φ1 P T → PathCoTy Γ Φ2 (P.crename f) T
  | .var => .var
  | .sel hP => .sel (hP.crename hf)
  | .fldI hQ heq => .fldI (hQ.crename hf) (by rw [PathCo.path_crename, heq])
  | .sngl hP hQ => by
      have hP' := hP.crename hf; rw [← PathCo.path_crename _ f] at hP'; exact .sngl hP' (hQ.crename hf)
  | .selS hP hQ heq => .selS (hP.crename hf) hQ heq
  | .both hP hQ heq => .both (hP.crename hf) (hQ.crename hf) (by rw [PathCo.path_crename, PathCo.path_crename, heq])
  | .cast hP hc => by
      have hc' := hc.crename hf; rw [← PathCo.path_crename _ f] at hc'; exact .cast (hP.crename hf) hc'

end

private theorem csubstCo_weaken_entry {Γ : Ctx s} {Φ2 : CoEnv s n2} {S2 : Ty s}
    {e : Option (Path s) × Ty s × Ty s} {g : Co s n2}
    (h : let (o', S', T') := e; CoTy Γ Φ2 o' g S' T' ∧ ProdPair Γ.bare g = true) :
    let (o', S', T') := (let (o, S, T) := e; (o.map (·.rename Rename.succ), S.rename Rename.succ, T.rename Rename.succ))
    CoTy (Γ.cons S2 false) Φ2.weaken o' g.weaken S' T' ∧ ProdPair (Γ.cons S2 false).bare g.weaken = true := by
  rcases e with ⟨o', S', T'⟩
  exact ⟨h.1.rename (Γ2 := Γ.cons S2 false) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx),
    ProdPair_rename (fun _ hx => hx) g h.2⟩

private theorem csubstCo_lift_entry {Γ : Ctx s} {Φ2 : CoEnv s n2}
    {e0 e : Option (Path s) × Ty s × Ty s} {g : Co s n2}
    (h : let (o', S', T') := e; CoTy Γ Φ2 o' g S' T' ∧ ProdPair Γ.bare g = true) :
    let (o', S', T') := e
    CoTy Γ (Φ2.cons e0) o' g.cweaken S' T' ∧ ProdPair Γ.bare g.cweaken = true := by
  rcases e with ⟨o', S', T'⟩
  exact ⟨h.1.crename (f := Fin.succ) (fun _ => rfl), by rw [Co.cweaken, ProdPair_crename]; exact h.2⟩

private theorem csubstCo_entry_pair {Γ : Ctx s} {Φ2 : CoEnv s n2}
    {e : Option (Path s) × Ty s × Ty s} {g : Co s n2}
    (h : let (o', S', T') := e; CoTy Γ Φ2 o' g S' T' ∧ ProdPair Γ.bare g = true) :
    ProdPair Γ.bare g.cweaken = true := by
  rcases e with ⟨_, _, _⟩; rw [Co.cweaken, ProdPair_crename]; exact h.2

private theorem csubstCo_cvar {Γ : Ctx s} {Φ1 : CoEnv s n1} {Φ2 : CoEnv s n2}
    {f : Fin n1 → Co s n2} {i : Fin n1} {o o' : Option (Path s)} {S T : Ty s}
    (hf : ∀ j, let (o'', S', T') := Φ1 j; CoTy Γ Φ2 o'' (f j) S' T' ∧ ProdPair Γ.bare (f j) = true)
    (heq : Φ1 i = (o', S, T)) (hor : o' = none ∨ o' = o) :
    CoTy Γ Φ2 o (f i) S T := by
  have hfi := hf i; rw [heq] at hfi
  rcases hor with rfl | rfl
  · exact hfi.1.anySubject o
  · exact hfi.1

mutual

theorem CoTy.csubstCo {Γ : Ctx s} {Φ1 : CoEnv s n1} {Φ2 : CoEnv s n2} {f : Fin n1 → Co s n2}
    (hf : ∀ i, let (o', S', T') := Φ1 i; CoTy Γ Φ2 o' (f i) S' T' ∧ ProdPair Γ.bare (f i) = true)
    {o} {c : Co s n1} {S T : Ty s} :
    CoTy Γ Φ1 o c S T → CoTy Γ Φ2 o (c.csubstCo f) S T
  | .id => .id
  | .top => .top
  | .bot => .bot
  | .seq h1 h2 => .seq (h1.csubstCo hf) (h2.csubstCo hf)
  | .unfold => .unfold
  | .unfoldFree => .unfoldFree
  | .fold => .fold
  | .andL h1 => .andL (h1.csubstCo hf)
  | .andR h1 => .andR (h1.csubstCo hf)
  | .pair h1 h2 => .pair (h1.csubstCo hf) (h2.csubstCo hf)
  | .inl h1 => .inl (h1.csubstCo hf)
  | .inr h1 => .inr (h1.csubstCo hf)
  | .case h1 h2 => .case (h1.csubstCo hf) (h2.csubstCo hf)
  | .distL => .distL
  | .fld h1 => .fld (h1.csubstCo hf)
  | .typ h1 h2 => .typ (h1.csubstCo hf) (h2.csubstCo hf)
  | .all h1 h2 => .all (h1.csubstCo hf) (h2.csubstCo (fun i => csubstCo_weaken_entry (hf i)))
  | .mu hok h1 =>
      .mu (Co.okRoots_csubstCo blockHere _ _ hok (fun i => Co.okRoots_weaken_blockHere (f i)))
          (h1.csubstCo (fun i => csubstCo_weaken_entry (hf i)))
  | .up hP => by
      have hP' := hP.csubstCo hf; simp only [Co.csubstCo, ← PathCo.path_csubstCo _ f]; exact .up hP'
  | .down hP => by
      have hP' := hP.csubstCo hf; simp only [Co.csubstCo, ← PathCo.path_csubstCo _ f]; exact .down hP'
  | .boxDown hP hc => by
      have hP' := hP.csubstCo hf; simp only [Co.csubstCo, ← PathCo.path_csubstCo _ f]; exact .boxDown hP' (hc.csubstCo hf)
  | .convSelF hP => by
      have hP' := hP.csubstCo hf; simp only [Co.csubstCo, ← PathCo.path_csubstCo _ f]; exact .convSelF hP'
  | .convSelB hP => by
      have hP' := hP.csubstCo hf; simp only [Co.csubstCo, ← PathCo.path_csubstCo _ f]; exact .convSelB hP'
  | .convSnglF hP => by
      have hP' := hP.csubstCo hf; simp only [Co.csubstCo, ← PathCo.path_csubstCo _ f]; exact .convSnglF hP'
  | .convSnglB hP => by
      have hP' := hP.csubstCo hf; simp only [Co.csubstCo, ← PathCo.path_csubstCo _ f]; exact .convSnglB hP'
  | .cvar heq hor => csubstCo_cvar hf heq hor
  | .fix hs h1 hor =>
      .fix (ProdSpine_csubstCo _ _ _ hs (fun i => by
          cases i using Fin.cases with
          | zero => rfl
          | succ j => exact csubstCo_entry_pair (hf j)))
        (h1.csubstCo (fun i => by
          cases i using Fin.cases with
          | zero => exact ⟨.cvar rfl (.inr rfl), rfl⟩
          | succ j => exact csubstCo_lift_entry (hf j)))
        hor

theorem PathCoTy.csubstCo {Γ : Ctx s} {Φ1 : CoEnv s n1} {Φ2 : CoEnv s n2} {f : Fin n1 → Co s n2}
    (hf : ∀ i, let (o', S', T') := Φ1 i; CoTy Γ Φ2 o' (f i) S' T' ∧ ProdPair Γ.bare (f i) = true)
    {P : PathCo s n1} {T : Ty s} :
    PathCoTy Γ Φ1 P T → PathCoTy Γ Φ2 (P.csubstCo f) T
  | .var => .var
  | .sel hP => .sel (hP.csubstCo hf)
  | .fldI hQ heq => .fldI (hQ.csubstCo hf) (by rw [PathCo.path_csubstCo, heq])
  | .sngl hP hQ => by
      have hP' := hP.csubstCo hf; rw [← PathCo.path_csubstCo _ f] at hP'; exact .sngl hP' (hQ.csubstCo hf)
  | .selS hP hQ heq => .selS (hP.csubstCo hf) hQ heq
  | .both hP hQ heq => .both (hP.csubstCo hf) (hQ.csubstCo hf) (by rw [PathCo.path_csubstCo, PathCo.path_csubstCo, heq])
  | .cast hP hc => by
      have hc' := hc.csubstCo hf; rw [← PathCo.path_csubstCo _ f] at hc'; exact .cast (hP.csubstCo hf) hc'

end

theorem CoTy.unfoldFix {Γ : Ctx s} {c : Co s 1} {o} {S T : Ty s}
    (h : CoTy Γ CoEnv.empty o (.fix c) S T) :
    CoTy Γ CoEnv.empty o (c.subst0 (.fix c)) S T := by
  cases h with
  | fix hs hc hor =>
      have hfix : CoTy Γ CoEnv.empty _ (.fix c) S T := .fix hs hc (.inr rfl)
      have hsub : CoTy Γ CoEnv.empty _ (c.subst0 (.fix c)) S T :=
        hc.csubstCo (fun i => by
          cases i using Fin.cases with
          | zero => exact ⟨hfix, hs⟩
          | succ j => exact Fin.elim0 j)
      rcases hor with rfl | rfl
      · exact hsub.anySubject o
      · exact hsub

/-! ### `CoTy.psubst` and `CoTy.psubst_one` (for `Step.mu`) -/

private theorem Ctx.cons_psubst {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ok : BVar s1 .var → Bool}
    {σ : PathSubst s1 s2} (hvar : VarOnly ok σ)
    (hΓ : ∀ x y, ok x = true → σ.var x = .var y → Γ2.lookup y = (Γ1.lookup x).subst σ)
    (S : Ty s1) (b : Bool) :
    ∀ x y, liftAllow ok x = true → σ.lift.var x = .var y →
      (Γ2.cons (S.subst σ) b).lookup y = ((Γ1.cons S b).lookup x).subst σ.lift := by
  intro x y hx hxy
  cases x with
  | here =>
      cases hxy
      show (S.subst σ).weaken = S.weaken.subst σ.lift
      exact (Ty.weaken_subst_lift S σ).symm
  | there z =>
      obtain ⟨y', hy'⟩ := hvar z hx
      have h' : (σ.var z).weaken = .var y := hxy
      rw [hy'] at h'; cases h'
      show (Γ2.lookup y').weaken = (Γ1.lookup z).weaken.subst σ.lift
      rw [hΓ z y' hx hy', Ty.weaken_subst_lift]

mutual

theorem CoTy.psubst {Γ1 : Ctx s1} {Γ2 : Ctx s2} {Φ : CoEnv s1 n}
    {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2}
    (hvar : VarOnly ok σ)
    (hΓ : ∀ x y, ok x = true → σ.var x = .var y → Γ2.lookup y = (Γ1.lookup x).subst σ)
    (hb : ∀ x y, ok x = true → Γ1.bare x = true → σ.var x = .var y → Γ2.bare y = true)
    {o} {c : Co s1 n} {S T : Ty s1}
    (hok : c.okRoots ok = true) :
    CoTy Γ1 Φ o c S T →
    CoTy Γ2 (Φ.psubst σ) (o.map (·.subst σ)) (c.psubst σ) (S.subst σ) (T.subst σ)
  | .id => .id
  | .top => .top
  | .bot => .bot
  | .seq h1 h2 => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      exact .seq (h1.psubst hvar hΓ hb hok.1) (h2.psubst hvar hΓ hb hok.2)
  | .unfold => by rw [Ty.substPath_subst]; exact .unfold
  | .unfoldFree => by simp only [Co.psubst, Ty.subst, Ty.weaken_subst_lift]; exact .unfoldFree
  | .fold => by rw [Ty.substPath_subst]; exact .fold
  | .andL h1 => .andL (h1.psubst hvar hΓ hb hok)
  | .andR h1 => .andR (h1.psubst hvar hΓ hb hok)
  | .pair h1 h2 => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      exact .pair (h1.psubst hvar hΓ hb hok.1) (h2.psubst hvar hΓ hb hok.2)
  | .inl h1 => .inl (h1.psubst hvar hΓ hb hok)
  | .inr h1 => .inr (h1.psubst hvar hΓ hb hok)
  | .case h1 h2 => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      exact .case (h1.psubst hvar hΓ hb hok.1) (h2.psubst hvar hΓ hb hok.2)
  | .distL => .distL
  | .fld (a := a) h1 => by
      simp only [Co.okRoots] at hok
      have h1' := h1.psubst hvar hΓ hb hok
      have hm : (o.map (·.sel a)).map (·.subst σ) = (o.map (·.subst σ)).map (·.sel a) := by
        cases o <;> rfl
      rw [hm] at h1'
      exact .fld h1'
  | .typ h1 h2 => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      exact .typ (h1.psubst hvar hΓ hb hok.1) (h2.psubst hvar hΓ hb hok.2)
  | .all h1 h2 => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      have h2' := h2.psubst hvar.lift (Ctx.cons_psubst hvar hΓ _ false)
        (fun x y hx1 hx2 hxy => by
          cases x with
          | here => cases hx2
          | there z =>
              obtain ⟨y', hy'⟩ := hvar z hx1
              have h' : (σ.var z).weaken = .var y := hxy
              rw [hy'] at h'; cases h'
              exact hb z y' hx1 hx2 hy') hok.2
      rw [CoEnv.weaken_psubst] at h2'
      exact .all (h1.psubst hvar hΓ hb hok.1) h2'
  | .mu hokb h1 => by
      simp only [Co.okRoots] at hok
      have h1' := h1.psubst hvar.lift (Ctx.cons_psubst hvar hΓ .top false)
        (fun x y hx1 hx2 hxy => by
          cases x with
          | here => cases hx2
          | there z =>
              obtain ⟨y', hy'⟩ := hvar z hx1
              have h' : (σ.var z).weaken = .var y := hxy
              rw [hy'] at h'; cases h'
              exact hb z y' hx1 hx2 hy') hok
      rw [CoEnv.weaken_psubst] at h1'
      refine .mu (Co.okRoots_psubst hvar.lift (fun x y hx1 hx2 hxy => ?_) _ hok hokb) h1'
      cases x with
      | here => cases hx2
      | there z =>
          obtain ⟨y', hy'⟩ := hvar z hx1
          have h' : (σ.var z).weaken = .var y := hxy
          rw [hy'] at h'; cases h'; rfl
  | .up hP => by
      have hP' := hP.psubst hvar hΓ hb hok
      simp only [Co.psubst, Ty.subst, ← PathCo.path_psubst hvar _ hok]; exact .up hP'
  | .down hP => by
      have hP' := hP.psubst hvar hΓ hb hok
      simp only [Co.psubst, Ty.subst, ← PathCo.path_psubst hvar _ hok]; exact .down hP'
  | .boxDown hP hc => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      have hP' := hP.psubst hvar hΓ hb hok.1
      simp only [Co.psubst, Ty.subst, ← PathCo.path_psubst hvar _ hok.1]
      exact .boxDown hP' (hc.psubst hvar hΓ hb hok.2)
  | .convSelF hP => by
      have hP' := hP.psubst hvar hΓ hb hok
      simp only [Co.psubst, Ty.subst, Path.ext_subst_eq, ← PathCo.path_psubst hvar _ hok]; exact .convSelF hP'
  | .convSelB hP => by
      have hP' := hP.psubst hvar hΓ hb hok
      simp only [Co.psubst, Ty.subst, Path.ext_subst_eq, ← PathCo.path_psubst hvar _ hok]; exact .convSelB hP'
  | .convSnglF hP => by
      have hP' := hP.psubst hvar hΓ hb hok
      simp only [Co.psubst, Ty.subst, Path.ext_subst_eq, ← PathCo.path_psubst hvar _ hok]; exact .convSnglF hP'
  | .convSnglB hP => by
      have hP' := hP.psubst hvar hΓ hb hok
      simp only [Co.psubst, Ty.subst, Path.ext_subst_eq, ← PathCo.path_psubst hvar _ hok]; exact .convSnglB hP'
  | .cvar heq hor => by
      rcases hor with rfl | rfl
      · exact .cvar (by simp only [CoEnv.psubst, heq, Option.map]) (.inl rfl)
      · exact .cvar (by simp only [CoEnv.psubst, heq]) (.inr rfl)
  | .fix hs h1 hor => by
      simp only [Co.okRoots] at hok
      have h1' := h1.psubst hvar hΓ hb hok
      rw [CoEnv.cons_psubst] at h1'
      refine .fix (ProdSpine_psubst hvar hb _ hok hs) h1' ?_
      rcases hor with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl

theorem PathCoTy.psubst {Γ1 : Ctx s1} {Γ2 : Ctx s2} {Φ : CoEnv s1 n}
    {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2}
    (hvar : VarOnly ok σ)
    (hΓ : ∀ x y, ok x = true → σ.var x = .var y → Γ2.lookup y = (Γ1.lookup x).subst σ)
    (hb : ∀ x y, ok x = true → Γ1.bare x = true → σ.var x = .var y → Γ2.bare y = true)
    {P : PathCo s1 n} {T : Ty s1}
    (hok : P.okRoots ok = true) :
    PathCoTy Γ1 Φ P T → PathCoTy Γ2 (Φ.psubst σ) (P.psubst σ) (T.subst σ)
  | .var => by
      obtain ⟨y, hy⟩ := hvar _ hok
      simp only [PathCo.psubst, hy, PathCo.ofPath]
      rw [← hΓ _ y hok hy]; exact .var
  | .sel (P := P) hP => .sel (hP.psubst hvar hΓ hb (show P.okRoots ok = true from hok))
  | .fldI (Q := Q) hQ heq =>
      .fldI (hQ.psubst hvar hΓ hb (show Q.okRoots ok = true from hok))
        (by rw [PathCo.path_psubst hvar Q (show Q.okRoots ok = true from hok), heq]; rfl)
  | .sngl hP hQ => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hok
      have hP' := hP.psubst hvar hΓ hb hok.1
      simp only [Ty.subst, ← PathCo.path_psubst hvar _ hok.2] at hP'
      exact .sngl hP' (hQ.psubst hvar hΓ hb hok.2)
  | .selS (P := P) (Q := Q) hP hQ heq => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hok
      have hQ' := hQ.psubst hvar hΓ hb hok.2
      have hΦ : CoEnv.empty.psubst σ = CoEnv.empty := funext (fun i => Fin.elim0 i)
      rw [hΦ] at hQ'
      exact .selS (hP.psubst hvar hΓ hb hok.1) hQ'
        (by rw [PathCo.path_psubst hvar Q hok.2, heq]; rfl)
  | .both hP hQ heq => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hok
      exact .both (hP.psubst hvar hΓ hb hok.1) (hQ.psubst hvar hΓ hb hok.2)
        (by rw [PathCo.path_psubst hvar _ hok.1, PathCo.path_psubst hvar _ hok.2, heq])
  | .cast hP hc => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hok
      have hc' := hc.psubst hvar hΓ hb hok.2
      simp only [Option.map, ← PathCo.path_psubst hvar _ hok.1] at hc'
      exact .cast (hP.psubst hvar hΓ hb hok.1) hc'

end

theorem CoTy.psubst_one {Γ : Ctx s} {p : Path s} {c : Co (s,x) 0} {S T : Ty (s,x)}
    (hok : c.okRoots blockHere = true)
    (h : CoTy (Γ.cons .top false) CoEnv.empty.weaken none c S T) :
    CoTy Γ CoEnv.empty none (c.psubst (PathSubst.one p)) (S.substPath p) (T.substPath p) := by
  have h' := h.psubst (Γ2 := Γ) (ok := blockHere) (σ := PathSubst.one p) (VarOnly.one p)
    (fun x y hx hxy => by
      cases x with
      | here => cases hx
      | there _ => cases hxy; exact (Ty.weaken_substPath (Γ.lookup y) p).symm)
    (fun x y hx hbx hxy => by
      cases x with
      | here => cases hx
      | there _ => cases hxy; exact hbx)
    hok
  have hΦ : CoEnv.empty.weaken.psubst (PathSubst.one p) = CoEnv.empty := funext (fun i => Fin.elim0 i)
  rw [hΦ] at h'
  exact h'

/-! ## 6. Elaborating ALL 8 constructors of `PDot.Source.Repl` -/

mutual

theorem Repl.elab {Γ : Ctx s} {Φ : CoEnv s n} {P : PathCo s n} {q : Path s}
    {ok : BVar s .var → Bool} (hok : P.okRoots ok = true)
    (hP : PathCoTy Γ Φ P (.sngl q)) {T1 T2 : Ty s} :
    Repl P.path q T1 T2 →
    (∃ c, CoTy Γ Φ none c T1 T2 ∧ c.okRoots ok = true) ∧
    (∃ c, CoTy Γ Φ none c T2 T1 ∧ c.okRoots ok = true)
  | .rrcd rd => ReplDec.elab hok hP rd
  | .rand1 r => by
      obtain ⟨⟨c1, h1, o1⟩, ⟨c2, h2, o2⟩⟩ := Repl.elab hok hP r
      exact ⟨⟨.pair (.andL c1) (.andR .id), .pair (.andL h1) (.andR .id), by simp [Co.okRoots, o1]⟩,
             ⟨.pair (.andL c2) (.andR .id), .pair (.andL h2) (.andR .id), by simp [Co.okRoots, o2]⟩⟩
  | .rand2 r => by
      obtain ⟨⟨c1, h1, o1⟩, ⟨c2, h2, o2⟩⟩ := Repl.elab hok hP r
      exact ⟨⟨.pair (.andL .id) (.andR c1), .pair (.andL .id) (.andR h1), by simp [Co.okRoots, o1]⟩,
             ⟨.pair (.andL .id) (.andR c2), .pair (.andL .id) (.andR h2), by simp [Co.okRoots, o2]⟩⟩
  | .ror1 r => by
      obtain ⟨⟨c1, h1, o1⟩, ⟨c2, h2, o2⟩⟩ := Repl.elab hok hP r
      exact ⟨⟨.case (.inl c1) (.inr .id), .case (.inl h1) (.inr .id), by simp [Co.okRoots, o1]⟩,
             ⟨.case (.inl c2) (.inr .id), .case (.inl h2) (.inr .id), by simp [Co.okRoots, o2]⟩⟩
  | .ror2 r => by
      obtain ⟨⟨c1, h1, o1⟩, ⟨c2, h2, o2⟩⟩ := Repl.elab hok hP r
      exact ⟨⟨.case (.inl .id) (.inr c1), .case (.inl .id) (.inr h1), by simp [Co.okRoots, o1]⟩,
             ⟨.case (.inl .id) (.inr c2), .case (.inl .id) (.inr h2), by simp [Co.okRoots, o2]⟩⟩
  | .rpath => ⟨⟨_, .convSelF hP, hok⟩, ⟨_, .convSelB hP, hok⟩⟩
  | .rbnd r => by
      have hPw : PathCoTy (Γ.cons .top false) Φ.weaken P.weaken (.sngl q.weaken) :=
        hP.rename (Γ2 := Γ.cons .top false) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx)
      have hokw : P.weaken.okRoots (blockHereAnd ok) = true :=
        PathCo.okRoots_rename (fun _ hx => hx) P hok
      have hpath : P.weaken.path = P.path.weaken := PathCo.path_rename P Rename.succ
      rw [← hpath] at r
      obtain ⟨⟨c1, h1, o1⟩, ⟨c2, h2, o2⟩⟩ := Repl.elab hokw hPw r
      have hb1 : c1.okRoots blockHere = true :=
        Co.okRoots_mono (fun x hx => by cases x with | here => cases hx | there _ => rfl) c1 o1
      have hb2 : c2.okRoots blockHere = true :=
        Co.okRoots_mono (fun x hx => by cases x with | here => cases hx | there _ => rfl) c2 o2
      have hl1 : c1.okRoots (liftAllow ok) = true :=
        Co.okRoots_mono (fun x hx => by cases x with | here => cases hx | there _ => exact hx) c1 o1
      have hl2 : c2.okRoots (liftAllow ok) = true :=
        Co.okRoots_mono (fun x hx => by cases x with | here => cases hx | there _ => exact hx) c2 o2
      exact ⟨⟨.mu c1, .mu hb1 h1, hl1⟩, ⟨.mu c2, .mu hb2 h2, hl2⟩⟩
  | .rall1 r => by
      obtain ⟨⟨c1, h1, o1⟩, ⟨c2, h2, o2⟩⟩ := Repl.elab hok hP r
      exact ⟨⟨.all c2 .id, .all h2 .id, by simp [Co.okRoots, o2]⟩,
             ⟨.all c1 .id, .all h1 .id, by simp [Co.okRoots, o1]⟩⟩
  | .rall2 (U := U) r => by
      have hPw : PathCoTy (Γ.cons U false) Φ.weaken P.weaken (.sngl q.weaken) :=
        hP.rename (Γ2 := Γ.cons U false) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx)
      have hokw : P.weaken.okRoots (liftAllow ok) = true :=
        PathCo.okRoots_rename (fun _ hx => hx) P hok
      have hpath : P.weaken.path = P.path.weaken := PathCo.path_rename P Rename.succ
      rw [← hpath] at r
      obtain ⟨⟨c1, h1, o1⟩, ⟨c2, h2, o2⟩⟩ := Repl.elab hokw hPw r
      exact ⟨⟨.all .id c1, .all .id h1, by simp [Co.okRoots, o1]⟩,
             ⟨.all .id c2, .all .id h2, by simp [Co.okRoots, o2]⟩⟩
  | .rsngl => ⟨⟨_, .convSnglF hP, hok⟩, ⟨_, .convSnglB hP, hok⟩⟩

theorem ReplDec.elab {Γ : Ctx s} {Φ : CoEnv s n} {P : PathCo s n} {q : Path s}
    {ok : BVar s .var → Bool} (hok : P.okRoots ok = true)
    (hP : PathCoTy Γ Φ P (.sngl q)) {D1 D2 : Dec s} :
    ReplDec P.path q D1 D2 →
    (∃ c, CoTy Γ Φ none c (.rcd D1) (.rcd D2) ∧ c.okRoots ok = true) ∧
    (∃ c, CoTy Γ Φ none c (.rcd D2) (.rcd D1) ∧ c.okRoots ok = true)
  | .rdtyp1 r => by
      obtain ⟨⟨c1, h1, o1⟩, ⟨c2, h2, o2⟩⟩ := Repl.elab hok hP r
      exact ⟨⟨.typ _ c2 .id, .typ h2 .id, by simp [Co.okRoots, o2]⟩,
             ⟨.typ _ c1 .id, .typ h1 .id, by simp [Co.okRoots, o1]⟩⟩
  | .rdtyp2 r => by
      obtain ⟨⟨c1, h1, o1⟩, ⟨c2, h2, o2⟩⟩ := Repl.elab hok hP r
      exact ⟨⟨.typ _ .id c1, .typ .id h1, by simp [Co.okRoots, o1]⟩,
             ⟨.typ _ .id c2, .typ .id h2, by simp [Co.okRoots, o2]⟩⟩
  | .rdtrm r => by
      obtain ⟨⟨c1, h1, o1⟩, ⟨c2, h2, o2⟩⟩ := Repl.elab hok hP r
      exact ⟨⟨.fld _ c1, .fld h1, o1⟩, ⟨.fld _ c2, .fld h2, o2⟩⟩

end

/-! ## 7. Evidence Substitution `ESub` (uniform path & alias substitution) -/

structure ESub (s1 s2 : Sig) where
  var : BVar s1 .var → PathCo s2 0

def ESub.paths (θ : ESub s1 s2) : PathSubst s1 s2 :=
  ⟨fun x => (θ.var x).path⟩

def ESub.lift (θ : ESub s1 s2) : ESub (s1,x) (s2,x) where
  var
    | .here => .var .here
    | .there y => (θ.var y).weaken

def ESub.one (Q : PathCo s 0) : ESub (s,x) s where
  var
    | .here => Q
    | .there y => .var y

theorem ESub.lift_paths (θ : ESub s1 s2) : θ.lift.paths = θ.paths.lift := by
  apply PathSubst.funext'; intro y
  cases y with
  | here => rfl
  | there z => exact PathCo.path_rename (θ.var z) Rename.succ

theorem ESub.one_paths (Q : PathCo s 0) : (ESub.one Q).paths = PathSubst.one Q.path := by
  apply PathSubst.funext'; intro y
  cases y <;> rfl

mutual

def Co.esubst : Co s1 n → ESub s1 s2 → Co s2 n
  | .id, _ => .id
  | .top, _ => .top
  | .bot, _ => .bot
  | .seq c d, θ => .seq (c.esubst θ) (d.esubst θ)
  | .unfold, _ => .unfold
  | .unfoldFree, _ => .unfoldFree
  | .fold, _ => .fold
  | .andL c, θ => .andL (c.esubst θ)
  | .andR c, θ => .andR (c.esubst θ)
  | .pair c d, θ => .pair (c.esubst θ) (d.esubst θ)
  | .inl c, θ => .inl (c.esubst θ)
  | .inr c, θ => .inr (c.esubst θ)
  | .case c d, θ => .case (c.esubst θ) (d.esubst θ)
  | .distL, _ => .distL
  | .fld a c, θ => .fld a (c.esubst θ)
  | .typ A c d, θ => .typ A (c.esubst θ) (d.esubst θ)
  | .all c d, θ => .all (c.esubst θ) (d.esubst θ.lift)
  | .mu c, θ => .mu (c.esubst θ.lift)
  | .up P A, θ => .up (P.esubst θ) A
  | .down P A, θ => .down (P.esubst θ) A
  | .boxDown P A c, θ => .boxDown (P.esubst θ) A (c.esubst θ)
  | .convSel dir P q bs A, θ => .convSel dir (P.esubst θ) (q.subst θ.paths) bs A
  | .convSngl dir P q bs, θ => .convSngl dir (P.esubst θ) (q.subst θ.paths) bs
  | .cvar i, _ => .cvar i
  | .fix c, θ => .fix (c.esubst θ)

def PathCo.esubst : PathCo s1 n → ESub s1 s2 → PathCo s2 n
  | .var x, θ => (θ.var x).crename Fin.elim0
  | .sel P a, θ => .sel (P.esubst θ) a
  | .fldI p a Q, θ => .fldI (p.subst θ.paths) a (Q.esubst θ)
  | .sngl P Q, θ => .sngl (P.esubst θ) (Q.esubst θ)
  | .selS P a Q, θ => .selS (P.esubst θ) a (Q.esubst θ)
  | .both P Q, θ => .both (P.esubst θ) (Q.esubst θ)
  | .cast P c, θ => .cast (P.esubst θ) (c.esubst θ)

end

theorem PathCo.path_esubst : ∀ (P : PathCo s1 n) (θ : ESub s1 s2),
    (P.esubst θ).path = P.path.subst θ.paths
  | .var x, θ => PathCo.path_crename (θ.var x) Fin.elim0
  | .sel P a, θ => by simp only [PathCo.esubst, PathCo.path, Path.subst, PathCo.path_esubst P θ]
  | .fldI _ _ _, _ => rfl
  | .sngl P _, θ => PathCo.path_esubst P θ
  | .selS P a _, θ => by simp only [PathCo.esubst, PathCo.path, Path.subst, PathCo.path_esubst P θ]
  | .both P _, θ => PathCo.path_esubst P θ
  | .cast P _, θ => PathCo.path_esubst P θ

mutual

theorem Co.okRoots_esubst : ∀ {s1 s2 n} {ok1 : BVar s1 .var → Bool} {ok2 : BVar s2 .var → Bool}
    {θ : ESub s1 s2}, (∀ x, ok1 x = true → (θ.var x).okRoots ok2 = true) →
    (c : Co s1 n) → c.okRoots ok1 = true → (c.esubst θ).okRoots ok2 = true
  | _, _, _, _, _, _, _, .id, _ | _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, _, _, .fold, _
  | _, _, _, _, _, _, _, .distL, _ | _, _, _, _, _, _, _, .cvar _, _ => rfl
  | _, _, _, _, _, _, hθ, .seq c d, h | _, _, _, _, _, _, hθ, .pair c d, h
  | _, _, _, _, _, _, hθ, .case c d, h | _, _, _, _, _, _, hθ, .typ _ c d, h => by
      simp only [Co.okRoots, Bool.and_eq_true] at h
      exact band_intro (Co.okRoots_esubst hθ c h.1) (Co.okRoots_esubst hθ d h.2)
  | _, _, _, _, _, _, hθ, .andL c, h | _, _, _, _, _, _, hθ, .andR c, h
  | _, _, _, _, _, _, hθ, .inl c, h | _, _, _, _, _, _, hθ, .inr c, h
  | _, _, _, _, _, _, hθ, .fld _ c, h | _, _, _, _, _, _, hθ, .fix c, h => Co.okRoots_esubst hθ c h
  | _, _, _, _, _, _, hθ, .all c d, h => by
      simp only [Co.okRoots, Bool.and_eq_true] at h
      exact band_intro (Co.okRoots_esubst hθ c h.1)
        (Co.okRoots_esubst (fun x hx => by
          cases x with
          | here => rfl
          | there y => exact PathCo.okRoots_rename (fun _ h => h) _ (hθ y hx)) d h.2)
  | _, _, _, _, _, _, hθ, .mu c, h =>
      Co.okRoots_esubst (fun x hx => by
        cases x with
        | here => rfl
        | there y => exact PathCo.okRoots_rename (fun _ h => h) _ (hθ y hx)) c h
  | _, _, _, _, _, _, hθ, .up P _, h | _, _, _, _, _, _, hθ, .down P _, h
  | _, _, _, _, _, _, hθ, .convSel _ P _ _ _, h | _, _, _, _, _, _, hθ, .convSngl _ P _ _, h =>
      PathCo.okRoots_esubst hθ P h
  | _, _, _, _, _, _, hθ, .boxDown P _ c, h => by
      simp only [Co.okRoots, Bool.and_eq_true] at h
      exact band_intro (PathCo.okRoots_esubst hθ P h.1) (Co.okRoots_esubst hθ c h.2)

theorem PathCo.okRoots_esubst : ∀ {s1 s2 n} {ok1 : BVar s1 .var → Bool} {ok2 : BVar s2 .var → Bool}
    {θ : ESub s1 s2}, (∀ x, ok1 x = true → (θ.var x).okRoots ok2 = true) →
    (P : PathCo s1 n) → P.okRoots ok1 = true → (P.esubst θ).okRoots ok2 = true
  | _, _, _, _, _, _, hθ, .var x, h => by rw [PathCo.esubst, PathCo.okRoots_crename]; exact hθ x h
  | _, _, _, _, _, _, hθ, .sel P _, h | _, _, _, _, _, _, hθ, .fldI _ _ P, h =>
      PathCo.okRoots_esubst hθ P h
  | _, _, _, _, _, _, hθ, .sngl P Q, h | _, _, _, _, _, _, hθ, .selS P _ Q, h | _, _, _, _, _, _, hθ, .both P Q, h => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at h
      exact band_intro (PathCo.okRoots_esubst hθ P h.1) (PathCo.okRoots_esubst hθ Q h.2)
  | _, _, _, _, _, _, hθ, .cast P c, h => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at h
      exact band_intro (PathCo.okRoots_esubst hθ P h.1) (Co.okRoots_esubst hθ c h.2)

end

mutual

theorem PureK_esubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {θ : ESub s1 s2}, (∀ x, b1 x = true → PurePath b2 (θ.var x) = true) →
    (c : Co s1 n) → PureK b1 c = true → PureK b2 (c.esubst θ) = true
  | _, _, _, _, _, _, _, .id, _ | _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, _, _, .fold, _ => rfl
  | _, _, _, _, _, _, hb, .seq c d, h | _, _, _, _, _, _, hb, .pair c d, h
  | _, _, _, _, _, _, hb, .case c d, h => by
      simp only [PureK, Bool.and_eq_true] at h
      exact band_intro (PureK_esubst hb c h.1) (PureK_esubst hb d h.2)
  | _, _, _, _, _, _, hb, .all c d, h => by
      simp only [PureK, Bool.and_eq_true] at h
      exact band_intro (PureK_esubst hb c h.1)
        (PureK_esubst (fun x hx => by
          cases x with | here => cases hx | there y => exact PurePath_rename (fun _ h => h) _ (hb y hx)) d h.2)
  | _, _, _, _, _, _, hb, .andL c, h | _, _, _, _, _, _, hb, .andR c, h
  | _, _, _, _, _, _, hb, .inl c, h | _, _, _, _, _, _, hb, .inr c, h | _, _, _, _, _, _, hb, .fld _ c, h =>
      PureK_esubst hb c h
  | _, _, _, _, _, _, hb, .mu c, h =>
      PureK_esubst (fun x hx => by
        cases x with | here => cases hx | there y => exact PurePath_rename (fun _ h => h) _ (hb y hx)) c h
  | _, _, _, _, _, _, hb, .up P _, h | _, _, _, _, _, _, hb, .down P _, h
  | _, _, _, _, _, _, hb, .convSel _ P _ _ _, h | _, _, _, _, _, _, hb, .convSngl _ P _ _, h =>
      PurePath_esubst hb P h
  | _, _, _, _, _, _, _, .distL, h | _, _, _, _, _, _, _, .typ _ _ _, h | _, _, _, _, _, _, _, .boxDown _ _ _, h
  | _, _, _, _, _, _, _, .cvar _, h | _, _, _, _, _, _, _, .fix _, h => by simp [PureK] at h

theorem PurePath_esubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {θ : ESub s1 s2}, (∀ x, b1 x = true → PurePath b2 (θ.var x) = true) →
    (P : PathCo s1 n) → PurePath b1 P = true → PurePath b2 (P.esubst θ) = true
  | _, _, _, _, _, _, hb, .var x, h => by rw [PathCo.esubst, PurePath_crename]; exact hb x h
  | _, _, _, _, _, _, hb, .sel P _, h | _, _, _, _, _, _, hb, .fldI _ _ P, h | _, _, _, _, _, _, hb, .selS P _ _, h =>
      PurePath_esubst hb P h
  | _, _, _, _, _, _, hb, .sngl P Q, h | _, _, _, _, _, _, hb, .both P Q, h => by
      simp only [PurePath, Bool.and_eq_true] at h
      exact band_intro (PurePath_esubst hb P h.1) (PurePath_esubst hb Q h.2)
  | _, _, _, _, _, _, hb, .cast P c, h => by
      simp only [PurePath, Bool.and_eq_true] at h
      exact band_intro (PurePath_esubst hb P h.1) (PureK_esubst hb c h.2)

end

mutual

theorem ProdSpine_esubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {θ : ESub s1 s2}, (∀ x, b1 x = true → PurePath b2 (θ.var x) = true) →
    (∀ x, ProdValidPath b2 (θ.var x) = true) →
    (c : Co s1 n) → ProdSpine b1 c = true → ProdSpine b2 (c.esubst θ) = true
  | _, _, _, _, _, _, _, _, .id, _ | _, _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, _, _, _, .fold, _ => rfl
  | _, _, _, _, _, _, hb, hv, .seq c d, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (ProdSpine_esubst hb hv c h.1) (ProdSpine_esubst hb hv d h.2)
  | _, _, _, _, _, _, hb, hv, .pair c d, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (ProdPair_esubst hb hv c h.1) (ProdPair_esubst hb hv d h.2)
  | _, _, _, _, _, _, hb, hv, .inl c, h | _, _, _, _, _, _, hb, hv, .inr c, h
  | _, _, _, _, _, _, hb, hv, .fld _ c, h => ProdPair_esubst hb hv c h
  | _, _, _, _, _, _, hb, hv, .all c d, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (ProdValid_esubst hb hv c h.1)
        (ProdValid_esubst
          (fun x hx => by cases x with | here => cases hx | there y => exact PurePath_rename (fun _ h => h) _ (hb y hx))
          (fun x => by cases x with | here => rfl | there y => exact ProdValidPath_rename (fun _ h => h) _ (hv y))
          d h.2)
  | _, _, _, _, _, _, hb, hv, .mu c, h =>
      ProdSpine_esubst
        (fun x hx => by cases x with | here => cases hx | there y => exact PurePath_rename (fun _ h => h) _ (hb y hx))
        (fun x => by cases x with | here => rfl | there y => exact ProdValidPath_rename (fun _ h => h) _ (hv y))
        c h
  | _, _, _, _, _, _, hb, _, .down P _, h | _, _, _, _, _, _, hb, _, .convSel _ P _ _ _, h
  | _, _, _, _, _, _, hb, _, .convSngl _ P _ _, h => PurePath_esubst hb P h
  | _, _, _, _, _, _, hb, hv, .boxDown P _ c, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (PurePath_esubst hb P h.1) (ProdPair_esubst hb hv c h.2)
  | _, _, _, _, _, _, hb, hv, .fix c, h => ProdSpine_esubst hb hv c h
  | _, _, _, _, _, _, _, _, .cvar _, h | _, _, _, _, _, _, _, _, .andL _, h | _, _, _, _, _, _, _, _, .andR _, h
  | _, _, _, _, _, _, _, _, .case _ _, h | _, _, _, _, _, _, _, _, .distL, h | _, _, _, _, _, _, _, _, .typ _ _ _, h
  | _, _, _, _, _, _, _, _, .up _ _, h => by
      simp [ProdSpine] at h

theorem ProdPair_esubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {θ : ESub s1 s2}, (∀ x, b1 x = true → PurePath b2 (θ.var x) = true) →
    (∀ x, ProdValidPath b2 (θ.var x) = true) →
    (c : Co s1 n) → ProdPair b1 c = true → ProdPair b2 (c.esubst θ) = true
  | _, _, _, _, _, _, _, _, .id, _ | _, _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, _, _, _, .fold, _
  | _, _, _, _, _, _, _, _, .cvar _, _ => rfl
  | _, _, _, _, _, _, hb, hv, .seq c d, h | _, _, _, _, _, _, hb, hv, .pair c d, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro (ProdPair_esubst hb hv c h.1) (ProdPair_esubst hb hv d h.2)
  | _, _, _, _, _, _, hb, hv, .inl c, h | _, _, _, _, _, _, hb, hv, .inr c, h
  | _, _, _, _, _, _, hb, hv, .fld _ c, h => ProdPair_esubst hb hv c h
  | _, _, _, _, _, _, hb, hv, .all c d, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro (ProdValid_esubst hb hv c h.1)
        (ProdValid_esubst
          (fun x hx => by cases x with | here => cases hx | there y => exact PurePath_rename (fun _ h => h) _ (hb y hx))
          (fun x => by cases x with | here => rfl | there y => exact ProdValidPath_rename (fun _ h => h) _ (hv y))
          d h.2)
  | _, _, _, _, _, _, hb, hv, .mu c, h =>
      ProdPair_esubst
        (fun x hx => by cases x with | here => cases hx | there y => exact PurePath_rename (fun _ h => h) _ (hb y hx))
        (fun x => by cases x with | here => rfl | there y => exact ProdValidPath_rename (fun _ h => h) _ (hv y))
        c h
  | _, _, _, _, _, _, hb, _, .down P _, h | _, _, _, _, _, _, hb, _, .convSel _ P _ _ _, h
  | _, _, _, _, _, _, hb, _, .convSngl _ P _ _, h => PurePath_esubst hb P h
  | _, _, _, _, _, _, hb, hv, .boxDown P _ c, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro (PurePath_esubst hb P h.1) (ProdPair_esubst hb hv c h.2)
  | _, _, _, _, _, _, hb, hv, .fix c, h => ProdSpine_esubst hb hv c h
  | _, _, _, _, _, _, _, _, .andL _, h | _, _, _, _, _, _, _, _, .andR _, h | _, _, _, _, _, _, _, _, .case _ _, h
  | _, _, _, _, _, _, _, _, .distL, h | _, _, _, _, _, _, _, _, .typ _ _ _, h | _, _, _, _, _, _, _, _, .up _ _, h => by simp [ProdPair] at h

theorem ProdValid_esubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {θ : ESub s1 s2}, (∀ x, b1 x = true → PurePath b2 (θ.var x) = true) →
    (∀ x, ProdValidPath b2 (θ.var x) = true) →
    (c : Co s1 n) → ProdValid b1 c = true → ProdValid b2 (c.esubst θ) = true
  | _, _, _, _, _, _, _, _, .id, _ | _, _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, _, _, _, .fold, _
  | _, _, _, _, _, _, _, _, .distL, _ | _, _, _, _, _, _, _, _, .cvar _, _ => rfl
  | _, _, _, _, _, _, hb, hv, .seq c d, h | _, _, _, _, _, _, hb, hv, .pair c d, h
  | _, _, _, _, _, _, hb, hv, .case c d, h | _, _, _, _, _, _, hb, hv, .typ _ c d, h => by
      simp only [ProdValid, Bool.and_eq_true] at h
      exact band_intro (ProdValid_esubst hb hv c h.1) (ProdValid_esubst hb hv d h.2)
  | _, _, _, _, _, _, hb, hv, .all c d, h => by
      simp only [ProdValid, Bool.and_eq_true] at h
      exact band_intro (ProdValid_esubst hb hv c h.1)
        (ProdValid_esubst
          (fun x hx => by cases x with | here => cases hx | there y => exact PurePath_rename (fun _ h => h) _ (hb y hx))
          (fun x => by cases x with | here => rfl | there y => exact ProdValidPath_rename (fun _ h => h) _ (hv y))
          d h.2)
  | _, _, _, _, _, _, hb, hv, .andL c, h | _, _, _, _, _, _, hb, hv, .andR c, h
  | _, _, _, _, _, _, hb, hv, .inl c, h | _, _, _, _, _, _, hb, hv, .inr c, h
  | _, _, _, _, _, _, hb, hv, .fld _ c, h => ProdValid_esubst hb hv c h
  | _, _, _, _, _, _, hb, hv, .mu c, h =>
      ProdValid_esubst
        (fun x hx => by cases x with | here => cases hx | there y => exact PurePath_rename (fun _ h => h) _ (hb y hx))
        (fun x => by cases x with | here => rfl | there y => exact ProdValidPath_rename (fun _ h => h) _ (hv y))
        c h
  | _, _, _, _, _, _, hb, hv, .up P _, h | _, _, _, _, _, _, hb, hv, .down P _, h
  | _, _, _, _, _, _, hb, hv, .convSel _ P _ _ _, h | _, _, _, _, _, _, hb, hv, .convSngl _ P _ _, h =>
      ProdValidPath_esubst hb hv P h
  | _, _, _, _, _, _, hb, hv, .boxDown P _ c, h => by
      simp only [ProdValid, Bool.and_eq_true] at h
      exact band_intro (ProdValidPath_esubst hb hv P h.1) (ProdValid_esubst hb hv c h.2)
  | _, _, _, _, _, _, hb, hv, .fix c, h => ProdSpine_esubst hb hv c h

theorem ProdValidPath_esubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {θ : ESub s1 s2}, (∀ x, b1 x = true → PurePath b2 (θ.var x) = true) →
    (∀ x, ProdValidPath b2 (θ.var x) = true) →
    (P : PathCo s1 n) → ProdValidPath b1 P = true → ProdValidPath b2 (P.esubst θ) = true
  | _, _, _, _, _, _, _, hv, .var x, _ => by rw [PathCo.esubst, ProdValidPath_crename]; exact hv x
  | _, _, _, _, _, _, hb, hv, .sel P _, h | _, _, _, _, _, _, hb, hv, .fldI _ _ P, h
  | _, _, _, _, _, _, hb, hv, .selS P _ _, h => ProdValidPath_esubst hb hv P h
  | _, _, _, _, _, _, hb, hv, .sngl P Q, h | _, _, _, _, _, _, hb, hv, .both P Q, h => by
      simp only [ProdValidPath, Bool.and_eq_true] at h
      exact band_intro (ProdValidPath_esubst hb hv P h.1) (ProdValidPath_esubst hb hv Q h.2)
  | _, _, _, _, _, _, hb, hv, .cast P c, h => by
      simp only [ProdValidPath, Bool.and_eq_true] at h
      exact band_intro (ProdValidPath_esubst hb hv P h.1) (ProdValid_esubst hb hv c h.2)

end

structure ESub.Ok (Γ1 : Ctx s1) (Γ2 : Ctx s2) (θ : ESub s1 s2) : Prop where
  typed : ∀ x, PathCoTy Γ2 CoEnv.empty (θ.var x) ((Γ1.lookup x).subst θ.paths)
  barePres : ∀ x, Γ1.bare x = true → PurePath Γ2.bare (θ.var x) = true

theorem ESub.Ok.lift {Γ1 : Ctx s1} {Γ2 : Ctx s2} {θ : ESub s1 s2}
    (hθ : ESub.Ok Γ1 Γ2 θ) (S : Ty s1) :
    ESub.Ok (Γ1.cons S false) (Γ2.cons (S.subst θ.paths) false) θ.lift where
  typed x := by
    rw [ESub.lift_paths]
    cases x with
    | here =>
        show PathCoTy _ _ (.var .here) (S.weaken.subst θ.paths.lift)
        rw [Ty.weaken_subst_lift]; exact .var
    | there y =>
        show PathCoTy _ _ (θ.var y).weaken ((Γ1.lookup y).weaken.subst θ.paths.lift)
        rw [Ty.weaken_subst_lift]
        have h := (hθ.typed y).rename (Γ2 := Γ2.cons (S.subst θ.paths) false) (ρ := Rename.succ)
          (fun _ => rfl) (fun _ hx => hx)
        have hΦ : CoEnv.empty.rename (Rename.succ (s := s2) (k := .var)) = CoEnv.empty :=
          funext (fun i => Fin.elim0 i)
        rw [hΦ] at h
        exact h
  barePres x hx := by
    cases x with
    | here => cases hx
    | there y => exact PurePath_rename (fun _ h => h) _ (hθ.barePres y hx)

theorem ESub.Ok.one {Γ : Ctx s} {Q : PathCo s 0} {S : Ty s}
    (hQ : PathCoTy Γ CoEnv.empty Q S) :
    ESub.Ok (Γ.cons S false) Γ (ESub.one Q) where
  typed x := by
    rw [ESub.one_paths]
    cases x with
    | here =>
        show PathCoTy Γ CoEnv.empty Q (S.weaken.substPath Q.path)
        rw [Ty.weaken_substPath]; exact hQ
    | there y =>
        show PathCoTy Γ CoEnv.empty (.var y) ((Γ.lookup y).weaken.substPath Q.path)
        rw [Ty.weaken_substPath]; exact .var
  barePres x hx := by
    cases x with
    | here => cases hx
    | there y => exact hx

mutual

theorem CoTy.esubst {Γ1 : Ctx s1} {Γ2 : Ctx s2} {Φ : CoEnv s1 n} {θ : ESub s1 s2}
    (hθ : ESub.Ok Γ1 Γ2 θ) {o} {c : Co s1 n} {S T : Ty s1} :
    CoTy Γ1 Φ o c S T →
    CoTy Γ2 (Φ.psubst θ.paths) (o.map (·.subst θ.paths)) (c.esubst θ) (S.subst θ.paths) (T.subst θ.paths)
  | .id => .id
  | .top => .top
  | .bot => .bot
  | .seq h1 h2 => .seq (h1.esubst hθ) (h2.esubst hθ)
  | .unfold => by rw [Ty.substPath_subst]; exact .unfold
  | .unfoldFree => by simp only [Co.esubst, Ty.subst, Ty.weaken_subst_lift]; exact .unfoldFree
  | .fold => by rw [Ty.substPath_subst]; exact .fold
  | .andL h1 => .andL (h1.esubst hθ)
  | .andR h1 => .andR (h1.esubst hθ)
  | .pair h1 h2 => .pair (h1.esubst hθ) (h2.esubst hθ)
  | .inl h1 => .inl (h1.esubst hθ)
  | .inr h1 => .inr (h1.esubst hθ)
  | .case h1 h2 => .case (h1.esubst hθ) (h2.esubst hθ)
  | .distL => .distL
  | .fld (a := a) h1 => by
      have h1' := h1.esubst hθ
      have hm : (o.map (·.sel a)).map (·.subst θ.paths) = (o.map (·.subst θ.paths)).map (·.sel a) := by
        cases o <;> rfl
      rw [hm] at h1'
      exact .fld h1'
  | .typ h1 h2 => .typ (h1.esubst hθ) (h2.esubst hθ)
  | .all h1 h2 => by
      have h2' := h2.esubst (hθ.lift _)
      rw [ESub.lift_paths, CoEnv.weaken_psubst] at h2'
      exact .all (h1.esubst hθ) h2'
  | .mu hok h1 => by
      have h1' := h1.esubst (hθ.lift .top)
      rw [ESub.lift_paths, CoEnv.weaken_psubst] at h1'
      refine .mu (Co.okRoots_esubst (fun x hx => ?_) _ hok) h1'
      cases x with
      | here => cases hx
      | there y => exact PathCo.okRoots_weaken_blockHere (θ.var y)
  | .up hP => by
      have hP' := hP.esubst hθ
      simp only [Co.esubst, Ty.subst, ← PathCo.path_esubst]; exact .up hP'
  | .down hP => by
      have hP' := hP.esubst hθ
      simp only [Co.esubst, Ty.subst, ← PathCo.path_esubst]; exact .down hP'
  | .boxDown hP hc => by
      have hP' := hP.esubst hθ
      simp only [Co.esubst, Ty.subst, ← PathCo.path_esubst]; exact .boxDown hP' (hc.esubst hθ)
  | .convSelF hP => by
      have hP' := hP.esubst hθ
      simp only [Co.esubst, Ty.subst, Path.ext_subst_eq, ← PathCo.path_esubst]; exact .convSelF hP'
  | .convSelB hP => by
      have hP' := hP.esubst hθ
      simp only [Co.esubst, Ty.subst, Path.ext_subst_eq, ← PathCo.path_esubst]; exact .convSelB hP'
  | .convSnglF hP => by
      have hP' := hP.esubst hθ
      simp only [Co.esubst, Ty.subst, Path.ext_subst_eq, ← PathCo.path_esubst]; exact .convSnglF hP'
  | .convSnglB hP => by
      have hP' := hP.esubst hθ
      simp only [Co.esubst, Ty.subst, Path.ext_subst_eq, ← PathCo.path_esubst]; exact .convSnglB hP'
  | .cvar heq hor => by
      rcases hor with rfl | rfl
      · exact .cvar (by simp only [CoEnv.psubst, heq, Option.map]) (.inl rfl)
      · exact .cvar (by simp only [CoEnv.psubst, heq]) (.inr rfl)
  | .fix hs h1 hor => by
      have h1' := h1.esubst hθ
      rw [CoEnv.cons_psubst] at h1'
      refine .fix (ProdSpine_esubst hθ.barePres (fun x => (hθ.typed x).prodValid) _ hs) h1' ?_
      rcases hor with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl

theorem PathCoTy.esubst {Γ1 : Ctx s1} {Γ2 : Ctx s2} {Φ : CoEnv s1 n} {θ : ESub s1 s2}
    (hθ : ESub.Ok Γ1 Γ2 θ) {P : PathCo s1 n} {T : Ty s1} :
    PathCoTy Γ1 Φ P T → PathCoTy Γ2 (Φ.psubst θ.paths) (P.esubst θ) (T.subst θ.paths)
  | .var => (hθ.typed _).crename (f := Fin.elim0) (fun i => Fin.elim0 i)
  | .sel hP => .sel (hP.esubst hθ)
  | .fldI hQ heq => .fldI (hQ.esubst hθ) (by rw [PathCo.path_esubst, heq]; rfl)
  | .sngl hP hQ => by
      have hP' := hP.esubst hθ
      simp only [Ty.subst, ← PathCo.path_esubst] at hP'
      exact .sngl hP' (hQ.esubst hθ)
  | .selS hP hQ heq => by
      have hQ' := hQ.esubst hθ
      have hΦ : CoEnv.empty.psubst θ.paths = CoEnv.empty := funext (fun i => Fin.elim0 i)
      rw [hΦ] at hQ'
      exact .selS (hP.esubst hθ) hQ' (by rw [PathCo.path_esubst, heq]; rfl)
  | .both hP hQ heq => .both (hP.esubst hθ) (hQ.esubst hθ) (by rw [PathCo.path_esubst, PathCo.path_esubst, heq])
  | .cast hP hc => by
      have hc' := hc.esubst hθ
      simp only [Option.map, ← PathCo.path_esubst] at hc'
      exact .cast (hP.esubst hθ) hc'

end

end CoPDotFix

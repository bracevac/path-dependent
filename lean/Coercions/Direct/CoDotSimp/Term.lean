import Coercions.Direct.CoDotSimp.Eval

/-!
# CoDotSimp Term: store-free terms, direct small-step soundness, and erasure to unmodified DOT

No store, no CEK machine, no `View`/`Ev`/`VTy`/`EvTy`:
- Values stay bound in enclosing `letVal`s (`let x = v in t`), read via a read-only `ValEnv`.
- Single term typing judgment `Typed Γ t T`.
- Direct small-step reduction `TmStep ρ t t'` (with coercion steps in elimination position).
- Full Type Soundness (`TmStep.preservation`, `TmStep.progress`).
- Constructive silent-step termination and simulation to unmodified erased DOT (`ErasedStep`).
-/

namespace CoDotSimp

open FCdot (Kind Sig BVar Rename Label)
open DotMNF (Ty Path)

/-! ## 1. Term syntax, renaming, and coerced substitution -/

mutual

inductive Tm : Sig → Type where
  | ref : BVar s .var → Co s 0 → Tm s
  | app : BVar s .var → Co s 0 → BVar s .var → Co s 0 → Tm s
  | proj : BVar s .var → Co s 0 → Label → Tm s
  | letVal : Value s → Tm (s,x) → Tm s
  | letTm : Tm s → Tm (s,x) → Tm s
  | cast : Tm s → Co s 0 → Tm s

inductive Value : Sig → Type where
  | obj : Defs (s,x) → Value s
  | lam : Ty s → Tm (s,x) → Value s

inductive Defs : Sig → Type where
  | typ : Label → Ty s → Defs s
  | trm : Label → Tm s → Defs s
  | and : Defs s → Defs s → Defs s

end

mutual

def Tm.rename : Tm s1 → Rename s1 s2 → Tm s2
  | .ref x c, ρ => .ref (ρ.var x) (c.rename ρ)
  | .app x c y d, ρ => .app (ρ.var x) (c.rename ρ) (ρ.var y) (d.rename ρ)
  | .proj x c a, ρ => .proj (ρ.var x) (c.rename ρ) a
  | .letVal v t, ρ => .letVal (v.rename ρ) (t.rename ρ.lift)
  | .letTm t1 t2, ρ => .letTm (t1.rename ρ) (t2.rename ρ.lift)
  | .cast t c, ρ => .cast (t.rename ρ) (c.rename ρ)

def Value.rename : Value s1 → Rename s1 s2 → Value s2
  | .obj d, ρ => .obj (d.rename ρ.lift)
  | .lam S t, ρ => .lam (S.rename ρ) (t.rename ρ.lift)

def Defs.rename : Defs s1 → Rename s1 s2 → Defs s2
  | .typ A T, ρ => .typ A (T.rename ρ)
  | .trm a t, ρ => .trm a (t.rename ρ)
  | .and d1 d2, ρ => .and (d1.rename ρ) (d2.rename ρ)

end

def Tm.weaken (t : Tm s) : Tm (s,x) := t.rename Rename.succ
def Value.weaken (v : Value s) : Value (s,x) := v.rename Rename.succ

mutual

def Tm.csubst : Tm s1 → CoSub s1 s2 → Tm s2
  | .ref x c, σ => .ref (σ.ρ.var x) (c.csubst σ)
  | .app x c y d, σ => .app (σ.ρ.var x) (c.csubst σ) (σ.ρ.var y) (d.csubst σ)
  | .proj x c a, σ => .proj (σ.ρ.var x) (c.csubst σ) a
  | .letVal v t, σ => .letVal (v.csubst σ) (t.csubst σ.lift)
  | .letTm t1 t2, σ => .letTm (t1.csubst σ) (t2.csubst σ.lift)
  | .cast t c, σ => .cast (t.csubst σ) (c.csubst σ)

def Value.csubst : Value s1 → CoSub s1 s2 → Value s2
  | .obj d, σ => .obj (d.csubst σ.lift)
  | .lam S t, σ => .lam (S.rename σ.ρ) (t.csubst σ.lift)

def Defs.csubst : Defs s1 → CoSub s1 s2 → Defs s2
  | .typ A T, σ => .typ A (T.rename σ.ρ)
  | .trm a t, σ => .trm a (t.csubst σ)
  | .and d1 d2, σ => .and (d1.csubst σ) (d2.csubst σ)

end

def Defs.lookupTrm : Defs s → Label → Option (Tm s)
  | .typ _ _, _ => none
  | .trm b t, a => if a = b then some t else none
  | .and d1 d2, a => (d2.lookupTrm a).or (d1.lookupTrm a)

theorem Defs.lookupTrm_rename : ∀ (ds : Defs s1) (ρ : Rename s1 s2) (a : Label),
    (ds.rename ρ).lookupTrm a = (ds.lookupTrm a).map (fun t => t.rename ρ)
  | .typ _ _, _, _ => rfl
  | .trm b _, ρ, a => by simp only [Defs.rename, Defs.lookupTrm]; split <;> rfl
  | .and d1 d2, ρ, a => by
      simp only [Defs.rename, Defs.lookupTrm, Defs.lookupTrm_rename d1 ρ a, Defs.lookupTrm_rename d2 ρ a]
      cases d2.lookupTrm a <;> rfl

/-! ## 2. Single term typing judgment `Typed` (+ `ValTy`, `DefsTy`) -/

mutual

inductive Typed : {s : Sig} → Ctx s → Tm s → Ty s → Prop where
  | ref : CoTy Γ CoEnv.empty (some x) c (.var x) T → Typed Γ (.ref x c) T
  | app : CoTy Γ CoEnv.empty (some x) c (.var x) (.all S U) →
      CoTy Γ CoEnv.empty (some y) d (.var y) S →
      Typed Γ (.app x c y d) (U.substVar y)
  | proj : CoTy Γ CoEnv.empty (some x) c (.var x) (.fld a T) →
      Typed Γ (.proj x c a) T
  | letVal : ValTy Γ v Tv →
      Typed (Γ.cons Tv true) t T.weaken →
      Typed Γ (.letVal v t) T
  | letTm : Typed Γ t1 S →
      Typed (Γ.cons S false) t2 T.weaken →
      Typed Γ (.letTm t1 t2) T
  | cast : Typed Γ t S →
      CoTy Γ CoEnv.empty none c (.ty S) T →
      Typed Γ (.cast t c) T

inductive ValTy : {s : Sig} → Ctx s → Value s → Ty s → Prop where
  | obj : DefsTy (Γ.cons (.mu T0) true) ds T0 → Record T0 →
      ValTy Γ (.obj ds) (.mu T0)
  | lam : Typed (Γ.cons S false) t U →
      ValTy Γ (.lam S t) (.all S U)

inductive DefsTy : {s : Sig} → Ctx s → Defs s → Ty s → Prop where
  | typ : DefsTy Γ (.typ A T) (.typ A T T)
  | trm : Typed Γ t T → DefsTy Γ (.trm a t) (.fld a T)
  | and : DefsTy Γ d1 T1 → DefsTy Γ d2 T2 →
      (∀ ℓ, ℓ ∈ labels T1 → ℓ ∉ labels T2) →
      DefsTy Γ (.and d1 d2) (.and T1 T2)

end

theorem ValTy.shape {Γ : Ctx s} {v : Value s} {T : Ty s} (hv : ValTy Γ v T) :
    (∃ T0, T = .mu T0 ∧ Record T0) ∨ (∃ S U, T = .all S U) := by
  cases hv with
  | obj _ hr => exact .inl ⟨_, rfl, hr⟩
  | lam _ => exact .inr ⟨_, _, rfl⟩

theorem DefsTy.lookupTrm_none : ∀ {s} {Γ : Ctx s} {ds : Defs s} {T : Ty s},
    DefsTy Γ ds T → ∀ {a : Label}, fieldMember T a = none → ds.lookupTrm a = none
  | _, _, _, _, .typ, _, _ => rfl
  | _, _, _, _, .trm _, a, h => by
      simp only [fieldMember] at h
      split at h
      · cases h
      · simp [Defs.lookupTrm, *]
  | _, _, _, _, .and h1 h2 _, a, h => by
      simp only [fieldMember] at h
      cases h2m : fieldMember _ a with
      | some _ => rw [h2m] at h; cases h
      | none =>
          rw [h2m] at h
          simp [Defs.lookupTrm, DefsTy.lookupTrm_none h2 h2m, DefsTy.lookupTrm_none h1 h]

theorem DefsTy.lookupTrm_ok : ∀ {s} {Γ : Ctx s} {ds : Defs s} {T : Ty s},
    DefsTy Γ ds T → ∀ {a : Label} {U : Ty s}, fieldMember T a = some U →
      ∃ t, ds.lookupTrm a = some t ∧ Typed Γ t U
  | _, _, _, _, .typ, _, _, h => by cases h
  | _, _, _, _, .trm ht, a, _, h => by
      simp only [fieldMember] at h
      split at h
      · cases h; exact ⟨_, by simp [Defs.lookupTrm, *], ht⟩
      · cases h
  | _, _, _, _, .and hd1 hd2 _, a, _, h => by
      simp only [fieldMember] at h
      cases h2 : fieldMember _ a with
      | some U2 =>
          rw [h2] at h; cases h
          obtain ⟨t, hl, ht⟩ := hd2.lookupTrm_ok h2
          exact ⟨t, by simp [Defs.lookupTrm, hl], ht⟩
      | none =>
          rw [h2] at h
          obtain ⟨t, hl, ht⟩ := hd1.lookupTrm_ok h
          have hnone := hd2.lookupTrm_none h2
          exact ⟨t, by simp [Defs.lookupTrm, hnone, hl], ht⟩

/-! ## 3. Renaming and coerced substitution for terms -/

theorem CoEnv.empty_rename {ρ : Rename s1 s2} :
    (CoEnv.empty (s := s1)).rename ρ = CoEnv.empty := by
  funext i; exact nomatch i

mutual

theorem Typed.rename : ∀ {s1 s2} {Γ1 : Ctx s1} {Γ2 : Ctx s2} {t : Tm s1} {T : Ty s1},
    Typed Γ1 t T → ∀ (ρ : Rename s1 s2),
    (∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ) →
    (∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true) →
    Typed Γ2 (t.rename ρ) (T.rename ρ)
  | _, _, _, _, _, _, .ref hc, ρ, hl, hb => by
      have h := hc.rename ρ hl hb
      rw [CoEnv.empty_rename] at h
      exact .ref h
  | _, _, _, _, _, _, .app hc hd, ρ, hl, hb => by
      have hc' := hc.rename ρ hl hb
      have hd' := hd.rename ρ hl hb
      rw [CoEnv.empty_rename] at hc' hd'
      rw [Ty.substVar_rename]
      exact .app hc' hd'
  | _, _, _, _, _, _, .proj hc, ρ, hl, hb => by
      have h := hc.rename ρ hl hb
      rw [CoEnv.empty_rename] at h
      exact .proj h
  | _, _, _, Γ2, _, _, .letVal hv ht, ρ, hl, hb => by
      refine .letVal (hv.rename ρ hl hb) ?_
      have ht' := ht.rename (Γ2 := Γ2.cons _ true) ρ.lift
        (fun x => by
          cases x with
          | here => exact (Ty.weaken_rename _ ρ).symm
          | there y =>
              show (Γ2.lookup (ρ.var y)).weaken = (Ty.weaken _).rename ρ.lift
              rw [hl y, Ty.weaken_rename])
        (fun x hx => by cases x with | here => exact hx | there y => exact hb y hx)
      rwa [Ty.weaken_rename] at ht'
  | _, _, _, Γ2, _, _, .letTm h1 h2, ρ, hl, hb => by
      refine .letTm (h1.rename ρ hl hb) ?_
      have h2' := h2.rename (Γ2 := Γ2.cons _ false) ρ.lift
        (fun x => by
          cases x with
          | here => exact (Ty.weaken_rename _ ρ).symm
          | there y =>
              show (Γ2.lookup (ρ.var y)).weaken = (Ty.weaken _).rename ρ.lift
              rw [hl y, Ty.weaken_rename])
        (fun x hx => by cases x with | here => exact hx | there y => exact hb y hx)
      rwa [Ty.weaken_rename] at h2'
  | _, _, _, _, _, _, .cast ht hc, ρ, hl, hb => by
      have hc' := hc.rename ρ hl hb
      rw [CoEnv.empty_rename] at hc'
      exact .cast (ht.rename ρ hl hb) hc'

theorem ValTy.rename : ∀ {s1 s2} {Γ1 : Ctx s1} {Γ2 : Ctx s2} {v : Value s1} {T : Ty s1},
    ValTy Γ1 v T → ∀ (ρ : Rename s1 s2),
    (∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ) →
    (∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true) →
    ValTy Γ2 (v.rename ρ) (T.rename ρ)
  | _, _, _, Γ2, _, _, .obj (T0 := T0) hd hr, ρ, hl, hb => by
      refine .obj ?_ (hr.rename ρ.lift)
      exact hd.rename (Γ2 := Γ2.cons (T0.rename ρ.lift).mu true) ρ.lift
        (fun x => by
          cases x with
          | here => exact (Ty.weaken_rename (Ty.mu T0) ρ).symm
          | there y =>
              show (Γ2.lookup (ρ.var y)).weaken = (Ty.weaken _).rename ρ.lift
              rw [hl y, Ty.weaken_rename])
        (fun x hx => by cases x with | here => exact hx | there y => exact hb y hx)
  | _, _, _, Γ2, _, _, .lam ht, ρ, hl, hb => by
      refine .lam (ht.rename (Γ2 := Γ2.cons _ false) ρ.lift ?_
        (fun x hx => by cases x with | here => exact hx | there y => exact hb y hx))
      intro x; cases x with
      | here => exact (Ty.weaken_rename _ ρ).symm
      | there y =>
          show (Γ2.lookup (ρ.var y)).weaken = (Ty.weaken _).rename ρ.lift
          rw [hl y, Ty.weaken_rename]

theorem DefsTy.rename : ∀ {s1 s2} {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ds : Defs s1} {T : Ty s1},
    DefsTy Γ1 ds T → ∀ (ρ : Rename s1 s2),
    (∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ) →
    (∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true) →
    DefsTy Γ2 (ds.rename ρ) (T.rename ρ)
  | _, _, _, _, _, _, .typ, _, _, _ => .typ
  | _, _, _, _, _, _, .trm ht, ρ, hl, hb => .trm (ht.rename ρ hl hb)
  | _, _, _, _, _, _, .and h1 h2 hdisj, ρ, hl, hb =>
      .and (h1.rename ρ hl hb) (h2.rename ρ hl hb)
        (fun ℓ hℓ1 hℓ2 => hdisj ℓ (by rwa [labels_rename] at hℓ1) (by rwa [labels_rename] at hℓ2))

end

theorem ValTy.weaken {Γ : Ctx s} {v : Value s} {T S : Ty s} {isBare : Bool}
    (hv : ValTy Γ v T) : ValTy (Γ.cons S isBare) v.weaken T.weaken :=
  hv.rename Rename.succ (fun _ => rfl) (fun _ hx => hx)

mutual

theorem Typed.csubst : ∀ {s1 s2} {Γ1 : Ctx s1} {Γ2 : Ctx s2} {t : Tm s1} {T : Ty s1},
    Typed Γ1 t T → ∀ {σ : CoSub s1 s2}, σ.Ok Γ1 Γ2 →
    Typed Γ2 (t.csubst σ) (T.rename σ.ρ)
  | _, _, _, _, _, _, .ref hc, _, hok => by
      have h := hc.csubst hok
      rw [CoEnv.empty_rename] at h
      exact .ref h
  | _, _, _, _, _, _, .app hc hd, _, hok => by
      have hc' := hc.csubst hok
      have hd' := hd.csubst hok
      rw [CoEnv.empty_rename] at hc' hd'
      rw [Ty.substVar_rename]
      exact .app hc' hd'
  | _, _, _, _, _, _, .proj hc, _, hok => by
      have h := hc.csubst hok
      rw [CoEnv.empty_rename] at h
      exact .proj h
  | _, _, _, _, _, _, .letVal hv ht, σ, hok => by
      refine .letVal (hv.csubst hok) ?_
      have ht' := ht.csubst (hok.lift _ true)
      simp only [CoSub.lift] at ht'
      rwa [Ty.weaken_rename] at ht'
  | _, _, _, _, _, _, .letTm h1 h2, σ, hok => by
      refine .letTm (h1.csubst hok) ?_
      have h2' := h2.csubst (hok.lift _ false)
      simp only [CoSub.lift] at h2'
      rwa [Ty.weaken_rename] at h2'
  | _, _, _, _, _, _, .cast ht hc, _, hok => by
      have hc' := hc.csubst hok
      rw [CoEnv.empty_rename] at hc'
      exact .cast (ht.csubst hok) hc'

theorem ValTy.csubst : ∀ {s1 s2} {Γ1 : Ctx s1} {Γ2 : Ctx s2} {v : Value s1} {T : Ty s1},
    ValTy Γ1 v T → ∀ {σ : CoSub s1 s2}, σ.Ok Γ1 Γ2 →
    ValTy Γ2 (v.csubst σ) (T.rename σ.ρ)
  | _, _, _, _, _, _, .obj hd hr, σ, hok =>
      .obj (hd.csubst (hok.lift (.mu _) true)) (hr.rename σ.ρ.lift)
  | _, _, _, _, _, _, .lam ht, _, hok =>
      .lam (ht.csubst (hok.lift _ false))

theorem DefsTy.csubst : ∀ {s1 s2} {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ds : Defs s1} {T : Ty s1},
    DefsTy Γ1 ds T → ∀ {σ : CoSub s1 s2}, σ.Ok Γ1 Γ2 →
    DefsTy Γ2 (ds.csubst σ) (T.rename σ.ρ)
  | _, _, _, _, _, _, .typ, _, _ => .typ
  | _, _, _, _, _, _, .trm ht, _, hok => .trm (ht.csubst hok)
  | _, _, _, _, _, _, .and h1 h2 hdisj, σ, hok =>
      .and (h1.csubst hok) (h2.csubst hok)
        (fun ℓ hℓ1 hℓ2 => hdisj ℓ (by rwa [labels_rename] at hℓ1) (by rwa [labels_rename] at hℓ2))

end

/-! ## 4. Store-free value environment, Answers, and direct small-step `TmStep` -/

abbrev ValEnv (s : Sig) := BVar s .var → Option (Value s)

def ValEnv.empty : ValEnv [] := fun x => nomatch x

def ValEnv.cons (ρ : ValEnv s) (v : Value s) : ValEnv (s,x)
  | .here => some v.weaken
  | .there y => (ρ y).map Value.weaken

def ValEnvTy (ρ : ValEnv s) (Γ : Ctx s) : Prop :=
  Γ.WF ∧ ∀ x, ∃ v, ρ x = some v ∧ ValTy Γ v (Γ.lookup x)

theorem ValEnvTy.empty : ValEnvTy ValEnv.empty Ctx.nil :=
  ⟨(fun x => nomatch x), (fun x => nomatch x)⟩

theorem ValEnvTy.cons {ρ : ValEnv s} {Γ : Ctx s} (hρ : ValEnvTy ρ Γ)
    {v : Value s} {Tv : Ty s} (hv : ValTy Γ v Tv) :
    ValEnvTy (ρ.cons v) (Γ.cons Tv true) := by
  constructor
  · intro x; cases x with
    | here =>
        refine ⟨rfl, ?_⟩
        rcases hv.shape with ⟨T0, rfl, hr⟩ | ⟨S, U, rfl⟩
        · exact .inl ⟨T0.rename Rename.succ.lift, rfl, hr.rename Rename.succ.lift⟩
        · exact .inr ⟨S.weaken, U.rename Rename.succ.lift, rfl⟩
    | there y =>
        obtain ⟨hb, ⟨T0, hl, hr⟩ | ⟨S, U, hl⟩⟩ := hρ.1 y
        · exact ⟨hb, .inl ⟨T0.rename Rename.succ.lift, by simp [Ctx.cons, hl, Ty.weaken, Ty.rename],
            hr.rename Rename.succ.lift⟩⟩
        · exact ⟨hb, .inr ⟨S.weaken, U.rename Rename.succ.lift, by simp [Ctx.cons, hl, Ty.weaken, Ty.rename]⟩⟩
  · intro x; cases x with
    | here => exact ⟨v.weaken, rfl, hv.weaken⟩
    | there y =>
        obtain ⟨vy, hvy, hty⟩ := hρ.2 y
        exact ⟨vy.weaken, by simp [ValEnv.cons, hvy], hty.weaken⟩

/-- Final answers: coerced references under enclosing bare-value `letVal`s. -/
inductive Answer : Tm s → Prop where
  | ref : Answer (.ref x c)
  | letVal : Answer t → Answer (.letVal v t)

/-- Direct small-step term reduction `TmStep ρ t t'` (no store, no CEK machine!). -/
inductive TmStep : {s : Sig} → ValEnv s → Tm s → Tm s → Prop where
  | letValCtx : TmStep (ρ.cons v) t t' → TmStep ρ (.letVal v t) (.letVal v t')
  | letTmCtx : TmStep ρ t1 t1' → TmStep ρ (.letTm t1 t2) (.letTm t1' t2)
  | castCtx : TmStep ρ t t' → TmStep ρ (.cast t c) (.cast t' c)
  | letTmExtrude : TmStep ρ (.letTm (.letVal v t1) t2) (.letVal v (.letTm t1 (t2.rename Rename.succ.lift)))
  | letTmRef : TmStep ρ (.letTm (.ref x c) t2) (t2.csubst (CoSub.inst x c))
  | castExtrude : TmStep ρ (.cast (.letVal v t) c) (.letVal v (.cast t c.weaken))
  | castRef : TmStep ρ (.cast (.ref x c) d) (.ref x (c.append d))
  | appCo : Step c c' → TmStep ρ (.app x c y d) (.app x c' y d)
  | appAll : NF c →
      TmStep ρ (.app x (.snoc c (.all d1 d2)) y d)
        (.cast (.app x c y (d.append d1)) (d2.csubst (CoSub.inst y d)))
  | appBeta : ρ x = some (.lam S t) →
      TmStep ρ (.app x (.var x) y d) (t.csubst (CoSub.inst y d))
  | projCo : Step c c' → TmStep ρ (.proj x c a) (.proj x c' a)
  | projFld : NF c →
      TmStep ρ (.proj x (.snoc c (.fld a d)) a) (.cast (.proj x c a) d)
  | projObj : Base c → ρ x = some (.obj ds) → ds.lookupTrm a = some t →
      TmStep ρ (.proj x c a) (t.csubst (CoSub.inst x (.var x)))

/-! ## 5. Type Soundness: Preservation and Progress -/

theorem TmStep.preservation {ρ : ValEnv s} {Γ : Ctx s} {t t' : Tm s} {T : Ty s}
    (hρ : ValEnvTy ρ Γ) (ht : Typed Γ t T) (st : TmStep ρ t t') :
    Typed Γ t' T := by
  induction st with
  | letValCtx _ ih =>
      cases ht with
      | letVal hv hbody => exact .letVal hv (ih (hρ.cons hv) hbody)
  | letTmCtx _ ih =>
      cases ht with
      | letTm h1 h2 => exact .letTm (ih hρ h1) h2
  | castCtx _ ih =>
      cases ht with
      | cast h1 hc => exact .cast (ih hρ h1) hc
  | letTmExtrude =>
      cases ht with
      | letTm h1 h2 =>
          rename_i S0
          cases h1 with
          | letVal hv hbody =>
              rename_i Tv0
              refine .letVal hv (.letTm hbody ?_)
              have h2' := h2.rename (Γ2 := (Γ.cons Tv0 true).cons S0.weaken false) Rename.succ.lift
                (fun x => by
                  cases x with
                  | here => exact (Ty.weaken_rename S0 Rename.succ).symm
                  | there y => exact (Ty.weaken_rename (Γ.lookup y) Rename.succ).symm)
                (fun x hx => by cases x with | here => exact hx | there y => exact hx)
              rwa [Ty.weaken_rename] at h2'
  | letTmRef =>
      cases ht with
      | letTm h1 h2 =>
          cases h1 with
          | ref hc =>
              have h := h2.csubst (CoSub.Ok.inst hc)
              show Typed Γ _ _
              have h' : Typed Γ _ (T.weaken.substVar _) := h
              rwa [Ty.weaken_substVar] at h'
  | castExtrude =>
      cases ht with
      | cast h1 hc =>
          cases h1 with
          | letVal hv hbody =>
              rename_i Tv0
              have hc' := hc.weaken (S := Tv0) (isBare := true)
              rw [CoEnv.empty_weaken] at hc'
              exact .letVal hv (.cast hbody hc')
  | castRef =>
      cases ht with
      | cast h1 hd =>
          cases h1 with
          | ref hc => exact .ref (hc.append (hd.subj_mono (.inl rfl)))
  | appCo stc =>
      cases ht with
      | app hc hd => exact .app (stc.preservation hρ.1 hc) hd
  | appAll _ =>
      cases ht with
      | app hc hd =>
          cases hc with
          | all hc' hd1 hd2 =>
              have hd2' := hd2.csubst (CoSub.Ok.inst hd)
              rw [CoEnv.empty_weaken, CoEnv.empty_rename] at hd2'
              exact .cast (.app hc' (hd.append (hd1.subj_mono (.inl rfl)))) hd2'
  | appBeta hlook =>
      cases ht with
      | app hc hd =>
          rename_i S0 U0
          generalize hall0 : Ty.all S0 U0 = T0 at hc
          cases hc with
          | var =>
              obtain ⟨v, hvlook, hvty⟩ := hρ.2 _
              rw [hlook] at hvlook; cases hvlook
              rw [← hall0] at hvty
              generalize hall : Ty.all S0 U0 = Tall at hvty
              cases hvty with
              | lam hbody =>
                  cases hall
                  exact hbody.csubst (CoSub.Ok.inst hd)
  | projCo stc =>
      cases ht with
      | proj hc => exact .proj (stc.preservation hρ.1 hc)
  | projFld _ =>
      cases ht with
      | proj hc =>
          cases hc with
          | fld hc' hd => exact .cast (.proj hc') hd
  | projObj hb hlook htrm =>
      cases ht with
      | proj hc =>
          obtain ⟨T0, U, hlu, hrec, hfm, rfl⟩ := hb.of_fld hρ.1 hc
          obtain ⟨v, hvlook, hvty⟩ := hρ.2 _
          rw [hlook] at hvlook; cases hvlook
          rw [hlu] at hvty
          generalize hmu : Ty.mu T0 = Tmu at hvty
          cases hvty with
          | obj hds _ =>
              cases hmu
              obtain ⟨t0, htrm0, ht0⟩ := hds.lookupTrm_ok hfm
              rw [htrm] at htrm0; cases htrm0
              exact ht0.csubst (CoSub.Ok.instBare (hρ.1 _).1 hlu)

theorem TmStep.progress : ∀ {s} {ρ : ValEnv s} {Γ : Ctx s} {t : Tm s} {T : Ty s},
    ValEnvTy ρ Γ → Typed Γ t T → Answer t ∨ ∃ t', TmStep ρ t t'
  | _, _, _, _, _, _, .ref _ => .inl .ref
  | _, ρ, Γ, _, _, hρ, .app hc hd => by
      rcases Step.progress hρ.1 hc with hn | ⟨c', stc⟩
      · rcases hn.of_all hρ.1 hc with ⟨rfl, hlu⟩ | ⟨c', d1, d2, rfl, hn'⟩
        · obtain ⟨v, hvlook, hvty⟩ := hρ.2 _
          rw [hlu] at hvty
          generalize hall : Ty.all _ _ = Tall at hvty
          cases hvty with
          | lam _ => exact .inr ⟨_, .appBeta hvlook⟩
          | obj _ _ => cases hall
        · exact .inr ⟨_, .appAll hn'⟩
      · exact .inr ⟨_, .appCo stc⟩
  | _, ρ, Γ, _, _, hρ, .proj hc => by
      rcases Step.progress hρ.1 hc with hn | ⟨c', stc⟩
      · rcases hn.of_fld hc with hb | ⟨c', d, rfl, hn'⟩
        · obtain ⟨T0, U, hlu, _, hfm, _⟩ := hb.of_fld hρ.1 hc
          obtain ⟨v, hvlook, hvty⟩ := hρ.2 _
          rw [hlu] at hvty
          generalize hmu : Ty.mu T0 = Tmu at hvty
          cases hvty with
          | obj hds _ =>
              cases hmu
              obtain ⟨t0, htrm, _⟩ := hds.lookupTrm_ok hfm
              exact .inr ⟨_, .projObj hb hvlook htrm⟩
          | lam _ => cases hmu
        · exact .inr ⟨_, .projFld hn'⟩
      · exact .inr ⟨_, .projCo stc⟩
  | _, _, _, _, _, hρ, .letVal hv hbody => by
      rcases TmStep.progress (hρ.cons hv) hbody with ha | ⟨t', st⟩
      · exact .inl (.letVal ha)
      · exact .inr ⟨_, .letValCtx st⟩
  | _, _, _, _, _, hρ, .letTm h1 _ => by
      rcases TmStep.progress hρ h1 with ha | ⟨t1', st⟩
      · cases ha with
        | ref => exact .inr ⟨_, .letTmRef⟩
        | letVal _ => exact .inr ⟨_, .letTmExtrude⟩
      · exact .inr ⟨_, .letTmCtx st⟩
  | _, _, _, _, _, hρ, .cast h1 _ => by
      rcases TmStep.progress hρ h1 with ha | ⟨t', st⟩
      · cases ha with
        | ref => exact .inr ⟨_, .castRef⟩
        | letVal _ => exact .inr ⟨_, .castExtrude⟩
      · exact .inr ⟨_, .castCtx st⟩

/-! ## 6. Erasure to unmodified DOT & constructive silent-step termination -/

mutual

inductive ETm : Sig → Type where
  | var : BVar s .var → ETm s
  | app : BVar s .var → BVar s .var → ETm s
  | proj : BVar s .var → Label → ETm s
  | letVal : EVal s → ETm (s,x) → ETm s
  | letTm : ETm s → ETm (s,x) → ETm s

inductive EVal : Sig → Type where
  | obj : EDefs (s,x) → EVal s
  | lam : ETm (s,x) → EVal s

inductive EDefs : Sig → Type where
  | typ : Label → EDefs s
  | trm : Label → ETm s → EDefs s
  | and : EDefs s → EDefs s → EDefs s

end

mutual

def ETm.rename : ETm s1 → Rename s1 s2 → ETm s2
  | .var x, ρ => .var (ρ.var x)
  | .app x y, ρ => .app (ρ.var x) (ρ.var y)
  | .proj x a, ρ => .proj (ρ.var x) a
  | .letVal v t, ρ => .letVal (v.rename ρ) (t.rename ρ.lift)
  | .letTm t1 t2, ρ => .letTm (t1.rename ρ) (t2.rename ρ.lift)

def EVal.rename : EVal s1 → Rename s1 s2 → EVal s2
  | .obj d, ρ => .obj (d.rename ρ.lift)
  | .lam t, ρ => .lam (t.rename ρ.lift)

def EDefs.rename : EDefs s1 → Rename s1 s2 → EDefs s2
  | .typ A, _ => .typ A
  | .trm a t, ρ => .trm a (t.rename ρ)
  | .and d1 d2, ρ => .and (d1.rename ρ) (d2.rename ρ)

end

def EDefs.lookupTrm : EDefs s → Label → Option (ETm s)
  | .typ _, _ => none
  | .trm b t, a => if a = b then some t else none
  | .and d1 d2, a => (d2.lookupTrm a).or (d1.lookupTrm a)

mutual

def eraseTm : Tm s → ETm s
  | .ref x _ => .var x
  | .app x _ y _ => .app x y
  | .proj x _ a => .proj x a
  | .letVal v t => .letVal (eraseVal v) (eraseTm t)
  | .letTm t1 t2 => .letTm (eraseTm t1) (eraseTm t2)
  | .cast t _ => eraseTm t

def eraseVal : Value s → EVal s
  | .obj ds => .obj (eraseDefs ds)
  | .lam _ t => .lam (eraseTm t)

def eraseDefs : Defs s → EDefs s
  | .typ A _ => .typ A
  | .trm a t => .trm a (eraseTm t)
  | .and d1 d2 => .and (eraseDefs d1) (eraseDefs d2)

end

abbrev EValEnv (s : Sig) := BVar s .var → Option (EVal s)

def EValEnv.cons (ρ : EValEnv s) (v : EVal s) : EValEnv (s,x)
  | .here => some (v.rename Rename.succ)
  | .there y => (ρ y).map (fun v => v.rename Rename.succ)

def eraseEnv (ρ : ValEnv s) : EValEnv s := fun x => (ρ x).map eraseVal

inductive EAnswer : ETm s → Prop where
  | var : EAnswer (.var x)
  | letVal : EAnswer t → EAnswer (.letVal v t)

inductive EStep : {s : Sig} → EValEnv s → ETm s → ETm s → Prop where
  | letValCtx : EStep (ρ.cons v) t t' → EStep ρ (.letVal v t) (.letVal v t')
  | letTmCtx : EStep ρ t1 t1' → EStep ρ (.letTm t1 t2) (.letTm t1' t2)
  | letTmExtrude : EStep ρ (.letTm (.letVal v t1) t2) (.letVal v (.letTm t1 (t2.rename Rename.succ.lift)))
  | letTmVar : EStep ρ (.letTm (.var x) t2) (t2.rename (Rename.subst x))
  | appBeta : ρ x = some (.lam t) → EStep ρ (.app x y) (t.rename (Rename.subst y))
  | projObj : ρ x = some (.obj ds) → ds.lookupTrm a = some t →
      EStep ρ (.proj x a) (t.rename (Rename.subst x))

mutual

theorem eraseTm_rename : ∀ {s1 s2} (t : Tm s1) (ρ : Rename s1 s2),
    eraseTm (t.rename ρ) = (eraseTm t).rename ρ
  | _, _, .ref _ _, _ | _, _, .app _ _ _ _, _ | _, _, .proj _ _ _, _ => rfl
  | _, _, .letVal v t, ρ => by simp only [Tm.rename, eraseTm, ETm.rename, eraseVal_rename v ρ, eraseTm_rename t ρ.lift]
  | _, _, .letTm t1 t2, ρ => by simp only [Tm.rename, eraseTm, ETm.rename, eraseTm_rename t1 ρ, eraseTm_rename t2 ρ.lift]
  | _, _, .cast t _, ρ => eraseTm_rename t ρ

theorem eraseVal_rename : ∀ {s1 s2} (v : Value s1) (ρ : Rename s1 s2),
    eraseVal (v.rename ρ) = (eraseVal v).rename ρ
  | _, _, .obj ds, ρ => by simp only [Value.rename, eraseVal, EVal.rename, eraseDefs_rename ds ρ.lift]
  | _, _, .lam _ t, ρ => by simp only [Value.rename, eraseVal, EVal.rename, eraseTm_rename t ρ.lift]

theorem eraseDefs_rename : ∀ {s1 s2} (ds : Defs s1) (ρ : Rename s1 s2),
    eraseDefs (ds.rename ρ) = (eraseDefs ds).rename ρ
  | _, _, .typ _ _, _ => rfl
  | _, _, .trm _ t, ρ => by simp only [Defs.rename, eraseDefs, EDefs.rename, eraseTm_rename t ρ]
  | _, _, .and d1 d2, ρ => by
      simp only [Defs.rename, eraseDefs, EDefs.rename, eraseDefs_rename d1 ρ, eraseDefs_rename d2 ρ]

end

mutual

theorem eraseTm_csubst : ∀ {s1 s2} (t : Tm s1) (σ : CoSub s1 s2),
    eraseTm (t.csubst σ) = (eraseTm t).rename σ.ρ
  | _, _, .ref _ _, _ | _, _, .app _ _ _ _, _ | _, _, .proj _ _ _, _ => rfl
  | _, _, .letVal v t, σ => by
      simp only [Tm.csubst, eraseTm, ETm.rename, eraseVal_csubst v σ, eraseTm_csubst t σ.lift]; rfl
  | _, _, .letTm t1 t2, σ => by
      simp only [Tm.csubst, eraseTm, ETm.rename, eraseTm_csubst t1 σ, eraseTm_csubst t2 σ.lift]; rfl
  | _, _, .cast t _, σ => eraseTm_csubst t σ

theorem eraseVal_csubst : ∀ {s1 s2} (v : Value s1) (σ : CoSub s1 s2),
    eraseVal (v.csubst σ) = (eraseVal v).rename σ.ρ
  | _, _, .obj ds, σ => by simp only [Value.csubst, eraseVal, EVal.rename, eraseDefs_csubst ds σ.lift]; rfl
  | _, _, .lam _ t, σ => by simp only [Value.csubst, eraseVal, EVal.rename, eraseTm_csubst t σ.lift]; rfl

theorem eraseDefs_csubst : ∀ {s1 s2} (ds : Defs s1) (σ : CoSub s1 s2),
    eraseDefs (ds.csubst σ) = (eraseDefs ds).rename σ.ρ
  | _, _, .typ _ _, _ => rfl
  | _, _, .trm _ t, σ => by simp only [Defs.csubst, eraseDefs, EDefs.rename, eraseTm_csubst t σ]
  | _, _, .and d1 d2, σ => by
      simp only [Defs.csubst, eraseDefs, EDefs.rename, eraseDefs_csubst d1 σ, eraseDefs_csubst d2 σ]

end

theorem eraseDefs_lookupTrm : ∀ (ds : Defs s) (a : Label),
    (eraseDefs ds).lookupTrm a = (ds.lookupTrm a).map eraseTm
  | .typ _ _, _ => rfl
  | .trm b _, a => by simp only [eraseDefs, EDefs.lookupTrm, Defs.lookupTrm]; split <;> rfl
  | .and d1 d2, a => by
      simp only [eraseDefs, EDefs.lookupTrm, Defs.lookupTrm, eraseDefs_lookupTrm d1 a, eraseDefs_lookupTrm d2 a]
      cases d2.lookupTrm a <;> rfl

theorem eraseEnv_cons (ρ : ValEnv s) (v : Value s) :
    eraseEnv (ρ.cons v) = (eraseEnv ρ).cons (eraseVal v) := by
  funext x; cases x with
  | here => simp [eraseEnv, ValEnv.cons, EValEnv.cons, Value.weaken, eraseVal_rename]
  | there y =>
      simp only [eraseEnv, ValEnv.cons, EValEnv.cons]
      cases ρ y with
      | none => rfl
      | some vy => simp [Value.weaken, eraseVal_rename]

theorem Answer.erase {t : Tm s} (ha : Answer t) : EAnswer (eraseTm t) := by
  induction ha with
  | ref => exact .var
  | letVal _ ih => exact .letVal ih

/-- Every `TmStep` is either silent on erased terms or simulates 1 unmodified DOT `EStep`. -/
theorem TmStep.erase {ρ : ValEnv s} {t t' : Tm s} (st : TmStep ρ t t') :
    eraseTm t = eraseTm t' ∨ EStep (eraseEnv ρ) (eraseTm t) (eraseTm t') := by
  induction st with
  | letValCtx _ ih =>
      rcases ih with heq | est
      · exact .inl (by simp [eraseTm, heq])
      · rw [eraseEnv_cons] at est
        exact .inr (.letValCtx est)
  | letTmCtx _ ih =>
      rcases ih with heq | est
      · exact .inl (by simp [eraseTm, heq])
      · exact .inr (.letTmCtx est)
  | castCtx _ ih => exact ih
  | letTmExtrude =>
      exact .inr (by simp only [eraseTm, eraseTm_rename]; exact .letTmExtrude)
  | letTmRef =>
      exact .inr (by simp only [eraseTm, eraseTm_csubst, CoSub.inst]; exact .letTmVar)
  | castExtrude | castRef | appCo _ | appAll _ | projCo _ | projFld _ =>
      exact .inl rfl
  | appBeta hlook =>
      refine .inr ?_
      simp only [eraseTm, eraseTm_csubst, CoSub.inst]
      exact .appBeta (by simp [eraseEnv, hlook, eraseVal])
  | projObj _ hlook htrm =>
      rename_i ds _
      refine .inr ?_
      simp only [eraseTm, eraseTm_csubst, CoSub.inst]
      exact .projObj (ds := eraseDefs ds) (by simp [eraseEnv, hlook, eraseVal])
        (by rw [eraseDefs_lookupTrm, htrm]; rfl)

/-- Silent (coercion-only) term steps: every step with `eraseTm t = eraseTm t'`. -/
inductive SilentStep : {s : Sig} → Tm s → Tm s → Prop where
  | letValCtx : SilentStep t t' → SilentStep (.letVal v t) (.letVal v t')
  | letTmCtx : SilentStep t1 t1' → SilentStep (.letTm t1 t2) (.letTm t1' t2)
  | castCtx : SilentStep t t' → SilentStep (.cast t c) (.cast t' c)
  | castExtrude : SilentStep (.cast (.letVal v t) c) (.letVal v (.cast t c.weaken))
  | castRef : SilentStep (.cast (.ref x c) d) (.ref x (c.append d))
  | appCo : Step c c' → SilentStep (.app x c y d) (.app x c' y d)
  | appAll : NF c →
      SilentStep (.app x (.snoc c (.all d1 d2)) y d)
        (.cast (.app x c y (d.append d1)) (d2.csubst (CoSub.inst y d)))
  | projCo : Step c c' → SilentStep (.proj x c a) (.proj x c' a)
  | projFld : NF c →
      SilentStep (.proj x (.snoc c (.fld a d)) a) (.cast (.proj x c a) d)

theorem TmStep.classify {ρ : ValEnv s} {t t' : Tm s} (st : TmStep ρ t t') :
    (SilentStep t t' ∧ eraseTm t = eraseTm t') ∨ EStep (eraseEnv ρ) (eraseTm t) (eraseTm t') := by
  induction st with
  | letValCtx _ ih =>
      rcases ih with ⟨hs, heq⟩ | est
      · exact .inl ⟨.letValCtx hs, by simp [eraseTm, heq]⟩
      · rw [eraseEnv_cons] at est; exact .inr (.letValCtx est)
  | letTmCtx _ ih =>
      rcases ih with ⟨hs, heq⟩ | est
      · exact .inl ⟨.letTmCtx hs, by simp [eraseTm, heq]⟩
      · exact .inr (.letTmCtx est)
  | castCtx _ ih =>
      rcases ih with ⟨hs, heq⟩ | est
      · exact .inl ⟨.castCtx hs, heq⟩
      · exact .inr est
  | letTmExtrude => exact .inr (by simp only [eraseTm, eraseTm_rename]; exact .letTmExtrude)
  | letTmRef => exact .inr (by simp only [eraseTm, eraseTm_csubst, CoSub.inst]; exact .letTmVar)
  | castExtrude => exact .inl ⟨.castExtrude, rfl⟩
  | castRef => exact .inl ⟨.castRef, rfl⟩
  | appCo stc => exact .inl ⟨.appCo stc, rfl⟩
  | appAll hn => exact .inl ⟨.appAll hn, rfl⟩
  | appBeta hlook =>
      exact .inr (by simp only [eraseTm, eraseTm_csubst, CoSub.inst]; exact .appBeta (by simp [eraseEnv, hlook, eraseVal]))
  | projCo stc => exact .inl ⟨.projCo stc, rfl⟩
  | projFld hn => exact .inl ⟨.projFld hn, rfl⟩
  | projObj _ hlook htrm =>
      rename_i ds _
      exact .inr (by
        simp only [eraseTm, eraseTm_csubst, CoSub.inst]
        exact .projObj (ds := eraseDefs ds) (by simp [eraseEnv, hlook, eraseVal])
          (by rw [eraseDefs_lookupTrm, htrm]; rfl))

def ETm.letDepth : ETm s → Nat
  | .letVal _ t => 1 + t.letDepth
  | _ => 0

theorem SilentStep.erase_eq : ∀ {s} {t t' : Tm s}, SilentStep t t' → eraseTm t = eraseTm t'
  | _, _, _, .letValCtx st => by simp [eraseTm, st.erase_eq]
  | _, _, _, .letTmCtx st => by simp [eraseTm, st.erase_eq]
  | _, _, _, .castCtx st => st.erase_eq
  | _, _, _, .castExtrude | _, _, _, .castRef | _, _, _, .appCo _ | _, _, _, .appAll _
  | _, _, _, .projCo _ | _, _, _, .projFld _ => rfl

/-- Helper: `Acc` of `.letVal v t` implies `Acc` of `t`. -/
theorem Acc.of_letVal {s : Sig} {v : Value s} {t : Tm (s,x)}
    (ha : Acc (fun t' t => SilentStep t t') (.letVal v t)) :
    Acc (fun t' t => SilentStep t t') t := by
  generalize heq : Tm.letVal v t = u at ha
  induction ha generalizing v t with
  | intro _ _ ih =>
      subst heq
      refine Acc.intro t fun t' st => ih (.letVal v t') (.letValCtx st) rfl

/-- Helper: `Acc` of `t` implies `Acc` of `.letVal v t`. -/
theorem Acc.to_letVal {s : Sig} {v : Value s} {t : Tm (s,x)}
    (ha : Acc (fun t' t => SilentStep t t') t) :
    Acc (fun t' t => SilentStep t t') (.letVal v t) := by
  induction ha with
  | intro _ _ ih =>
      refine Acc.intro _ fun t' st => ?_
      cases st with
      | letValCtx st0 => exact ih _ st0

/-- Helper: `Acc` lifts through `.cast _ c`, by outer induction on `(eraseTm t).letDepth`
and inner induction on `Acc t`. -/
theorem Acc.cast {s : Sig} {t : Tm s} (ha : Acc (fun t' t => SilentStep t t') t)
    (c : Co s 0) : Acc (fun t' t => SilentStep t t') (.cast t c) := by
  suffices h : ∀ d {s : Sig} (t : Tm s), (eraseTm t).letDepth = d →
      Acc (fun t' t => SilentStep t t') t → ∀ (c : Co s 0),
      Acc (fun t' t => SilentStep t t') (.cast t c) from
    h (eraseTm t).letDepth t rfl ha c
  intro d
  refine Nat.lt_wfRel.wf.induction (C := fun d => ∀ {s : Sig} (t : Tm s),
      (eraseTm t).letDepth = d → Acc (fun t' t => SilentStep t t') t →
      ∀ (c : Co s 0), Acc (fun t' t => SilentStep t t') (.cast t c)) d fun d ihd => ?_
  intro s t hd ha
  induction ha with
  | intro t hacc iht =>
      intro c
      refine Acc.intro _ fun t' st => ?_
      cases st with
      | castCtx st0 => exact iht _ st0 (by rw [← st0.erase_eq, hd]) c
      | castExtrude =>
          rename_i v t0
          have ha0 : Acc (fun t' t => SilentStep t t') t0 := Acc.of_letVal (Acc.intro _ hacc)
          exact Acc.to_letVal (ihd (eraseTm t0).letDepth
            (show (eraseTm t0).letDepth < d by simp [eraseTm, ETm.letDepth] at hd; omega)
            t0 rfl ha0 c.weaken)
      | castRef => exact Acc.intro _ (fun _ h => by cases h)

/-- Every term terminates constructively under silent (coercion-only) steps. -/
theorem SilentStep.terminates : ∀ {s} (t : Tm s), Acc (fun t' t => SilentStep t t') t
  | _, .ref _ _ => Acc.intro _ (fun _ h => by cases h)
  | s, .app x c y d => by
      suffices h : ∀ e u sz (c : Co s 0) (y : BVar s .var) (d : Co s 0),
          Elim c = e → Unf c = u → Size c = sz →
          Acc (fun t' t => SilentStep t t') (.app x c y d) from
        h (Elim c) (Unf c) (Size c) c y d rfl rfl rfl
      intro e
      refine Nat.lt_wfRel.wf.induction (C := fun e => ∀ u sz (c : Co s 0) y d,
          Elim c = e → Unf c = u → Size c = sz → Acc (fun t' t => SilentStep t t') (.app x c y d)) e fun e ihe => ?_
      intro u
      refine Nat.lt_wfRel.wf.induction (C := fun u => ∀ sz (c : Co s 0) y d,
          Elim c = e → Unf c = u → Size c = sz → Acc (fun t' t => SilentStep t t') (.app x c y d)) u fun u ihu => ?_
      intro sz
      refine Nat.lt_wfRel.wf.induction (C := fun sz => ∀ (c : Co s 0) y d,
          Elim c = e → Unf c = u → Size c = sz → Acc (fun t' t => SilentStep t t') (.app x c y d)) sz fun sz ihs => ?_
      intro c y d he hu hsz
      refine Acc.intro _ fun t' st => ?_
      cases st with
      | appCo stc =>
          rcases stc.measure_lt with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
          · exact ihe _ (show Elim _ < e by omega) _ _ _ _ _ rfl rfl rfl
          · exact ihu _ (show Unf _ < u by omega) _ _ _ _ (by omega) rfl rfl
          · exact ihs _ (show Size _ < sz by omega) _ _ _ (by omega) (by omega) rfl
      | appAll _ =>
          rename_i c0 d1 d2 _
          have hinner : Acc (fun t' t => SilentStep t t') (.app x c0 y (d.append d1)) :=
            ihs (Size c0) (show Size c0 < sz by simp [Size, Elem.size] at hsz; omega)
              c0 y (d.append d1) (by simp [Elim, Elem.elim] at he; omega)
              (by simp [Unf, Elem.unf] at hu; omega) rfl
          exact Acc.cast hinner _
  | s, .proj x c a => by
      suffices h : ∀ e u sz (c : Co s 0),
          Elim c = e → Unf c = u → Size c = sz →
          Acc (fun t' t => SilentStep t t') (.proj x c a) from
        h (Elim c) (Unf c) (Size c) c rfl rfl rfl
      intro e
      refine Nat.lt_wfRel.wf.induction (C := fun e => ∀ u sz (c : Co s 0),
          Elim c = e → Unf c = u → Size c = sz → Acc (fun t' t => SilentStep t t') (.proj x c a)) e fun e ihe => ?_
      intro u
      refine Nat.lt_wfRel.wf.induction (C := fun u => ∀ sz (c : Co s 0),
          Elim c = e → Unf c = u → Size c = sz → Acc (fun t' t => SilentStep t t') (.proj x c a)) u fun u ihu => ?_
      intro sz
      refine Nat.lt_wfRel.wf.induction (C := fun sz => ∀ (c : Co s 0),
          Elim c = e → Unf c = u → Size c = sz → Acc (fun t' t => SilentStep t t') (.proj x c a)) sz fun sz ihs => ?_
      intro c he hu hsz
      refine Acc.intro _ fun t' st => ?_
      cases st with
      | projCo stc =>
          rcases stc.measure_lt with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
          · exact ihe _ (show Elim _ < e by omega) _ _ _ rfl rfl rfl
          · exact ihu _ (show Unf _ < u by omega) _ _ (by omega) rfl rfl
          · exact ihs _ (show Size _ < sz by omega) _ (by omega) (by omega) rfl
      | projFld _ =>
          rename_i c0 d0 _
          have hinner : Acc (fun t' t => SilentStep t t') (.proj x c0 a) :=
            ihs (Size c0) (show Size c0 < sz by simp [Size, Elem.size] at hsz; omega)
              c0 (by simp [Elim, Elem.elim] at he; omega)
              (by simp [Unf, Elem.unf] at hu; omega) rfl
          exact Acc.cast hinner _
  | _, .letVal _ t => Acc.to_letVal (SilentStep.terminates t)
  | _, .letTm t1 t2 => by
      have ha1 := SilentStep.terminates t1
      induction ha1 with
      | intro _ _ ih =>
          refine Acc.intro _ fun t' st => ?_
          cases st with
          | letTmCtx st0 => exact ih _ st0
  | _, .cast t c => Acc.cast (SilentStep.terminates t) c

/-- End-to-end soundness of unmodified erased DOT: every well-typed `CoDotSimp` term
either erases to a DOT answer, or takes 1 real unmodified DOT `EStep` to the erasure of
a well-typed `CoDotSimp` term of the same type (never gets stuck, never diverges silently). -/
theorem erased_sound {ρ : ValEnv s} {Γ : Ctx s} {t : Tm s} {T : Ty s}
    (hρ : ValEnvTy ρ Γ) (ht : Typed Γ t T) :
    EAnswer (eraseTm t) ∨
    ∃ t', Typed Γ t' T ∧ EStep (eraseEnv ρ) (eraseTm t) (eraseTm t') := by
  have hacc := SilentStep.terminates t
  induction hacc with
  | intro t _ ih =>
      rcases TmStep.progress hρ ht with ha | ⟨t1, st⟩
      · exact .inl ha.erase
      · have ht1 := st.preservation hρ ht
        rcases st.classify with ⟨hsil, heq⟩ | est
        · rw [heq]
          exact ih t1 hsil ht1
        · exact .inr ⟨t1, ht1, est⟩

/-- Closed-program soundness for unmodified erased DOT. -/
theorem erased_sound_closed {t : Tm []} {T : Ty []} (ht : Typed Ctx.nil t T) :
    EAnswer (eraseTm t) ∨
    ∃ t', Typed Ctx.nil t' T ∧ EStep (eraseEnv ValEnv.empty) (eraseTm t) (eraseTm t') :=
  erased_sound ValEnvTy.empty ht

end CoDotSimp

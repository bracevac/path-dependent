import Coercions.Direct.Archive.CoDotFix.Subst

/-!
# CoDot-Fix Term: syntax with self-bound `val v c`, static typing, and `Typed.csubst`
-/

namespace CoDotFix

open FCdot (Kind Sig BVar Rename Label)
open DotMNF (Ty Path)

mutual

inductive Tm : Sig → Type where
  | ref : BVar s .var → Co s 0 → Tm s
  /-- Self-bound coerced value `val v (x. c)`: `x` is a bare location representing `v`. -/
  | val : Value s → Co (s,x) 0 → Tm s
  | app : BVar s .var → Co s 0 → BVar s .var → Co s 0 → Tm s
  | proj : BVar s .var → Co s 0 → Label → Tm s
  | «let» : Tm s → Tm (s,x) → Tm s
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
  | .val v c, ρ => .val (v.rename ρ) (c.rename ρ.lift)
  | .app x c y d, ρ => .app (ρ.var x) (c.rename ρ) (ρ.var y) (d.rename ρ)
  | .proj x c a, ρ => .proj (ρ.var x) (c.rename ρ) a
  | .let t u, ρ => .let (t.rename ρ) (u.rename ρ.lift)
  | .cast t c, ρ => .cast (t.rename ρ) (c.rename ρ)

def Value.rename : Value s1 → Rename s1 s2 → Value s2
  | .obj d, ρ => .obj (d.rename ρ.lift)
  | .lam S t, ρ => .lam (S.rename ρ) (t.rename ρ.lift)

def Defs.rename : Defs s1 → Rename s1 s2 → Defs s2
  | .typ A T, ρ => .typ A (T.rename ρ)
  | .trm a t, ρ => .trm a (t.rename ρ)
  | .and d1 d2, ρ => .and (d1.rename ρ) (d2.rename ρ)

end

mutual

def Tm.csubst : Tm s1 → CoSub s1 s2 → Tm s2
  | .ref x c, σ => .ref (σ.ρ.var x) (.seq (σ.η x) (c.csubst σ))
  | .val v c, σ => .val (v.csubst σ) (c.csubst σ.lift)
  | .app x c y d, σ =>
      .app (σ.ρ.var x) (.seq (σ.η x) (c.csubst σ)) (σ.ρ.var y) (.seq (σ.η y) (d.csubst σ))
  | .proj x c a, σ => .proj (σ.ρ.var x) (.seq (σ.η x) (c.csubst σ)) a
  | .let t u, σ => .let (t.csubst σ) (u.csubst σ.lift)
  | .cast t c, σ => .cast (t.csubst σ) (c.csubst σ)

def Value.csubst : Value s1 → CoSub s1 s2 → Value s2
  | .obj d, σ => .obj (d.csubst σ.lift)
  | .lam S t, σ => .lam (S.rename σ.ρ) (t.csubst σ.lift)

def Defs.csubst : Defs s1 → CoSub s1 s2 → Defs s2
  | .typ A T, σ => .typ A (T.rename σ.ρ)
  | .trm a t, σ => .trm a (t.csubst σ)
  | .and d1 d2, σ => .and (d1.csubst σ) (d2.csubst σ)

end

def Defs.labels : Defs s → List Label
  | .typ A _ => [A]
  | .trm a _ => [a]
  | .and d1 d2 => d1.labels ++ d2.labels

def Defs.lookupTyp : Defs s → Label → Option (Ty s)
  | .typ B T, A => if A = B then some T else none
  | .trm _ _, _ => none
  | .and d1 d2, A => (d2.lookupTyp A).or (d1.lookupTyp A)

def Defs.lookupTrm : Defs s → Label → Option (Tm s)
  | .typ _ _, _ => none
  | .trm b t, a => if a = b then some t else none
  | .and d1 d2, a => (d2.lookupTrm a).or (d1.lookupTrm a)

inductive J (s : Sig) : Type where
  | tm : Tm s → Ty s → J s
  | val : Value s → Ty s → J s
  | defs : Defs s → Ty s → J s

def J.rename : J s1 → Rename s1 s2 → J s2
  | .tm t T, ρ => .tm (t.rename ρ) (T.rename ρ)
  | .val v T, ρ => .val (v.rename ρ) (T.rename ρ)
  | .defs d T, ρ => .defs (d.rename ρ) (T.rename ρ)

def J.csubst : J s1 → CoSub s1 s2 → J s2
  | .tm t T, σ => .tm (t.csubst σ) (T.rename σ.ρ)
  | .val v T, σ => .val (v.csubst σ) (T.rename σ.ρ)
  | .defs d T, σ => .defs (d.csubst σ) (T.rename σ.ρ)

inductive Typed : {s : Sig} → Ctx s → J s → Prop where
  | ref : CoTy Γ CoEnv.empty (some x) c (Γ.lookup x) T → Typed Γ (.tm (.ref x c) T)
  /-- Self-bound value packaging: `x` (`.here`) is bare (`true`), so `c` can use `fix` + `down .here`! -/
  | val : Typed Γ (.val v P) →
      CoTy (Γ.cons P true) CoEnv.empty (some .here) c P.weaken T.weaken →
      Typed Γ (.tm (.val v c) T)
  | app : CoTy Γ CoEnv.empty (some x) c (Γ.lookup x) (.all S T) →
      CoTy Γ CoEnv.empty (some y) d (Γ.lookup y) S →
      Typed Γ (.tm (.app x c y d) (T.substVar y))
  | proj : CoTy Γ CoEnv.empty (some x) c (Γ.lookup x) (.fld a T) →
      Typed Γ (.tm (.proj x c a) T)
  | «let» : Typed Γ (.tm t T) → Typed (Γ.cons T false) (.tm u U.weaken) →
      Typed Γ (.tm (.let t u) U)
  | cast : Typed Γ (.tm t S) → CoTy Γ CoEnv.empty none c S T →
      Typed Γ (.tm (.cast t c) T)
  | lam : Typed (Γ.cons S false) (.tm t T) → Typed Γ (.val (.lam S t) (.all S T))
  /-- `{}-I`: the object self `z` is bare (`true`). -/
  | obj : Typed (Γ.cons (.mu T) true) (.defs d T) → Typed Γ (.val (.obj d) (.mu T))
  | dtyp : Typed Γ (.defs (.typ A T) (.typ A T T))
  | dtrm : Typed Γ (.tm t T) → Typed Γ (.defs (.trm a t) (.fld a T))
  | dand : Typed Γ (.defs d1 T1) → Typed Γ (.defs d2 T2) →
      (∀ ℓ, ℓ ∈ d1.labels → ℓ ∉ d2.labels) →
      Typed Γ (.defs (.and d1 d2) (.and T1 T2))

theorem Defs.labels_rename (d : Defs s1) (ρ : Rename s1 s2) : (d.rename ρ).labels = d.labels := by
  match d with
  | .typ _ _ | .trm _ _ => rfl
  | .and d1 d2 =>
      show (d1.rename ρ).labels ++ (d2.rename ρ).labels = d1.labels ++ d2.labels
      rw [Defs.labels_rename d1 ρ, Defs.labels_rename d2 ρ]

theorem Defs.labels_csubst (d : Defs s1) (σ : CoSub s1 s2) : (d.csubst σ).labels = d.labels := by
  match d with
  | .typ _ _ | .trm _ _ => rfl
  | .and d1 d2 =>
      show (d1.csubst σ).labels ++ (d2.csubst σ).labels = d1.labels ++ d2.labels
      rw [Defs.labels_csubst d1 σ, Defs.labels_csubst d2 σ]

theorem Ctx.cons_renames {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hρ : ∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ) (S : Ty s1) (b : Bool) :
    ∀ x, (Γ2.cons (S.rename ρ) b).lookup (ρ.lift.var x) = ((Γ1.cons S b).lookup x).rename ρ.lift := by
  intro x
  cases x with
  | here => exact (Ty.weaken_rename S ρ).symm
  | there y =>
      show (Γ2.lookup (ρ.var y)).weaken = (Γ1.lookup y).weaken.rename ρ.lift
      rw [hρ y, Ty.weaken_rename]

theorem Ctx.cons_bare_renames {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hb : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true) (S : Ty s1) (b : Bool) :
    ∀ x, (Γ1.cons S b).bare x = true → (Γ2.cons (S.rename ρ) b).bare (ρ.lift.var x) = true := by
  intro x hx
  cases x with
  | here => exact hx
  | there y => exact hb y hx

theorem Comp.mem_labels {T C : Ty s} (hc : Comp T C) :
    ∀ a U, C = .fld a U → a ∈ labels T := by
  induction hc with
  | refl => intro a U e; subst e; simp [labels]
  | left _ ih => intro a U e; simp [labels, ih a U e]
  | right _ ih => intro a U e; simp [labels, ih a U e]

theorem Defs.lookupTrm_mem {a : Label} {t : Tm s} :
    (d : Defs s) → d.lookupTrm a = some t → a ∈ d.labels
  | .typ _ _, h => by simp [Defs.lookupTrm] at h
  | .trm b _, h => by
      simp only [Defs.lookupTrm] at h
      by_cases hab : a = b
      · simp [Defs.labels, hab]
      · simp [hab] at h
  | .and d1 d2, h => by
      simp only [Defs.lookupTrm] at h
      cases h2 : d2.lookupTrm a with
      | some t2 => have := Defs.lookupTrm_mem d2 h2; simp [Defs.labels, this]
      | none => rw [h2] at h; have := Defs.lookupTrm_mem d1 h; simp [Defs.labels, this]

theorem Typed.rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hρ : ∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    (hb : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true)
    {j : J s1} (h : Typed Γ1 j) : Typed Γ2 (j.rename ρ) := by
  induction h generalizing s2 Γ2 with
  | ref h =>
      have h' := h.rename0 hρ hb; rw [← hρ _] at h'; exact .ref h'
  | val _ hc ih =>
      have hc' := hc.rename0 (Ctx.cons_renames hρ _ true) (Ctx.cons_bare_renames hb _ true)
      change CoTy _ _ (some .here) _ (Ty.rename (Ty.weaken _) ρ.lift) (Ty.rename (Ty.weaken _) ρ.lift) at hc'
      rw [Ty.weaken_rename, Ty.weaken_rename] at hc'
      exact .val (ih hρ hb) hc'
  | app h1 h2 =>
      have h1' := h1.rename0 hρ hb; rw [← hρ _] at h1'
      have h2' := h2.rename0 hρ hb; rw [← hρ _] at h2'
      show Typed Γ2 (.tm _ ((Ty.substVar _ _).rename ρ))
      rw [Ty.substVar_rename]
      exact .app h1' h2'
  | proj h =>
      have h' := h.rename0 hρ hb; rw [← hρ _] at h'; exact .proj h'
  | «let» _ _ ih1 ih2 =>
      have h2 := ih2 (Ctx.cons_renames hρ _ false) (Ctx.cons_bare_renames hb _ false)
      change Typed _ (.tm _ (Ty.rename (Ty.weaken _) ρ.lift)) at h2
      rw [Ty.weaken_rename] at h2
      exact .let (ih1 hρ hb) h2
  | cast _ hc ih => exact .cast (ih hρ hb) (hc.rename0 hρ hb)
  | lam _ ih => exact .lam (ih (Ctx.cons_renames hρ _ false) (Ctx.cons_bare_renames hb _ false))
  | @obj _ d T Γ1 _ ih =>
      exact .obj (T := T.rename ρ.lift)
        (ih (Ctx.cons_renames hρ (.mu T) true) (Ctx.cons_bare_renames hb (.mu T) true))
  | dtyp => exact .dtyp
  | dtrm _ ih => exact .dtrm (ih hρ hb)
  | dand _ _ hdis ih1 ih2 =>
      refine .dand (ih1 hρ hb) (ih2 hρ hb) ?_
      simpa only [Defs.labels_rename] using hdis

theorem Typed.csubst {Γ1 : Ctx s1} {Γ2 : Ctx s2} {σ : CoSub s1 s2} (hσ : CoSub.Ok Γ1 Γ2 σ)
    {j : J s1} (h : Typed Γ1 j) : Typed Γ2 (j.csubst σ) := by
  induction h generalizing s2 Γ2 with
  | ref h => exact .ref (.seq (hσ.typed _) (h.csubst0 hσ))
  | val _ hc ih =>
      have hc' := hc.csubst0 (hσ.liftBare _)
      change CoTy _ _ (some .here) _ (Ty.rename (Ty.weaken _) σ.ρ.lift) (Ty.rename (Ty.weaken _) σ.ρ.lift) at hc'
      rw [Ty.weaken_rename, Ty.weaken_rename] at hc'
      exact .val (ih hσ) hc'
  | app h1 h2 =>
      show Typed Γ2 (.tm _ ((Ty.substVar _ _).rename σ.ρ))
      rw [Ty.substVar_rename]
      exact .app (.seq (hσ.typed _) (h1.csubst0 hσ)) (.seq (hσ.typed _) (h2.csubst0 hσ))
  | proj h => exact .proj (.seq (hσ.typed _) (h.csubst0 hσ))
  | «let» _ _ ih1 ih2 =>
      have h2 := ih2 (hσ.lift _)
      change Typed _ (.tm _ (Ty.rename (Ty.weaken _) σ.ρ.lift)) at h2
      rw [Ty.weaken_rename] at h2
      exact .let (ih1 hσ) h2
  | cast _ hc ih => exact .cast (ih hσ) (hc.csubst0 hσ)
  | lam _ ih => exact .lam (ih (hσ.lift _))
  | obj _ ih => exact .obj (ih (hσ.liftBare _))
  | dtyp => exact .dtyp
  | dtrm _ ih => exact .dtrm (ih hσ)
  | dand _ _ hdis ih1 ih2 =>
      refine .dand (ih1 hσ) (ih2 hσ) ?_
      simpa only [Defs.labels_csubst] using hdis

theorem Typed.inst {Γ : Ctx s} {S : Ty s} {t : Tm (s,x)} {T : Ty (s,x)} {z : BVar s .var} {e : Co s 0}
    (ht : Typed (Γ.cons S false) (.tm t T)) (he : CoTy Γ CoEnv.empty (some z) e (Γ.lookup z) S) :
    Typed Γ (.tm (t.csubst (CoSub.inst z e)) (T.substVar z)) :=
  Typed.csubst (CoSub.inst_ok he) ht

theorem Typed.instBare {Γ : Ctx s} {S : Ty s} {t : Tm (s,x)} {T : Ty (s,x)} {z : BVar s .var}
    (ht : Typed (Γ.cons S true) (.tm t T)) (hb : Γ.bare z = true) (hS : Γ.lookup z = S) :
    Typed Γ (.tm (t.csubst (CoSub.inst z .id)) (T.substVar z)) :=
  Typed.csubst (CoSub.instBare_ok hb hS) ht

theorem Typed.letRef {Γ : Ctx s} {S U : Ty s} {u : Tm (s,x)} {z : BVar s .var} {e : Co s 0}
    (hu : Typed (Γ.cons S false) (.tm u U.weaken)) (he : CoTy Γ CoEnv.empty (some z) e (Γ.lookup z) S) :
    Typed Γ (.tm (u.csubst (CoSub.inst z e)) U) := by
  have h := Typed.inst hu he
  rw [Ty.weaken_substVar] at h
  exact h

theorem Typed.alloc {Γ : Ctx s} {P S U : Ty s} {u : Tm (s,x)} {c : Co (s,x) 0}
    (hu : Typed (Γ.cons S false) (.tm u U.weaken))
    (hc : CoTy (Γ.cons P true) CoEnv.empty (some .here) c P.weaken S.weaken) :
    Typed (Γ.cons P true) (.tm (u.csubst (CoSub.narrow c)) U.weaken) := by
  have h : Typed (Γ.cons P true) (.tm (u.csubst (CoSub.narrow c)) (U.weaken.rename Rename.id)) :=
    Typed.csubst (CoSub.narrow_ok hc) hu
  rw [Ty.rename_id] at h
  exact h

theorem Typed.defs_record_aux {Γ : Ctx s} {j : J s} (h : Typed Γ j) :
    ∀ d T, j = .defs d T → Record T ∧ labels T = d.labels ∧ ∀ A, member T A = d.lookupTyp A := by
  induction h with
  | dtyp => intro d T e; cases e; exact ⟨.typ, rfl, fun _ => rfl⟩
  | dtrm _ _ => intro d T e; cases e; exact ⟨.fld, rfl, fun _ => rfl⟩
  | dand _ _ hdis ih1 ih2 =>
      intro d T e; cases e
      obtain ⟨r1, l1, m1⟩ := ih1 _ _ rfl
      obtain ⟨r2, l2, m2⟩ := ih2 _ _ rfl
      refine ⟨.and r1 r2 ?_, ?_, ?_⟩
      · intro ℓ h1 h2; rw [l1] at h1; rw [l2] at h2; exact hdis ℓ h1 h2
      · show labels _ ++ labels _ = Defs.labels _ ++ Defs.labels _; rw [l1, l2]
      · intro A
        show (member _ A).or (member _ A) = (Defs.lookupTyp _ A).or (Defs.lookupTyp _ A)
        rw [m1, m2]
  | _ => intro d T e; cases e

theorem Typed.defs_field_aux {Γ : Ctx s} {j : J s} (h : Typed Γ j) :
    ∀ d T, j = .defs d T → ∀ a U, Comp T (.fld a U) →
      ∃ t, d.lookupTrm a = some t ∧ Typed Γ (.tm t U) := by
  induction h with
  | dtyp => intro d T e a U hc; cases e; cases hc
  | dtrm ht _ =>
      intro d T' e a U hc; cases e; cases hc
      exact ⟨_, by simp [Defs.lookupTrm], ht⟩
  | @dand _ _ d1 T1 d2 T2 h1 _ hdis ih1 ih2 =>
      intro d T e a U hc; cases e
      cases hc with
      | left hc1 =>
          obtain ⟨t, ht, hty⟩ := ih1 _ _ rfl a U hc1
          have ha : a ∈ d1.labels := by
            rw [← (Typed.defs_record_aux h1 _ _ rfl).2.1]
            exact Comp.mem_labels hc1 a U rfl
          have hn : d2.lookupTrm a = none := by
            cases h2 : d2.lookupTrm a with
            | none => rfl
            | some t2 => exact absurd (Defs.lookupTrm_mem d2 h2) (hdis a ha)
          refine ⟨t, ?_, hty⟩
          show (d2.lookupTrm a).or (d1.lookupTrm a) = some t
          rw [hn, ht]; rfl
      | right hc2 =>
          obtain ⟨t, ht, hty⟩ := ih2 _ _ rfl a U hc2
          refine ⟨t, ?_, hty⟩
          show (d2.lookupTrm a).or (d1.lookupTrm a) = some t
          rw [ht]; rfl
  | _ => intro d T e; cases e

theorem Typed.defs_record {Γ : Ctx s} {d : Defs s} {T : Ty s} (h : Typed Γ (.defs d T)) :
    Record T ∧ labels T = d.labels ∧ ∀ A, member T A = d.lookupTyp A :=
  Typed.defs_record_aux h d T rfl

theorem Typed.defs_field {Γ : Ctx s} {d : Defs s} {T : Ty s} (h : Typed Γ (.defs d T))
    {a : Label} {U : Ty s} (hc : Comp T (.fld a U)) :
    ∃ t, d.lookupTrm a = some t ∧ Typed Γ (.tm t U) :=
  Typed.defs_field_aux h d T rfl a U hc


end CoDotFix

import Coercions.Direct.Archive.CoDotFix.Core

/-!
# CoDot-Fix Subst: renaming, coercion substitution, and two-kind `CoSub`
-/

namespace CoDotFix

open FCdot (Kind Sig BVar Rename Label)
open DotMNF (Ty Path)

theorem CoTy.id_inv {Γ : Ctx s} {Φ : CoEnv s n} {o} {S T : Ty s}
    (h : CoTy Γ Φ o .id S T) : S = T := by
  cases h; rfl

theorem CoTy.prodValid {Γ : Ctx s} {Φ : CoEnv s n} {o} {c : Co s n} {S T : Ty s}
    (h : CoTy Γ Φ o c S T) : ProdValid Γ.bare c = true := by
  induction h with
  | id | top | bot | unfold | fold | cvar => rfl
  | seq _ _ ih1 ih2 | pair _ _ ih1 ih2 | typ _ _ ih1 ih2 | all _ _ ih1 ih2
  | boxDown _ _ ih1 ih2 =>
      exact band_intro ih1 ih2
  | andL _ ih | andR _ ih | fld _ ih | up _ ih | down _ ih => exact ih
  | fix hp _ _ => exact hp

theorem CoTy.anySubject_aux {Γ : Ctx s} {Φ : CoEnv s n} {o} {c : Co s n} {S T : Ty s}
    (h : CoTy Γ Φ o c S T) : o = none → ∀ o', CoTy Γ Φ o' c S T := by
  induction h with
  | id => intros; exact .id
  | top => intros; exact .top
  | bot => intros; exact .bot
  | seq _ _ ih1 ih2 => intro e o'; exact .seq (ih1 e o') (ih2 e o')
  | unfold | fold => intro e; cases e
  | andL _ ih => intro e o'; exact .andL (ih e o')
  | andR _ ih => intro e o'; exact .andR (ih e o')
  | pair _ _ ih1 ih2 => intro e o'; exact .pair (ih1 e o') (ih2 e o')
  | fld h1 _ => intros; exact .fld h1
  | typ h1 h2 _ _ => intros; exact .typ h1 h2
  | all h1 h2 _ _ => intros; exact .all h1 h2
  | up hk _ => intros; exact .up hk
  | down hk _ => intros; exact .down hk
  | boxDown hk _ _ ih => intro e o'; exact .boxDown hk (ih e o')
  | cvar heq hor =>
      intro e o'; subst e
      rcases hor with rfl | rfl <;> exact .cvar heq (.inl rfl)
  | fix hp hc hor =>
      intro e o'; subst e
      rcases hor with rfl | rfl <;> exact .fix hp hc (.inl rfl)

theorem CoTy.anySubject {Γ : Ctx s} {Φ : CoEnv s n} {c : Co s n} {S T : Ty s}
    (h : CoTy Γ Φ none c S T) (o' : Option (BVar s .var)) : CoTy Γ Φ o' c S T :=
  h.anySubject_aux rfl o'

theorem CoTy.rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {Φ : CoEnv s1 n} {ρ : Rename s1 s2}
    (hρ : ∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    (hb : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true)
    {o} {c : Co s1 n} {S T : Ty s1} (h : CoTy Γ1 Φ o c S T) :
    CoTy Γ2 (Φ.rename ρ) (o.map ρ.var) (c.rename ρ) (S.rename ρ) (T.rename ρ) := by
  induction h generalizing s2 Γ2 with
  | id => exact .id
  | top => exact .top
  | bot => exact .bot
  | seq _ _ ih1 ih2 => exact .seq (ih1 hρ hb) (ih2 hρ hb)
  | unfold => rw [Ty.substVar_rename]; exact .unfold
  | fold => rw [Ty.substVar_rename]; exact .fold
  | andL _ ih => exact .andL (ih hρ hb)
  | andR _ ih => exact .andR (ih hρ hb)
  | pair _ _ ih1 ih2 => exact .pair (ih1 hρ hb) (ih2 hρ hb)
  | fld _ ih => exact .fld (ih hρ hb)
  | typ _ _ ih1 ih2 => exact .typ (ih1 hρ hb) (ih2 hρ hb)
  | all _ _ ih1 ih2 =>
      have h2 := ih2 (Γ2 := Γ2.cons _ false) (ρ := ρ.lift)
        (fun x => by
          cases x with
          | here => exact (Ty.weaken_rename _ ρ).symm
          | there y =>
              show (Γ2.lookup (ρ.var y)).weaken = (Ty.weaken _).rename ρ.lift
              rw [hρ y, Ty.weaken_rename])
        (fun x hx => by cases x with | here => cases hx | there y => exact hb y hx)
      rw [CoEnv.weaken_rename] at h2
      exact .all (ih1 hρ hb) h2
  | up _ ih =>
      have h := ih hρ hb; rw [← hρ _] at h; exact .up h
  | down _ ih =>
      have h := ih hρ hb; rw [← hρ _] at h; exact .down h
  | boxDown _ _ ih1 ih2 =>
      have h := ih1 hρ hb; rw [← hρ _] at h; exact .boxDown h (ih2 hρ hb)
  | cvar heq hor =>
      rcases hor with rfl | rfl
      · exact .cvar (by simp only [CoEnv.rename, heq, Option.map]) (.inl rfl)
      · exact .cvar (by simp only [CoEnv.rename, heq]) (.inr rfl)
  | fix hp _ hor ih =>
      have h1 := ih hρ hb
      rw [CoEnv.cons_rename] at h1
      refine .fix (ProdSpine_rename hb _ hp) h1 ?_
      rcases hor with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl

theorem CoTy.crename {Γ : Ctx s} {Φ1 : CoEnv s n1} {Φ2 : CoEnv s n2} {f : Fin n1 → Fin n2}
    (hf : ∀ i, Φ2 (f i) = Φ1 i)
    {o} {c : Co s n1} {S T : Ty s} (h : CoTy Γ Φ1 o c S T) :
    CoTy Γ Φ2 o (c.crename f) S T := by
  induction h generalizing n2 with
  | id => exact .id
  | top => exact .top
  | bot => exact .bot
  | seq _ _ ih1 ih2 => exact .seq (ih1 hf) (ih2 hf)
  | unfold => exact .unfold
  | fold => exact .fold
  | andL _ ih => exact .andL (ih hf)
  | andR _ ih => exact .andR (ih hf)
  | pair _ _ ih1 ih2 => exact .pair (ih1 hf) (ih2 hf)
  | fld _ ih => exact .fld (ih hf)
  | typ _ _ ih1 ih2 => exact .typ (ih1 hf) (ih2 hf)
  | all _ _ ih1 ih2 =>
      exact .all (ih1 hf) (ih2 (fun i => by simp only [CoEnv.weaken, CoEnv.rename, hf]))
  | up _ ih => exact .up (ih hf)
  | down _ ih => exact .down (ih hf)
  | boxDown _ _ ih1 ih2 => exact .boxDown (ih1 hf) (ih2 hf)
  | cvar heq hor => exact .cvar (by rw [hf, heq]) hor
  | fix hp _ hor ih =>
      refine .fix (ProdSpine_crename _ _ hp) (ih (fun i => ?_)) hor
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact hf j

private theorem csubstCo_weaken_entry {Γ : Ctx s} {Φ2 : CoEnv s n2} {S2 : Ty s}
    {e : Option (BVar s .var) × Ty s × Ty s} {g : Co s n2}
    (h : let (o', S', T') := e; CoTy Γ Φ2 o' g S' T' ∧ ProdPair Γ.bare g = true) :
    let (o', S', T') := (let (o, S, T) := e; (o.map Rename.succ.var, S.rename Rename.succ, T.rename Rename.succ))
    CoTy (Γ.cons S2 false) Φ2.weaken o' g.weaken S' T' ∧ ProdPair (Γ.cons S2 false).bare g.weaken = true := by
  rcases e with ⟨o', S', T'⟩
  exact ⟨h.1.rename (Γ2 := Γ.cons S2 false) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx),
    ProdPair_rename (fun _ hx => hx) g h.2⟩

private theorem csubstCo_entry_pair {Γ : Ctx s} {Φ2 : CoEnv s n2}
    {e : Option (BVar s .var) × Ty s × Ty s} {g : Co s n2}
    (h : let (o', S', T') := e; CoTy Γ Φ2 o' g S' T' ∧ ProdPair Γ.bare g = true) :
    ProdPair Γ.bare g.cweaken = true := by
  rcases e with ⟨o', S', T'⟩
  exact ProdPair_crename g _ h.2

private theorem csubstCo_lift_entry {Γ : Ctx s} {Φ2 : CoEnv s n2}
    {e0 e : Option (BVar s .var) × Ty s × Ty s} {g : Co s n2}
    (h : let (o', S', T') := e; CoTy Γ Φ2 o' g S' T' ∧ ProdPair Γ.bare g = true) :
    let (o', S', T') := e
    CoTy Γ (Φ2.cons e0) o' g.cweaken S' T' ∧ ProdPair Γ.bare g.cweaken = true := by
  rcases e with ⟨o', S', T'⟩
  exact ⟨h.1.crename (f := Fin.succ) (fun _ => rfl), ProdPair_crename g _ h.2⟩

private theorem csubstCo_cvar {Γ : Ctx s} {Φ1 : CoEnv s n1} {Φ2 : CoEnv s n2}
    {f : Fin n1 → Co s n2} {i : Fin n1} {o o' : Option (BVar s .var)} {S T : Ty s}
    (hf : ∀ j, let (o'', S', T') := Φ1 j; CoTy Γ Φ2 o'' (f j) S' T' ∧ ProdPair Γ.bare (f j) = true)
    (heq : Φ1 i = (o', S, T)) (hor : o' = none ∨ o' = o) :
    CoTy Γ Φ2 o (f i) S T := by
  have hfi := hf i
  rw [heq] at hfi
  rcases hor with rfl | rfl
  · exact hfi.1.anySubject o
  · exact hfi.1

theorem CoTy.csubstCo {Γ : Ctx s} {Φ1 : CoEnv s n1} {Φ2 : CoEnv s n2} {f : Fin n1 → Co s n2}
    (hf : ∀ i, let (o', S', T') := Φ1 i; CoTy Γ Φ2 o' (f i) S' T' ∧ ProdPair Γ.bare (f i) = true)
    {o} {c : Co s n1} {S T : Ty s} (h : CoTy Γ Φ1 o c S T) :
    CoTy Γ Φ2 o (c.csubstCo f) S T := by
  induction h generalizing n2 with
  | id => exact .id
  | top => exact .top
  | bot => exact .bot
  | seq _ _ ih1 ih2 => exact .seq (ih1 hf) (ih2 hf)
  | unfold => exact .unfold
  | fold => exact .fold
  | andL _ ih => exact .andL (ih hf)
  | andR _ ih => exact .andR (ih hf)
  | pair _ _ ih1 ih2 => exact .pair (ih1 hf) (ih2 hf)
  | fld _ ih => exact .fld (ih hf)
  | typ _ _ ih1 ih2 => exact .typ (ih1 hf) (ih2 hf)
  | all _ _ ih1 ih2 =>
      exact .all (ih1 hf) (ih2 (fun i => csubstCo_weaken_entry (hf i)))
  | up _ ih => exact .up (ih hf)
  | down _ ih => exact .down (ih hf)
  | boxDown _ _ ih1 ih2 => exact .boxDown (ih1 hf) (ih2 hf)
  | cvar heq hor => exact csubstCo_cvar hf heq hor
  | fix hp _ hor ih =>
      refine .fix (ProdSpine_csubstCo _ _ hp (fun i => ?_)) (ih (fun i => ?_)) hor
      · cases i using Fin.cases with
        | zero => rfl
        | succ j => exact csubstCo_entry_pair (hf j)
      · cases i using Fin.cases with
        | zero => exact ⟨.cvar rfl (.inr rfl), rfl⟩
        | succ j => exact csubstCo_lift_entry (hf j)

theorem CoTy.unfoldFix {Γ : Ctx s} {c : Co s 1} {o} {S T : Ty s}
    (h : CoTy Γ CoEnv.empty o (.fix c) S T) :
    CoTy Γ CoEnv.empty o (c.subst0 (.fix c)) S T := by
  cases h with
  | fix hp hc hor =>
      have hfix : CoTy Γ CoEnv.empty _ (.fix c) S T := .fix hp hc (.inr rfl)
      have hsub : CoTy Γ CoEnv.empty _ (c.subst0 (.fix c)) S T :=
        hc.csubstCo (fun i => by
          cases i using Fin.cases with
          | zero => exact ⟨hfix, hp⟩
          | succ j => exact Fin.elim0 j)
      rcases hor with rfl | rfl
      · exact hsub.anySubject o
      · exact hsub

/-! ### Two-kind Coerced Substitution `CoSub` (`.loc` renamed with `.id`, `.var` coerced) -/

structure CoSub (s1 s2 : Sig) where
  ρ : Rename s1 s2
  η : BVar s1 .var → Co s2 0

def CoSub.lift (σ : CoSub s1 s2) : CoSub (s1,x) (s2,x) where
  ρ := σ.ρ.lift
  η
    | .here => .id
    | .there y => (σ.η y).weaken

def Co.csubst : Co s1 n → CoSub s1 s2 → Co s2 n
  | .id, _ => .id
  | .top, _ => .top
  | .bot, _ => .bot
  | .seq c d, σ => .seq (c.csubst σ) (d.csubst σ)
  | .unfold, _ => .unfold
  | .fold, _ => .fold
  | .andL c, σ => .andL (c.csubst σ)
  | .andR c, σ => .andR (c.csubst σ)
  | .pair c d, σ => .pair (c.csubst σ) (d.csubst σ)
  | .fld a c, σ => .fld a (c.csubst σ)
  | .typ A c d, σ => .typ A (c.csubst σ) (d.csubst σ)
  | .all c d, σ => .all (c.csubst σ) (d.csubst σ.lift)
  | .up x A k, σ =>
      .up (σ.ρ.var x) A (match σ.η x with | .id => k.csubst σ | e => .seq (e.crename Fin.elim0) (k.csubst σ))
  | .down x A k, σ =>
      .down (σ.ρ.var x) A (match σ.η x with | .id => k.csubst σ | e => .seq (e.crename Fin.elim0) (k.csubst σ))
  | .boxDown x A k c, σ =>
      .boxDown (σ.ρ.var x) A (match σ.η x with | .id => k.csubst σ | e => .seq (e.crename Fin.elim0) (k.csubst σ))
        (c.csubst σ)
  | .cvar i, _ => .cvar i
  | .fix c, σ => .fix (c.csubst σ)

structure CoSub.Ok (Γ1 : Ctx s1) (Γ2 : Ctx s2) (σ : CoSub s1 s2) : Prop where
  typed : ∀ x, CoTy Γ2 CoEnv.empty (some (σ.ρ.var x)) (σ.η x)
    (Γ2.lookup (σ.ρ.var x)) ((Γ1.lookup x).rename σ.ρ)
  barePres : ∀ x, Γ1.bare x = true → Γ2.bare (σ.ρ.var x) = true ∧ σ.η x = .id

theorem CoSub.Ok.lift {Γ1 : Ctx s1} {Γ2 : Ctx s2} {σ : CoSub s1 s2}
    (hσ : CoSub.Ok Γ1 Γ2 σ) (S : Ty s1) :
    CoSub.Ok (Γ1.cons S false) (Γ2.cons (S.rename σ.ρ) false) σ.lift where
  typed x := by
    cases x with
    | here =>
        show CoTy _ _ _ .id (S.rename σ.ρ).weaken (S.weaken.rename σ.ρ.lift)
        rw [Ty.weaken_rename]; exact .id
    | there y =>
        show CoTy _ _ _ ((σ.η y).rename Rename.succ) ((Γ2.lookup (σ.ρ.var y)).rename Rename.succ)
          ((Γ1.lookup y).weaken.rename σ.ρ.lift)
        rw [Ty.weaken_rename]
        have h := (hσ.typed y).rename (Γ2 := Γ2.cons (S.rename σ.ρ) false) (ρ := Rename.succ)
          (fun _ => rfl) (fun _ hx => hx)
        have hΦ : CoEnv.empty.rename (Rename.succ (s := s2) (k := .var)) = CoEnv.empty :=
          funext (fun i => Fin.elim0 i)
        rw [hΦ] at h
        exact h
  barePres x hx := by
    cases x with
    | here => cases hx
    | there y =>
        obtain ⟨hb, he⟩ := hσ.barePres y hx
        exact ⟨hb, by simp only [CoSub.lift, he, Co.weaken, Co.rename]⟩

theorem PureK_csubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {σ : CoSub s1 s2}, (∀ x, b1 x = true → b2 (σ.ρ.var x) = true ∧ σ.η x = .id) →
    (c : Co s1 n) → PureK b1 c = true → PureK b2 (c.csubst σ) = true
  | _, _, _, _, _, _, _, .id, _ | _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, _, .fold, _ => rfl
  | _, _, _, _, _, _, hb, .seq c d, h | _, _, _, _, _, _, hb, .pair c d, h => by
      simp only [PureK, Bool.and_eq_true] at h
      exact band_intro (PureK_csubst hb c h.1) (PureK_csubst hb d h.2)
  | _, _, _, _, _, _, hb, .andL c, h | _, _, _, _, _, _, hb, .andR c, h
  | _, _, _, _, _, _, hb, .fld _ c, h => PureK_csubst hb c h
  | _, _, _, _, _, _, hb, .all c d, h => by
      simp only [PureK, Bool.and_eq_true] at h
      refine band_intro (PureK_csubst hb c h.1) (PureK_csubst (fun x hx => ?_) d h.2)
      cases x with
      | here => simp [liftCoerced] at hx
      | there y =>
          obtain ⟨hb', he'⟩ := hb y hx
          exact ⟨hb', by simp only [CoSub.lift, he', Co.weaken, Co.rename]⟩
  | _, _, _, _, _, _, hb, .up x _ k, h | _, _, _, _, _, _, hb, .down x _ k, h => by
      simp only [PureK, Bool.and_eq_true] at h
      obtain ⟨hb', he'⟩ := hb x h.1
      simp only [Co.csubst, he']
      exact band_intro hb' (PureK_csubst hb k h.2)
  | _, _, _, _, _, _, _, .typ _ _ _, h | _, _, _, _, _, _, _, .cvar _, h
  | _, _, _, _, _, _, _, .fix _, h | _, _, _, _, _, _, _, .boxDown _ _ _ _, h => by simp [PureK] at h

mutual
theorem ProdSpine_csubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {σ : CoSub s1 s2}, (∀ x, b1 x = true → b2 (σ.ρ.var x) = true ∧ σ.η x = .id) →
    (∀ x, ProdValid b2 (σ.η x) = true) →
    (c : Co s1 n) → ProdSpine b1 c = true → ProdSpine b2 (c.csubst σ) = true
  | _, _, _, _, _, _, _, _, .id, _ | _, _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, _, _, .fold, _ => rfl
  | _, _, _, _, _, _, _, _, .cvar _, h | _, _, _, _, _, _, _, _, .andL _, h
  | _, _, _, _, _, _, _, _, .andR _, h | _, _, _, _, _, _, _, _, .typ _ _ _, h
  | _, _, _, _, _, _, _, _, .up _ _ _, h => by simp [ProdSpine] at h
  | _, _, _, _, _, _, hb, hη, .seq c d, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (ProdSpine_csubst hb hη c h.1) (ProdSpine_csubst hb hη d h.2)
  | _, _, _, _, _, _, hb, hη, .pair c d, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (ProdPair_csubst hb hη c h.1) (ProdPair_csubst hb hη d h.2)
  | _, _, _, _, _, _, hb, hη, .fld _ c, h => ProdValid_csubst hb hη c h
  | _, _, _, _, _, _, hb, hη, .all c d, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      refine band_intro (ProdValid_csubst hb hη c h.1)
        (ProdValid_csubst (fun x hx => ?_) (fun x => ?_) d h.2)
      · cases x with
        | here => simp [liftCoerced] at hx
        | there y =>
            obtain ⟨hb', he'⟩ := hb y hx
            exact ⟨hb', by simp only [CoSub.lift, he', Co.weaken, Co.rename]⟩
      · cases x with
        | here => rfl
        | there y => exact ProdValid_rename (fun _ hx => hx) _ (hη y)
  | _, _, _, _, _, _, hb, _, .down x _ k, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      obtain ⟨hb', he'⟩ := hb x h.1
      simp only [Co.csubst, he']
      exact band_intro hb' (PureK_csubst hb k h.2)
  | _, _, _, _, _, _, hb, hη, .boxDown x _ k c, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      obtain ⟨hb', he'⟩ := hb x h.1
      simp only [Co.csubst, he']
      exact band_intro hb' (band_intro (PureK_csubst hb k h.2.1) (ProdPair_csubst hb hη c h.2.2))
  | _, _, _, _, _, _, hb, hη, .fix c, h => ProdSpine_csubst hb hη c h

theorem ProdPair_csubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {σ : CoSub s1 s2}, (∀ x, b1 x = true → b2 (σ.ρ.var x) = true ∧ σ.η x = .id) →
    (∀ x, ProdValid b2 (σ.η x) = true) →
    (c : Co s1 n) → ProdPair b1 c = true → ProdPair b2 (c.csubst σ) = true
  | _, _, _, _, _, _, _, _, .id, _ | _, _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, _, _, .fold, _ | _, _, _, _, _, _, _, _, .cvar _, _ => rfl
  | _, _, _, _, _, _, _, _, .andL _, h | _, _, _, _, _, _, _, _, .andR _, h
  | _, _, _, _, _, _, _, _, .typ _ _ _, h | _, _, _, _, _, _, _, _, .up _ _ _, h => by
      simp [ProdPair] at h
  | _, _, _, _, _, _, hb, hη, .seq c d, h | _, _, _, _, _, _, hb, hη, .pair c d, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro (ProdPair_csubst hb hη c h.1) (ProdPair_csubst hb hη d h.2)
  | _, _, _, _, _, _, hb, hη, .fld _ c, h => ProdValid_csubst hb hη c h
  | _, _, _, _, _, _, hb, hη, .all c d, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      refine band_intro (ProdValid_csubst hb hη c h.1)
        (ProdValid_csubst (fun x hx => ?_) (fun x => ?_) d h.2)
      · cases x with
        | here => simp [liftCoerced] at hx
        | there y =>
            obtain ⟨hb', he'⟩ := hb y hx
            exact ⟨hb', by simp only [CoSub.lift, he', Co.weaken, Co.rename]⟩
      · cases x with
        | here => rfl
        | there y => exact ProdValid_rename (fun _ hx => hx) _ (hη y)
  | _, _, _, _, _, _, hb, _, .down x _ k, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      obtain ⟨hb', he'⟩ := hb x h.1
      simp only [Co.csubst, he']
      exact band_intro hb' (PureK_csubst hb k h.2)
  | _, _, _, _, _, _, hb, hη, .boxDown x _ k c, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      obtain ⟨hb', he'⟩ := hb x h.1
      simp only [Co.csubst, he']
      exact band_intro hb' (band_intro (PureK_csubst hb k h.2.1) (ProdPair_csubst hb hη c h.2.2))
  | _, _, _, _, _, _, hb, hη, .fix c, h => ProdSpine_csubst hb hη c h

theorem ProdValid_csubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {σ : CoSub s1 s2}, (∀ x, b1 x = true → b2 (σ.ρ.var x) = true ∧ σ.η x = .id) →
    (∀ x, ProdValid b2 (σ.η x) = true) →
    (c : Co s1 n) → ProdValid b1 c = true → ProdValid b2 (c.csubst σ) = true
  | _, _, _, _, _, _, _, _, .id, _ | _, _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, _, _, .fold, _ | _, _, _, _, _, _, _, _, .cvar _, _ => rfl
  | _, _, _, _, _, _, hb, hη, .seq c d, h | _, _, _, _, _, _, hb, hη, .pair c d, h
  | _, _, _, _, _, _, hb, hη, .typ _ c d, h => by
      simp only [ProdValid, Bool.and_eq_true] at h
      exact band_intro (ProdValid_csubst hb hη c h.1) (ProdValid_csubst hb hη d h.2)
  | _, _, _, _, _, _, hb, hη, .andL c, h | _, _, _, _, _, _, hb, hη, .andR c, h
  | _, _, _, _, _, _, hb, hη, .fld _ c, h => ProdValid_csubst hb hη c h
  | _, _, _, _, _, σ, hb, hη, .up x _ k, h | _, _, _, _, _, σ, hb, hη, .down x _ k, h => by
      simp only [Co.csubst]
      cases he : σ.η x with
      | id => exact ProdValid_csubst hb hη k h
      | _ =>
          have h1 := hη x; rw [he] at h1
          simp only [ProdValid]
          exact band_intro (ProdValid_crename _ Fin.elim0 h1) (ProdValid_csubst hb hη k h)
  | _, _, _, _, _, σ, hb, hη, .boxDown x _ k c, h => by
      simp only [ProdValid, Bool.and_eq_true] at h
      simp only [Co.csubst]
      cases he : σ.η x with
      | id => exact band_intro (ProdValid_csubst hb hη k h.1) (ProdValid_csubst hb hη c h.2)
      | _ =>
          have h1 := hη x; rw [he] at h1
          simp only [ProdValid]
          exact band_intro (band_intro (ProdValid_crename _ Fin.elim0 h1) (ProdValid_csubst hb hη k h.1))
            (ProdValid_csubst hb hη c h.2)
  | _, _, _, _, _, _, hb, hη, .all c d, h => by
      simp only [ProdValid, Bool.and_eq_true] at h
      refine band_intro (ProdValid_csubst hb hη c h.1)
        (ProdValid_csubst (fun x hx => ?_) (fun x => ?_) d h.2)
      · cases x with
        | here => simp [liftCoerced] at hx
        | there y =>
            obtain ⟨hb', he'⟩ := hb y hx
            exact ⟨hb', by simp only [CoSub.lift, he', Co.weaken, Co.rename]⟩
      · cases x with
        | here => rfl
        | there y => exact ProdValid_rename (fun _ hx => hx) _ (hη y)
  | _, _, _, _, _, _, hb, hη, .fix c, h => ProdSpine_csubst hb hη c h
end

private theorem csubst_up {Γ1 : Ctx s1} {Γ2 : Ctx s2} {Φ : CoEnv s1 n} {σ : CoSub s1 s2}
    {o : Option (BVar s1 .var)} {x : BVar s1 .var} {A : Label} {k : Co s1 n} {S T : Ty s1}
    (hσ : CoSub.Ok Γ1 Γ2 σ)
    (hk : CoTy Γ2 (Φ.rename σ.ρ) (some (σ.ρ.var x)) (k.csubst σ)
      ((Γ1.lookup x).rename σ.ρ) (.typ A (S.rename σ.ρ) (T.rename σ.ρ))) :
    CoTy Γ2 (Φ.rename σ.ρ) (o.map σ.ρ.var) ((Co.up x A k).csubst σ)
      (.sel (.var (σ.ρ.var x)) A) (T.rename σ.ρ) := by
  simp only [Co.csubst]
  have hη := hσ.typed x
  cases he : σ.η x with
  | id => rw [he] at hη; rw [← CoTy.id_inv hη] at hk; exact .up hk
  | _ => rw [he] at hη; exact .up (.seq (hη.crename (fun i => Fin.elim0 i)) hk)

private theorem csubst_down {Γ1 : Ctx s1} {Γ2 : Ctx s2} {Φ : CoEnv s1 n} {σ : CoSub s1 s2}
    {o : Option (BVar s1 .var)} {x : BVar s1 .var} {A : Label} {k : Co s1 n} {S T : Ty s1}
    (hσ : CoSub.Ok Γ1 Γ2 σ)
    (hk : CoTy Γ2 (Φ.rename σ.ρ) (some (σ.ρ.var x)) (k.csubst σ)
      ((Γ1.lookup x).rename σ.ρ) (.typ A (S.rename σ.ρ) (T.rename σ.ρ))) :
    CoTy Γ2 (Φ.rename σ.ρ) (o.map σ.ρ.var) ((Co.down x A k).csubst σ)
      (S.rename σ.ρ) (.sel (.var (σ.ρ.var x)) A) := by
  simp only [Co.csubst]
  have hη := hσ.typed x
  cases he : σ.η x with
  | id => rw [he] at hη; rw [← CoTy.id_inv hη] at hk; exact .down hk
  | _ => rw [he] at hη; exact .down (.seq (hη.crename (fun i => Fin.elim0 i)) hk)

private theorem csubst_boxDown {Γ1 : Ctx s1} {Γ2 : Ctx s2} {Φ : CoEnv s1 n} {σ : CoSub s1 s2}
    {o : Option (BVar s1 .var)} {x : BVar s1 .var} {A : Label} {k c : Co s1 n} {S S' T : Ty s1}
    (hσ : CoSub.Ok Γ1 Γ2 σ)
    (hk : CoTy Γ2 (Φ.rename σ.ρ) (some (σ.ρ.var x)) (k.csubst σ)
      ((Γ1.lookup x).rename σ.ρ) (.typ A (S.rename σ.ρ) (T.rename σ.ρ)))
    (hc : CoTy Γ2 (Φ.rename σ.ρ) (o.map σ.ρ.var) (c.csubst σ) (S'.rename σ.ρ) (S.rename σ.ρ)) :
    CoTy Γ2 (Φ.rename σ.ρ) (o.map σ.ρ.var) ((Co.boxDown x A k c).csubst σ)
      (S'.rename σ.ρ) (.sel (.var (σ.ρ.var x)) A) := by
  simp only [Co.csubst]
  have hη := hσ.typed x
  cases he : σ.η x with
  | id => rw [he] at hη; rw [← CoTy.id_inv hη] at hk; exact .boxDown hk hc
  | _ => rw [he] at hη; exact .boxDown (.seq (hη.crename (fun i => Fin.elim0 i)) hk) hc

/-- **Key theorem:** coerced substitution preserves `CoTy` AND `ProdSpine` unconditionally! -/
theorem CoTy.csubst {Γ1 : Ctx s1} {Γ2 : Ctx s2} {Φ : CoEnv s1 n} {σ : CoSub s1 s2}
    (hσ : CoSub.Ok Γ1 Γ2 σ) {o} {c : Co s1 n} {S T : Ty s1} (h : CoTy Γ1 Φ o c S T) :
    CoTy Γ2 (Φ.rename σ.ρ) (o.map σ.ρ.var) (c.csubst σ) (S.rename σ.ρ) (T.rename σ.ρ) := by
  induction h generalizing s2 Γ2 with
  | id => exact .id
  | top => exact .top
  | bot => exact .bot
  | seq _ _ ih1 ih2 => exact .seq (ih1 hσ) (ih2 hσ)
  | unfold => rw [Ty.substVar_rename]; exact .unfold
  | fold => rw [Ty.substVar_rename]; exact .fold
  | andL _ ih => exact .andL (ih hσ)
  | andR _ ih => exact .andR (ih hσ)
  | pair _ _ ih1 ih2 => exact .pair (ih1 hσ) (ih2 hσ)
  | fld _ ih => exact .fld (ih hσ)
  | typ _ _ ih1 ih2 => exact .typ (ih1 hσ) (ih2 hσ)
  | all _ _ ih1 ih2 =>
      have h2 := ih2 (hσ.lift _)
      simp only [CoSub.lift, CoEnv.weaken_rename] at h2
      exact .all (ih1 hσ) h2
  | up _ ih => exact csubst_up hσ (ih hσ)
  | down _ ih => exact csubst_down hσ (ih hσ)
  | boxDown _ _ ih1 ih2 => exact csubst_boxDown hσ (ih1 hσ) (ih2 hσ)
  | cvar heq hor =>
      rcases hor with rfl | rfl
      · exact .cvar (by simp only [CoEnv.rename, heq, Option.map]) (.inl rfl)
      · exact .cvar (by simp only [CoEnv.rename, heq]) (.inr rfl)
  | fix hp _ hor ih =>
      have h1 := ih hσ
      rw [CoEnv.cons_rename] at h1
      refine .fix (ProdSpine_csubst hσ.barePres (fun x => (hσ.typed x).prodValid) _ hp) h1 ?_
      rcases hor with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl


theorem CoEnv.empty_rename (ρ : Rename s1 s2) : CoEnv.empty.rename ρ = CoEnv.empty :=
  funext (fun i => Fin.elim0 i)

theorem CoTy.rename0 {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hρ : ∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    (hb : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true)
    {o} {c : Co s1 0} {S T : Ty s1} (h : CoTy Γ1 CoEnv.empty o c S T) :
    CoTy Γ2 CoEnv.empty (o.map ρ.var) (c.rename ρ) (S.rename ρ) (T.rename ρ) := by
  have h' := h.rename hρ hb; rw [CoEnv.empty_rename] at h'; exact h'

theorem CoTy.csubst0 {Γ1 : Ctx s1} {Γ2 : Ctx s2} {σ : CoSub s1 s2}
    (hσ : CoSub.Ok Γ1 Γ2 σ) {o} {c : Co s1 0} {S T : Ty s1}
    (h : CoTy Γ1 CoEnv.empty o c S T) :
    CoTy Γ2 CoEnv.empty (o.map σ.ρ.var) (c.csubst σ) (S.rename σ.ρ) (T.rename σ.ρ) := by
  have h' := h.csubst hσ; rw [CoEnv.empty_rename] at h'; exact h'

theorem CoSub.Ok.liftBare {Γ1 : Ctx s1} {Γ2 : Ctx s2} {σ : CoSub s1 s2}
    (hσ : CoSub.Ok Γ1 Γ2 σ) (S : Ty s1) :
    CoSub.Ok (Γ1.cons S true) (Γ2.cons (S.rename σ.ρ) true) σ.lift where
  typed x := by
    cases x with
    | here =>
        show CoTy _ _ _ .id (S.rename σ.ρ).weaken (S.weaken.rename σ.ρ.lift)
        rw [Ty.weaken_rename]; exact .id
    | there y =>
        show CoTy _ _ _ ((σ.η y).rename Rename.succ) ((Γ2.lookup (σ.ρ.var y)).rename Rename.succ)
          ((Γ1.lookup y).weaken.rename σ.ρ.lift)
        rw [Ty.weaken_rename]
        exact (hσ.typed y).rename0 (Γ2 := Γ2.cons (S.rename σ.ρ) true) (ρ := Rename.succ)
          (fun _ => rfl) (fun _ hx => hx)
  barePres x hx := by
    cases x with
    | here => exact ⟨rfl, rfl⟩
    | there y =>
        obtain ⟨hb, he⟩ := hσ.barePres y hx
        exact ⟨hb, by simp only [CoSub.lift, he, Co.weaken, Co.rename]⟩

def CoSub.inst (z : BVar s .var) (e : Co s 0) : CoSub (s,x) s where
  ρ := Rename.subst z
  η
    | .here => e
    | .there _ => .id

theorem CoSub.inst_ok {Γ : Ctx s} {S : Ty s} {z : BVar s .var} {e : Co s 0}
    (he : CoTy Γ CoEnv.empty (some z) e (Γ.lookup z) S) :
    CoSub.Ok (Γ.cons S false) Γ (CoSub.inst z e) where
  typed x := by
    cases x with
    | here =>
        show CoTy Γ CoEnv.empty (some z) e (Γ.lookup z) (S.weaken.substVar z)
        rw [Ty.weaken_substVar]; exact he
    | there y =>
        show CoTy Γ CoEnv.empty (some y) .id (Γ.lookup y) ((Γ.lookup y).weaken.substVar z)
        rw [Ty.weaken_substVar]; exact .id
  barePres x hx := by
    cases x with
    | here => cases hx
    | there y => exact ⟨hx, rfl⟩

theorem CoSub.instBare_ok {Γ : Ctx s} {S : Ty s} {z : BVar s .var}
    (hb : Γ.bare z = true) (hS : Γ.lookup z = S) :
    CoSub.Ok (Γ.cons S true) Γ (CoSub.inst z .id) where
  typed x := by
    cases x with
    | here =>
        show CoTy Γ CoEnv.empty (some z) .id (Γ.lookup z) (S.weaken.substVar z)
        rw [Ty.weaken_substVar, hS]; exact .id
    | there y =>
        show CoTy Γ CoEnv.empty (some y) .id (Γ.lookup y) ((Γ.lookup y).weaken.substVar z)
        rw [Ty.weaken_substVar]; exact .id
  barePres x hx := by
    cases x with
    | here => exact ⟨hb, rfl⟩
    | there y => exact ⟨hx, rfl⟩

def CoSub.narrow (c : Co (s,x) 0) : CoSub (s,x) (s,x) where
  ρ := Rename.id
  η
    | .here => c
    | .there _ => .id

theorem CoSub.narrow_ok {Γ : Ctx s} {P S : Ty s} {c : Co (s,x) 0}
    (hc : CoTy (Γ.cons P true) CoEnv.empty (some .here) c P.weaken S.weaken) :
    CoSub.Ok (Γ.cons S false) (Γ.cons P true) (CoSub.narrow c) where
  typed x := by
    cases x with
    | here =>
        show CoTy (Γ.cons P true) CoEnv.empty (some .here) c P.weaken (S.weaken.rename Rename.id)
        rw [Ty.rename_id]; exact hc
    | there y =>
        show CoTy (Γ.cons P true) CoEnv.empty (some (.there y)) .id (Γ.lookup y).weaken
          ((Γ.lookup y).weaken.rename Rename.id)
        rw [Ty.rename_id]; exact .id
  barePres x hx := by
    cases x with
    | here => cases hx
    | there y => exact ⟨hx, rfl⟩


end CoDotFix

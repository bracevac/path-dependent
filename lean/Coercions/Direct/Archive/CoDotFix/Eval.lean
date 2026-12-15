import Coercions.Direct.Archive.CoDotFix.Subst

/-!
# CoDot-Fix Eval: constructive `(Elim, Unf, Pend)` termination, canonical forms, preservation, progress
-/

namespace CoDotFix

open FCdot (Kind Sig BVar Rename Label)
open DotMNF (Ty Path)

/-! ## 5. Constructive termination of `Step` via `(ElimEv, UnfEv, PendEv)` -/

def PureWrap : Wrap s → Bool
  | .fld _ c => PureK0 c
  | .all c d => PureK0 c && PureK0 d
  | .pair c d => PureK0 c && PureK0 d
  | .typ _ _ _ | .sealed _ _ _ => false

def PureWs : List (Wrap s) → Bool
  | [] => true
  | k :: ws => PureWrap k && PureWs ws

def PureEv : Ev s → Bool
  | .ret ⟨_, ws⟩ => PureWs ws
  | .app e c => PureEv e && PureK0 c
  | .up e _ ev | .down e _ ev => PureEv e && PureEv ev
  | .box _ _ _ _ => false

theorem PureEv_step {D : BVar s .var → Label → Prop} {e e' : Ev s} (st : Step D e e') :
    PureEv e = true → PureEv e' = true := by
  induction st with
  | appCtx _ ih => intro h; simp only [PureEv, Bool.and_eq_true] at h ⊢; exact ⟨ih h.1, h.2⟩
  | upSubj _ ih | downSubj _ ih =>
      intro h; simp only [PureEv, Bool.and_eq_true] at h ⊢; exact ⟨ih h.1, h.2⟩
  | upEv _ ih | downEv _ ih =>
      intro h; simp only [PureEv, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih h.2⟩
  | id | unfold | fold => intro h; simp only [PureEv, Bool.and_eq_true] at h; exact h.1
  | top => intro _; rfl
  | seq =>
      intro h; simp only [PureEv, PureK0, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  | andLPair =>
      intro h; simp only [PureEv, PureWs, PureWrap, PureK0, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.2, h.1.1.1⟩, h.2⟩
  | andLOther _ | andROther _ => intro h; exact h
  | andRPair =>
      intro h; simp only [PureEv, PureWs, PureWrap, PureK0, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.2, h.1.1.2⟩, h.2⟩
  | pair | fld | all =>
      intro h; simp only [PureEv, PureWs, PureWrap, PureK0, Bool.and_eq_true] at h ⊢
      exact ⟨h.2, h.1⟩
  | typ => intro h; simp [PureEv, PureK0] at h
  | upStart | downStart =>
      intro h; simp only [PureEv, PureK0, PureWs, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, trivial, h.2⟩
  | upObj _ _ | downObj _ => intro h; simp only [PureEv, Bool.and_eq_true] at h; exact h.1
  | upTyp | downTyp | upSeal => intro h; simp [PureEv, PureWs, PureWrap] at h
  | fix _ | boxStart => intro h; simp [PureEv, PureK0] at h
  | boxSubj _ _ | boxEv _ _ | boxObj _ | boxTyp => intro h; simp [PureEv] at h

def ElimCo : Co s n → Nat
  | .id | .top | .bot | .unfold | .fold | .cvar _ => 0
  | .fld _ _ | .all _ _ | .fix _ => 0
  | .seq c d | .pair c d => ElimCo c + ElimCo d
  | .andL c | .andR c => 1 + ElimCo c
  | .typ _ c d => 1 + ElimCo c + ElimCo d
  | .up _ _ k => 1 + (if PureK0 k then 0 else ElimCo k)
  | .down _ _ k => if PureK0 k then 0 else ElimCo k
  | .boxDown _ _ k c => ElimCo c + (if PureK0 k then 0 else ElimCo k)

def ElimWrap : Wrap s → Nat
  | .fld _ _ | .all _ _ => 0
  | .pair c d => ElimCo c + ElimCo d
  | .typ _ c d => 1 + ElimCo c + ElimCo d
  | .sealed _ _ c => ElimCo c

def ElimWs : List (Wrap s) → Nat
  | [] => 0
  | k :: ws => ElimWrap k + ElimWs ws

def ElimEv : Ev s → Nat
  | .ret ⟨_, ws⟩ => ElimWs ws
  | .app e c => ElimEv e + ElimCo c
  | .up e _ ev => ElimEv e + 1 + (if PureEv ev then 0 else ElimEv ev)
  | .down e _ ev => ElimEv e + (if PureEv ev then 0 else ElimEv ev)
  | .box e _ c ev => ElimEv e + ElimCo c + (if PureEv ev then 0 else ElimEv ev)

def UnfCo : Co s n → Nat
  | .fix c => 1 + UnfCo c
  | .seq c d => UnfCo c + UnfCo d
  | .andL c | .andR c | .up _ _ c | .down _ _ c => UnfCo c
  | .boxDown _ _ k _ => UnfCo k
  | _ => 0

def UnfEv : Ev s → Nat
  | .ret _ => 0
  | .app e c => UnfEv e + UnfCo c
  | .up e _ ev | .down e _ ev => UnfEv e + UnfEv ev
  | .box e _ _ ev => UnfEv e + UnfEv ev

def Co.pend : Co s n → Nat
  | .id | .top | .bot | .unfold | .fold | .cvar _ | .fix _ => 1
  | .seq c d => c.pend + d.pend + 1
  | .andL c | .andR c => c.pend + 1
  | .pair c d => c.pend + d.pend + 2
  | .fld _ _ => 2
  | .typ _ c d => c.pend + d.pend + 3
  | .all _ _ => 2
  | .up _ _ k | .down _ _ k => k.pend + 2
  | .boxDown _ _ k c => k.pend + c.pend + 3

def Wrap.stored : Wrap s → Nat
  | .fld _ _ | .all _ _ => 1
  | .pair c d => c.pend + d.pend + 1
  | .typ _ c d => c.pend + d.pend + 2
  | .sealed _ _ c => c.pend

def Wrap.listWeight : List (Wrap s) → Nat
  | [] => 0
  | k :: ws => k.stored + listWeight ws

def PendEv : Ev s → Nat
  | .ret ⟨_, ws⟩ => Wrap.listWeight ws
  | .app e c => PendEv e + c.pend
  | .up e _ ev | .down e _ ev => PendEv e + PendEv ev + 1
  | .box e _ c ev => PendEv e + PendEv ev + (c.pend + 1)

theorem ElimCo_of_UnderPair {c : Co s n} (h : UnderPair c = true) : ElimCo c = 0 := by
  induction c with
  | seq _ _ ih1 ih2 | pair _ _ ih1 ih2 =>
      simp only [UnderPair, Bool.and_eq_true] at h; simp only [ElimCo, ih1 h.1, ih2 h.2]
  | down _ _ k => simp only [UnderPair] at h; simp only [ElimCo, h, ↓reduceIte]
  | boxDown _ _ k c _ ihc =>
      simp only [UnderPair, Bool.and_eq_true] at h; simp only [ElimCo, h.1, ihc h.2, ↓reduceIte]
  | andL _ | andR _ | typ _ _ _ | up _ _ _ => simp [UnderPair] at h
  | _ => rfl

theorem ElimCo_of_SpineSafe {c : Co s n} (h : SpineSafe c = true) : ElimCo c = 0 :=
  ElimCo_of_UnderPair (SpineSafe_imp_UnderPair c h)

theorem UnfCo_of_PureK0 {c : Co s n} (h : PureK0 c = true) : UnfCo c = 0 := by
  induction c with
  | seq _ _ ih1 ih2 =>
      simp only [PureK0, Bool.and_eq_true] at h; simp only [UnfCo, ih1 h.1, ih2 h.2]
  | andL _ ih | andR _ ih | up _ _ _ ih | down _ _ _ ih => exact ih h
  | fix _ | boxDown _ _ _ _ => simp [PureK0] at h
  | _ => rfl

theorem UnfEv_of_PureEv {e : Ev s} (h : PureEv e = true) : UnfEv e = 0 := by
  induction e with
  | ret _ => rfl
  | app _ _ ih =>
      simp only [PureEv, Bool.and_eq_true] at h; simp only [UnfEv, ih h.1, UnfCo_of_PureK0 h.2]
  | up _ _ _ ih1 ih2 | down _ _ _ ih1 ih2 =>
      simp only [PureEv, Bool.and_eq_true] at h; simp only [UnfEv, ih1 h.1, ih2 h.2]
  | box => simp [PureEv] at h

theorem UnfCo_csubstCo_SpineSafe {c : Co s n1} {f : Fin n1 → Co s n2}
    (hc : SpineSafe c = true) : UnfCo (c.csubstCo f) = UnfCo c := by
  induction c generalizing n2 with
  | seq _ _ ih1 ih2 =>
      simp only [SpineSafe, Bool.and_eq_true] at hc
      simp only [Co.csubstCo, UnfCo, ih1 hc.1, ih2 hc.2]
  | down _ _ k =>
      simp only [SpineSafe] at hc
      simp only [Co.csubstCo, UnfCo, UnfCo_of_PureK0 (PureK0_csubstCo k f hc), UnfCo_of_PureK0 hc]
  | boxDown _ _ k c =>
      simp only [SpineSafe, Bool.and_eq_true] at hc
      simp only [Co.csubstCo, UnfCo, UnfCo_of_PureK0 (PureK0_csubstCo k f hc.1), UnfCo_of_PureK0 hc.1]
  | fix _ ih => simp only [Co.csubstCo, UnfCo, ih hc]
  | cvar _ | andL _ | andR _ | typ _ _ _ | up _ _ _ => simp [SpineSafe] at hc
  | _ => rfl

theorem Step.pend_lt_of_pure {D : BVar s .var → Label → Prop} {e e' : Ev s} (st : Step D e e')
    (hp : PureEv e = true) : PendEv e' < PendEv e := by
  induction st with
  | appCtx _ ih =>
      simp only [PureEv, Bool.and_eq_true] at hp; simp only [PendEv]; have := ih hp.1; omega
  | upSubj _ ih | downSubj _ ih =>
      simp only [PureEv, Bool.and_eq_true] at hp; simp only [PendEv]; have := ih hp.1; omega
  | upEv _ ih | downEv _ ih =>
      simp only [PureEv, Bool.and_eq_true] at hp; simp only [PendEv]; have := ih hp.2; omega
  | typ | upTyp | downTyp | fix _ | upSeal | boxStart | boxObj _ | boxTyp =>
      simp [PureEv, PureK0, PureWs, PureWrap] at hp
  | boxSubj _ _ | boxEv _ _ => simp [PureEv] at hp
  | _ => simp only [PendEv, Co.pend, Wrap.listWeight, Wrap.stored] at *; omega

abbrev Lex3 : (Nat × Nat × Nat) → (Nat × Nat × Nat) → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))

def Ev.lex (e : Ev s) : Nat × Nat × Nat := (ElimEv e, UnfEv e, PendEv e)

theorem lex3_wf : WellFounded Lex3 :=
  (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf

private theorem lex3_add_right {a1 b1 c1 a2 b2 c2 da db dc : Nat}
    (h : Lex3 (a1, b1, c1) (a2, b2, c2)) :
    Lex3 (a1 + da, b1 + db, c1 + dc) (a2 + da, b2 + db, c2 + dc) := by
  cases h with
  | left _ _ hlt => exact Prod.Lex.left _ _ (by omega)
  | right _ h2 =>
      cases h2 with
      | left _ _ hlt => exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
      | right _ hlt => exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

private theorem lex3_add_left {a1 b1 c1 a2 b2 c2 da db dc : Nat}
    (h : Lex3 (a1, b1, c1) (a2, b2, c2)) :
    Lex3 (da + a1, db + b1, dc + c1) (da + a2, db + b2, dc + c2) := by
  cases h with
  | left _ _ hlt => exact Prod.Lex.left _ _ (by omega)
  | right _ h2 =>
      cases h2 with
      | left _ _ hlt => exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
      | right _ hlt => exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

theorem lex3_cases {a1 b1 c1 a2 b2 c2 : Nat} (h : Lex3 (a1, b1, c1) (a2, b2, c2)) :
    a1 < a2 ∨ (a1 = a2 ∧ b1 < b2) ∨ (a1 = a2 ∧ b1 = b2 ∧ c1 < c2) := by
  cases h with
  | left _ _ hlt => exact .inl hlt
  | right _ h2 =>
      cases h2 with
      | left _ _ hlt => exact .inr (.inl ⟨rfl, hlt⟩)
      | right _ hlt => exact .inr (.inr ⟨rfl, rfl, hlt⟩)

theorem lex3_left {a1 b1 c1 a2 b2 c2 : Nat} (h : a1 < a2) : Lex3 (a1, b1, c1) (a2, b2, c2) :=
  Prod.Lex.left _ _ h

theorem lex3_mid {a1 b1 c1 a2 b2 c2 : Nat} (h1 : a1 = a2) (h2 : b1 < b2) :
    Lex3 (a1, b1, c1) (a2, b2, c2) := by
  subst h1; exact Prod.Lex.right _ (Prod.Lex.left _ _ h2)

theorem lex3_right {a1 b1 c1 a2 b2 c2 : Nat} (h1 : a1 = a2) (h2 : b1 = b2) (h3 : c1 < c2) :
    Lex3 (a1, b1, c1) (a2, b2, c2) := by
  subst h1; subst h2; exact Prod.Lex.right _ (Prod.Lex.right _ h3)

/-- A step of the evidence `ev` under constant surroundings `a`, `b`, `p`, `q`.
(Case splits by hand: `omega` on disjunctions would use `Classical.choice`.) -/
private theorem lex3_ev_gen {D : BVar s .var → Label → Prop} {ev ev' : Ev s} (a b p q : Nat)
    (st' : Step D ev ev') (ih : Lex3 ev'.lex ev.lex) :
    Lex3 (a + (if PureEv ev' then 0 else ElimEv ev'), b + UnfEv ev', p + PendEv ev' + q)
         (a + (if PureEv ev then 0 else ElimEv ev), b + UnfEv ev, p + PendEv ev + q) := by
  have hc := lex3_cases
    (show Lex3 (ElimEv ev', UnfEv ev', PendEv ev') (ElimEv ev, UnfEv ev, PendEv ev) from ih)
  by_cases hp : PureEv ev = true
  · have hp' := PureEv_step st' hp
    have hlt := Step.pend_lt_of_pure st' hp
    simp only [hp, hp', ↓reduceIte, UnfEv_of_PureEv hp, UnfEv_of_PureEv hp']
    exact lex3_right rfl rfl (by omega)
  · by_cases hp' : PureEv ev' = true
    · have hu' := UnfEv_of_PureEv hp'
      simp only [hp, hp', Bool.false_eq_true, ↓reduceIte, hu']
      rcases Nat.eq_zero_or_pos (ElimEv ev) with hE | hE
      · rcases Nat.eq_zero_or_pos (UnfEv ev) with hU | hU
        · rcases hc with h | ⟨_, h⟩ | ⟨_, _, h⟩
          · exact absurd h (by omega)
          · exact absurd h (by omega)
          · exact lex3_right (by omega) (by omega) (by omega)
        · exact lex3_mid (by omega) (by omega)
      · exact lex3_left (by omega)
    · simp only [hp, hp', Bool.false_eq_true, ↓reduceIte]
      rcases hc with h | ⟨h1, h⟩ | ⟨h1, h2, h⟩
      · exact lex3_left (by omega)
      · exact lex3_mid (by omega) (by omega)
      · exact lex3_right (by omega) (by omega) (by omega)

theorem lex3_up_subj {e e' : Ev s} {A : Label} {ev : Ev s} (ih : Lex3 e'.lex e.lex) :
    Lex3 (Ev.up e' A ev).lex (Ev.up e A ev).lex := by
  have h := lex3_add_right (da := 1 + (if PureEv ev then 0 else ElimEv ev)) (db := UnfEv ev)
    (dc := PendEv ev + 1) ih
  simp only [Ev.lex, ElimEv, UnfEv, PendEv, Nat.add_assoc] at h ⊢
  exact h

theorem lex3_down_subj {e e' : Ev s} {A : Label} {ev : Ev s} (ih : Lex3 e'.lex e.lex) :
    Lex3 (Ev.down e' A ev).lex (Ev.down e A ev).lex := by
  have h := lex3_add_right (da := (if PureEv ev then 0 else ElimEv ev)) (db := UnfEv ev)
    (dc := PendEv ev + 1) ih
  simp only [Ev.lex, ElimEv, UnfEv, PendEv, Nat.add_assoc] at h ⊢
  exact h

theorem lex3_box_subj {e e' : Ev s} {A : Label} {c : Co s 0} {ev : Ev s} (ih : Lex3 e'.lex e.lex) :
    Lex3 (Ev.box e' A c ev).lex (Ev.box e A c ev).lex := by
  have h := lex3_add_right (da := ElimCo c + (if PureEv ev then 0 else ElimEv ev)) (db := UnfEv ev)
    (dc := PendEv ev + (c.pend + 1)) ih
  simp only [Ev.lex, ElimEv, UnfEv, PendEv, Nat.add_assoc] at h ⊢
  exact h

theorem lex3_top (x : BVar s .var) (ws : List (Wrap s)) :
    Lex3 (Ev.ret ⟨x, []⟩).lex (Ev.app (.ret ⟨x, ws⟩) .top).lex := by
  simp only [Ev.lex, ElimEv, ElimCo, ElimWs, UnfEv, UnfCo, PendEv, Co.pend, Wrap.listWeight,
    Nat.add_zero]
  rcases Nat.eq_zero_or_pos (ElimWs ws) with h | h
  · exact lex3_right (by omega) rfl (by omega)
  · exact lex3_left (by omega)

theorem lex3_upStart (w : View s) (y : BVar s .var) (A : Label) (k : Co s 0) :
    Lex3 (Ev.up (.ret w) A (.app (.ret ⟨y, []⟩) k)).lex (Ev.app (.ret w) (.up y A k)).lex := by
  simp only [Ev.lex, ElimEv, ElimCo, UnfEv, UnfCo, PendEv, Co.pend, ElimWs, Wrap.listWeight,
    PureEv, PureWs, Bool.true_and, Nat.zero_add]
  cases PureK0 k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact lex3_right (by omega) rfl (by omega)
  · simp only [↓reduceIte]
    exact lex3_right (by omega) rfl (by omega)

theorem lex3_boxStart (w : View s) (y : BVar s .var) (A : Label) (k c : Co s 0) :
    Lex3 (Ev.box (.ret w) A c (.app (.ret ⟨y, []⟩) k)).lex (Ev.app (.ret w) (.boxDown y A k c)).lex := by
  simp only [Ev.lex, ElimEv, ElimCo, UnfEv, UnfCo, PendEv, Co.pend, ElimWs, Wrap.listWeight,
    PureEv, PureWs, Bool.true_and, Nat.zero_add]
  cases PureK0 k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact lex3_right (by omega) rfl (by omega)
  · simp only [↓reduceIte]
    exact lex3_right (by omega) rfl (by omega)

theorem lex3_upObj (w : View s) (y : BVar s .var) (A : Label) :
    Lex3 (Ev.ret w).lex (Ev.up (.ret w) A (.ret ⟨y, []⟩)).lex := by
  simp only [Ev.lex, ElimEv, UnfEv, PendEv, Wrap.listWeight, PureEv, PureWs, ↓reduceIte,
    Nat.add_zero]
  exact lex3_left (by omega)

theorem lex3_upSeal (x y : BVar s .var) (A : Label) (c : Co s 0) (ws : List (Wrap s)) :
    Lex3 (Ev.app (.ret ⟨x, ws⟩) c).lex (Ev.up (.ret ⟨x, .sealed y A c :: ws⟩) A (.ret ⟨y, []⟩)).lex := by
  simp only [Ev.lex, ElimEv, ElimWs, ElimWrap, UnfEv, PendEv, PureEv, PureWs, ↓reduceIte,
    Nat.add_zero]
  exact lex3_left (by omega)

theorem lex3_boxObj (x y : BVar s .var) (A : Label) (c : Co s 0) (ws : List (Wrap s)) :
    Lex3 (Ev.ret ⟨x, .sealed y A c :: ws⟩).lex (Ev.box (.ret ⟨x, ws⟩) A c (.ret ⟨y, []⟩)).lex := by
  simp only [Ev.lex, ElimEv, ElimWs, ElimWrap, UnfEv, PendEv, PureEv, PureWs, ↓reduceIte,
    Wrap.listWeight, Wrap.stored, Nat.add_zero]
  exact lex3_right (by omega) rfl (by omega)

/-- **Every `Step` strictly decreases `(ElimEv, UnfEv, PendEv)` — with NO typing assumption!** -/
theorem Step.lex_lt {D : BVar s .var → Label → Prop} {e e' : Ev s} (st : Step D e e') :
    Lex3 e'.lex e.lex := by
  induction st with
  | appCtx _ ih => exact lex3_add_right ih
  | upSubj _ ih => exact lex3_up_subj ih
  | downSubj _ ih => exact lex3_down_subj ih
  | boxSubj _ ih => exact lex3_box_subj ih
  | @upEv _ _ w _ st' ih => exact lex3_ev_gen (ElimEv (.ret w) + 1) (UnfEv (.ret w)) (PendEv (.ret w)) 1 st' ih
  | @downEv _ _ w _ st' ih => exact lex3_ev_gen (ElimEv (.ret w)) (UnfEv (.ret w)) (PendEv (.ret w)) 1 st' ih
  | @boxEv _ _ w _ c st' ih =>
      exact lex3_ev_gen (ElimEv (.ret w) + ElimCo c) (UnfEv (.ret w)) (PendEv (.ret w)) (c.pend + 1) st' ih
  | id | unfold | fold =>
      simp only [Ev.lex, ElimEv, ElimCo, UnfEv, UnfCo, PendEv, Co.pend, Nat.add_zero]
      exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))
  | top => exact lex3_top _ _
  | seq =>
      simp only [Ev.lex, ElimEv, ElimCo, UnfEv, UnfCo, PendEv, Co.pend]
      rw [Nat.add_assoc (ElimWs _), Nat.add_assoc 0]
      exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))
  | andLPair => exact Prod.Lex.left _ _ (by simp only [ElimEv, ElimWs, ElimWrap, ElimCo]; omega)
  | andLOther _ => exact Prod.Lex.left _ _ (by simp only [ElimEv, ElimCo]; omega)
  | andRPair => exact Prod.Lex.left _ _ (by simp only [ElimEv, ElimWs, ElimWrap, ElimCo]; omega)
  | andROther _ => exact Prod.Lex.left _ _ (by simp only [ElimEv, ElimCo]; omega)
  | pair =>
      simp only [Ev.lex, ElimEv, ElimWs, ElimWrap, ElimCo, UnfEv, UnfCo, PendEv, Wrap.listWeight, Wrap.stored, Co.pend]
      rw [Nat.add_comm (ElimCo _ + ElimCo _)]
      exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))
  | fld | all =>
      simp only [Ev.lex, ElimEv, ElimWs, ElimWrap, ElimCo, UnfEv, UnfCo, PendEv, Wrap.listWeight, Wrap.stored, Co.pend,
        Nat.zero_add, Nat.add_zero]
      exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))
  | typ =>
      simp only [Ev.lex, ElimEv, ElimWs, ElimWrap, ElimCo, UnfEv, UnfCo, PendEv, Wrap.listWeight, Wrap.stored, Co.pend]
      rw [Nat.add_comm (1 + ElimCo _ + ElimCo _)]
      exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))
  | upStart => exact lex3_upStart _ _ _ _
  | downStart =>
      simp only [Ev.lex, ElimEv, ElimCo, UnfEv, UnfCo, PendEv, Co.pend, ElimWs, Wrap.listWeight,
        PureEv, PureWs, Bool.true_and, Nat.zero_add]
      exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))
  | boxStart => exact lex3_boxStart _ _ _ _ _
  | upObj _ _ => exact lex3_upObj _ _ _
  | downObj _ =>
      simp only [Ev.lex, ElimEv, UnfEv, PendEv, Wrap.listWeight, PureEv, PureWs, ↓reduceIte,
        Nat.add_zero]
      exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))
  | upSeal => exact lex3_upSeal _ _ _ _ _
  | boxObj _ => exact lex3_boxObj _ _ _ _ _
  | upTyp | downTyp =>
      simp only [Ev.lex, ElimEv, ElimWs, ElimWrap, UnfEv, PendEv, PureEv, PureWs, PureWrap,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      split <;> exact Prod.Lex.left _ _ (by omega)
  | boxTyp =>
      simp only [Ev.lex, ElimEv, ElimWs, ElimWrap, ElimCo, UnfEv, PendEv, PureEv, PureWs, PureWrap,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      split <;> exact Prod.Lex.left _ _ (by omega)
  | fix hs =>
      simp only [Ev.lex, ElimEv, ElimCo, UnfEv, UnfCo]
      rw [ElimCo_of_SpineSafe (SpineSafe_subst0 hs), Co.subst0, UnfCo_csubstCo_SpineSafe hs]
      exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))

/-- **Unconditional constructive termination of `Step`!** -/
theorem Step.wf (D : BVar s .var → Label → Prop) : WellFounded (fun e' e => Step D e e') :=
  Subrelation.wf (fun st => Step.lex_lt st) (InvImage.wf Ev.lex lex3_wf)


theorem labels_rename : ∀ (T : Ty s1) (ρ : Rename s1 s2), labels (T.rename ρ) = labels T
  | .top, _ | .bot, _ | .typ _ _ _, _ | .fld _ _, _ | .sel _ _, _ | .mu _, _ | .all _ _, _ => rfl
  | .and S T, ρ => by simp only [Ty.rename, labels, labels_rename S ρ, labels_rename T ρ]

theorem member_rename : ∀ (T : Ty s1) (ρ : Rename s1 s2) (A : Label),
    member (T.rename ρ) A = (member T A).map (fun U => U.rename ρ)
  | .top, _, _ | .bot, _, _ | .fld _ _, _, _ | .sel _ _, _, _ | .mu _, _, _ | .all _ _, _, _ => rfl
  | .typ B S U, ρ, A => by simp only [Ty.rename, member]; split <;> rfl
  | .and S T, ρ, A => by
      simp only [Ty.rename, member, member_rename S ρ A, member_rename T ρ A]
      cases member T A <;> cases member S A <;> rfl

theorem Record.rename {T : Ty s1} (h : Record T) (ρ : Rename s1 s2) : Record (T.rename ρ) := by
  induction h with
  | typ => exact .typ
  | fld => exact .fld
  | and _ _ hd ih1 ih2 => exact .and ih1 ih2 (by simpa only [labels_rename] using hd)

theorem member_labels : ∀ {T : Ty s} {A : Label} {U : Ty s}, member T A = some U → A ∈ labels T
  | .typ B _ _, A, _, h => by
      simp only [member] at h
      split at h
      · subst_vars; simp [labels]
      · cases h
  | .and S T, A, _, h => by
      simp only [member] at h; simp only [labels, List.mem_append]
      cases h1 : member T A with
      | some _ => exact .inr (member_labels h1)
      | none => rw [h1] at h; exact .inl (member_labels h)
  | .top, _, _, h | .bot, _, _, h | .fld _ _, _, _, h | .sel _ _, _, _, h | .mu _, _, _, h | .all _ _, _, _, h => by
      simp [member] at h

theorem member_none {T : Ty s} {A : Label} (h : A ∉ labels T) : member T A = none := by
  cases h1 : member T A with | none => rfl | some _ => exact absurd (member_labels h1) h

theorem Comp.trans {A B C : Ty s} (h1 : Comp A B) (h2 : Comp B C) : Comp A C := by
  induction h1 with | refl => exact h2 | left _ ih => exact .left (ih h2) | right _ ih => exact .right (ih h2)

theorem Comp.labels_sub {R C : Ty s} (h : Comp R C) : ∀ ℓ, ℓ ∈ labels C → ℓ ∈ labels R := by
  induction h with
  | refl => exact fun _ h => h
  | left _ ih => intro ℓ h; simp only [labels, List.mem_append]; exact .inl (ih ℓ h)
  | right _ ih => intro ℓ h; simp only [labels, List.mem_append]; exact .inr (ih ℓ h)

theorem Comp.record {R C : Ty s} (h : Comp R C) (hr : Record R) : Record C := by
  induction h with
  | refl => exact hr
  | left _ ih => cases hr with | and h1 _ _ => exact ih h1
  | right _ ih => cases hr with | and _ h2 _ => exact ih h2

theorem Comp.member {R C : Ty s} (h : Comp R C) (hr : Record R) {A : Label} {U : Ty s}
    (hm : member C A = some U) : member R A = some U := by
  induction h with
  | refl => exact hm
  | left hc ih =>
      cases hr with
      | and h1 _ hd =>
          have hT := member_none (hd A (hc.labels_sub A (member_labels hm)))
          simp only [CoDotFix.member]; rw [hT, ih h1 hm]; rfl
  | right _ ih =>
      cases hr with | and _ h2 _ => simp only [CoDotFix.member, ih h2 hm]; rfl

theorem Ctx.WF.lookup_cases {Γ : Ctx s} (wf : Γ.WF) {y : BVar s .var} {T : Ty s}
    (h : Γ.lookup y = T) : (∃ T0, T = .mu T0 ∧ Record T0) ∨ (∃ S U, T = .all S U) := by
  subst h; rcases wf y with ⟨T0, hl, hr⟩ | ⟨S, U, hl⟩
  · exact .inl ⟨T0, hl, hr⟩
  · exact .inr ⟨S, U, hl⟩

theorem comp_record {Γ : Ctx s} (wf : Γ.WF) {x : BVar s .var} {T0 : Ty (s,x)}
    (hl : Γ.lookup x = .mu T0) : Record (T0.substVar x) := by
  rcases wf.lookup_cases hl with ⟨_, h, hr⟩ | ⟨_, _, h⟩
  · cases h; exact hr.rename _
  · cases h

theorem Record.no_res {Γ : Ctx s} {x : BVar s .var} {C : Ty s} (h : Record C) :
    ∀ M, ¬ Res Γ x C M := by intro M r; cases h <;> cases r

theorem WrapTy.no_res {Γ : Ctx s} {x x' : BVar s .var} {k : Wrap s} {S N : Ty s}
    (h : WrapTy Γ x k S N) : ∀ M, ¬ Res Γ x' N M := by intro M r; cases h <;> cases r

theorem Res.det {Γ : Ctx s} {x : BVar s .var} {S M1 M2 : Ty s}
    (r1 : Res Γ x S M1) (r2 : Res Γ x S M2) : M1 = M2 := by
  cases r1 with
  | mu => cases r2; rfl
  | sel h1 m1 => cases r2 with | sel h2 m2 => rw [h1] at h2; cases h2; rw [m1] at m2; cases m2; rfl

theorem ResStar.inv {Γ : Ctx s} {x : BVar s .var} {S C M : Ty s}
    (h : ResStar Γ x S C) (r : Res Γ x S M) : S = C ∨ ResStar Γ x M C := by
  cases h with | refl => exact .inl rfl | head r' h' => exact .inr (by rw [Res.det r r']; exact h')

theorem ResStar.normal {Γ : Ctx s} {x : BVar s .var} {S C : Ty s}
    (h : ResStar Γ x S C) (hn : ∀ M, ¬ Res Γ x S M) : S = C := by
  cases h with | refl => rfl | head r _ => exact absurd r (hn _)

theorem VTy.back {Γ : Ctx s} {w : View s} {S T : Ty s} (h : VTy Γ w T)
    (r : Res Γ w.loc S T) : VTy Γ w S := by
  cases h with
  | self h => exact .self (.head r h)
  | comp hl hc h => exact .comp hl hc (.head r h)
  | wrap hv hw h => exact .wrap hv hw (.head r h)
  | top h => exact .top (.head r h)
  | sealed hv hc hl hm h => exact .sealed hv hc hl hm (.head r h)

/-- Tier 2: resolving one step is type-preserving unless the view is sealed at exactly `S`. -/
theorem VTy.fwd {Γ : Ctx s} (wf : Γ.WF) {w : View s} {S M : Ty s} (h : VTy Γ w S)
    (r : Res Γ w.loc S M)
    (hns : ∀ y A c ws', w.ws = .sealed y A c :: ws' → S ≠ .sel (.var y) A) : VTy Γ w M := by
  cases h with
  | @self x _ h =>
      rcases ResStar.inv h r with rfl | h'
      · have r' : Res Γ x (Γ.lookup x) M := r
        rcases wf x with ⟨_, hl, _⟩ | ⟨_, _, hl⟩ <;> rw [hl] at r' <;> cases r'
        exact .comp hl .refl .refl
      · exact .self h'
  | comp hl hc h =>
      rcases ResStar.inv h r with rfl | h'
      · exact absurd r (Record.no_res (hc.record (comp_record wf hl)) _)
      · exact .comp hl hc h'
  | wrap hv hw h =>
      rcases ResStar.inv h r with rfl | h'
      · exact absurd r (hw.no_res _)
      · exact .wrap hv hw h'
  | top h =>
      rcases ResStar.inv h r with rfl | h'
      · cases r
      · exact .top h'
  | sealed hv hc hl hm h =>
      rcases ResStar.inv h r with rfl | h'
      · exact absurd rfl (hns _ _ _ _ rfl)
      · exact .sealed hv hc hl hm h'

theorem VTy.proj {Γ : Ctx s} (wf : Γ.WF) {w : View s} {S U : Ty s} (h : VTy Γ w (.and S U))
    (hw : ∀ c1 c2 ws', w.ws ≠ .pair c1 c2 :: ws') : VTy Γ w S ∧ VTy Γ w U := by
  cases h with
  | self h =>
      have := ResStar.normal h (fun _ r => by cases r)
      rcases wf.lookup_cases this.symm with ⟨_, h, _⟩ | ⟨_, _, h⟩ <;> cases h
  | comp hl hc h =>
      have := ResStar.normal h (fun _ r => by cases r); subst this
      exact ⟨.comp hl (hc.trans (.left .refl)) .refl, .comp hl (hc.trans (.right .refl)) .refl⟩
  | wrap _ hwt h =>
      have := ResStar.normal h (fun _ r => by cases r); subst this
      cases hwt with | pair => exact (hw _ _ _ rfl).elim
  | top h => have := ResStar.normal h (fun _ r => by cases r); cases this
  | sealed _ _ _ _ h => have := ResStar.normal h (fun _ r => by cases r); cases this

theorem VTy.no_bot {Γ : Ctx s} (wf : Γ.WF) {w : View s} : ¬ VTy Γ w .bot := by
  intro h; cases h with
  | self h =>
      have := ResStar.normal h (fun _ r => by cases r)
      rcases wf.lookup_cases this.symm with ⟨_, h, _⟩ | ⟨_, _, h⟩ <;> cases h
  | comp hl hc h =>
      have := ResStar.normal h (fun _ r => by cases r); subst this
      cases hc.record (comp_record wf hl)
  | wrap _ hw h => have := ResStar.normal h (fun _ r => by cases r); subst this; cases hw
  | top h => have := ResStar.normal h (fun _ r => by cases r); cases this
  | sealed _ _ _ _ h => have := ResStar.normal h (fun _ r => by cases r); cases this

theorem VTy.canon_all {Γ : Ctx s} (wf : Γ.WF) {x : BVar s .var} {ws : List (Wrap s)}
    {S : Ty s} {T : Ty (s,x)} (h : VTy Γ ⟨x, ws⟩ (.all S T)) :
    (ws = [] ∧ Γ.lookup x = .all S T) ∨
    (∃ c d ws' S1 T1, ws = .all c d :: ws' ∧ VTy Γ ⟨x, ws'⟩ (.all S1 T1) ∧
      CoTy Γ CoEnv.empty none c S S1 ∧ CoTy (Γ.cons S false) CoEnv.empty.weaken none d T1 T) := by
  cases h with
  | self h => have := ResStar.normal h (fun _ r => by cases r); exact .inl ⟨rfl, this.symm⟩
  | comp hl hc h =>
      have := ResStar.normal h (fun _ r => by cases r); subst this
      cases hc.record (comp_record wf hl)
  | wrap hv hw h =>
      have := ResStar.normal h (fun _ r => by cases r); subst this
      cases hw with | all hc hd => exact .inr ⟨_, _, _, _, _, rfl, hv, hc, hd⟩
  | top h => have := ResStar.normal h (fun _ r => by cases r); cases this
  | sealed _ _ _ _ h => have := ResStar.normal h (fun _ r => by cases r); cases this

theorem VTy.canon_typ {Γ : Ctx s} (wf : Γ.WF) {x : BVar s .var} {ws : List (Wrap s)}
    {A : Label} {S T : Ty s} (h : VTy Γ ⟨x, ws⟩ (.typ A S T)) :
    (ws = [] ∧ ∃ T0 U, Γ.lookup x = .mu T0 ∧ member T0 A = some U ∧
      S = U.substVar x ∧ T = U.substVar x) ∨
    (∃ c d ws' S1 T1, ws = .typ A c d :: ws' ∧ VTy Γ ⟨x, ws'⟩ (.typ A S1 T1) ∧
      CoTy Γ CoEnv.empty none c S S1 ∧ CoTy Γ CoEnv.empty none d T1 T) := by
  cases h with
  | self h =>
      have := ResStar.normal h (fun _ r => by cases r)
      rcases wf.lookup_cases this.symm with ⟨_, h, _⟩ | ⟨_, _, h⟩ <;> cases h
  | @comp x T0 C _ hl hc h =>
      have := ResStar.normal h (fun _ r => by cases r); subst this
      have hR := comp_record wf hl
      have hC := hc.record hR
      cases hC
      have hm := hc.member hR (A := A) (U := S) (by simp [member])
      rw [Ty.substVar, member_rename] at hm
      cases hm0 : member T0 A with
      | none => rw [hm0] at hm; cases hm
      | some U => rw [hm0] at hm; cases hm; exact .inl ⟨rfl, T0, U, hl, hm0, rfl, rfl⟩
  | wrap hv hw h =>
      have := ResStar.normal h (fun _ r => by cases r); subst this
      cases hw with | typ hc hd => exact .inr ⟨_, _, _, _, _, rfl, hv, hc, hd⟩
  | top h => have := ResStar.normal h (fun _ r => by cases r); cases this
  | sealed _ _ _ _ h => have := ResStar.normal h (fun _ r => by cases r); cases this

theorem EvTy.preservation {Γ : Ctx s} (wf : Γ.WF) {D : BVar s .var → Label → Prop}
    {e e' : Ev s} (st : Step D e e') {T : Ty s} (h : EvTy Γ e T) :
    EvTy Γ e' T ∧ e'.loc = e.loc := by
  induction st generalizing T with
  | appCtx _ ih =>
      cases h with | app he hc => obtain ⟨he', hl⟩ := ih he; rw [← hl] at hc; exact ⟨.app he' hc, hl⟩
  | upSubj _ ih =>
      cases h with | up he hev hloc => obtain ⟨he', hl⟩ := ih he; exact ⟨.up he' hev hloc, hl⟩
  | upEv _ ih =>
      cases h with | up he hev hloc => obtain ⟨hev', hl⟩ := ih hev; exact ⟨.up he hev' (hl.trans hloc), rfl⟩
  | downSubj _ ih =>
      cases h with | down he hev hloc => obtain ⟨he', hl⟩ := ih he; exact ⟨.down he' hev hloc, hl⟩
  | downEv _ ih =>
      cases h with | down he hev hloc => obtain ⟨hev', hl⟩ := ih hev; exact ⟨.down he hev' (hl.trans hloc), rfl⟩
  | boxSubj _ ih =>
      cases h with
      | box he hc hev hloc =>
          obtain ⟨he', hl⟩ := ih he; rw [← hl] at hc; exact ⟨.box he' hc hev hloc, hl⟩
  | boxEv _ ih =>
      cases h with
      | box he hc hev hloc =>
          obtain ⟨hev', hl⟩ := ih hev; exact ⟨.box he hc hev' (hl.trans hloc), rfl⟩
  | id => cases h with | app he hc => cases hc; exact ⟨he, rfl⟩
  | top => cases h with | app _ hc => cases hc; exact ⟨.ret (.top .refl), rfl⟩
  | unfold =>
      cases h with
      | app he hc =>
          cases hc; cases he with
          | ret hv => exact ⟨.ret (hv.fwd wf .mu (fun _ _ _ _ _ h => by cases h)), rfl⟩
  | fold =>
      cases h with | app he hc => cases hc; cases he with | ret hv => exact ⟨.ret (hv.back .mu), rfl⟩
  | seq => cases h with | app he hc => cases hc with | seq h1 h2 => exact ⟨.app (.app he h1) h2, rfl⟩
  | andLPair =>
      cases h with
      | app he hc =>
          cases hc with
          | andL hc' =>
              cases he with
              | ret hv =>
                  cases hv with
                  | wrap hv' hw hr =>
                      have := ResStar.normal hr (fun _ r => by cases r); subst this
                      cases hw with | pair h1 _ => exact ⟨.app (.app (.ret hv') h1) hc', rfl⟩
  | andLOther hne =>
      cases h with
      | app he hc =>
          cases hc with | andL hc' => cases he with | ret hv => exact ⟨.app (.ret (hv.proj wf hne).1) hc', rfl⟩
  | andRPair =>
      cases h with
      | app he hc =>
          cases hc with
          | andR hc' =>
              cases he with
              | ret hv =>
                  cases hv with
                  | wrap hv' hw hr =>
                      have := ResStar.normal hr (fun _ r => by cases r); subst this
                      cases hw with | pair _ h2 => exact ⟨.app (.app (.ret hv') h2) hc', rfl⟩
  | andROther hne =>
      cases h with
      | app he hc =>
          cases hc with | andR hc' => cases he with | ret hv => exact ⟨.app (.ret (hv.proj wf hne).2) hc', rfl⟩
  | pair =>
      cases h with | app he hc => cases hc with | pair h1 h2 => cases he with | ret hv =>
        exact ⟨.ret (.wrap hv (.pair h1 h2) .refl), rfl⟩
  | fld =>
      cases h with | app he hc => cases hc with | fld h1 => cases he with | ret hv =>
        exact ⟨.ret (.wrap hv (.fld h1) .refl), rfl⟩
  | typ =>
      cases h with | app he hc => cases hc with | typ h1 h2 => cases he with | ret hv =>
        exact ⟨.ret (.wrap hv (.typ h1 h2) .refl), rfl⟩
  | all =>
      cases h with | app he hc => cases hc with | all h1 h2 => cases he with | ret hv =>
        exact ⟨.ret (.wrap hv (.all h1 h2) .refl), rfl⟩
  | upStart =>
      cases h with | app he hc => cases hc with | up hk => exact ⟨.up he (.app (.ret (.self .refl)) hk) rfl, rfl⟩
  | downStart =>
      cases h with | app he hc => cases hc with | down hk => exact ⟨.down he (.app (.ret (.self .refl)) hk) rfl, rfl⟩
  | boxStart =>
      cases h with
      | app he hc =>
          cases hc with
          | boxDown hk hc' => exact ⟨.box he hc' (.app (.ret (.self .refl)) hk) rfl, rfl⟩
  | upObj _ hg =>
      cases h with
      | up he hev hloc =>
          cases he with | ret hv => cases hev with | ret hv' =>
            simp only [Ev.loc] at hloc; subst hloc
            rcases VTy.canon_typ wf hv' with ⟨_, _, _, hl', hm', -, rfl⟩ | ⟨_, _, _, _, _, h, -⟩
            · refine ⟨.ret (hv.fwd wf (.sel hl' hm') ?_), rfl⟩
              intro y' A' c' ws' hw heq
              cases heq
              exact hg c' ws' hw
            · cases h
  | upSeal =>
      cases h with
      | up he hev hloc =>
          cases he with | ret hv => cases hev with | ret hv' =>
            simp only [Ev.loc] at hloc; subst hloc
            rcases VTy.canon_typ wf hv' with ⟨_, _, _, hl', hm', -, rfl⟩ | ⟨_, _, _, _, _, h, -⟩
            · cases hv with
              | wrap _ hw _ => cases hw
              | sealed hv0 hc hl hm _ =>
                  rw [hl] at hl'; cases hl'; rw [hm] at hm'; cases hm'
                  exact ⟨.app (.ret hv0) hc, rfl⟩
            · cases h
  | upTyp =>
      cases h with
      | up he hev hloc =>
          cases he with | ret hv => cases hev with | ret hv' =>
            simp only [Ev.loc] at hloc; subst hloc
            rcases VTy.canon_typ wf hv' with ⟨h, -⟩ | ⟨_, _, _, _, _, h, hv'', _, hd⟩
            · cases h
            · cases h; exact ⟨.app (.up (.ret hv) (.ret hv'') rfl) (hd.anySubject _), rfl⟩
  | downObj _ =>
      cases h with
      | down he hev hloc =>
          cases he with | ret hv => cases hev with | ret hv' =>
            simp only [Ev.loc] at hloc; subst hloc
            rcases VTy.canon_typ wf hv' with ⟨_, _, _, hl', hm', rfl, -⟩ | ⟨_, _, _, _, _, h, -⟩
            · exact ⟨.ret (hv.back (.sel hl' hm')), rfl⟩
            · cases h
  | downTyp =>
      cases h with
      | down he hev hloc =>
          cases he with | ret hv => cases hev with | ret hv' =>
            simp only [Ev.loc] at hloc; subst hloc
            rcases VTy.canon_typ wf hv' with ⟨h, -⟩ | ⟨_, _, _, _, _, h, hv'', hc, _⟩
            · cases h
            · cases h; exact ⟨.down (.app (.ret hv) (hc.anySubject _)) (.ret hv'') rfl, rfl⟩
  | boxObj _ =>
      cases h with
      | box he hc hev hloc =>
          cases he with | ret hv => cases hev with | ret hv' =>
            simp only [Ev.loc] at hloc; subst hloc
            rcases VTy.canon_typ wf hv' with ⟨_, _, _, hl, hm, rfl, -⟩ | ⟨_, _, _, _, _, h, -⟩
            · exact ⟨.ret (.sealed hv hc hl hm .refl), rfl⟩
            · cases h
  | boxTyp =>
      cases h with
      | box he hc hev hloc =>
          cases hev with | ret hv' =>
            simp only [Ev.loc] at hloc; subst hloc
            rcases VTy.canon_typ wf hv' with ⟨h, -⟩ | ⟨_, _, _, _, _, h, hv'', hc', _⟩
            · cases h
            · cases h; exact ⟨.box he (.seq hc (hc'.anySubject _)) (.ret hv'') rfl, rfl⟩
  | fix _ =>
      cases h with | app he hc => exact ⟨.app he hc.unfoldFix, rfl⟩

theorem EvTy.progress {Γ : Ctx s} (wf : Γ.WF) {D : BVar s .var → Label → Prop}
    (hD : ∀ y A, Γ.Defines y A → D y A) {e : Ev s} {T : Ty s} (h : EvTy Γ e T) :
    (∃ w, e = .ret w) ∨ ∃ e', Step D e e' := by
  induction h with
  | ret => exact .inl ⟨_, rfl⟩
  | app he hc ih =>
      right
      rcases ih with ⟨⟨x, ws⟩, rfl⟩ | ⟨e', st⟩
      · cases hc with
        | id => exact ⟨_, .id⟩
        | top => exact ⟨_, .top⟩
        | bot => cases he with | ret hv => exact absurd hv (VTy.no_bot wf)
        | seq => exact ⟨_, .seq⟩
        | unfold => exact ⟨_, .unfold⟩
        | fold => exact ⟨_, .fold⟩
        | andL =>
            cases ws with
            | nil => exact ⟨_, .andLOther (fun _ _ _ h => nomatch h)⟩
            | cons k ws' =>
                cases k with
                | pair _ _ => exact ⟨_, .andLPair⟩
                | _ => exact ⟨_, .andLOther (fun _ _ _ h => nomatch h)⟩
        | andR =>
            cases ws with
            | nil => exact ⟨_, .andROther (fun _ _ _ h => nomatch h)⟩
            | cons k ws' =>
                cases k with
                | pair _ _ => exact ⟨_, .andRPair⟩
                | _ => exact ⟨_, .andROther (fun _ _ _ h => nomatch h)⟩
        | pair => exact ⟨_, .pair⟩
        | fld => exact ⟨_, .fld⟩
        | typ => exact ⟨_, .typ⟩
        | all => exact ⟨_, .all⟩
        | up => exact ⟨_, .upStart⟩
        | down => exact ⟨_, .downStart⟩
        | boxDown => exact ⟨_, .boxStart⟩
        | cvar => rename_i i _ _; exact Fin.elim0 i
        | fix hp _ _ => exact ⟨_, .fix (ProdSpine_imp_SpineSafe _ hp)⟩
      · exact ⟨_, .appCtx st⟩
  | @up _ y A _ _ _ _ hev _ ih1 ih2 =>
      right
      rcases ih1 with ⟨⟨x, ws⟩, rfl⟩ | ⟨e', st⟩
      · rcases ih2 with ⟨⟨y', wsy⟩, rfl⟩ | ⟨ev', st⟩
        · cases hev with
          | ret hv =>
              rcases VTy.canon_typ wf hv with ⟨rfl, _, _, hl, hm, -, -⟩ | ⟨_, _, _, _, _, rfl, -⟩
              · have hDy := hD _ _ ⟨_, _, hl, hm⟩
                cases ws with
                | nil => exact ⟨_, .upObj hDy (fun _ _ h => nomatch h)⟩
                | cons k ws' =>
                    cases k with
                    | sealed y1 A1 c =>
                        cases decEq y1 y' with
                        | isTrue h1 =>
                            subst h1
                            cases decEq A1 A with
                            | isTrue h2 => subst h2; exact ⟨_, .upSeal⟩
                            | isFalse h2 =>
                                exact ⟨_, .upObj hDy (fun _ _ h => by cases h; exact h2 rfl)⟩
                        | isFalse h1 =>
                            exact ⟨_, .upObj hDy (fun _ _ h => by cases h; exact h1 rfl)⟩
                    | fld _ _ => exact ⟨_, .upObj hDy (fun _ _ h => nomatch h)⟩
                    | typ _ _ _ => exact ⟨_, .upObj hDy (fun _ _ h => nomatch h)⟩
                    | all _ _ => exact ⟨_, .upObj hDy (fun _ _ h => nomatch h)⟩
                    | pair _ _ => exact ⟨_, .upObj hDy (fun _ _ h => nomatch h)⟩
              · exact ⟨_, .upTyp⟩
        · exact ⟨_, .upEv st⟩
      · exact ⟨_, .upSubj st⟩
  | down _ hev _ ih1 ih2 =>
      right
      rcases ih1 with ⟨w, rfl⟩ | ⟨e', st⟩
      · rcases ih2 with ⟨⟨y, ws⟩, rfl⟩ | ⟨ev', st⟩
        · cases hev with
          | ret hv =>
              rcases VTy.canon_typ wf hv with ⟨rfl, _, _, hl, hm, -, -⟩ | ⟨_, _, _, _, _, rfl, -⟩
              · exact ⟨_, .downObj (hD _ _ ⟨_, _, hl, hm⟩)⟩
              · exact ⟨_, .downTyp⟩
        · exact ⟨_, .downEv st⟩
      · exact ⟨_, .downSubj st⟩
  | box _ _ hev _ ih1 ih2 =>
      right
      rcases ih1 with ⟨⟨x, ws⟩, rfl⟩ | ⟨e', st⟩
      · rcases ih2 with ⟨⟨y, wsy⟩, rfl⟩ | ⟨ev', st⟩
        · cases hev with
          | ret hv =>
              rcases VTy.canon_typ wf hv with ⟨rfl, _, _, hl, hm, -, -⟩ | ⟨_, _, _, _, _, rfl, -⟩
              · exact ⟨_, .boxObj (hD _ _ ⟨_, _, hl, hm⟩)⟩
              · exact ⟨_, .boxTyp⟩
        · exact ⟨_, .boxEv st⟩
      · exact ⟨_, .boxSubj st⟩

inductive Steps (D : BVar s .var → Label → Prop) : Ev s → Ev s → Prop where
  | refl : Steps D e e
  | step : Step D e e1 → Steps D e1 e2 → Steps D e e2

theorem EvTy.eval {Γ : Ctx s} (wf : Γ.WF) {D : BVar s .var → Label → Prop}
    (hD : ∀ y A, Γ.Defines y A → D y A) {e : Ev s} {T : Ty s} (h : EvTy Γ e T) :
    ∃ w, Steps D e (.ret w) ∧ VTy Γ w T ∧ w.loc = e.loc := by
  induction (Step.wf D).apply e generalizing T with
  | intro e _ ih =>
      rcases EvTy.progress wf hD h with ⟨w, rfl⟩ | ⟨e', st⟩
      · cases h with | ret hv => exact ⟨w, .refl, hv, rfl⟩
      · obtain ⟨h', hloc⟩ := EvTy.preservation wf st h
        obtain ⟨w, hs, hv, hloc'⟩ := ih e' st h'
        exact ⟨w, .step st hs, hv, hloc'.trans hloc⟩


theorem VTy.canon_fld {Γ : Ctx s} (wf : Γ.WF) {x : BVar s .var} {ws : List (Wrap s)}
    {a : Label} {T : Ty s} (h : VTy Γ ⟨x, ws⟩ (.fld a T)) :
    (ws = [] ∧ ∃ T0, Γ.lookup x = .mu T0 ∧ Comp (T0.substVar x) (.fld a T)) ∨
    (∃ c ws' T1, ws = .fld a c :: ws' ∧ VTy Γ ⟨x, ws'⟩ (.fld a T1) ∧
      CoTy Γ CoEnv.empty none c T1 T) := by
  cases h with
  | self h =>
      have := ResStar.normal h (fun _ r => by cases r)
      rcases wf.lookup_cases this.symm with ⟨_, h, _⟩ | ⟨_, _, h⟩ <;> cases h
  | comp hl hc h =>
      have := ResStar.normal h (fun _ r => by cases r); subst this
      exact .inl ⟨rfl, _, hl, hc⟩
  | wrap hv hw h =>
      have := ResStar.normal h (fun _ r => by cases r); subst this
      cases hw with | fld hc => exact .inr ⟨_, _, _, rfl, hv, hc⟩
  | top h => have := ResStar.normal h (fun _ r => by cases r); cases this
  | sealed _ _ _ _ h => have := ResStar.normal h (fun _ r => by cases r); cases this


end CoDotFix

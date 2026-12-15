import Coercions.Direct.Archive.CoDotFix.Examples

/-!
# A computable, proved-sound evaluator for the `CoDotFix` (Tier 2) abstract machine

* `Ev.step?` decides one `Step σ.Defines` step of the coercion evaluator,
* `State.step?` decides one `MStep` of the machine,
* `State.run` iterates `State.step?` under fuel, `State.steps` counts the steps taken,
* `State.isFinal` decides `State.Final`.

All functions are structurally recursive, so the kernel reduces them; every
`some` answer is justified by the corresponding rule (`*_sound`).
-/

namespace CoDotFix

open FCdot (Kind Sig BVar Rename Label)
open DotMNF (Ty Path)

/-! ## Deciding `Store.Defines` -/

/-- Bool test for `σ.Defines y A`. -/
def Store.definesB (σ : Store s) (y : BVar s .var) (A : Label) : Bool :=
  match σ.lookup y with
  | .obj d => (d.lookupTyp A).isSome
  | .lam _ _ => false

theorem Store.definesB_sound {σ : Store s} {y : BVar s .var} {A : Label}
    (h : σ.definesB y A = true) : σ.Defines y A := by
  unfold Store.definesB at h
  split at h
  · rename_i d hd
    cases hl : d.lookupTyp A with
    | none => rw [hl] at h; cases h
    | some U => exact ⟨d, U, hd, hl⟩
  · cases h

/-! ## One step of the coercion evaluator -/

/-- `some w` iff the evaluation is a returned view. -/
def Ev.retView? : Ev s → Option (View s)
  | .ret w => some w
  | _ => none

theorem Ev.retView?_some {e : Ev s} {w : View s} (h : e.retView? = some w) : e = .ret w := by
  cases e with
  | ret w' => cases h; rfl
  | _ => cases h

/-- One step of a coercion applied to a returned view. -/
def Ev.stepCo : View s → Co s 0 → Option (Ev s)
  | w, .id => some (.ret w)
  | ⟨x, _⟩, .top => some (.ret ⟨x, []⟩)
  | _, .bot => none
  | w, .seq c d => some (.app (.app (.ret w) c) d)
  | w, .unfold => some (.ret w)
  | w, .fold => some (.ret w)
  | ⟨x, ws⟩, .andL c =>
      match ws with
      | .pair c1 _ :: ws' => some (.app (.app (.ret ⟨x, ws'⟩) c1) c)
      | _ => some (.app (.ret ⟨x, ws⟩) c)
  | ⟨x, ws⟩, .andR c =>
      match ws with
      | .pair _ c2 :: ws' => some (.app (.app (.ret ⟨x, ws'⟩) c2) c)
      | _ => some (.app (.ret ⟨x, ws⟩) c)
  | ⟨x, ws⟩, .pair c d => some (.ret ⟨x, .pair c d :: ws⟩)
  | ⟨x, ws⟩, .fld a c => some (.ret ⟨x, .fld a c :: ws⟩)
  | ⟨x, ws⟩, .typ A c d => some (.ret ⟨x, .typ A c d :: ws⟩)
  | ⟨x, ws⟩, .all c d => some (.ret ⟨x, .all c d :: ws⟩)
  | w, .up y A k => some (.up (.ret w) A (.app (.ret ⟨y, []⟩) k))
  | w, .down y A k => some (.down (.ret w) A (.app (.ret ⟨y, []⟩) k))
  | w, .boxDown y A k c => some (.box (.ret w) A c (.app (.ret ⟨y, []⟩) k))
  | _, .cvar i => i.elim0
  | w, .fix c => cond (SpineSafe c) (some (.app (.ret w) (c.subst0 (.fix c)))) none

/-- Does `w` carry a seal at exactly `y.A` on top? Returns the unsealed rest and the coercion. -/
def View.sealedAt? : View s → BVar s .var → Label → Option (List (Wrap s) × Co s 0)
  | ⟨_, .sealed y' A' c :: ws⟩, y, A => if y' = y ∧ A' = A then some (ws, c) else none
  | _, _, _ => none

theorem View.sealedAt?_some {w : View s} {y : BVar s .var} {A : Label} {ws : List (Wrap s)}
    {c : Co s 0} (h : w.sealedAt? y A = some (ws, c)) : w = ⟨w.loc, .sealed y A c :: ws⟩ := by
  obtain ⟨x, wws⟩ := w
  cases wws with
  | nil => simp [View.sealedAt?] at h
  | cons k ws0 =>
      cases k with
      | sealed y' A' c' =>
          simp only [View.sealedAt?] at h
          split at h
          · rename_i hh; obtain ⟨rfl, rfl⟩ := hh; cases h; rfl
          · cases h
      | fld _ _ | typ _ _ _ | all _ _ | pair _ _ => simp [View.sealedAt?] at h

theorem View.sealedAt?_none {w : View s} {y : BVar s .var} {A : Label}
    (h : w.sealedAt? y A = none) : ∀ c ws', w.ws ≠ .sealed y A c :: ws' := by
  intro c ws' he
  obtain ⟨x, wws⟩ := w
  simp only at he
  subst he
  simp [View.sealedAt?] at h

/-- `up (ret w) A ev` once `ev` has returned. -/
def Ev.stepUp (σ : Store s) (w : View s) (A : Label) : View s → Option (Ev s)
  | ⟨y, []⟩ =>
      match w.sealedAt? y A with
      | some (ws, c) => some (.app (.ret ⟨w.loc, ws⟩) c)
      | none => cond (σ.definesB y A) (some (.ret w)) none
  | ⟨y, .typ A' _ d :: ws⟩ => if A' = A then some (.app (.up (.ret w) A (.ret ⟨y, ws⟩)) d) else none
  | _ => none

/-- `down (ret w) A ev` once `ev` has returned. -/
def Ev.stepDown (σ : Store s) (w : View s) (A : Label) : View s → Option (Ev s)
  | ⟨y, []⟩ => cond (σ.definesB y A) (some (.ret w)) none
  | ⟨y, .typ A' c _ :: ws⟩ =>
      if A' = A then some (.down (.app (.ret w) c) A (.ret ⟨y, ws⟩)) else none
  | _ => none

/-- `box (ret w) A c ev` once `ev` has returned. -/
def Ev.stepBox (σ : Store s) (w : View s) (A : Label) (c : Co s 0) : View s → Option (Ev s)
  | ⟨y, []⟩ => cond (σ.definesB y A) (some (.ret ⟨w.loc, .sealed y A c :: w.ws⟩)) none
  | ⟨y, .typ A' c' _ :: ws⟩ =>
      if A' = A then some (.box (.ret w) A (.seq c c') (.ret ⟨y, ws⟩)) else none
  | _ => none

/-- One step of `Step σ.Defines`, computed. -/
def Ev.step? (σ : Store s) : Ev s → Option (Ev s)
  | .ret _ => none
  | .app e c =>
      match e.retView? with
      | some w => Ev.stepCo w c
      | none => (e.step? σ).map (fun e' => .app e' c)
  | .up e A ev =>
      match e.retView? with
      | some w =>
          match ev.retView? with
          | some v => Ev.stepUp σ w A v
          | none => (ev.step? σ).map (fun ev' => .up (.ret w) A ev')
      | none => (e.step? σ).map (fun e' => .up e' A ev)
  | .down e A ev =>
      match e.retView? with
      | some w =>
          match ev.retView? with
          | some v => Ev.stepDown σ w A v
          | none => (ev.step? σ).map (fun ev' => .down (.ret w) A ev')
      | none => (e.step? σ).map (fun e' => .down e' A ev)
  | .box e A c ev =>
      match e.retView? with
      | some w =>
          match ev.retView? with
          | some v => Ev.stepBox σ w A c v
          | none => (ev.step? σ).map (fun ev' => .box (.ret w) A c ev')
      | none => (e.step? σ).map (fun e' => .box e' A c ev)

theorem Ev.stepCo_sound {σ : Store s} {w : View s} {c : Co s 0} {e' : Ev s}
    (h : Ev.stepCo w c = some e') : Step σ.Defines (.app (.ret w) c) e' := by
  obtain ⟨x, ws⟩ := w
  cases c with
  | id => cases h; exact .id
  | top => cases h; exact .top
  | bot => cases h
  | seq c d => cases h; exact .seq
  | unfold => cases h; exact .unfold
  | fold => cases h; exact .fold
  | andL c =>
      simp only [Ev.stepCo] at h
      split at h
      · cases h; exact .andLPair
      · rename_i hne
        cases h
        exact .andLOther (fun c1 c2 ws' e => hne c1 c2 ws' e)
  | andR c =>
      simp only [Ev.stepCo] at h
      split at h
      · cases h; exact .andRPair
      · rename_i hne
        cases h
        exact .andROther (fun c1 c2 ws' e => hne c1 c2 ws' e)
  | pair c d => cases h; exact .pair
  | fld a c => cases h; exact .fld
  | typ A c d => cases h; exact .typ
  | all c d => cases h; exact .all
  | up y A k => cases h; exact .upStart
  | down y A k => cases h; exact .downStart
  | boxDown y A k c => cases h; exact .boxStart
  | cvar i => exact i.elim0
  | fix c =>
      simp only [Ev.stepCo] at h
      cases hs : SpineSafe c with
      | false => rw [hs] at h; cases h
      | true => rw [hs] at h; cases h; exact .fix hs

theorem Ev.stepUp_sound {σ : Store s} {w v : View s} {A : Label} {e' : Ev s}
    (h : Ev.stepUp σ w A v = some e') : Step σ.Defines (.up (.ret w) A (.ret v)) e' := by
  obtain ⟨y, ws⟩ := v
  cases ws with
  | nil =>
      simp only [Ev.stepUp] at h
      split at h
      · rename_i ws c hs
        cases h
        have hw := View.sealedAt?_some hs
        obtain ⟨x, wws⟩ := w
        simp only at hw
        cases hw
        exact .upSeal
      · rename_i hs
        cases hd : σ.definesB y A with
        | false => rw [hd] at h; cases h
        | true =>
            rw [hd] at h; cases h
            exact .upObj (Store.definesB_sound hd) (View.sealedAt?_none hs)
  | cons k ws =>
      cases k with
      | typ A' c d =>
          simp only [Ev.stepUp] at h
          split at h
          · rename_i hA; subst hA; cases h; exact .upTyp
          · cases h
      | fld _ _ | all _ _ | pair _ _ | sealed _ _ _ => simp [Ev.stepUp] at h

theorem Ev.stepDown_sound {σ : Store s} {w v : View s} {A : Label} {e' : Ev s}
    (h : Ev.stepDown σ w A v = some e') : Step σ.Defines (.down (.ret w) A (.ret v)) e' := by
  obtain ⟨y, ws⟩ := v
  cases ws with
  | nil =>
      simp only [Ev.stepDown] at h
      cases hd : σ.definesB y A with
      | false => rw [hd] at h; cases h
      | true => rw [hd] at h; cases h; exact .downObj (Store.definesB_sound hd)
  | cons k ws =>
      cases k with
      | typ A' c d =>
          simp only [Ev.stepDown] at h
          split at h
          · rename_i hA; subst hA; cases h; exact .downTyp
          · cases h
      | fld _ _ | all _ _ | pair _ _ | sealed _ _ _ => simp [Ev.stepDown] at h

theorem Ev.stepBox_sound {σ : Store s} {w v : View s} {A : Label} {c : Co s 0} {e' : Ev s}
    (h : Ev.stepBox σ w A c v = some e') : Step σ.Defines (.box (.ret w) A c (.ret v)) e' := by
  obtain ⟨y, ws⟩ := v
  obtain ⟨x, wws⟩ := w
  cases ws with
  | nil =>
      simp only [Ev.stepBox] at h
      cases hd : σ.definesB y A with
      | false => rw [hd] at h; cases h
      | true => rw [hd] at h; cases h; exact .boxObj (Store.definesB_sound hd)
  | cons k ws =>
      cases k with
      | typ A' c' d =>
          simp only [Ev.stepBox] at h
          split at h
          · rename_i hA; subst hA; cases h; exact .boxTyp
          · cases h
      | fld _ _ | all _ _ | pair _ _ | sealed _ _ _ => simp [Ev.stepBox] at h

theorem Ev.step?_sound {σ : Store s} : ∀ {e e' : Ev s}, e.step? σ = some e' → Step σ.Defines e e'
  | .ret _, _, h => by cases h
  | .app e c, e', h => by
      simp only [Ev.step?] at h
      split at h
      · rename_i w hw
        rw [Ev.retView?_some hw]
        exact Ev.stepCo_sound h
      · cases he : e.step? σ with
        | none => rw [he] at h; cases h
        | some e1 => rw [he] at h; cases h; exact .appCtx (Ev.step?_sound he)
  | .up e A ev, e', h => by
      simp only [Ev.step?] at h
      split at h
      · rename_i w hw
        rw [Ev.retView?_some hw]
        split at h
        · rename_i v hv
          rw [Ev.retView?_some hv]
          exact Ev.stepUp_sound h
        · cases he : ev.step? σ with
          | none => rw [he] at h; cases h
          | some e1 => rw [he] at h; cases h; exact .upEv (Ev.step?_sound he)
      · cases he : e.step? σ with
        | none => rw [he] at h; cases h
        | some e1 => rw [he] at h; cases h; exact .upSubj (Ev.step?_sound he)
  | .down e A ev, e', h => by
      simp only [Ev.step?] at h
      split at h
      · rename_i w hw
        rw [Ev.retView?_some hw]
        split at h
        · rename_i v hv
          rw [Ev.retView?_some hv]
          exact Ev.stepDown_sound h
        · cases he : ev.step? σ with
          | none => rw [he] at h; cases h
          | some e1 => rw [he] at h; cases h; exact .downEv (Ev.step?_sound he)
      · cases he : e.step? σ with
        | none => rw [he] at h; cases h
        | some e1 => rw [he] at h; cases h; exact .downSubj (Ev.step?_sound he)
  | .box e A c ev, e', h => by
      simp only [Ev.step?] at h
      split at h
      · rename_i w hw
        rw [Ev.retView?_some hw]
        split at h
        · rename_i v hv
          rw [Ev.retView?_some hv]
          exact Ev.stepBox_sound h
        · cases he : ev.step? σ with
          | none => rw [he] at h; cases h
          | some e1 => rw [he] at h; cases h; exact .boxEv (Ev.step?_sound he)
      · cases he : e.step? σ with
        | none => rw [he] at h; cases h
        | some e1 => rw [he] at h; cases h; exact .boxSubj (Ev.step?_sound he)

/-! ## Iterating the coercion evaluator -/

/-- Run `Step σ.Defines` under fuel, stopping when no step applies. -/
def Ev.run (σ : Store s) : Nat → Ev s → Ev s
  | 0, e => e
  | n + 1, e =>
      match e.step? σ with
      | some e' => Ev.run σ n e'
      | none => e

/-- The number of steps `Ev.run` takes. -/
def Ev.nsteps (σ : Store s) : Nat → Ev s → Nat
  | 0, _ => 0
  | n + 1, e =>
      match e.step? σ with
      | some e' => Ev.nsteps σ n e' + 1
      | none => 0

theorem Ev.run_sound (σ : Store s) : ∀ (n : Nat) (e : Ev s), Steps σ.Defines e (Ev.run σ n e)
  | 0, _ => .refl
  | n + 1, e => by
      simp only [Ev.run]
      split
      · rename_i e' h; exact .step (Ev.step?_sound h) (Ev.run_sound σ n e')
      · exact .refl

/-- `e` is the returned view `⟨x, ws⟩` with no wrappers and location `x`. -/
def Ev.isRawAt (x : BVar s .var) : Ev s → Bool
  | .ret ⟨y, []⟩ => decide (y = x)
  | _ => false

theorem Ev.isRawAt_sound {x : BVar s .var} {e : Ev s} (h : e.isRawAt x = true) :
    e = .ret ⟨x, []⟩ := by
  match e, h with
  | .ret ⟨y, []⟩, h => simp only [Ev.isRawAt, decide_eq_true_eq] at h; subst h; rfl

/-! ## One machine step -/

/-- Machine step on a term in focus. -/
def State.stepTm (σ : Store s) : Cont s → Tm s → Option (Σ s', State s')
  | K, .let t u => some ⟨s, σ, .let u :: K, .tm t⟩
  | .let u :: K, .val v c => some ⟨(s,x), .cons σ v, Cont.weaken K, .tm (u.csubst (CoSub.narrow c))⟩
  | .co c :: K, .val v e => some ⟨s, σ, K, .tm (.val v (.seq e c.weaken))⟩
  | [], .val _ _ => none
  | .let u :: K, .ref y c => some ⟨s, σ, K, .tm (u.csubst (CoSub.inst y c))⟩
  | .co c :: K, .ref y e => some ⟨s, σ, K, .tm (.ref y (.seq e c))⟩
  | [], .ref _ _ => none
  | K, .cast t c => some ⟨s, σ, .co c :: K, .tm t⟩
  | K, .proj x c a => some ⟨s, σ, K, .sel (.app (.ret ⟨x, []⟩) c) a⟩
  | K, .app x c y d => some ⟨s, σ, K, .app (.app (.ret ⟨x, []⟩) c) y d⟩

/-- Machine step on a returned selection subject. -/
def State.stepSel (σ : Store s) (K : Cont s) (a : Label) : View s → Option (Σ s', State s')
  | ⟨y, []⟩ =>
      match σ.lookup y with
      | .obj d =>
          match d.lookupTrm a with
          | some t => some ⟨s, σ, K, .tm (t.csubst (CoSub.inst y .id))⟩
          | none => none
      | .lam _ _ => none
  | ⟨x, .fld a' c :: ws⟩ => if a' = a then some ⟨s, σ, .co c :: K, .sel (.ret ⟨x, ws⟩) a⟩ else none
  | _ => none

/-- Machine step on a returned application head. -/
def State.stepApp (σ : Store s) (K : Cont s) (z : BVar s .var) (e : Co s 0) :
    View s → Option (Σ s', State s')
  | ⟨f, []⟩ =>
      match σ.lookup f with
      | .lam _ t => some ⟨s, σ, K, .tm (t.csubst (CoSub.inst z e))⟩
      | .obj _ => none
  | ⟨f, .all c d :: ws⟩ =>
      some ⟨s, σ, .co (d.csubst (CoSub.inst z e)) :: K, .app (.ret ⟨f, ws⟩) z (.seq e c)⟩
  | _ => none

/-- One step of `MStep`, computed. -/
def State.step? : State s → Option (Σ s', State s')
  | ⟨σ, K, .tm t⟩ => State.stepTm σ K t
  | ⟨σ, K, .sel e a⟩ =>
      match e.retView? with
      | some w => State.stepSel σ K a w
      | none => (e.step? σ).map (fun e' => ⟨s, σ, K, .sel e' a⟩)
  | ⟨σ, K, .app e z d⟩ =>
      match e.retView? with
      | some w => State.stepApp σ K z d w
      | none => (e.step? σ).map (fun e' => ⟨s, σ, K, .app e' z d⟩)

theorem State.stepTm_sound {σ : Store s} {K : Cont s} {t : Tm s} {s' : Sig} {st' : State s'}
    (h : State.stepTm σ K t = some ⟨s', st'⟩) : MStep ⟨σ, K, .tm t⟩ st' := by
  cases t with
  | «let» t u => cases h; exact .letPush
  | cast t c => cases h; exact .castPush
  | proj x c a => cases h; exact .focusSel
  | app x c y d => cases h; exact .focusApp
  | val v c =>
      cases K with
      | nil => cases h
      | cons f K => cases f with
        | «let» u => cases h; exact .alloc
        | co c' => cases h; exact .coVal
  | ref y c =>
      cases K with
      | nil => cases h
      | cons f K => cases f with
        | «let» u => cases h; exact .letRef
        | co c' => cases h; exact .coRef

theorem State.stepSel_sound {σ : Store s} {K : Cont s} {a : Label} {w : View s}
    {s' : Sig} {st' : State s'}
    (h : State.stepSel σ K a w = some ⟨s', st'⟩) : MStep ⟨σ, K, .sel (.ret w) a⟩ st' := by
  obtain ⟨y, ws⟩ := w
  cases ws with
  | nil =>
      simp only [State.stepSel] at h
      split at h
      · rename_i d hd
        split at h
        · rename_i t ht
          cases h; exact .select hd ht
        · cases h
      · cases h
  | cons k ws =>
      cases k with
      | fld a' c =>
          simp only [State.stepSel] at h
          split at h
          · rename_i ha; subst ha; cases h; exact .peelSel
          · cases h
      | typ _ _ _ | all _ _ | pair _ _ | sealed _ _ _ => simp [State.stepSel] at h

theorem State.stepApp_sound {σ : Store s} {K : Cont s} {z : BVar s .var} {e : Co s 0}
    {w : View s} {s' : Sig} {st' : State s'}
    (h : State.stepApp σ K z e w = some ⟨s', st'⟩) : MStep ⟨σ, K, .app (.ret w) z e⟩ st' := by
  obtain ⟨f, ws⟩ := w
  cases ws with
  | nil =>
      simp only [State.stepApp] at h
      split at h
      · rename_i S t hf
        cases h; exact .beta hf
      · cases h
  | cons k ws =>
      cases k with
      | all c d => cases h; exact .peelApp
      | typ _ _ _ | fld _ _ | pair _ _ | sealed _ _ _ => simp [State.stepApp] at h

theorem State.step?_sound {st : State s} {s' : Sig} {st' : State s'}
    (h : st.step? = some ⟨s', st'⟩) : MStep st st' := by
  obtain ⟨σ, K, r⟩ := st
  cases r with
  | tm t => exact State.stepTm_sound h
  | sel e a =>
      simp only [State.step?] at h
      split at h
      · rename_i w hw
        rw [Ev.retView?_some hw]
        exact State.stepSel_sound h
      · cases he : e.step? σ with
        | none => rw [he] at h; cases h
        | some e1 => rw [he] at h; cases h; exact .evSel (Ev.step?_sound he)
  | app e z d =>
      simp only [State.step?] at h
      split at h
      · rename_i w hw
        rw [Ev.retView?_some hw]
        exact State.stepApp_sound h
      · cases he : e.step? σ with
        | none => rw [he] at h; cases h
        | some e1 => rw [he] at h; cases h; exact .evApp (Ev.step?_sound he)

/-! ## Fuel-driven runner, step counter, and the final-state test -/

theorem MSteps.head {st : State s} {st' : State s'} {st'' : State s''}
    (h1 : MStep st st') : MSteps st' st'' → MSteps st st''
  | .refl => .tail .refl h1
  | .tail h2 h => .tail (MSteps.head h1 h2) h

/-- Run at most `n` machine steps; stop early when no step applies. -/
def State.run : Nat → State s → Σ s', State s'
  | 0, st => ⟨s, st⟩
  | n + 1, st =>
      match st.step? with
      | some ⟨_, st'⟩ => State.run n st'
      | none => ⟨s, st⟩

/-- The number of steps `State.run n` takes. -/
def State.steps : Nat → State s → Nat
  | 0, _ => 0
  | n + 1, st =>
      match st.step? with
      | some ⟨_, st'⟩ => State.steps n st' + 1
      | none => 0

theorem State.run_sound : ∀ (n : Nat) {s : Sig} (st : State s), MSteps st (st.run n).2
  | 0, _, _ => .refl
  | n + 1, _, st => by
      simp only [State.run]
      split
      · rename_i s1 st1 h
        exact MSteps.head (State.step?_sound h) (State.run_sound n st1)
      · exact .refl

def State.isFinal (st : State s) : Bool :=
  match st.K, st.t with
  | [], .tm (.ref _ _) => true
  | [], .tm (.val _ _) => true
  | _, _ => false

theorem State.isFinal_sound {st : State s} (h : st.isFinal = true) : st.Final := by
  obtain ⟨σ, K, r⟩ := st
  cases K with
  | cons _ _ => simp [State.isFinal] at h
  | nil =>
      refine ⟨rfl, ?_⟩
      cases r with
      | tm t =>
          cases t with
          | ref y c => exact .inl ⟨y, c, rfl⟩
          | val v c => exact .inr ⟨v, c, rfl⟩
          | _ => simp [State.isFinal] at h
      | _ => simp [State.isFinal] at h

/-- A run that ends in a final state is a witnessed terminating execution. -/
theorem State.run_final {st : State s} {n : Nat} (h : (st.run n).2.isFinal = true) :
    ∃ (s' : Sig) (st' : State s'), MSteps st st' ∧ st'.Final :=
  ⟨_, _, State.run_sound n st, State.isFinal_sound h⟩

/-! ## Reading off the result location -/

/-- De Bruijn index of a variable (newest = 0). -/
def _root_.FCdot.BVar.idx : BVar s k → Nat
  | .here => 0
  | .there y => y.idx + 1

/-- Position of a store location counted from the oldest allocation (oldest = 0).
Store locations are never reordered, so this names an allocation independently of
how many allocations follow it. -/
def _root_.FCdot.BVar.fromBottom (y : BVar s k) : Nat := s.length - 1 - y.idx

/-- The state is final and returns a reference to the `i`-th allocation. -/
def State.returnsLoc (st : State s) (i : Nat) : Bool :=
  match st.K, st.t with
  | [], .tm (.ref y _) => y.fromBottom == i
  | _, _ => false

theorem State.returnsLoc_sound {st : State s} {i : Nat} (h : st.returnsLoc i = true) :
    st.Final ∧ ∃ y c, st.t = .tm (.ref y c) ∧ y.fromBottom = i := by
  obtain ⟨σ, K, r⟩ := st
  cases K with
  | cons _ _ => simp [State.returnsLoc] at h
  | nil =>
      cases r with
      | tm t =>
          cases t with
          | ref y c =>
              have hy : y.fromBottom = i := by simpa [State.returnsLoc] using h
              exact ⟨⟨rfl, .inl ⟨y, c, rfl⟩⟩, y, c, rfl, hy⟩
          | _ => simp [State.returnsLoc] at h
      | _ => simp [State.returnsLoc] at h

/-! ## Smoke test: `ChurchBoolProg.prog` -/

namespace RunSmoke

def init : State [] := ⟨.nil, [], .tm ChurchBoolProg.prog⟩

/-- The template program takes exactly 77 machine steps. -/
theorem prog_steps : State.steps 1000 init = 77 := by decide +kernel

theorem prog_runs :
    ∃ (s' : Sig) (st : State s'), MSteps (⟨.nil, [], .tm ChurchBoolProg.prog⟩ : State []) st ∧ st.Final :=
  State.run_final (n := 77) (by decide +kernel)

end RunSmoke

end CoDotFix

import Coercions.Direct.CoPDotSimp.Eval

/-!
# Constructive `< ω^ω` Termination for `CoPDotSimp`

Proves unconditional termination of `Step : Co s 0 → Co s 0 → Prop` via the constructive
lexicographic measure `(c.epoly, c.poly, c.size)` where `epoly, poly < ω^ω` (`PolyLt`).
Combined with `Step.preservation` and `Step.progress` from `Eval.lean`, yields
`CoTy.normalizes`: every closed well-typed path coercion reduces in finitely many steps to
a well-typed normal form.
-/

namespace CoPDotSimp

open Paths.FCdot (Kind Sig BVar Rename Label Path PathSubst)
open CoPDotFix (Ty Dec)

/-! ## 1. Extra `Poly` lemmas -/

theorem PolyLt.not_lt_zero {p : List Nat} (h : PolyLt p []) : False := by
  obtain ⟨k, hk, _⟩ := h
  simp only [List.getD_nil] at hk
  exact Nat.not_lt_zero _ hk

theorem PolyLe.zero_of_le_zero {p : List Nat} (h : PolyLe p []) : PolyEq p [] := by
  rcases h with h | h
  · exact (PolyLt.not_lt_zero h).elim
  · exact h

theorem PolyLt.of_bound2 {p : List Nat} (hb : PolyBound 2 p) : PolyLt p [0, 0, 1] := by
  refine ⟨2, ?_, fun j hj => ?_⟩
  · rw [hb 2 (Nat.le_refl 2)]; decide
  · rw [hb j (by omega)]
    have : ([0, 0, 1] : List Nat).length ≤ j := by simp; omega
    exact (list_getD_eq_zero_of_ge [0, 0, 1] this).symm

theorem PolyBound.nil (n : Nat) : PolyBound n [] := fun _ _ => rfl

theorem PolyBound.one : PolyBound 2 [1] := fun j hj => by
  cases j with | zero => omega | succ j' => rfl

theorem PolyBound.omega : PolyBound 2 [0, 1] := fun j hj => by
  cases j with
  | zero => omega
  | succ j' => cases j' with | zero => omega | succ _ => rfl

theorem PolyBound.add {n : Nat} {p q : List Nat} (hp : PolyBound n p) (hq : PolyBound n q) :
    PolyBound n (Poly.add p q) := fun j hj => by
  rw [Poly.getD_add, hp j hj, hq j hj]

theorem PolyEq.shift2 {p q : List Nat} (h : PolyEq p q) :
    PolyEq (Poly.shift2 p) (Poly.shift2 q) := fun i => by
  cases i with
  | zero => rfl
  | succ i' =>
      cases i' with
      | zero => rfl
      | succ j => exact h j

theorem PolyEq.shift2_eq_shift (p : List Nat) : PolyEq (Poly.shift2 p) (Poly.shift 2 p) := fun i => by
  cases i with
  | zero => rfl
  | succ i' =>
      cases i' with
      | zero => rfl
      | succ j =>
          show p.getD j 0 = (if j + 2 < 2 then 0 else p.getD (j + 2 - 2) 0)
          simp; omega

theorem PolyEq.shift2_add (p q : List Nat) :
    PolyEq (Poly.shift2 (Poly.add p q)) (Poly.add (Poly.shift2 p) (Poly.shift2 q)) :=
  (PolyEq.shift2_eq_shift _).trans
    ((PolyEq.shift_add 2 p q).trans
      (PolyEq.add_congr (PolyEq.shift2_eq_shift p).symm (PolyEq.shift2_eq_shift q).symm))

theorem PolyLt.shift2 {p q : List Nat} (h : PolyLt p q) : PolyLt (Poly.shift2 p) (Poly.shift2 q) :=
  (h.shift 2).congr (PolyEq.shift2_eq_shift p).symm (PolyEq.shift2_eq_shift q).symm

theorem PolyLe.shift2 {p q : List Nat} (h : PolyLe p q) : PolyLe (Poly.shift2 p) (Poly.shift2 q) := by
  rcases h with h | h
  · exact .inl h.shift2
  · exact .inr h.shift2

theorem PolyLe.le_shift2 (p : List Nat) : PolyLe p (Poly.shift2 p) := by
  have h := PolyLe.le_shift_of_le (Nat.zero_le 2) p
  rcases h with h | h
  · exact .inl (h.congr (PolyEq.shift_zero p) (PolyEq.shift2_eq_shift p).symm)
  · exact .inr ((PolyEq.shift_zero p).symm.trans (h.trans (PolyEq.shift2_eq_shift p).symm))

theorem PolyLt.zero_lt_one : PolyLt [] [1] :=
  ⟨0, by decide, fun j hj => by cases j with | zero => omega | succ _ => rfl⟩

theorem PolyLt.zero_lt_shift_one (k : Nat) : PolyLt [] (Poly.shift k [1]) :=
  (PolyLt.zero_lt_one.shift k).congr (PolyEq.shift_nil k) (PolyEq.refl _)

theorem PolyLt.zero_lt_omega : PolyLt [] [0, 1] :=
  ⟨1, by decide, fun j hj => by
    cases j with
    | zero => omega
    | succ j' => cases j' with | zero => omega | succ _ => rfl⟩

theorem PolyLt.one_lt_two : PolyLt [1] [2] :=
  ⟨0, by decide, fun j hj => by cases j with | zero => omega | succ _ => rfl⟩

theorem PolyLe.congr {p1 p2 q1 q2 : List Nat}
    (hp : PolyEq p1 p2) (hq : PolyEq q1 q2) (h : PolyLe p1 q1) : PolyLe p2 q2 := by
  rcases h with h | h
  · exact .inl (h.congr hp hq)
  · exact .inr (hp.symm.trans (h.trans hq))

/-! ## 2. Lexicographic termination measure `(epoly, poly, size)` -/

mutual

def Co.elimShift : Co s n → Nat
  | .id | .var _ | .both _ _ | .distBoth _ _ | .fldI _ _ _ | .sngl _ _ => 0
  | .snoc c e => c.elimShift + e.elimShift

def Elem.elimShift : Elem s n → Nat
  | .distL => 1
  | .pair d1 d2 | .case d1 d2 => max d1.elimShift d2.elimShift
  | .fld _ d => if UnderPair d then 0 else d.elimShift
  | .mu d => if UnderPair d then 0 else d.elimShift
  | .typ _ d1 d2 => d2.elimShift + d1.typShift
  | .inC _ d => d.elimShift
  | .up _ k => if PureK0 k then 0 else k.typShift
  | .dn _ k d => d.elimShift + if PureK0 k then 0 else k.typShift
  | .top | .bot | .unfold | .unfoldFree | .fold | .andL | .andR | .inl | .inr
  | .prj _ | .selS _ _ | .all _ _ | .outC _ | .conv _ | .cvar _ | .fix _ => 0

def Co.typShift : Co s n → Nat
  | .id | .var _ => 0
  | .both c1 c2 | .distBoth c1 c2 => max c1.typShift c2.typShift
  | .fldI _ _ Q => Q.typShift
  | .sngl _ c => c.typShift
  | .snoc c e => c.typShift + e.typShift

def Elem.typShift : Elem s n → Nat
  | .pair d1 d2 | .case d1 d2 => max d1.typShift d2.typShift
  | .fld _ d => if UnderPair d then 0 else d.typShift
  | .mu d => if UnderPair d then 0 else d.typShift
  | .typ _ d1 d2 => d1.elimShift + d2.elimShift + d1.typShift + d2.typShift
  | .inC _ d => d.typShift
  | .up _ k => if PureK0 k then 0 else k.typShift
  | .dn _ k d => d.typShift + if PureK0 k then 0 else k.typShift
  | .top | .bot | .unfold | .unfoldFree | .fold | .andL | .andR | .inl | .inr
  | .distL | .prj _ | .selS _ _ | .all _ _ | .outC _ | .conv _ | .cvar _ | .fix _ => 0

end

mutual

def Co.epoly : Co s n → List Nat
  | .id | .var _ => []
  | .both c1 c2 => Poly.add c1.epoly c2.epoly
  | .distBoth c1 c2 => Poly.add [1] (Poly.add c1.epoly c2.epoly)
  | .fldI _ _ Q => Q.epoly
  | .sngl k c => Poly.add (if PureK0 k then [] else k.epoly) c.epoly
  | .snoc c e => Poly.add (Poly.shift e.elimShift c.epoly) (Poly.shift c.typShift e.epoly)

def Elem.epoly : Elem s n → List Nat
  | .andL | .andR | .outC _ => [1]
  | .distL => [2]
  | .pair d1 d2 => Poly.add d1.epoly d2.epoly
  | .case d1 d2 => Poly.add [1] (Poly.add d1.epoly d2.epoly)
  | .fld _ d => if UnderPair d then [] else Poly.add [1] d.epoly
  | .mu d => if UnderPair d then [] else Poly.add [1] d.epoly
  | .typ _ d1 d2 =>
      Poly.add (Poly.shift (d2.elimShift + d1.typShift) [1])
        (Poly.add (Poly.add d1.epoly d2.epoly) [1])
  | .inC _ d => d.epoly
  | .up _ k => Poly.add [1] (if PureK0 k then [] else k.epoly)
  | .dn _ k d =>
      Poly.add (Poly.shift (if PureK0 k then 0 else k.typShift) d.epoly)
        (if PureK0 k then [] else Poly.shift d.typShift k.epoly)
  | .conv k => if PureK0 k then [] else k.epoly
  | .top | .bot | .unfold | .unfoldFree | .fold | .inl | .inr
  | .prj _ | .selS _ _ | .all _ _ | .cvar _ | .fix _ => []

end

mutual

def Co.poly : Co s n → List Nat
  | .id | .var _ => []
  | .both c1 c2 | .distBoth c1 c2 => Poly.add c1.poly c2.poly
  | .fldI _ _ Q => Q.poly
  | .sngl k c => Poly.add (if PureK0 k then [] else k.poly) c.poly
  | .snoc c (.prj _) => Poly.shift2 c.poly
  | .snoc c e => Poly.add c.poly e.poly

def Elem.poly : Elem s n → List Nat
  | .fld _ d => if UnderPair d then [1] else []
  | .mu d => if UnderPair d then d.poly else []
  | .up _ k | .dn _ k _ | .conv k => if PureK0 k then [] else k.poly
  | .fix body => Poly.add [0, 1] body.poly
  | .top | .bot | .unfold | .unfoldFree | .fold | .andL | .andR | .pair _ _
  | .inl | .inr | .case _ _ | .distL | .prj _ | .selS _ _ | .typ _ _ _
  | .all _ _ | .inC _ _ | .outC _ | .cvar _ => []

end

mutual

def Co.size : Co s n → Nat
  | .id => 0
  | .var _ => 1
  | .both c1 c2 | .distBoth c1 c2 | .sngl c1 c2 => c1.size + c2.size + 1
  | .fldI _ _ Q => Q.size + 1
  | .snoc c e => c.size + e.size

def Elem.size : Elem s n → Nat
  | .unfoldFree => 2
  | .fld _ d | .mu d => d.size + 2
  | .up _ k => k.size + 2
  | .dn _ k d => k.size + d.size + 2
  | .inC _ d | .conv d | .fix d => d.size + 1
  | .pair d1 d2 | .case d1 d2 | .typ _ d1 d2 | .all d1 d2 => d1.size + d2.size + 1
  | .top | .bot | .unfold | .fold | .andL | .andR | .inl | .inr
  | .distL | .prj _ | .selS _ _ | .outC _ | .cvar _ => 1

end

def Co.noPrjSpine : Co s n → Bool
  | .id => true
  | .var _ | .both _ _ | .distBoth _ _ | .fldI _ _ _ | .sngl _ _ => false
  | .snoc _ (.prj _) => false
  | .snoc c _ => c.noPrjSpine

/-! ## 3. Exact `psubst` invariance under `VarOnly` + `okRoots` -/

theorem Co.psubst_eq_of_varOnly {s1 s2 : Sig} {ok : BVar s1 .var → Bool}
    {σ : PathSubst s1 s2} (h : VarOnly ok σ) {x : BVar s1 .var} (hx : ok x = true) :
    ∃ y, Co.psubst (.var x : Co s1 n) σ = .var y := by
  obtain ⟨y, hy⟩ := h x hx
  exact ⟨y, by simp only [Co.psubst, hy, Co.ofPath]⟩

mutual

theorem PureK_psubst_eq : ∀ {s1 s2 n} {ok : BVar s1 .var → Bool}
    {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool} {σ : PathSubst s1 s2},
    (∀ x, ok x = true → ∃ y, σ.var x = .var y ∧ b2 y = b1 x) →
    (c : Co s1 n) → c.okRoots ok = true → PureK b2 (c.psubst σ) = PureK b1 c
  | _, _, _, _, _, _, _, _, .id, _ => rfl
  | _, _, _, _, _, _, _, h, .var x, hok => by
      obtain ⟨y, hy, hb⟩ := h x hok
      simp only [Co.psubst, hy, Co.ofPath, PureK, hb]
  | _, _, _, _, _, _, _, h, .both c1 c2, hok | _, _, _, _, _, _, _, h, .sngl c1 c2, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      simp only [Co.psubst, PureK, PureK_psubst_eq h c1 hok.1, PureK_psubst_eq h c2 hok.2]
  | _, _, _, _, _, _, _, _, .distBoth _ _, _ => rfl
  | _, _, _, _, _, _, _, h, .fldI _ _ Q, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      exact PureK_psubst_eq h Q hok.2
  | _, _, _, _, _, _, _, h, .snoc c e, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      simp only [Co.psubst, PureK, PureK_psubst_eq h c hok.1, PureKElem_psubst_eq h e hok.2]

theorem PureKElem_psubst_eq : ∀ {s1 s2 n} {ok : BVar s1 .var → Bool}
    {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool} {σ : PathSubst s1 s2},
    (∀ x, ok x = true → ∃ y, σ.var x = .var y ∧ b2 y = b1 x) →
    (e : Elem s1 n) → e.okRoots ok = true → PureKElem b2 (e.psubst σ) = PureKElem b1 e
  | _, _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, _, _, .unfoldFree, _
  | _, _, _, _, _, _, _, _, .fold, _ | _, _, _, _, _, _, _, _, .andL, _
  | _, _, _, _, _, _, _, _, .andR, _ | _, _, _, _, _, _, _, _, .inl, _
  | _, _, _, _, _, _, _, _, .inr, _ | _, _, _, _, _, _, _, _, .prj _, _
  | _, _, _, _, _, _, _, _, .outC _, _
  | _, _, _, _, _, _, _, _, .distL, _ | _, _, _, _, _, _, _, _, .typ _ _ _, _
  | _, _, _, _, _, _, _, _, .cvar _, _ | _, _, _, _, _, _, _, _, .fix _, _ => rfl
  | _, _, _, _, _, _, _, h, .pair c d, hok | _, _, _, _, _, _, _, h, .case c d, hok
  | _, _, _, _, _, _, _, h, .dn _ c d, hok => by
      simp only [Elem.okRoots, Bool.and_eq_true] at hok
      simp only [Elem.psubst, PureKElem, PureK_psubst_eq h c hok.1, PureK_psubst_eq h d hok.2]
  | _, _, _, _, _, _, _, h, .fld _ c, hok | _, _, _, _, _, _, _, h, .selS _ c, hok | _, _, _, _, _, _, _, h, .up _ c, hok
  | _, _, _, _, _, _, _, h, .inC _ c, hok | _, _, _, _, _, _, _, h, .conv c, hok =>
      PureK_psubst_eq h c hok
  | _, _, _, _, _, _, σ, h, .all c d, hok => by
      simp only [Elem.okRoots, Bool.and_eq_true] at hok
      simp only [Elem.psubst, PureKElem, PureK_psubst_eq h c hok.1]
      congr 1
      refine PureK_psubst_eq (fun x hx => ?_) d hok.2
      cases x with
      | here => exact ⟨.here, rfl, rfl⟩
      | there y =>
          obtain ⟨z, hz, hb⟩ := h y hx
          exact ⟨.there z, by change (σ.var y).weaken = _; rw [hz]; rfl, hb⟩
  | _, _, _, _, _, _, σ, h, .mu c, hok =>
      PureK_psubst_eq (fun x hx => by
        cases x with
        | here => exact ⟨.here, rfl, rfl⟩
        | there y =>
            obtain ⟨z, hz, hb⟩ := h y hx
            exact ⟨.there z, by change (σ.var y).weaken = _; rw [hz]; rfl, hb⟩) c hok

end

mutual

theorem ProdAll_psubst_eq : ∀ {s1 s2 n} {ok : BVar s1 .var → Bool}
    {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool} {σ : PathSubst s1 s2},
    (∀ x, ok x = true → ∃ y, σ.var x = .var y ∧ b2 y = b1 x) →
    (c : Co s1 n) → c.okRoots ok = true →
    ProdSpine b2 (c.psubst σ) = ProdSpine b1 c ∧
    ProdPair b2 (c.psubst σ) = ProdPair b1 c ∧
    ProdValid b2 (c.psubst σ) = ProdValid b1 c
  | _, _, _, _, _, _, _, _, .id, _ => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, _, h, .var x, hok => by
      obtain ⟨y, hy, _⟩ := h x hok
      simp only [Co.psubst, hy, Co.ofPath, ProdSpine, ProdPair, ProdValid, and_self]
  | _, _, _, _, _, _, _, h, .both c1 c2, hok | _, _, _, _, _, _, _, h, .distBoth c1 c2, hok
  | _, _, _, _, _, _, _, h, .sngl c1 c2, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      have h1 := ProdAll_psubst_eq h c1 hok.1
      have h2 := ProdAll_psubst_eq h c2 hok.2
      simp only [Co.psubst, ProdSpine, ProdPair, ProdValid, h1.2.2, h2.2.2, and_self]
  | _, _, _, _, _, _, _, h, .fldI _ _ Q, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      have hq := ProdAll_psubst_eq h Q hok.2
      simp only [Co.psubst, ProdSpine, ProdPair, ProdValid, hq.2.2, and_self]
  | _, _, _, _, _, _, _, h, .snoc c e, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      have hc := ProdAll_psubst_eq h c hok.1
      have he := ProdAllElem_psubst_eq h e hok.2
      simp only [Co.psubst, ProdSpine, ProdPair, ProdValid, hc.1, hc.2.1, hc.2.2, he.1, he.2.1, he.2.2, and_self]

theorem ProdAllElem_psubst_eq : ∀ {s1 s2 n} {ok : BVar s1 .var → Bool}
    {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool} {σ : PathSubst s1 s2},
    (∀ x, ok x = true → ∃ y, σ.var x = .var y ∧ b2 y = b1 x) →
    (e : Elem s1 n) → e.okRoots ok = true →
    ProdSpineElem b2 (e.psubst σ) = ProdSpineElem b1 e ∧
    ProdPairElem b2 (e.psubst σ) = ProdPairElem b1 e ∧
    ProdValidElem b2 (e.psubst σ) = ProdValidElem b1 e
  | _, _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, _, _, .unfoldFree, _
  | _, _, _, _, _, _, _, _, .fold, _ | _, _, _, _, _, _, _, _, .andL, _
  | _, _, _, _, _, _, _, _, .andR, _ | _, _, _, _, _, _, _, _, .inl, _
  | _, _, _, _, _, _, _, _, .inr, _ | _, _, _, _, _, _, _, _, .distL, _
  | _, _, _, _, _, _, _, _, .prj _, _ | _, _, _, _, _, _, _, _, .outC _, _ | _, _, _, _, _, _, _, _, .cvar _, _ => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, _, h, .pair c d, hok => by
      simp only [Elem.okRoots, Bool.and_eq_true] at hok
      have hc := ProdAll_psubst_eq h c hok.1
      have hd := ProdAll_psubst_eq h d hok.2
      simp only [Elem.psubst, ProdSpineElem, ProdPairElem, ProdValidElem,
        hc.2.1, hd.2.1, hc.2.2, hd.2.2, and_self]
  | _, _, _, _, _, _, _, h, .case c d, hok | _, _, _, _, _, _, _, h, .typ _ c d, hok => by
      simp only [Elem.okRoots, Bool.and_eq_true] at hok
      have hc := ProdAll_psubst_eq h c hok.1
      have hd := ProdAll_psubst_eq h d hok.2
      simp only [Elem.psubst, ProdSpineElem, ProdPairElem, ProdValidElem, hc.2.2, hd.2.2, and_self]
  | _, _, _, _, _, _, _, h, .fld _ c, hok | _, _, _, _, _, _, _, h, .inC _ c, hok => by
      have hc := ProdAll_psubst_eq h c hok
      simp only [Elem.psubst, ProdSpineElem, ProdPairElem, ProdValidElem, hc.2.1, hc.2.2, and_self]
  | _, _, _, _, _, _, _, h, .up _ c, hok | _, _, _, _, _, _, _, h, .selS _ c, hok => by
      have hc := ProdAll_psubst_eq h c hok
      simp only [Elem.psubst, ProdSpineElem, ProdPairElem, ProdValidElem, hc.2.2, and_self]
  | _, _, _, _, _, _, _, h, .dn _ k d, hok => by
      simp only [Elem.okRoots, Bool.and_eq_true] at hok
      have hk := PureK_psubst_eq h k hok.1
      have hkv := (ProdAll_psubst_eq h k hok.1).2.2
      have hd := ProdAll_psubst_eq h d hok.2
      simp only [Elem.psubst, ProdSpineElem, ProdPairElem, ProdValidElem, hk, hkv, hd.2.1, hd.2.2, and_self]
  | _, _, _, _, _, _, _, h, .conv k, hok => by
      have hk := PureK_psubst_eq h k hok
      have hkv := (ProdAll_psubst_eq h k hok).2.2
      simp only [Elem.psubst, ProdSpineElem, ProdPairElem, ProdValidElem, hk, hkv, and_self]
  | _, _, _, _, b1, b2, σ, h, .all c d, hok => by
      simp only [Elem.okRoots, Bool.and_eq_true] at hok
      have hc := ProdAll_psubst_eq h c hok.1
      have hd := ProdAll_psubst_eq (b1 := liftCoerced b1) (b2 := liftCoerced b2) (σ := σ.lift) (fun x hx => by
        cases x with
        | here => exact ⟨.here, rfl, rfl⟩
        | there y =>
            obtain ⟨z, hz, hb⟩ := h y hx
            exact ⟨.there z, by change (σ.var y).weaken = _; rw [hz]; rfl, hb⟩) d hok.2
      simp only [Elem.psubst, ProdSpineElem, ProdPairElem, ProdValidElem, hc.2.2, hd.2.2, and_self]
  | _, _, _, _, b1, b2, σ, h, .mu c, hok => by
      have hc := ProdAll_psubst_eq (b1 := liftCoerced b1) (b2 := liftCoerced b2) (σ := σ.lift) (fun x hx => by
        cases x with
        | here => exact ⟨.here, rfl, rfl⟩
        | there y =>
            obtain ⟨z, hz, hb⟩ := h y hx
            exact ⟨.there z, by change (σ.var y).weaken = _; rw [hz]; rfl, hb⟩) c hok
      simp only [Elem.psubst, ProdSpineElem, ProdPairElem, ProdValidElem, hc.1, hc.2.1, hc.2.2, and_self]
  | _, _, _, _, _, _, _, h, .fix body, hok => by
      have hb := ProdAll_psubst_eq h body hok
      simp only [Elem.psubst, ProdSpineElem, ProdPairElem, ProdValidElem, hb.1, and_self]

end

theorem PureK0_psubst_eq {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2}
    (h : VarOnly ok σ) (c : Co s1 n) (hok : c.okRoots ok = true) :
    PureK0 (c.psubst σ) = PureK0 c :=
  PureK_psubst_eq (fun x hx => let ⟨y, hy⟩ := h x hx; ⟨y, hy, rfl⟩) c hok

theorem UnderPair_psubst_eq {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2}
    (h : VarOnly ok σ) (c : Co s1 n) (hok : c.okRoots ok = true) :
    UnderPair (c.psubst σ) = UnderPair c :=
  (ProdAll_psubst_eq (fun x hx => let ⟨y, hy⟩ := h x hx; ⟨y, hy, rfl⟩) c hok).2.1

mutual

theorem Co.shifts_psubst : ∀ {s1 s2 n} {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2},
    VarOnly ok σ → (c : Co s1 n) → c.okRoots ok = true →
    (c.psubst σ).elimShift = c.elimShift ∧ (c.psubst σ).typShift = c.typShift
  | _, _, _, _, _, _, .id, _ => ⟨rfl, rfl⟩
  | _, _, _, _, _, h, .var x, hok => by
      obtain ⟨y, hy⟩ := h x hok
      simp only [Co.psubst, hy, Co.ofPath, Co.elimShift, Co.typShift, and_self]
  | _, _, _, _, _, h, .both c1 c2, hok | _, _, _, _, _, h, .distBoth c1 c2, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      have h1 := Co.shifts_psubst h c1 hok.1
      have h2 := Co.shifts_psubst h c2 hok.2
      simp only [Co.psubst, Co.elimShift, Co.typShift, h1.2, h2.2, and_self]
  | _, _, _, _, _, h, .fldI _ _ Q, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      have hq := Co.shifts_psubst h Q hok.2
      simp only [Co.psubst, Co.elimShift, Co.typShift, hq.2, and_self]
  | _, _, _, _, _, h, .sngl _ c, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      have hc := Co.shifts_psubst h c hok.2
      simp only [Co.psubst, Co.elimShift, Co.typShift, hc.2, and_self]
  | _, _, _, _, _, h, .snoc c e, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      have hc := Co.shifts_psubst h c hok.1
      have he := Elem.shifts_psubst h e hok.2
      simp only [Co.psubst, Co.elimShift, Co.typShift, hc.1, hc.2, he.1, he.2, and_self]

theorem Elem.shifts_psubst : ∀ {s1 s2 n} {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2},
    VarOnly ok σ → (e : Elem s1 n) → e.okRoots ok = true →
    (e.psubst σ).elimShift = e.elimShift ∧ (e.psubst σ).typShift = e.typShift
  | _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, .bot, _ | _, _, _, _, _, _, .unfold, _
  | _, _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, _, .fold, _ | _, _, _, _, _, _, .andL, _
  | _, _, _, _, _, _, .andR, _ | _, _, _, _, _, _, .inl, _ | _, _, _, _, _, _, .inr, _
  | _, _, _, _, _, _, .distL, _ | _, _, _, _, _, _, .prj _, _ | _, _, _, _, _, _, .selS _ _, _
  | _, _, _, _, _, _, .all _ _, _ | _, _, _, _, _, _, .outC _, _ | _, _, _, _, _, _, .conv _, _
  | _, _, _, _, _, _, .cvar _, _ | _, _, _, _, _, _, .fix _, _ => ⟨rfl, rfl⟩
  | _, _, _, _, _, h, .pair d1 d2, hok | _, _, _, _, _, h, .case d1 d2, hok => by
      simp only [Elem.okRoots, Bool.and_eq_true] at hok
      have h1 := Co.shifts_psubst h d1 hok.1
      have h2 := Co.shifts_psubst h d2 hok.2
      simp only [Elem.psubst, Elem.elimShift, Elem.typShift, h1.1, h1.2, h2.1, h2.2, and_self]
  | _, _, _, _, _, h, .fld _ d, hok => by
      have hd := Co.shifts_psubst h d hok
      have hu := UnderPair_psubst_eq h d hok
      simp only [Elem.psubst, Elem.elimShift, Elem.typShift, hu, hd.1, hd.2, and_self]
  | _, _, _, _, _, h, .mu d, hok => by
      have hd := Co.shifts_psubst h.lift d hok
      have hu := UnderPair_psubst_eq h.lift d hok
      simp only [Elem.psubst, Elem.elimShift, Elem.typShift, hu, hd.1, hd.2, and_self]
  | _, _, _, _, _, h, .typ _ d1 d2, hok => by
      simp only [Elem.okRoots, Bool.and_eq_true] at hok
      have h1 := Co.shifts_psubst h d1 hok.1
      have h2 := Co.shifts_psubst h d2 hok.2
      simp only [Elem.psubst, Elem.elimShift, Elem.typShift, h1.1, h1.2, h2.1, h2.2, and_self]
  | _, _, _, _, _, h, .inC _ d, hok => Co.shifts_psubst h d hok
  | _, _, _, _, _, h, .up _ k, hok => by
      have hk := Co.shifts_psubst h k hok
      have hp := PureK0_psubst_eq h k hok
      simp only [Elem.psubst, Elem.elimShift, Elem.typShift, hp, hk.2, and_self]
  | _, _, _, _, _, h, .dn _ k d, hok => by
      simp only [Elem.okRoots, Bool.and_eq_true] at hok
      have hk := Co.shifts_psubst h k hok.1
      have hp := PureK0_psubst_eq h k hok.1
      have hd := Co.shifts_psubst h d hok.2
      simp only [Elem.psubst, Elem.elimShift, Elem.typShift, hp, hk.2, hd.1, hd.2, and_self]

end

mutual

theorem Co.measures_psubst : ∀ {s1 s2 n} {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2},
    VarOnly ok σ → (c : Co s1 n) → c.okRoots ok = true →
    (c.psubst σ).epoly = c.epoly ∧ (c.psubst σ).poly = c.poly ∧ (c.psubst σ).size = c.size
  | _, _, _, _, _, _, .id, _ => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, h, .var x, hok => by
      obtain ⟨y, hy⟩ := h x hok
      simp only [Co.psubst, hy, Co.ofPath, Co.epoly, Co.poly, Co.size, and_self]
  | _, _, _, _, _, h, .both c1 c2, hok | _, _, _, _, _, h, .distBoth c1 c2, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      have h1 := Co.measures_psubst h c1 hok.1
      have h2 := Co.measures_psubst h c2 hok.2
      simp only [Co.psubst, Co.epoly, Co.poly, Co.size, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, and_self]
  | _, _, _, _, _, h, .fldI _ _ Q, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      have hq := Co.measures_psubst h Q hok.2
      simp only [Co.psubst, Co.epoly, Co.poly, Co.size, hq.1, hq.2.1, hq.2.2, and_self]
  | _, _, _, _, _, h, .sngl k c, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      have hk := Co.measures_psubst h k hok.1
      have hp := PureK0_psubst_eq h k hok.1
      have hc := Co.measures_psubst h c hok.2
      simp only [Co.psubst, Co.epoly, Co.poly, Co.size, hp, hk.1, hk.2.1, hk.2.2, hc.1, hc.2.1, hc.2.2, and_self]
  | _, _, _, _, _, h, .snoc c e, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      have hc := Co.measures_psubst h c hok.1
      have hcs := Co.shifts_psubst h c hok.1
      have he := Elem.measures_psubst h e hok.2
      have hes := Elem.shifts_psubst h e hok.2
      refine ⟨?_, ?_, ?_⟩
      · simp only [Co.psubst, Co.epoly, hc.1, hcs.2, he.1, hes.1]
      · have hp_e := he.2.1
        cases e <;> simp only [Co.psubst, Elem.psubst] at hp_e ⊢ <;> simp only [Co.poly, hc.2.1, hp_e]
      · simp only [Co.psubst, Co.size, hc.2.2, he.2.2]

theorem Elem.measures_psubst : ∀ {s1 s2 n} {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2},
    VarOnly ok σ → (e : Elem s1 n) → e.okRoots ok = true →
    (e.psubst σ).epoly = e.epoly ∧ (e.psubst σ).poly = e.poly ∧ (e.psubst σ).size = e.size
  | _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, .bot, _ | _, _, _, _, _, _, .unfold, _
  | _, _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, _, .fold, _ | _, _, _, _, _, _, .andL, _
  | _, _, _, _, _, _, .andR, _ | _, _, _, _, _, _, .inl, _ | _, _, _, _, _, _, .inr, _
  | _, _, _, _, _, _, .distL, _ | _, _, _, _, _, _, .prj _, _ | _, _, _, _, _, _, .selS _ _, _
  | _, _, _, _, _, _, .outC _, _ | _, _, _, _, _, _, .cvar _, _ => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, h, .pair d1 d2, hok | _, _, _, _, _, h, .case d1 d2, hok => by
      simp only [Elem.okRoots, Bool.and_eq_true] at hok
      have h1 := Co.measures_psubst h d1 hok.1
      have h2 := Co.measures_psubst h d2 hok.2
      simp only [Elem.psubst, Elem.epoly, Elem.poly, Elem.size, h1.1, h1.2.2, h2.1, h2.2.2, and_self]
  | _, _, _, _, _, h, .fld _ d, hok => by
      have hd := Co.measures_psubst h d hok
      have hu := UnderPair_psubst_eq h d hok
      simp only [Elem.psubst, Elem.epoly, Elem.poly, Elem.size, hu, hd.1, hd.2.2, and_self]
  | _, _, _, _, _, h, .mu d, hok => by
      have hd := Co.measures_psubst h.lift d hok
      have hu := UnderPair_psubst_eq h.lift d hok
      simp only [Elem.psubst, Elem.epoly, Elem.poly, Elem.size, hu, hd.1, hd.2.1, hd.2.2, and_self]
  | _, _, _, _, _, h, .typ _ d1 d2, hok => by
      simp only [Elem.okRoots, Bool.and_eq_true] at hok
      have h1 := Co.measures_psubst h d1 hok.1
      have h2 := Co.measures_psubst h d2 hok.2
      have h1s := Co.shifts_psubst h d1 hok.1
      have h2s := Co.shifts_psubst h d2 hok.2
      simp only [Elem.psubst, Elem.epoly, Elem.poly, Elem.size, h1.1, h1.2.2, h2.1, h2.2.2, h1s.2, h2s.1, and_self]
  | _, _, _, _, _, h, .all d1 d2, hok => by
      simp only [Elem.okRoots, Bool.and_eq_true] at hok
      have h1 := Co.measures_psubst h d1 hok.1
      have h2 := Co.measures_psubst h.lift d2 hok.2
      simp only [Elem.psubst, Elem.epoly, Elem.poly, Elem.size, h1.2.2, h2.2.2, and_self]
  | _, _, _, _, _, h, .inC _ d, hok => by
      have hd := Co.measures_psubst h d hok
      simp only [Elem.psubst, Elem.epoly, Elem.poly, Elem.size, hd.1, hd.2.2, and_self]
  | _, _, _, _, _, h, .up _ k, hok => by
      have hk := Co.measures_psubst h k hok
      have hp := PureK0_psubst_eq h k hok
      simp only [Elem.psubst, Elem.epoly, Elem.poly, Elem.size, hp, hk.1, hk.2.1, hk.2.2, and_self]
  | _, _, _, _, _, h, .dn _ k d, hok => by
      simp only [Elem.okRoots, Bool.and_eq_true] at hok
      have hk := Co.measures_psubst h k hok.1
      have hks := Co.shifts_psubst h k hok.1
      have hp := PureK0_psubst_eq h k hok.1
      have hd := Co.measures_psubst h d hok.2
      have hds := Co.shifts_psubst h d hok.2
      simp only [Elem.psubst, Elem.epoly, Elem.poly, Elem.size, hp, hk.1, hk.2.1, hk.2.2, hks.2, hd.1, hd.2.2, hds.2, and_self]
  | _, _, _, _, _, h, .conv k, hok => by
      have hk := Co.measures_psubst h k hok
      have hp := PureK0_psubst_eq h k hok
      simp only [Elem.psubst, Elem.epoly, Elem.poly, Elem.size, hp, hk.1, hk.2.1, hk.2.2, and_self]
  | _, _, _, _, _, h, .fix body, hok => by
      have hb := Co.measures_psubst h body hok
      simp only [Elem.psubst, Elem.epoly, Elem.poly, Elem.size, hb.2.1, hb.2.2, and_self]

end

/-! ## 4. `append` bounds -/

theorem Co.elimShift_append_le (c : Co s n) : ∀ (d : Co s n),
    (c.append d).elimShift ≤ c.elimShift + d.elimShift
  | .id => by simp [Co.append, Co.elimShift]
  | .var _ | .both _ _ | .distBoth _ _ | .fldI _ _ _ | .sngl _ _ => by simp [Co.append, Co.elimShift]
  | .snoc d e => by
      have ih := Co.elimShift_append_le c d
      simp only [Co.append, Co.elimShift]; omega

theorem Co.typShift_append_le (c : Co s n) : ∀ (d : Co s n),
    (c.append d).typShift ≤ c.typShift + d.typShift
  | .id => by simp [Co.append, Co.typShift]
  | .var _ | .both _ _ | .distBoth _ _ | .fldI _ _ _ | .sngl _ _ => by simp [Co.append, Co.typShift]
  | .snoc d e => by
      have ih := Co.typShift_append_le c d
      simp only [Co.append, Co.typShift]; omega

theorem Co.epoly_append_le (c : Co s n) : ∀ (d : Co s n),
    PolyLe (c.append d).epoly
      (Poly.add (Poly.shift d.elimShift c.epoly) (Poly.shift c.typShift d.epoly))
  | .id => by
      simp only [Co.append, Co.elimShift, Co.epoly]
      exact .inr ((PolyEq.add_nil_right _).symm.trans (PolyEq.add_congr (PolyEq.shift_zero _).symm (PolyEq.shift_nil _).symm))
  | .var _ | .both _ _ | .distBoth _ _ | .fldI _ _ _ | .sngl _ _ => by
      simp only [Co.append, Co.elimShift]
      exact (PolyLe.le_shift_of_le (Nat.zero_le c.typShift) _).congr
        (PolyEq.shift_zero _) (PolyEq.refl _) |>.trans
        ((PolyLe.zero_le (Poly.shift 0 c.epoly)).add_right _ |>.congr (PolyEq.add_nil_left _) (PolyEq.refl _))
  | .snoc d e => by
      simp only [Co.append, Co.elimShift, Co.epoly]
      have ih := Co.epoly_append_le c d
      have hts := Co.typShift_append_le c d
      have h1 : PolyLe (Poly.shift e.elimShift (c.append d).epoly)
          (Poly.add (Poly.shift (d.elimShift + e.elimShift) c.epoly)
            (Poly.shift (e.elimShift + c.typShift) d.epoly)) := by
        refine ih.shift.trans (.inr ?_)
        refine (PolyEq.shift_add _ _ _).trans (PolyEq.add_congr ?_ ?_)
        · exact (PolyEq.shift_add_shift _ _ _).trans (by rw [Nat.add_comm]; exact PolyEq.refl _)
        · exact PolyEq.shift_add_shift _ _ _
      have h2 : PolyLe (Poly.shift (c.append d).typShift e.epoly)
          (Poly.shift (c.typShift + d.typShift) e.epoly) :=
        PolyLe.le_shift_of_le hts e.epoly
      refine (h1.add_add h2).trans (.inr ?_)
      refine (PolyEq.add_assoc _ _ _).trans (PolyEq.add_congr (PolyEq.refl _) ?_)
      refine (PolyEq.add_congr ?_ ?_).trans (PolyEq.shift_add c.typShift _ _).symm
      · rw [Nat.add_comm e.elimShift c.typShift]; exact (PolyEq.shift_add_shift _ _ _).symm
      · exact (PolyEq.shift_add_shift _ _ _).symm

theorem Co.poly_append_of_noPrj (c : Co s n) : ∀ (d : Co s n), d.noPrjSpine = true →
    PolyEq (c.append d).poly (Poly.add c.poly d.poly)
  | .id, _ => (PolyEq.add_nil_right _).symm
  | .var _, h | .both _ _, h | .distBoth _ _, h | .fldI _ _ _, h | .sngl _ _, h => by cases h
  | .snoc d (.prj _), h => by cases h
  | .snoc d .top, h | .snoc d .bot, h | .snoc d .unfold, h | .snoc d .unfoldFree, h
  | .snoc d .fold, h | .snoc d .andL, h | .snoc d .andR, h | .snoc d (.pair _ _), h
  | .snoc d .inl, h | .snoc d .inr, h | .snoc d (.case _ _), h | .snoc d .distL, h
  | .snoc d (.fld _ _), h | .snoc d (.selS _ _), h | .snoc d (.typ _ _ _), h
  | .snoc d (.all _ _), h | .snoc d (.mu _), h | .snoc d (.up _ _), h
  | .snoc d (.dn _ _ _), h | .snoc d (.inC _ _), h | .snoc d (.outC _), h
  | .snoc d (.conv _), h | .snoc d (.cvar _), h | .snoc d (.fix _), h => by
      simp only [Co.append, Co.poly]
      exact (PolyEq.add_congr (Co.poly_append_of_noPrj c d h) (PolyEq.refl _)).trans
        (PolyEq.add_assoc _ _ _)

theorem Co.size_append_le (c : Co s n) : ∀ (d : Co s n), (c.append d).size ≤ c.size + d.size
  | .id => by simp [Co.append, Co.size]
  | .var _ | .both _ _ | .distBoth _ _ | .fldI _ _ _ | .sngl _ _ => by simp [Co.append]
  | .snoc d e => by
      have ih := Co.size_append_le c d
      simp only [Co.append, Co.size]; omega

/-! ## 5. `PureK0`, `UnderPair`, and `SpineSafe` properties -/

theorem PureK0_append (c d : Co s n) (hc : PureK0 c = true) (hd : PureK0 d = true) :
    PureK0 (c.append d) = true := by
  cases d with
  | id => exact hc
  | var _ | both _ _ | distBoth _ _ | fldI _ _ _ | sngl _ _ => exact hd
  | snoc d e =>
      simp only [PureK, Bool.and_eq_true] at hd
      simp only [Co.append, PureK, Bool.and_eq_true]
      exact ⟨PureK0_append c d hc hd.1, hd.2⟩

theorem PureK0_step {c c' : Co s 0} (st : Step c c') (hp : PureK0 c = true) :
    PureK0 c' = true ∧ c'.size < c.size := by
  induction st with
  | snocL st0 ih =>
      simp only [PureK, Bool.and_eq_true] at hp ⊢
      obtain ⟨hp', hsz⟩ := ih hp.1
      exact ⟨⟨hp', hp.2⟩, by simp only [Co.size]; omega⟩
  | distStep _ _ | pairDistL _ | bothDistL | distInl _ | distInr _
  | upTyp _ _ | dnTyp _ _ | fix _ _ =>
      simp [PureK, PureKElem] at hp
  | snglK st0 ih =>
      simp only [PureK, Bool.and_eq_true] at hp ⊢
      obtain ⟨hp', hsz⟩ := ih hp.1
      exact ⟨⟨hp', hp.2⟩, by simp only [Co.size]; omega⟩
  | upK _ st0 ih =>
      simp only [PureK, PureKElem, Bool.and_eq_true] at hp ⊢
      obtain ⟨hp', hsz⟩ := ih hp.2
      exact ⟨⟨hp.1, hp'⟩, by simp only [Co.size, Elem.size]; omega⟩
  | dnK _ st0 ih =>
      simp only [PureK, PureKElem, Bool.and_eq_true] at hp ⊢
      obtain ⟨hp', hsz⟩ := ih hp.2.1
      exact ⟨⟨hp.1, hp', hp.2.2⟩, by simp only [Co.size, Elem.size]; omega⟩
  | convK _ st0 ih =>
      simp only [PureK, PureKElem, Bool.and_eq_true] at hp ⊢
      obtain ⟨hp', hsz⟩ := ih hp.2
      exact ⟨⟨hp.1, hp'⟩, by simp only [Co.size, Elem.size]; omega⟩
  | foldUnfold _ | foldUnfoldFree _ =>
      simp only [PureK, PureKElem, Bool.and_true] at hp
      exact ⟨hp, by simp only [Co.size, Elem.size]; omega⟩
  | muUnfold _ _ hok | muUnfoldFree _ _ hok =>
      simp only [PureK, PureKElem, Bool.and_true, Bool.and_eq_true] at hp
      refine ⟨PureK0_append _ _ (by simp [PureK, PureKElem, hp.1])
        (PureK_psubst (fun x hx => by
          cases x with | here => cases hx | there y => exact ⟨y, rfl, fun _ => rfl⟩) _ hok hp.2), ?_⟩
      refine Nat.lt_of_le_of_lt (Co.size_append_le _ _) ?_
      rw [(Co.measures_psubst (VarOnly.one _) _ hok).2.2]
      simp only [Co.size, Elem.size]; omega
  | baseUnfoldFree _ =>
      simp only [PureK, PureKElem, Bool.and_true] at hp ⊢
      exact ⟨hp, by simp only [Co.size, Elem.size]; omega⟩
  | pairAndL _ =>
      simp only [PureK, PureKElem, Bool.and_true, Bool.and_eq_true] at hp
      exact ⟨PureK0_append _ _ hp.1 hp.2.1,
        Nat.lt_of_le_of_lt (Co.size_append_le _ _) (by simp only [Co.size, Elem.size]; omega)⟩
  | pairAndR _ =>
      simp only [PureK, PureKElem, Bool.and_true, Bool.and_eq_true] at hp
      exact ⟨PureK0_append _ _ hp.1 hp.2.2,
        Nat.lt_of_le_of_lt (Co.size_append_le _ _) (by simp only [Co.size, Elem.size]; omega)⟩
  | bothAndL =>
      simp only [PureK, PureKElem, Bool.and_true, Bool.and_eq_true] at hp
      exact ⟨hp.1, by simp only [Co.size, Elem.size]; omega⟩
  | bothAndR =>
      simp only [PureK, PureKElem, Bool.and_true, Bool.and_eq_true] at hp
      exact ⟨hp.2, by simp only [Co.size, Elem.size]; omega⟩
  | inlCase _ =>
      simp only [PureK, PureKElem, Bool.and_true, Bool.and_eq_true] at hp
      exact ⟨PureK0_append _ _ hp.1 hp.2.1,
        Nat.lt_of_le_of_lt (Co.size_append_le _ _) (by simp only [Co.size, Elem.size]; omega)⟩
  | inrCase _ =>
      simp only [PureK, PureKElem, Bool.and_true, Bool.and_eq_true] at hp
      exact ⟨PureK0_append _ _ hp.1 hp.2.2,
        Nat.lt_of_le_of_lt (Co.size_append_le _ _) (by simp only [Co.size, Elem.size]; omega)⟩
  | fldPrj _ =>
      simp only [PureK, PureKElem, Bool.and_true, Bool.and_eq_true] at hp
      exact ⟨PureK0_append _ _ (by simp [PureK, PureKElem, hp.1]) hp.2,
        Nat.lt_of_le_of_lt (Co.size_append_le _ _) (by simp only [Co.size, Elem.size]; omega)⟩
  | fldIPrj =>
      simp only [PureK, PureKElem, Bool.and_true] at hp
      exact ⟨hp, by simp only [Co.size, Elem.size]; omega⟩
  | snglDone _ =>
      simp only [PureK, Bool.and_eq_true] at hp
      exact ⟨hp.2, by simp only [Co.size]; omega⟩
  | convDone _ _ =>
      simp only [PureK, PureKElem, Bool.and_eq_true] at hp
      exact ⟨hp.1, by simp only [Co.size, Elem.size]; omega⟩
  | upBase _ _ =>
      simp only [PureK, PureKElem, Bool.and_eq_true] at hp
      exact ⟨by simp [PureK, PureKElem, hp.1], by simp only [Co.size, Elem.size]; omega⟩
  | dnBase _ _ =>
      simp only [PureK, PureKElem, Bool.and_eq_true] at hp
      exact ⟨by simp [PureK, PureKElem, hp.1, hp.2.2], by simp only [Co.size, Elem.size]; omega⟩
  | inOut _ =>
      simp only [PureK, PureKElem, Bool.and_true, Bool.and_eq_true] at hp
      exact ⟨PureK0_append _ _ hp.1 hp.2,
        Nat.lt_of_le_of_lt (Co.size_append_le _ _) (by simp only [Co.size, Elem.size]; omega)⟩

theorem ProdSpine_imp_ProdPair : ∀ {s n} (b : BVar s .var → Bool) (c : Co s n),
    ProdSpine b c = true → ProdPair b c = true
  | _, _, _, .id, _ => rfl
  | _, _, _, .var _, h | _, _, _, .both _ _, h | _, _, _, .distBoth _ _, h
  | _, _, _, .fldI _ _ _, h | _, _, _, .sngl _ _, h => by cases h
  | _, _, b, .snoc c e, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      simp only [ProdPair, Bool.and_eq_true]
      refine ⟨ProdSpine_imp_ProdPair b c h.1, ?_⟩
      cases e with
      | top | bot | unfold | unfoldFree | fold | inl | inr | pair _ _ | fld _ _ | all _ _
      | dn _ _ _ | inC _ _ | conv _ | fix _ => exact h.2
      | mu d => exact ProdSpine_imp_ProdPair (liftCoerced b) d h.2
      | cvar _ | andL | andR | case _ _ | distL | prj _ | selS _ _ | typ _ _ _ | up _ _ | outC _ => cases h.2

theorem UnderPair_of_SpineSafe {c : Co s n} (h : SpineSafe c = true) : UnderPair c = true :=
  ProdSpine_imp_ProdPair _ c h

theorem UnderPair_of_liftCoerced {c : Co (s,x) n}
    (h : ProdPair (liftCoerced (fun _ => true)) c = true) : UnderPair c = true :=
  ProdPair_mono (fun _ _ => rfl) c h

theorem SpineSafe_of_liftCoerced {c : Co (s,x) n}
    (h : ProdSpine (liftCoerced (fun _ => true)) c = true) : SpineSafe c = true :=
  ProdSpine_mono (fun _ _ => rfl) c h

theorem PureK0_of_liftCoerced {c : Co (s,x) n}
    (h : PureK (liftCoerced (fun _ => true)) c = true) : PureK0 c = true :=
  PureK_mono (fun _ _ => rfl) c h

theorem UnderPair.props : ∀ {s n} (c : Co s n), UnderPair c = true →
    c.elimShift = 0 ∧ c.typShift = 0 ∧ PolyEq c.epoly [] ∧ PolyBound 2 c.poly ∧ c.noPrjSpine = true
  | _, _, .id, _ => ⟨rfl, rfl, PolyEq.refl _, PolyBound.nil 2, rfl⟩
  | _, _, .var _, h | _, _, .both _ _, h | _, _, .distBoth _ _, h
  | _, _, .fldI _ _ _, h | _, _, .sngl _ _, h => by cases h
  | _, _, .snoc c e, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      obtain ⟨hce, hct, hcep, hcp, hcn⟩ := UnderPair.props c h.1
      have hpe := h.2
      cases e with
      | top | bot | unfold | unfoldFree | fold | inl | inr | cvar _ =>
          refine ⟨by simp [Co.elimShift, Elem.elimShift, hce],
            by simp [Co.typShift, Elem.typShift, hct], ?_, ?_, hcn⟩
          · simp only [Co.epoly, Elem.epoly]
            exact (PolyEq.add_congr (hcep.shift.trans (PolyEq.shift_nil _)) (PolyEq.shift_nil _)).trans (PolyEq.add_nil_right _)
          · simp only [Co.poly, Elem.poly]
            exact PolyBound.add hcp (PolyBound.nil 2)
      | andL | andR | case _ _ | distL | prj _ | selS _ _ | typ _ _ _ | up _ _ | outC _ => cases hpe
      | pair d1 d2 =>
          simp only [ProdPairElem, Bool.and_eq_true] at hpe
          obtain ⟨h1e, h1t, h1ep, _, _⟩ := UnderPair.props d1 hpe.1
          obtain ⟨h2e, h2t, h2ep, _, _⟩ := UnderPair.props d2 hpe.2
          refine ⟨by simp [Co.elimShift, Elem.elimShift, hce, h1e, h2e],
            by simp [Co.typShift, Elem.typShift, hct, h1t, h2t], ?_, ?_, hcn⟩
          · simp only [Co.epoly, Elem.epoly]
            have h12 : PolyEq (Poly.add d1.epoly d2.epoly) [] :=
              (PolyEq.add_congr h1ep h2ep).trans (PolyEq.add_nil_right _)
            exact (PolyEq.add_congr (hcep.shift.trans (PolyEq.shift_nil _)) (h12.shift.trans (PolyEq.shift_nil _))).trans (PolyEq.add_nil_right _)
          · simp only [Co.poly, Elem.poly]; exact PolyBound.add hcp (PolyBound.nil 2)
      | fld _ d =>
          have hdu : UnderPair d = true := hpe
          refine ⟨by simp [Co.elimShift, Elem.elimShift, hce, hdu],
            by simp [Co.typShift, Elem.typShift, hct, hdu], ?_, ?_, hcn⟩
          · simp only [Co.epoly, Elem.epoly, hdu, ↓reduceIte]
            exact (PolyEq.add_congr (hcep.shift.trans (PolyEq.shift_nil _)) (PolyEq.shift_nil _)).trans (PolyEq.add_nil_right _)
          · simp only [Co.poly, Elem.poly, hdu, ↓reduceIte]
            exact PolyBound.add hcp PolyBound.one
      | all _ _ =>
          refine ⟨by simp [Co.elimShift, Elem.elimShift, hce],
            by simp [Co.typShift, Elem.typShift, hct], ?_, ?_, hcn⟩
          · simp only [Co.epoly, Elem.epoly]
            exact (PolyEq.add_congr (hcep.shift.trans (PolyEq.shift_nil _)) (PolyEq.shift_nil _)).trans (PolyEq.add_nil_right _)
          · simp only [Co.poly, Elem.poly]; exact PolyBound.add hcp (PolyBound.nil 2)
      | mu d =>
          have hdu : UnderPair d = true := UnderPair_of_liftCoerced hpe
          obtain ⟨_, _, _, hdp, _⟩ := UnderPair.props d hdu
          refine ⟨by simp [Co.elimShift, Elem.elimShift, hce, hdu],
            by simp [Co.typShift, Elem.typShift, hct, hdu], ?_, ?_, hcn⟩
          · simp only [Co.epoly, Elem.epoly, hdu, ↓reduceIte]
            exact (PolyEq.add_congr (hcep.shift.trans (PolyEq.shift_nil _)) (PolyEq.shift_nil _)).trans (PolyEq.add_nil_right _)
          · simp only [Co.poly, Elem.poly, hdu, ↓reduceIte]
            exact PolyBound.add hcp hdp
      | dn _ k d =>
          simp only [ProdPairElem, Bool.and_eq_true] at hpe
          have hk : PureK0 k = true := hpe.1
          obtain ⟨hde, hdt, hdep, _, _⟩ := UnderPair.props d hpe.2
          refine ⟨by simp [Co.elimShift, Elem.elimShift, hce, hde, hk],
            by simp [Co.typShift, Elem.typShift, hct, hdt, hk], ?_, ?_, hcn⟩
          · simp only [Co.epoly, Elem.epoly, hk, ↓reduceIte]
            have h0 : PolyEq (Poly.add (Poly.shift 0 d.epoly) []) [] :=
              (PolyEq.add_nil_right _).trans ((PolyEq.shift_zero _).trans hdep)
            exact (PolyEq.add_congr (hcep.shift.trans (PolyEq.shift_nil _)) (h0.shift.trans (PolyEq.shift_nil _))).trans (PolyEq.add_nil_right _)
          · simp only [Co.poly, Elem.poly, hk, ↓reduceIte]
            exact PolyBound.add hcp (PolyBound.nil 2)
      | inC _ d =>
          obtain ⟨hde, hdt, hdep, _, _⟩ := UnderPair.props d hpe
          refine ⟨by simp [Co.elimShift, Elem.elimShift, hce, hde],
            by simp [Co.typShift, Elem.typShift, hct, hdt], ?_, ?_, hcn⟩
          · simp only [Co.epoly, Elem.epoly]
            exact (PolyEq.add_congr (hcep.shift.trans (PolyEq.shift_nil _)) (hdep.shift.trans (PolyEq.shift_nil _))).trans (PolyEq.add_nil_right _)
          · simp only [Co.poly, Elem.poly]; exact PolyBound.add hcp (PolyBound.nil 2)
      | conv k =>
          have hk : PureK0 k = true := hpe
          refine ⟨by simp [Co.elimShift, Elem.elimShift, hce],
            by simp [Co.typShift, Elem.typShift, hct], ?_, ?_, hcn⟩
          · simp only [Co.epoly, Elem.epoly, hk, ↓reduceIte]
            exact (PolyEq.add_congr (hcep.shift.trans (PolyEq.shift_nil _)) (PolyEq.shift_nil _)).trans (PolyEq.add_nil_right _)
          · simp only [Co.poly, Elem.poly, hk, ↓reduceIte]
            exact PolyBound.add hcp (PolyBound.nil 2)
      | fix body =>
          obtain ⟨_, _, _, hbp, _⟩ := UnderPair.props body (UnderPair_of_SpineSafe hpe)
          refine ⟨by simp [Co.elimShift, Elem.elimShift, hce],
            by simp [Co.typShift, Elem.typShift, hct], ?_, ?_, hcn⟩
          · simp only [Co.epoly, Elem.epoly]
            exact (PolyEq.add_congr (hcep.shift.trans (PolyEq.shift_nil _)) (PolyEq.shift_nil _)).trans (PolyEq.add_nil_right _)
          · simp only [Co.poly, Elem.poly]
            exact PolyBound.add hcp (PolyBound.add PolyBound.omega hbp)

theorem SpineSafe_poly_csubstCo : ∀ {s n1 n2} {f : Fin n1 → Co s n2},
    (∀ i, UnderPair (f i) = true) → (c : Co s n1) → SpineSafe c = true →
    PolyEq (c.csubstCo f).poly c.poly
  | _, _, _, _, _, .id, _ => PolyEq.refl _
  | _, _, _, _, _, .var _, h | _, _, _, _, _, .both _ _, h | _, _, _, _, _, .distBoth _ _, h
  | _, _, _, _, _, .fldI _ _ _, h | _, _, _, _, _, .sngl _ _, h => by cases h
  | _, _, _, f, hf, .snoc c e, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      have ihc := SpineSafe_poly_csubstCo hf c h.1
      have hpe := h.2
      cases e with
      | top | bot | unfold | unfoldFree | fold | inl | inr | pair _ _ | all _ _ | inC _ _ =>
          simp only [Co.csubstCo, Elem.csubstCo, Co.poly, Elem.poly]
          exact PolyEq.add_congr ihc (PolyEq.refl _)
      | cvar _ | andL | andR | case _ _ | distL | prj _ | selS _ _ | typ _ _ _ | up _ _ | outC _ =>
          cases hpe
      | fld _ d =>
          have hd : UnderPair d = true := hpe
          have hd' : UnderPair (d.csubstCo f) = true :=
            (ProdAll_csubstCo (fun _ => true) hf d).2.1 hd
          simp only [Co.csubstCo, Elem.csubstCo, Co.poly, Elem.poly, hd, hd', ↓reduceIte]
          exact PolyEq.add_congr ihc (PolyEq.refl _)
      | mu d =>
          have hds : SpineSafe d = true := SpineSafe_of_liftCoerced hpe
          have hdu : UnderPair d = true := UnderPair_of_SpineSafe hds
          have hfw : ∀ i, UnderPair ((f i).weaken) = true := fun i =>
            ProdPair_rename (fun _ _ => rfl) (f i) (hf i)
          have hdu' : UnderPair (d.csubstCo (fun i => (f i).weaken)) = true :=
            (ProdAll_csubstCo (fun _ => true) hfw d).2.1 hdu
          have ihd := SpineSafe_poly_csubstCo hfw d hds
          simp only [Co.csubstCo, Elem.csubstCo, Co.poly, Elem.poly, hdu, hdu', ↓reduceIte]
          exact PolyEq.add_congr ihc ihd
      | dn _ k d =>
          simp only [ProdSpineElem, Bool.and_eq_true] at hpe
          have hk : PureK0 k = true := hpe.1
          have hk' : PureK0 (k.csubstCo f) = true := PureK_csubstCo _ f k hk
          simp only [Co.csubstCo, Elem.csubstCo, Co.poly, Elem.poly, hk, hk', ↓reduceIte]
          exact PolyEq.add_congr ihc (PolyEq.refl _)
      | conv k =>
          have hk : PureK0 k = true := hpe
          have hk' : PureK0 (k.csubstCo f) = true := PureK_csubstCo _ f k hk
          simp only [Co.csubstCo, Elem.csubstCo, Co.poly, Elem.poly, hk, hk', ↓reduceIte]
          exact PolyEq.add_congr ihc (PolyEq.refl _)
      | fix body =>
          have hf' : ∀ i, UnderPair (Fin.cases (.one (.cvar 0)) (fun j => (f j).cweaken) i) = true := by
            intro i; refine Fin.cases rfl (fun j => ?_) i
            change ProdPair (fun _ => true) ((f j).crename Fin.succ) = true
            rw [ProdPair_crename]; exact hf j
          have ihb := SpineSafe_poly_csubstCo hf' body hpe
          simp only [Co.csubstCo, Elem.csubstCo, Co.poly, Elem.poly]
          exact PolyEq.add_congr ihc (PolyEq.add_congr (PolyEq.refl _) ihb)

/-! ## 6. `Step.typShift_le` and `Step.measure_lt` -/

theorem Step.typShift_le {c c' : Co s 0} (st : Step c c') : c'.typShift ≤ c.typShift :=
  match st with
  | .snocL st0 => by have ih := Step.typShift_le st0; simp only [Co.typShift]; omega
  | .distStep st0 => by have ih := Step.typShift_le st0; simp only [Co.typShift]; omega
  | .snglK _ => by simp only [Co.typShift]; omega
  | .upK (k := k) (k' := k') _ st0 => by
      have ih := Step.typShift_le st0
      simp only [Co.typShift, Elem.typShift]
      cases hp : PureK0 k with
      | true =>
          have hp' := (PureK0_step st0 hp).1
          simp only [hp', ↓reduceIte]; omega
      | false =>
          cases hp' : PureK0 k' <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  | .dnK (k := k) (k' := k') _ st0 => by
      have ih := Step.typShift_le st0
      simp only [Co.typShift, Elem.typShift]
      cases hp : PureK0 k with
      | true =>
          have hp' := (PureK0_step st0 hp).1
          simp only [hp', ↓reduceIte]; omega
      | false =>
          cases hp' : PureK0 k' <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  | .convK _ _ => by simp only [Co.typShift, Elem.typShift]; omega
  | .foldUnfold _ | .foldUnfoldFree _ | .baseUnfoldFree _ => by
      simp only [Co.typShift, Elem.typShift]; omega
  | .muUnfold (c := c0) (p := p) (d := d) _ _ hok
  | .muUnfoldFree (c := c0) (p := p) (d := d) _ _ hok => by
      have hts := (Co.shifts_psubst (VarOnly.one p) d hok).2
      have happ := Co.typShift_append_le (Co.snoc c0 .unfold) (d.psubst (PathSubst.one p))
      cases hu : UnderPair d with
      | true =>
          have hu' : UnderPair (d.psubst (PathSubst.one p)) = true := by
            rw [UnderPair_psubst_eq (VarOnly.one p) d hok]; exact hu
          have h0 := (UnderPair.props _ hu').2.1
          simp only [Co.typShift, Elem.typShift, hu, ↓reduceIte] at happ ⊢; omega
      | false =>
          simp only [Co.typShift, Elem.typShift, hu, Bool.false_eq_true, ↓reduceIte] at happ ⊢; omega
  | .pairAndL (c := c0) (d1 := d1) _ | .inlCase (c := c0) (d1 := d1) _ => by
      have happ := Co.typShift_append_le c0 d1
      simp only [Co.typShift, Elem.typShift] at happ ⊢; omega
  | .pairAndR (c := c0) (d2 := d2) _ | .inrCase (c := c0) (d2 := d2) _ => by
      have happ := Co.typShift_append_le c0 d2
      simp only [Co.typShift, Elem.typShift] at happ ⊢; omega
  | .inOut (c := c0) (d := d) _ => by
      have happ := Co.typShift_append_le c0 d
      simp only [Co.typShift, Elem.typShift] at happ ⊢; omega
  | .bothAndL | .bothAndR | .bothDistL | .distInl _ | .distInr _ | .fldIPrj | .snglDone _ | .convDone _ _ => by
      simp only [Co.typShift, Elem.typShift]; omega
  | .pairDistL (c := c0) (d1 := d1) (d2 := d2) _ => by
      have h1 := Co.typShift_append_le c0 d1
      have h2 := Co.typShift_append_le c0 d2
      simp only [Co.typShift, Elem.typShift] at h1 h2 ⊢; omega
  | .fldPrj (c := c0) (a := a) (d := d) _ => by
      have happ := Co.typShift_append_le (Co.snoc c0 (.prj a)) d
      cases hu : UnderPair d with
      | true =>
          have h0 := (UnderPair.props d hu).2.1
          simp only [Co.typShift, Elem.typShift, hu, ↓reduceIte] at happ ⊢; omega
      | false =>
          simp only [Co.typShift, Elem.typShift, hu, Bool.false_eq_true, ↓reduceIte] at happ ⊢; omega
  | .upTyp (c := c0) (A := A) (k := k0) (d1 := d1) (d2 := d2) _ _ => by
      have happ := Co.typShift_append_le (Co.snoc c0 (.up A k0)) d2
      have hp : PureK0 (Co.snoc k0 (.typ A d1 d2)) = false := by simp [PureK, PureKElem]
      simp only [Co.typShift, Elem.typShift, hp, Bool.false_eq_true, ↓reduceIte] at happ ⊢
      split at happ <;> omega
  | .upBase _ _ | .dnBase _ _ => by
      simp only [Co.typShift, Elem.typShift]; split <;> omega
  | .dnTyp (c := c0) (A := A) (k := k0) (d1 := d1) (d2 := d2) (d := d) _ _ => by
      have happ := Co.typShift_append_le d d1
      have hp : PureK0 (Co.snoc k0 (.typ A d1 d2)) = false := by simp [PureK, PureKElem]
      simp only [Co.typShift, Elem.typShift, hp, Bool.false_eq_true, ↓reduceIte] at happ ⊢
      split <;> omega
  | .fix (c := c0) (body := body) _ hsp => by
      have hfix : UnderPair (.one (.fix body) : Co s 0) = true := by
        simpa [UnderPair, ProdPair, ProdPairElem, Co.one] using hsp
      have hsub : UnderPair (body.subst0 (.one (.fix body))) = true :=
        (ProdAll_csubstCo (fun _ => true) (fun i => Fin.cases hfix (fun j => Fin.elim0 j) i) body).2.1
          (UnderPair_of_SpineSafe hsp)
      have h0 := (UnderPair.props _ hsub).2.1
      have happ := Co.typShift_append_le c0 (body.subst0 (.one (.fix body)))
      simp only [Co.typShift, Elem.typShift] at happ ⊢; omega

/-- Strict lexicographic order on `(epoly, poly, size)`. -/
def CoLt (c1 c2 : Co s 0) : Prop :=
  PolyLt c1.epoly c2.epoly ∨
  (PolyEq c1.epoly c2.epoly ∧ PolyLt c1.poly c2.poly) ∨
  (PolyEq c1.epoly c2.epoly ∧ PolyEq c1.poly c2.poly ∧ c1.size < c2.size)

private theorem CoLt.of_le_le_lt {c1 c2 : Co s 0}
    (he : PolyLe c1.epoly c2.epoly) (hp : PolyLe c1.poly c2.poly) (hs : c1.size < c2.size) :
    CoLt c1 c2 := by
  rcases he with he | he
  · exact .inl he
  · rcases hp with hp | hp
    · exact .inr (.inl ⟨he, hp⟩)
    · exact .inr (.inr ⟨he, hp, hs⟩)

private theorem CoLt.of_le_lt {c1 c2 : Co s 0}
    (he : PolyLe c1.epoly c2.epoly) (hp : PolyLt c1.poly c2.poly) : CoLt c1 c2 := by
  rcases he with he | he
  · exact .inl he
  · exact .inr (.inl ⟨he, hp⟩)

private theorem size_lt_of_zero_zero {k k' : Co s 0}
    (hlt : CoLt k' k) (he : PolyEq k.epoly []) (hp : PolyEq k.poly []) : k'.size < k.size := by
  rcases hlt with h1 | ⟨_, h2⟩ | ⟨_, _, h3⟩
  · exact (PolyLt.not_lt_zero (h1.congr (PolyEq.refl _) he)).elim
  · exact (PolyLt.not_lt_zero (h2.congr (PolyEq.refl _) hp)).elim
  · exact h3

theorem Step.measure_lt {c c' : Co s 0} (st : Step c c') : CoLt c' c :=
  match st with
  | .snocL (c := c0) (c' := c0') (e := e) st0 => by
      have ih := Step.measure_lt st0
      have hts := st0.typShift_le
      have hte : PolyLe (Poly.shift c0'.typShift e.epoly) (Poly.shift c0.typShift e.epoly) :=
        PolyLe.le_shift_of_le hts e.epoly
      rcases ih with he | ⟨he, hp⟩ | ⟨he, hp, hs⟩
      · exact .inl (PolyLt.add_lt_le (he.shift e.elimShift) hte)
      · refine CoLt.of_le_lt ((PolyLe.of_eq he.shift).add_add hte) ?_
        cases e <;> simp only [Co.poly]
        all_goals first | exact hp.shift2 | exact hp.add_right _
      · refine CoLt.of_le_le_lt ((PolyLe.of_eq he.shift).add_add hte) ?_ (by simp [Co.size]; omega)
        cases e <;> simp only [Co.poly]
        all_goals first | exact .inr hp.shift2 | exact .inr (PolyEq.add_congr hp (PolyEq.refl _))
  | .distStep st0 => by
      have ih := Step.measure_lt st0
      rcases ih with he | ⟨he, hp⟩ | ⟨he, hp, hs⟩
      · exact .inl ((he.add_right _).add_left [1])
      · exact .inr (.inl ⟨PolyEq.add_congr (PolyEq.refl _) (PolyEq.add_congr he (PolyEq.refl _)), hp.add_right _⟩)
      · exact .inr (.inr ⟨PolyEq.add_congr (PolyEq.refl _) (PolyEq.add_congr he (PolyEq.refl _)),
          PolyEq.add_congr hp (PolyEq.refl _), by simp [Co.size]; omega⟩)
  | .snglK (k := k) (k' := k') (c := c0) st0 => by
      have ih := Step.measure_lt st0
      cases hpk : PureK0 k with
      | true =>
          obtain ⟨hpk', hsz⟩ := PureK0_step st0 hpk
          refine .inr (.inr ⟨?_, ?_, by simp [Co.size]; omega⟩) <;>
            simp only [Co.epoly, Co.poly, hpk, hpk', ↓reduceIte] <;> exact PolyEq.refl _
      | false =>
          cases hpk' : PureK0 k' with
          | false =>
              rcases ih with he | ⟨he, hp⟩ | ⟨he, hp, hs⟩
              · exact .inl (by simp only [Co.epoly, hpk, hpk', Bool.false_eq_true, ↓reduceIte]; exact he.add_right _)
              · refine .inr (.inl ⟨?_, ?_⟩) <;>
                  simp only [Co.epoly, Co.poly, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                · exact PolyEq.add_congr he (PolyEq.refl _)
                · exact hp.add_right _
              · refine .inr (.inr ⟨?_, ?_, by simp [Co.size]; omega⟩) <;>
                  simp only [Co.epoly, Co.poly, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                · exact PolyEq.add_congr he (PolyEq.refl _)
                · exact PolyEq.add_congr hp (PolyEq.refl _)
          | true =>
              rcases PolyLe.zero_le k.epoly with hke | hke
              · exact .inl (by
                  simp only [Co.epoly, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                  exact hke.add_right c0.epoly)
              · rcases PolyLe.zero_le k.poly with hkp | hkp
                · refine .inr (.inl ⟨?_, ?_⟩) <;>
                    simp only [Co.epoly, Co.poly, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                  · exact PolyEq.add_congr hke (PolyEq.refl _)
                  · exact hkp.add_right c0.poly
                · have hsz := size_lt_of_zero_zero ih hke.symm hkp.symm
                  refine .inr (.inr ⟨?_, ?_, by simp [Co.size]; omega⟩) <;>
                    simp only [Co.epoly, Co.poly, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                  · exact PolyEq.add_congr hke (PolyEq.refl _)
                  · exact PolyEq.add_congr hkp (PolyEq.refl _)
  | .upK (c := c0) (k := k) (k' := k') _ st0 => by
      have ih := Step.measure_lt st0
      have hts := st0.typShift_le
      cases hpk : PureK0 k with
      | true =>
          obtain ⟨hpk', hsz⟩ := PureK0_step st0 hpk
          refine .inr (.inr ⟨?_, ?_, by simp [Co.size, Elem.size]; omega⟩) <;>
            simp only [Co.epoly, Elem.epoly, Elem.elimShift, Co.poly, Elem.poly, hpk, hpk', ↓reduceIte] <;>
            exact PolyEq.refl _
      | false =>
          cases hpk' : PureK0 k' with
          | false =>
              have hsh : PolyLe (Poly.shift k'.typShift c0.epoly) (Poly.shift k.typShift c0.epoly) :=
                PolyLe.le_shift_of_le hts c0.epoly
              rcases ih with he | ⟨he, hp⟩ | ⟨he, hp, hs⟩
              · exact .inl (by
                  simp only [Co.epoly, Elem.epoly, Elem.elimShift, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                  exact PolyLt.add_le_lt hsh ((he.add_left [1]).shift c0.typShift))
              · refine CoLt.of_le_lt ?_ ?_ <;>
                  simp only [Co.epoly, Elem.epoly, Elem.elimShift, Co.poly, Elem.poly, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                · exact hsh.add_add (.inr (PolyEq.add_congr (PolyEq.refl _) he).shift)
                · exact hp.add_left c0.poly
              · refine CoLt.of_le_le_lt ?_ ?_ (by simp [Co.size, Elem.size]; omega) <;>
                  simp only [Co.epoly, Elem.epoly, Elem.elimShift, Co.poly, Elem.poly, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                · exact hsh.add_add (.inr (PolyEq.add_congr (PolyEq.refl _) he).shift)
                · exact .inr (PolyEq.add_congr (PolyEq.refl _) hp)
          | true =>
              have hsh : PolyLe (Poly.shift 0 c0.epoly) (Poly.shift k.typShift c0.epoly) :=
                PolyLe.le_shift_of_le (Nat.zero_le _) c0.epoly
              rcases PolyLe.zero_le k.epoly with hke | hke
              · exact .inl (by
                  simp only [Co.epoly, Elem.epoly, Elem.elimShift, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                  exact PolyLt.add_le_lt hsh ((hke.add_left [1]).shift c0.typShift))
              · rcases PolyLe.zero_le k.poly with hkp | hkp
                · refine CoLt.of_le_lt ?_ ?_ <;>
                    simp only [Co.epoly, Elem.epoly, Elem.elimShift, Co.poly, Elem.poly, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                  · exact hsh.add_add (.inr (PolyEq.add_congr (PolyEq.refl _) hke).shift)
                  · exact hkp.add_left c0.poly
                · have hsz := size_lt_of_zero_zero ih hke.symm hkp.symm
                  refine CoLt.of_le_le_lt ?_ ?_ (by simp [Co.size, Elem.size]; omega) <;>
                    simp only [Co.epoly, Elem.epoly, Elem.elimShift, Co.poly, Elem.poly, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                  · exact hsh.add_add (.inr (PolyEq.add_congr (PolyEq.refl _) hke).shift)
                  · exact .inr (PolyEq.add_congr (PolyEq.refl _) hkp)
  | .dnK (c := c0) (k := k) (k' := k') (d := d) _ st0 => by
      have ih := Step.measure_lt st0
      have hts := st0.typShift_le
      cases hpk : PureK0 k with
      | true =>
          obtain ⟨hpk', hsz⟩ := PureK0_step st0 hpk
          refine .inr (.inr ⟨?_, ?_, by simp [Co.size, Elem.size]; omega⟩) <;>
            simp only [Co.epoly, Elem.epoly, Elem.elimShift, Co.poly, Elem.poly, hpk, hpk', ↓reduceIte] <;>
            exact PolyEq.refl _
      | false =>
          cases hpk' : PureK0 k' with
          | false =>
              have hsh1 : PolyLe (Poly.shift (d.elimShift + k'.typShift) c0.epoly)
                  (Poly.shift (d.elimShift + k.typShift) c0.epoly) :=
                PolyLe.le_shift_of_le (Nat.add_le_add_left hts _) c0.epoly
              have hsh2 : PolyLe (Poly.shift k'.typShift d.epoly) (Poly.shift k.typShift d.epoly) :=
                PolyLe.le_shift_of_le hts d.epoly
              rcases ih with he | ⟨he, hp⟩ | ⟨he, hp, hs⟩
              · exact .inl (by
                  simp only [Co.epoly, Elem.epoly, Elem.elimShift, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                  exact PolyLt.add_le_lt hsh1 ((PolyLt.add_le_lt hsh2 (he.shift d.typShift)).shift c0.typShift))
              · refine CoLt.of_le_lt ?_ ?_ <;>
                  simp only [Co.epoly, Elem.epoly, Elem.elimShift, Co.poly, Elem.poly, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                · exact hsh1.add_add ((hsh2.add_add (.inr he.shift)).shift)
                · exact hp.add_left c0.poly
              · refine CoLt.of_le_le_lt ?_ ?_ (by simp [Co.size, Elem.size]; omega) <;>
                  simp only [Co.epoly, Elem.epoly, Elem.elimShift, Co.poly, Elem.poly, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                · exact hsh1.add_add ((hsh2.add_add (.inr he.shift)).shift)
                · exact .inr (PolyEq.add_congr (PolyEq.refl _) hp)
          | true =>
              have hsh1 : PolyLe (Poly.shift (d.elimShift + 0) c0.epoly)
                  (Poly.shift (d.elimShift + k.typShift) c0.epoly) :=
                PolyLe.le_shift_of_le (Nat.add_le_add_left (Nat.zero_le _) _) c0.epoly
              have hsh2 : PolyLe (Poly.shift 0 d.epoly) (Poly.shift k.typShift d.epoly) :=
                PolyLe.le_shift_of_le (Nat.zero_le _) d.epoly
              rcases PolyLe.zero_le k.epoly with hke | hke
              · exact .inl (by
                  simp only [Co.epoly, Elem.epoly, Elem.elimShift, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                  have hksh : PolyLt [] (Poly.shift d.typShift k.epoly) :=
                    (hke.shift d.typShift).congr (PolyEq.shift_nil _) (PolyEq.refl _)
                  exact PolyLt.add_le_lt hsh1 ((PolyLt.add_le_lt hsh2 hksh).shift c0.typShift))
              · rcases PolyLe.zero_le k.poly with hkp | hkp
                · refine CoLt.of_le_lt ?_ ?_ <;>
                    simp only [Co.epoly, Elem.epoly, Elem.elimShift, Co.poly, Elem.poly, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                  · have hksh : PolyEq [] (Poly.shift d.typShift k.epoly) :=
                      (PolyEq.shift_nil d.typShift).symm.trans hke.shift
                    exact hsh1.add_add ((hsh2.add_add (.inr hksh)).shift)
                  · exact hkp.add_left c0.poly
                · have hsz := size_lt_of_zero_zero ih hke.symm hkp.symm
                  refine CoLt.of_le_le_lt ?_ ?_ (by simp [Co.size, Elem.size]; omega) <;>
                    simp only [Co.epoly, Elem.epoly, Elem.elimShift, Co.poly, Elem.poly, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                  · have hksh : PolyEq [] (Poly.shift d.typShift k.epoly) :=
                      (PolyEq.shift_nil d.typShift).symm.trans hke.shift
                    exact hsh1.add_add ((hsh2.add_add (.inr hksh)).shift)
                  · exact .inr (PolyEq.add_congr (PolyEq.refl _) hkp)
  | .convK (c := c0) (k := k) (k' := k') _ st0 => by
      have ih := Step.measure_lt st0
      cases hpk : PureK0 k with
      | true =>
          obtain ⟨hpk', hsz⟩ := PureK0_step st0 hpk
          refine .inr (.inr ⟨?_, ?_, by simp [Co.size, Elem.size]; omega⟩) <;>
            simp only [Co.epoly, Elem.epoly, Elem.elimShift, Co.poly, Elem.poly, hpk, hpk', ↓reduceIte] <;>
            exact PolyEq.refl _
      | false =>
          cases hpk' : PureK0 k' with
          | false =>
              rcases ih with he | ⟨he, hp⟩ | ⟨he, hp, hs⟩
              · exact .inl (by
                  simp only [Co.epoly, Elem.epoly, Elem.elimShift, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                  exact (he.shift c0.typShift).add_left _)
              · refine .inr (.inl ⟨?_, ?_⟩) <;>
                  simp only [Co.epoly, Elem.epoly, Elem.elimShift, Co.poly, Elem.poly, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                · exact PolyEq.add_congr (PolyEq.refl _) he.shift
                · exact hp.add_left c0.poly
              · refine .inr (.inr ⟨?_, ?_, by simp [Co.size, Elem.size]; omega⟩) <;>
                  simp only [Co.epoly, Elem.epoly, Elem.elimShift, Co.poly, Elem.poly, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                · exact PolyEq.add_congr (PolyEq.refl _) he.shift
                · exact PolyEq.add_congr (PolyEq.refl _) hp
          | true =>
              rcases PolyLe.zero_le k.epoly with hke | hke
              · exact .inl (by
                  simp only [Co.epoly, Elem.epoly, Elem.elimShift, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                  exact (hke.shift c0.typShift).add_left _)
              · rcases PolyLe.zero_le k.poly with hkp | hkp
                · refine .inr (.inl ⟨?_, ?_⟩) <;>
                    simp only [Co.epoly, Elem.epoly, Elem.elimShift, Co.poly, Elem.poly, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                  · exact PolyEq.add_congr (PolyEq.refl _) hke.shift
                  · exact hkp.add_left c0.poly
                · have hsz := size_lt_of_zero_zero ih hke.symm hkp.symm
                  refine .inr (.inr ⟨?_, ?_, by simp [Co.size, Elem.size]; omega⟩) <;>
                    simp only [Co.epoly, Elem.epoly, Elem.elimShift, Co.poly, Elem.poly, hpk, hpk', Bool.false_eq_true, ↓reduceIte]
                  · exact PolyEq.add_congr (PolyEq.refl _) hke.shift
                  · exact PolyEq.add_congr (PolyEq.refl _) hkp
  | .foldUnfold _ | .foldUnfoldFree _ => by
      refine .inr (.inr ⟨?_, ?_, by simp [Co.size, Elem.size]; omega⟩)
      · simp only [Co.epoly, Elem.epoly, Elem.elimShift, Co.typShift, Elem.typShift]
        refine (PolyEq.add_nil_right _).symm.trans (PolyEq.add_congr ?_ (PolyEq.shift_nil _).symm)
        refine (PolyEq.add_nil_right _).symm.trans (PolyEq.add_congr (PolyEq.refl _) (PolyEq.shift_nil _).symm)
      · simp only [Co.poly, Elem.poly]
        exact (PolyEq.add_nil_right _).symm.trans (PolyEq.add_congr (PolyEq.add_nil_right _).symm (PolyEq.refl _))
  | .baseUnfoldFree _ => by
      exact .inr (.inr ⟨PolyEq.refl _, PolyEq.refl _, by simp [Co.size, Elem.size]⟩)
  | .muUnfold (c := c0) (p := p) (d := d) _ _ hok
  | .muUnfoldFree (c := c0) (p := p) (d := d) _ _ hok => by
      have hsh := Co.shifts_psubst (VarOnly.one p) d hok
      have hms := Co.measures_psubst (VarOnly.one p) d hok
      have hu_eq := UnderPair_psubst_eq (VarOnly.one p) d hok
      cases hu : UnderPair d with
      | false =>
          refine .inl ?_
          have happ := Co.epoly_append_le (Co.snoc c0 .unfold) (d.psubst (PathSubst.one p))
          have hce : PolyEq (Co.snoc c0 .unfold).epoly c0.epoly := by
            simp only [Co.epoly, Elem.epoly, Elem.elimShift]
            exact (PolyEq.add_congr (PolyEq.shift_zero _) (PolyEq.shift_nil _)).trans (PolyEq.add_nil_right _)
          have hcts : (Co.snoc c0 .unfold).typShift = c0.typShift := by simp [Co.typShift, Elem.typShift]
          have h1 : PolyLe ((Co.snoc c0 .unfold).append (d.psubst (PathSubst.one p))).epoly
              (Poly.add (Poly.shift d.elimShift c0.epoly) (Poly.shift c0.typShift d.epoly)) := by
            refine happ.trans (.inr ?_)
            rw [hsh.1, hcts, hms.1]
            exact PolyEq.add_congr hce.shift (PolyEq.refl _)
          have h2 : PolyLt (Poly.add (Poly.shift d.elimShift c0.epoly) (Poly.shift c0.typShift d.epoly))
              (Poly.add (Poly.shift d.elimShift c0.epoly) (Poly.shift c0.typShift (Poly.add [1] d.epoly))) := by
            refine PolyLt.add_left _ (PolyLt.shift c0.typShift ?_)
            exact (PolyLt.zero_lt_one.add_right d.epoly).congr (PolyEq.add_nil_left _) (PolyEq.refl _)
          have h3 : PolyEq (Poly.add (Poly.shift d.elimShift c0.epoly) (Poly.shift c0.typShift (Poly.add [1] d.epoly)))
              (Co.snoc (Co.snoc c0 (.mu d)) .unfold).epoly := by
            simp only [Co.epoly, Elem.epoly, Elem.elimShift, hu, Bool.false_eq_true, ↓reduceIte]
            exact (PolyEq.add_nil_right _).symm.trans
              (PolyEq.add_congr (PolyEq.shift_zero _).symm (PolyEq.shift_nil _).symm)
          have h3' : PolyEq (Co.snoc (Co.snoc c0 (.mu d)) .unfold).epoly
              (Co.snoc (Co.snoc c0 (.mu d)) .unfoldFree).epoly := PolyEq.refl _
          first
          | exact PolyLt.lt_of_le_of_lt h1 (h2.congr (PolyEq.refl _) h3)
          | exact PolyLt.lt_of_le_of_lt h1 (h2.congr (PolyEq.refl _) (h3.trans h3'))
      | true =>
          have hu' : UnderPair (d.psubst (PathSubst.one p)) = true := by rw [hu_eq]; exact hu
          obtain ⟨hde, _, hdep, _, hdn⟩ := UnderPair.props _ hu'
          have happ_e := Co.epoly_append_le (Co.snoc c0 .unfold) (d.psubst (PathSubst.one p))
          have hce : PolyEq (Co.snoc c0 .unfold).epoly c0.epoly := by
            simp only [Co.epoly, Elem.epoly, Elem.elimShift]
            exact (PolyEq.add_congr (PolyEq.shift_zero _) (PolyEq.shift_nil _)).trans (PolyEq.add_nil_right _)
          have h_lhs_e : PolyEq (Co.snoc (Co.snoc c0 (.mu d)) .unfold).epoly c0.epoly := by
            simp only [Co.epoly, Elem.epoly, Elem.elimShift, hu, ↓reduceIte]
            refine (PolyEq.add_congr (PolyEq.shift_zero _) (PolyEq.shift_nil _)).trans ?_
            refine (PolyEq.add_nil_right _).trans ?_
            exact (PolyEq.add_congr (PolyEq.shift_zero _) (PolyEq.shift_nil _)).trans (PolyEq.add_nil_right _)
          have he_le : PolyLe ((Co.snoc c0 .unfold).append (d.psubst (PathSubst.one p))).epoly
              (Co.snoc (Co.snoc c0 (.mu d)) .unfold).epoly := by
            refine happ_e.trans (.inr ?_)
            rw [hde]
            refine (PolyEq.add_congr (PolyEq.shift_zero _ |>.trans hce) (hdep.shift.trans (PolyEq.shift_nil _))).trans ?_
            exact (PolyEq.add_nil_right _).trans h_lhs_e.symm
          have hp_eq : PolyEq ((Co.snoc c0 .unfold).append (d.psubst (PathSubst.one p))).poly
              (Co.snoc (Co.snoc c0 (.mu d)) .unfold).poly := by
            refine (Co.poly_append_of_noPrj _ _ hdn).trans ?_
            simp only [Co.poly, Elem.poly, hu, ↓reduceIte, hms.2.1]
            exact (PolyEq.add_congr (PolyEq.add_nil_right _) (PolyEq.refl _)).trans (PolyEq.add_nil_right _).symm
          have hsz := Co.size_append_le (Co.snoc c0 .unfold) (d.psubst (PathSubst.one p))
          exact CoLt.of_le_le_lt he_le (.inr hp_eq) (by
            simp only [Co.size, Elem.size] at hsz ⊢; omega)
  | .pairAndL (c := c0) (d1 := d1) (d2 := d2) _ => by
      refine .inl ?_
      have happ := Co.epoly_append_le c0 d1
      have h1 : PolyLe (Poly.add (Poly.shift d1.elimShift c0.epoly) (Poly.shift c0.typShift d1.epoly))
          (Poly.add (Poly.shift (max d1.elimShift d2.elimShift) c0.epoly)
            (Poly.shift c0.typShift (Poly.add d1.epoly d2.epoly))) := by
        refine (PolyLe.le_shift_of_le (Nat.le_max_left _ _) c0.epoly).add_add ?_
        exact ((PolyLe.zero_le d2.epoly).add_left d1.epoly |>.congr (PolyEq.add_nil_right _) (PolyEq.refl _)).shift
      have h2 : PolyLt (Poly.add (Poly.shift (max d1.elimShift d2.elimShift) c0.epoly)
            (Poly.shift c0.typShift (Poly.add d1.epoly d2.epoly)))
          (Co.snoc (Co.snoc c0 (.pair d1 d2)) .andL).epoly := by
        simp only [Co.epoly, Elem.epoly, Elem.elimShift]
        exact ((PolyLt.zero_lt_shift_one _).add_left _).congr
          ((PolyEq.add_nil_right _).trans (PolyEq.shift_zero _).symm)
          (PolyEq.add_congr (PolyEq.shift_zero _).symm (PolyEq.refl _))
      exact PolyLt.lt_of_le_of_lt (happ.trans h1) h2
  | .pairAndR (c := c0) (d1 := d1) (d2 := d2) _ => by
      refine .inl ?_
      have happ := Co.epoly_append_le c0 d2
      have h1 : PolyLe (Poly.add (Poly.shift d2.elimShift c0.epoly) (Poly.shift c0.typShift d2.epoly))
          (Poly.add (Poly.shift (max d1.elimShift d2.elimShift) c0.epoly)
            (Poly.shift c0.typShift (Poly.add d1.epoly d2.epoly))) := by
        refine (PolyLe.le_shift_of_le (Nat.le_max_right _ _) c0.epoly).add_add ?_
        exact ((PolyLe.zero_le d1.epoly).add_right d2.epoly |>.congr (PolyEq.add_nil_left _) (PolyEq.refl _)).shift
      have h2 : PolyLt (Poly.add (Poly.shift (max d1.elimShift d2.elimShift) c0.epoly)
            (Poly.shift c0.typShift (Poly.add d1.epoly d2.epoly)))
          (Co.snoc (Co.snoc c0 (.pair d1 d2)) .andR).epoly := by
        simp only [Co.epoly, Elem.epoly, Elem.elimShift]
        exact ((PolyLt.zero_lt_shift_one _).add_left _).congr
          ((PolyEq.add_nil_right _).trans (PolyEq.shift_zero _).symm)
          (PolyEq.add_congr (PolyEq.shift_zero _).symm (PolyEq.refl _))
      exact PolyLt.lt_of_le_of_lt (happ.trans h1) h2
  | .bothAndL (c1 := c1) (c2 := c2) => by
      refine .inl ?_
      simp only [Co.epoly, Elem.epoly, Elem.elimShift]
      have h1 : PolyLe c1.epoly (Poly.add c1.epoly c2.epoly) :=
        ((PolyLe.zero_le c2.epoly).add_left c1.epoly).congr (PolyEq.add_nil_right _) (PolyEq.refl _)
      exact PolyLt.lt_of_le_of_lt h1
        (((PolyLt.zero_lt_shift_one _).add_left _).congr (PolyEq.add_nil_right _) (PolyEq.refl _))
  | .bothAndR (c1 := c1) (c2 := c2) => by
      refine .inl ?_
      simp only [Co.epoly, Elem.epoly, Elem.elimShift]
      have h1 : PolyLe c2.epoly (Poly.add c1.epoly c2.epoly) :=
        ((PolyLe.zero_le c1.epoly).add_right c2.epoly).congr (PolyEq.add_nil_left _) (PolyEq.refl _)
      exact PolyLt.lt_of_le_of_lt h1
        (((PolyLt.zero_lt_shift_one _).add_left _).congr (PolyEq.add_nil_right _) (PolyEq.refl _))
  | .inlCase (c := c0) (d1 := d1) (d2 := d2) _ => by
      refine .inl ?_
      have happ := Co.epoly_append_le c0 d1
      have h1 : PolyLe (Poly.add (Poly.shift d1.elimShift c0.epoly) (Poly.shift c0.typShift d1.epoly))
          (Poly.add (Poly.shift (max d1.elimShift d2.elimShift) c0.epoly)
            (Poly.shift c0.typShift (Poly.add d1.epoly d2.epoly))) := by
        refine (PolyLe.le_shift_of_le (Nat.le_max_left _ _) c0.epoly).add_add ?_
        exact ((PolyLe.zero_le d2.epoly).add_left d1.epoly |>.congr (PolyEq.add_nil_right _) (PolyEq.refl _)).shift
      have h2 : PolyLt (Poly.add (Poly.shift (max d1.elimShift d2.elimShift) c0.epoly)
            (Poly.shift c0.typShift (Poly.add d1.epoly d2.epoly)))
          (Co.snoc (Co.snoc c0 .inl) (.case d1 d2)).epoly := by
        simp only [Co.epoly, Elem.epoly, Elem.elimShift, Co.typShift, Elem.typShift, Nat.add_zero]
        refine PolyLt.add_le_lt ?_ (PolyLt.shift c0.typShift ?_)
        · exact .inr ((PolyEq.add_nil_right _).symm.trans (PolyEq.add_congr (PolyEq.shift_zero _).symm (PolyEq.shift_nil _).symm)).shift
        · exact (PolyLt.zero_lt_one.add_right _).congr (PolyEq.add_nil_left _) (PolyEq.refl _)
      exact PolyLt.lt_of_le_of_lt (happ.trans h1) h2
  | .inrCase (c := c0) (d1 := d1) (d2 := d2) _ => by
      refine .inl ?_
      have happ := Co.epoly_append_le c0 d2
      have h1 : PolyLe (Poly.add (Poly.shift d2.elimShift c0.epoly) (Poly.shift c0.typShift d2.epoly))
          (Poly.add (Poly.shift (max d1.elimShift d2.elimShift) c0.epoly)
            (Poly.shift c0.typShift (Poly.add d1.epoly d2.epoly))) := by
        refine (PolyLe.le_shift_of_le (Nat.le_max_right _ _) c0.epoly).add_add ?_
        exact ((PolyLe.zero_le d1.epoly).add_right d2.epoly |>.congr (PolyEq.add_nil_left _) (PolyEq.refl _)).shift
      have h2 : PolyLt (Poly.add (Poly.shift (max d1.elimShift d2.elimShift) c0.epoly)
            (Poly.shift c0.typShift (Poly.add d1.epoly d2.epoly)))
          (Co.snoc (Co.snoc c0 .inr) (.case d1 d2)).epoly := by
        simp only [Co.epoly, Elem.epoly, Elem.elimShift, Co.typShift, Elem.typShift, Nat.add_zero]
        refine PolyLt.add_le_lt ?_ (PolyLt.shift c0.typShift ?_)
        · exact .inr ((PolyEq.add_nil_right _).symm.trans (PolyEq.add_congr (PolyEq.shift_zero _).symm (PolyEq.shift_nil _).symm)).shift
        · exact (PolyLt.zero_lt_one.add_right _).congr (PolyEq.add_nil_left _) (PolyEq.refl _)
      exact PolyLt.lt_of_le_of_lt (happ.trans h1) h2
  | .pairDistL (c := c0) (d1 := d1) (d2 := d2) _ => by
      refine .inl ?_
      let P := Poly.shift (max d1.elimShift d2.elimShift) c0.epoly
      let Q := Poly.shift c0.typShift (Poly.add d1.epoly d2.epoly)
      have h1 := Co.epoly_append_le c0 d1
      have h2 := Co.epoly_append_le c0 d2
      have h1' : PolyLe (c0.append d1).epoly (Poly.add P (Poly.shift c0.typShift d1.epoly)) :=
        h1.trans ((PolyLe.le_shift_of_le (Nat.le_max_left _ _) c0.epoly).add_right _)
      have h2' : PolyLe (c0.append d2).epoly (Poly.add P (Poly.shift c0.typShift d2.epoly)) :=
        h2.trans ((PolyLe.le_shift_of_le (Nat.le_max_right _ _) c0.epoly).add_right _)
      have hrhs : PolyLe (Co.distBoth (c0.append d1) (c0.append d2)).epoly
          (Poly.add (Poly.add P P) (Poly.add Q [1])) := by
        simp only [Co.epoly]
        refine (h1'.add_add h2').add_left [1] |>.trans (.inr fun i => ?_)
        simp only [Q, Poly.getD_add, Poly.getD_shift]; split <;> omega
      have hmid : PolyLt (Poly.add (Poly.add P P) (Poly.add Q [1]))
          (Poly.add (Poly.shift 1 (Poly.add P Q)) [2]) := Poly.distL_lt P Q
      have hlhs : PolyLe (Poly.add (Poly.shift 1 (Poly.add P Q)) [2])
          (Co.snoc (Co.snoc c0 (.pair d1 d2)) .distL).epoly := by
        simp only [Co.epoly, Elem.epoly, Elem.elimShift]
        exact (PolyLe.refl _).add_add
          ((PolyLe.le_shift_of_le (Nat.zero_le _) [2]).congr (PolyEq.shift_zero _) (PolyEq.refl _))
      exact (PolyLt.lt_of_le_of_lt hrhs hmid).lt_of_lt_of_le hlhs
  | .bothDistL (c1 := c1) (c2 := c2) => by
      refine .inl ?_
      simp only [Co.epoly, Elem.epoly, Elem.elimShift]
      have hsh : PolyLe (Poly.add c1.epoly c2.epoly) (Poly.shift 1 (Poly.add c1.epoly c2.epoly)) :=
        (PolyLe.le_shift_of_le (Nat.zero_le 1) _).congr (PolyEq.shift_zero _) (PolyEq.refl _)
      have h2 : PolyLt [1] (Poly.shift (max c1.typShift c2.typShift) [2]) :=
        PolyLt.one_lt_two.lt_of_lt_of_le
          ((PolyLe.le_shift_of_le (Nat.zero_le _) [2]).congr (PolyEq.shift_zero _) (PolyEq.refl _))
      exact (PolyLt.add_le_lt hsh h2).congr (PolyEq.add_comm _ _) (PolyEq.refl _)
  | .distInl (c1 := c1) (c2 := c2) _ | .distInr (c1 := c1) (c2 := c2) _ => by
      refine .inl ?_
      simp only [Co.epoly, Elem.epoly, Elem.elimShift, Co.typShift]
      have h1 : PolyEq (Poly.add (Poly.shift 0 c1.epoly) (Poly.shift c1.typShift [])) c1.epoly :=
        (PolyEq.add_congr (PolyEq.shift_zero _) (PolyEq.shift_nil _)).trans (PolyEq.add_nil_right _)
      have hr : PolyEq (Poly.add (Poly.shift 0 (Poly.add c1.epoly c2.epoly)) (Poly.shift (max c1.typShift c2.typShift) []))
          (Poly.add c1.epoly c2.epoly) :=
        (PolyEq.add_congr (PolyEq.shift_zero _) (PolyEq.shift_nil _)).trans (PolyEq.add_nil_right _)
      have hl : PolyEq (Poly.add [1] (Poly.add (Poly.add (Poly.shift 0 c1.epoly) (Poly.shift c1.typShift [])) c2.epoly))
          (Poly.add [1] (Poly.add c1.epoly c2.epoly)) :=
        PolyEq.add_congr (PolyEq.refl _) (PolyEq.add_congr h1 (PolyEq.refl _))
      exact (PolyLt.zero_lt_one.add_right (Poly.add c1.epoly c2.epoly)).congr
        ((PolyEq.add_nil_left _).trans hr.symm) hl.symm
  | .fldPrj (c := c0) (a := a) (d := d) _ => by
      cases hu : UnderPair d with
      | false =>
          refine .inl ?_
          have happ := Co.epoly_append_le (Co.snoc c0 (.prj a)) d
          have hce : PolyEq (Co.snoc c0 (.prj a)).epoly c0.epoly := by
            simp only [Co.epoly, Elem.epoly, Elem.elimShift]
            exact (PolyEq.add_congr (PolyEq.shift_zero _) (PolyEq.shift_nil _)).trans (PolyEq.add_nil_right _)
          have hcts : (Co.snoc c0 (.prj a)).typShift = c0.typShift := by simp [Co.typShift, Elem.typShift]
          have h1 : PolyLe ((Co.snoc c0 (.prj a)).append d).epoly
              (Poly.add (Poly.shift d.elimShift c0.epoly) (Poly.shift c0.typShift d.epoly)) := by
            refine happ.trans (.inr ?_)
            rw [hcts]; exact PolyEq.add_congr hce.shift (PolyEq.refl _)
          have h2 : PolyLt (Poly.add (Poly.shift d.elimShift c0.epoly) (Poly.shift c0.typShift d.epoly))
              (Poly.add (Poly.shift d.elimShift c0.epoly) (Poly.shift c0.typShift (Poly.add [1] d.epoly))) :=
            PolyLt.add_left _ (PolyLt.shift c0.typShift
              ((PolyLt.zero_lt_one.add_right d.epoly).congr (PolyEq.add_nil_left _) (PolyEq.refl _)))
          have h3 : PolyEq (Poly.add (Poly.shift d.elimShift c0.epoly) (Poly.shift c0.typShift (Poly.add [1] d.epoly)))
              (Co.snoc (Co.snoc c0 (.fld a d)) (.prj a)).epoly := by
            simp only [Co.epoly, Elem.epoly, Elem.elimShift, hu, Bool.false_eq_true, ↓reduceIte]
            exact (PolyEq.add_nil_right _).symm.trans
              (PolyEq.add_congr (PolyEq.shift_zero _).symm (PolyEq.shift_nil _).symm)
          exact PolyLt.lt_of_le_of_lt h1 (h2.congr (PolyEq.refl _) h3)
      | true =>
          obtain ⟨hde, _, hdep, hdp, hdn⟩ := UnderPair.props d hu
          have happ_e := Co.epoly_append_le (Co.snoc c0 (.prj a)) d
          have hce : PolyEq (Co.snoc c0 (.prj a)).epoly c0.epoly := by
            simp only [Co.epoly, Elem.epoly, Elem.elimShift]
            exact (PolyEq.add_congr (PolyEq.shift_zero _) (PolyEq.shift_nil _)).trans (PolyEq.add_nil_right _)
          have h_lhs_e : PolyEq (Co.snoc (Co.snoc c0 (.fld a d)) (.prj a)).epoly c0.epoly := by
            simp only [Co.epoly, Elem.epoly, Elem.elimShift, hu, ↓reduceIte]
            refine (PolyEq.add_congr (PolyEq.shift_zero _) (PolyEq.shift_nil _)).trans ?_
            refine (PolyEq.add_nil_right _).trans ?_
            exact (PolyEq.add_congr (PolyEq.shift_zero _) (PolyEq.shift_nil _)).trans (PolyEq.add_nil_right _)
          have he_le : PolyLe ((Co.snoc c0 (.prj a)).append d).epoly
              (Co.snoc (Co.snoc c0 (.fld a d)) (.prj a)).epoly := by
            refine happ_e.trans (.inr ?_)
            rw [hde]
            refine (PolyEq.add_congr (PolyEq.shift_zero _ |>.trans hce) (hdep.shift.trans (PolyEq.shift_nil _))).trans ?_
            exact (PolyEq.add_nil_right _).trans h_lhs_e.symm
          have hp_lt : PolyLt ((Co.snoc c0 (.prj a)).append d).poly
              (Co.snoc (Co.snoc c0 (.fld a d)) (.prj a)).poly := by
            have hr := Co.poly_append_of_noPrj (Co.snoc c0 (.prj a)) d hdn
            have hlt : PolyLt (Poly.add (Poly.shift2 c0.poly) d.poly)
                (Poly.add (Poly.shift2 c0.poly) [0, 0, 1]) :=
              (PolyLt.of_bound2 hdp).add_left (Poly.shift2 c0.poly)
            have hl : PolyEq (Poly.add (Poly.shift2 c0.poly) [0, 0, 1])
                (Co.snoc (Co.snoc c0 (.fld a d)) (.prj a)).poly := by
              simp only [Co.poly, Elem.poly, hu, ↓reduceIte]
              exact (PolyEq.shift2_add c0.poly [1]).symm
            exact hlt.congr hr.symm hl
          exact CoLt.of_le_lt he_le hp_lt
  | .fldIPrj (Q := Q) => by
      refine CoLt.of_le_le_lt ?_ (PolyLe.le_shift2 Q.poly) (by simp [Co.size, Elem.size]; omega)
      simp only [Co.epoly, Elem.epoly, Elem.elimShift]
      exact .inr ((PolyEq.add_nil_right _).symm.trans
        (PolyEq.add_congr (PolyEq.shift_zero _).symm (PolyEq.shift_nil _).symm))
  | .snglDone (c := c0) _ => by
      refine CoLt.of_le_le_lt ?_ ?_ (by simp [Co.size]; omega)
      · simp only [Co.epoly]
        exact ((PolyLe.zero_le _).add_right c0.epoly).congr (PolyEq.add_nil_left _) (PolyEq.refl _)
      · simp only [Co.poly]
        exact ((PolyLe.zero_le _).add_right c0.poly).congr (PolyEq.add_nil_left _) (PolyEq.refl _)
  | .convDone (c := c0) _ _ => by
      refine CoLt.of_le_le_lt ?_ ?_ (by simp [Co.size, Elem.size])
      · simp only [Co.epoly, Elem.elimShift]
        exact ((PolyLe.zero_le _).add_left c0.epoly).congr (PolyEq.add_nil_right _) (PolyEq.refl _)
      · simp only [Co.poly]
        exact ((PolyLe.zero_le _).add_left c0.poly).congr (PolyEq.add_nil_right _) (PolyEq.refl _)
  | .upTyp (c := c0) (A := A) (k := k0) (d1 := d1) (d2 := d2) _ _ => by
      refine .inl ?_
      have hp : PureK0 (Co.snoc k0 (.typ A d1 d2)) = false := by simp [PureK, PureKElem]
      have happ := Co.epoly_append_le (Co.snoc c0 (.up A k0)) d2
      let tsk := if PureK0 k0 then 0 else k0.typShift
      let ek := if PureK0 k0 then [] else k0.epoly
      have htsk_le : tsk ≤ k0.typShift := by simp only [tsk]; split <;> omega
      have hek_le : PolyLe ek k0.epoly := by
        simp only [ek]; split; exact PolyLe.zero_le _; exact PolyLe.refl _
      have hrhs : PolyLe ((Co.snoc c0 (.up A k0)).append d2).epoly
          (Poly.add (Poly.shift (d2.elimShift + tsk) c0.epoly)
            (Poly.add (Poly.shift (d2.elimShift + c0.typShift) [1])
              (Poly.add (Poly.shift (d2.elimShift + c0.typShift) ek)
                (Poly.shift (c0.typShift + tsk) d2.epoly)))) := by
        refine happ.trans (.inr ?_)
        simp only [Co.epoly, Elem.epoly, Elem.elimShift, Co.typShift, Elem.typShift]
        intro i; simp only [Poly.getD_add, Poly.getD_shift, tsk, ek]
        by_cases h1 : i < d2.elimShift
        · have h1a : i < d2.elimShift + (if PureK0 k0 = true then 0 else k0.typShift) := by omega
          have h1b : i < d2.elimShift + c0.typShift := by omega
          simp only [h1, h1a, h1b, ↓reduceIte]; omega
        · by_cases h2 : i - d2.elimShift < (if PureK0 k0 = true then 0 else k0.typShift)
          · have h2a : i < d2.elimShift + (if PureK0 k0 = true then 0 else k0.typShift) := by omega
            by_cases h3 : i - d2.elimShift < c0.typShift
            · have h3a : i < d2.elimShift + c0.typShift := by omega
              simp only [h1, h2, h2a, h3, h3a, ↓reduceIte]; omega
            · have h3a : ¬ (i < d2.elimShift + c0.typShift) := by omega
              simp only [h1, h2, h2a, h3, h3a, ↓reduceIte, Nat.sub_sub]; omega
          · have h2a : ¬ (i < d2.elimShift + (if PureK0 k0 = true then 0 else k0.typShift)) := by omega
            by_cases h3 : i - d2.elimShift < c0.typShift
            · have h3a : i < d2.elimShift + c0.typShift := by omega
              simp only [h1, h2, h2a, h3, h3a, ↓reduceIte, Nat.sub_sub]; omega
            · have h3a : ¬ (i < d2.elimShift + c0.typShift) := by omega
              simp only [h1, h2, h2a, h3, h3a, ↓reduceIte, Nat.sub_sub]; omega
      have hterm1 : PolyLe (Poly.shift (d2.elimShift + tsk) c0.epoly)
          (Poly.shift (k0.typShift + (d1.elimShift + d2.elimShift + d1.typShift + d2.typShift)) c0.epoly) :=
        PolyLe.le_shift_of_le (by omega) c0.epoly
      have hterm2 : PolyLe (Poly.shift (d2.elimShift + c0.typShift) [1])
          (Poly.shift (c0.typShift + k0.typShift + (d2.elimShift + d1.typShift)) [1]) :=
        PolyLe.le_shift_of_le (by omega) [1]
      have hterm3 : PolyLe (Poly.shift (d2.elimShift + c0.typShift) ek)
          (Poly.shift (c0.typShift + (d2.elimShift + d1.typShift)) k0.epoly) :=
        hek_le.shift.trans (PolyLe.le_shift_of_le (by omega) k0.epoly)
      have hterm4 : PolyLe (Poly.shift (c0.typShift + tsk) d2.epoly)
          (Poly.shift (c0.typShift + k0.typShift) d2.epoly) :=
        PolyLe.le_shift_of_le (by omega) d2.epoly
      have hsum : PolyLe
          (Poly.add (Poly.shift (d2.elimShift + tsk) c0.epoly)
            (Poly.add (Poly.shift (d2.elimShift + c0.typShift) [1])
              (Poly.add (Poly.shift (d2.elimShift + c0.typShift) ek)
                (Poly.shift (c0.typShift + tsk) d2.epoly))))
          (Poly.add (Poly.shift (k0.typShift + (d1.elimShift + d2.elimShift + d1.typShift + d2.typShift)) c0.epoly)
            (Poly.add (Poly.shift (c0.typShift + k0.typShift + (d2.elimShift + d1.typShift)) [1])
              (Poly.add (Poly.shift (c0.typShift + (d2.elimShift + d1.typShift)) k0.epoly)
                (Poly.shift (c0.typShift + k0.typShift) d2.epoly)))) :=
        hterm1.add_add (hterm2.add_add (hterm3.add_add hterm4))
      have hstrict : PolyLt
          (Poly.add (Poly.shift (k0.typShift + (d1.elimShift + d2.elimShift + d1.typShift + d2.typShift)) c0.epoly)
            (Poly.add (Poly.shift (c0.typShift + k0.typShift + (d2.elimShift + d1.typShift)) [1])
              (Poly.add (Poly.shift (c0.typShift + (d2.elimShift + d1.typShift)) k0.epoly)
                (Poly.shift (c0.typShift + k0.typShift) d2.epoly))))
          (Co.snoc c0 (.up A (Co.snoc k0 (.typ A d1 d2)))).epoly := by
        have hpos : PolyLt [] (Poly.shift c0.typShift [1]) := PolyLt.zero_lt_shift_one c0.typShift
        have hrest : PolyLe [] (Poly.add (Poly.shift (c0.typShift + k0.typShift) d1.epoly)
            (Poly.shift (c0.typShift + k0.typShift) [1])) := PolyLe.zero_le _
        refine ((PolyLt.add_lt_le hpos hrest).add_left _).congr (PolyEq.add_nil_right _) ?_
        simp only [Co.epoly, Elem.epoly, Elem.elimShift, Co.typShift, Elem.typShift, hp,
          Bool.false_eq_true, ↓reduceIte]
        intro i; simp only [Poly.getD_add, Poly.getD_shift]
        by_cases hc : i < c0.typShift
        · have hc1 : i < c0.typShift + k0.typShift + (d2.elimShift + d1.typShift) := by omega
          have hc2 : i < c0.typShift + (d2.elimShift + d1.typShift) := by omega
          have hc3 : i < c0.typShift + k0.typShift := by omega
          simp only [hc, hc1, hc2, hc3, ↓reduceIte, Nat.add_zero]
        · simp only [hc, ↓reduceIte]
          by_cases hk : i - c0.typShift < k0.typShift
          · have hk1 : i < c0.typShift + k0.typShift := by omega
            have hk2 : i < c0.typShift + k0.typShift + (d2.elimShift + d1.typShift) := by omega
            by_cases hm : i - c0.typShift < d2.elimShift + d1.typShift
            · have hm1 : i < c0.typShift + (d2.elimShift + d1.typShift) := by omega
              simp only [hk, hk1, hk2, hm, hm1, ↓reduceIte]; omega
            · have hm1 : ¬ (i < c0.typShift + (d2.elimShift + d1.typShift)) := by omega
              simp only [hk, hk1, hk2, hm, hm1, ↓reduceIte, Nat.sub_sub]; omega
          · have hk1 : ¬ (i < c0.typShift + k0.typShift) := by omega
            simp only [hk, hk1, ↓reduceIte, Nat.sub_sub]
            by_cases hm : i - c0.typShift < d2.elimShift + d1.typShift
            · have hm1 : i < c0.typShift + (d2.elimShift + d1.typShift) := by omega
              by_cases hkm : i - (c0.typShift + k0.typShift) < d2.elimShift + d1.typShift
              · have hkm1 : i < c0.typShift + k0.typShift + (d2.elimShift + d1.typShift) := by omega
                simp only [hm, hm1, hkm, hkm1, ↓reduceIte]; omega
              · have hkm1 : ¬ (i < c0.typShift + k0.typShift + (d2.elimShift + d1.typShift)) := by omega
                simp only [hm, hm1, hkm, hkm1, ↓reduceIte]; omega
            · have hm1 : ¬ (i < c0.typShift + (d2.elimShift + d1.typShift)) := by omega
              by_cases hkm : i - (c0.typShift + k0.typShift) < d2.elimShift + d1.typShift
              · have hkm1 : i < c0.typShift + k0.typShift + (d2.elimShift + d1.typShift) := by omega
                simp only [hm, hm1, hkm, hkm1, ↓reduceIte]; omega
              · have hkm1 : ¬ (i < c0.typShift + k0.typShift + (d2.elimShift + d1.typShift)) := by omega
                simp only [hm, hm1, hkm, hkm1, ↓reduceIte]; omega
      exact PolyLt.lt_of_le_of_lt (hrhs.trans hsum) hstrict
  | .upBase (c := c0) _ _ => by
      refine CoLt.of_le_le_lt ?_ ?_ (by simp [Co.size, Elem.size])
      · simp only [Co.epoly, Elem.epoly, Elem.elimShift]
        refine (PolyLe.le_shift_of_le (Nat.zero_le _) c0.epoly).add_add ?_
        exact (((PolyLe.zero_le _).add_left [1]).congr (PolyEq.add_nil_right _) (PolyEq.refl _)).shift
      · simp only [Co.poly, Elem.poly]
        exact (PolyLe.zero_le _).add_left c0.poly
  | .dnTyp (c := c0) (A := A) (k := k0) (d1 := d1) (d2 := d2) (d := d) _ _ => by
      refine .inl ?_
      have hp : PureK0 (Co.snoc k0 (.typ A d1 d2)) = false := by simp [PureK, PureKElem]
      have hde := Co.elimShift_append_le d d1
      have hdt := Co.typShift_append_le d d1
      have hdep := Co.epoly_append_le d d1
      let tsk := if PureK0 k0 then 0 else k0.typShift
      have htsk_le : tsk ≤ k0.typShift := by simp only [tsk]; split <;> omega
      have hc_le : PolyLe
          (Poly.shift ((d.append d1).elimShift + tsk) c0.epoly)
          (Poly.shift (d.elimShift + (k0.typShift + (d1.elimShift + d2.elimShift + d1.typShift + d2.typShift))) c0.epoly) :=
        PolyLe.le_shift_of_le (by omega) c0.epoly
      have hdn_lt : PolyLt
          (Elem.epoly (.dn A k0 (d.append d1)))
          (Elem.epoly (.dn A (Co.snoc k0 (.typ A d1 d2)) d)) := by
        have h1 : PolyLe (Poly.shift tsk (d.append d1).epoly)
            (Poly.add (Poly.shift (tsk + d1.elimShift) d.epoly)
              (Poly.shift (tsk + d.typShift) d1.epoly)) := by
          refine hdep.shift.trans (.inr ?_)
          exact (PolyEq.shift_add _ _ _).trans
            (PolyEq.add_congr (PolyEq.shift_add_shift _ _ _) (PolyEq.shift_add_shift _ _ _))
        have h2 : PolyLe (if PureK0 k0 then [] else Poly.shift (d.append d1).typShift k0.epoly)
            (Poly.shift (d.typShift + d1.typShift) k0.epoly) := by
          cases hpk : PureK0 k0 with
          | true => simp only [↓reduceIte]; exact PolyLe.zero_le _
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact PolyLe.le_shift_of_le hdt k0.epoly
        have hrhs : PolyLe (Elem.epoly (.dn A k0 (d.append d1)))
            (Poly.add (Poly.shift (k0.typShift + (d1.elimShift + d2.elimShift + d1.typShift + d2.typShift)) d.epoly)
              (Poly.add (Poly.shift (d.typShift + k0.typShift) d1.epoly)
                (Poly.shift (d.typShift + (d2.elimShift + d1.typShift)) k0.epoly))) := by
          simp only [Elem.epoly]
          have h1' : PolyLe (Poly.shift tsk (d.append d1).epoly)
              (Poly.add (Poly.shift (k0.typShift + (d1.elimShift + d2.elimShift + d1.typShift + d2.typShift)) d.epoly)
                (Poly.shift (d.typShift + k0.typShift) d1.epoly)) :=
            h1.trans ((PolyLe.le_shift_of_le (by omega) d.epoly).add_add
              (PolyLe.le_shift_of_le (by omega) d1.epoly))
          have h2' : PolyLe (if PureK0 k0 then [] else Poly.shift (d.append d1).typShift k0.epoly)
              (Poly.shift (d.typShift + (d2.elimShift + d1.typShift)) k0.epoly) :=
            h2.trans (PolyLe.le_shift_of_le (by omega) k0.epoly)
          exact (h1'.add_add h2').trans (.inr (PolyEq.add_assoc _ _ _))
        have hstrict : PolyLt
            (Poly.add (Poly.shift (k0.typShift + (d1.elimShift + d2.elimShift + d1.typShift + d2.typShift)) d.epoly)
              (Poly.add (Poly.shift (d.typShift + k0.typShift) d1.epoly)
                (Poly.shift (d.typShift + (d2.elimShift + d1.typShift)) k0.epoly)))
            (Elem.epoly (.dn A (Co.snoc k0 (.typ A d1 d2)) d)) := by
          have hpos : PolyLt [] (Poly.shift (d.typShift + k0.typShift) [1]) :=
            PolyLt.zero_lt_shift_one _
          have hrest : PolyLe [] (Poly.add (Poly.shift (d.typShift + k0.typShift + (d2.elimShift + d1.typShift)) [1])
              (Poly.shift (d.typShift + k0.typShift) d2.epoly)) := PolyLe.zero_le _
          refine ((PolyLt.add_lt_le hpos hrest).add_left _).congr (PolyEq.add_nil_right _) ?_
          simp only [Elem.epoly, Co.epoly, Co.typShift, Elem.typShift, Elem.elimShift, hp,
            Bool.false_eq_true, ↓reduceIte]
          intro i; simp only [Poly.getD_add, Poly.getD_shift]
          by_cases hd_lt : i < d.typShift
          · have h1 : i < d.typShift + k0.typShift := by omega
            have h2 : i < d.typShift + (d2.elimShift + d1.typShift) := by omega
            have h3 : i < d.typShift + k0.typShift + (d2.elimShift + d1.typShift) := by omega
            simp only [hd_lt, h1, h2, h3, ↓reduceIte, Nat.add_zero]
          · simp only [hd_lt, ↓reduceIte]
            by_cases hk : i - d.typShift < k0.typShift
            · have hk1 : i < d.typShift + k0.typShift := by omega
              have hk2 : i < d.typShift + k0.typShift + (d2.elimShift + d1.typShift) := by omega
              by_cases hm : i - d.typShift < d2.elimShift + d1.typShift
              · have hm1 : i < d.typShift + (d2.elimShift + d1.typShift) := by omega
                simp only [hk, hk1, hk2, hm, hm1, ↓reduceIte, Nat.add_zero]
              · have hm1 : ¬ (i < d.typShift + (d2.elimShift + d1.typShift)) := by omega
                simp only [hk, hk1, hk2, hm, hm1, ↓reduceIte, Nat.sub_sub]; omega
            · have hk1 : ¬ (i < d.typShift + k0.typShift) := by omega
              simp only [hk, hk1, ↓reduceIte, Nat.sub_sub]
              by_cases hm : i - d.typShift < d2.elimShift + d1.typShift
              · have hm1 : i < d.typShift + (d2.elimShift + d1.typShift) := by omega
                by_cases hkm : i - (d.typShift + k0.typShift) < d2.elimShift + d1.typShift
                · have hkm1 : i < d.typShift + k0.typShift + (d2.elimShift + d1.typShift) := by omega
                  simp only [hm, hm1, hkm, hkm1, ↓reduceIte]; omega
                · have hkm1 : ¬ (i < d.typShift + k0.typShift + (d2.elimShift + d1.typShift)) := by omega
                  simp only [hm, hm1, hkm, hkm1, ↓reduceIte]; omega
              · have hm1 : ¬ (i < d.typShift + (d2.elimShift + d1.typShift)) := by omega
                by_cases hkm : i - (d.typShift + k0.typShift) < d2.elimShift + d1.typShift
                · have hkm1 : i < d.typShift + k0.typShift + (d2.elimShift + d1.typShift) := by omega
                  simp only [hm, hm1, hkm, hkm1, ↓reduceIte]; omega
                · have hkm1 : ¬ (i < d.typShift + k0.typShift + (d2.elimShift + d1.typShift)) := by omega
                  simp only [hm, hm1, hkm, hkm1, ↓reduceIte]; omega
        exact PolyLt.lt_of_le_of_lt hrhs hstrict
      simp only [Co.epoly, Elem.elimShift, Co.typShift, Elem.typShift, hp, Bool.false_eq_true, ↓reduceIte]
      exact PolyLt.add_le_lt hc_le (hdn_lt.shift c0.typShift)
  | .dnBase (c := c0) (k := k) (d := d) _ _ => by
      refine CoLt.of_le_le_lt ?_ ?_ (by simp [Co.size, Elem.size]; omega)
      · simp only [Co.epoly, Elem.epoly, Elem.elimShift]
        refine (PolyLe.le_shift_of_le (Nat.le_add_right _ _) c0.epoly).add_add ?_
        have h1 : PolyLe d.epoly (Poly.shift (if PureK0 k then 0 else k.typShift) d.epoly) :=
          (PolyLe.le_shift_of_le (Nat.zero_le _) d.epoly).congr (PolyEq.shift_zero _) (PolyEq.refl _)
        have h2 : PolyLe d.epoly (Poly.add (Poly.shift (if PureK0 k then 0 else k.typShift) d.epoly)
            (if PureK0 k then [] else Poly.shift d.typShift k.epoly)) :=
          h1.trans (((PolyLe.zero_le _).add_left _).congr (PolyEq.add_nil_right _) (PolyEq.refl _))
        exact h2.shift
      · simp only [Co.poly, Elem.poly]
        exact (PolyLe.zero_le _).add_left c0.poly
  | .inOut (c := c0) (A := A) (d := d) _ => by
      refine .inl ?_
      have happ := Co.epoly_append_le c0 d
      have h2 : PolyLt (Poly.add (Poly.shift d.elimShift c0.epoly) (Poly.shift c0.typShift d.epoly))
          (Co.snoc (Co.snoc c0 (.inC A d)) (.outC A)).epoly := by
        simp only [Co.epoly, Elem.epoly, Elem.elimShift]
        exact ((PolyLt.zero_lt_shift_one _).add_left _).congr
          ((PolyEq.add_nil_right _).trans (PolyEq.shift_zero _).symm)
          (PolyEq.add_congr (PolyEq.shift_zero _).symm (PolyEq.refl _))
      exact PolyLt.lt_of_le_of_lt happ h2
  | .fix (c := c0) (body := body) _ hsp => by
      let b' := body.subst0 (.one (.fix body))
      have hfix : UnderPair (.one (.fix body) : Co s 0) = true := by
        simpa [UnderPair, ProdPair, ProdPairElem, Co.one] using hsp
      have hf : ∀ i : Fin 1, UnderPair (Fin.cases (.one (.fix body)) (fun j : Fin 0 => .one (.cvar j)) i) = true :=
        fun i => Fin.cases hfix (fun j => Fin.elim0 j) i
      have hbu : UnderPair b' = true :=
        (ProdAll_csubstCo (fun _ => true) hf body).2.1 (UnderPair_of_SpineSafe hsp)
      obtain ⟨hbe, _, hbep, _, hbn⟩ := UnderPair.props b' hbu
      have hb_poly : PolyEq b'.poly body.poly := SpineSafe_poly_csubstCo hf body hsp
      have he_le : PolyLe (c0.append b').epoly (Co.snoc c0 (.fix body)).epoly := by
        refine (Co.epoly_append_le c0 b').trans (.inr ?_)
        rw [hbe]
        simp only [Co.epoly, Elem.epoly, Elem.elimShift]
        exact PolyEq.add_congr (PolyEq.refl _) (hbep.shift.trans ((PolyEq.shift_nil _).trans (PolyEq.shift_nil _).symm))
      have hp_lt : PolyLt (c0.append b').poly (Co.snoc c0 (.fix body)).poly := by
        have hr := Co.poly_append_of_noPrj c0 b' hbn
        simp only [Co.poly, Elem.poly]
        have hlt : PolyLt body.poly (Poly.add [0, 1] body.poly) :=
          (PolyLt.zero_lt_omega.add_right body.poly).congr (PolyEq.add_nil_left _) (PolyEq.refl _)
        exact (hlt.add_left c0.poly).congr (hr.trans (PolyEq.add_congr (PolyEq.refl _) hb_poly)).symm (PolyEq.refl _)
      exact CoLt.of_le_lt he_le hp_lt

/-! ## 7. Constructive well-foundedness, `Step.terminates`, and `CoTy.normalizes` -/

private theorem coLt_acc_aux : ∀ (e : List Nat), Acc PolyLt e →
    ∀ (p : List Nat), Acc PolyLt p →
    ∀ (sz : Nat), Acc (· < ·) sz →
    ∀ (c : Co s 0), PolyEq c.epoly e → PolyEq c.poly p → c.size = sz →
    Acc (fun a b => Step b a) c := by
  intro e he
  induction he with
  | intro e _ ihe =>
      intro p hp
      induction hp with
      | intro p _ ihp =>
          intro sz hsz
          induction hsz with
          | intro sz _ ihsz =>
              intro c hce hcp hcs
              refine Acc.intro c fun c' st => ?_
              rcases st.measure_lt with hlt_e | ⟨heq_e, hlt_p⟩ | ⟨heq_e, heq_p, hlt_s⟩
              · exact ihe c'.epoly (hlt_e.congr (PolyEq.refl _) hce) c'.poly (polyLt_wf.apply _)
                  c'.size (Nat.lt_wfRel.wf.apply _) c' (PolyEq.refl _) (PolyEq.refl _) rfl
              · exact ihp c'.poly (hlt_p.congr (PolyEq.refl _) hcp)
                  c'.size (Nat.lt_wfRel.wf.apply _) c' (heq_e.trans hce) (PolyEq.refl _) rfl
              · rw [hcs] at hlt_s
                exact ihsz c'.size hlt_s c' (heq_e.trans hce) (heq_p.trans hcp) rfl

theorem Step.terminates (c : Co s 0) : Acc (fun a b => Step b a) c :=
  coLt_acc_aux c.epoly (polyLt_wf.apply _) c.poly (polyLt_wf.apply _) c.size (Nat.lt_wfRel.wf.apply _)
    c (PolyEq.refl _) (PolyEq.refl _) rfl

theorem CoTy.normalizes_eval {Γ : Ctx s} (hwf : Γ.WF) {o : Option (Path s)} {src : Src s}
    (heval : EvalSrc o src) {c : Co s 0} {T : Ty s}
    (hc : CoTy true Γ CoEnv.empty o c src T) :
    ∃ c', Steps c c' ∧ NF c' ∧ CoTy true Γ CoEnv.empty o c' src T := by
  have hacc := Step.terminates c
  induction hacc with
  | intro c _ ih =>
      rcases Step.progress_eval hwf heval hc with hnf | ⟨c1, st⟩
      · exact ⟨c, .refl, hnf, hc⟩
      · have hc1 := Step.preservation_valid hwf heval.toValid hc st
        obtain ⟨c', hsteps, hnf', hc'⟩ := ih c1 st hc1
        exact ⟨c', .step st hsteps, hnf', hc'⟩

theorem CoTy.normalizes {Γ : Ctx s} (hwf : Γ.WF) {p : Path s} {c : Co s 0} {T : Ty s}
    (hc : CoTy true Γ CoEnv.empty (some p) c (.path p) T) :
    ∃ c', Steps c c' ∧ NF c' ∧ CoTy true Γ CoEnv.empty (some p) c' (.path p) T :=
  CoTy.normalizes_eval hwf (.inl ⟨p, rfl, rfl⟩) hc

theorem CoTy.normalizes_all {Γ : Ctx s} (hwf : Γ.WF) {S0 : Ty s} {T0 : Ty (s,x)}
    {c : Co s 0} {T : Ty s}
    (hc : CoTy true Γ CoEnv.empty none c (.ty (.all S0 T0)) T) :
    ∃ c', Steps c c' ∧ NF c' ∧ CoTy true Γ CoEnv.empty none c' (.ty (.all S0 T0)) T :=
  CoTy.normalizes_eval hwf (.inr ⟨rfl, S0, T0, rfl⟩) hc

end CoPDotSimp

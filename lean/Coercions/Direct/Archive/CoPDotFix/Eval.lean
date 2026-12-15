import Coercions.Direct.Archive.CoPDotFix.Subst

/-!
# CoPDot-Fix Eval: constructive `< ω^ω` `Step.wf`, `TyEq`, `VTy` canonical forms, and `EvTy.eval`

1. Constructive polynomial ordinals `Poly` (`List Nat`, ordinal `< ω^ω`) with `polyLt_wf : WellFounded PolyLt`.
2. Unconditional constructive termination `Step.wf` via `(ElimEv, Poly.norm PolyEv, PendEv)` — zero
   typing assumption, zero `Classical.choice`.
3. `TyEq Γ` (structural congruence of `AliasEq Γ` on types), `Res` / `ResStar` / `VTy`, and exact
   canonical forms (`no_bot`, `canon_sngl`, `canon_fld`, `canon_all`, `canon_typ`).
4. `EvTy Γ e p T` (logical path `p` with `AliasEq Γ w.loc p` at values), `EvTy.preservation`,
   `EvTy.progress`, and total constructive `EvTy.eval` — all strictly `[propext, Quot.sound]`.
-/

namespace CoPDotFix

open Paths.FCdot (Kind Sig BVar Rename Label Path PathSubst)

/-! ## 1. Constructive `< ω^ω` ordinal `Poly` (`List Nat` in reverse-lex order) -/

def Poly.add : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: Poly.add xs ys

def Poly.shift2 (p : List Nat) : List Nat := 0 :: 0 :: p

def Poly.shift : Nat → List Nat → List Nat
  | 0, p => p
  | k + 1, p => 0 :: Poly.shift k p

def Poly.isZero : List Nat → Bool
  | [] => true
  | 0 :: xs => Poly.isZero xs
  | _ :: _ => false

def Poly.maxNZ : List Nat → Option Nat
  | [] => none
  | 0 :: xs => (Poly.maxNZ xs).map (· + 1)
  | (_ + 1) :: xs =>
      match Poly.maxNZ xs with
      | some k => some (k + 1)
      | none => some 0

def Poly.norm : List Nat → List Nat
  | [] => []
  | x :: xs =>
      match Poly.norm xs with
      | [] => match x with | 0 => [] | _ => [x]
      | ys => x :: ys

def PolyEq (p q : List Nat) : Prop := ∀ i, p.getD i 0 = q.getD i 0

def PolyLt (p q : List Nat) : Prop :=
  ∃ k, p.getD k 0 < q.getD k 0 ∧ ∀ j, k < j → p.getD j 0 = q.getD j 0

def PolyLe (p q : List Nat) : Prop := PolyLt p q ∨ PolyEq p q

def PolyBound (n : Nat) (p : List Nat) : Prop := ∀ j, n ≤ j → p.getD j 0 = 0

theorem list_getD_eq_zero_of_ge : ∀ (p : List Nat) {j : Nat}, p.length ≤ j → p.getD j 0 = 0
  | [], _, _ => rfl
  | _ :: xs, 0, h => by simp at h
  | _ :: xs, j + 1, h => list_getD_eq_zero_of_ge xs (by simp at h; omega)

theorem list_getD_take : ∀ (n : Nat) (p : List Nat) (i : Nat),
    (p.take n).getD i 0 = if i < n then p.getD i 0 else 0
  | 0, _, _ => by simp
  | n + 1, [], i => by
      simp only [List.take_nil, List.getD_nil]
      split <;> rfl
  | n + 1, x :: xs, 0 => by simp
  | n + 1, x :: xs, i + 1 => by
      simp only [List.take_succ_cons, List.getD_cons_succ, list_getD_take n xs i]
      by_cases h : i < n
      · have h' : i + 1 < n + 1 := Nat.succ_lt_succ h
        simp only [h, h', ↓reduceIte]
      · have h' : ¬ (i + 1 < n + 1) := fun hc => h (Nat.lt_of_succ_lt_succ hc)
        simp only [h, h', ↓reduceIte]

theorem Poly.getD_add : ∀ (p q : List Nat) (i : Nat),
    (Poly.add p q).getD i 0 = p.getD i 0 + q.getD i 0
  | [], ys, i => by simp [Poly.add]
  | x :: xs, [], i => by simp [Poly.add]
  | x :: xs, y :: ys, 0 => rfl
  | x :: xs, y :: ys, i + 1 => Poly.getD_add xs ys i

theorem Poly.getD_shift2 (p : List Nat) : ∀ i,
    (Poly.shift2 p).getD i 0 = match i with | 0 => 0 | 1 => 0 | j + 2 => p.getD j 0
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

theorem Poly.isZero_iff : ∀ (p : List Nat), Poly.isZero p = true ↔ ∀ i, p.getD i 0 = 0
  | [] => ⟨fun _ _ => rfl, fun _ => rfl⟩
  | 0 :: xs => by
      constructor
      · intro h i
        cases i with
        | zero => rfl
        | succ j => exact (Poly.isZero_iff xs).mp h j
      · intro h
        exact (Poly.isZero_iff xs).mpr (fun j => h (j + 1))
  | (x + 1) :: xs => by
      constructor
      · intro h; cases h
      · intro h; exact absurd (h 0) (Nat.succ_ne_zero x)

theorem Poly.maxNZ_none_iff : ∀ (p : List Nat), Poly.maxNZ p = none ↔ ∀ i, p.getD i 0 = 0
  | [] => ⟨fun _ _ => rfl, fun _ => rfl⟩
  | 0 :: xs => by
      simp only [Poly.maxNZ, Option.map_eq_none_iff, Poly.maxNZ_none_iff xs]
      constructor
      · intro h i; cases i with | zero => rfl | succ j => exact h j
      · intro h j; exact h (j + 1)
  | (x + 1) :: xs => by
      simp only [Poly.maxNZ]
      constructor
      · intro h; cases hxs : Poly.maxNZ xs <;> rw [hxs] at h <;> cases h
      · intro h; exact absurd (h 0) (Nat.succ_ne_zero x)

theorem Poly.maxNZ_spec : ∀ (p : List Nat) {m : Nat}, Poly.maxNZ p = some m →
    0 < p.getD m 0 ∧ ∀ j, m < j → p.getD j 0 = 0
  | [], _, h => by cases h
  | 0 :: xs, m, h => by
      simp only [Poly.maxNZ] at h
      cases hxs : Poly.maxNZ xs with
      | none => rw [hxs] at h; cases h
      | some k =>
          rw [hxs] at h; cases h
          obtain ⟨hpos, hgt⟩ := Poly.maxNZ_spec xs hxs
          refine ⟨hpos, fun j hj => ?_⟩
          cases j with
          | zero => cases hj
          | succ j' => exact hgt j' (Nat.lt_of_succ_lt_succ hj)
  | (x + 1) :: xs, m, h => by
      simp only [Poly.maxNZ] at h
      cases hxs : Poly.maxNZ xs with
      | none =>
          rw [hxs] at h; cases h
          have h0 := (Poly.maxNZ_none_iff xs).mp hxs
          refine ⟨Nat.zero_lt_succ x, fun j hj => ?_⟩
          cases j with
          | zero => cases hj
          | succ j' => exact h0 j'
      | some k =>
          rw [hxs] at h; cases h
          obtain ⟨hpos, hgt⟩ := Poly.maxNZ_spec xs hxs
          refine ⟨hpos, fun j hj => ?_⟩
          cases j with
          | zero => cases hj
          | succ j' => exact hgt j' (Nat.lt_of_succ_lt_succ hj)

theorem Poly.maxNZ_some_of_isZero_false (p : List Nat) (h : Poly.isZero p = false) :
    ∃ m, Poly.maxNZ p = some m := by
  cases hm : Poly.maxNZ p with
  | some m => exact ⟨m, rfl⟩
  | none =>
      have h0 := (Poly.maxNZ_none_iff p).mp hm
      have hz := (Poly.isZero_iff p).mpr h0
      rw [hz] at h; cases h

theorem Poly.lt_of_isZero_false (p : List Nat) (h : Poly.isZero p = false) : PolyLt [] p := by
  obtain ⟨m, hm⟩ := Poly.maxNZ_some_of_isZero_false p h
  obtain ⟨hpos, hgt⟩ := Poly.maxNZ_spec p hm
  exact ⟨m, hpos, fun j hj => (hgt j hj).symm⟩

theorem Poly.lt_shift2_of_isZero_false (p : List Nat) (h : Poly.isZero p = false) :
    PolyLt p (Poly.shift2 p) := by
  obtain ⟨m, hm⟩ := Poly.maxNZ_some_of_isZero_false p h
  obtain ⟨hpos, hgt⟩ := Poly.maxNZ_spec p hm
  refine ⟨m + 2, ?_, fun j hj => ?_⟩
  · rw [Poly.getD_shift2, hgt (m + 2) (by omega)]; exact hpos
  · cases j with
    | zero => cases hj
    | succ j1 =>
        cases j1 with
        | zero => omega
        | succ j2 =>
            rw [Poly.getD_shift2]
            exact (hgt (j2 + 2) (by omega)).trans (hgt j2 (by omega)).symm

theorem PolyEq.refl (p : List Nat) : PolyEq p p := fun _ => rfl
theorem PolyEq.symm {p q : List Nat} (h : PolyEq p q) : PolyEq q p := fun i => (h i).symm
theorem PolyEq.trans {p q r : List Nat} (h1 : PolyEq p q) (h2 : PolyEq q r) : PolyEq p r :=
  fun i => (h1 i).trans (h2 i)

theorem PolyLt.congr {p1 p2 q1 q2 : List Nat}
    (hp : PolyEq p1 p2) (hq : PolyEq q1 q2) (h : PolyLt p1 q1) : PolyLt p2 q2 := by
  obtain ⟨k, hlt, heq⟩ := h
  exact ⟨k, by rw [← hp k, ← hq k]; exact hlt, fun j hj => by rw [← hp j, ← hq j]; exact heq j hj⟩

theorem PolyLt.add_right {p q : List Nat} (r : List Nat) (h : PolyLt p q) :
    PolyLt (Poly.add p r) (Poly.add q r) := by
  obtain ⟨k, hlt, heq⟩ := h
  refine ⟨k, ?_, fun j hj => ?_⟩
  · rw [Poly.getD_add, Poly.getD_add]; exact Nat.add_lt_add_right hlt _
  · rw [Poly.getD_add, Poly.getD_add, heq j hj]

theorem PolyLt.add_left (r : List Nat) {p q : List Nat} (h : PolyLt p q) :
    PolyLt (Poly.add r p) (Poly.add r q) := by
  obtain ⟨k, hlt, heq⟩ := h
  refine ⟨k, ?_, fun j hj => ?_⟩
  · rw [Poly.getD_add, Poly.getD_add]; exact Nat.add_lt_add_left hlt _
  · rw [Poly.getD_add, Poly.getD_add, heq j hj]

theorem PolyLt.shift2 {p q : List Nat} (h : PolyLt p q) : PolyLt (Poly.shift2 p) (Poly.shift2 q) := by
  obtain ⟨k, hlt, heq⟩ := h
  refine ⟨k + 2, hlt, fun j hj => ?_⟩
  cases j with
  | zero => cases hj
  | succ j1 =>
      cases j1 with
      | zero => omega
      | succ j2 => exact heq j2 (by omega)

theorem PolyLt.omega_add (p : List Nat) : PolyLt p (Poly.add [0, 1] p) := by
  refine ⟨1, ?_, fun j hj => ?_⟩
  · rw [Poly.getD_add]; change p.getD 1 0 < 1 + p.getD 1 0; omega
  · rw [Poly.getD_add]
    have h0 : ([0, 1] : List Nat).getD j 0 = 0 := list_getD_eq_zero_of_ge [0, 1] (by simp; omega)
    rw [h0, Nat.zero_add]

theorem PolyLt.of_bound2 {p : List Nat} (hb : PolyBound 2 p) : PolyLt p [0, 0, 1] := by
  refine ⟨2, ?_, fun j hj => ?_⟩
  · rw [hb 2 (Nat.le_refl 2)]; exact Nat.zero_lt_one
  · rw [hb j (Nat.le_of_lt hj), list_getD_eq_zero_of_ge [0, 0, 1] (by simp; omega)]

theorem PolyLt.not_lt_zero {p q : List Nat} (hq : PolyEq q []) : ¬ PolyLt p q := by
  intro ⟨k, hlt, _⟩
  rw [hq k] at hlt
  exact Nat.not_lt_zero _ hlt

theorem Poly.getD_shift : ∀ (k : Nat) (p : List Nat) (i : Nat),
    (Poly.shift k p).getD i 0 = if i < k then 0 else p.getD (i - k) 0
  | 0, p, i => by simp [Poly.shift]
  | k + 1, p, 0 => by simp [Poly.shift]
  | k + 1, p, i + 1 => by
      simp only [Poly.shift, List.getD_cons_succ, Poly.getD_shift k p i]
      by_cases h : i < k
      · have h' : i + 1 < k + 1 := Nat.succ_lt_succ h
        simp only [h, h', ↓reduceIte]
      · have h' : ¬ (i + 1 < k + 1) := fun hc => h (Nat.lt_of_succ_lt_succ hc)
        simp only [h, h', ↓reduceIte, Nat.succ_sub_succ_eq_sub]

theorem Poly.shift_add_exp : ∀ (a b : Nat) (p : List Nat),
    Poly.shift a (Poly.shift b p) = Poly.shift (a + b) p
  | 0, b, p => by simp [Poly.shift]
  | a + 1, b, p => by simp [Poly.shift, Nat.succ_add, Poly.shift_add_exp a b p]

theorem PolyEq.shift_add (k : Nat) (p q : List Nat) :
    PolyEq (Poly.shift k (Poly.add p q)) (Poly.add (Poly.shift k p) (Poly.shift k q)) := by
  intro i
  simp only [Poly.getD_shift, Poly.getD_add]
  by_cases h : i < k
  · simp [h]
  · simp [h]

theorem Poly.getD_shift_add (k : Nat) (p q : List Nat) (i : Nat) :
    (Poly.shift k (Poly.add p q)).getD i 0 = (Poly.shift k p).getD i 0 + (Poly.shift k q).getD i 0 :=
  (PolyEq.shift_add k p q i).trans (Poly.getD_add _ _ i)

theorem PolyEq.shift_nil (k : Nat) : PolyEq (Poly.shift k []) [] := by
  intro i; rw [Poly.getD_shift]; split <;> rfl

theorem Poly.getD_shift_nil (k : Nat) (i : Nat) :
    (Poly.shift k []).getD i 0 = 0 := PolyEq.shift_nil k i

theorem PolyEq.shift {k : Nat} {p q : List Nat} (h : PolyEq p q) :
    PolyEq (Poly.shift k p) (Poly.shift k q) := by
  intro i; rw [Poly.getD_shift, Poly.getD_shift]
  split
  · rfl
  · exact h _

theorem PolyEq.of_shift_zero {k : Nat} {p : List Nat} (h : PolyEq (Poly.shift k p) []) :
    PolyEq p [] := by
  intro i
  have hi := h (i + k)
  rw [Poly.getD_shift] at hi
  have hnk : ¬ (i + k < k) := by omega
  rw [if_neg hnk, Nat.add_sub_cancel] at hi
  exact hi

theorem PolyEq.add_comm (p q : List Nat) : PolyEq (Poly.add p q) (Poly.add q p) := fun i => by
  rw [Poly.getD_add, Poly.getD_add]; exact Nat.add_comm _ _

theorem PolyEq.add_assoc (p q r : List Nat) :
    PolyEq (Poly.add (Poly.add p q) r) (Poly.add p (Poly.add q r)) := fun i => by
  simp only [Poly.getD_add, Nat.add_assoc]

theorem PolyEq.add_nil_right (p : List Nat) : PolyEq (Poly.add p []) p := fun i => by
  rw [Poly.getD_add]; simp

theorem PolyEq.add_nil_left (p : List Nat) : PolyEq (Poly.add [] p) p := fun i => by
  rw [Poly.getD_add]; simp

theorem PolyEq.add_congr {p1 p2 q1 q2 : List Nat} (hp : PolyEq p1 p2) (hq : PolyEq q1 q2) :
    PolyEq (Poly.add p1 q1) (Poly.add p2 q2) := fun i => by
  rw [Poly.getD_add, Poly.getD_add, hp i, hq i]

theorem PolyLt.trans {p q r : List Nat} (h1 : PolyLt p q) (h2 : PolyLt q r) : PolyLt p r := by
  obtain ⟨k1, hlt1, heq1⟩ := h1
  obtain ⟨k2, hlt2, heq2⟩ := h2
  rcases Nat.lt_trichotomy k1 k2 with h | rfl | h
  · exact ⟨k2, by rw [heq1 k2 h]; exact hlt2, fun j hj => (heq1 j (Nat.lt_trans h hj)).trans (heq2 j hj)⟩
  · exact ⟨k1, Nat.lt_trans hlt1 hlt2, fun j hj => (heq1 j hj).trans (heq2 j hj)⟩
  · exact ⟨k1, by rw [← heq2 k1 h]; exact hlt1, fun j hj => (heq1 j hj).trans (heq2 j (Nat.lt_trans h hj))⟩

theorem PolyLt.shift (k : Nat) {p q : List Nat} (h : PolyLt p q) :
    PolyLt (Poly.shift k p) (Poly.shift k q) := by
  obtain ⟨m, hlt, heq⟩ := h
  refine ⟨k + m, ?_, fun j hj => ?_⟩
  · have hnk : ¬ (k + m < k) := by omega
    simp only [Poly.getD_shift, hnk, ↓reduceIte, Nat.add_sub_cancel_left]; exact hlt
  · have hnk : ¬ (j < k) := by omega
    simp only [Poly.getD_shift, hnk, ↓reduceIte]; exact heq (j - k) (by omega)

theorem PolyLe.refl (p : List Nat) : PolyLe p p := .inr (PolyEq.refl p)
theorem PolyLe.of_lt {p q : List Nat} (h : PolyLt p q) : PolyLe p q := .inl h
theorem PolyLe.of_eq {p q : List Nat} (h : PolyEq p q) : PolyLe p q := .inr h

theorem PolyLe.trans {p q r : List Nat} (h1 : PolyLe p q) (h2 : PolyLe q r) : PolyLe p r := by
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact .inl (h1.trans h2)
    · exact .inl (h1.congr (PolyEq.refl p) h2)
  · rcases h2 with h2 | h2
    · exact .inl (h2.congr h1.symm (PolyEq.refl r))
    · exact .inr (h1.trans h2)

theorem PolyLt.lt_of_lt_of_le {p q r : List Nat} (h1 : PolyLt p q) (h2 : PolyLe q r) : PolyLt p r := by
  rcases h2 with h2 | h2
  · exact h1.trans h2
  · exact h1.congr (PolyEq.refl p) h2

theorem PolyLt.lt_of_le_of_lt {p q r : List Nat} (h1 : PolyLe p q) (h2 : PolyLt q r) : PolyLt p r := by
  rcases h1 with h1 | h1
  · exact h1.trans h2
  · exact h2.congr h1.symm (PolyEq.refl r)

theorem PolyLe.congr {p1 p2 q1 q2 : List Nat} (hp : PolyEq p1 p2) (hq : PolyEq q1 q2)
    (h : PolyLe p1 q1) : PolyLe p2 q2 := by
  rcases h with h | h
  · exact .inl (h.congr hp hq)
  · exact .inr (hp.symm.trans (h.trans hq))

theorem PolyLe.zero_le (p : List Nat) : PolyLe [] p := by
  cases hz : Poly.isZero p with
  | true => exact .inr (fun i => ((Poly.isZero_iff p).mp hz i).symm)
  | false => exact .inl (Poly.lt_of_isZero_false p hz)

theorem PolyLe.add_right {p q : List Nat} (r : List Nat) (h : PolyLe p q) :
    PolyLe (Poly.add p r) (Poly.add q r) := by
  rcases h with h | h
  · exact .inl (h.add_right r)
  · exact .inr (PolyEq.add_congr h (PolyEq.refl r))

theorem PolyLe.add_left (r : List Nat) {p q : List Nat} (h : PolyLe p q) :
    PolyLe (Poly.add r p) (Poly.add r q) := by
  rcases h with h | h
  · exact .inl (h.add_left r)
  · exact .inr (PolyEq.add_congr (PolyEq.refl r) h)

theorem PolyLe.add_add {p1 p2 q1 q2 : List Nat} (h1 : PolyLe p1 q1) (h2 : PolyLe p2 q2) :
    PolyLe (Poly.add p1 p2) (Poly.add q1 q2) :=
  (h1.add_right p2).trans (h2.add_left q1)

theorem PolyLt.add_lt_le {p1 p2 q1 q2 : List Nat} (h1 : PolyLt p1 q1) (h2 : PolyLe p2 q2) :
    PolyLt (Poly.add p1 p2) (Poly.add q1 q2) :=
  (h1.add_right p2).lt_of_lt_of_le (h2.add_left q1)

theorem PolyLe.add_le_lt {p1 p2 q1 q2 : List Nat} (h1 : PolyLe p1 q1) (h2 : PolyLt p2 q2) :
    PolyLt (Poly.add p1 p2) (Poly.add q1 q2) :=
  PolyLt.lt_of_le_of_lt (h1.add_right p2) (h2.add_left q1)

theorem PolyLe.shift (k : Nat) {p q : List Nat} (h : PolyLe p q) :
    PolyLe (Poly.shift k p) (Poly.shift k q) := by
  rcases h with h | h
  · exact .inl (h.shift k)
  · exact .inr h.shift

theorem PolyLe.le_add_right (p q : List Nat) : PolyLe p (Poly.add p q) :=
  (PolyLe.zero_le q).add_left p |>.congr (PolyEq.add_nil_right p) (PolyEq.refl _)

theorem PolyLe.le_add_left (p q : List Nat) : PolyLe q (Poly.add p q) :=
  (PolyLe.zero_le p).add_right q |>.congr (PolyEq.add_nil_left q) (PolyEq.refl _)

theorem Poly.two_mul_le_shift1 (p : List Nat) : PolyLe (Poly.add p p) (Poly.shift 1 p) := by
  cases hz : Poly.isZero p with
  | true =>
      have h0 := (Poly.isZero_iff p).mp hz
      refine .inr (fun i => ?_)
      rw [Poly.getD_add, h0 i, Poly.getD_shift]
      split
      · rfl
      · exact (h0 _).symm
  | false =>
      obtain ⟨m, hm⟩ := Poly.maxNZ_some_of_isZero_false p hz
      obtain ⟨hpos, hgt⟩ := Poly.maxNZ_spec p hm
      refine .inl ⟨m + 1, ?_, fun j hj => ?_⟩
      · rw [Poly.getD_add, hgt (m + 1) (by omega), Poly.getD_shift]
        have h1 : ¬ (m + 1 < 1) := by omega
        rw [if_neg h1, Nat.add_sub_cancel]; exact hpos
      · rw [Poly.getD_add, hgt j (by omega), Poly.getD_shift]
        have h1 : ¬ (j < 1) := by omega
        rw [if_neg h1, hgt (j - 1) (by omega)]

theorem Poly.le_shift1 (p : List Nat) : PolyLe p (Poly.shift 1 p) :=
  (PolyLe.le_add_right p p).trans (Poly.two_mul_le_shift1 p)

theorem Poly.shift_mono_exp {k1 k2 : Nat} (h : k1 ≤ k2) (p : List Nat) :
    PolyLe (Poly.shift k1 p) (Poly.shift k2 p) := by
  induction h with
  | refl => exact PolyLe.refl _
  | @step m _ ih => exact ih.trans (Poly.le_shift1 (Poly.shift m p))

theorem Poly.add_shift_le_shift_succ (s1 s2 : Nat) (p : List Nat) :
    PolyLe (Poly.add (Poly.shift s1 p) (Poly.shift s2 p)) (Poly.shift (max s1 s2 + 1) p) := by
  have h1 := Poly.shift_mono_exp (Nat.le_max_left s1 s2) p
  have h2 := Poly.shift_mono_exp (Nat.le_max_right s1 s2) p
  have h3 := (PolyLe.add_add h1 h2).trans (Poly.two_mul_le_shift1 (Poly.shift (max s1 s2) p))
  rw [Poly.shift_add_exp, Nat.add_comm 1 (max s1 s2)] at h3
  exact h3

theorem PolyLt.zero_lt_one : PolyLt [] [1] := ⟨0, Nat.zero_lt_one, fun j hj => by
  cases j with | zero => cases hj | succ _ => rfl⟩

theorem PolyLt.one_lt_two : PolyLt [1] [2] := ⟨0, by decide, fun j hj => by
  cases j with | zero => cases hj | succ _ => rfl⟩

theorem PolyLt.zero_lt_shift_one (k : Nat) : PolyLt [] (Poly.shift k [1]) :=
  PolyLt.zero_lt_one.lt_of_lt_of_le (Poly.shift_mono_exp (Nat.zero_le k) [1])

private theorem poly_bound_of_lt {n : Nat} {p q : List Nat}
    (hp : PolyBound n p) (hlt : PolyLt q p) : PolyBound n q := by
  obtain ⟨k, hk, heq⟩ := hlt
  intro j hj
  rcases Nat.lt_or_ge k n with hkn | hnk
  · rw [heq j (Nat.lt_of_lt_of_le hkn hj), hp j hj]
  · rw [hp k hnk] at hk; exact absurd hk (Nat.not_lt_zero _)

private theorem poly_acc_step {n : Nat}
    (ih_n : ∀ r, PolyBound n r → Acc PolyLt r) :
    ∀ m p, PolyBound (n + 1) p → p.getD n 0 = m → Acc PolyLt p := by
  intro m
  refine Nat.lt_wfRel.wf.induction (C := fun m => ∀ p, PolyBound (n + 1) p → p.getD n 0 = m → Acc PolyLt p) m ?_
  intro m ihm
  have hlo : ∀ r, Acc PolyLt r → ∀ p, PolyBound (n + 1) p → p.getD n 0 = m → p.take n = r → Acc PolyLt p := by
    intro r hr
    induction hr with
    | intro r _ ihr =>
        intro p hp hpm htake
        refine Acc.intro p (fun q hqp => ?_)
        have hqb : PolyBound (n + 1) q := poly_bound_of_lt hp hqp
        obtain ⟨k, hk, heq⟩ := hqp
        rcases Nat.lt_trichotomy k n with hkn | rfl | hnk
        · have hqm : q.getD n 0 = m := (heq n hkn).trans hpm
          have hqt : PolyLt (q.take n) r := by
            rw [← htake]
            refine ⟨k, ?_, fun j hj => ?_⟩
            · rw [list_getD_take, list_getD_take, if_pos hkn, if_pos hkn]; exact hk
            · rw [list_getD_take, list_getD_take]
              by_cases hjn : j < n
              · simp only [hjn, ↓reduceIte]; exact heq j hj
              · simp only [hjn, ↓reduceIte]
          exact ihr (q.take n) hqt q hqb hqm rfl
        · rw [hpm] at hk
          exact ihm (q.getD k 0) hk q hqb rfl
        · rw [hp k hnk] at hk
          exact absurd hk (Nat.not_lt_zero _)
  intro p hp hpm
  refine hlo (p.take n) (ih_n (p.take n) (fun j hj => ?_)) p hp hpm rfl
  rw [list_getD_take, if_neg (Nat.not_lt_of_ge hj)]

private theorem poly_acc_of_bound : ∀ (n : Nat) (p : List Nat), PolyBound n p → Acc PolyLt p
  | 0, p, hp =>
      Acc.intro p (fun _ ⟨k, hk, _⟩ => by rw [hp k (Nat.zero_le k)] at hk; exact absurd hk (Nat.not_lt_zero _))
  | n + 1, p, hp => poly_acc_step (poly_acc_of_bound n) (p.getD n 0) p hp rfl

theorem polyLt_wf : WellFounded PolyLt :=
  ⟨fun p => poly_acc_of_bound p.length p (fun _ hj => list_getD_eq_zero_of_ge p hj)⟩

theorem Poly.getD_norm : ∀ (p : List Nat) (i : Nat), (Poly.norm p).getD i 0 = p.getD i 0
  | [], _ => rfl
  | x :: xs, i => by
      simp only [Poly.norm]
      have ih := Poly.getD_norm xs
      cases hxs : Poly.norm xs with
      | nil =>
          have h0 : ∀ j, xs.getD j 0 = 0 := fun j => by rw [← ih j, hxs]; rfl
          cases x with
          | zero => cases i with | zero => rfl | succ j => exact (h0 j).symm
          | succ _ => cases i with | zero => rfl | succ j => exact (h0 j).symm
      | cons y ys =>
          cases i with
          | zero => rfl
          | succ j => change (y :: ys).getD j 0 = xs.getD j 0; rw [← hxs, ih j]

theorem Poly.norm_eq_zero_of_all_zero : ∀ (l : List Nat), (∀ j, l.getD j 0 = 0) → Poly.norm l = []
  | [], _ => rfl
  | z :: zs, hz => by
      have hz0 : z = 0 := hz 0; subst hz0
      simp only [Poly.norm, Poly.norm_eq_zero_of_all_zero zs (fun j => hz (j + 1))]

theorem Poly.norm_idem : ∀ (l : List Nat), Poly.norm (Poly.norm l) = Poly.norm l
  | [] => rfl
  | x :: xs => by
      have ih := Poly.norm_idem xs
      simp only [Poly.norm]
      cases h : Poly.norm xs with
      | nil => cases x <;> rfl
      | cons u us =>
          rw [h] at ih
          change (match Poly.norm (u :: us) with
            | [] => match x with | 0 => [] | _ => [x]
            | ys => x :: ys) = x :: u :: us
          rw [ih]

theorem Poly.norm_eq_of_eq : ∀ {p q : List Nat}, PolyEq p q → Poly.norm p = Poly.norm q := by
  intro p q h
  have h1 : ∀ a b : List Nat, (∀ i, a.getD i 0 = b.getD i 0) →
      (Poly.norm a = a) → (Poly.norm b = b) → a = b := by
    intro a
    induction a with
    | nil =>
        intro b hab _ hnb
        cases b with
        | nil => rfl
        | cons y ys =>
            exfalso
            have hy0 : y = 0 := (hab 0).symm; subst hy0
            have hnys := Poly.norm_eq_zero_of_all_zero ys (fun j => (hab (j + 1)).symm)
            simp only [Poly.norm, hnys] at hnb; cases hnb
    | cons x xs ih =>
        intro b hab hna hnb
        cases b with
        | nil =>
            exfalso
            have hx0 : x = 0 := hab 0; subst hx0
            have hnxs := Poly.norm_eq_zero_of_all_zero xs (fun j => hab (j + 1))
            simp only [Poly.norm, hnxs] at hna; cases hna
        | cons y ys =>
            have hxy : x = y := hab 0; subst hxy
            have hnxs : Poly.norm xs = xs := by
              simp only [Poly.norm] at hna
              cases h : Poly.norm xs with
              | nil => rw [h] at hna; cases x with | zero => cases hna | succ _ => cases hna; rfl
              | cons _ _ => rw [h] at hna; cases hna; rfl
            have hnys : Poly.norm ys = ys := by
              simp only [Poly.norm] at hnb
              cases h : Poly.norm ys with
              | nil => rw [h] at hnb; cases x with | zero => cases hnb | succ _ => cases hnb; rfl
              | cons _ _ => rw [h] at hnb; cases hnb; rfl
            exact congrArg (x :: ·) (ih ys (fun j => hab (j + 1)) hnxs hnys)
  exact h1 (Poly.norm p) (Poly.norm q)
    (fun i => by rw [Poly.getD_norm, Poly.getD_norm, h i]) (Poly.norm_idem p) (Poly.norm_idem q)

/-! ## 2. Skeletons, measure functions (`PureEv`, `EPolyEv`, `PolyEv`, `PendEv`), and unconditional `Step.wf` -/

def PureWrap : Wrap s → Bool
  | .fld _ c | .inl c | .inr c => PureK0 c
  | .all c d => PureK0 c && PureK0 d
  | .pair c d => PureK0 c && PureK0 d
  | .typ _ _ _ | .sealed _ _ _ => false

def PureView : View s → Bool
  | .bare _ => true
  | .wrap k w => PureWrap k && PureView w
  | .both w1 w2 => PureView w1 && PureView w2
  | .fldI _ _ w => PureView w

def PureEv : Ev s → Bool
  | .ret w => PureView w
  | .app e c => PureEv e && PureK0 c
  | .proj e _ | .fldI _ _ e | .selS e _ => PureEv e
  | .sngl e1 e2 | .both e1 e2 | .up e1 _ e2 | .down e1 _ e2 | .conv e1 e2 =>
      PureEv e1 && PureEv e2
  | .distL _ _ | .box _ _ _ _ => false

/-! ### Measure skeleton `CoMSkel` / `PathMSkel` (collapses all 5 measure `psubst` laws into 1) -/

mutual

inductive CoMSkel : Type where
  | id | top | bot | unfold | unfoldFree | fold | distL | cvar
  | seq (c d : CoMSkel) | pair (c d : CoMSkel) | case (c d : CoMSkel)
  | andL (c : CoMSkel) | andR (c : CoMSkel) | inl (c : CoMSkel) | inr (c : CoMSkel)
  | fld (underPair : Bool) (c : CoMSkel)
  | typ (c d : CoMSkel) | all | mu (c : CoMSkel) | fix (c : CoMSkel)
  | up (pureP : Bool) (P : PathMSkel)
  | down (pureP : Bool) (P : PathMSkel)
  | conv (pureP : Bool) (P : PathMSkel)
  | boxDown (pureP : Bool) (P : PathMSkel) (c : CoMSkel)

inductive PathMSkel : Type where
  | var
  | sel (P : PathMSkel)
  | fldI (P : PathMSkel)
  | sngl (pureP : Bool) (P Q : PathMSkel)
  | selS (P : PathMSkel)
  | both (P Q : PathMSkel)
  | cast (P : PathMSkel) (c : CoMSkel)

end

mutual

def Co.mskel : {s : Sig} → {n : Nat} → Co s n → CoMSkel
  | _, _, .id => .id
  | _, _, .top => .top
  | _, _, .bot => .bot
  | _, _, .unfold => .unfold
  | _, _, .unfoldFree => .unfoldFree
  | _, _, .fold => .fold
  | _, _, .distL => .distL
  | _, _, .cvar _ => .cvar
  | _, _, .seq c d => .seq c.mskel d.mskel
  | _, _, .pair c d => .pair c.mskel d.mskel
  | _, _, .case c d => .case c.mskel d.mskel
  | _, _, .andL c => .andL c.mskel
  | _, _, .andR c => .andR c.mskel
  | _, _, .inl c => .inl c.mskel
  | _, _, .inr c => .inr c.mskel
  | _, _, .fld _ c => .fld (UnderPair c) c.mskel
  | _, _, .typ _ c d => .typ c.mskel d.mskel
  | _, _, .all _ _ => .all
  | _, _, .mu c => .mu c.mskel
  | _, _, .fix c => .fix c.mskel
  | _, _, .up P _ => .up (PurePath0 P) P.mskel
  | _, _, .down P _ => .down (PurePath0 P) P.mskel
  | _, _, .convSel _ P _ _ _ | _, _, .convSngl _ P _ _ => .conv (PurePath0 P) P.mskel
  | _, _, .boxDown P _ c => .boxDown (PurePath0 P) P.mskel c.mskel

def PathCo.mskel : {s : Sig} → {n : Nat} → PathCo s n → PathMSkel
  | _, _, .var _ => .var
  | _, _, .sel P _ => .sel P.mskel
  | _, _, .fldI _ _ P => .fldI P.mskel
  | _, _, .sngl P Q => .sngl (PurePath0 P) P.mskel Q.mskel
  | _, _, .selS P _ _ => .selS P.mskel
  | _, _, .both P Q => .both P.mskel Q.mskel
  | _, _, .cast P c => .cast P.mskel c.mskel

end

mutual

theorem Co.mskel_psubst : ∀ {s1 s2 n} {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2},
    VarOnly ok σ → (c : Co s1 n) → c.okRoots ok = true → (c.psubst σ).mskel = c.mskel
  | _, _, _, _, _, _, .id, _ | _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, _, .fold, _
  | _, _, _, _, _, _, .distL, _ | _, _, _, _, _, _, .all _ _, _ | _, _, _, _, _, _, .cvar _, _ => rfl
  | _, _, _, _, _, h, .seq c d, hok | _, _, _, _, _, h, .pair c d, hok
  | _, _, _, _, _, h, .case c d, hok | _, _, _, _, _, h, .typ _ c d, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      simp only [Co.psubst, Co.mskel, Co.mskel_psubst h c hok.1, Co.mskel_psubst h d hok.2]
  | _, _, _, _, _, h, .andL c, hok | _, _, _, _, _, h, .andR c, hok
  | _, _, _, _, _, h, .inl c, hok | _, _, _, _, _, h, .inr c, hok | _, _, _, _, _, h, .fix c, hok => by
      simp only [Co.psubst, Co.mskel, Co.mskel_psubst h c hok]
  | _, _, _, _, _, h, .fld _ c, hok => by
      simp only [Co.psubst, Co.mskel, UnderPair_psubst_eq h c hok, Co.mskel_psubst h c hok]
  | _, _, _, _, _, h, .mu c, hok => by
      simp only [Co.psubst, Co.mskel, Co.mskel_psubst h.lift c hok]
  | _, _, _, _, _, h, .up P _, hok | _, _, _, _, _, h, .down P _, hok
  | _, _, _, _, _, h, .convSel _ P _ _ _, hok | _, _, _, _, _, h, .convSngl _ P _ _, hok => by
      simp only [Co.psubst, Co.mskel, PurePath0_psubst_eq h P hok, PathCo.mskel_psubst h P hok]
  | _, _, _, _, _, h, .boxDown P _ c, hok => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      simp only [Co.psubst, Co.mskel, PurePath0_psubst_eq h P hok.1,
        PathCo.mskel_psubst h P hok.1, Co.mskel_psubst h c hok.2]

theorem PathCo.mskel_psubst : ∀ {s1 s2 n} {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2},
    VarOnly ok σ → (P : PathCo s1 n) → P.okRoots ok = true → (P.psubst σ).mskel = P.mskel
  | _, _, _, _, _, h, .var x, hok => by
      obtain ⟨y, hy⟩ := h x hok; simp only [PathCo.psubst, hy, PathCo.ofPath, PathCo.mskel]
  | _, _, _, _, _, h, .sel P _, hok | _, _, _, _, _, h, .fldI _ _ P, hok => by
      simp only [PathCo.psubst, PathCo.mskel, PathCo.mskel_psubst h P hok]
  | _, _, _, _, _, h, .selS P _ _, hok => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hok
      simp only [PathCo.psubst, PathCo.mskel, PathCo.mskel_psubst h P hok.1]
  | _, _, _, _, _, h, .sngl P Q, hok => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hok
      simp only [PathCo.psubst, PathCo.mskel, PurePath0_psubst_eq h P hok.1,
        PathCo.mskel_psubst h P hok.1, PathCo.mskel_psubst h Q hok.2]
  | _, _, _, _, _, h, .both P Q, hok => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hok
      simp only [PathCo.psubst, PathCo.mskel, PathCo.mskel_psubst h P hok.1, PathCo.mskel_psubst h Q hok.2]
  | _, _, _, _, _, h, .cast P c, hok => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hok
      simp only [PathCo.psubst, PathCo.mskel, PathCo.mskel_psubst h P hok.1, Co.mskel_psubst h c hok.2]

end

/-! ### Measure definitions on `CoMSkel` / `PathMSkel`, `Wrap`, `View`, `Ev` -/

mutual

def CoMSkel.elimShift : CoMSkel → Nat
  | .id | .top | .bot | .unfold | .unfoldFree | .fold | .cvar | .all | .fix _ | .conv _ _ => 0
  | .distL => 1
  | .seq c d => c.elimShift + d.elimShift
  | .andL c | .andR c | .inl c | .inr c | .mu c => c.elimShift
  | .pair c d | .case c d => max c.elimShift d.elimShift
  | .fld u c => if u then 0 else c.elimShift
  | .typ c d => d.elimShift + c.typShift
  | .up p P | .down p P => if p then 0 else P.typShift
  | .boxDown p P c => c.elimShift + (if p then 0 else P.typShift)

def CoMSkel.typShift : CoMSkel → Nat
  | .id | .top | .bot | .unfold | .unfoldFree | .fold | .distL | .cvar | .all | .fix _ | .conv _ _ => 0
  | .seq c d => c.typShift + d.typShift
  | .andL c | .andR c | .inl c | .inr c | .mu c => c.typShift
  | .pair c d | .case c d => max c.typShift d.typShift
  | .fld u c => if u then 0 else c.typShift
  | .typ c d => c.elimShift + d.elimShift + c.typShift + d.typShift
  | .up p P | .down p P => if p then 0 else P.typShift
  | .boxDown p P c => c.typShift + (if p then 0 else P.typShift)

def PathMSkel.typShift : PathMSkel → Nat
  | .var => 0
  | .sel P | .fldI P | .selS P => P.typShift
  | .sngl _ _ Q => Q.typShift
  | .both P Q => max P.typShift Q.typShift
  | .cast P c => P.typShift + c.typShift

end

mutual

def CoMSkel.epoly : CoMSkel → List Nat
  | .id | .top | .bot | .unfold | .unfoldFree | .fold | .cvar | .all | .fix _ => []
  | .distL => [2]
  | .seq c d => Poly.add (Poly.shift d.elimShift c.epoly) (Poly.shift c.typShift d.epoly)
  | .pair c d => Poly.add c.epoly d.epoly
  | .andL c | .andR c => Poly.add [1] c.epoly
  | .inl c | .inr c | .mu c => c.epoly
  | .case c d => Poly.add [1] (Poly.add c.epoly d.epoly)
  | .fld u c => if u then [] else Poly.add [1] c.epoly
  | .typ c d =>
      Poly.add (Poly.shift (d.elimShift + c.typShift) [1]) (Poly.add (Poly.add c.epoly d.epoly) [1])
  | .up p P => Poly.add [1] (if p then [] else P.epoly)
  | .down p P | .conv p P => if p then [] else P.epoly
  | .boxDown p P c =>
      Poly.add (Poly.shift (if p then 0 else P.typShift) c.epoly)
        (if p then [] else Poly.shift c.typShift P.epoly)

def PathMSkel.epoly : PathMSkel → List Nat
  | .var => []
  | .sel P | .fldI P | .selS P => P.epoly
  | .sngl p P Q => Poly.add (if p then [] else P.epoly) Q.epoly
  | .both P Q => Poly.add P.epoly Q.epoly
  | .cast P c => Poly.add (Poly.shift c.elimShift P.epoly) (Poly.shift P.typShift c.epoly)

end

mutual

def CoMSkel.poly : CoMSkel → List Nat
  | .id | .top | .bot | .unfold | .unfoldFree | .fold | .distL | .cvar
  | .pair _ _ | .inl _ | .inr _ | .case _ _ | .typ _ _ | .all => []
  | .seq c d => Poly.add c.poly d.poly
  | .andL c | .andR c | .mu c => c.poly
  | .fld u _ => if u then [1] else []
  | .up p P | .down p P | .conv p P | .boxDown p P _ => if p then [] else P.poly
  | .fix c => Poly.add [0, 1] c.poly

def PathMSkel.poly : PathMSkel → List Nat
  | .var => []
  | .sel P => Poly.shift2 P.poly
  | .fldI P | .selS P => P.poly
  | .sngl p P Q => Poly.add (if p then [] else P.poly) Q.poly
  | .both P Q => Poly.add P.poly Q.poly
  | .cast P c => Poly.add P.poly c.poly

end

mutual

def CoMSkel.pend : CoMSkel → Nat
  | .id | .top | .bot | .unfold | .unfoldFree | .fold | .distL | .cvar | .fix _ => 1
  | .seq c d | .case c d => c.pend + d.pend + 1
  | .andL c | .andR c => c.pend + 1
  | .pair c d => c.pend + d.pend + 2
  | .inl c | .inr c | .fld _ c | .mu c => c.pend + 2
  | .typ c d => c.pend + d.pend + 3
  | .all => 2
  | .up _ P | .down _ P | .conv _ P => P.pend + 2
  | .boxDown _ P c => P.pend + c.pend + 3

def PathMSkel.pend : PathMSkel → Nat
  | .var => 0
  | .sel P | .fldI P | .selS P => P.pend + 1
  | .sngl _ P Q | .both P Q => P.pend + Q.pend + 1
  | .cast P c => P.pend + c.pend

end

abbrev Co.elimShift (c : Co s n) : Nat := c.mskel.elimShift
abbrev Co.typShift (c : Co s n) : Nat := c.mskel.typShift
abbrev PathCo.typShift (P : PathCo s n) : Nat := P.mskel.typShift
abbrev EPolyCo (c : Co s n) : List Nat := c.mskel.epoly
abbrev EPolyPath (P : PathCo s n) : List Nat := P.mskel.epoly
abbrev PolyCo (c : Co s n) : List Nat := c.mskel.poly
abbrev PolyPath (P : PathCo s n) : List Nat := P.mskel.poly
abbrev Co.pend (c : Co s n) : Nat := c.mskel.pend
abbrev PathCo.pend (P : PathCo s n) : Nat := P.mskel.pend

def Wrap.typShift : Wrap s → Nat
  | .fld _ c => if UnderPair c then 0 else c.typShift
  | .inl c | .inr c | .sealed _ _ c => c.typShift
  | .pair c d => max c.typShift d.typShift
  | .typ _ c d => c.elimShift + d.elimShift + c.typShift + d.typShift
  | .all _ _ => 0

def View.typShift : View s → Nat
  | .bare _ => 0
  | .wrap k w => w.typShift + k.typShift
  | .both w1 w2 => max w1.typShift w2.typShift
  | .fldI _ _ w => w.typShift

def Ev.typShift : Ev s → Nat
  | .ret w => w.typShift
  | .app e c => e.typShift + c.typShift
  | .proj e _ | .fldI _ _ e | .selS e _ | .conv e _ => e.typShift
  | .sngl _ e2 => e2.typShift
  | .both e1 e2 | .distL e1 e2 => max e1.typShift e2.typShift
  | .up e _ ev | .down e _ ev => e.typShift + (if PureEv ev then 0 else ev.typShift)
  | .box e _ c ev => e.typShift + c.typShift + (if PureEv ev then 0 else ev.typShift)

def EPolyView : View s → List Nat
  | .bare _ => []
  | .both w1 w2 => Poly.add (EPolyView w1) (EPolyView w2)
  | .fldI _ _ w => EPolyView w
  | .wrap (.fld _ c) w =>
      if UnderPair c then EPolyView w
      else Poly.add (Poly.shift c.elimShift (EPolyView w))
        (Poly.add (Poly.shift w.typShift (EPolyCo c)) [1])
  | .wrap (.all _ _) w => EPolyView w
  | .wrap (.pair c d) w =>
      Poly.add (Poly.shift (max c.elimShift d.elimShift) (EPolyView w))
        (Poly.shift w.typShift (Poly.add (EPolyCo c) (EPolyCo d)))
  | .wrap (.inl c) w | .wrap (.inr c) w | .wrap (.sealed _ _ c) w =>
      Poly.add (Poly.shift c.elimShift (EPolyView w)) (Poly.shift w.typShift (EPolyCo c))
  | .wrap (.typ _ c d) w =>
      Poly.add (Poly.shift (d.elimShift + c.typShift) (Poly.add [1] (EPolyView w)))
        (Poly.add (Poly.shift w.typShift (Poly.add (EPolyCo c) (EPolyCo d))) [1])

def EPolyEv : Ev s → List Nat
  | .ret w => EPolyView w
  | .app e c => Poly.add (Poly.shift c.elimShift (EPolyEv e)) (Poly.shift e.typShift (EPolyCo c))
  | .proj e _ | .fldI _ _ e | .selS e _ => EPolyEv e
  | .sngl e1 e2 => Poly.add (if PureEv e1 then [] else EPolyEv e1) (EPolyEv e2)
  | .both e1 e2 => Poly.add (EPolyEv e1) (EPolyEv e2)
  | .distL e1 e2 => Poly.add [1] (Poly.add (EPolyEv e1) (EPolyEv e2))
  | .up e _ ev =>
      Poly.add (Poly.shift (if PureEv ev then 0 else ev.typShift) (EPolyEv e))
        (Poly.add [1] (if PureEv ev then [] else Poly.shift e.typShift (EPolyEv ev)))
  | .down e _ ev =>
      Poly.add (Poly.shift (if PureEv ev then 0 else ev.typShift) (EPolyEv e))
        (if PureEv ev then [] else Poly.shift e.typShift (EPolyEv ev))
  | .box e _ c ev =>
      Poly.add (Poly.shift (c.elimShift + (if PureEv ev then 0 else ev.typShift)) (EPolyEv e))
        (Poly.add (Poly.shift (e.typShift + (if PureEv ev then 0 else ev.typShift)) (EPolyCo c))
          (if PureEv ev then [] else Poly.shift (e.typShift + c.typShift) (EPolyEv ev)))
  | .conv e ev => Poly.add (EPolyEv e) (if PureEv ev then [] else EPolyEv ev)

def PolyWrap : Wrap s → List Nat
  | .fld _ c => if UnderPair c then [1] else []
  | .typ _ _ _ | .all _ _ | .pair _ _ | .inl _ | .inr _ | .sealed _ _ _ => []

def PolyView : View s → List Nat
  | .bare _ => []
  | .wrap k w => Poly.add (PolyWrap k) (PolyView w)
  | .both w1 w2 => Poly.add (PolyView w1) (PolyView w2)
  | .fldI _ _ w => PolyView w

def PolyEv : Ev s → List Nat
  | .ret w => PolyView w
  | .app e c => Poly.add (PolyEv e) (PolyCo c)
  | .proj e _ => Poly.shift2 (PolyEv e)
  | .fldI _ _ e | .selS e _ => PolyEv e
  | .sngl e1 e2 => Poly.add (if PureEv e1 then [] else PolyEv e1) (PolyEv e2)
  | .both e1 e2 | .distL e1 e2 => Poly.add (PolyEv e1) (PolyEv e2)
  | .up e _ ev | .down e _ ev | .box e _ _ ev | .conv e ev =>
      Poly.add (PolyEv e) (if PureEv ev then [] else PolyEv ev)

def Wrap.stored : Wrap s → Nat
  | .fld _ c | .inl c | .inr c => c.pend + 1
  | .all _ _ => 1
  | .pair c d => c.pend + d.pend + 1
  | .typ _ c d => c.pend + d.pend + 2
  | .sealed _ _ c => c.pend

def PendView : View s → Nat
  | .bare _ => 0
  | .wrap k w => k.stored + PendView w
  | .both w1 w2 => PendView w1 + PendView w2
  | .fldI _ _ w => PendView w

def PendEv : Ev s → Nat
  | .ret w => PendView w
  | .app e c => PendEv e + c.pend
  | .proj e _ | .fldI _ _ e | .selS e _ => PendEv e + 1
  | .sngl e1 e2 | .both e1 e2 | .distL e1 e2 | .up e1 _ e2 | .down e1 _ e2 | .conv e1 e2 =>
      PendEv e1 + PendEv e2 + 1
  | .box e _ c ev => PendEv e + PendEv ev + (c.pend + 1)

theorem PureEv_toEv : ∀ (P : PathCo s 0), PureEv P.toEv = PurePath0 P
  | .var _ => by simp only [PathCo.toEv, PureEv, PureView, PurePath]
  | .sel P _ | .fldI _ _ P | .selS P _ _ => by
      simp only [PathCo.toEv, PureEv, PurePath, PureEv_toEv P]
  | .sngl P Q | .both P Q => by simp only [PathCo.toEv, PureEv, PurePath, PureEv_toEv P, PureEv_toEv Q]
  | .cast P c => by simp only [PathCo.toEv, PureEv, PurePath, PureEv_toEv P]

theorem Ev.typShift_toEv : ∀ (P : PathCo s 0), P.toEv.typShift = P.typShift
  | .var _ => by simp only [PathCo.toEv, Ev.typShift, View.typShift, PathCo.typShift, PathCo.mskel, PathMSkel.typShift]
  | .sel P _ | .fldI _ _ P | .selS P _ _ => by
      simp only [PathCo.toEv, Ev.typShift, PathCo.typShift, PathCo.mskel, PathMSkel.typShift, Ev.typShift_toEv P]
  | .sngl _ Q => by
      simp only [PathCo.toEv, Ev.typShift, PathCo.typShift, PathCo.mskel, PathMSkel.typShift, Ev.typShift_toEv Q]
  | .both P Q => by
      simp only [PathCo.toEv, Ev.typShift, PathCo.typShift, PathCo.mskel, PathMSkel.typShift, Ev.typShift_toEv P, Ev.typShift_toEv Q]
  | .cast P _ => by
      simp only [PathCo.toEv, Ev.typShift, PathCo.typShift, PathCo.mskel, PathMSkel.typShift, Ev.typShift_toEv P]

theorem EPolyEv_toEv : ∀ (P : PathCo s 0), EPolyEv P.toEv = EPolyPath P
  | .var _ => by simp only [PathCo.toEv, EPolyEv, EPolyView, EPolyPath, PathCo.mskel, PathMSkel.epoly]
  | .sel P _ | .fldI _ _ P | .selS P _ _ => by
      simp only [PathCo.toEv, EPolyEv, EPolyPath, PathCo.mskel, PathMSkel.epoly, EPolyEv_toEv P]
  | .sngl P Q => by
      simp only [PathCo.toEv, EPolyEv, EPolyPath, PathCo.mskel, PathMSkel.epoly, PureEv_toEv P, EPolyEv_toEv P, EPolyEv_toEv Q]
  | .both P Q => by
      simp only [PathCo.toEv, EPolyEv, EPolyPath, PathCo.mskel, PathMSkel.epoly, EPolyEv_toEv P, EPolyEv_toEv Q]
  | .cast P _ => by
      simp only [PathCo.toEv, EPolyEv, EPolyPath, PathCo.mskel, PathMSkel.epoly, EPolyEv_toEv P, Ev.typShift_toEv P]

theorem PolyEv_toEv : ∀ (P : PathCo s 0), PolyEv P.toEv = PolyPath P
  | .var _ => by simp only [PathCo.toEv, PolyEv, PolyView, PolyPath, PathCo.mskel, PathMSkel.poly]
  | .sel P _ => by simp only [PathCo.toEv, PolyEv, PolyPath, PathCo.mskel, PathMSkel.poly, PolyEv_toEv P]
  | .fldI _ _ P | .selS P _ _ => by simp only [PathCo.toEv, PolyEv, PolyPath, PathCo.mskel, PathMSkel.poly, PolyEv_toEv P]
  | .sngl P Q => by
      simp only [PathCo.toEv, PolyEv, PolyPath, PathCo.mskel, PathMSkel.poly, PureEv_toEv P, PolyEv_toEv P, PolyEv_toEv Q]
  | .both P Q => by simp only [PathCo.toEv, PolyEv, PolyPath, PathCo.mskel, PathMSkel.poly, PolyEv_toEv P, PolyEv_toEv Q]
  | .cast P _ => by simp only [PathCo.toEv, PolyEv, PolyPath, PathCo.mskel, PathMSkel.poly, PolyEv_toEv P]

theorem PendEv_toEv : ∀ (P : PathCo s 0), PendEv P.toEv = P.pend
  | .var _ => by simp only [PathCo.toEv, PendEv, PendView, PathCo.pend, PathCo.mskel, PathMSkel.pend]
  | .sel P _ | .fldI _ _ P | .selS P _ _ => by
      simp only [PathCo.toEv, PendEv, PathCo.pend, PathCo.mskel, PathMSkel.pend, PendEv_toEv P]
  | .sngl P Q | .both P Q => by
      simp only [PathCo.toEv, PendEv, PathCo.pend, PathCo.mskel, PathMSkel.pend, PendEv_toEv P, PendEv_toEv Q]
  | .cast P _ => by simp only [PathCo.toEv, PendEv, PathCo.pend, PathCo.mskel, PathMSkel.pend, PendEv_toEv P]

theorem Co.elimShift_psubst {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2}
    (h : VarOnly ok σ) (c : Co s1 n) (hok : c.okRoots ok = true) :
    (c.psubst σ).elimShift = c.elimShift := congrArg CoMSkel.elimShift (Co.mskel_psubst h c hok)

theorem Co.typShift_psubst {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2}
    (h : VarOnly ok σ) (c : Co s1 n) (hok : c.okRoots ok = true) :
    (c.psubst σ).typShift = c.typShift := congrArg CoMSkel.typShift (Co.mskel_psubst h c hok)

theorem EPolyCo_psubst {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2}
    (h : VarOnly ok σ) (c : Co s1 n) (hok : c.okRoots ok = true) :
    EPolyCo (c.psubst σ) = EPolyCo c := congrArg CoMSkel.epoly (Co.mskel_psubst h c hok)

theorem PolyCo_psubst {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2}
    (h : VarOnly ok σ) (c : Co s1 n) (hok : c.okRoots ok = true) :
    PolyCo (c.psubst σ) = PolyCo c := congrArg CoMSkel.poly (Co.mskel_psubst h c hok)

theorem Co.pend_psubst {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2}
    (h : VarOnly ok σ) (c : Co s1 n) (hok : c.okRoots ok = true) :
    (c.psubst σ).pend = c.pend := congrArg CoMSkel.pend (Co.mskel_psubst h c hok)

/-! ### `ProdPair` measure bounds (`elimShift = 0`, `typShift = 0`, `EPolyCo = []`, `PolyBound 2`) -/

theorem elimShift_typShift_EPoly_of_ProdPair : ∀ {s n} (b : BVar s .var → Bool) (c : Co s n),
    ProdPair b c = true → c.elimShift = 0 ∧ c.typShift = 0 ∧ EPolyCo c = []
  | _, _, _, .id, _ | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _
  | _, _, _, .unfoldFree, _ | _, _, _, .fold, _ | _, _, _, .cvar _, _
  | _, _, _, .all _ _, _ | _, _, _, .fix _, _ => ⟨rfl, rfl, rfl⟩
  | _, _, b, .seq c d, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      obtain ⟨he1, ht1, hp1⟩ := elimShift_typShift_EPoly_of_ProdPair b c h.1
      obtain ⟨he2, ht2, hp2⟩ := elimShift_typShift_EPoly_of_ProdPair b d h.2
      change c.elimShift + d.elimShift = 0 ∧ c.typShift + d.typShift = 0 ∧
        Poly.add (Poly.shift d.elimShift (EPolyCo c)) (Poly.shift c.typShift (EPolyCo d)) = []
      rw [he1, he2, ht1, ht2, hp1, hp2]; exact ⟨rfl, rfl, rfl⟩
  | _, _, b, .pair c d, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      obtain ⟨he1, ht1, hp1⟩ := elimShift_typShift_EPoly_of_ProdPair b c h.1
      obtain ⟨he2, ht2, hp2⟩ := elimShift_typShift_EPoly_of_ProdPair b d h.2
      change max c.elimShift d.elimShift = 0 ∧ max c.typShift d.typShift = 0 ∧
        Poly.add (EPolyCo c) (EPolyCo d) = []
      rw [he1, he2, ht1, ht2, hp1, hp2]; exact ⟨rfl, rfl, rfl⟩
  | _, _, b, .inl c, h | _, _, b, .inr c, h => elimShift_typShift_EPoly_of_ProdPair b c h
  | _, _, b, .fld _ c, h => by
      simp only [ProdPair] at h
      have hu : UnderPair c = true := ProdPair_mono (fun _ _ => rfl) c h
      change (if UnderPair c then 0 else c.elimShift) = 0 ∧
        (if UnderPair c then 0 else c.typShift) = 0 ∧
        (if UnderPair c then [] else Poly.add [1] (EPolyCo c)) = []
      rw [hu]; exact ⟨rfl, rfl, rfl⟩
  | _, _, b, .mu c, h => elimShift_typShift_EPoly_of_ProdPair (liftCoerced b) c h
  | _, _, b, .down P _, h | _, _, b, .convSel _ P _ _ _, h | _, _, b, .convSngl _ P _ _, h => by
      simp only [ProdPair] at h
      have hp : PurePath0 P = true := PurePath_mono (fun _ _ => rfl) P h
      simp [Co.elimShift, Co.typShift, EPolyCo, Co.mskel, CoMSkel.elimShift, CoMSkel.typShift, CoMSkel.epoly, hp]
  | _, _, b, .boxDown P _ c, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      have hp : PurePath0 P = true := PurePath_mono (fun _ _ => rfl) P h.1
      obtain ⟨he, ht, hpe⟩ := elimShift_typShift_EPoly_of_ProdPair b c h.2
      change c.elimShift + (if PurePath0 P then 0 else P.typShift) = 0 ∧
        c.typShift + (if PurePath0 P then 0 else P.typShift) = 0 ∧
        Poly.add (Poly.shift (if PurePath0 P then 0 else P.typShift) (EPolyCo c))
          (if PurePath0 P then [] else Poly.shift c.typShift (EPolyPath P)) = []
      rw [hp, he, ht, hpe]; exact ⟨rfl, rfl, rfl⟩
  | _, _, _, .andL _, h | _, _, _, .andR _, h | _, _, _, .case _ _, h | _, _, _, .distL, h
  | _, _, _, .typ _ _ _, h | _, _, _, .up _ _, h => by simp [ProdPair] at h

theorem Co.elimShift_of_UnderPair (c : Co s n) (h : UnderPair c = true) : c.elimShift = 0 :=
  (elimShift_typShift_EPoly_of_ProdPair _ c h).1

theorem Co.typShift_of_UnderPair (c : Co s n) (h : UnderPair c = true) : c.typShift = 0 :=
  (elimShift_typShift_EPoly_of_ProdPair _ c h).2.1

theorem EPolyCo_of_UnderPair (c : Co s n) (h : UnderPair c = true) : EPolyCo c = [] :=
  (elimShift_typShift_EPoly_of_ProdPair _ c h).2.2

theorem Co.elimShift_of_SpineSafe {c : Co s n} (h : SpineSafe c = true) : c.elimShift = 0 :=
  Co.elimShift_of_UnderPair c (SpineSafe_imp_UnderPair c h)

theorem Co.typShift_of_SpineSafe {c : Co s n} (h : SpineSafe c = true) : c.typShift = 0 :=
  Co.typShift_of_UnderPair c (SpineSafe_imp_UnderPair c h)

theorem EPolyCo_of_SpineSafe {c : Co s n} (h : SpineSafe c = true) : EPolyCo c = [] :=
  EPolyCo_of_UnderPair c (SpineSafe_imp_UnderPair c h)

theorem PolyBound2_add {p q : List Nat} (hp : PolyBound 2 p) (hq : PolyBound 2 q) :
    PolyBound 2 (Poly.add p q) := fun j hj => by
  rw [Poly.getD_add, hp j hj, hq j hj]

theorem PolyBound2_of_ProdPair : ∀ {s n} (b : BVar s .var → Bool) (c : Co s n),
    ProdPair b c = true → PolyBound 2 (PolyCo c)
  | _, _, _, .id, _ | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _
  | _, _, _, .unfoldFree, _ | _, _, _, .fold, _ | _, _, _, .cvar _, _ | _, _, _, .pair _ _, _
  | _, _, _, .inl _, _ | _, _, _, .inr _, _ | _, _, _, .all _ _, _ => fun _ _ => rfl
  | _, _, b, .seq c d, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact PolyBound2_add (PolyBound2_of_ProdPair b c h.1) (PolyBound2_of_ProdPair b d h.2)
  | _, _, b, .fld _ c, h => by
      simp only [ProdPair] at h
      have hu : UnderPair c = true := ProdPair_mono (fun _ _ => rfl) c h
      simp only [PolyCo, Co.mskel, CoMSkel.poly, hu, ↓reduceIte]
      intro j hj; exact list_getD_eq_zero_of_ge [1] (by simp; omega)
  | _, _, b, .mu c, h => PolyBound2_of_ProdPair (liftCoerced b) c h
  | _, _, b, .down P _, h | _, _, b, .convSel _ P _ _ _, h | _, _, b, .convSngl _ P _ _, h => by
      simp only [ProdPair] at h
      have hp : PurePath0 P = true := PurePath_mono (fun _ _ => rfl) P h
      simp only [PolyCo, Co.mskel, CoMSkel.poly, hp, ↓reduceIte]; intro _ _; rfl
  | _, _, b, .boxDown P _ _, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      have hp : PurePath0 P = true := PurePath_mono (fun _ _ => rfl) P h.1
      simp only [PolyCo, Co.mskel, CoMSkel.poly, hp, ↓reduceIte]; intro _ _; rfl
  | _, _, b, .fix c, h => by
      simp only [ProdPair] at h
      refine PolyBound2_add (fun j hj => list_getD_eq_zero_of_ge [0, 1] hj)
        (PolyBound2_of_ProdPair b c (ProdSpine_imp_ProdPair b c h))
  | _, _, _, .andL _, h | _, _, _, .andR _, h | _, _, _, .case _ _, h | _, _, _, .distL, h
  | _, _, _, .typ _ _ _, h | _, _, _, .up _ _, h => by simp [ProdPair] at h

theorem PolyBound2_of_UnderPair (c : Co s n) (h : UnderPair c = true) : PolyBound 2 (PolyCo c) :=
  PolyBound2_of_ProdPair _ c h

theorem PolyCo_csubstCo_ProdSpine : ∀ {s n1 n2} (b : BVar s .var → Bool) (c : Co s n1) (f : Fin n1 → Co s n2),
    ProdSpine b c = true → (∀ i, UnderPair (f i) = true) → PolyCo (c.csubstCo f) = PolyCo c
  | _, _, _, _, .id, _, _, _ | _, _, _, _, .top, _, _, _ | _, _, _, _, .bot, _, _, _
  | _, _, _, _, .unfold, _, _, _ | _, _, _, _, .unfoldFree, _, _, _ | _, _, _, _, .fold, _, _, _
  | _, _, _, _, .pair _ _, _, _, _ | _, _, _, _, .inl _, _, _, _ | _, _, _, _, .inr _, _, _, _
  | _, _, _, _, .all _ _, _, _, _ => rfl
  | _, _, _, b, .seq c d, f, h, hf => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      simp only [Co.csubstCo, PolyCo, Co.mskel, CoMSkel.poly,
        PolyCo_csubstCo_ProdSpine b c f h.1 hf, PolyCo_csubstCo_ProdSpine b d f h.2 hf]
  | _, _, _, b, .fld _ c, f, h, hf => by
      simp only [ProdSpine] at h
      have hu : UnderPair c = true := ProdPair_mono (fun _ _ => rfl) c h
      have hu' : UnderPair (c.csubstCo f) = true := ProdPair_csubstCo _ c f hu hf
      simp only [Co.csubstCo, PolyCo, Co.mskel, CoMSkel.poly, hu, hu', ↓reduceIte]
  | _, _, _, b, .mu c, f, h, hf =>
      PolyCo_csubstCo_ProdSpine (liftCoerced b) c _ h
        (fun i => ProdPair_rename (fun _ _ => rfl) (f i) (hf i))
  | _, _, _, b, .down P _, f, h, _ | _, _, _, b, .convSel _ P _ _ _, f, h, _
  | _, _, _, b, .convSngl _ P _ _, f, h, _ => by
      simp only [ProdSpine] at h
      have hp : PurePath0 P = true := PurePath_mono (fun _ _ => rfl) P h
      have hp' : PurePath0 (P.csubstCo f) = true := PurePath_csubstCo _ P f hp
      simp only [Co.csubstCo, PolyCo, Co.mskel, CoMSkel.poly, hp, hp', ↓reduceIte]
  | _, _, _, b, .boxDown P _ _, f, h, _ => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      have hp : PurePath0 P = true := PurePath_mono (fun _ _ => rfl) P h.1
      have hp' : PurePath0 (P.csubstCo f) = true := PurePath_csubstCo _ P f hp
      simp only [Co.csubstCo, PolyCo, Co.mskel, CoMSkel.poly, hp, hp', ↓reduceIte]
  | _, _, _, b, .fix c, f, h, hf => by
      change Poly.add [0, 1] (PolyCo (c.csubstCo (liftCoSub f))) = Poly.add [0, 1] (PolyCo c)
      rw [PolyCo_csubstCo_ProdSpine b c (liftCoSub f) h (fun i => by
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
            show ProdPair (fun _ => true) ((f j).crename Fin.succ) = true
            rw [ProdPair_crename]; exact hf j)]
  | _, _, _, _, .cvar _, _, h, _ | _, _, _, _, .andL _, _, h, _ | _, _, _, _, .andR _, _, h, _
  | _, _, _, _, .case _ _, _, h, _ | _, _, _, _, .distL, _, h, _
  | _, _, _, _, .typ _ _ _, _, h, _ | _, _, _, _, .up _ _, _, h, _ => by simp [ProdSpine] at h

theorem PureEv_step {O : StoreOracle s} {e e' : Ev s} (st : Step O e e') :
    PureEv e = true → PureEv e' = true := by
  induction st with
  | appCtx _ ih => intro h; simp only [PureEv, Bool.and_eq_true] at h ⊢; exact ⟨ih h.1, h.2⟩
  | projCtx _ ih | fldICtx _ ih | selSCtx _ ih => intro h; exact ih h
  | snglL _ ih | bothL _ ih | upSubj _ ih | downSubj _ ih | convSubj _ ih =>
      intro h; simp only [PureEv, Bool.and_eq_true] at h ⊢; exact ⟨ih h.1, h.2⟩
  | bothR _ ih | upEv _ ih | downEv _ ih | convEv _ ih =>
      intro h; simp only [PureEv, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih h.2⟩
  | id | unfold | unfoldFree | fold => intro h; simp only [PureEv, Bool.and_eq_true] at h; exact h.1
  | top => intro _; rfl
  | seq =>
      intro h; simp only [PureEv, PureK, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  | andLPair =>
      intro h; simp only [PureEv, PureView, PureWrap, PureK, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.2, h.1.1.1⟩, h.2⟩
  | andLBoth =>
      intro h; simp only [PureEv, PureView, PureK, Bool.and_eq_true] at h ⊢; exact ⟨h.1.1, h.2⟩
  | andLOther _ | andROther _ => intro h; exact h
  | andRPair =>
      intro h; simp only [PureEv, PureView, PureWrap, PureK, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.2, h.1.1.2⟩, h.2⟩
  | andRBoth =>
      intro h; simp only [PureEv, PureView, PureK, Bool.and_eq_true] at h ⊢; exact ⟨h.1.2, h.2⟩
  | pair =>
      intro h; simp only [PureEv, PureView, PureWrap, PureK, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.2.1, h.2.2⟩, h.1⟩
  | inl | inr | fld =>
      intro h; simp only [PureEv, PureView, PureWrap, PureK, Bool.and_eq_true] at h ⊢
      exact ⟨h.2, h.1⟩
  | caseInl =>
      intro h; simp only [PureEv, PureView, PureWrap, PureK, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2.1⟩
  | caseInr =>
      intro h; simp only [PureEv, PureView, PureWrap, PureK, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2.2⟩
  | all =>
      intro h; simp only [PureEv, PureView, PureWrap, PureK, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.2.1, PureK_mono (fun _ _ => rfl) _ h.2.2⟩, h.1⟩
  | mu hok =>
      intro h; simp only [PureEv, PureK, Bool.and_eq_true] at h ⊢
      refine ⟨⟨h.1, ?_⟩, trivial⟩
      exact PureK_psubst (VarOnly.one _) (fun _ _ _ _ _ => rfl) _ hok h.2
  | projFld =>
      intro h; simp only [PureEv, PureView, PureWrap, Bool.and_eq_true] at h ⊢; exact ⟨h.2, h.1⟩
  | projFldI | fldIDone => intro h; exact h
  | projObj _ | selSDone => intro _; rfl
  | snglDone => intro h; simp only [PureEv, Bool.and_eq_true] at h; exact h.2
  | bothDone => intro h; exact h
  | typ | distLPair | distLBoth | fix _ | boxStart => intro h; simp [PureEv, PureK] at h
  | upStart | downStart | convSelStart | convSnglStart =>
      intro h; simp only [PureEv, PureK, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, by rw [PureEv_toEv]; exact h.2⟩
  | upObj _ _ | downObj _ | convDone => intro h; simp only [PureEv, Bool.and_eq_true] at h; exact h.1
  | upTyp | downTyp | upSeal _ => intro h; simp [PureEv, PureView, PureWrap] at h
  | distLCtx _ _ | distLInl | distLInr | boxSubj _ _ | boxEv _ _ | boxObj _ | boxTyp =>
      intro h; simp [PureEv] at h

theorem Step.pend_lt_of_pure {O : StoreOracle s} {e e' : Ev s} (st : Step O e e')
    (hp : PureEv e = true) : PendEv e' < PendEv e := by
  induction st with
  | appCtx _ ih =>
      simp only [PureEv, Bool.and_eq_true] at hp; simp only [PendEv]; have := ih hp.1; omega
  | projCtx _ ih | fldICtx _ ih | selSCtx _ ih =>
      simp only [PureEv] at hp; simp only [PendEv]; have := ih hp; omega
  | snglL _ ih | bothL _ ih | upSubj _ ih | downSubj _ ih | convSubj _ ih =>
      simp only [PureEv, Bool.and_eq_true] at hp; simp only [PendEv]; have := ih hp.1; omega
  | bothR _ ih | upEv _ ih | downEv _ ih | convEv _ ih =>
      simp only [PureEv, Bool.and_eq_true] at hp; simp only [PendEv]; have := ih hp.2; omega
  | mu hok =>
      simp only [PendEv, Co.pend, Co.mskel, CoMSkel.pend, Co.pend_psubst (VarOnly.one _) _ hok]; omega
  | upStart | downStart | convSelStart | convSnglStart =>
      simp only [PendEv, Co.pend, Co.mskel, CoMSkel.pend, PendEv_toEv, PathCo.pend]; omega
  | typ | distLPair | distLBoth | upTyp | downTyp | fix _ | upSeal _ | boxStart | boxObj _ | boxTyp =>
      simp [PureEv, PureK, PureView, PureWrap] at hp
  | distLCtx _ _ | distLInl | distLInr | boxSubj _ _ | boxEv _ _ => simp [PureEv] at hp
  | _ => simp only [PendEv, Co.pend, Co.mskel, CoMSkel.pend, PendView, Wrap.stored] at *; omega

theorem Step.typShift_le {O : StoreOracle s} {e e' : Ev s} (st : Step O e e') :
    e'.typShift ≤ e.typShift := by
  induction st with
  | appCtx _ ih | upSubj _ ih | downSubj _ ih | boxSubj _ ih =>
      simp only [Ev.typShift]; omega
  | projCtx _ ih | fldICtx _ ih | selSCtx _ ih | convSubj _ ih =>
      simp only [Ev.typShift]; exact ih
  | snglL _ _ | convEv _ _ => exact Nat.le_refl _
  | bothL _ ih | bothR _ ih | distLCtx _ ih =>
      simp only [Ev.typShift]; omega
  | @upEv ev ev' _ _ st' ih | @downEv ev ev' _ _ st' ih | @boxEv ev ev' _ _ _ st' ih =>
      simp only [Ev.typShift]
      by_cases hp : PureEv ev = true
      · have hp' := PureEv_step st' hp; simp only [hp, hp', ↓reduceIte]; exact Nat.le_refl _
      · by_cases hp' : PureEv ev' = true
        · simp only [hp, hp', Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [hp, hp', Bool.false_eq_true, ↓reduceIte]; omega
  | @mu w c hok =>
      simp only [Ev.typShift, Co.typShift, Co.mskel, CoMSkel.typShift]
      have := Co.typShift_psubst (VarOnly.one w.loc) c hok
      simp only [Co.typShift] at this; omega
  | projFld =>
      simp only [Ev.typShift, View.typShift, Wrap.typShift]
      cases hu : UnderPair _ with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _
      | true => simp only [↓reduceIte, Co.typShift_of_UnderPair _ hu]; omega
  | upStart | downStart | boxStart =>
      simp only [Ev.typShift, Co.typShift, Co.mskel, CoMSkel.typShift, PureEv_toEv, Ev.typShift_toEv, PathCo.typShift]; omega
  | upTyp | downTyp | boxTyp =>
      simp only [Ev.typShift, View.typShift, Wrap.typShift, PureEv, PureView, PureWrap,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, Co.typShift, Co.mskel, CoMSkel.typShift]
      split <;> omega
  | fix hs =>
      simp only [Ev.typShift, Co.typShift, Co.mskel, CoMSkel.typShift]
      have h0 := Co.typShift_of_SpineSafe (SpineSafe_subst0 hs)
      simp only [Co.typShift] at h0; omega
  | _ =>
      simp only [Ev.typShift, View.typShift, Wrap.typShift, Co.elimShift, Co.typShift, Co.mskel, CoMSkel.typShift,
        PureEv, PureView, ↓reduceIte]
      omega

/-! ### Constructive `< ω^ω × ω^ω × ω` lexicographic measure (`EPolyEv`, `PolyEv`, `PendEv`) -/

abbrev LexEv : (List Nat × List Nat × Nat) → (List Nat × List Nat × Nat) → Prop :=
  Prod.Lex PolyLt (Prod.Lex PolyLt (· < ·))

def Ev.nlex (e : Ev s) : List Nat × List Nat × Nat :=
  (Poly.norm (EPolyEv e), Poly.norm (PolyEv e), PendEv e)

theorem lexEv_wf : WellFounded LexEv :=
  (Prod.lex ⟨PolyLt, polyLt_wf⟩ (Prod.lex ⟨PolyLt, polyLt_wf⟩ Nat.lt_wfRel)).wf

theorem lexEv_left_norm {a1 a2 b1 b2 : List Nat} {c1 c2 : Nat} (h : PolyLt a1 a2) :
    LexEv (Poly.norm a1, b1, c1) (Poly.norm a2, b2, c2) :=
  Prod.Lex.left _ _
    (h.congr (fun i => (Poly.getD_norm a1 i).symm) (fun i => (Poly.getD_norm a2 i).symm))

theorem lexEv_mid_norm {a1 a2 b1 b2 : List Nat} {c1 c2 : Nat}
    (h1 : PolyEq a1 a2) (h2 : PolyLt b1 b2) :
    LexEv (Poly.norm a1, Poly.norm b1, c1) (Poly.norm a2, Poly.norm b2, c2) := by
  rw [Poly.norm_eq_of_eq h1]
  exact Prod.Lex.right _ (Prod.Lex.left _ _
    (h2.congr (fun i => (Poly.getD_norm b1 i).symm) (fun i => (Poly.getD_norm b2 i).symm)))

theorem lexEv_right_eq {a1 a2 b1 b2 : List Nat} {c1 c2 : Nat}
    (h1 : PolyEq a1 a2) (h2 : PolyEq b1 b2) (h3 : c1 < c2) :
    LexEv (Poly.norm a1, Poly.norm b1, c1) (Poly.norm a2, Poly.norm b2, c2) := by
  rw [Poly.norm_eq_of_eq h1, Poly.norm_eq_of_eq h2]
  exact Prod.Lex.right _ (Prod.Lex.right _ h3)

theorem lexEv_le_right {a1 a2 b1 b2 : List Nat} {c1 c2 : Nat}
    (h1 : PolyLe a1 a2) (h2 : PolyEq b1 b2) (h3 : c1 < c2) :
    LexEv (Poly.norm a1, Poly.norm b1, c1) (Poly.norm a2, Poly.norm b2, c2) := by
  rcases h1 with hlt | heq
  · exact lexEv_left_norm hlt
  · exact lexEv_right_eq heq h2 h3

private theorem lexEv_cases_raw {a1 a2 b1 b2 : List Nat} {c1 c2 : Nat}
    (h : LexEv (a1, b1, c1) (a2, b2, c2)) :
    PolyLt a1 a2 ∨ (a1 = a2 ∧ PolyLt b1 b2) ∨ (a1 = a2 ∧ b1 = b2 ∧ c1 < c2) := by
  cases h with
  | left _ _ hlt => exact .inl hlt
  | right _ h2 =>
      cases h2 with
      | left _ _ hlt => exact .inr (.inl ⟨rfl, hlt⟩)
      | right _ hlt => exact .inr (.inr ⟨rfl, rfl, hlt⟩)

private theorem lexEv_cases_norm {a1 a2 b1 b2 : List Nat} {c1 c2 : Nat}
    (h : LexEv (Poly.norm a1, Poly.norm b1, c1) (Poly.norm a2, Poly.norm b2, c2)) :
    PolyLt a1 a2 ∨ (PolyEq a1 a2 ∧ PolyLt b1 b2) ∨ (PolyEq a1 a2 ∧ PolyEq b1 b2 ∧ c1 < c2) := by
  rcases lexEv_cases_raw h with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact .inl (h1.congr (Poly.getD_norm a1) (Poly.getD_norm a2))
  · exact .inr (.inl ⟨fun i => by rw [← Poly.getD_norm a1 i, ← Poly.getD_norm a2 i, h1],
      h2.congr (Poly.getD_norm b1) (Poly.getD_norm b2)⟩)
  · exact .inr (.inr ⟨fun i => by rw [← Poly.getD_norm a1 i, ← Poly.getD_norm a2 i, h1],
      fun i => by rw [← Poly.getD_norm b1 i, ← Poly.getD_norm b2 i, h2], h3⟩)

private theorem lexEv_shift_add_right {a1 a2 b1 b2 db da1 da2 : List Nat} {c1 c2 dc k : Nat}
    (h : LexEv (Poly.norm a1, Poly.norm b1, c1) (Poly.norm a2, Poly.norm b2, c2))
    (hda : PolyLe da1 da2) :
    LexEv (Poly.norm (Poly.add (Poly.shift k a1) da1), Poly.norm (Poly.add b1 db), c1 + dc)
          (Poly.norm (Poly.add (Poly.shift k a2) da2), Poly.norm (Poly.add b2 db), c2 + dc) := by
  rcases lexEv_cases_norm h with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact lexEv_left_norm ((h1.shift k).add_lt_le hda)
  · rcases hda with hlt | heq
    · exact lexEv_left_norm ((PolyLe.of_eq h1.shift).add_le_lt hlt)
    · exact lexEv_mid_norm (PolyEq.add_congr h1.shift heq) (h2.add_right db)
  · rcases hda with hlt | heq
    · exact lexEv_left_norm ((PolyLe.of_eq h1.shift).add_le_lt hlt)
    · exact lexEv_right_eq (PolyEq.add_congr h1.shift heq) (PolyEq.add_congr h2 (PolyEq.refl db)) (by omega)

private theorem lexEv_shift_add_left {a1 a2 b1 b2 db da1 da2 : List Nat} {c1 c2 dc k : Nat}
    (h : LexEv (Poly.norm a1, Poly.norm b1, c1) (Poly.norm a2, Poly.norm b2, c2))
    (hda : PolyLe da1 da2) :
    LexEv (Poly.norm (Poly.add da1 (Poly.shift k a1)), Poly.norm (Poly.add db b1), dc + c1)
          (Poly.norm (Poly.add da2 (Poly.shift k a2)), Poly.norm (Poly.add db b2), dc + c2) := by
  rcases lexEv_cases_norm h with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact lexEv_left_norm (hda.add_le_lt (h1.shift k))
  · rcases hda with hlt | heq
    · exact lexEv_left_norm (hlt.add_lt_le (PolyLe.of_eq h1.shift))
    · exact lexEv_mid_norm (PolyEq.add_congr heq h1.shift) (h2.add_left db)
  · rcases hda with hlt | heq
    · exact lexEv_left_norm (hlt.add_lt_le (PolyLe.of_eq h1.shift))
    · exact lexEv_right_eq (PolyEq.add_congr heq h1.shift) (PolyEq.add_congr (PolyEq.refl db) h2) (by omega)

private theorem lexEv_projCtx {a1 a2 b1 b2 : List Nat} {c1 c2 : Nat}
    (h : LexEv (Poly.norm a1, Poly.norm b1, c1) (Poly.norm a2, Poly.norm b2, c2)) :
    LexEv (Poly.norm a1, Poly.norm (Poly.shift2 b1), c1 + 1)
          (Poly.norm a2, Poly.norm (Poly.shift2 b2), c2 + 1) := by
  rcases lexEv_cases_norm h with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact lexEv_left_norm h1
  · exact lexEv_mid_norm h1 h2.shift2
  · exact lexEv_right_eq h1 (fun i => by
      cases i with | zero => rfl | succ i1 => cases i1 with | zero => rfl | succ i2 => exact h2 i2) (by omega)

private theorem lexEv_ev_gen {O : StoreOracle s} {ev ev' : Ev s}
    (a1 a2 : List Nat) (ha : PolyLe a1 a2) (k : Nat) (b : List Nat) (p q : Nat)
    (st' : Step O ev ev') (ih : LexEv ev'.nlex ev.nlex) :
    LexEv (Poly.norm (Poly.add a1 (if PureEv ev' then [] else Poly.shift k (EPolyEv ev'))),
           Poly.norm (Poly.add b (if PureEv ev' then [] else PolyEv ev')),
           p + PendEv ev' + q)
          (Poly.norm (Poly.add a2 (if PureEv ev then [] else Poly.shift k (EPolyEv ev))),
           Poly.norm (Poly.add b (if PureEv ev then [] else PolyEv ev)),
           p + PendEv ev + q) := by
  by_cases hp : PureEv ev = true
  · have hp' := PureEv_step st' hp
    have hlt := Step.pend_lt_of_pure st' hp
    simp only [hp, hp', ↓reduceIte]
    exact lexEv_le_right (ha.add_right []) (PolyEq.refl _) (by omega)
  · by_cases hp' : PureEv ev' = true
    · simp only [hp, hp', Bool.false_eq_true, ↓reduceIte]
      rcases ha with hlt | heq
      · exact lexEv_left_norm (hlt.add_lt_le (PolyLe.zero_le _))
      · cases hzE : Poly.isZero (EPolyEv ev) with
        | false =>
            exact lexEv_left_norm ((PolyLe.of_eq heq).add_le_lt ((Poly.lt_of_isZero_false _ hzE).shift k |>.congr (PolyEq.shift_nil k) (PolyEq.refl _)))
        | true =>
            have hE0 : PolyEq (EPolyEv ev) [] := (Poly.isZero_iff _).mp hzE
            have hAeq : PolyEq (Poly.add a1 []) (Poly.add a2 (Poly.shift k (EPolyEv ev))) :=
              PolyEq.add_congr heq (PolyEq.symm (hE0.shift.trans (PolyEq.shift_nil k)))
            cases hzP : Poly.isZero (PolyEv ev) with
            | false =>
                exact lexEv_mid_norm hAeq ((Poly.lt_of_isZero_false _ hzP).add_left b)
            | true =>
                have hP0 : PolyEq (PolyEv ev) [] := (Poly.isZero_iff _).mp hzP
                have hc := lexEv_cases_norm
                  (show LexEv (Poly.norm (EPolyEv ev'), Poly.norm (PolyEv ev'), PendEv ev')
                              (Poly.norm (EPolyEv ev), Poly.norm (PolyEv ev), PendEv ev) from ih)
                rcases hc with h | ⟨_, h⟩ | ⟨_, _, h⟩
                · exact absurd h (PolyLt.not_lt_zero hE0)
                · exact absurd h (PolyLt.not_lt_zero hP0)
                · exact lexEv_right_eq hAeq
                    (PolyEq.add_congr (PolyEq.refl b) hP0.symm) (by omega)
    · simp only [hp, hp', Bool.false_eq_true, ↓reduceIte]
      have h := lexEv_shift_add_left (da1 := a1) (da2 := a2) (db := b) (dc := p) (k := k) ih ha
      rcases lexEv_cases_norm h with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact lexEv_left_norm h1
      · exact lexEv_mid_norm h1 h2
      · exact lexEv_right_eq h1 h2 (by omega)

private theorem lexEv_snglL {O : StoreOracle s} {e1 e1' e2 : Ev s}
    (st' : Step O e1 e1') (ih : LexEv e1'.nlex e1.nlex) :
    LexEv (Ev.sngl e1' e2).nlex (Ev.sngl e1 e2).nlex := by
  have h := lexEv_ev_gen (EPolyEv e2) (EPolyEv e2) (PolyLe.refl _) 0 (PolyEv e2) (PendEv e2) 1 st' ih
  simp only [Poly.shift] at h
  simp only [Ev.nlex, EPolyEv, PolyEv, PendEv]
  have h1 : Poly.norm (Poly.add (if PureEv e1' = true then [] else EPolyEv e1') (EPolyEv e2)) =
      Poly.norm (Poly.add (EPolyEv e2) (if PureEv e1' = true then [] else EPolyEv e1')) :=
    Poly.norm_eq_of_eq (PolyEq.add_comm _ _)
  have h2 : Poly.norm (Poly.add (if PureEv e1 = true then [] else EPolyEv e1) (EPolyEv e2)) =
      Poly.norm (Poly.add (EPolyEv e2) (if PureEv e1 = true then [] else EPolyEv e1)) :=
    Poly.norm_eq_of_eq (PolyEq.add_comm _ _)
  have h3 : Poly.norm (Poly.add (if PureEv e1' = true then [] else PolyEv e1') (PolyEv e2)) =
      Poly.norm (Poly.add (PolyEv e2) (if PureEv e1' = true then [] else PolyEv e1')) :=
    Poly.norm_eq_of_eq (PolyEq.add_comm _ _)
  have h4 : Poly.norm (Poly.add (if PureEv e1 = true then [] else PolyEv e1) (PolyEv e2)) =
      Poly.norm (Poly.add (PolyEv e2) (if PureEv e1 = true then [] else PolyEv e1)) :=
    Poly.norm_eq_of_eq (PolyEq.add_comm _ _)
  rw [h1, h2, h3, h4, show PendEv e1' + PendEv e2 + 1 = PendEv e2 + PendEv e1' + 1 by omega,
    show PendEv e1 + PendEv e2 + 1 = PendEv e2 + PendEv e1 + 1 by omega]
  exact h

private theorem lexEv_top (w : View s) :
    LexEv (Ev.ret (.bare w.loc)).nlex (Ev.app (.ret w) .top).nlex := by
  simp only [Ev.nlex, EPolyEv, EPolyView, Co.elimShift, EPolyCo, PolyCo, Co.pend, Co.mskel,
    CoMSkel.elimShift, CoMSkel.epoly, PolyEv, PolyView, CoMSkel.poly, PendEv, PendView, CoMSkel.pend, Poly.shift]
  cases hzE : Poly.isZero (EPolyView w) with
  | false =>
      have heq : PolyEq (Poly.add (EPolyView w) (Poly.shift (Ev.typShift (.ret w)) [])) (EPolyView w) :=
        (PolyEq.add_congr (PolyEq.refl _) (PolyEq.shift_nil _)).trans (PolyEq.add_nil_right _)
      exact lexEv_left_norm ((Poly.lt_of_isZero_false _ hzE).congr (PolyEq.refl _) heq.symm)
  | true =>
      have hz0 : PolyEq [] (EPolyView w) := fun i => ((Poly.isZero_iff _).mp hzE i).symm
      have heq : PolyEq (Poly.add (EPolyView w) (Poly.shift (Ev.typShift (.ret w)) [])) (EPolyView w) :=
        (PolyEq.add_congr (PolyEq.refl _) (PolyEq.shift_nil _)).trans (PolyEq.add_nil_right _)
      have hE0 : PolyEq [] (Poly.add (EPolyView w) (Poly.shift (Ev.typShift (.ret w)) [])) :=
        hz0.trans heq.symm
      cases hzP : Poly.isZero (PolyView w) with
      | false =>
          exact lexEv_mid_norm hE0 ((Poly.lt_of_isZero_false _ hzP).congr (PolyEq.refl _) (PolyEq.add_nil_right _).symm)
      | true =>
          have hP0 : PolyEq [] (Poly.add (PolyView w) []) :=
            PolyEq.trans (fun i => ((Poly.isZero_iff _).mp hzP i).symm) (PolyEq.add_nil_right _).symm
          exact lexEv_right_eq hE0 hP0 (by omega)

private theorem lexEv_projFld (a : Label) (c : Co s 0) (w : View s) :
    LexEv (Ev.app (.proj (.ret w) a) c).nlex
          (Ev.proj (.ret (.wrap (.fld a c) w)) a).nlex := by
  simp only [Ev.nlex, EPolyEv, EPolyView, Ev.typShift, PolyEv, PolyView, PolyWrap, PendEv,
    PendView, Wrap.stored]
  cases hu : UnderPair c with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine lexEv_left_norm ?_
      have h1 : PolyLt [] [1] := PolyLt.zero_lt_one
      exact (h1.add_left (Poly.shift w.typShift (EPolyCo c))).add_left (Poly.shift c.elimShift (EPolyView w))
        |>.congr (PolyEq.add_congr (PolyEq.refl _) (PolyEq.add_nil_right _)) (PolyEq.refl _)
  | true =>
      simp only [↓reduceIte, Co.elimShift_of_UnderPair c hu, EPolyCo_of_UnderPair c hu, Poly.shift]
      have hE : PolyEq (Poly.add (EPolyView w) (Poly.shift w.typShift [])) (EPolyView w) :=
        (PolyEq.add_congr (PolyEq.refl _) (PolyEq.shift_nil _)).trans (PolyEq.add_nil_right _)
      refine lexEv_mid_norm hE ?_
      have h1 : PolyLt (PolyCo c) [0, 0, 1] := PolyLt.of_bound2 (PolyBound2_of_UnderPair c hu)
      have h2 := h1.add_left (Poly.shift2 (PolyView w))
      refine h2.congr (PolyEq.refl _) (fun i => ?_)
      rw [Poly.getD_add, Poly.getD_shift2, Poly.getD_shift2]
      cases i with
      | zero => rfl
      | succ i1 =>
          cases i1 with
          | zero => rfl
          | succ i2 =>
              change (PolyView w).getD i2 0 + ([0, 0, 1] : List Nat).getD (i2 + 2) 0 =
                (Poly.add [1] (PolyView w)).getD i2 0
              rw [Poly.getD_add]
              cases i2 with
              | zero => show (PolyView w).getD 0 0 + 1 = 1 + (PolyView w).getD 0 0; omega
              | succ i3 =>
                  have h0 : ([1] : List Nat).getD (i3 + 1) 0 = 0 := list_getD_eq_zero_of_ge [1] (by simp)
                  have h0' : ([0, 0, 1] : List Nat).getD (i3 + 3) 0 = 0 :=
                    list_getD_eq_zero_of_ge [0, 0, 1] (by simp)
                  rw [h0, h0', Nat.add_zero, Nat.zero_add]

private theorem lexEv_projFldI (p : Path s) (a : Label) (w : View s) :
    LexEv (Ev.ret w).nlex (Ev.proj (.ret (.fldI p a w)) a).nlex := by
  simp only [Ev.nlex, EPolyEv, EPolyView, PolyEv, PolyView, PendEv, PendView]
  cases hz : Poly.isZero (PolyView w) with
  | false => exact lexEv_mid_norm (PolyEq.refl _) (Poly.lt_shift2_of_isZero_false _ hz)
  | true =>
      have h0 : ∀ i, (PolyView w).getD i 0 = 0 := (Poly.isZero_iff _).mp hz
      refine lexEv_right_eq (PolyEq.refl _) (fun i => ?_) (by omega)
      rw [h0 i, Poly.getD_shift2]
      cases i with | zero => rfl | succ i1 => cases i1 with | zero => rfl | succ i2 => exact (h0 i2).symm

private theorem lexEv_distLPair (c1 c2 : Co s 0) (w : View s) :
    LexEv (Ev.distL (.app (.ret w) c1) (.app (.ret w) c2)).nlex
          (Ev.app (.ret (.wrap (.pair c1 c2) w)) .distL).nlex := by
  dsimp only [Ev.nlex, EPolyEv, EPolyView, Ev.typShift, View.typShift, Wrap.typShift]
  refine lexEv_left_norm ?_
  have hw : PolyLe (Poly.add (Poly.shift c1.elimShift (EPolyView w)) (Poly.shift c2.elimShift (EPolyView w)))
      (Poly.shift 1 (Poly.shift (max c1.elimShift c2.elimShift) (EPolyView w))) := by
    rw [Poly.shift_add_exp, Nat.add_comm 1]
    exact Poly.add_shift_le_shift_succ c1.elimShift c2.elimShift (EPolyView w)
  have hc : PolyLe (Poly.add (Poly.shift w.typShift (EPolyCo c1)) (Poly.shift w.typShift (EPolyCo c2)))
      (Poly.shift 1 (Poly.shift w.typShift (Poly.add (EPolyCo c1) (EPolyCo c2)))) :=
    (PolyLe.of_eq (PolyEq.shift_add w.typShift (EPolyCo c1) (EPolyCo c2)).symm).trans (Poly.le_shift1 _)
  have h12 : PolyLt [1] (Poly.shift (w.typShift + max c1.typShift c2.typShift) [2]) :=
    PolyLt.one_lt_two.lt_of_lt_of_le (Poly.shift_mono_exp (Nat.zero_le _) [2])
  have hsum := h12.add_lt_le (PolyLe.add_add hw hc)
  refine hsum.congr ?_ ?_
  · intro i; simp only [Poly.getD_add]; omega
  · intro i
    change (Poly.add (Poly.shift (w.typShift + max c1.typShift c2.typShift) [2])
      (Poly.add (Poly.shift 1 (Poly.shift (max c1.elimShift c2.elimShift) (EPolyView w)))
        (Poly.shift 1 (Poly.shift w.typShift (Poly.add (EPolyCo c1) (EPolyCo c2)))))).getD i 0 =
      (Poly.add (Poly.shift 1 (Poly.add (Poly.shift (max c1.elimShift c2.elimShift) (EPolyView w))
        (Poly.shift w.typShift (Poly.add (EPolyCo c1) (EPolyCo c2)))))
        (Poly.shift (w.typShift + max c1.typShift c2.typShift) [2])).getD i 0
    simp only [Poly.getD_add, Poly.getD_shift_add]; omega

private theorem lexEv_upTyp (w w' : View s) (A : Label) (c d : Co s 0) :
    LexEv (Ev.app (.up (.ret w) A (.ret w')) d).nlex
          (Ev.up (.ret w) A (.ret (.wrap (.typ A c d) w'))).nlex := by
  simp only [Ev.nlex, EPolyEv, EPolyView, Ev.typShift, View.typShift, Wrap.typShift,
    PureEv, PureView, PureWrap, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine lexEv_left_norm ?_
  let p := if PureView w' = true then 0 else w'.typShift
  have hp_le : p ≤ w'.typShift := by dsimp only [p]; split <;> omega
  have hEw : PolyLe (Poly.shift d.elimShift (Poly.shift p (EPolyView w)))
      (Poly.shift (w'.typShift + (c.elimShift + d.elimShift + c.typShift + d.typShift)) (EPolyView w)) := by
    rw [Poly.shift_add_exp]
    exact Poly.shift_mono_exp (by omega) _
  have h1 : PolyLe (Poly.shift d.elimShift [1])
      (Poly.shift w.typShift (Poly.shift (d.elimShift + c.typShift) [1])) := by
    rw [Poly.shift_add_exp]
    exact Poly.shift_mono_exp (by omega) _
  have hEw' : PolyLe (Poly.shift d.elimShift (if PureView w' = true then [] else Poly.shift w.typShift (EPolyView w')))
      (Poly.shift w.typShift (Poly.shift (d.elimShift + c.typShift) (EPolyView w'))) := by
    cases PureView w' with
    | true =>
        simp only [↓reduceIte]
        exact (PolyLe.of_eq (PolyEq.shift_nil _)).trans (PolyLe.zero_le _)
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Poly.shift_add_exp]
        exact Poly.shift_mono_exp (by omega) _
  have hEd : PolyLe (Poly.shift (w.typShift + p) (EPolyCo d))
      (Poly.shift w.typShift (Poly.shift w'.typShift (Poly.add (EPolyCo c) (EPolyCo d)))) := by
    rw [Poly.shift_add_exp]
    exact (Poly.shift_mono_exp (by omega) _).trans
      ((PolyLe.le_add_left (EPolyCo c) (EPolyCo d)).shift _)
  have hlt : PolyLt [] (Poly.add [1] (Poly.shift w.typShift [1])) :=
    PolyLt.zero_lt_one.lt_of_lt_of_le (PolyLe.le_add_right _ _)
  have hcomb := (PolyLe.add_add hEw (PolyLe.add_add h1 (PolyLe.add_add hEw' hEd))).add_le_lt hlt
  refine hcomb.congr ?_ ?_
  · intro i; dsimp only [p]; simp only [Poly.getD_add, Poly.getD_shift_add, List.getD_nil]; omega
  · intro i; simp only [Poly.getD_add, Poly.getD_shift_add, Poly.shift_add_exp]; omega

private theorem lexEv_downTyp (w w' : View s) (A : Label) (c d : Co s 0) :
    LexEv (Ev.down (.app (.ret w) c) A (.ret w')).nlex
          (Ev.down (.ret w) A (.ret (.wrap (.typ A c d) w'))).nlex := by
  simp only [Ev.nlex, EPolyEv, EPolyView, Ev.typShift, View.typShift, Wrap.typShift,
    PureEv, PureView, PureWrap, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine lexEv_left_norm ?_
  let p := if PureView w' = true then 0 else w'.typShift
  have hp_le : p ≤ w'.typShift := by dsimp only [p]; split <;> omega
  have hEw : PolyLe (Poly.shift p (Poly.shift c.elimShift (EPolyView w)))
      (Poly.shift (w'.typShift + (c.elimShift + d.elimShift + c.typShift + d.typShift)) (EPolyView w)) := by
    rw [Poly.shift_add_exp]; exact Poly.shift_mono_exp (by omega) _
  have hEc : PolyLe (Poly.shift p (Poly.shift w.typShift (EPolyCo c)))
      (Poly.shift w.typShift (Poly.shift w'.typShift (Poly.add (EPolyCo c) (EPolyCo d)))) := by
    rw [Poly.shift_add_exp, Poly.shift_add_exp]
    exact (Poly.shift_mono_exp (by omega) _).trans
      ((PolyLe.le_add_right (EPolyCo c) (EPolyCo d)).shift _)
  have hEw' : PolyLe (if PureView w' = true then [] else Poly.shift (w.typShift + c.typShift) (EPolyView w'))
      (Poly.shift w.typShift (Poly.shift (d.elimShift + c.typShift) (EPolyView w'))) := by
    cases PureView w' with
    | true => simp only [↓reduceIte]; exact PolyLe.zero_le _
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Poly.shift_add_exp]
        exact Poly.shift_mono_exp (by omega) _
  have hlt : PolyLt [] (Poly.add (Poly.shift w.typShift (Poly.shift (d.elimShift + c.typShift) [1]))
      (Poly.shift w.typShift [1])) :=
    (PolyLt.zero_lt_shift_one _).lt_of_lt_of_le (PolyLe.le_add_left _ _)
  have hcomb := (PolyLe.add_add hEw (PolyLe.add_add hEc hEw')).add_le_lt hlt
  refine hcomb.congr ?_ ?_
  · intro i; dsimp only [p]; simp only [Poly.getD_add, Poly.getD_shift_add, List.getD_nil]; omega
  · intro i; simp only [Poly.getD_add, Poly.getD_shift_add, Poly.shift_add_exp]; omega

private theorem lexEv_boxTyp (w w' : View s) (A : Label) (c c' d' : Co s 0) :
    LexEv (Ev.box (.ret w) A (.seq c c') (.ret w')).nlex
          (Ev.box (.ret w) A c (.ret (.wrap (.typ A c' d') w'))).nlex := by
  simp only [Ev.nlex, EPolyEv, EPolyView, Ev.typShift, View.typShift, Wrap.typShift,
    PureEv, PureView, PureWrap, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine lexEv_left_norm ?_
  let p := if PureView w' = true then 0 else w'.typShift
  have hp_le : p ≤ w'.typShift := by dsimp only [p]; split <;> omega
  have hEw : PolyLe (Poly.shift (c.elimShift + c'.elimShift + p) (EPolyView w))
      (Poly.shift (c.elimShift + (w'.typShift + (c'.elimShift + d'.elimShift + c'.typShift + d'.typShift))) (EPolyView w)) :=
    Poly.shift_mono_exp (by omega) _
  have hEc : PolyLe (Poly.shift (w.typShift + p) (Poly.shift c'.elimShift (EPolyCo c)))
      (Poly.shift (w.typShift + (w'.typShift + (c'.elimShift + d'.elimShift + c'.typShift + d'.typShift))) (EPolyCo c)) := by
    rw [Poly.shift_add_exp]; exact Poly.shift_mono_exp (by omega) _
  have hEc' : PolyLe (Poly.shift (w.typShift + p) (Poly.shift c.typShift (EPolyCo c')))
      (Poly.shift (w.typShift + c.typShift) (Poly.shift w'.typShift (Poly.add (EPolyCo c') (EPolyCo d')))) := by
    rw [Poly.shift_add_exp, Poly.shift_add_exp]
    exact (Poly.shift_mono_exp (by omega) _).trans
      ((PolyLe.le_add_right (EPolyCo c') (EPolyCo d')).shift _)
  have hEw' : PolyLe (if PureView w' = true then [] else Poly.shift (w.typShift + (c.typShift + c'.typShift)) (EPolyView w'))
      (Poly.shift (w.typShift + c.typShift) (Poly.shift (d'.elimShift + c'.typShift) (EPolyView w'))) := by
    cases PureView w' with
    | true => simp only [↓reduceIte]; exact PolyLe.zero_le _
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Poly.shift_add_exp]
        exact Poly.shift_mono_exp (by omega) _
  have hlt : PolyLt [] (Poly.add (Poly.shift (w.typShift + c.typShift) (Poly.shift (d'.elimShift + c'.typShift) [1]))
      (Poly.shift (w.typShift + c.typShift) [1])) :=
    (PolyLt.zero_lt_shift_one _).lt_of_lt_of_le (PolyLe.le_add_left _ _)
  have hcomb := (PolyLe.add_add hEw (PolyLe.add_add hEc (PolyLe.add_add hEc' hEw'))).add_le_lt hlt
  refine hcomb.congr ?_ ?_
  · intro i
    change _ = (Poly.add (Poly.shift (c.elimShift + c'.elimShift + p) (EPolyView w))
      (Poly.add (Poly.shift (w.typShift + p) (Poly.add (Poly.shift c'.elimShift (EPolyCo c)) (Poly.shift c.typShift (EPolyCo c'))))
        (if PureView w' = true then [] else Poly.shift (w.typShift + (c.typShift + c'.typShift)) (EPolyView w')))).getD i 0
    simp only [Poly.getD_add, Poly.getD_shift_add, List.getD_nil]; omega
  · intro i; simp only [Poly.getD_add, Poly.getD_shift_add, Poly.shift_add_exp]; omega

/-- **Every `Step` strictly decreases `(EPolyEv, PolyEv, PendEv)` (ordinal `< ω^ω × ω^ω × ω`) — with NO typing assumption!** -/
theorem Step.lex_lt {O : StoreOracle s} {e e' : Ev s} (st : Step O e e') :
    LexEv e'.nlex e.nlex := by
  induction st with
  | @appCtx _ _ c st' ih =>
      exact lexEv_shift_add_right ih (Poly.shift_mono_exp st'.typShift_le (EPolyCo c))
  | projCtx _ ih => exact lexEv_projCtx ih
  | fldICtx _ ih | selSCtx _ ih =>
      have h := lexEv_shift_add_right (da1 := []) (da2 := []) (db := []) (dc := 1) (k := 0) ih (PolyLe.refl _)
      simp only [Ev.nlex, EPolyEv, PolyEv, PendEv, Poly.shift] at h ⊢
      have heq1 : ∀ l : List Nat, Poly.norm (Poly.add l []) = Poly.norm l := fun l =>
        Poly.norm_eq_of_eq (PolyEq.add_nil_right l)
      rw [heq1, heq1, heq1, heq1] at h; exact h
  | snglL st' ih => exact lexEv_snglL st' ih
  | @bothL _ _ e2 _ ih =>
      have h := lexEv_shift_add_right (da1 := EPolyEv e2) (da2 := EPolyEv e2)
        (db := PolyEv e2) (dc := PendEv e2 + 1) (k := 0) ih (PolyLe.refl _)
      simp only [Ev.nlex, EPolyEv, PolyEv, PendEv, Poly.shift, Nat.add_assoc] at h ⊢; exact h
  | @bothR _ _ w1 _ ih =>
      have h := lexEv_shift_add_left (da1 := EPolyEv (.ret w1)) (da2 := EPolyEv (.ret w1))
        (db := PolyEv (.ret w1)) (dc := PendEv (.ret w1)) (k := 0) ih (PolyLe.refl _)
      have h' := lexEv_shift_add_right (da1 := []) (da2 := []) (db := []) (dc := 1) (k := 0) h (PolyLe.refl _)
      simp only [Ev.nlex, EPolyEv, PolyEv, PendEv, Poly.shift] at h' ⊢
      have heq1 : ∀ l : List Nat, Poly.norm (Poly.add l []) = Poly.norm l := fun l =>
        Poly.norm_eq_of_eq (PolyEq.add_nil_right l)
      rw [heq1, heq1, heq1, heq1] at h'; exact h'
  | @distLCtx _ _ e2 _ ih =>
      have h := lexEv_shift_add_right (da1 := EPolyEv e2) (da2 := EPolyEv e2)
        (db := PolyEv e2) (dc := PendEv e2 + 1) (k := 0) ih (PolyLe.refl _)
      have h' := lexEv_shift_add_left (da1 := [1]) (da2 := [1]) (db := []) (dc := 0) (k := 0) h (PolyLe.refl _)
      simp only [Ev.nlex, EPolyEv, PolyEv, PendEv, Poly.shift, Nat.zero_add, Nat.add_assoc] at h' ⊢
      have heq1 : ∀ l : List Nat, Poly.norm (Poly.add [] l) = Poly.norm l := fun l =>
        Poly.norm_eq_of_eq (PolyEq.add_nil_left l)
      rw [heq1, heq1] at h'; exact h'
  | @upSubj e e' _ ev st' ih =>
      have hda : PolyLe (Poly.add [1] (if PureEv ev then [] else Poly.shift e'.typShift (EPolyEv ev)))
          (Poly.add [1] (if PureEv ev then [] else Poly.shift e.typShift (EPolyEv ev))) := by
        cases PureEv ev with
        | true => exact PolyLe.refl _
        | false => exact (Poly.shift_mono_exp st'.typShift_le (EPolyEv ev)).add_left [1]
      have h := lexEv_shift_add_right (db := if PureEv ev then [] else PolyEv ev)
        (dc := PendEv ev + 1) (k := if PureEv ev then 0 else ev.typShift) ih hda
      simp only [Ev.nlex, EPolyEv, PolyEv, PendEv, Nat.add_assoc] at h ⊢; exact h
  | @downSubj e e' _ ev st' ih =>
      have hda : PolyLe (if PureEv ev then [] else Poly.shift e'.typShift (EPolyEv ev))
          (if PureEv ev then [] else Poly.shift e.typShift (EPolyEv ev)) := by
        cases PureEv ev with
        | true => exact PolyLe.refl _
        | false => exact Poly.shift_mono_exp st'.typShift_le (EPolyEv ev)
      have h := lexEv_shift_add_right (db := if PureEv ev then [] else PolyEv ev)
        (dc := PendEv ev + 1) (k := if PureEv ev then 0 else ev.typShift) ih hda
      simp only [Ev.nlex, EPolyEv, PolyEv, PendEv, Nat.add_assoc] at h ⊢; exact h
  | @convSubj _ _ ev _ ih =>
      have h := lexEv_shift_add_right (da1 := if PureEv ev then [] else EPolyEv ev)
        (da2 := if PureEv ev then [] else EPolyEv ev)
        (db := if PureEv ev then [] else PolyEv ev)
        (dc := PendEv ev + 1) (k := 0) ih (PolyLe.refl _)
      simp only [Ev.nlex, EPolyEv, PolyEv, PendEv, Poly.shift, Nat.add_assoc] at h ⊢; exact h
  | @boxSubj e e' _ c ev st' ih =>
      have h1 : PolyLe (Poly.shift (e'.typShift + if PureEv ev then 0 else ev.typShift) (EPolyCo c))
          (Poly.shift (e.typShift + if PureEv ev then 0 else ev.typShift) (EPolyCo c)) :=
        Poly.shift_mono_exp (Nat.add_le_add_right st'.typShift_le _) (EPolyCo c)
      have h2 : PolyLe (if PureEv ev then [] else Poly.shift (e'.typShift + c.typShift) (EPolyEv ev))
          (if PureEv ev then [] else Poly.shift (e.typShift + c.typShift) (EPolyEv ev)) := by
        cases PureEv ev with
        | true => exact PolyLe.refl _
        | false => exact Poly.shift_mono_exp (Nat.add_le_add_right st'.typShift_le _) (EPolyEv ev)
      have h := lexEv_shift_add_right (db := if PureEv ev then [] else PolyEv ev)
        (dc := PendEv ev + (c.pend + 1)) (k := c.elimShift + if PureEv ev then 0 else ev.typShift)
        ih (PolyLe.add_add h1 h2)
      simp only [Ev.nlex, EPolyEv, PolyEv, PendEv, Nat.add_assoc] at h ⊢; exact h
  | @upEv ev ev' w _ st' ih =>
      have ha : PolyLe (Poly.add (Poly.shift (if PureEv ev' then 0 else ev'.typShift) (EPolyView w)) [1])
          (Poly.add (Poly.shift (if PureEv ev then 0 else ev.typShift) (EPolyView w)) [1]) := by
        refine PolyLe.add_right [1] (Poly.shift_mono_exp ?_ (EPolyView w))
        by_cases hp : PureEv ev = true
        · have hp' := PureEv_step st' hp; simp only [hp, hp', ↓reduceIte]; exact Nat.le_refl _
        · by_cases hp' : PureEv ev' = true
          · simp only [hp, hp', Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
          · simp only [hp, hp', Bool.false_eq_true, ↓reduceIte]; exact st'.typShift_le
      have h := lexEv_ev_gen _ _ ha w.typShift (PolyView w) (PendView w) 1 st' ih
      simp only [Ev.nlex, EPolyEv, PolyEv, PendEv, Ev.typShift] at h ⊢
      have heq : ∀ a b c : List Nat, Poly.norm (Poly.add a (Poly.add b c)) = Poly.norm (Poly.add (Poly.add a b) c) :=
        fun a b c => Poly.norm_eq_of_eq (PolyEq.add_assoc a b c).symm
      rw [heq, heq]; exact h
  | @downEv ev ev' w _ st' ih =>
      have ha : PolyLe (Poly.shift (if PureEv ev' then 0 else ev'.typShift) (EPolyView w))
          (Poly.shift (if PureEv ev then 0 else ev.typShift) (EPolyView w)) := by
        refine Poly.shift_mono_exp ?_ (EPolyView w)
        by_cases hp : PureEv ev = true
        · have hp' := PureEv_step st' hp; simp only [hp, hp', ↓reduceIte]; exact Nat.le_refl _
        · by_cases hp' : PureEv ev' = true
          · simp only [hp, hp', Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
          · simp only [hp, hp', Bool.false_eq_true, ↓reduceIte]; exact st'.typShift_le
      exact lexEv_ev_gen _ _ ha w.typShift (PolyView w) (PendView w) 1 st' ih
  | @convEv _ _ w st' ih =>
      have h := lexEv_ev_gen (EPolyView w) (EPolyView w) (PolyLe.refl _) 0 (PolyView w) (PendView w) 1 st' ih
      simp only [Poly.shift] at h; exact h
  | @boxEv ev ev' w _ c st' ih =>
      have hts : (if PureEv ev' = true then 0 else ev'.typShift) ≤ (if PureEv ev = true then 0 else ev.typShift) := by
        by_cases hp : PureEv ev = true
        · have hp' := PureEv_step st' hp; simp only [hp, hp', ↓reduceIte]; exact Nat.le_refl _
        · by_cases hp' : PureEv ev' = true
          · simp only [hp, hp', Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
          · simp only [hp, hp', Bool.false_eq_true, ↓reduceIte]; exact st'.typShift_le
      have ha := PolyLe.add_add
        (Poly.shift_mono_exp (Nat.add_le_add_left hts c.elimShift) (EPolyView w))
        (Poly.shift_mono_exp (Nat.add_le_add_left hts w.typShift) (EPolyCo c))
      have h := lexEv_ev_gen _ _ ha (w.typShift + c.typShift) (PolyView w) (PendView w) (c.pend + 1) st' ih
      simp only [Ev.nlex, EPolyEv, PolyEv, PendEv, Ev.typShift] at h ⊢
      have heq : ∀ a b c : List Nat, Poly.norm (Poly.add a (Poly.add b c)) = Poly.norm (Poly.add (Poly.add a b) c) :=
        fun a b c => Poly.norm_eq_of_eq (PolyEq.add_assoc a b c).symm
      rw [heq, heq]; exact h
  | id | unfold | unfoldFree | fold =>
      simp only [Ev.nlex, EPolyEv, Co.elimShift, EPolyCo, PolyCo, Co.pend, Co.mskel, CoMSkel.elimShift, CoMSkel.epoly,
        PolyEv, CoMSkel.poly, PendEv, CoMSkel.pend, Poly.shift]
      exact lexEv_right_eq
        ((PolyEq.add_congr (PolyEq.refl _) (PolyEq.shift_nil _)).trans (PolyEq.add_nil_right _)).symm
        (PolyEq.add_nil_right _).symm (by omega)
  | top => exact lexEv_top _
  | @seq w c d =>
      dsimp only [Ev.nlex, EPolyEv, Ev.typShift, PolyEv, PendEv]
      refine lexEv_right_eq ?_
        (fun i => by simp only [PolyCo, Co.mskel, CoMSkel.poly, Poly.getD_add]; omega)
        (by simp only [Co.pend, Co.mskel, CoMSkel.pend]; omega)
      intro i
      change (Poly.add (Poly.shift d.elimShift (Poly.add (Poly.shift c.elimShift (EPolyView w)) (Poly.shift w.typShift (EPolyCo c))))
        (Poly.shift (w.typShift + c.typShift) (EPolyCo d))).getD i 0 =
        (Poly.add (Poly.shift (c.elimShift + d.elimShift) (EPolyView w))
          (Poly.shift w.typShift (Poly.add (Poly.shift d.elimShift (EPolyCo c)) (Poly.shift c.typShift (EPolyCo d))))).getD i 0
      simp only [Poly.getD_add, Poly.getD_shift_add, Poly.shift_add_exp,
        Nat.add_comm d.elimShift c.elimShift, Nat.add_comm d.elimShift w.typShift]
      omega
  | @andLPair c1 c2 w c =>
      dsimp only [Ev.nlex, EPolyEv, EPolyView, Ev.typShift, View.typShift, Wrap.typShift]
      refine lexEv_left_norm ?_
      have h1 : PolyLe (Poly.shift c.elimShift (Poly.shift c1.elimShift (EPolyView w)))
          (Poly.shift c.elimShift (Poly.shift (max c1.elimShift c2.elimShift) (EPolyView w))) :=
        (Poly.shift_mono_exp (Nat.le_max_left c1.elimShift c2.elimShift) _).shift _
      have h2 : PolyLe (Poly.shift c.elimShift (Poly.shift w.typShift (EPolyCo c1)))
          (Poly.shift c.elimShift (Poly.shift w.typShift (Poly.add (EPolyCo c1) (EPolyCo c2)))) :=
        ((PolyLe.le_add_right (EPolyCo c1) (EPolyCo c2)).shift _).shift _
      have h3 : PolyLe (Poly.shift (w.typShift + c1.typShift) (EPolyCo c))
          (Poly.shift (w.typShift + max c1.typShift c2.typShift) (EPolyCo c)) :=
        Poly.shift_mono_exp (Nat.add_le_add_left (Nat.le_max_left _ _) _) _
      have h4 : PolyLt [] (Poly.shift (w.typShift + max c1.typShift c2.typShift) [1]) :=
        PolyLt.zero_lt_shift_one _
      refine ((PolyLe.add_add h1 (PolyLe.add_add h2 h3)).add_le_lt h4).congr ?_ ?_
      · intro i; simp only [Poly.getD_add, Poly.getD_shift_add, List.getD_nil]; omega
      · intro i
        rw [show c.andL.elimShift = c.elimShift from rfl, show EPolyCo c.andL = Poly.add [1] (EPolyCo c) from rfl]
        simp only [Poly.getD_add, Poly.getD_shift_add]; omega
  | @andRPair c1 c2 w c =>
      dsimp only [Ev.nlex, EPolyEv, EPolyView, Ev.typShift, View.typShift, Wrap.typShift]
      refine lexEv_left_norm ?_
      have h1 : PolyLe (Poly.shift c.elimShift (Poly.shift c2.elimShift (EPolyView w)))
          (Poly.shift c.elimShift (Poly.shift (max c1.elimShift c2.elimShift) (EPolyView w))) :=
        (Poly.shift_mono_exp (Nat.le_max_right c1.elimShift c2.elimShift) _).shift _
      have h2 : PolyLe (Poly.shift c.elimShift (Poly.shift w.typShift (EPolyCo c2)))
          (Poly.shift c.elimShift (Poly.shift w.typShift (Poly.add (EPolyCo c1) (EPolyCo c2)))) :=
        ((PolyLe.le_add_left (EPolyCo c1) (EPolyCo c2)).shift _).shift _
      have h3 : PolyLe (Poly.shift (w.typShift + c2.typShift) (EPolyCo c))
          (Poly.shift (w.typShift + max c1.typShift c2.typShift) (EPolyCo c)) :=
        Poly.shift_mono_exp (Nat.add_le_add_left (Nat.le_max_right _ _) _) _
      have h4 : PolyLt [] (Poly.shift (w.typShift + max c1.typShift c2.typShift) [1]) :=
        PolyLt.zero_lt_shift_one _
      refine ((PolyLe.add_add h1 (PolyLe.add_add h2 h3)).add_le_lt h4).congr ?_ ?_
      · intro i; simp only [Poly.getD_add, Poly.getD_shift_add, List.getD_nil]; omega
      · intro i
        rw [show c.andR.elimShift = c.elimShift from rfl, show EPolyCo c.andR = Poly.add [1] (EPolyCo c) from rfl]
        simp only [Poly.getD_add, Poly.getD_shift_add]; omega
  | @andLBoth w1 w2 c =>
      dsimp only [Ev.nlex, EPolyEv, EPolyView, Ev.typShift, View.typShift]
      refine lexEv_left_norm ?_
      have h1 : PolyLe (Poly.shift c.elimShift (EPolyView w1))
          (Poly.shift c.elimShift (Poly.add (EPolyView w1) (EPolyView w2))) :=
        (PolyLe.le_add_right _ _).shift _
      have h2 : PolyLe (Poly.shift w1.typShift (EPolyCo c))
          (Poly.shift (max w1.typShift w2.typShift) (EPolyCo c)) :=
        Poly.shift_mono_exp (Nat.le_max_left _ _) _
      have h3 : PolyLt [] (Poly.shift (max w1.typShift w2.typShift) [1]) := PolyLt.zero_lt_shift_one _
      refine ((PolyLe.add_add h1 h2).add_le_lt h3).congr ?_ ?_
      · intro i; simp only [Poly.getD_add, List.getD_nil]; omega
      · intro i
        rw [show c.andL.elimShift = c.elimShift from rfl, show EPolyCo c.andL = Poly.add [1] (EPolyCo c) from rfl]
        simp only [Poly.getD_add, Poly.getD_shift_add]; omega
  | @andRBoth w1 w2 c =>
      dsimp only [Ev.nlex, EPolyEv, EPolyView, Ev.typShift, View.typShift]
      refine lexEv_left_norm ?_
      have h1 : PolyLe (Poly.shift c.elimShift (EPolyView w2))
          (Poly.shift c.elimShift (Poly.add (EPolyView w1) (EPolyView w2))) :=
        (PolyLe.le_add_left _ _).shift _
      have h2 : PolyLe (Poly.shift w2.typShift (EPolyCo c))
          (Poly.shift (max w1.typShift w2.typShift) (EPolyCo c)) :=
        Poly.shift_mono_exp (Nat.le_max_right _ _) _
      have h3 : PolyLt [] (Poly.shift (max w1.typShift w2.typShift) [1]) := PolyLt.zero_lt_shift_one _
      refine ((PolyLe.add_add h1 h2).add_le_lt h3).congr ?_ ?_
      · intro i; simp only [Poly.getD_add, List.getD_nil]; omega
      · intro i
        rw [show c.andR.elimShift = c.elimShift from rfl, show EPolyCo c.andR = Poly.add [1] (EPolyCo c) from rfl]
        simp only [Poly.getD_add, Poly.getD_shift_add]; omega
  | @andLOther w c _ =>
      dsimp only [Ev.nlex, EPolyEv, Ev.typShift]
      refine lexEv_left_norm ?_
      have hlt := (PolyLt.zero_lt_shift_one w.typShift).add_left
        (Poly.add (Poly.shift c.elimShift (EPolyView w)) (Poly.shift w.typShift (EPolyCo c)))
      refine hlt.congr ?_ ?_
      · intro i; simp only [Poly.getD_add, List.getD_nil]; omega
      · intro i
        rw [show c.andL.elimShift = c.elimShift from rfl, show EPolyCo c.andL = Poly.add [1] (EPolyCo c) from rfl]
        simp only [Poly.getD_add, Poly.getD_shift_add]; omega
  | @andROther w c _ =>
      dsimp only [Ev.nlex, EPolyEv, Ev.typShift]
      refine lexEv_left_norm ?_
      have hlt := (PolyLt.zero_lt_shift_one w.typShift).add_left
        (Poly.add (Poly.shift c.elimShift (EPolyView w)) (Poly.shift w.typShift (EPolyCo c)))
      refine hlt.congr ?_ ?_
      · intro i; simp only [Poly.getD_add, List.getD_nil]; omega
      · intro i
        rw [show c.andR.elimShift = c.elimShift from rfl, show EPolyCo c.andR = Poly.add [1] (EPolyCo c) from rfl]
        simp only [Poly.getD_add, Poly.getD_shift_add]; omega
  | @caseInl c w c1 c2 =>
      dsimp only [Ev.nlex, EPolyEv, EPolyView, Ev.typShift, View.typShift, Wrap.typShift]
      refine lexEv_left_norm ?_
      have h1 : PolyLe (Poly.shift c1.elimShift (Poly.add (Poly.shift c.elimShift (EPolyView w)) (Poly.shift w.typShift (EPolyCo c))))
          (Poly.shift (max c1.elimShift c2.elimShift) (Poly.add (Poly.shift c.elimShift (EPolyView w)) (Poly.shift w.typShift (EPolyCo c)))) :=
        Poly.shift_mono_exp (Nat.le_max_left _ _) _
      have h2 : PolyLe (Poly.shift (w.typShift + c.typShift) (EPolyCo c1))
          (Poly.shift (w.typShift + c.typShift) (Poly.add (EPolyCo c1) (EPolyCo c2))) :=
        (PolyLe.le_add_right _ _).shift _
      have h3 : PolyLt [] (Poly.shift (w.typShift + c.typShift) [1]) := PolyLt.zero_lt_shift_one _
      refine ((PolyLe.add_add h1 h2).add_le_lt h3).congr ?_ ?_
      · intro i; simp only [Poly.getD_add, List.getD_nil]; omega
      · intro i
        rw [show (c1.case c2).elimShift = max c1.elimShift c2.elimShift from rfl,
          show EPolyCo (c1.case c2) = Poly.add [1] (Poly.add (EPolyCo c1) (EPolyCo c2)) from rfl]
        simp only [Poly.getD_add, Poly.getD_shift_add]; omega
  | @caseInr c w c1 c2 =>
      dsimp only [Ev.nlex, EPolyEv, EPolyView, Ev.typShift, View.typShift, Wrap.typShift]
      refine lexEv_left_norm ?_
      have h1 : PolyLe (Poly.shift c2.elimShift (Poly.add (Poly.shift c.elimShift (EPolyView w)) (Poly.shift w.typShift (EPolyCo c))))
          (Poly.shift (max c1.elimShift c2.elimShift) (Poly.add (Poly.shift c.elimShift (EPolyView w)) (Poly.shift w.typShift (EPolyCo c)))) :=
        Poly.shift_mono_exp (Nat.le_max_right _ _) _
      have h2 : PolyLe (Poly.shift (w.typShift + c.typShift) (EPolyCo c2))
          (Poly.shift (w.typShift + c.typShift) (Poly.add (EPolyCo c1) (EPolyCo c2))) :=
        (PolyLe.le_add_left _ _).shift _
      have h3 : PolyLt [] (Poly.shift (w.typShift + c.typShift) [1]) := PolyLt.zero_lt_shift_one _
      refine ((PolyLe.add_add h1 h2).add_le_lt h3).congr ?_ ?_
      · intro i; simp only [Poly.getD_add, List.getD_nil]; omega
      · intro i
        rw [show (c1.case c2).elimShift = max c1.elimShift c2.elimShift from rfl,
          show EPolyCo (c1.case c2) = Poly.add [1] (Poly.add (EPolyCo c1) (EPolyCo c2)) from rfl]
        simp only [Poly.getD_add, Poly.getD_shift_add]; omega
  | distLPair => exact lexEv_distLPair _ _ _
  | @distLBoth w1 w2 =>
      dsimp only [Ev.nlex, EPolyEv, EPolyView, Ev.typShift, View.typShift]
      refine lexEv_left_norm ?_
      have h1 : PolyLt [1] (Poly.shift (max w1.typShift w2.typShift) [2]) :=
        PolyLt.one_lt_two.lt_of_lt_of_le (Poly.shift_mono_exp (Nat.zero_le _) [2])
      have h2 : PolyLe (Poly.add (EPolyView w1) (EPolyView w2))
          (Poly.shift 1 (Poly.add (EPolyView w1) (EPolyView w2))) := Poly.le_shift1 _
      exact (h1.add_lt_le h2).congr (PolyEq.refl _) (PolyEq.add_comm _ _)
  | @distLInl c w1 e2 | @distLInr c w1 e2 =>
      dsimp only [Ev.nlex, EPolyEv, EPolyView, Ev.typShift, Poly.shift]
      refine lexEv_left_norm ?_
      have hlt := PolyLt.zero_lt_one.add_right (Poly.add
        (Poly.add (Poly.shift c.elimShift (EPolyView w1)) (Poly.shift w1.typShift (EPolyCo c)))
        (EPolyEv e2))
      refine hlt.congr ?_ (PolyEq.refl _)
      intro i
      change (Poly.add [] _).getD i 0 =
        (Poly.add (Poly.add (Poly.add (Poly.shift c.elimShift (EPolyView w1)) (Poly.shift w1.typShift (EPolyCo c))) (EPolyEv e2))
          (Poly.shift (max (w1.typShift + c.typShift) e2.typShift) [])).getD i 0
      simp only [Poly.getD_add, Poly.getD_shift_nil, List.getD_nil]; omega
  | pair | inl | inr =>
      dsimp only [Ev.nlex, EPolyEv, EPolyView, Ev.typShift, PolyEv, PolyView, PolyWrap,
        PendEv, PendView, Wrap.stored]
      exact lexEv_right_eq (PolyEq.refl _)
        (fun i => by simp only [PolyCo, Co.mskel, CoMSkel.poly, Poly.getD_add]; omega)
        (by simp only [Co.pend, Co.mskel, CoMSkel.pend]; omega)
  | all =>
      dsimp only [Ev.nlex, EPolyEv, EPolyView, Ev.typShift, PolyEv, PolyView, PolyWrap,
        PendEv, PendView, Wrap.stored, Poly.shift]
      exact lexEv_right_eq
        ((PolyEq.add_congr (PolyEq.refl _) (PolyEq.shift_nil _)).trans (PolyEq.add_nil_right _)).symm
        (fun i => by simp only [PolyCo, Co.mskel, CoMSkel.poly, Poly.getD_add]; omega)
        (by simp only [Co.pend, Co.mskel, CoMSkel.pend]; omega)
  | @typ w A c d =>
      dsimp only [Ev.nlex, EPolyEv, EPolyView, Ev.typShift, PolyEv, PolyView, PolyWrap,
        PendEv, PendView, Wrap.stored]
      have hle : PolyLe
          (Poly.add (Poly.shift (d.elimShift + c.typShift) (Poly.add [1] (EPolyView w)))
            (Poly.add (Poly.shift w.typShift (Poly.add (EPolyCo c) (EPolyCo d))) [1]))
          (Poly.add (Poly.shift (d.elimShift + c.typShift) (EPolyView w))
            (Poly.shift w.typShift (Poly.add (Poly.shift (d.elimShift + c.typShift) [1])
              (Poly.add (Poly.add (EPolyCo c) (EPolyCo d)) [1])))) := by
        have h1 : PolyLe (Poly.shift (d.elimShift + c.typShift) [1])
            (Poly.shift w.typShift (Poly.shift (d.elimShift + c.typShift) [1])) := by
          rw [Poly.shift_add_exp]; exact Poly.shift_mono_exp (by omega) _
        have h2 : PolyLe [1] (Poly.shift w.typShift [1]) := Poly.shift_mono_exp (Nat.zero_le _) _
        refine (PolyLe.add_add (PolyLe.refl (Poly.shift (d.elimShift + c.typShift) (EPolyView w)))
          (PolyLe.add_add h1 (PolyLe.add_add (PolyLe.refl (Poly.shift w.typShift (Poly.add (EPolyCo c) (EPolyCo d)))) h2))).congr ?_ ?_
        · intro i; simp only [Poly.getD_add, Poly.getD_shift_add]; omega
        · intro i; simp only [Poly.getD_add, Poly.getD_shift_add]
      exact lexEv_le_right hle
        (fun i => by simp only [PolyCo, Co.mskel, CoMSkel.poly, Poly.getD_add]; omega)
        (by simp only [Co.pend, Co.mskel, CoMSkel.pend]; omega)
  | @fld w a c =>
      dsimp only [Ev.nlex, EPolyEv, EPolyView, Ev.typShift, PolyEv, PolyView, PolyWrap,
        PendEv, PendView, Wrap.stored]
      change LexEv (Poly.norm (if UnderPair c then EPolyView w else
                      Poly.add (Poly.shift c.elimShift (EPolyView w)) (Poly.add (Poly.shift w.typShift (EPolyCo c)) [1])),
                    Poly.norm (Poly.add (if UnderPair c then [1] else []) (PolyView w)), c.pend + 1 + PendView w)
                   (Poly.norm (Poly.add (Poly.shift (if UnderPair c then 0 else c.elimShift) (EPolyView w))
                      (Poly.shift w.typShift (if UnderPair c then [] else Poly.add [1] (EPolyCo c)))),
                    Poly.norm (Poly.add (PolyView w) (if UnderPair c then [1] else [])), PendView w + (c.pend + 2))
      cases UnderPair c with
      | true =>
          simp only [↓reduceIte, Poly.shift]
          exact lexEv_right_eq
            ((PolyEq.add_congr (PolyEq.refl _) (PolyEq.shift_nil _)).trans (PolyEq.add_nil_right _)).symm
            (PolyEq.add_comm _ _) (by omega)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 : PolyLe [1] (Poly.shift w.typShift [1]) := Poly.shift_mono_exp (Nat.zero_le _) _
          have hle : PolyLe (Poly.add (Poly.shift c.elimShift (EPolyView w))
                (Poly.add (Poly.shift w.typShift (EPolyCo c)) [1]))
              (Poly.add (Poly.shift c.elimShift (EPolyView w))
                (Poly.shift w.typShift (Poly.add [1] (EPolyCo c)))) := by
            refine (PolyLe.add_add (PolyLe.refl _) (PolyLe.add_add (PolyLe.refl _) h1)).congr (PolyEq.refl _) ?_
            intro i; simp only [Poly.getD_add, Poly.getD_shift_add]; omega
          exact lexEv_le_right hle (PolyEq.add_comm _ _) (by omega)
  | @mu w c hok =>
      dsimp only [Ev.nlex, EPolyEv, Ev.typShift, PolyEv, PendEv]
      change LexEv (Poly.norm (Poly.add (Poly.shift 0 (Poly.add (Poly.shift (c.psubst (PathSubst.one w.loc)).elimShift (EPolyView w))
                      (Poly.shift w.typShift (EPolyCo (c.psubst (PathSubst.one w.loc)))))) (Poly.shift _ [])),
                    Poly.norm (Poly.add (Poly.add (PolyView w) (PolyCo (c.psubst (PathSubst.one w.loc)))) []),
                    PendView w + (c.psubst (PathSubst.one w.loc)).pend + 1)
                   (Poly.norm (Poly.add (Poly.shift c.elimShift (EPolyView w)) (Poly.shift w.typShift (EPolyCo c))),
                    Poly.norm (Poly.add (PolyView w) (PolyCo c)),
                    PendView w + (c.pend + 2))
      rw [Co.elimShift_psubst (VarOnly.one _) _ hok, EPolyCo_psubst (VarOnly.one _) _ hok,
        PolyCo_psubst (VarOnly.one _) _ hok, Co.pend_psubst (VarOnly.one _) _ hok]
      simp only [Poly.shift]
      exact lexEv_right_eq
        ((PolyEq.add_congr (PolyEq.refl _) (PolyEq.shift_nil _)).trans (PolyEq.add_nil_right _))
        (PolyEq.add_nil_right _) (by omega)
  | projFld => exact lexEv_projFld _ _ _
  | projFldI => exact lexEv_projFldI _ _ _
  | projObj _ =>
      simp only [Ev.nlex, EPolyEv, EPolyView, PolyEv, PolyView, PendEv, PendView]
      exact lexEv_right_eq (PolyEq.refl _)
        (fun i => by cases i with | zero => rfl | succ i1 => cases i1 <;> rfl) (by omega)
  | fldIDone | selSDone | bothDone =>
      simp only [Ev.nlex, EPolyEv, EPolyView, PolyEv, PolyView, PendEv, PendView]
      exact lexEv_right_eq (PolyEq.refl _) (PolyEq.refl _) (by omega)
  | snglDone =>
      simp only [Ev.nlex, EPolyEv, PolyEv, PendEv, PendView, PureEv, PureView, ↓reduceIte]
      exact lexEv_right_eq (PolyEq.add_nil_left _).symm (PolyEq.add_nil_left _).symm (by omega)
  | @upStart w P A =>
      dsimp only [Ev.nlex, EPolyEv, Ev.typShift, PolyEv, PendEv]
      rw [PureEv_toEv, Ev.typShift_toEv, EPolyEv_toEv, PolyEv_toEv, PendEv_toEv]
      have h1 : PolyLe [1] (Poly.shift w.typShift [1]) := Poly.shift_mono_exp (Nat.zero_le _) _
      have hle : PolyLe
          (Poly.add (Poly.shift (if PurePath0 P = true then 0 else P.typShift) (EPolyView w))
            (Poly.add [1] (if PurePath0 P = true then [] else Poly.shift w.typShift (EPolyPath P))))
          (Poly.add (Poly.shift (if PurePath0 P = true then 0 else P.typShift) (EPolyView w))
            (Poly.shift w.typShift (Poly.add [1] (if PurePath0 P = true then [] else EPolyPath P)))) := by
        refine (PolyLe.add_add (PolyLe.refl _) (PolyLe.add_add h1 (PolyLe.refl _))).congr (PolyEq.refl _) ?_
        intro i
        cases PurePath0 P with
        | true => simp only [↓reduceIte, Poly.getD_add, Poly.getD_shift_add, Poly.getD_shift_nil, List.getD_nil]
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Poly.getD_add, Poly.getD_shift_add]
      exact lexEv_le_right hle (PolyEq.refl _) (by simp only [Co.pend, PathCo.pend, Co.mskel, CoMSkel.pend]; omega)
  | @downStart w P A =>
      dsimp only [Ev.nlex, EPolyEv, Ev.typShift, PolyEv, PendEv]
      rw [PureEv_toEv, Ev.typShift_toEv, EPolyEv_toEv, PolyEv_toEv, PendEv_toEv]
      refine lexEv_right_eq ?_ (PolyEq.refl _) (by simp only [Co.pend, PathCo.pend, Co.mskel, CoMSkel.pend]; omega)
      change PolyEq (Poly.add (Poly.shift (if PurePath0 P = true then 0 else P.typShift) (EPolyView w))
          (if PurePath0 P = true then [] else Poly.shift w.typShift (EPolyPath P)))
        (Poly.add (Poly.shift (if PurePath0 P = true then 0 else P.typShift) (EPolyView w))
          (Poly.shift w.typShift (if PurePath0 P = true then [] else EPolyPath P)))
      cases PurePath0 P with
      | true =>
          simp only [↓reduceIte]
          exact PolyEq.add_congr (PolyEq.refl _) (PolyEq.shift_nil _).symm
      | false => exact PolyEq.refl _
  | @boxStart w P A c =>
      dsimp only [Ev.nlex, EPolyEv, Ev.typShift, PolyEv, PendEv]
      rw [PureEv_toEv, Ev.typShift_toEv, EPolyEv_toEv, PolyEv_toEv, PendEv_toEv]
      refine lexEv_right_eq ?_ (PolyEq.refl _) (by simp only [Co.pend, PathCo.pend, Co.mskel, CoMSkel.pend]; omega)
      intro i
      change (Poly.add (Poly.shift (c.elimShift + if PurePath0 P = true then 0 else P.typShift) (EPolyView w))
        (Poly.add (Poly.shift (w.typShift + if PurePath0 P = true then 0 else P.typShift) (EPolyCo c))
          (if PurePath0 P = true then [] else Poly.shift (w.typShift + c.typShift) (EPolyPath P)))).getD i 0 =
        (Poly.add (Poly.shift (c.elimShift + if PurePath0 P = true then 0 else P.typShift) (EPolyView w))
          (Poly.shift w.typShift (Poly.add (Poly.shift (if PurePath0 P = true then 0 else P.typShift) (EPolyCo c))
            (if PurePath0 P = true then [] else Poly.shift c.typShift (EPolyPath P))))).getD i 0
      cases PurePath0 P with
      | true => simp only [↓reduceIte, Poly.getD_add, Poly.getD_shift_add, Poly.getD_shift_nil, Poly.shift_add_exp, List.getD_nil]
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Poly.getD_add, Poly.getD_shift_add, Poly.shift_add_exp]
  | @convSelStart w _ P _ _ _ | @convSnglStart w _ P _ _ =>
      dsimp only [Ev.nlex, EPolyEv, Ev.typShift, PolyEv, PendEv, Poly.shift]
      rw [PureEv_toEv, EPolyEv_toEv, PolyEv_toEv, PendEv_toEv]
      have hle : PolyLe (Poly.add (EPolyView w) (if PurePath0 P = true then [] else EPolyPath P))
          (Poly.add (EPolyView w) (Poly.shift w.typShift (if PurePath0 P = true then [] else EPolyPath P))) :=
        (Poly.shift_mono_exp (Nat.zero_le w.typShift) _).add_left _
      exact lexEv_le_right hle (PolyEq.refl _) (by simp only [Co.pend, PathCo.pend, Co.mskel, CoMSkel.pend]; omega)
  | @upSeal y A c w _ =>
      simp only [Ev.nlex, EPolyEv, EPolyView, PureEv, PureView, ↓reduceIte, Poly.shift]
      refine lexEv_left_norm ?_
      have hlt := PolyLt.zero_lt_one.add_left
        (Poly.add (Poly.shift c.elimShift (EPolyView w)) (Poly.shift w.typShift (EPolyCo c)))
      refine hlt.congr (PolyEq.add_nil_right _) ?_
      intro i; simp only [Poly.getD_add, List.getD_nil]; omega
  | @upObj _ _ w _ _ =>
      simp only [Ev.nlex, EPolyEv, PureEv, PureView, ↓reduceIte, Poly.shift]
      refine lexEv_left_norm ?_
      have hlt := PolyLt.zero_lt_one.add_left (EPolyView w)
      refine hlt.congr (PolyEq.add_nil_right _) ?_
      intro i; simp only [Poly.getD_add, List.getD_nil]; omega
  | upTyp => exact lexEv_upTyp _ _ _ _ _
  | downTyp => exact lexEv_downTyp _ _ _ _ _
  | boxTyp => exact lexEv_boxTyp _ _ _ _ _ _
  | downObj _ | convDone =>
      simp only [Ev.nlex, EPolyEv, PolyEv, PendEv, PendView, PureEv, PureView, ↓reduceIte, Poly.shift]
      exact lexEv_right_eq (PolyEq.add_nil_right _).symm (PolyEq.add_nil_right _).symm (by omega)
  | boxObj _ =>
      simp only [Ev.nlex, EPolyEv, EPolyView, Ev.typShift, PolyEv, PolyView, PolyWrap,
        PendEv, PendView, Wrap.stored, PureEv, PureView, ↓reduceIte, Nat.add_zero]
      exact lexEv_right_eq
        (PolyEq.add_congr (PolyEq.refl _) (PolyEq.add_nil_right _)).symm
        (fun i => by simp only [Poly.getD_add]; simp) (by omega)
  | @fix w c hs =>
      dsimp only [Ev.nlex, EPolyEv, Ev.typShift, PolyEv]
      rw [Co.elimShift_of_SpineSafe (SpineSafe_subst0 hs), EPolyCo_of_SpineSafe (SpineSafe_subst0 hs),
        Co.subst0, PolyCo_csubstCo_ProdSpine _ _ _ hs (fun i => by
          cases i using Fin.cases with | zero => exact hs | succ _ => rfl)]
      exact lexEv_mid_norm (PolyEq.refl _) ((PolyLt.omega_add _).add_left _)

/-- **Unconditional constructive termination of `CoPDotFix.Step` (ordinal `< ω^ω × ω^ω × ω`) — ZERO `Classical.choice`!** -/
theorem Step.wf (O : StoreOracle s) : WellFounded (fun e' e => Step O e e') :=
  Subrelation.wf (fun st => Step.lex_lt st) (InvImage.wf Ev.nlex lexEv_wf)

/-! ## 3. Type equivalence `TyEq Γ` (structural congruence of `AliasEq Γ`) -/

theorem labels_subst : ∀ (T : Ty s1) (σ : PathSubst s1 s2), labels (T.subst σ) = labels T
  | .top, _ | .bot, _ | .rcd (.typ _ _ _), _ | .rcd (.trm _ _), _
  | .or _ _, _ | .sel _ _, _ | .mu _, _ | .all _ _, _ | .sngl _, _ => rfl
  | .and S T, σ => by simp only [Ty.subst, labels, labels_subst S σ, labels_subst T σ]

theorem Record.subst {T : Ty s1} (h : Record T) (σ : PathSubst s1 s2) : Record (T.subst σ) := by
  induction h with
  | typ => exact .typ
  | fld => exact .fld
  | and _ _ hdis ih1 ih2 =>
      exact .and ih1 ih2 (fun ℓ h1 h2 => hdis ℓ (by rwa [labels_subst] at h1) (by rwa [labels_subst] at h2))

theorem member_subst : ∀ (T : Ty s1) (σ : PathSubst s1 s2) (A : Label),
    member (T.subst σ) A = (member T A).map (fun U => U.subst σ)
  | .top, _, _ | .bot, _, _ | .rcd (.trm _ _), _, _ | .or _ _, _, _ | .sel _ _, _, _
  | .mu _, _, _ | .all _ _, _, _ | .sngl _, _, _ => rfl
  | .rcd (.typ B S U), σ, A => by simp only [Ty.subst, Dec.subst, member]; split <;> rfl
  | .and S T, σ, A => by
      simp only [Ty.subst, member, member_subst S σ A, member_subst T σ A]
      cases member T A <;> cases member S A <;> rfl

theorem fieldMember_subst : ∀ (T : Ty s1) (σ : PathSubst s1 s2) (a : Label),
    fieldMember (T.subst σ) a = (fieldMember T a).map (fun F => F.subst σ)
  | .top, _, _ | .bot, _, _ | .rcd (.typ _ _ _), _, _ | .or _ _, _, _ | .sel _ _, _, _
  | .mu _, _, _ | .all _ _, _, _ | .sngl _, _, _ => rfl
  | .rcd (.trm b F), σ, a => by simp only [Ty.subst, Dec.subst, fieldMember]; split <;> rfl
  | .and S T, σ, a => by
      simp only [Ty.subst, fieldMember, fieldMember_subst S σ a, fieldMember_subst T σ a]
      cases fieldMember T a <;> cases fieldMember S a <;> rfl

theorem Ctx.nodeTy_weaken {Γ : Ctx s} {S : Ty s} {b : Bool} :
    ∀ (p : Path s), (Γ.cons S b).nodeTy p.weaken = (Γ.nodeTy p).map Ty.weaken
  | .var x => by
      simp only [Path.weaken, Path.rename, Rename.succ, Ctx.nodeTy, Ctx.cons]
      cases Γ.lookup x <;> rfl
  | .sel p a => by
      simp only [Path.weaken, Path.rename, Ctx.nodeTy]
      rw [show p.rename Rename.succ = p.weaken from rfl, Ctx.nodeTy_weaken p]
      cases hnp : Γ.nodeTy p with
      | none => rfl
      | some U =>
          cases U with
          | mu T0 =>
              simp only [Option.map, Ty.weaken, Ty.rename]
              have hsub : (T0.rename Rename.succ.lift).substPath p.weaken = (T0.substPath p).weaken :=
                (Ty.substPath_rename T0 p Rename.succ).symm
              rw [hsub, Ty.weaken, ← Ty.subst_ofRename, fieldMember_subst]
              cases hf : fieldMember (T0.substPath p) a with
              | none => rfl
              | some F =>
                  cases F with
                  | mu T1 => simp only [Option.map, Ty.subst_ofRename, Ty.rename]
                  | all S1 T1 => simp only [Option.map, Ty.subst_ofRename, Ty.rename]
                  | _ => simp only [Option.map, Ty.subst_ofRename, Ty.rename]
          | _ => rfl

theorem AliasStep.weaken {Γ : Ctx s} {S : Ty s} {b : Bool} {p q : Path s}
    (h : AliasStep Γ p q) : AliasStep (Γ.cons S b) p.weaken q.weaken := by
  induction h with
  | @base p0 T0 a q0 hn hf =>
      have hn' : (Γ.cons S b).nodeTy p0.weaken = some (.mu (T0.rename Rename.succ.lift)) := by
        rw [Ctx.nodeTy_weaken, hn]; rfl
      have hf' : fieldMember ((T0.rename (Rename.succ (k := .var)).lift).substPath (p0.weaken (k := .var))) a =
          some (.sngl (q0.weaken (k := .var))) := by
        have hsub : (T0.rename (Rename.succ (k := .var)).lift).substPath (p0.weaken (k := .var)) = (T0.substPath p0).weaken :=
          (Ty.substPath_rename T0 p0 Rename.succ).symm
        rw [hsub, Ty.weaken, ← Ty.subst_ofRename, fieldMember_subst, hf]
        simp only [Option.map, Ty.subst_ofRename, Ty.rename, Path.weaken]
      exact .base hn' hf'
  | sel _ ih => exact .sel ih

theorem AliasEq.weaken {Γ : Ctx s} {S : Ty s} {b : Bool} {p q : Path s}
    (h : AliasEq Γ p q) : AliasEq (Γ.cons S b) p.weaken q.weaken := by
  induction h with
  | refl => exact .refl
  | step hs => exact .step hs.weaken
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem Ctx.nodeTy_cons_top_here_sel (Γ : Ctx s) (a : Label) :
    (Γ.cons .top false).nodeTy (.sel (.var .here) a) = none := rfl

theorem Ctx.nodeTy_cons_top_inv {Γ : Ctx s} {p : Path (s,x)} {T0 : Ty ((s,x),x)}
    (hn : (Γ.cons .top false).nodeTy p = some (.mu T0)) :
    ∃ p0 : Path s, p = p0.weaken ∧ ∃ T0' : Ty (s,x), Γ.nodeTy p0 = some (.mu T0') ∧
      T0 = T0'.rename Rename.succ.lift := by
  induction p generalizing T0 with
  | var x =>
      cases x with
      | here => cases hn
      | there y =>
          cases hly : Γ.lookup y with
          | mu T0' =>
              simp only [Ctx.nodeTy, Ctx.cons, hly, Ty.weaken, Ty.rename] at hn
              cases hn
              exact ⟨.var y, rfl, T0', by simp [Ctx.nodeTy, hly], rfl⟩
          | _ => simp [Ctx.nodeTy, Ctx.cons, hly, Ty.weaken, Ty.rename] at hn
  | sel p1 a ih =>
      simp only [Ctx.nodeTy] at hn
      cases hn1 : (Γ.cons .top false).nodeTy p1 with
      | none => rw [hn1] at hn; cases hn
      | some U1 =>
          rw [hn1] at hn
          cases U1 with
          | mu T1 =>
              obtain ⟨p0, hp1, T1', hn0, hT1⟩ := ih hn1
              subst hp1; subst hT1
              dsimp only at hn
              have hsub : (T1'.rename Rename.succ.lift).substPath p0.weaken = (T1'.substPath p0).weaken :=
                (Ty.substPath_rename T1' p0 Rename.succ).symm
              rw [hsub, Ty.weaken, ← Ty.subst_ofRename, fieldMember_subst] at hn
              cases hf : fieldMember (T1'.substPath p0) a with
              | none => rw [hf] at hn; cases hn
              | some F =>
                  rw [hf] at hn
                  cases F with
                  | mu T2 =>
                      simp only [Option.map, Ty.subst_ofRename, Ty.rename] at hn
                      cases hn
                      exact ⟨.sel p0 a, rfl, T2, by simp [Ctx.nodeTy, hn0, hf], rfl⟩
                  | _ => simp [Ty.subst_ofRename, Ty.rename] at hn
          | _ => cases hn

theorem AliasStep.subst_one {Γ : Ctx s} {p : Path s} {q1 q2 : Path (s,x)}
    (h : AliasStep (Γ.cons .top false) q1 q2) :
    AliasStep Γ (q1.subst (PathSubst.one p)) (q2.subst (PathSubst.one p)) := by
  induction h with
  | @base p1 T1 a q hn hf =>
      obtain ⟨p0, rfl, T0, hn0, rfl⟩ := Ctx.nodeTy_cons_top_inv hn
      have hsub : (T0.rename Rename.succ.lift).substPath p0.weaken = (T0.substPath p0).weaken :=
        (Ty.substPath_rename T0 p0 Rename.succ).symm
      rw [hsub, Ty.weaken, ← Ty.subst_ofRename, fieldMember_subst] at hf
      cases hf0 : fieldMember (T0.substPath p0) a with
      | none => rw [hf0] at hf; cases hf
      | some F =>
          rw [hf0] at hf
          cases F with
          | sngl q0 =>
              simp only [Option.map, Ty.subst_ofRename, Ty.rename] at hf
              cases hf
              have hp0 : p0.weaken.subst (PathSubst.one p) = p0 := by
                rw [Path.weaken, ← Path.subst_ofRename, Path.subst_subst,
                  PDot.Source.PathSubst.ofRename_succ_comp_one, Path.subst_ofRename, Path.rename_id]
              have hq0 : (q0.rename Rename.succ).subst (PathSubst.one p) = q0 := by
                rw [← Path.subst_ofRename, Path.subst_subst,
                  PDot.Source.PathSubst.ofRename_succ_comp_one, Path.subst_ofRename, Path.rename_id]
              simp only [Path.subst, hp0, hq0]
              exact .base hn0 hf0
          | _ => simp [Ty.subst_ofRename, Ty.rename] at hf
  | sel _ ih => exact .sel ih

theorem AliasEq.subst_one {Γ : Ctx s} {p : Path s} {q1 q2 : Path (s,x)}
    (h : AliasEq (Γ.cons .top false) q1 q2) :
    AliasEq Γ (q1.subst (PathSubst.one p)) (q2.subst (PathSubst.one p)) := by
  induction h with
  | refl => exact .refl
  | step hs => exact .step hs.subst_one
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem AliasEq.subst {Γ2 : Ctx s2} {σ1 σ2 : PathSubst s1 s2}
    (hσ : ∀ x, AliasEq Γ2 (σ1.var x) (σ2.var x)) :
    ∀ (p : Path s1), AliasEq Γ2 (p.subst σ1) (p.subst σ2)
  | .var x => hσ x
  | .sel p a => (AliasEq.subst hσ p).sel a

mutual

inductive TyEq : {s : Sig} → Ctx s → Ty s → Ty s → Prop where
  | top : TyEq Γ .top .top
  | bot : TyEq Γ .bot .bot
  | rcd : DecEq Γ D1 D2 → TyEq Γ (.rcd D1) (.rcd D2)
  | and : TyEq Γ S1 S2 → TyEq Γ T1 T2 → TyEq Γ (.and S1 T1) (.and S2 T2)
  | or : TyEq Γ S1 S2 → TyEq Γ T1 T2 → TyEq Γ (.or S1 T1) (.or S2 T2)
  | sel : AliasEq Γ p1 p2 → TyEq Γ (.sel p1 A) (.sel p2 A)
  | mu : TyEq (Γ.cons .top false) T1 T2 → TyEq Γ (.mu T1) (.mu T2)
  | all : TyEq Γ S1 S2 → TyEq (Γ.cons .top false) T1 T2 → TyEq Γ (.all S1 T1) (.all S2 T2)
  | sngl : AliasEq Γ p1 p2 → TyEq Γ (.sngl p1) (.sngl p2)

inductive DecEq : {s : Sig} → Ctx s → Dec s → Dec s → Prop where
  | typ : TyEq Γ S1 S2 → TyEq Γ T1 T2 → DecEq Γ (.typ A S1 T1) (.typ A S2 T2)
  | trm : TyEq Γ T1 T2 → DecEq Γ (.trm a T1) (.trm a T2)

end

mutual

theorem TyEq.refl {Γ : Ctx s} : ∀ (T : Ty s), TyEq Γ T T
  | .top => .top
  | .bot => .bot
  | .rcd D => .rcd (DecEq.refl D)
  | .and S T => .and (TyEq.refl S) (TyEq.refl T)
  | .or S T => .or (TyEq.refl S) (TyEq.refl T)
  | .sel _ _ => .sel .refl
  | .mu T => .mu (TyEq.refl T)
  | .all S T => .all (TyEq.refl S) (TyEq.refl T)
  | .sngl _ => .sngl .refl

theorem DecEq.refl {Γ : Ctx s} : ∀ (D : Dec s), DecEq Γ D D
  | .typ _ S T => .typ (TyEq.refl S) (TyEq.refl T)
  | .trm _ T => .trm (TyEq.refl T)

end

mutual

theorem TyEq.symm {Γ : Ctx s} {T1 T2 : Ty s} : TyEq Γ T1 T2 → TyEq Γ T2 T1
  | .top => .top
  | .bot => .bot
  | .rcd h => .rcd h.symm
  | .and h1 h2 => .and h1.symm h2.symm
  | .or h1 h2 => .or h1.symm h2.symm
  | .sel h => .sel h.symm
  | .mu h => .mu h.symm
  | .all h1 h2 => .all h1.symm h2.symm
  | .sngl h => .sngl h.symm

theorem DecEq.symm {Γ : Ctx s} {D1 D2 : Dec s} : DecEq Γ D1 D2 → DecEq Γ D2 D1
  | .typ h1 h2 => .typ h1.symm h2.symm
  | .trm h => .trm h.symm

end

mutual

theorem TyEq.trans {Γ : Ctx s} {T1 T2 T3 : Ty s} : TyEq Γ T1 T2 → TyEq Γ T2 T3 → TyEq Γ T1 T3
  | .top, .top => .top
  | .bot, .bot => .bot
  | .rcd h1, .rcd h2 => .rcd (h1.trans h2)
  | .and h1 h2, .and h3 h4 => .and (h1.trans h3) (h2.trans h4)
  | .or h1 h2, .or h3 h4 => .or (h1.trans h3) (h2.trans h4)
  | .sel h1, .sel h2 => .sel (h1.trans h2)
  | .mu h1, .mu h2 => .mu (h1.trans h2)
  | .all h1 h2, .all h3 h4 => .all (h1.trans h3) (h2.trans h4)
  | .sngl h1, .sngl h2 => .sngl (h1.trans h2)

theorem DecEq.trans {Γ : Ctx s} {D1 D2 D3 : Dec s} : DecEq Γ D1 D2 → DecEq Γ D2 D3 → DecEq Γ D1 D3
  | .typ h1 h2, .typ h3 h4 => .typ (h1.trans h3) (h2.trans h4)
  | .trm h1, .trm h2 => .trm (h1.trans h2)

end

mutual

theorem TyEq.subst_paths {Γ : Ctx s2} {σ1 σ2 : PathSubst s1 s2}
    (hσ : ∀ x, AliasEq Γ (σ1.var x) (σ2.var x)) :
    ∀ (T : Ty s1), TyEq Γ (T.subst σ1) (T.subst σ2)
  | .top => .top
  | .bot => .bot
  | .rcd D => .rcd (DecEq.subst_paths hσ D)
  | .and S T => .and (TyEq.subst_paths hσ S) (TyEq.subst_paths hσ T)
  | .or S T => .or (TyEq.subst_paths hσ S) (TyEq.subst_paths hσ T)
  | .sel p _ => .sel (AliasEq.subst hσ p)
  | .mu T => .mu (TyEq.subst_paths (fun x => by
      cases x with | here => exact .refl | there y => exact (hσ y).weaken) T)
  | .all S T => .all (TyEq.subst_paths hσ S) (TyEq.subst_paths (fun x => by
      cases x with | here => exact .refl | there y => exact (hσ y).weaken) T)
  | .sngl p => .sngl (AliasEq.subst hσ p)

theorem DecEq.subst_paths {Γ : Ctx s2} {σ1 σ2 : PathSubst s1 s2}
    (hσ : ∀ x, AliasEq Γ (σ1.var x) (σ2.var x)) :
    ∀ (D : Dec s1), DecEq Γ (D.subst σ1) (D.subst σ2)
  | .typ _ S T => .typ (TyEq.subst_paths hσ S) (TyEq.subst_paths hσ T)
  | .trm _ T => .trm (TyEq.subst_paths hσ T)

end

theorem TyEq.substPath_right {Γ : Ctx s} (T : Ty (s,x)) {p1 p2 : Path s} (h : AliasEq Γ p1 p2) :
    TyEq Γ (T.substPath p1) (T.substPath p2) :=
  TyEq.subst_paths (fun x => by cases x with | here => exact h | there _ => exact .refl) T

theorem AliasStep.subst_lift {Γ1 : Ctx s1} {Γ2 : Ctx s2} {σ : PathSubst s1 s2}
    (hstep : ∀ q1 q2, AliasStep Γ1 q1 q2 → AliasStep Γ2 (q1.subst σ) (q2.subst σ))
    {q1 q2 : Path (s1,x)} (h : AliasStep (Γ1.cons .top false) q1 q2) :
    AliasStep (Γ2.cons .top false) (q1.subst σ.lift) (q2.subst σ.lift) := by
  induction h with
  | @base p1 T1 a q hn hf =>
      obtain ⟨p0, rfl, T0, hn0, rfl⟩ := Ctx.nodeTy_cons_top_inv hn
      have hsub : (T0.rename Rename.succ.lift).substPath p0.weaken = (T0.substPath p0).weaken :=
        (Ty.substPath_rename T0 p0 Rename.succ).symm
      rw [hsub, Ty.weaken, ← Ty.subst_ofRename, fieldMember_subst] at hf
      cases hf0 : fieldMember (T0.substPath p0) a with
      | none => rw [hf0] at hf; cases hf
      | some F =>
          rw [hf0] at hf
          cases F with
          | sngl q0 =>
              simp only [Option.map, Ty.subst_ofRename, Ty.rename] at hf
              cases hf
              have hbase : AliasStep Γ2 ((Path.sel p0 a).subst σ) (q0.subst σ) :=
                hstep _ _ (.base hn0 hf0)
              have hwk : AliasStep (Γ2.cons .top false) ((p0.subst σ).weaken.sel a) (q0.subst σ).weaken :=
                AliasStep.weaken (S := .top) (b := false) hbase
              show AliasStep (Γ2.cons .top false) ((p0.weaken.sel a).subst σ.lift) (q0.weaken.subst σ.lift)
              simp only [Path.subst, Path.weaken_subst_lift]
              exact hwk
          | _ => simp [Ty.subst_ofRename, Ty.rename] at hf
  | sel _ ih => exact .sel ih

theorem AliasEq.of_step_map {Γ1 : Ctx s1} {Γ2 : Ctx s2} {σ : PathSubst s1 s2}
    (hstep : ∀ q1 q2, AliasStep Γ1 q1 q2 → AliasStep Γ2 (q1.subst σ) (q2.subst σ))
    {q1 q2 : Path s1} (h : AliasEq Γ1 q1 q2) :
    AliasEq Γ2 (q1.subst σ) (q2.subst σ) := by
  induction h with
  | refl => exact .refl
  | step hs => exact .step (hstep _ _ hs)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

mutual

theorem TyEq.subst_of_step {Γ1 : Ctx s1} {Γ2 : Ctx s2} {σ : PathSubst s1 s2}
    (hstep : ∀ q1 q2, AliasStep Γ1 q1 q2 → AliasStep Γ2 (q1.subst σ) (q2.subst σ))
    {T1 T2 : Ty s1} : TyEq Γ1 T1 T2 → TyEq Γ2 (T1.subst σ) (T2.subst σ)
  | .top => .top
  | .bot => .bot
  | .rcd h => .rcd (DecEq.subst_of_step hstep h)
  | .and h1 h2 => .and (TyEq.subst_of_step hstep h1) (TyEq.subst_of_step hstep h2)
  | .or h1 h2 => .or (TyEq.subst_of_step hstep h1) (TyEq.subst_of_step hstep h2)
  | .sel h => .sel (AliasEq.of_step_map hstep h)
  | .mu h => .mu (TyEq.subst_of_step (fun _ _ hs => AliasStep.subst_lift hstep hs) h)
  | .all h1 h2 => .all (TyEq.subst_of_step hstep h1)
      (TyEq.subst_of_step (fun _ _ hs => AliasStep.subst_lift hstep hs) h2)
  | .sngl h => .sngl (AliasEq.of_step_map hstep h)

theorem DecEq.subst_of_step {Γ1 : Ctx s1} {Γ2 : Ctx s2} {σ : PathSubst s1 s2}
    (hstep : ∀ q1 q2, AliasStep Γ1 q1 q2 → AliasStep Γ2 (q1.subst σ) (q2.subst σ))
    {D1 D2 : Dec s1} : DecEq Γ1 D1 D2 → DecEq Γ2 (D1.subst σ) (D2.subst σ)
  | .typ h1 h2 => .typ (TyEq.subst_of_step hstep h1) (TyEq.subst_of_step hstep h2)
  | .trm h => .trm (TyEq.subst_of_step hstep h)

end

theorem TyEq.substPath_both {Γ : Ctx s} {T1 T2 : Ty (s,x)} {p1 p2 : Path s}
    (hT : TyEq (Γ.cons .top false) T1 T2) (hp : AliasEq Γ p1 p2) :
    TyEq Γ (T1.substPath p1) (T2.substPath p2) :=
  (TyEq.subst_of_step (fun _ _ hs => hs.subst_one) hT).trans (TyEq.substPath_right T2 hp)

/-! ## 4. Views `VTy`, Canonical Forms, and `EvTy` Soundness (`preservation`, `progress`, `eval`) -/

def Ctx.WF (Γ : Ctx s) : Prop :=
  ∀ r U, Γ.nodeTy r = some U →
    (∃ T0, U = .mu T0 ∧ Record T0 ∧
      ∀ a F, fieldMember (T0.substPath r) a = some F →
        (∃ T1, F = .mu T1) ∨ (∃ S T1, F = .all S T1) ∨ (∃ q, F = .sngl q)) ∨
    (∃ S T, U = .all S T)

inductive Res (Γ : Ctx s) (p : Path s) : Ty s → Ty s → Prop where
  | mu : Res Γ p (.mu T) (T.substPath p)
  | sel : AliasStar Γ y r → Γ.nodeTy r = some (.mu T0) → member T0 A = some U →
      Res Γ p (.sel y A) (U.substPath r)

inductive ResStar (Γ : Ctx s) (p : Path s) : Ty s → Ty s → Prop where
  | refl : TyEq Γ S T → ResStar Γ p S T
  | head : Res Γ p S M → ResStar Γ p M T → ResStar Γ p S T

inductive WrapTy (Γ : Ctx s) (p : Path s) : Wrap s → Ty s → Ty s → Prop where
  | fld : CoTy Γ CoEnv.empty (some (.sel p0 a)) c T U → AliasEq Γ p0 p →
      WrapTy Γ p (.fld a c) (.rcd (.trm a T)) (.rcd (.trm a U))
  | typ : CoTy Γ CoEnv.empty none c S2 S1 → CoTy Γ CoEnv.empty none d T1 T2 →
      WrapTy Γ p (.typ A c d) (.rcd (.typ A S1 T1)) (.rcd (.typ A S2 T2))
  | all : CoTy Γ CoEnv.empty none c S2 S1 →
      CoTy (Γ.cons S2 false) CoEnv.empty.weaken none d T1 T2 →
      WrapTy Γ p (.all c d) (.all S1 T1) (.all S2 T2)
  | pair : CoTy Γ CoEnv.empty (some p0) c S T → CoTy Γ CoEnv.empty (some p0) d S U →
      AliasEq Γ p0 p →
      WrapTy Γ p (.pair c d) S (.and T U)
  | inl : CoTy Γ CoEnv.empty (some p0) c S T → AliasEq Γ p0 p →
      WrapTy Γ p (.inl c) S (.or T U)
  | inr : CoTy Γ CoEnv.empty (some p0) c S U → AliasEq Γ p0 p →
      WrapTy Γ p (.inr c) S (.or T U)

inductive CoSeqTy (Γ : Ctx s) (p : Path s) : Co s 0 → Ty s → Ty s → Prop where
  | single : CoTy Γ CoEnv.empty (some p0) c S' T' → AliasEq Γ p0 p →
      TyEq Γ S S' → TyEq Γ T' T → CoSeqTy Γ p c S T
  | seq : CoSeqTy Γ p c1 S M → CoSeqTy Γ p c2 M T → CoSeqTy Γ p (.seq c1 c2) S T

theorem CoSeqTy.conv_right {Γ : Ctx s} {p : Path s} {c : Co s 0} {S T T' : Ty s}
    (h : CoSeqTy Γ p c S T) (hty : TyEq Γ T T') : CoSeqTy Γ p c S T' := by
  induction h generalizing T' with
  | single hc hap hS hT => exact .single hc hap hS (hT.trans hty)
  | seq h1 _ _ ih2 => exact .seq h1 (ih2 hty)

theorem CoSeqTy.repath {Γ : Ctx s} {p1 p2 : Path s} {c : Co s 0} {S T : Ty s}
    (hp : AliasEq Γ p1 p2) (h : CoSeqTy Γ p1 c S T) : CoSeqTy Γ p2 c S T := by
  induction h with
  | single hc hap hS hT => exact .single hc (hap.trans hp) hS hT
  | seq _ _ ih1 ih2 => exact .seq ih1 ih2

inductive VTy (Γ : Ctx s) : View s → Ty s → Prop where
  | self : Γ.nodeTy r = some U → ResStar Γ r T U → VTy Γ (.bare r) T
  | comp : Γ.nodeTy r = some (.mu T0) → Comp (T0.substPath r) C →
      ResStar Γ r T C → VTy Γ (.bare r) T
  | sngl : AliasEq Γ p q → ResStar Γ p T (.sngl q) → VTy Γ (.bare p) T
  | wrap : VTy Γ w S → WrapTy Γ w.loc k S N → ResStar Γ w.loc T N → VTy Γ (.wrap k w) T
  | sealed : VTy Γ w S → CoSeqTy Γ w.loc c S M →
      TyEq Γ M (U.substPath r) →
      Γ.nodeTy r = some (.mu T0) → member T0 A = some U →
      AliasEq Γ y r → ResStar Γ w.loc T (.sel y A) →
      VTy Γ (.wrap (.sealed r A c) w) T
  | both : VTy Γ w1 T1 → VTy Γ w2 T2 → AliasEq Γ w1.loc w2.loc →
      ResStar Γ w1.loc T (.and T1 T2) → VTy Γ (.both w1 w2) T
  | fldI : VTy Γ w T1 → AliasEq Γ w.loc (.sel p a) →
      ResStar Γ p T (.rcd (.trm a T1)) → VTy Γ (.fldI p a w) T
  | top : ResStar Γ p T .top → VTy Γ (.bare p) T

theorem member_labels : ∀ {T : Ty s} {A : Label} {U : Ty s}, member T A = some U → A ∈ labels T
  | .rcd (.typ B _ _), A, _, h => by
      simp only [member] at h
      by_cases hAB : A = B
      · subst hAB; simp [labels]
      · simp [hAB] at h
  | .and S T, A, _, h => by
      simp only [member] at h; simp only [labels, List.mem_append]
      cases h1 : member T A with
      | some _ => exact .inr (member_labels h1)
      | none => rw [h1] at h; exact .inl (member_labels h)
  | .top, _, _, h | .bot, _, _, h | .rcd (.trm _ _), _, _, h | .or _ _, _, _, h
  | .sel _ _, _, _, h | .mu _, _, _, h | .all _ _, _, _, h | .sngl _, _, _, h => by simp [member] at h

theorem fieldMember_labels : ∀ {T : Ty s} {a : Label} {F : Ty s}, fieldMember T a = some F → a ∈ labels T
  | .rcd (.trm b _), a, _, h => by
      simp only [fieldMember] at h
      by_cases hab : a = b
      · subst hab; simp [labels]
      · simp [hab] at h
  | .and S T, a, _, h => by
      simp only [fieldMember] at h; simp only [labels, List.mem_append]
      cases h1 : fieldMember T a with
      | some _ => exact .inr (fieldMember_labels h1)
      | none => rw [h1] at h; exact .inl (fieldMember_labels h)
  | .top, _, _, h | .bot, _, _, h | .rcd (.typ _ _ _), _, _, h | .or _ _, _, _, h
  | .sel _ _, _, _, h | .mu _, _, _, h | .all _ _, _, _, h | .sngl _, _, _, h => by simp [fieldMember] at h

theorem member_none {T : Ty s} {A : Label} (h : A ∉ labels T) : member T A = none := by
  cases h1 : member T A with | none => rfl | some _ => exact absurd (member_labels h1) h

theorem fieldMember_none {T : Ty s} {a : Label} (h : a ∉ labels T) : fieldMember T a = none := by
  cases h1 : fieldMember T a with | none => rfl | some _ => exact absurd (fieldMember_labels h1) h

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
          simp only [CoPDotFix.member]; rw [hT, ih h1 hm]; rfl
  | right _ ih =>
      cases hr with | and _ h2 _ => simp only [CoPDotFix.member, ih h2 hm]; rfl

theorem Comp.fieldMember {R C : Ty s} (h : Comp R C) (hr : Record R) {a : Label} {F : Ty s}
    (hm : fieldMember C a = some F) : fieldMember R a = some F := by
  induction h with
  | refl => exact hm
  | left hc ih =>
      cases hr with
      | and h1 _ hd =>
          have hT := fieldMember_none (hd a (hc.labels_sub a (fieldMember_labels hm)))
          simp only [CoPDotFix.fieldMember]; rw [hT, ih h1 hm]; rfl
  | right _ ih =>
      cases hr with | and _ h2 _ => simp only [CoPDotFix.fieldMember, ih h2 hm]; rfl

theorem Record.no_res {Γ : Ctx s} {p : Path s} {C : Ty s} (h : Record C) :
    ∀ M, ¬ Res Γ p C M := by intro M r; cases h <;> cases r

theorem WrapTy.no_res {Γ : Ctx s} {p p' : Path s} {k : Wrap s} {S N : Ty s}
    (h : WrapTy Γ p k S N) : ∀ M, ¬ Res Γ p' N M := by intro M r; cases h <;> cases r

theorem Res.det {Γ : Ctx s} {p : Path s} {S M1 M2 : Ty s}
    (r1 : Res Γ p S M1) (r2 : Res Γ p S M2) : M1 = M2 := by
  cases r1 with
  | mu => cases r2; rfl
  | sel hs1 hn1 hm1 =>
      cases r2 with
      | sel hs2 hn2 hm2 =>
          cases AliasStar.det_node hs1 hs2 hn1 hn2
          rw [hn1] at hn2; cases hn2; rw [hm1] at hm2; cases hm2; rfl

theorem Res.congr_left {Γ : Ctx s} {p : Path s} {S1 S2 M2 : Ty s}
    (h : TyEq Γ S1 S2) (r : Res Γ p S2 M2) : ∃ M1, Res Γ p S1 M1 ∧ TyEq Γ M1 M2 := by
  cases r with
  | mu =>
      cases h with
      | mu hT => exact ⟨_, .mu, TyEq.substPath_both hT .refl⟩
  | sel hs hn hm =>
      cases h with
      | sel hy => exact ⟨_, .sel ((hy.reaches_node_iff hn).mpr hs) hn hm, TyEq.refl _⟩

theorem ResStar.conv_left {Γ : Ctx s} {p : Path s} {S1 S2 T : Ty s}
    (h : TyEq Γ S1 S2) (hrs : ResStar Γ p S2 T) : ResStar Γ p S1 T := by
  induction hrs generalizing S1 with
  | refl h2 => exact .refl (h.trans h2)
  | head r _ ih =>
      obtain ⟨M1, r1, hM⟩ := Res.congr_left h r
      exact .head r1 (ih hM)

theorem ResStar.normal {Γ : Ctx s} {p : Path s} {S C : Ty s}
    (h : ResStar Γ p S C) (hn : ∀ M, ¬ Res Γ p S M) : TyEq Γ S C := by
  cases h with
  | refl hty => exact hty
  | head r _ => exact (hn _ r).elim

theorem ResStar.inv {Γ : Ctx s} {p : Path s} {S C M : Ty s}
    (h : ResStar Γ p S C) (r : Res Γ p S M) : TyEq Γ S C ∨ ResStar Γ p M C := by
  cases h with
  | refl hty => exact .inl hty
  | head r' h' => cases Res.det r r'; exact .inr h'

theorem VTy.conv {Γ : Ctx s} {w : View s} {S T : Ty s}
    (h : VTy Γ w S) (hty : TyEq Γ S T) : VTy Γ w T := by
  cases h with
  | self hn hrs => exact .self hn (hrs.conv_left hty.symm)
  | comp hn hc hrs => exact .comp hn hc (hrs.conv_left hty.symm)
  | sngl ha hrs => exact .sngl ha (hrs.conv_left hty.symm)
  | wrap hv hw hrs => exact .wrap hv hw (hrs.conv_left hty.symm)
  | sealed hv hc hM hn hm ha hrs => exact .sealed hv hc hM hn hm ha (hrs.conv_left hty.symm)
  | both h1 h2 ha hrs => exact .both h1 h2 ha (hrs.conv_left hty.symm)
  | fldI hv ha hrs => exact .fldI hv ha (hrs.conv_left hty.symm)
  | top hrs => exact .top (hrs.conv_left hty.symm)

theorem VTy.back {Γ : Ctx s} {w : View s} {S T : Ty s} (h : VTy Γ w T)
    (r : Res Γ w.loc S T) : VTy Γ w S := by
  cases h with
  | self hn hrs => exact .self hn (.head r hrs)
  | comp hn hc hrs => exact .comp hn hc (.head r hrs)
  | sngl ha hrs => exact .sngl ha (.head r hrs)
  | wrap hv hw hrs => exact .wrap hv hw (.head r hrs)
  | sealed hv hc hM hn hm ha hrs => exact .sealed hv hc hM hn hm ha (.head r hrs)
  | both h1 h2 ha hrs => exact .both h1 h2 ha (.head r hrs)
  | fldI hv ha hrs => exact .fldI hv ha (.head r hrs)
  | top hrs => exact .top (.head r hrs)

theorem VTy.fwd {Γ : Ctx s} (wf : Γ.WF) {w : View s} {S M : Ty s} (h : VTy Γ w S)
    (r : Res Γ w.loc S M)
    (hns : ∀ r0 A c w', w = .wrap (.sealed r0 A c) w' →
      ∀ y, S = .sel y A → ¬ AliasEq Γ y r0) : VTy Γ w M := by
  cases h with
  | self hn hrs =>
      rcases ResStar.inv hrs r with hty | h'
      · rcases wf _ _ hn with ⟨T0, h0, _, _⟩ | ⟨_, _, h0⟩
        · subst h0
          cases hty with
          | mu hT => cases r; exact .comp hn .refl (.refl (TyEq.substPath_both hT .refl))
        · subst h0; cases hty; cases r
      · exact .self hn h'
  | comp hn hc hrs =>
      rcases ResStar.inv hrs r with hty | h'
      · rcases wf _ _ hn with ⟨_, h0, hr, _⟩ | ⟨_, _, h0⟩
        · cases h0
          obtain ⟨_, r', _⟩ := Res.congr_left hty.symm r
          exact absurd r' (Record.no_res (hc.record (hr.subst _)) _)
        · cases h0
      · exact .comp hn hc h'
  | sngl ha hrs =>
      rcases ResStar.inv hrs r with hty | h'
      · cases hty; cases r
      · exact .sngl ha h'
  | wrap hv hw hrs =>
      rcases ResStar.inv hrs r with hty | h'
      · obtain ⟨_, r', _⟩ := Res.congr_left hty.symm r
        exact absurd r' (hw.no_res _)
      · exact .wrap hv hw h'
  | sealed hv hc hM hn hm ha hrs =>
      rcases ResStar.inv hrs r with hty | h'
      · cases hty with
        | sel hy => exact absurd (.trans hy ha) (hns _ _ _ _ rfl _ rfl)
      · exact .sealed hv hc hM hn hm ha h'
  | both h1 h2 ha hrs =>
      rcases ResStar.inv hrs r with hty | h'
      · cases hty; cases r
      · exact .both h1 h2 ha h'
  | fldI hv ha hrs =>
      rcases ResStar.inv hrs r with hty | h'
      · cases hty; cases r
      · exact .fldI hv ha h'
  | top hrs =>
      rcases ResStar.inv hrs r with hty | h'
      · cases hty; cases r
      · exact .top h'

theorem VTy.no_bot {Γ : Ctx s} (wf : Γ.WF) {w : View s} : ¬ VTy Γ w .bot := by
  intro h; cases h with
  | self hn hrs =>
      have hty := ResStar.normal hrs (fun _ r => by cases r)
      cases hty; rcases wf _ _ hn with ⟨_, h, _, _⟩ | ⟨_, _, h⟩ <;> cases h
  | comp hn hc hrs =>
      have hty := ResStar.normal hrs (fun _ r => by cases r)
      cases hty
      rcases wf _ _ hn with ⟨_, h0, hr, _⟩ | ⟨_, _, h0⟩
      · cases h0; cases hc.record (hr.subst _)
      · cases h0
  | sngl _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | wrap _ hw hrs => cases ResStar.normal hrs (fun _ r => by cases r); cases hw
  | sealed _ _ _ _ _ _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | both _ _ _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | fldI _ _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | top hrs => cases ResStar.normal hrs (fun _ r => by cases r)

theorem VTy.proj {Γ : Ctx s} (wf : Γ.WF) {w : View s} {S U : Ty s} (h : VTy Γ w (.and S U))
    (hw : w.notPair) : VTy Γ w S ∧ VTy Γ w U := by
  cases h with
  | self hn hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r)
      rcases wf _ _ hn with ⟨_, h0, _, _⟩ | ⟨_, _, h0⟩ <;> cases h0
  | comp hn hc hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r) with
      | and h1 h2 =>
          exact ⟨.comp hn (hc.trans (.left .refl)) (.refl h1),
                 .comp hn (hc.trans (.right .refl)) (.refl h2)⟩
  | sngl _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | wrap _ hwt hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r)
      cases hwt with | pair => exact hw.elim
  | sealed _ _ _ _ _ _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | both _ _ _ _ => exact hw.elim
  | fldI _ _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | top hrs => cases ResStar.normal hrs (fun _ r => by cases r)

theorem VTy.canon_sngl {Γ : Ctx s} (wf : Γ.WF) {w : View s} {q : Path s}
    (h : VTy Γ w (.sngl q)) : ∃ p, w = .bare p ∧ AliasEq Γ p q := by
  cases h with
  | self hn hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r)
      rcases wf _ _ hn with ⟨_, h0, _, _⟩ | ⟨_, _, h0⟩ <;> cases h0
  | comp hn hc hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r)
      rcases wf _ _ hn with ⟨_, h0, hr, _⟩ | ⟨_, _, h0⟩
      · cases h0; cases hc.record (hr.subst _)
      · cases h0
  | sngl heq hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r) with
      | sngl hq => exact ⟨_, rfl, .trans heq hq.symm⟩
  | wrap _ hw hrs => cases ResStar.normal hrs (fun _ r => by cases r); cases hw
  | sealed _ _ _ _ _ _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | both _ _ _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | fldI _ _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | top hrs => cases ResStar.normal hrs (fun _ r => by cases r)

theorem VTy.canon_fld {Γ : Ctx s} (wf : Γ.WF) {w : View s} {a : Label} {T : Ty s}
    (h : VTy Γ w (.rcd (.trm a T))) :
    (∃ p T0 F, w = .bare p ∧ Γ.nodeTy p = some (.mu T0) ∧
      fieldMember (T0.substPath p) a = some F ∧ TyEq Γ F T) ∨
    (∃ c w' p0 S U, w = .wrap (.fld a c) w' ∧ VTy Γ w' (.rcd (.trm a S)) ∧
      CoTy Γ CoEnv.empty (some (.sel p0 a)) c S U ∧ AliasEq Γ p0 w'.loc ∧ TyEq Γ U T) ∨
    (∃ p w' T1, w = .fldI p a w' ∧ VTy Γ w' T1 ∧ AliasEq Γ w'.loc (.sel p a) ∧ TyEq Γ T1 T) := by
  cases h with
  | self hn hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r)
      rcases wf _ _ hn with ⟨_, h0, _, _⟩ | ⟨_, _, h0⟩ <;> cases h0
  | @comp p _ _ _ hn hc hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r) with
      | rcd hd =>
          cases hd with
          | trm hty =>
              rcases wf _ _ hn with ⟨_, h0, hr, _⟩ | ⟨_, _, h0⟩
              · cases h0
                have hf := hc.fieldMember (hr.subst (PathSubst.one p)) (a := a) (F := _)
                  (by simp only [fieldMember, ↓reduceIte]; rfl)
                exact .inl ⟨_, _, _, rfl, hn, hf, hty.symm⟩
              · cases h0
  | sngl _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | wrap hv hw hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r) with
      | rcd hd =>
          cases hd with
          | trm hty =>
              cases hw with
              | fld hc hap => exact .inr (.inl ⟨_, _, _, _, _, rfl, hv, hc, hap, hty.symm⟩)
  | sealed _ _ _ _ _ _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | both _ _ _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | fldI hv ha hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r) with
      | rcd hd =>
          cases hd with
          | trm hty => exact .inr (.inr ⟨_, _, _, rfl, hv, ha, hty.symm⟩)
  | top hrs => cases ResStar.normal hrs (fun _ r => by cases r)

theorem VTy.canon_all {Γ : Ctx s} (wf : Γ.WF) {w : View s} {S : Ty s} {T : Ty (s,x)}
    (h : VTy Γ w (.all S T)) :
    (∃ p S0 T0, w = .bare p ∧ Γ.nodeTy p = some (.all S0 T0) ∧
      TyEq Γ S S0 ∧ TyEq (Γ.cons .top false) T T0) ∨
    (∃ c d w' S1 T1 S2 T2, w = .wrap (.all c d) w' ∧ VTy Γ w' (.all S1 T1) ∧
      CoTy Γ CoEnv.empty none c S2 S1 ∧ CoTy (Γ.cons S2 false) CoEnv.empty.weaken none d T1 T2 ∧
      TyEq Γ S S2 ∧ TyEq (Γ.cons .top false) T T2) := by
  cases h with
  | self hn hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r) with
      | all hS hT => exact .inl ⟨_, _, _, rfl, hn, hS, hT⟩
  | comp hn hc hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r)
      rcases wf _ _ hn with ⟨_, h0, hr, _⟩ | ⟨_, _, h0⟩
      · cases h0; cases hc.record (hr.subst _)
      · cases h0
  | sngl _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | wrap hv hw hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r) with
      | all hS hT =>
          cases hw with
          | all hc hd => exact .inr ⟨_, _, _, _, _, _, _, rfl, hv, hc, hd, hS, hT⟩
  | sealed _ _ _ _ _ _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | both _ _ _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | fldI _ _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | top hrs => cases ResStar.normal hrs (fun _ r => by cases r)

theorem VTy.canon_typ {Γ : Ctx s} (wf : Γ.WF) {w : View s} {A : Label} {S T : Ty s}
    (h : VTy Γ w (.rcd (.typ A S T))) :
    (∃ p T0 U, w = .bare p ∧ Γ.nodeTy p = some (.mu T0) ∧ member T0 A = some U ∧
      TyEq Γ S (U.substPath p) ∧ TyEq Γ T (U.substPath p)) ∨
    (∃ c d w' S1 T1 S2 T2, w = .wrap (.typ A c d) w' ∧ VTy Γ w' (.rcd (.typ A S1 T1)) ∧
      CoTy Γ CoEnv.empty none c S2 S1 ∧ CoTy Γ CoEnv.empty none d T1 T2 ∧
      TyEq Γ S S2 ∧ TyEq Γ T T2) := by
  cases h with
  | self hn hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r)
      rcases wf _ _ hn with ⟨_, h0, _, _⟩ | ⟨_, _, h0⟩ <;> cases h0
  | @comp p _ _ _ hn hc hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r) with
      | rcd hd =>
          cases hd with
          | typ hS hT =>
              rcases wf _ _ hn with ⟨_, h0, hr, _⟩ | ⟨_, _, h0⟩
              · cases h0
                have hR := hr.subst (PathSubst.one p)
                have hC := hc.record hR
                cases hC
                have hm := hc.member hR (A := A) (U := _) (by simp only [member, ↓reduceIte]; rfl)
                rw [Ty.substPath, member_subst] at hm
                cases hm0 : member _ A with
                | none => rw [hm0] at hm; cases hm
                | some U => rw [hm0] at hm; cases hm; exact .inl ⟨_, _, U, rfl, hn, hm0, hS, hT⟩
              · cases h0
  | sngl _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | wrap hv hw hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r) with
      | rcd hd =>
          cases hd with
          | typ hS hT =>
              cases hw with
              | typ hc hd' => exact .inr ⟨_, _, _, _, _, _, _, rfl, hv, hc, hd', hS, hT⟩
  | sealed _ _ _ _ _ _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | both _ _ _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | fldI _ _ hrs => cases ResStar.normal hrs (fun _ r => by cases r) with | rcd hd => cases hd
  | top hrs => cases ResStar.normal hrs (fun _ r => by cases r)

theorem VTy.canon_or {Γ : Ctx s} (wf : Γ.WF) {w : View s} {S T : Ty s}
    (h : VTy Γ w (.or S T)) :
    (∃ c w' p0 S0 T1, w = .wrap (.inl c) w' ∧ VTy Γ w' S0 ∧
      CoTy Γ CoEnv.empty (some p0) c S0 T1 ∧ AliasEq Γ p0 w'.loc ∧ TyEq Γ T1 S) ∨
    (∃ c w' p0 S0 T2, w = .wrap (.inr c) w' ∧ VTy Γ w' S0 ∧
      CoTy Γ CoEnv.empty (some p0) c S0 T2 ∧ AliasEq Γ p0 w'.loc ∧ TyEq Γ T2 T) := by
  cases h with
  | self hn hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r)
      rcases wf _ _ hn with ⟨_, h0, _, _⟩ | ⟨_, _, h0⟩ <;> cases h0
  | comp hn hc hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r)
      rcases wf _ _ hn with ⟨_, h0, hr, _⟩ | ⟨_, _, h0⟩
      · cases h0; cases hc.record (hr.subst _)
      · cases h0
  | sngl _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | wrap hv hw hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r) with
      | or hS hT =>
          cases hw with
          | inl hc hap => exact .inl ⟨_, _, _, _, _, rfl, hv, hc, hap, hS.symm⟩
          | inr hc hap => exact .inr ⟨_, _, _, _, _, rfl, hv, hc, hap, hT.symm⟩
  | sealed _ _ _ _ _ _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | both _ _ _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | fldI _ _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | top hrs => cases ResStar.normal hrs (fun _ r => by cases r)

theorem VTy.canon_and_or {Γ : Ctx s} (wf : Γ.WF) {w : View s} {S1 S2 U : Ty s}
    (h : VTy Γ w (.and (.or S1 S2) U)) :
    (∃ c1 c2 w' p0 S0 T1 T2, w = .wrap (.pair c1 c2) w' ∧ VTy Γ w' S0 ∧
      CoTy Γ CoEnv.empty (some p0) c1 S0 T1 ∧ CoTy Γ CoEnv.empty (some p0) c2 S0 T2 ∧
      AliasEq Γ p0 w'.loc ∧ TyEq Γ T1 (.or S1 S2) ∧ TyEq Γ T2 U) ∨
    (∃ w1 w2 T1 T2, w = .both w1 w2 ∧ VTy Γ w1 T1 ∧ VTy Γ w2 T2 ∧
      AliasEq Γ w1.loc w2.loc ∧ TyEq Γ T1 (.or S1 S2) ∧ TyEq Γ T2 U) := by
  cases h with
  | self hn hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r)
      rcases wf _ _ hn with ⟨_, h0, _, _⟩ | ⟨_, _, h0⟩ <;> cases h0
  | comp hn hc hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r) with
      | and h1 _ =>
          rcases wf _ _ hn with ⟨_, h0, hr, _⟩ | ⟨_, _, h0⟩
          · cases h0
            cases hc.record (hr.subst _) with
            | and hr1 _ _ => cases h1; cases hr1
          · cases h0
  | sngl _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | wrap hv hw hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r) with
      | and h1 h2 =>
          cases hw with
          | pair hc1 hc2 hap => exact .inl ⟨_, _, _, _, _, _, _, rfl, hv, hc1, hc2, hap, h1.symm, h2.symm⟩
  | sealed _ _ _ _ _ _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | both hv1 hv2 ha hrs =>
      cases ResStar.normal hrs (fun _ r => by cases r) with
      | and h1 h2 => exact .inr ⟨_, _, _, _, rfl, hv1, hv2, ha, h1.symm, h2.symm⟩
  | fldI _ _ hrs => cases ResStar.normal hrs (fun _ r => by cases r)
  | top hrs => cases ResStar.normal hrs (fun _ r => by cases r)

/-! ### `EvTy`, `EvTy.preservation`, `EvTy.progress`, and total constructive `EvTy.eval` -/

def OracleOk (Γ : Ctx s) (O : StoreOracle s) : Prop :=
  (∀ r A, O.D_typ r A ↔ ∃ T0 U, Γ.nodeTy r = some (.mu T0) ∧ member T0 A = some U) ∧
  (∀ r a, O.D_fld r a ↔ ∃ T0 F, Γ.nodeTy r = some (.mu T0) ∧ fieldMember (T0.substPath r) a = some F)

inductive EvTy (Γ : Ctx s) : Ev s → Path s → Ty s → Prop where
  | ret : VTy Γ w T → AliasEq Γ w.loc p → EvTy Γ (.ret w) p T
  | app : EvTy Γ e p S → CoSeqTy Γ p c S T → EvTy Γ (.app e c) p T
  | proj : EvTy Γ e p (.rcd (.trm a T')) →
      AliasEq Γ (.sel p a) p' → TyEq Γ T' T → EvTy Γ (.proj e a) p' T
  | fldI : EvTy Γ e (.sel p a) T1 → AliasEq Γ p0 p →
      TyEq Γ (.rcd (.trm a T1)) T → EvTy Γ (.fldI p0 a e) p T
  | sngl : EvTy Γ e1 p (.sngl q) → EvTy Γ e2 q T → EvTy Γ (.sngl e1 e2) p T
  | selS : EvTy Γ e p (.sngl q) →
      AliasEq Γ (.sel p a) p' → TyEq Γ (.sngl (.sel q a)) T → EvTy Γ (.selS e a) p' T
  | both : EvTy Γ e1 p T1 → EvTy Γ e2 p T2 →
      TyEq Γ (.and T1 T2) T → EvTy Γ (.both e1 e2) p T
  | distL : EvTy Γ e1 p (.or S1 S2) → EvTy Γ e2 p U →
      TyEq Γ (.or (.and S1 U) (.and S2 U)) T → EvTy Γ (.distL e1 e2) p T
  | up : EvTy Γ e p (.sel y A) → EvTy Γ ev y (.rcd (.typ A S T')) →
      TyEq Γ T' T → EvTy Γ (.up e A ev) p T
  | down : EvTy Γ e p S → EvTy Γ ev y (.rcd (.typ A S' U)) →
      TyEq Γ S S' → TyEq Γ (.sel y A) T → EvTy Γ (.down e A ev) p T
  | box : EvTy Γ e p S0 → CoSeqTy Γ p c S0 S' →
      EvTy Γ ev y (.rcd (.typ A S' U)) → TyEq Γ (.sel y A) T →
      EvTy Γ (.box e A c ev) p T
  | conv : EvTy Γ e p0 S → EvTy Γ ev p (.sngl q) →
      (AliasEq Γ p q → TyEq Γ S T) → EvTy Γ (.conv e ev) p0 T

theorem EvTy.conv_ty {Γ : Ctx s} {e : Ev s} {p : Path s} {S T : Ty s}
    (h : EvTy Γ e p S) (hty : TyEq Γ S T) : EvTy Γ e p T := by
  induction h generalizing T with
  | ret hv ha => exact .ret (hv.conv hty) ha
  | app he hcs => exact .app he (hcs.conv_right hty)
  | proj he ha hT => exact .proj he ha (hT.trans hty)
  | fldI he ha hT => exact .fldI he ha (hT.trans hty)
  | sngl h1 _ _ ih2 => exact .sngl h1 (ih2 hty)
  | selS he ha hT => exact .selS he ha (hT.trans hty)
  | both h1 h2 hT => exact .both h1 h2 (hT.trans hty)
  | distL h1 h2 hT => exact .distL h1 h2 (hT.trans hty)
  | up h1 hev hT => exact .up h1 hev (hT.trans hty)
  | down h1 hev hS hT => exact .down h1 hev hS (hT.trans hty)
  | box h1 hcs hev hT => exact .box h1 hcs hev (hT.trans hty)
  | conv h1 hev hf => exact .conv h1 hev (fun h => (hf h).trans hty)

theorem EvTy.repath {Γ : Ctx s} {e : Ev s} {p1 p2 : Path s} {T : Ty s}
    (hp : AliasEq Γ p1 p2) (h : EvTy Γ e p1 T) : EvTy Γ e p2 T := by
  induction h generalizing p2 with
  | ret hv ha => exact .ret hv (ha.trans hp)
  | app _ hcs ih => exact .app (ih hp) (hcs.repath hp)
  | proj he ha hT => exact .proj he (ha.trans hp) hT
  | fldI _ ha hT ih => exact .fldI (ih (hp.sel _)) (ha.trans hp) hT
  | sngl _ h2 ih1 _ => exact .sngl (ih1 hp) h2
  | selS he ha hT => exact .selS he (ha.trans hp) hT
  | both _ _ hT ih1 ih2 => exact .both (ih1 hp) (ih2 hp) hT
  | distL _ _ hT ih1 ih2 => exact .distL (ih1 hp) (ih2 hp) hT
  | up _ hev hT ih _ => exact .up (ih hp) hev hT
  | down _ hev hS hT ih _ => exact .down (ih hp) hev hS hT
  | box _ hcs hev hT ih _ => exact .box (ih hp) (hcs.repath hp) hev hT
  | conv _ hev hf ih _ => exact .conv (ih hp) hev hf

theorem PathCoTy.toEv {Γ : Ctx s} (hvar : ∀ x, VTy Γ (.bare (.var x)) (Γ.lookup x))
    {P : PathCo s 0} {T : Ty s} : PathCoTy Γ CoEnv.empty P T → EvTy Γ P.toEv P.path T
  | .var => by simp only [PathCo.toEv, PathCo.path]; exact .ret (hvar _) .refl
  | .sel hP => by simp only [PathCo.toEv, PathCo.path]; exact .proj (hP.toEv hvar) .refl (TyEq.refl _)
  | .fldI hQ heq => by
      simp only [PathCo.toEv, PathCo.path]
      have ih := hQ.toEv hvar
      rw [heq] at ih
      exact .fldI ih .refl (TyEq.refl _)
  | .sngl hP hQ => by simp only [PathCo.toEv, PathCo.path]; exact .sngl (hP.toEv hvar) (hQ.toEv hvar)
  | .selS hP _ _ => by simp only [PathCo.toEv, PathCo.path]; exact .selS (hP.toEv hvar) .refl (TyEq.refl _)
  | .both hP hQ heq => by
      simp only [PathCo.toEv, PathCo.path]
      have ih2 := hQ.toEv hvar
      rw [← heq] at ih2
      exact .both (hP.toEv hvar) ih2 (TyEq.refl _)
  | .cast hP hc => by
      simp only [PathCo.toEv, PathCo.path]
      exact .app (hP.toEv hvar) (.single hc .refl (TyEq.refl _) (TyEq.refl _))

theorem EvTy.preservation {Γ : Ctx s} {O : StoreOracle s}
    (wf : Γ.WF) (hvar : ∀ x, VTy Γ (.bare (.var x)) (Γ.lookup x))
    {e e' : Ev s} {p : Path s} {T : Ty s}
    (ht : EvTy Γ e p T) (st : Step O e e') : EvTy Γ e' p T := by
  induction st generalizing p T with
  | appCtx _ ih =>
      cases ht with | app h1 hcs => exact .app (ih h1) hcs
  | projCtx _ ih =>
      cases ht with | proj h1 ha hT => exact .proj (ih h1) ha hT
  | fldICtx _ ih =>
      cases ht with | fldI h1 ha hT => exact .fldI (ih h1) ha hT
  | snglL _ ih =>
      cases ht with | sngl h1 h2 => exact .sngl (ih h1) h2
  | selSCtx _ ih =>
      cases ht with | selS h1 ha hT => exact .selS (ih h1) ha hT
  | bothL _ ih =>
      cases ht with | both h1 h2 hT => exact .both (ih h1) h2 hT
  | bothR _ ih =>
      cases ht with | both h1 h2 hT => exact .both h1 (ih h2) hT
  | upSubj _ ih =>
      cases ht with | up h1 hev hT => exact .up (ih h1) hev hT
  | upEv _ ih =>
      cases ht with | up h1 hev hT => exact .up h1 (ih hev) hT
  | downSubj _ ih =>
      cases ht with | down h1 hev hS hT => exact .down (ih h1) hev hS hT
  | downEv _ ih =>
      cases ht with | down h1 hev hS hT => exact .down h1 (ih hev) hS hT
  | boxSubj _ ih =>
      cases ht with | box h1 hcs hev hT => exact .box (ih h1) hcs hev hT
  | boxEv _ ih =>
      cases ht with | box h1 hcs hev hT => exact .box h1 hcs (ih hev) hT
  | convSubj _ ih =>
      cases ht with | conv h1 hev hf => exact .conv (ih h1) hev hf
  | convEv _ ih =>
      cases ht with | conv h1 hev hf => exact .conv h1 (ih hev) hf
  | distLCtx _ ih =>
      cases ht with | distL h1 h2 hT => exact .distL (ih h1) h2 hT
  | id =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc _ hS hT =>
              cases h1 with | ret hv ha => cases hc; exact .ret (hv.conv (hS.trans hT)) ha
  | top =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc _ _ hT =>
              cases h1 with | ret _ ha => cases hc; exact .ret (.top (.refl hT.symm)) ha
  | unfold =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc hap hS hT =>
              cases h1 with
              | ret hv ha =>
                  cases hc with
                  | @unfold _ _ _ _ _ T0 =>
                      have hv' := VTy.fwd wf (hv.conv hS) .mu (fun _ _ _ _ _ _ h => by cases h)
                      have hsub := TyEq.substPath_right T0 (ha.trans hap.symm)
                      exact .ret (hv'.conv (hsub.trans hT)) ha
  | unfoldFree =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc _ hS hT =>
              cases h1 with
              | ret hv ha =>
                  cases hc with
                  | @unfoldFree _ _ _ _ T0 =>
                      have hv' := VTy.fwd wf (hv.conv hS) .mu (fun _ _ _ _ _ _ h => by cases h)
                      rw [Ty.weaken_substPath] at hv'
                      exact .ret (hv'.conv hT) ha
  | fold =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc hap hS hT =>
              cases h1 with
              | ret hv ha =>
                  cases hc with
                  | @fold _ _ _ _ _ T0 =>
                      have hsub := TyEq.substPath_right T0 (hap.trans ha.symm)
                      have hv' := VTy.back (hv.conv (hS.trans hsub)) .mu
                      exact .ret (hv'.conv hT) ha
  | seq =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc hap hS hT =>
              cases hc with
              | seq hc1 hc2 =>
                  exact .app (.app h1 (.single hc1 hap hS (TyEq.refl _)))
                    (.single hc2 hap (TyEq.refl _) hT)
          | seq hcs1 hcs2 => exact .app (.app h1 hcs1) hcs2
  | andLPair =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc hap hS hT =>
              cases h1 with
              | ret hv ha =>
                  cases hc with
                  | andL hc1 =>
                      cases hv.conv hS with
                      | wrap hv0 hwt hrs =>
                          cases ResStar.normal hrs (fun _ r => by cases r) with
                          | and hL _ =>
                              cases hwt with
                              | pair hcL _ hap0 =>
                                  exact .app (.app (.ret hv0 ha) (.single hcL (hap0.trans ha) (TyEq.refl _) hL.symm))
                                    (.single hc1 hap (TyEq.refl _) hT)
  | andLBoth =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc hap hS hT =>
              cases h1 with
              | ret hv ha =>
                  cases hc with
                  | andL hc1 =>
                      cases hv.conv hS with
                      | both hv1 _ _ hrs =>
                          cases ResStar.normal hrs (fun _ r => by cases r) with
                          | and hL _ =>
                              exact .app (.ret hv1 ha) (.single hc1 hap hL.symm hT)
  | andLOther hnp =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc hap hS hT =>
              cases h1 with
              | ret hv ha =>
                  cases hc with
                  | andL hc1 =>
                      have ⟨hvL, _⟩ := VTy.proj wf (hv.conv hS) hnp
                      exact .app (.ret hvL ha) (.single hc1 hap (TyEq.refl _) hT)
  | andRPair =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc hap hS hT =>
              cases h1 with
              | ret hv ha =>
                  cases hc with
                  | andR hc2 =>
                      cases hv.conv hS with
                      | wrap hv0 hwt hrs =>
                          cases ResStar.normal hrs (fun _ r => by cases r) with
                          | and _ hR =>
                              cases hwt with
                              | pair _ hcR hap0 =>
                                  exact .app (.app (.ret hv0 ha) (.single hcR (hap0.trans ha) (TyEq.refl _) hR.symm))
                                    (.single hc2 hap (TyEq.refl _) hT)
  | andRBoth =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc hap hS hT =>
              cases h1 with
              | ret hv ha =>
                  cases hc with
                  | andR hc2 =>
                      cases hv.conv hS with
                      | both _ hv2 ha12 hrs =>
                          cases ResStar.normal hrs (fun _ r => by cases r) with
                          | and _ hR =>
                              exact .app (.ret hv2 (ha12.symm.trans ha)) (.single hc2 hap hR.symm hT)
  | andROther hnp =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc hap hS hT =>
              cases h1 with
              | ret hv ha =>
                  cases hc with
                  | andR hc2 =>
                      have ⟨_, hvR⟩ := VTy.proj wf (hv.conv hS) hnp
                      exact .app (.ret hvR ha) (.single hc2 hap (TyEq.refl _) hT)
  | pair =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc hap hS hT =>
              cases h1 with
              | ret hv ha =>
                  cases hc with
                  | pair hc1 hc2 =>
                      exact .ret (.wrap (hv.conv hS) (.pair hc1 hc2 (hap.trans ha.symm)) (.refl hT.symm)) ha
  | inl =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc hap hS hT =>
              cases h1 with
              | ret hv ha =>
                  cases hc with
                  | inl hc1 =>
                      exact .ret (.wrap (hv.conv hS) (.inl hc1 (hap.trans ha.symm)) (.refl hT.symm)) ha
  | inr =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc hap hS hT =>
              cases h1 with
              | ret hv ha =>
                  cases hc with
                  | inr hc1 =>
                      exact .ret (.wrap (hv.conv hS) (.inr hc1 (hap.trans ha.symm)) (.refl hT.symm)) ha
  | caseInl =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc hap hS hT =>
              cases h1 with
              | ret hv ha =>
                  cases hc with
                  | case hc1 _ =>
                      rcases VTy.canon_or wf (hv.conv hS) with
                        ⟨_, _, p0, _, _, h0, hv0, hc0, hap0, hL⟩ | ⟨_, _, _, _, _, h0, _, _, _, _⟩
                      · cases h0
                        exact .app (.app (.ret hv0 ha) (.single hc0 (hap0.trans ha) (TyEq.refl _) hL))
                          (.single hc1 hap (TyEq.refl _) hT)
                      · cases h0
  | caseInr =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc hap hS hT =>
              cases h1 with
              | ret hv ha =>
                  cases hc with
                  | case _ hc2 =>
                      rcases VTy.canon_or wf (hv.conv hS) with
                        ⟨_, _, _, _, _, h0, _, _, _, _⟩ | ⟨_, _, p0, _, _, h0, hv0, hc0, hap0, hR⟩
                      · cases h0
                      · cases h0
                        exact .app (.app (.ret hv0 ha) (.single hc0 (hap0.trans ha) (TyEq.refl _) hR))
                          (.single hc2 hap (TyEq.refl _) hT)
  | distLPair =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc _ hS hT =>
              cases h1 with
              | ret hv ha =>
                  cases hc with
                  | distL =>
                      rcases VTy.canon_and_or wf (hv.conv hS) with
                        ⟨_, _, _, p0, _, _, _, h0, hv0, hc1, hc2, hap0, hT1, hT2⟩ | ⟨_, _, _, _, h0, _, _, _, _, _⟩
                      · cases h0
                        exact .distL
                          (.app (.ret hv0 ha) (.single hc1 (hap0.trans ha) (TyEq.refl _) hT1))
                          (.app (.ret hv0 ha) (.single hc2 (hap0.trans ha) (TyEq.refl _) hT2)) hT
                      · cases h0
  | distLBoth =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc _ hS hT =>
              cases h1 with
              | ret hv ha =>
                  cases hc with
                  | distL =>
                      rcases VTy.canon_and_or wf (hv.conv hS) with
                        ⟨_, _, _, _, _, _, _, h0, _, _, _, _, _, _⟩ | ⟨_, _, _, _, h0, hv1, hv2, ha12, hT1, hT2⟩
                      · cases h0
                      · cases h0
                        exact .distL (.ret (hv1.conv hT1) ha) (.ret (hv2.conv hT2) (ha12.symm.trans ha)) hT
  | distLInl =>
      cases ht with
      | distL h1 h2 hT =>
          cases h1 with
          | ret hv ha =>
              rcases VTy.canon_or wf hv with
                ⟨_, _, p0, _, _, h0, hv0, hc0, hap0, hL⟩ | ⟨_, _, _, _, _, h0, _, _, _, _⟩
              · cases h0
                exact .app
                  (.both (.app (.ret hv0 ha) (.single hc0 (hap0.trans ha) (TyEq.refl _) hL)) h2 (TyEq.refl _))
                  (.single (.inl .id) .refl (TyEq.refl _) hT)
              · cases h0
  | distLInr =>
      cases ht with
      | distL h1 h2 hT =>
          cases h1 with
          | ret hv ha =>
              rcases VTy.canon_or wf hv with
                ⟨_, _, _, _, _, h0, _, _, _, _⟩ | ⟨_, _, p0, _, _, h0, hv0, hc0, hap0, hR⟩
              · cases h0
              · cases h0
                exact .app
                  (.both (.app (.ret hv0 ha) (.single hc0 (hap0.trans ha) (TyEq.refl _) hR)) h2 (TyEq.refl _))
                  (.single (.inr .id) .refl (TyEq.refl _) hT)
  | fld =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc hap hS hT =>
              cases h1 with
              | ret hv ha =>
                  cases hc with
                  | fld hc1 =>
                      exact .ret (.wrap (hv.conv hS) (.fld hc1 (hap.trans ha.symm)) (.refl hT.symm)) ha
  | typ =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc _ hS hT =>
              cases h1 with
              | ret hv ha =>
                  cases hc with
                  | typ hc1 hc2 =>
                      exact .ret (.wrap (hv.conv hS) (.typ hc1 hc2) (.refl hT.symm)) ha
  | all =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc _ hS hT =>
              cases h1 with
              | ret hv ha =>
                  cases hc with
                  | all hc1 hc2 =>
                      exact .ret (.wrap (hv.conv hS) (.all hc1 hc2) (.refl hT.symm)) ha
  | @mu w _ hok =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc _ hS hT =>
              cases h1 with
              | ret hv ha =>
                  cases hc with
                  | mu _ hbody =>
                      have hc' := (CoTy.psubst_one (p := w.loc) hok hbody).anySubject (some w.loc)
                      have hv' := VTy.fwd wf (hv.conv hS) .mu (fun _ _ _ _ _ _ h => by cases h)
                      exact .app (.app (.ret hv' ha) (.single hc' ha (TyEq.refl _) (TyEq.refl _)))
                        (.single .fold ha (TyEq.refl _) hT)
  | projFld =>
      cases ht with
      | proj h1 ha hT =>
          cases h1 with
          | ret hv haw =>
              rcases VTy.canon_fld wf hv with
                ⟨_, _, _, h0, _, _, _⟩ | ⟨_, _, p0, S1, U1, h0, hv0, hc, hap0, hU⟩ | ⟨_, _, _, h0, _, _, _⟩
              · cases h0
              · cases h0
                exact .app (.proj (.ret hv0 haw) ha (TyEq.refl _))
                  (.single hc (((hap0.trans haw).sel _).trans ha) (TyEq.refl _) (hU.trans hT))
              · cases h0
  | projFldI =>
      cases ht with
      | proj h1 ha hT =>
          cases h1 with
          | ret hv haw =>
              rcases VTy.canon_fld wf hv with
                ⟨_, _, _, h0, _, _, _⟩ | ⟨_, _, _, _, _, h0, _, _, _, _⟩ | ⟨_, _, _, h0, hv0, ha0, h1'⟩
              · cases h0
              · cases h0
              · cases h0
                exact .ret (hv0.conv (h1'.trans hT)) ((ha0.trans (haw.sel _)).trans ha)
  | @projObj r a _ =>
      cases ht with
      | proj h1 ha hT =>
          cases h1 with
          | ret hv haw =>
              rcases VTy.canon_fld wf hv with
                ⟨_, T0, F, h0, hn, hf, hF⟩ | ⟨_, _, _, _, _, h0, _, _, _, _⟩ | ⟨_, _, _, h0, _, _, _⟩
              · cases h0
                have hloc : AliasEq Γ (.sel r a) p := (haw.sel a).trans ha
                rcases wf _ _ hn with ⟨T0', hmu, _, hfld⟩ | ⟨_, _, h0⟩
                · cases hmu
                  rcases hfld _ _ hf with ⟨T1, rfl⟩ | ⟨S1, T1, rfl⟩ | ⟨q, rfl⟩
                  · have hn' : Γ.nodeTy (.sel r a) = some (.mu T1) := by
                      simp only [Ctx.nodeTy, hn, hf]
                    exact .ret (.self hn' (.refl (hF.trans hT).symm)) hloc
                  · have hn' : Γ.nodeTy (.sel r a) = some (.all S1 T1) := by
                      simp only [Ctx.nodeTy, hn, hf]
                    exact .ret (.self hn' (.refl (hF.trans hT).symm)) hloc
                  · exact .ret (.sngl (.step (.base hn hf)) (.refl (hF.trans hT).symm)) hloc
                · cases h0
              · cases h0
              · cases h0
  | fldIDone =>
      cases ht with
      | fldI h1 ha hT =>
          cases h1 with
          | ret hv haw =>
              exact .ret (.fldI hv (haw.trans (ha.symm.sel _)) (.refl hT.symm)) ha
  | snglDone =>
      cases ht with
      | sngl h1 h2 =>
          cases h1 with
          | ret hv ha =>
              obtain ⟨_, h0, hrq⟩ := VTy.canon_sngl wf hv
              cases h0
              exact h2.repath (hrq.symm.trans ha)
  | selSDone =>
      cases ht with
      | selS h1 ha hT =>
          cases h1 with
          | ret hv haw =>
              obtain ⟨_, h0, hrq⟩ := VTy.canon_sngl wf hv
              cases h0
              exact .ret (.sngl (hrq.sel _) (.refl hT.symm)) ((haw.sel _).trans ha)
  | bothDone =>
      cases ht with
      | both h1 h2 hT =>
          cases h1 with
          | ret hv1 ha1 =>
              cases h2 with
              | ret hv2 ha2 =>
                  exact .ret (.both hv1 hv2 (ha1.trans ha2.symm) (.refl hT.symm)) ha1
  | upStart =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc _ hS hT =>
              cases hc with
              | up hP => exact .up (h1.conv_ty hS) (hP.toEv hvar) hT
  | downStart =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc _ hS hT =>
              cases hc with
              | down hP => exact .down h1 (hP.toEv hvar) hS hT
  | boxStart =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc hap hS hT =>
              cases hc with
              | boxDown hP hc1 =>
                  exact .box h1 (.single hc1 hap hS (TyEq.refl _)) (hP.toEv hvar) hT
  | convSelStart =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc _ hS hT =>
              cases hc with
              | convSelF hP =>
                  exact .conv h1 (hP.toEv hvar) (fun hpq => hS.trans (.sel (hpq.ext _)) |>.trans hT)
              | convSelB hP =>
                  exact .conv h1 (hP.toEv hvar) (fun hpq => hS.trans (.sel (hpq.symm.ext _)) |>.trans hT)
  | convSnglStart =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc _ hS hT =>
              cases hc with
              | convSnglF hP =>
                  exact .conv h1 (hP.toEv hvar) (fun hpq => hS.trans (.sngl (hpq.ext _)) |>.trans hT)
              | convSnglB hP =>
                  exact .conv h1 (hP.toEv hvar) (fun hpq => hS.trans (.sngl (hpq.symm.ext _)) |>.trans hT)
  | upSeal _ =>
      cases ht with
      | up h1 hev hT =>
          cases h1 with
          | ret hv ha =>
              cases hev with
              | ret hevv _ =>
                  cases hv with
                  | wrap _ hw _ => cases hw
                  | sealed hv0 hcs hM hn hm _ _ =>
                      rcases VTy.canon_typ wf hevv with
                        ⟨_, T0', U', h0, hn', hm', _, hT'⟩ | ⟨_, _, _, _, _, _, _, h0, _, _, _, _, _⟩
                      · cases h0
                        rw [hn] at hn'; cases hn'; rw [hm] at hm'; cases hm'
                        exact .app (.ret hv0 ha) ((hcs.repath ha).conv_right ((hM.trans hT'.symm).trans hT))
                      · cases h0
  | upObj _ hns =>
      cases ht with
      | up h1 hev hT =>
          cases h1 with
          | ret hv ha =>
              cases hev with
              | ret hevv hay =>
                  rcases VTy.canon_typ wf hevv with
                    ⟨_, T0, U, h0, hn, hm, _, hT'⟩ | ⟨_, _, _, _, _, _, _, h0, _, _, _, _, _⟩
                  · cases h0
                    have hs : AliasStar Γ _ _ := (hay.reaches_node_iff hn).mp .refl
                    have hv' := VTy.fwd wf hv (.sel hs hn hm) (fun r0 A' c w' hw' y' hsel hEq => by
                      cases hsel; subst hw'
                      cases hv with
                      | wrap _ hw0 _ => cases hw0
                      | sealed _ _ _ hn0 _ _ _ =>
                          have hEq0 : AliasEq Γ _ r0 := hay.trans hEq
                          cases AliasEq.node_eq hEq0 hn hn0
                          exact hns ⟨rfl, rfl⟩)
                    exact .ret (hv'.conv (hT'.symm.trans hT)) ha
                  · cases h0
  | upTyp =>
      cases ht with
      | up h1 hev hT =>
          cases hev with
          | ret hevv hay =>
              rcases VTy.canon_typ wf hevv with
                ⟨_, _, _, h0, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, h0, hv0, _, hd, _, hT2⟩
              · cases h0
              · cases h0
                exact .app (.up h1 (.ret hv0 hay) (TyEq.refl _))
                  (.single (hd.anySubject (some p)) .refl (TyEq.refl _) (hT2.symm.trans hT))
  | downObj _ =>
      cases ht with
      | down h1 hev hS hT =>
          cases h1 with
          | ret hv ha =>
              cases hev with
              | ret hevv hay =>
                  rcases VTy.canon_typ wf hevv with
                    ⟨_, T0, U, h0, hn, hm, hS', _⟩ | ⟨_, _, _, _, _, _, _, h0, _, _, _, _, _⟩
                  · cases h0
                    have hs : AliasStar Γ _ _ := (hay.reaches_node_iff hn).mp .refl
                    have hv' := VTy.back (hv.conv (hS.trans hS')) (.sel hs hn hm)
                    exact .ret (hv'.conv hT) ha
                  · cases h0
  | downTyp =>
      cases ht with
      | down h1 hev hS hT =>
          cases hev with
          | ret hevv hay =>
              rcases VTy.canon_typ wf hevv with
                ⟨_, _, _, h0, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, h0, hv0, hc, _, hS2, _⟩
              · cases h0
              · cases h0
                exact .down (.app h1 (.single (hc.anySubject (some p)) .refl (hS.trans hS2) (TyEq.refl _)))
                  (.ret hv0 hay) (TyEq.refl _) hT
  | boxObj _ =>
      cases ht with
      | box h1 hcs hev hT =>
          cases h1 with
          | ret hv ha =>
              cases hev with
              | ret hevv hay =>
                  rcases VTy.canon_typ wf hevv with
                    ⟨_, T0, U, h0, hn, hm, hS', _⟩ | ⟨_, _, _, _, _, _, _, h0, _, _, _, _, _⟩
                  · cases h0
                    exact .ret (.sealed hv (hcs.repath ha.symm) hS' hn hm hay.symm (.refl hT.symm)) ha
                  · cases h0
  | boxTyp =>
      cases ht with
      | box h1 hcs hev hT =>
          cases hev with
          | ret hevv hay =>
              rcases VTy.canon_typ wf hevv with
                ⟨_, _, _, h0, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, h0, hv0, hc', _, hS2, _⟩
              · cases h0
              · cases h0
                exact .box h1 (.seq hcs (.single (hc'.anySubject (some p)) .refl hS2 (TyEq.refl _)))
                  (.ret hv0 hay) hT
  | convDone =>
      cases ht with
      | conv h1 hev hf =>
          cases h1 with
          | ret hv ha =>
              cases hev with
              | ret hevv hay =>
                  obtain ⟨_, h0, hrq⟩ := VTy.canon_sngl wf hevv
                  cases h0
                  exact .ret (hv.conv (hf (hay.symm.trans hrq))) ha
  | fix _ =>
      cases ht with
      | app h1 hcs =>
          cases hcs with
          | single hc hap hS hT =>
              exact .app h1 (.single (CoTy.unfoldFix hc) hap hS hT)

theorem EvTy.progress {Γ : Ctx s} {O : StoreOracle s}
    (wf : Γ.WF) (hok : OracleOk Γ O)
    {e : Ev s} {p : Path s} {T : Ty s} (ht : EvTy Γ e p T) :
    (∃ w, e = .ret w) ∨ ∃ e', Step O e e' := by
  induction ht with
  | ret => exact .inl ⟨_, rfl⟩
  | app _ hcs ih =>
      rcases ih with ⟨w, rfl⟩ | ⟨e', st⟩
      · cases hcs with
        | seq _ _ => exact .inr ⟨_, .seq⟩
        | single hc _ hS _ =>
            cases hc with
            | id => exact .inr ⟨_, .id⟩
            | top => exact .inr ⟨_, .top⟩
            | bot =>
                cases ‹EvTy Γ (.ret w) _ _› with
                | ret hv _ => exact absurd (hv.conv hS) (VTy.no_bot wf)
            | seq => exact .inr ⟨_, .seq⟩
            | unfold => exact .inr ⟨_, .unfold⟩
            | unfoldFree => exact .inr ⟨_, .unfoldFree⟩
            | fold => exact .inr ⟨_, .fold⟩
            | andL =>
                cases w with
                | wrap k w' =>
                    cases k with
                    | pair _ _ => exact .inr ⟨_, .andLPair⟩
                    | _ => exact .inr ⟨_, .andLOther trivial⟩
                | both _ _ => exact .inr ⟨_, .andLBoth⟩
                | _ => exact .inr ⟨_, .andLOther trivial⟩
            | andR =>
                cases w with
                | wrap k w' =>
                    cases k with
                    | pair _ _ => exact .inr ⟨_, .andRPair⟩
                    | _ => exact .inr ⟨_, .andROther trivial⟩
                | both _ _ => exact .inr ⟨_, .andRBoth⟩
                | _ => exact .inr ⟨_, .andROther trivial⟩
            | pair => exact .inr ⟨_, .pair⟩
            | inl => exact .inr ⟨_, .inl⟩
            | inr => exact .inr ⟨_, .inr⟩
            | case =>
                cases ‹EvTy Γ (.ret w) _ _› with
                | ret hv _ =>
                    rcases VTy.canon_or wf (hv.conv hS) with
                      ⟨_, _, _, _, _, rfl, _, _, _, _⟩ | ⟨_, _, _, _, _, rfl, _, _, _, _⟩
                    · exact .inr ⟨_, .caseInl⟩
                    · exact .inr ⟨_, .caseInr⟩
            | distL =>
                cases ‹EvTy Γ (.ret w) _ _› with
                | ret hv _ =>
                    rcases VTy.canon_and_or wf (hv.conv hS) with
                      ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, _, _⟩ | ⟨_, _, _, _, rfl, _, _, _, _, _⟩
                    · exact .inr ⟨_, .distLPair⟩
                    · exact .inr ⟨_, .distLBoth⟩
            | fld => exact .inr ⟨_, .fld⟩
            | typ => exact .inr ⟨_, .typ⟩
            | all => exact .inr ⟨_, .all⟩
            | mu hokm _ => exact .inr ⟨_, .mu hokm⟩
            | up => exact .inr ⟨_, .upStart⟩
            | down => exact .inr ⟨_, .downStart⟩
            | boxDown => exact .inr ⟨_, .boxStart⟩
            | convSelF | convSelB => exact .inr ⟨_, .convSelStart⟩
            | convSnglF | convSnglB => exact .inr ⟨_, .convSnglStart⟩
            | cvar _ => exact Fin.elim0 ‹Fin 0›
            | fix hs _ _ => exact .inr ⟨_, .fix (ProdSpine_mono (fun _ _ => rfl) _ hs)⟩
      · exact .inr ⟨_, .appCtx st⟩
  | proj h1 _ _ ih =>
      rcases ih with ⟨w, rfl⟩ | ⟨e', st⟩
      · cases h1 with
        | ret hv _ =>
            rcases VTy.canon_fld wf hv with
              ⟨r, T0, F, rfl, hn, hf, _⟩ | ⟨c, w', _, _, _, rfl, _, _, _, _⟩ | ⟨q, w', _, rfl, _, _, _⟩
            · exact .inr ⟨_, .projObj ((hok.2 r _).mpr ⟨T0, F, hn, hf⟩)⟩
            · exact .inr ⟨_, .projFld⟩
            · exact .inr ⟨_, .projFldI⟩
      · exact .inr ⟨_, .projCtx st⟩
  | fldI _ _ _ ih =>
      rcases ih with ⟨w, rfl⟩ | ⟨e', st⟩
      · exact .inr ⟨_, .fldIDone⟩
      · exact .inr ⟨_, .fldICtx st⟩
  | sngl h1 _ ih1 _ =>
      rcases ih1 with ⟨w, rfl⟩ | ⟨e', st⟩
      · cases h1 with
        | ret hv _ =>
            obtain ⟨r, rfl, _⟩ := VTy.canon_sngl wf hv
            exact .inr ⟨_, .snglDone⟩
      · exact .inr ⟨_, .snglL st⟩
  | selS h1 _ _ ih =>
      rcases ih with ⟨w, rfl⟩ | ⟨e', st⟩
      · cases h1 with
        | ret hv _ =>
            obtain ⟨r, rfl, _⟩ := VTy.canon_sngl wf hv
            exact .inr ⟨_, .selSDone⟩
      · exact .inr ⟨_, .selSCtx st⟩
  | both _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨w1, rfl⟩ | ⟨e1', st1⟩
      · rcases ih2 with ⟨w2, rfl⟩ | ⟨e2', st2⟩
        · exact .inr ⟨_, .bothDone⟩
        · exact .inr ⟨_, .bothR st2⟩
      · exact .inr ⟨_, .bothL st1⟩
  | distL h1 _ _ ih1 _ =>
      rcases ih1 with ⟨w1, rfl⟩ | ⟨e1', st1⟩
      · cases h1 with
        | ret hv _ =>
            rcases VTy.canon_or wf hv with
              ⟨_, _, _, _, _, rfl, _, _, _, _⟩ | ⟨_, _, _, _, _, rfl, _, _, _, _⟩
            · exact .inr ⟨_, .distLInl⟩
            · exact .inr ⟨_, .distLInr⟩
      · exact .inr ⟨_, .distLCtx st1⟩
  | @up _ _ _ A _ _ _ _ _ hev _ ih1 ih2 =>
      rcases ih1 with ⟨w, rfl⟩ | ⟨e', st⟩
      · rcases ih2 with ⟨wev, rfl⟩ | ⟨ev', stev⟩
        · cases hev with
          | ret hevv _ =>
              rcases VTy.canon_typ wf hevv with
                ⟨r, T0, U, rfl, hn, hm, _, _⟩ | ⟨c, d, w', _, _, _, _, rfl, _, _, _, _, _⟩
              · have hd : O.D_typ r A := (hok.1 r A).mpr ⟨T0, U, hn, hm⟩
                cases w with
                | wrap k w0 =>
                    cases k with
                    | sealed r' A' c' =>
                        by_cases h : r' = r ∧ A' = A
                        · obtain ⟨rfl, rfl⟩ := h; exact .inr ⟨_, .upSeal hd⟩
                        · exact .inr ⟨_, .upObj hd h⟩
                    | _ => exact .inr ⟨_, .upObj hd trivial⟩
                | _ => exact .inr ⟨_, .upObj hd trivial⟩
              · exact .inr ⟨_, .upTyp⟩
        · exact .inr ⟨_, .upEv stev⟩
      · exact .inr ⟨_, .upSubj st⟩
  | down _ hev _ _ ih1 ih2 =>
      rcases ih1 with ⟨w, rfl⟩ | ⟨e', st⟩
      · rcases ih2 with ⟨wev, rfl⟩ | ⟨ev', stev⟩
        · cases hev with
          | ret hevv _ =>
              rcases VTy.canon_typ wf hevv with
                ⟨r, T0, U, rfl, hn, hm, _, _⟩ | ⟨c, d, w', _, _, _, _, rfl, _, _, _, _, _⟩
              · exact .inr ⟨_, .downObj ((hok.1 r _).mpr ⟨T0, U, hn, hm⟩)⟩
              · exact .inr ⟨_, .downTyp⟩
        · exact .inr ⟨_, .downEv stev⟩
      · exact .inr ⟨_, .downSubj st⟩
  | box _ _ hev _ ih1 ih2 =>
      rcases ih1 with ⟨w, rfl⟩ | ⟨e', st⟩
      · rcases ih2 with ⟨wev, rfl⟩ | ⟨ev', stev⟩
        · cases hev with
          | ret hevv _ =>
              rcases VTy.canon_typ wf hevv with
                ⟨r, T0, U, rfl, hn, hm, _, _⟩ | ⟨c, d, w', _, _, _, _, rfl, _, _, _, _, _⟩
              · exact .inr ⟨_, .boxObj ((hok.1 r _).mpr ⟨T0, U, hn, hm⟩)⟩
              · exact .inr ⟨_, .boxTyp⟩
        · exact .inr ⟨_, .boxEv stev⟩
      · exact .inr ⟨_, .boxSubj st⟩
  | conv _ hev _ ih1 ih2 =>
      rcases ih1 with ⟨w, rfl⟩ | ⟨e', st⟩
      · rcases ih2 with ⟨wev, rfl⟩ | ⟨ev', stev⟩
        · cases hev with
          | ret hevv _ =>
              obtain ⟨r, rfl, _⟩ := VTy.canon_sngl wf hevv
              exact .inr ⟨_, .convDone⟩
        · exact .inr ⟨_, .convEv stev⟩
      · exact .inr ⟨_, .convSubj st⟩

inductive StepStar (O : StoreOracle s) : Ev s → Ev s → Prop where
  | refl : StepStar O e e
  | step : Step O e1 e2 → StepStar O e2 e3 → StepStar O e1 e3

theorem EvTy.eval {Γ : Ctx s} {O : StoreOracle s}
    (wf : Γ.WF) (hok : OracleOk Γ O) (hvar : ∀ x, VTy Γ (.bare (.var x)) (Γ.lookup x))
    {e : Ev s} {p : Path s} {T : Ty s} (ht : EvTy Γ e p T) :
    ∃ w, StepStar O e (.ret w) ∧ VTy Γ w T ∧ AliasEq Γ w.loc p := by
  induction e using (Step.wf O).induction with
  | h e ih =>
      rcases EvTy.progress wf hok ht with ⟨w, rfl⟩ | ⟨e', st⟩
      · cases ht with | ret hv ha => exact ⟨w, .refl, hv, ha⟩
      · obtain ⟨w, hst, hv, ha⟩ := ih e' st (EvTy.preservation wf hvar ht st)
        exact ⟨w, .step st hst, hv, ha⟩

/-! ## 5. Canonical Oracle, Path Liveness (`Live`), and `TyEq.toCo` -/

def Ctx.oracle (Γ : Ctx s) : StoreOracle s where
  D_typ r A := ∃ T0 U, Γ.nodeTy r = some (.mu T0) ∧ member T0 A = some U
  D_fld r a := ∃ T0 F, Γ.nodeTy r = some (.mu T0) ∧ fieldMember (T0.substPath r) a = some F

theorem Ctx.oracleOk (Γ : Ctx s) : OracleOk Γ Γ.oracle :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

def FieldOk (Γ : Ctx s) (p : Path s) (a : Label) : Prop :=
  (∀ r T0, AliasStar Γ p r → Γ.nodeTy r = some (.mu T0) →
    ∃ F, fieldMember (T0.substPath r) a = some F) ∧
  (∀ r S T, AliasStar Γ p r → Γ.nodeTy r = some (.all S T) → False)

theorem FieldOk.of_aliasEq {Γ : Ctx s} {p1 p2 : Path s} {a : Label}
    (heq : AliasEq Γ p1 p2) (h : FieldOk Γ p1 a) : FieldOk Γ p2 a :=
  ⟨fun r T0 hs hn => h.1 r T0 ((heq.reaches_node_iff hn).mpr hs) hn,
   fun r S T hs hn => h.2 r S T ((heq.reaches_node_iff hn).mpr hs) hn⟩

theorem AliasStar.weaken {Γ : Ctx s} {S : Ty s} {b : Bool} {p q : Path s}
    (h : AliasStar Γ p q) : AliasStar (Γ.cons S b) p.weaken q.weaken := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step hs.weaken ih

def _root_.Paths.FCdot.Path.rootOk (ok : BVar s .var → Bool) : Path s → Bool
  | .var x => ok x
  | .sel p _ => p.rootOk ok

theorem Path.rootOk_weaken (p : Path s) : (p.weaken (k := .var)).rootOk blockHere = true := by
  induction p with
  | var _ => rfl
  | sel _ _ ih => exact ih

theorem Path.of_rootOk_blockHere : ∀ {s : Sig} (p : Path (s,x)),
    p.rootOk blockHere = true → ∃ p0 : Path s, p = p0.weaken
  | _, .var .here, h => by cases h
  | _, .var (.there y), _ => ⟨.var y, rfl⟩
  | _, .sel p a, h => by
      obtain ⟨p0, hp0⟩ := Path.of_rootOk_blockHere p h
      exact ⟨.sel p0 a, by rw [hp0]; rfl⟩

theorem Path.weaken_subst_one (p : Path s) (q : Path s) :
    (p.weaken (k := .var)).subst (PathSubst.one q) = p := by
  rw [Path.weaken, ← Path.subst_ofRename, Path.subst_subst,
    PDot.Source.PathSubst.ofRename_succ_comp_one, Path.subst_ofRename, Path.rename_id]

theorem Path.weaken_inj : ∀ {s : Sig} {p1 p2 : Path s},
    (p1.weaken (k := .var)) = (p2.weaken (k := .var)) → p1 = p2
  | _, .var _, .var _, h => by cases h; rfl
  | _, .sel p1 a1, .sel p2 a2, h => by
      simp only [Path.weaken, Path.rename, Path.sel.injEq] at h
      exact congrArg (fun p => Path.sel p a1) (Path.weaken_inj h.1) ▸ h.2 ▸ rfl

theorem Ctx.nodeTy_cons_top_inv_any {Γ : Ctx s} {p : Path (s,x)} {U : Ty (s,x)}
    (hn : (Γ.cons .top false).nodeTy p = some U) :
    ∃ p0 : Path s, p = p0.weaken ∧ ∃ U0 : Ty s, Γ.nodeTy p0 = some U0 ∧ U = U0.weaken := by
  induction p generalizing U with
  | var x =>
      cases x with
      | here => cases hn
      | there y =>
          cases hly : Γ.lookup y with
          | mu T0' =>
              simp only [Ctx.nodeTy, Ctx.cons, hly, Ty.weaken, Ty.rename] at hn
              cases hn
              exact ⟨.var y, rfl, .mu T0', by simp [Ctx.nodeTy, hly], rfl⟩
          | all S0' T0' =>
              simp only [Ctx.nodeTy, Ctx.cons, hly, Ty.weaken, Ty.rename] at hn
              cases hn
              exact ⟨.var y, rfl, .all S0' T0', by simp [Ctx.nodeTy, hly], rfl⟩
          | _ => simp [Ctx.nodeTy, Ctx.cons, hly, Ty.weaken, Ty.rename] at hn
  | sel p1 a ih =>
      simp only [Ctx.nodeTy] at hn
      cases hn1 : (Γ.cons .top false).nodeTy p1 with
      | none => rw [hn1] at hn; cases hn
      | some U1 =>
          rw [hn1] at hn
          cases U1 with
          | mu T1 =>
              obtain ⟨p0, hp1, U1', hn0, hU1⟩ := ih hn1
              subst hp1
              cases U1' with
              | mu T1' =>
                  simp only [Ty.weaken, Ty.rename, Ty.mu.injEq] at hU1
                  subst hU1; dsimp only at hn
                  have hsub : (T1'.rename Rename.succ.lift).substPath p0.weaken = (T1'.substPath p0).weaken :=
                    (Ty.substPath_rename T1' p0 Rename.succ).symm
                  rw [hsub, Ty.weaken, ← Ty.subst_ofRename, fieldMember_subst] at hn
                  cases hf : fieldMember (T1'.substPath p0) a with
                  | none => rw [hf] at hn; cases hn
                  | some F =>
                      rw [hf] at hn
                      cases F with
                      | mu T2 =>
                          simp only [Option.map, Ty.subst_ofRename, Ty.rename] at hn
                          cases hn
                          exact ⟨.sel p0 a, rfl, .mu T2, by simp [Ctx.nodeTy, hn0, hf], rfl⟩
                      | all S2 T2 =>
                          simp only [Option.map, Ty.subst_ofRename, Ty.rename] at hn
                          cases hn
                          exact ⟨.sel p0 a, rfl, .all S2 T2, by simp [Ctx.nodeTy, hn0, hf], rfl⟩
                      | _ => simp [Ty.subst_ofRename, Ty.rename] at hn
              | _ => simp [Ty.weaken, Ty.rename] at hU1
          | _ => cases hn

theorem AliasStep.cons_top_inv {Γ : Ctx s} {p1 p2 : Path (s,x)}
    (h : AliasStep (Γ.cons .top false) p1 p2) :
    ∃ q1 q2 : Path s, p1 = q1.weaken ∧ p2 = q2.weaken ∧ AliasStep Γ q1 q2 := by
  induction h with
  | @base p1 T1 a q hn hf =>
      obtain ⟨p0, rfl, T0, hn0, rfl⟩ := Ctx.nodeTy_cons_top_inv hn
      have hsub : (T0.rename Rename.succ.lift).substPath p0.weaken = (T0.substPath p0).weaken :=
        (Ty.substPath_rename T0 p0 Rename.succ).symm
      rw [hsub, Ty.weaken, ← Ty.subst_ofRename, fieldMember_subst] at hf
      cases hf0 : fieldMember (T0.substPath p0) a with
      | none => rw [hf0] at hf; cases hf
      | some F =>
          rw [hf0] at hf
          cases F with
          | sngl q0 =>
              simp only [Option.map, Ty.subst_ofRename, Ty.rename] at hf
              cases hf
              exact ⟨.sel p0 a, q0, rfl, rfl, .base hn0 hf0⟩
          | _ => simp [Ty.subst_ofRename, Ty.rename] at hf
  | sel _ ih =>
      obtain ⟨q1, q2, rfl, rfl, hs⟩ := ih
      exact ⟨.sel q1 _, .sel q2 _, rfl, rfl, .sel hs⟩

theorem AliasStar.cons_top_inv {Γ : Ctx s} {p1 p2 : Path (s,x)}
    (h : AliasStar (Γ.cons .top false) p1 p2) :
    ∀ {q1 : Path s}, p1 = q1.weaken → ∃ q2 : Path s, p2 = q2.weaken ∧ AliasStar Γ q1 q2 := by
  induction h with
  | refl => intro q1 heq; exact ⟨q1, heq, .refl⟩
  | step hs _ ih =>
      intro q1 heq
      obtain ⟨r1, r2, hr1, hr2, hs0⟩ := AliasStep.cons_top_inv hs
      rw [heq] at hr1
      cases Path.weaken_inj hr1
      obtain ⟨q2, hq2, hst⟩ := ih hr2
      exact ⟨q2, hq2, .step hs0 hst⟩

theorem FieldOk.of_weaken {Γ : Ctx s} {p : Path s} {a : Label}
    (h : FieldOk (Γ.cons .top false) p.weaken a) : FieldOk Γ p a := by
  constructor
  · intro r T0 hs hn
    have hsw : AliasStar (Γ.cons .top false) p.weaken r.weaken := hs.weaken
    have hnw : (Γ.cons .top false).nodeTy r.weaken = some (.mu (T0.rename Rename.succ.lift)) := by
      rw [Ctx.nodeTy_weaken, hn]; rfl
    obtain ⟨F', hf'⟩ := h.1 r.weaken _ hsw hnw
    have hsub : (T0.rename (Rename.succ (k := .var)).lift).substPath (r.weaken (k := .var)) = (T0.substPath r).weaken :=
      (Ty.substPath_rename T0 r Rename.succ).symm
    rw [hsub, Ty.weaken, ← Ty.subst_ofRename, fieldMember_subst] at hf'
    cases hf0 : fieldMember (T0.substPath r) a with
    | none => rw [hf0] at hf'; cases hf'
    | some F => exact ⟨F, rfl⟩
  · intro r S T hs hn
    have hsw : AliasStar (Γ.cons .top false) p.weaken r.weaken := hs.weaken
    have hnw : (Γ.cons .top false).nodeTy r.weaken = some (.all S.weaken (T.rename Rename.succ.lift)) := by
      rw [Ctx.nodeTy_weaken, hn]; rfl
    exact h.2 r.weaken _ _ hsw hnw

theorem FieldOk.weaken {Γ : Ctx s} {p : Path s} {a : Label}
    (h : FieldOk Γ p a) : FieldOk (Γ.cons .top false) p.weaken a := by
  constructor
  · intro r T0 hs hn
    obtain ⟨r0, rfl, hst⟩ := AliasStar.cons_top_inv hs rfl
    obtain ⟨r1, hr1, T0', hn0, rfl⟩ := Ctx.nodeTy_cons_top_inv hn
    cases Path.weaken_inj hr1
    obtain ⟨F, hf⟩ := h.1 r0 T0' hst hn0
    have hsub : (T0'.rename (Rename.succ (k := .var)).lift).substPath (r0.weaken (k := .var)) = (T0'.substPath r0).weaken :=
      (Ty.substPath_rename T0' r0 Rename.succ).symm
    refine ⟨F.weaken, ?_⟩
    rw [hsub, Ty.weaken, ← Ty.subst_ofRename, fieldMember_subst, hf]
    simp only [Option.map, Ty.subst_ofRename, Ty.weaken]
  · intro r S T hs hn
    obtain ⟨r0, rfl, hst⟩ := AliasStar.cons_top_inv hs rfl
    obtain ⟨r1, hr1, U0, hn0, hU⟩ := Ctx.nodeTy_cons_top_inv_any hn
    cases Path.weaken_inj hr1
    cases U0 with
    | all S0 T0 => exact h.2 r0 S0 T0 hst hn0
    | _ => simp [Ty.weaken, Ty.rename] at hU

theorem FieldOk.of_here_root {Γ : Ctx s} {p : Path (s,x)} (hp : p.rootOk blockHere = false) (a : Label) :
    FieldOk (Γ.cons .top false) p a := by
  have hno_step : ∀ q, ¬ AliasStep (Γ.cons .top false) p q := by
    intro q hs
    obtain ⟨q1, _, h1, _, _⟩ := AliasStep.cons_top_inv hs
    rw [h1, Path.rootOk_weaken] at hp; cases hp
  have hno_node : ∀ U, (Γ.cons .top false).nodeTy p ≠ some U := by
    intro U hn
    obtain ⟨q1, h1, _, _, _⟩ := Ctx.nodeTy_cons_top_inv_any hn
    rw [h1, Path.rootOk_weaken] at hp; cases hp
  constructor
  · intro r T0 hs hn
    cases hs with
    | refl => exact (hno_node _ hn).elim
    | step hst _ => exact (hno_step _ hst).elim
  · intro r S T hs hn
    cases hs with
    | refl => exact (hno_node _ hn).elim
    | step hst _ => exact (hno_step _ hst).elim

inductive Live (Γ : Ctx s) : Path s → Prop where
  | var : Live Γ (.var x)
  | sel : Live Γ p → FieldOk Γ p a → Live Γ (.sel p a)

theorem Live.steps {Γ : Ctx s} (wf : Γ.WF) (hvar : ∀ x, ∃ U, Γ.nodeTy (.var x) = some U)
    {p : Path s} (h : Live Γ p) :
    (∃ U, Γ.nodeTy p = some U) ∨ (∃ p', AliasStep Γ p p') := by
  induction h with
  | var => exact .inl (hvar _)
  | @sel p a _ hfld ih =>
      rcases ih with ⟨U, hn⟩ | ⟨p', hs⟩
      · rcases wf _ _ hn with ⟨T0, rfl, _, hflds⟩ | ⟨S, T, rfl⟩
        · obtain ⟨F, hf⟩ := hfld.1 p T0 .refl hn
          rcases hflds a F hf with ⟨T1, rfl⟩ | ⟨S1, T1, rfl⟩ | ⟨q, rfl⟩
          · exact .inl ⟨.mu T1, by simp only [Ctx.nodeTy, hn, hf]⟩
          · exact .inl ⟨.all S1 T1, by simp only [Ctx.nodeTy, hn, hf]⟩
          · exact .inr ⟨q, .base hn hf⟩
        · exact (hfld.2 p S T .refl hn).elim
      · exact .inr ⟨.sel p' a, .sel hs⟩

theorem Live.step_of_targets {Γ : Ctx s}
    (ht : ∀ r T0 a q, Γ.nodeTy r = some (.mu T0) → fieldMember (T0.substPath r) a = some (.sngl q) → Live Γ q)
    {p p' : Path s} (hs : AliasStep Γ p p') (hl : Live Γ p) : Live Γ p' := by
  induction hs with
  | base hn hf => exact ht _ _ _ _ hn hf
  | sel hs ih =>
      cases hl with
      | sel hp hfld =>
          refine .sel (ih hp) ⟨fun r T0 hst hn => hfld.1 r T0 (.step hs hst) hn,
            fun r S T hst hn => hfld.2 r S T (.step hs hst) hn⟩

theorem Live.steps_live {Γ : Ctx s}
    (ht : ∀ r T0 a q, Γ.nodeTy r = some (.mu T0) → fieldMember (T0.substPath r) a = some (.sngl q) → Live Γ q)
    {p p' : Path s} (hs : AliasStar Γ p p') (hl : Live Γ p) : Live Γ p' := by
  induction hs with
  | refl => exact hl
  | step h _ ih => exact ih (Live.step_of_targets ht h hl)

/-! ### `AllFldILive` and `PathCoTy.live` -/

mutual

def AllFldILiveCo : {s : Sig} → {n : Nat} → Ctx s → Co s n → Prop
  | _, _, _, .id | _, _, _, .top | _, _, _, .bot | _, _, _, .unfold | _, _, _, .unfoldFree
  | _, _, _, .fold | _, _, _, .distL | _, _, _, .all _ _ | _, _, _, .cvar _ => True
  | _, _, Γ, .seq c d | _, _, Γ, .pair c d | _, _, Γ, .case c d | _, _, Γ, .typ _ c d =>
      AllFldILiveCo Γ c ∧ AllFldILiveCo Γ d
  | _, _, Γ, .andL c | _, _, Γ, .andR c | _, _, Γ, .inl c | _, _, Γ, .inr c
  | _, _, Γ, .fld _ c | _, _, Γ, .fix c =>
      AllFldILiveCo Γ c
  | _, _, Γ, .mu c => AllFldILiveCo (Γ.cons .top false) c
  | _, _, Γ, .up P _ | _, _, Γ, .down P _ | _, _, Γ, .convSel _ P _ _ _
  | _, _, Γ, .convSngl _ P _ _ => AllFldILivePath Γ P
  | _, _, Γ, .boxDown P _ c => AllFldILivePath Γ P ∧ AllFldILiveCo Γ c

def AllFldILivePath : {s : Sig} → {n : Nat} → Ctx s → PathCo s n → Prop
  | _, _, _, .var _ => True
  | _, _, Γ, .sel P _ | _, _, Γ, .selS P _ _ => AllFldILivePath Γ P
  | _, _, Γ, .fldI p a Q => FieldOk Γ p a ∧ Q.path = .sel p a ∧ AllFldILivePath Γ Q
  | _, _, Γ, .sngl P Q | _, _, Γ, .both P Q => AllFldILivePath Γ P ∧ AllFldILivePath Γ Q
  | _, _, Γ, .cast P c => AllFldILivePath Γ P ∧ AllFldILiveCo Γ c

end

mutual

def AllFldILiveWrap (Γ : Ctx s) : Wrap s → Prop
  | .fld _ c | .inl c | .inr c | .sealed _ _ c => AllFldILiveCo Γ c
  | .typ _ c d | .pair c d => AllFldILiveCo Γ c ∧ AllFldILiveCo Γ d
  | .all _ _ => True

def AllFldILiveView (Γ : Ctx s) : View s → Prop
  | .bare _ => True
  | .wrap k w => AllFldILiveWrap Γ k ∧ AllFldILiveView Γ w
  | .both w1 w2 => AllFldILiveView Γ w1 ∧ AllFldILiveView Γ w2
  | .fldI p a w => FieldOk Γ p a ∧ AllFldILiveView Γ w

end

def AllFldILiveEv (Γ : Ctx s) : Ev s → Prop
  | .ret w => AllFldILiveView Γ w
  | .app e c => AllFldILiveEv Γ e ∧ AllFldILiveCo Γ c
  | .proj e _ | .selS e _ => AllFldILiveEv Γ e
  | .fldI p a e => FieldOk Γ p a ∧ AllFldILiveEv Γ e
  | .sngl e1 e2 | .both e1 e2 | .distL e1 e2 | .up e1 _ e2 | .down e1 _ e2 | .conv e1 e2 =>
      AllFldILiveEv Γ e1 ∧ AllFldILiveEv Γ e2
  | .box e _ c ev => AllFldILiveEv Γ e ∧ AllFldILiveCo Γ c ∧ AllFldILiveEv Γ ev

theorem AllFldILiveEv_toEv {Γ : Ctx s} : ∀ (P : PathCo s 0), AllFldILivePath Γ P → AllFldILiveEv Γ P.toEv
  | .var _, _ => by simp only [PathCo.toEv, AllFldILiveEv, AllFldILiveView]
  | .sel P _, h | .selS P _ _, h => by
      simp only [PathCo.toEv, AllFldILiveEv]; exact AllFldILiveEv_toEv P h
  | .fldI _ _ Q, h => by
      simp only [PathCo.toEv, AllFldILiveEv]; exact ⟨h.1, AllFldILiveEv_toEv Q h.2.2⟩
  | .sngl P Q, h | .both P Q, h => by
      simp only [PathCo.toEv, AllFldILiveEv]
      exact ⟨AllFldILiveEv_toEv P h.1, AllFldILiveEv_toEv Q h.2⟩
  | .cast P _, h => by
      simp only [PathCo.toEv, AllFldILiveEv]; exact ⟨AllFldILiveEv_toEv P h.1, h.2⟩

theorem PathCo.path_rootOk_of_allFldI {Γ : Ctx s} {ok : BVar s .var → Bool} :
    ∀ {n} (P : PathCo s n), P.okRoots ok = true → AllFldILivePath Γ P → P.path.rootOk ok = true
  | _, .var _, h, _ => h
  | _, .sel P _, h, ha => PathCo.path_rootOk_of_allFldI P h ha
  | _, .selS P _ _, h, ha => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at h
      exact PathCo.path_rootOk_of_allFldI P h.1 ha
  | _, .fldI p a Q, h, ha => by
      have hQ := PathCo.path_rootOk_of_allFldI Q h ha.2.2
      rw [ha.2.1] at hQ; exact hQ
  | _, .sngl P _, h, ha | _, .both P _, h, ha | _, .cast P _, h, ha => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at h
      exact PathCo.path_rootOk_of_allFldI P h.1 ha.1

mutual

theorem AllFldILiveCo_crename {Γ : Ctx s} : ∀ {n1 n2} (c : Co s n1) (f : Fin n1 → Fin n2),
    AllFldILiveCo Γ c → AllFldILiveCo Γ (c.crename f)
  | _, _, .id, _, _ | _, _, .top, _, _ | _, _, .bot, _, _ | _, _, .unfold, _, _
  | _, _, .unfoldFree, _, _ | _, _, .fold, _, _ | _, _, .distL, _, _
  | _, _, .all _ _, _, _ | _, _, .cvar _, _, _ => trivial
  | _, _, .seq c d, f, h | _, _, .pair c d, f, h | _, _, .case c d, f, h | _, _, .typ _ c d, f, h =>
      ⟨AllFldILiveCo_crename c f h.1, AllFldILiveCo_crename d f h.2⟩
  | _, _, .andL c, f, h | _, _, .andR c, f, h | _, _, .inl c, f, h | _, _, .inr c, f, h
  | _, _, .fld _ c, f, h => AllFldILiveCo_crename c f h
  | _, _, .fix c, f, h => AllFldILiveCo_crename c (liftFin f) h
  | _, _, .mu c, f, h => AllFldILiveCo_crename c f h
  | _, _, .up P _, f, h | _, _, .down P _, f, h | _, _, .convSel _ P _ _ _, f, h
  | _, _, .convSngl _ P _ _, f, h => AllFldILivePath_crename P f h
  | _, _, .boxDown P _ c, f, h => ⟨AllFldILivePath_crename P f h.1, AllFldILiveCo_crename c f h.2⟩

theorem AllFldILivePath_crename {Γ : Ctx s} : ∀ {n1 n2} (P : PathCo s n1) (f : Fin n1 → Fin n2),
    AllFldILivePath Γ P → AllFldILivePath Γ (P.crename f)
  | _, _, .var _, _, _ => trivial
  | _, _, .sel P _, f, h | _, _, .selS P _ _, f, h => AllFldILivePath_crename P f h
  | _, _, .fldI _ _ Q, f, h => ⟨h.1, by rw [PathCo.path_crename, h.2.1], AllFldILivePath_crename Q f h.2.2⟩
  | _, _, .sngl P Q, f, h | _, _, .both P Q, f, h =>
      ⟨AllFldILivePath_crename P f h.1, AllFldILivePath_crename Q f h.2⟩
  | _, _, .cast P c, f, h => ⟨AllFldILivePath_crename P f h.1, AllFldILiveCo_crename c f h.2⟩

end

theorem Path.rootOk_rename_lift_false : ∀ {s1 s2 : Sig} (ρ : Rename s1 s2) (p : Path (s1,x)),
    p.rootOk blockHere = false → (p.rename ρ.lift).rootOk blockHere = false
  | _, _, _, .var .here, _ => rfl
  | _, _, _, .var (.there _), h => by cases h
  | _, _, ρ, .sel p _, h => Path.rootOk_rename_lift_false ρ p h

theorem Path.rootOk_subst_lift_false : ∀ {s1 s2 : Sig} (σ : PathSubst s1 s2) (p : Path (s1,x)),
    p.rootOk blockHere = false → (p.subst σ.lift).rootOk blockHere = false
  | _, _, _, .var .here, _ => rfl
  | _, _, _, .var (.there _), h => by cases h
  | _, _, σ, .sel p _, h => Path.rootOk_subst_lift_false σ p h

theorem FieldOk.rename_lift {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (h : ∀ p a, FieldOk Γ1 p a → FieldOk Γ2 (p.rename ρ) a)
    (p : Path (s1,x)) (a : Label) (hf : FieldOk (Γ1.cons .top false) p a) :
    FieldOk (Γ2.cons .top false) (p.rename ρ.lift) a := by
  cases hr : p.rootOk blockHere with
  | false => exact FieldOk.of_here_root (Path.rootOk_rename_lift_false ρ p hr) a
  | true =>
      obtain ⟨p0, rfl⟩ := Path.of_rootOk_blockHere p hr
      rw [Path.weaken, Path.weaken_rename]
      exact FieldOk.weaken (h p0 a (FieldOk.of_weaken hf))

mutual

theorem AllFldILiveCo_rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2} :
    ∀ {n} (c : Co s1 n), (∀ p a, FieldOk Γ1 p a → FieldOk Γ2 (p.rename ρ) a) →
    AllFldILiveCo Γ1 c → AllFldILiveCo Γ2 (c.rename ρ)
  | _, .id, _, _ | _, .top, _, _ | _, .bot, _, _ | _, .unfold, _, _ | _, .unfoldFree, _, _
  | _, .fold, _, _ | _, .distL, _, _ | _, .all _ _, _, _ | _, .cvar _, _, _ => trivial
  | _, .seq c d, hr, h | _, .pair c d, hr, h | _, .case c d, hr, h | _, .typ _ c d, hr, h =>
      ⟨AllFldILiveCo_rename c hr h.1, AllFldILiveCo_rename d hr h.2⟩
  | _, .andL c, hr, h | _, .andR c, hr, h | _, .inl c, hr, h | _, .inr c, hr, h
  | _, .fld _ c, hr, h | _, .fix c, hr, h =>
      AllFldILiveCo_rename c hr h
  | _, .mu c, hr, h => AllFldILiveCo_rename c (FieldOk.rename_lift hr) h
  | _, .up P _, hr, h | _, .down P _, hr, h | _, .convSel _ P _ _ _, hr, h
  | _, .convSngl _ P _ _, hr, h => AllFldILivePath_rename P hr h
  | _, .boxDown P _ c, hr, h => ⟨AllFldILivePath_rename P hr h.1, AllFldILiveCo_rename c hr h.2⟩

theorem AllFldILivePath_rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2} :
    ∀ {n} (P : PathCo s1 n), (∀ p a, FieldOk Γ1 p a → FieldOk Γ2 (p.rename ρ) a) →
    AllFldILivePath Γ1 P → AllFldILivePath Γ2 (P.rename ρ)
  | _, .var _, _, _ => trivial
  | _, .sel P _, hr, h | _, .selS P _ _, hr, h => AllFldILivePath_rename P hr h
  | _, .fldI p a Q, hr, h =>
      ⟨hr p a h.1, by rw [PathCo.path_rename, h.2.1]; rfl, AllFldILivePath_rename Q hr h.2.2⟩
  | _, .sngl P Q, hr, h | _, .both P Q, hr, h =>
      ⟨AllFldILivePath_rename P hr h.1, AllFldILivePath_rename Q hr h.2⟩
  | _, .cast P c, hr, h => ⟨AllFldILivePath_rename P hr h.1, AllFldILiveCo_rename c hr h.2⟩

end

mutual

theorem AllFldILiveCo_csubstCo {Γ : Ctx s} : ∀ {n1 n2} (c : Co s n1) (f : Fin n1 → Co s n2),
    AllFldILiveCo Γ c → (∀ i, AllFldILiveCo Γ (f i)) → AllFldILiveCo Γ (c.csubstCo f)
  | _, _, .id, _, _, _ | _, _, .top, _, _, _ | _, _, .bot, _, _, _ | _, _, .unfold, _, _, _
  | _, _, .unfoldFree, _, _, _ | _, _, .fold, _, _, _ | _, _, .distL, _, _, _
  | _, _, .all _ _, _, _, _ => trivial
  | _, _, .cvar i, _, _, hf => hf i
  | _, _, .seq c d, f, h, hf | _, _, .pair c d, f, h, hf | _, _, .case c d, f, h, hf | _, _, .typ _ c d, f, h, hf =>
      ⟨AllFldILiveCo_csubstCo c f h.1 hf, AllFldILiveCo_csubstCo d f h.2 hf⟩
  | _, _, .andL c, f, h, hf | _, _, .andR c, f, h, hf | _, _, .inl c, f, h, hf
  | _, _, .inr c, f, h, hf | _, _, .fld _ c, f, h, hf =>
      AllFldILiveCo_csubstCo c f h hf
  | _, _, .fix c, f, h, hf =>
      AllFldILiveCo_csubstCo c (liftCoSub f) h (fun i => by
        cases i using Fin.cases with
        | zero => trivial
        | succ j => exact AllFldILiveCo_crename (f j) Fin.succ (hf j))
  | _, _, .mu c, f, h, hf =>
      AllFldILiveCo_csubstCo c (fun i => (f i).weaken) h
        (fun i => AllFldILiveCo_rename (f i) (fun _ _ => FieldOk.weaken) (hf i))
  | _, _, .up P _, f, h, hf | _, _, .down P _, f, h, hf | _, _, .convSel _ P _ _ _, f, h, hf
  | _, _, .convSngl _ P _ _, f, h, hf => AllFldILivePath_csubstCo P f h hf
  | _, _, .boxDown P _ c, f, h, hf =>
      ⟨AllFldILivePath_csubstCo P f h.1 hf, AllFldILiveCo_csubstCo c f h.2 hf⟩

theorem AllFldILivePath_csubstCo {Γ : Ctx s} : ∀ {n1 n2} (P : PathCo s n1) (f : Fin n1 → Co s n2),
    AllFldILivePath Γ P → (∀ i, AllFldILiveCo Γ (f i)) → AllFldILivePath Γ (P.csubstCo f)
  | _, _, .var _, _, _, _ => trivial
  | _, _, .sel P _, f, h, hf | _, _, .selS P _ _, f, h, hf => AllFldILivePath_csubstCo P f h hf
  | _, _, .fldI _ _ Q, f, h, hf =>
      ⟨h.1, by rw [PathCo.path_csubstCo, h.2.1], AllFldILivePath_csubstCo Q f h.2.2 hf⟩
  | _, _, .sngl P Q, f, h, hf | _, _, .both P Q, f, h, hf =>
      ⟨AllFldILivePath_csubstCo P f h.1 hf, AllFldILivePath_csubstCo Q f h.2 hf⟩
  | _, _, .cast P c, f, h, hf =>
      ⟨AllFldILivePath_csubstCo P f h.1 hf, AllFldILiveCo_csubstCo c f h.2 hf⟩

end

theorem FieldOk.psubst_lift {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2}
    (h : ∀ p a, p.rootOk ok = true → FieldOk Γ1 p a → FieldOk Γ2 (p.subst σ) a)
    (p : Path (s1,x)) (a : Label) (hok : p.rootOk (liftAllow ok) = true)
    (hf : FieldOk (Γ1.cons .top false) p a) :
    FieldOk (Γ2.cons .top false) (p.subst σ.lift) a := by
  cases hr : p.rootOk blockHere with
  | false => exact FieldOk.of_here_root (Path.rootOk_subst_lift_false σ p hr) a
  | true =>
      obtain ⟨p0, rfl⟩ := Path.of_rootOk_blockHere p hr
      have hok0 : p0.rootOk ok = true := by
        clear hf hr; induction p0 with
        | var _ => exact hok
        | sel _ _ ih => exact ih hok
      rw [Path.weaken_subst_lift]
      exact FieldOk.weaken (h p0 a hok0 (FieldOk.of_weaken hf))

mutual

theorem AllFldILiveCo_psubst {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2} :
    ∀ {n} (c : Co s1 n), VarOnly ok σ →
    (∀ p a, p.rootOk ok = true → FieldOk Γ1 p a → FieldOk Γ2 (p.subst σ) a) →
    c.okRoots ok = true → AllFldILiveCo Γ1 c → AllFldILiveCo Γ2 (c.psubst σ)
  | _, .id, _, _, _, _ | _, .top, _, _, _, _ | _, .bot, _, _, _, _ | _, .unfold, _, _, _, _
  | _, .unfoldFree, _, _, _, _ | _, .fold, _, _, _, _ | _, .distL, _, _, _, _
  | _, .all _ _, _, _, _, _ | _, .cvar _, _, _, _, _ => trivial
  | _, .seq c d, hv, hr, hok, h | _, .pair c d, hv, hr, hok, h
  | _, .case c d, hv, hr, hok, h | _, .typ _ c d, hv, hr, hok, h => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      exact ⟨AllFldILiveCo_psubst c hv hr hok.1 h.1, AllFldILiveCo_psubst d hv hr hok.2 h.2⟩
  | _, .andL c, hv, hr, hok, h | _, .andR c, hv, hr, hok, h
  | _, .inl c, hv, hr, hok, h | _, .inr c, hv, hr, hok, h | _, .fld _ c, hv, hr, hok, h
  | _, .fix c, hv, hr, hok, h => AllFldILiveCo_psubst c hv hr hok h
  | _, .mu c, hv, hr, hok, h => AllFldILiveCo_psubst c hv.lift (FieldOk.psubst_lift hr) hok h
  | _, .up P _, hv, hr, hok, h | _, .down P _, hv, hr, hok, h
  | _, .convSel _ P _ _ _, hv, hr, hok, h | _, .convSngl _ P _ _, hv, hr, hok, h =>
      AllFldILivePath_psubst P hv hr hok h
  | _, .boxDown P _ c, hv, hr, hok, h => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      exact ⟨AllFldILivePath_psubst P hv hr hok.1 h.1, AllFldILiveCo_psubst c hv hr hok.2 h.2⟩

theorem AllFldILivePath_psubst {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2} :
    ∀ {n} (P : PathCo s1 n), VarOnly ok σ →
    (∀ p a, p.rootOk ok = true → FieldOk Γ1 p a → FieldOk Γ2 (p.subst σ) a) →
    P.okRoots ok = true → AllFldILivePath Γ1 P → AllFldILivePath Γ2 (P.psubst σ)
  | _, .var x, hv, _, hok, _ => by
      obtain ⟨y, hy⟩ := hv x hok; simp only [PathCo.psubst, hy, PathCo.ofPath, AllFldILivePath]
  | _, .sel P _, hv, hr, hok, h => AllFldILivePath_psubst P hv hr hok h
  | _, .selS P _ _, hv, hr, hok, h => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hok
      exact AllFldILivePath_psubst P hv hr hok.1 h
  | _, .fldI p a Q, hv, hr, hok, h => by
      have hp : p.rootOk ok = true := by
        have hQ := PathCo.path_rootOk_of_allFldI Q hok h.2.2
        rw [h.2.1] at hQ; exact hQ
      exact ⟨hr p a hp h.1, by rw [PathCo.path_psubst hv Q hok, h.2.1]; rfl,
        AllFldILivePath_psubst Q hv hr hok h.2.2⟩
  | _, .sngl P Q, hv, hr, hok, h | _, .both P Q, hv, hr, hok, h => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hok
      exact ⟨AllFldILivePath_psubst P hv hr hok.1 h.1, AllFldILivePath_psubst Q hv hr hok.2 h.2⟩
  | _, .cast P c, hv, hr, hok, h => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at hok
      exact ⟨AllFldILivePath_psubst P hv hr hok.1 h.1, AllFldILiveCo_psubst c hv hr hok.2 h.2⟩

end

theorem Step.allFldILive {Γ : Ctx s} {O : StoreOracle s} {e e' : Ev s} (st : Step O e e')
    (h : AllFldILiveEv Γ e) : AllFldILiveEv Γ e' := by
  induction st with
  | appCtx _ ih => exact ⟨ih h.1, h.2⟩
  | projCtx _ ih | selSCtx _ ih => exact ih h
  | fldICtx _ ih => exact ⟨h.1, ih h.2⟩
  | snglL _ ih | bothL _ ih | distLCtx _ ih | upSubj _ ih | downSubj _ ih | convSubj _ ih => exact ⟨ih h.1, h.2⟩
  | bothR _ ih | upEv _ ih | downEv _ ih | convEv _ ih => exact ⟨h.1, ih h.2⟩
  | boxSubj _ ih => exact ⟨ih h.1, h.2.1, h.2.2⟩
  | boxEv _ ih => exact ⟨h.1, h.2.1, ih h.2.2⟩
  | id | unfold | unfoldFree | fold => exact h.1
  | top | projObj _ | selSDone => trivial
  | seq => exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  | andLPair => exact ⟨⟨h.1.2, h.1.1.1⟩, h.2⟩
  | andLBoth => exact ⟨h.1.1, h.2⟩
  | andLOther _ | andROther _ => exact h
  | andRPair => exact ⟨⟨h.1.2, h.1.1.2⟩, h.2⟩
  | andRBoth => exact ⟨h.1.2, h.2⟩
  | pair | inl | inr | fld | typ => exact ⟨h.2, h.1⟩
  | caseInl => exact ⟨⟨h.1.2, h.1.1⟩, h.2.1⟩
  | caseInr => exact ⟨⟨h.1.2, h.1.1⟩, h.2.2⟩
  | distLPair => exact ⟨⟨h.1.2, h.1.1.1⟩, ⟨h.1.2, h.1.1.2⟩⟩
  | distLBoth => exact ⟨h.1.1, h.1.2⟩
  | distLInl | distLInr => exact ⟨⟨⟨h.1.2, h.1.1⟩, h.2⟩, trivial⟩
  | all => exact ⟨trivial, h.1⟩
  | @mu w c hok =>
      refine ⟨⟨h.1, ?_⟩, trivial⟩
      exact AllFldILiveCo_psubst c (VarOnly.one w.loc) (fun p a hp hf => by
        obtain ⟨p0, rfl⟩ := Path.of_rootOk_blockHere p hp
        rw [Path.weaken_subst_one]; exact FieldOk.of_weaken hf) hok h.2
  | projFld => exact ⟨h.2, h.1⟩
  | projFldI => exact h.2
  | fldIDone | bothDone => exact h
  | snglDone => exact h.2
  | upStart | downStart | convSelStart | convSnglStart => exact ⟨h.1, AllFldILiveEv_toEv _ h.2⟩
  | boxStart => exact ⟨h.1, h.2.2, AllFldILiveEv_toEv _ h.2.1⟩
  | upSeal _ => exact ⟨h.1.2, h.1.1⟩
  | upObj _ _ | downObj _ | convDone => exact h.1
  | upTyp => exact ⟨⟨h.1, h.2.2⟩, h.2.1.2⟩
  | downTyp => exact ⟨⟨h.1, h.2.1.1⟩, h.2.2⟩
  | boxObj _ => exact ⟨h.2.1, h.1⟩
  | boxTyp => exact ⟨h.1, ⟨h.2.1, h.2.2.1.1⟩, h.2.2.2⟩
  | fix _ =>
      exact ⟨h.1, AllFldILiveCo_csubstCo _ _ h.2 (fun i => by
        cases i using Fin.cases with | zero => exact h.2 | succ j => exact Fin.elim0 j)⟩

theorem StepStar.allFldILive {Γ : Ctx s} {O : StoreOracle s} {e e' : Ev s}
    (hst : StepStar O e e') (h : AllFldILiveEv Γ e) : AllFldILiveEv Γ e' := by
  induction hst with
  | refl => exact h
  | step st _ ih => exact ih (st.allFldILive h)

theorem VTy.fieldOk_of_fld {Γ : Ctx s} (wf : Γ.WF) :
    ∀ {w : View s} {a : Label} {T : Ty s},
    VTy Γ w (.rcd (.trm a T)) → AllFldILiveView Γ w → FieldOk Γ w.loc a
  | .bare _, _, _, hv, _ => by
      rcases VTy.canon_fld wf hv with ⟨_, T0, F, h0, hn, hf, _⟩ | ⟨_, _, _, _, _, h0, _, _, _, _⟩ | ⟨_, _, _, h0, _, _, _⟩
      · cases h0
        exact ⟨fun r' T0' hs hn' => by
            cases AliasStar.of_node hn hs; rw [hn] at hn'; cases hn'; exact ⟨F, hf⟩,
          fun r' S' T' hs hn' => by
            cases AliasStar.of_node hn hs; rw [hn] at hn'; cases hn'⟩
      · cases h0
      · cases h0
  | .wrap _ _, _, _, hv, hl => by
      rcases VTy.canon_fld wf hv with ⟨_, _, _, h0, _, _, _⟩ | ⟨_, _, _, _, _, h0, hv', _, _, _⟩ | ⟨_, _, _, h0, _, _, _⟩
      · cases h0
      · cases h0; dsimp only [View.loc]; exact VTy.fieldOk_of_fld wf hv' hl.2
      · cases h0
  | .both _ _, _, _, hv, _ => by
      rcases VTy.canon_fld wf hv with ⟨_, _, _, h0, _, _, _⟩ | ⟨_, _, _, _, _, h0, _, _, _, _⟩ | ⟨_, _, _, h0, _, _, _⟩ <;> cases h0
  | .fldI _ _ _, _, _, hv, hl => by
      rcases VTy.canon_fld wf hv with ⟨_, _, _, h0, _, _, _⟩ | ⟨_, _, _, _, _, h0, _, _, _, _⟩ | ⟨_, _, _, h0, _, _, _⟩
      · cases h0
      · cases h0
      · cases h0; exact hl.1

mutual

theorem PureK_dropEnv {Γ : Ctx s} {Φ : CoEnv s n} {o} {c : Co s n} {S T : Ty s} :
    CoTy Γ Φ o c S T → PureK (fun _ => true) c = true →
    CoTy Γ CoEnv.empty o (c.csubstCo (fun _ => .id)) S T
  | .id, _ => .id
  | .top, _ => .top
  | .bot, _ => .bot
  | .seq h1 h2, hp => by
      simp only [PureK, Bool.and_eq_true] at hp
      exact .seq (PureK_dropEnv h1 hp.1) (PureK_dropEnv h2 hp.2)
  | .unfold, _ => .unfold
  | .unfoldFree, _ => .unfoldFree
  | .fold, _ => .fold
  | .andL h1, hp => .andL (PureK_dropEnv h1 hp)
  | .andR h1, hp => .andR (PureK_dropEnv h1 hp)
  | .pair h1 h2, hp => by
      simp only [PureK, Bool.and_eq_true] at hp
      exact .pair (PureK_dropEnv h1 hp.1) (PureK_dropEnv h2 hp.2)
  | .inl h1, hp => .inl (PureK_dropEnv h1 hp)
  | .inr h1, hp => .inr (PureK_dropEnv h1 hp)
  | .case h1 h2, hp => by
      simp only [PureK, Bool.and_eq_true] at hp
      exact .case (PureK_dropEnv h1 hp.1) (PureK_dropEnv h2 hp.2)
  | .fld h1, hp => .fld (PureK_dropEnv h1 hp)
  | .all h1 h2, hp => by
      simp only [PureK, Bool.and_eq_true] at hp
      have h2' := PureK_dropEnv h2 (PureK_mono (fun _ _ => rfl) _ hp.2)
      have hΦ : (CoEnv.empty (s := s)).weaken = CoEnv.empty := funext (fun i => Fin.elim0 i)
      rw [← hΦ] at h2'
      exact .all (PureK_dropEnv h1 hp.1) h2'
  | .mu hok h1, hp => by
      have h1' := PureK_dropEnv h1 (PureK_mono (fun _ _ => rfl) _ hp)
      have hΦ : (CoEnv.empty (s := s)).weaken = CoEnv.empty := funext (fun i => Fin.elim0 i)
      rw [← hΦ] at h1'
      exact .mu (Co.okRoots_csubstCo blockHere _ _ hok (fun _ => rfl)) h1'
  | .up (P := P) hP, hp => by
      have hP' := PurePath_dropEnv hP hp
      dsimp only [Co.csubstCo]; rw [← PathCo.path_csubstCo P (fun _ : Fin n => .id)]; exact .up hP'
  | .down (P := P) hP, hp => by
      have hP' := PurePath_dropEnv hP hp
      dsimp only [Co.csubstCo]; rw [← PathCo.path_csubstCo P (fun _ : Fin n => .id)]; exact .down hP'
  | .convSelF (P := P) hP, hp => by
      have hP' := PurePath_dropEnv hP hp
      dsimp only [Co.csubstCo]; rw [← PathCo.path_csubstCo P (fun _ : Fin n => .id)]; exact .convSelF hP'
  | .convSelB (P := P) hP, hp => by
      have hP' := PurePath_dropEnv hP hp
      dsimp only [Co.csubstCo]; rw [← PathCo.path_csubstCo P (fun _ : Fin n => .id)]; exact .convSelB hP'
  | .convSnglF (P := P) hP, hp => by
      have hP' := PurePath_dropEnv hP hp
      dsimp only [Co.csubstCo]; rw [← PathCo.path_csubstCo P (fun _ : Fin n => .id)]; exact .convSnglF hP'
  | .convSnglB (P := P) hP, hp => by
      have hP' := PurePath_dropEnv hP hp
      dsimp only [Co.csubstCo]; rw [← PathCo.path_csubstCo P (fun _ : Fin n => .id)]; exact .convSnglB hP'
  | .distL, hp | .typ _ _, hp | .boxDown _ _, hp | .cvar _ _, hp | .fix _ _ _, hp => by simp [PureK] at hp

theorem PurePath_dropEnv {Γ : Ctx s} {Φ : CoEnv s n} {P : PathCo s n} {T : Ty s} :
    PathCoTy Γ Φ P T → PurePath (fun _ => true) P = true →
    PathCoTy Γ CoEnv.empty (P.csubstCo (fun _ => .id)) T
  | .var, _ => .var
  | .sel hP, hp => .sel (PurePath_dropEnv hP hp)
  | .fldI hQ heq, hp => .fldI (PurePath_dropEnv hQ hp) (by rw [PathCo.path_csubstCo, heq])
  | .sngl hP hQ, hp => by
      simp only [PurePath, Bool.and_eq_true] at hp
      have hP' := PurePath_dropEnv hP hp.1
      rw [← PathCo.path_csubstCo _ (fun _ => .id)] at hP'
      exact .sngl hP' (PurePath_dropEnv hQ hp.2)
  | .selS hP hQ heq, hp => .selS (PurePath_dropEnv hP hp) hQ heq
  | .both hP hQ heq, hp => by
      simp only [PurePath, Bool.and_eq_true] at hp
      exact .both (PurePath_dropEnv hP hp.1) (PurePath_dropEnv hQ hp.2)
        (by rw [PathCo.path_csubstCo, PathCo.path_csubstCo, heq])
  | .cast hP hc, hp => by
      simp only [PurePath, Bool.and_eq_true] at hp
      have hc' := PureK_dropEnv hc hp.2
      rw [← PathCo.path_csubstCo _ (fun _ => .id)] at hc'
      exact .cast (PurePath_dropEnv hP hp.1) hc'

end

theorem Ctx.WF.cons_top {Γ : Ctx s} (wf : Γ.WF) : (Γ.cons .top false).WF := by
  intro r U hn
  obtain ⟨r0, rfl, U0, hn0, rfl⟩ := Ctx.nodeTy_cons_top_inv_any hn
  rcases wf r0 U0 hn0 with ⟨T0, rfl, hrec, hfld⟩ | ⟨S0, T0, rfl⟩
  · refine .inl ⟨T0.rename Rename.succ.lift, rfl, ?_, ?_⟩
    · rw [← Ty.subst_ofRename]; exact hrec.subst _
    · intro a F hf
      have hsub : (T0.rename (Rename.succ (k := .var)).lift).substPath (r0.weaken (k := .var)) = (T0.substPath r0).weaken :=
        (Ty.substPath_rename T0 r0 Rename.succ).symm
      rw [hsub, Ty.weaken, ← Ty.subst_ofRename, fieldMember_subst] at hf
      cases hf0 : fieldMember (T0.substPath r0) a with
      | none => rw [hf0] at hf; cases hf
      | some F0 =>
          rw [hf0] at hf
          simp only [Option.map, Option.some.injEq] at hf
          subst hf
          rcases hfld a F0 hf0 with ⟨T1, rfl⟩ | ⟨S1, T1, rfl⟩ | ⟨q, rfl⟩
          · exact .inl ⟨_, rfl⟩
          · exact .inr (.inl ⟨_, _, rfl⟩)
          · exact .inr (.inr ⟨_, rfl⟩)
  · exact .inr ⟨_, _, rfl⟩

def Ctx.VarOk (Γ : Ctx s) : Prop :=
  ∀ x, Γ.nodeTy (.var x) = some (Γ.lookup x) ∨ Γ.lookup x = .top

theorem Ctx.VarOk.toVTy {Γ : Ctx s} (h : Γ.VarOk) : ∀ x, VTy Γ (.bare (.var x)) (Γ.lookup x) := by
  intro x
  rcases h x with hn | ht
  · exact .self hn (.refl (TyEq.refl _))
  · rw [ht]; exact .top (.refl (TyEq.refl _))

theorem Ctx.VarOk.cons_top {Γ : Ctx s} (h : Γ.VarOk) : (Γ.cons .top false).VarOk := by
  intro x
  cases x with
  | here => exact .inr rfl
  | there y =>
      rcases h y with hn | ht
      · left
        show (Γ.cons .top false).nodeTy (Path.var y).weaken = some (Γ.lookup y).weaken
        rw [Ctx.nodeTy_weaken, hn]; rfl
      · right
        show (Γ.lookup y).weaken = .top
        rw [ht]; rfl

mutual

theorem AllFldILivePath_of_csubstCo_pure {Γ : Ctx s} : ∀ {n1 n2} (P : PathCo s n1) (f : Fin n1 → Co s n2),
    PurePath (fun _ => true) P = true → AllFldILivePath Γ (P.csubstCo f) → AllFldILivePath Γ P
  | _, _, .var _, _, _, _ => trivial
  | _, _, .sel P _, f, hp, h | _, _, .selS P _ _, f, hp, h => AllFldILivePath_of_csubstCo_pure P f hp h
  | _, _, .fldI _ _ Q, f, hp, h =>
      ⟨h.1, by rw [← PathCo.path_csubstCo Q f]; exact h.2.1, AllFldILivePath_of_csubstCo_pure Q f hp h.2.2⟩
  | _, _, .sngl P Q, f, hp, h | _, _, .both P Q, f, hp, h => by
      simp only [PurePath, Bool.and_eq_true] at hp
      exact ⟨AllFldILivePath_of_csubstCo_pure P f hp.1 h.1, AllFldILivePath_of_csubstCo_pure Q f hp.2 h.2⟩
  | _, _, .cast P c, f, hp, h => by
      simp only [PurePath, Bool.and_eq_true] at hp
      exact ⟨AllFldILivePath_of_csubstCo_pure P f hp.1 h.1, AllFldILiveCo_of_csubstCo_pure c f hp.2 h.2⟩

theorem AllFldILiveCo_of_csubstCo_pure {Γ : Ctx s} : ∀ {n1 n2} (c : Co s n1) (f : Fin n1 → Co s n2),
    PureK (fun _ => true) c = true → AllFldILiveCo Γ (c.csubstCo f) → AllFldILiveCo Γ c
  | _, _, .id, _, _, _ | _, _, .top, _, _, _ | _, _, .bot, _, _, _ | _, _, .unfold, _, _, _
  | _, _, .unfoldFree, _, _, _ | _, _, .fold, _, _, _ | _, _, .all _ _, _, _, _ => trivial
  | _, _, .seq c d, f, hp, h | _, _, .pair c d, f, hp, h | _, _, .case c d, f, hp, h => by
      simp only [PureK, Bool.and_eq_true] at hp
      exact ⟨AllFldILiveCo_of_csubstCo_pure c f hp.1 h.1, AllFldILiveCo_of_csubstCo_pure d f hp.2 h.2⟩
  | _, _, .andL c, f, hp, h | _, _, .andR c, f, hp, h
  | _, _, .inl c, f, hp, h | _, _, .inr c, f, hp, h | _, _, .fld _ c, f, hp, h =>
      AllFldILiveCo_of_csubstCo_pure c f hp h
  | _, _, .mu c, f, hp, h =>
      AllFldILiveCo_of_csubstCo_pure c (fun i => (f i).weaken) (PureK_mono (fun _ _ => rfl) _ hp) h
  | _, _, .up P _, f, hp, h | _, _, .down P _, f, hp, h | _, _, .convSel _ P _ _ _, f, hp, h
  | _, _, .convSngl _ P _ _, f, hp, h => AllFldILivePath_of_csubstCo_pure P f hp h
  | _, _, .distL, _, hp, _ | _, _, .typ _ _ _, _, hp, _ | _, _, .boxDown _ _ _, _, hp, _
  | _, _, .cvar _, _, hp, _ | _, _, .fix _, _, hp, _ => by simp [PureK] at hp

end

mutual

def coNodeSize : {s : Sig} → {n : Nat} → Co s n → Nat
  | _, _, .id | _, _, .top | _, _, .bot | _, _, .unfold | _, _, .unfoldFree
  | _, _, .fold | _, _, .distL | _, _, .cvar _ => 1
  | _, _, .seq c d | _, _, .pair c d | _, _, .case c d | _, _, .typ _ c d | _, _, .all c d => 1 + coNodeSize c + coNodeSize d
  | _, _, .andL c | _, _, .andR c | _, _, .inl c | _, _, .inr c | _, _, .fld _ c | _, _, .mu c | _, _, .fix c => 1 + coNodeSize c
  | _, _, .up P _ | _, _, .down P _ | _, _, .convSel _ P _ _ _ | _, _, .convSngl _ P _ _ => 1 + pathNodeSize P
  | _, _, .boxDown P _ c => 1 + pathNodeSize P + coNodeSize c

def pathNodeSize : {s : Sig} → {n : Nat} → PathCo s n → Nat
  | _, _, .var _ => 1
  | _, _, .sel P _ | _, _, .fldI _ _ P => 1 + pathNodeSize P
  | _, _, .sngl P Q | _, _, .selS P _ Q | _, _, .both P Q => 1 + pathNodeSize P + pathNodeSize Q
  | _, _, .cast P c => 1 + pathNodeSize P + coNodeSize c

end

mutual

theorem coNodeSize_csubstCo_pure : ∀ {s : Sig} {n1 n2 : Nat} (c : Co s n1) (f : Fin n1 → Co s n2),
    PureK (fun _ => true) c = true → coNodeSize (c.csubstCo f) = coNodeSize c
  | _, _, _, .id, _, _ | _, _, _, .top, _, _ | _, _, _, .bot, _, _
  | _, _, _, .unfold, _, _ | _, _, _, .unfoldFree, _, _ | _, _, _, .fold, _, _ => rfl
  | _, _, _, .seq c d, f, hp | _, _, _, .pair c d, f, hp | _, _, _, .case c d, f, hp | _, _, _, .all c d, f, hp => by
      simp only [PureK, Bool.and_eq_true] at hp
      simp only [Co.csubstCo, coNodeSize, coNodeSize_csubstCo_pure c f hp.1]
      first
      | rw [coNodeSize_csubstCo_pure d f hp.2]
      | rw [coNodeSize_csubstCo_pure d (fun i => (f i).weaken) (PureK_mono (fun _ _ => rfl) _ hp.2)]
  | _, _, _, .andL c, f, hp | _, _, _, .andR c, f, hp
  | _, _, _, .inl c, f, hp | _, _, _, .inr c, f, hp | _, _, _, .fld _ c, f, hp => by
      simp only [Co.csubstCo, coNodeSize, coNodeSize_csubstCo_pure c f hp]
  | _, _, _, .mu c, f, hp => by
      simp only [Co.csubstCo, coNodeSize,
        coNodeSize_csubstCo_pure c (fun i => (f i).weaken) (PureK_mono (fun _ _ => rfl) _ hp)]
  | _, _, _, .up P _, f, hp | _, _, _, .down P _, f, hp
  | _, _, _, .convSel _ P _ _ _, f, hp | _, _, _, .convSngl _ P _ _, f, hp => by
      simp only [Co.csubstCo, coNodeSize, pathNodeSize_csubstCo_pure P f hp]
  | _, _, _, .distL, _, hp | _, _, _, .typ _ _ _, _, hp | _, _, _, .boxDown _ _ _, _, hp
  | _, _, _, .cvar _, _, hp | _, _, _, .fix _, _, hp => by simp [PureK] at hp

theorem pathNodeSize_csubstCo_pure : ∀ {s : Sig} {n1 n2 : Nat} (P : PathCo s n1) (f : Fin n1 → Co s n2),
    PurePath (fun _ => true) P = true → pathNodeSize (P.csubstCo f) = pathNodeSize P
  | _, _, _, .var _, _, _ => rfl
  | _, _, _, .sel P _, f, hp | _, _, _, .fldI _ _ P, f, hp | _, _, _, .selS P _ _, f, hp => by
      simp only [PathCo.csubstCo, pathNodeSize, pathNodeSize_csubstCo_pure P f hp]
  | _, _, _, .sngl P Q, f, hp | _, _, _, .both P Q, f, hp => by
      simp only [PurePath, Bool.and_eq_true] at hp
      simp only [PathCo.csubstCo, pathNodeSize, pathNodeSize_csubstCo_pure P f hp.1,
        pathNodeSize_csubstCo_pure Q f hp.2]
  | _, _, _, .cast P c, f, hp => by
      simp only [PurePath, Bool.and_eq_true] at hp
      simp only [PathCo.csubstCo, pathNodeSize, pathNodeSize_csubstCo_pure P f hp.1,
        coNodeSize_csubstCo_pure c f hp.2]

end

private theorem nat_lt_one_add (a : Nat) : a < 1 + a := by omega
private theorem nat_lt_one_add_l (a b : Nat) : a < 1 + a + b := by omega
private theorem nat_lt_one_add_r (a b : Nat) : b < 1 + a + b := by omega

mutual

theorem CoTy.allFldI_closed {Γ : Ctx s} (wf : Γ.WF) (hvar : Γ.VarOk)
    {o} {c : Co s 0} {S T : Ty s} : CoTy Γ CoEnv.empty o c S T → AllFldILiveCo Γ c
  | .id | .top | .bot | .unfold | .unfoldFree | .fold | .distL | .all _ _ => trivial
  | .cvar _ _ => Fin.elim0 ‹Fin 0›
  | .seq h1 h2 | .pair h1 h2 | .case h1 h2 | .typ h1 h2 => ⟨h1.allFldI_closed wf hvar, h2.allFldI_closed wf hvar⟩
  | .andL h1 | .andR h1 | .inl h1 | .inr h1 | .fld h1 => h1.allFldI_closed wf hvar
  | .mu _ h1 => by
      have hΦ : (CoEnv.empty (s := s)).weaken = CoEnv.empty := funext (fun i => Fin.elim0 i)
      rw [hΦ] at h1
      exact h1.allFldI_closed wf.cons_top hvar.cons_top
  | .up hP | .down hP | .convSelF hP | .convSelB hP | .convSnglF hP | .convSnglB hP =>
      (hP.live_and_allFldI wf hvar).2
  | .boxDown hP hc => ⟨(hP.live_and_allFldI wf hvar).2, hc.allFldI_closed wf hvar⟩
  | .fix hs hbody _ => by
      dsimp only [AllFldILiveCo]
      exact CoTy.allFldI_prodPair wf hvar hbody (ProdSpine_imp_ProdPair _ _ (ProdSpine_mono (fun _ _ => rfl) _ hs))
termination_by coNodeSize c
decreasing_by all_goals (simp only [coNodeSize]; first | exact nat_lt_one_add _ | exact nat_lt_one_add_l _ _ | exact nat_lt_one_add_r _ _)

theorem CoTy.allFldI_prodPair {Γ : Ctx s} (wf : Γ.WF) (hvar : Γ.VarOk)
    {n} {Φ : CoEnv s n} {o} {c : Co s n} {S T : Ty s} :
    CoTy Γ Φ o c S T → ProdPair (fun _ => true) c = true → AllFldILiveCo Γ c
  | .id, _ | .top, _ | .bot, _ | .unfold, _ | .unfoldFree, _ | .fold, _ | .all _ _, _ | .cvar _ _, _ => trivial
  | .seq h1 h2, hp | .pair h1 h2, hp => by
      simp only [ProdPair, Bool.and_eq_true] at hp
      exact ⟨CoTy.allFldI_prodPair wf hvar h1 hp.1, CoTy.allFldI_prodPair wf hvar h2 hp.2⟩
  | .inl h1, hp | .inr h1, hp | .fld h1, hp => by
      dsimp only [AllFldILiveCo]
      exact CoTy.allFldI_prodPair wf hvar h1 hp
  | .mu _ h1, hp =>
      CoTy.allFldI_prodPair wf.cons_top hvar.cons_top h1 (ProdPair_mono (fun _ _ => rfl) _ hp)
  | .down hP, hp | .convSelF hP, hp | .convSelB hP, hp | .convSnglF hP, hp | .convSnglB hP, hp =>
      AllFldILivePath_of_csubstCo_pure _ (fun _ => .id) hp
        ((PurePath_dropEnv hP hp).live_and_allFldI wf hvar).2
  | .boxDown hP hc, hp => by
      simp only [ProdPair, Bool.and_eq_true] at hp
      have hP_pure := hp.1
      exact ⟨AllFldILivePath_of_csubstCo_pure _ (fun _ => .id) hP_pure
               ((PurePath_dropEnv hP hP_pure).live_and_allFldI wf hvar).2,
             CoTy.allFldI_prodPair wf hvar hc hp.2⟩
  | .fix hs hbody _, _ => by
      dsimp only [AllFldILiveCo]
      exact CoTy.allFldI_prodPair wf hvar hbody (ProdSpine_imp_ProdPair _ _ (ProdSpine_mono (fun _ _ => rfl) _ hs))
  | .andL _, hp | .andR _, hp | .case _ _, hp | .distL, hp | .typ _ _, hp | .up _, hp => by simp [ProdPair] at hp
termination_by coNodeSize c
decreasing_by
  all_goals
    simp only [coNodeSize]
    try rw [pathNodeSize_csubstCo_pure _ _ (by assumption)]
    first | exact nat_lt_one_add _ | exact nat_lt_one_add_l _ _ | exact nat_lt_one_add_r _ _

theorem PathCoTy.live_and_allFldI {Γ : Ctx s} (wf : Γ.WF) (hvar : Γ.VarOk)
    {P : PathCo s 0} {T : Ty s} :
    PathCoTy Γ CoEnv.empty P T → Live Γ P.path ∧ AllFldILivePath Γ P
  | .var => ⟨.var, trivial⟩
  | .sel hP => by
      have ⟨hlive, hall⟩ := hP.live_and_allFldI wf hvar
      obtain ⟨w, hst, hw, ha⟩ := EvTy.eval wf Γ.oracleOk hvar.toVTy (hP.toEv hvar.toVTy)
      have hallw : AllFldILiveView Γ w := hst.allFldILive (AllFldILiveEv_toEv _ hall)
      have hfld : FieldOk Γ _ _ := (VTy.fieldOk_of_fld wf hw hallw).of_aliasEq ha
      exact ⟨.sel hlive hfld, hall⟩
  | .fldI hQ heq => by
      have ⟨hlive, hall⟩ := hQ.live_and_allFldI wf hvar
      rw [heq] at hlive
      cases hlive with
      | sel hlp hfld => exact ⟨hlp, ⟨hfld, heq, hall⟩⟩
  | .sngl hP hQ => by
      have ⟨hl1, ha1⟩ := hP.live_and_allFldI wf hvar
      have ⟨_, ha2⟩ := hQ.live_and_allFldI wf hvar
      exact ⟨hl1, ⟨ha1, ha2⟩⟩
  | .selS hP hQ heq => by
      have ⟨hl1, ha1⟩ := hP.live_and_allFldI wf hvar
      have ⟨hl2, _⟩ := hQ.live_and_allFldI wf hvar
      rw [heq] at hl2
      cases hl2 with
      | sel _ hfld =>
          obtain ⟨w, _, hw, ha⟩ := EvTy.eval wf Γ.oracleOk hvar.toVTy (hP.toEv hvar.toVTy)
          obtain ⟨r, rfl, hrq⟩ := VTy.canon_sngl wf hw
          have hfp := hfld.of_aliasEq (hrq.symm.trans ha)
          exact ⟨.sel hl1 hfp, ha1⟩
  | .both hP hQ _ => by
      have ⟨hl1, ha1⟩ := hP.live_and_allFldI wf hvar
      have ⟨_, ha2⟩ := hQ.live_and_allFldI wf hvar
      exact ⟨hl1, ⟨ha1, ha2⟩⟩
  | .cast hP hc => by
      have ⟨hl1, ha1⟩ := hP.live_and_allFldI wf hvar
      exact ⟨hl1, ⟨ha1, hc.allFldI_closed wf hvar⟩⟩
termination_by pathNodeSize P
decreasing_by all_goals (simp only [pathNodeSize]; first | exact nat_lt_one_add _ | exact nat_lt_one_add_l _ _ | exact nat_lt_one_add_r _ _)

end

theorem PathCoTy.live {Γ : Ctx s} (wf : Γ.WF) (hvar : Γ.VarOk)
    {P : PathCo s 0} {T : Ty s} (h : PathCoTy Γ CoEnv.empty P T) : Live Γ P.path :=
  (h.live_and_allFldI wf hvar).1

/-! ### `TyEq.toCo`: converting semantic alias equivalence `TyEq Γ S T` into a static coercion -/

theorem fieldMember_toCo {Γ : Ctx s} : ∀ {R : Ty s} {a : Label} {F : Ty s},
    fieldMember R a = some F → ∃ c, CoTy Γ CoEnv.empty none c R (.rcd (.trm a F))
  | .rcd (.trm b T), a, F, h => by
      simp only [fieldMember] at h
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨.id, .id⟩
      · simp [hab] at h
  | .rcd (.typ _ _ _), _, _, h => by simp [fieldMember] at h
  | .and S T, a, F, h => by
      simp only [fieldMember] at h
      cases h2 : fieldMember T a with
      | some F2 =>
          rw [h2] at h; cases h
          obtain ⟨c, hc⟩ := fieldMember_toCo (Γ := Γ) h2
          exact ⟨.andR c, .andR hc⟩
      | none =>
          rw [h2] at h
          obtain ⟨c, hc⟩ := fieldMember_toCo (Γ := Γ) h
          exact ⟨.andL c, .andL hc⟩
  | .top, _, _, h | .bot, _, _, h | .or _ _, _, _, h | .sel _ _, _, _, h | .all _ _, _, _, h
  | .mu _, _, _, h | .sngl _, _, _, h => by simp [fieldMember] at h

theorem Ctx.nodeTy_toPathCo {Γ : Ctx s} : ∀ {p : Path s} {U : Ty s},
    Γ.nodeTy p = some U → ∃ P : PathCo s 0, P.path = p ∧ PathCoTy Γ CoEnv.empty P U
  | .var x, U, hn => by
      cases hlu : Γ.lookup x <;> simp only [Ctx.nodeTy, hlu] at hn
      · cases hn
      · cases hn
      · cases hn
      · cases hn
      · cases hn
      · cases hn
      · cases hn; exact ⟨.var x, rfl, hlu ▸ .var⟩
      · cases hn; exact ⟨.var x, rfl, hlu ▸ .var⟩
      · cases hn
  | .sel p a, U, hn => by
      simp only [Ctx.nodeTy] at hn
      cases hn0 : Γ.nodeTy p with
      | none => rw [hn0] at hn; cases hn
      | some U0 =>
          rw [hn0] at hn
          cases U0 with
          | mu T0 =>
              dsimp only at hn
              obtain ⟨P0, hp0, hP0⟩ := Ctx.nodeTy_toPathCo hn0
              cases hf : fieldMember (T0.substPath p) a with
              | none => rw [hf] at hn; cases hn
              | some F =>
                  rw [hf] at hn
                  have hUF : U = F := by
                    cases F <;> simp only [Option.some.injEq] at hn <;> first | exact hn.symm | cases hn
                  subst hUF
                  obtain ⟨c, hc⟩ := fieldMember_toCo (Γ := Γ) hf
                  refine ⟨.sel (.cast (.cast P0 .unfold) c) a, by simp [PathCo.path, hp0], ?_⟩
                  have h1 : PathCoTy Γ CoEnv.empty (.cast P0 .unfold) (T0.substPath p) := by
                    rw [← hp0]; exact .cast hP0 .unfold
                  exact .sel (.cast h1 (hc.anySubject _))
          | _ => cases hn

theorem Path.ext_snoc (p : Path s) (bs : List Label) (a : Label) :
    Path.sel (p.ext bs) a = p.ext (bs ++ [a]) := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => exact ih (.sel p b)

theorem Path.ext_append (p : Path s) (bs1 bs2 : List Label) :
    (p.ext bs1).ext bs2 = p.ext (bs1 ++ bs2) := by
  induction bs1 generalizing p with
  | nil => rfl
  | cons b bs1 ih => exact ih (.sel p b)

theorem AliasStep.toPathCo {Γ : Ctx s} {p q : Path s} (h : AliasStep Γ p q) :
    ∃ p0 q0 bs, ∃ P : PathCo s 0, p = p0.ext bs ∧ q = q0.ext bs ∧
      P.path = p0 ∧ PathCoTy Γ CoEnv.empty P (.sngl q0) := by
  induction h with
  | @base p0 T0 a q0 hn hf =>
      obtain ⟨P0, hp0, hP0⟩ := Ctx.nodeTy_toPathCo hn
      obtain ⟨c, hc⟩ := fieldMember_toCo (Γ := Γ) hf
      have h1 : PathCoTy Γ CoEnv.empty (.cast P0 .unfold) (T0.substPath p0) := by
        rw [← hp0]; exact .cast hP0 .unfold
      exact ⟨.sel p0 a, q0, [], .sel (.cast (.cast P0 .unfold) c) a, rfl, rfl,
        by simp [PathCo.path, hp0], .sel (.cast h1 (hc.anySubject _))⟩
  | @sel p1 q1 a _ ih =>
      obtain ⟨p0, q0, bs, P, rfl, rfl, hp, hP⟩ := ih
      exact ⟨p0, q0, bs ++ [a], P, Path.ext_snoc _ _ _, Path.ext_snoc _ _ _, hp, hP⟩

private def AliasCtxLift (Γ : Ctx s) (Γ' : Ctx s) (ok : BVar s .var → Bool) : Prop :=
  ∀ p q, AliasStep Γ p q →
    ∃ p0 q0 bs, ∃ P : PathCo s 0, p = p0.ext bs ∧ q = q0.ext bs ∧
      P.path = p0 ∧ PathCoTy Γ' CoEnv.empty P (.sngl q0) ∧ P.okRoots ok = true

private theorem AliasCtxLift.refl (Γ : Ctx s) : AliasCtxLift Γ Γ (fun _ => true) := fun _ _ hs => by
  obtain ⟨p0, q0, bs, P, hp, hq, hPp, hP⟩ := hs.toPathCo
  exact ⟨p0, q0, bs, P, hp, hq, hPp, hP, PathCo.okRoots_true P⟩

private theorem AliasCtxLift.cons {Γ Γ' : Ctx s} {ok : BVar s .var → Bool}
    (h : AliasCtxLift Γ Γ' ok) (S : Ty s) :
    AliasCtxLift (Γ.cons .top false) (Γ'.cons S false) (blockHereAnd ok) := by
  intro p q hs
  obtain ⟨p1, q1, rfl, rfl, hs0⟩ := AliasStep.cons_top_inv hs
  obtain ⟨p0, q0, bs, P, rfl, rfl, hp, hP, hok⟩ := h p1 q1 hs0
  have hPw : PathCoTy (Γ'.cons S false) CoEnv.empty P.weaken (.sngl q0.weaken) := by
    have h1 := hP.rename (Γ2 := Γ'.cons S false) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx)
    have hΦ : CoEnv.empty.rename (Rename.succ (s := s) (k := .var)) = CoEnv.empty := funext (fun i => Fin.elim0 i)
    rw [hΦ] at h1; exact h1
  refine ⟨p0.weaken, q0.weaken, bs, P.weaken, Path.ext_rename p0 bs Rename.succ,
    Path.ext_rename q0 bs Rename.succ, ?_, hPw, PathCo.okRoots_rename (fun _ hx => hx) P hok⟩
  rw [PathCo.weaken, PathCo.path_rename, hp]; rfl

private theorem AliasEq.toConvSel_both {Γ Γ' : Ctx s} {ok : BVar s .var → Bool}
    (hctx : AliasCtxLift Γ Γ' ok) {p1 p2 : Path s} (h : AliasEq Γ p1 p2) (A : Label) :
    (∃ c, CoTy Γ' CoEnv.empty none c (.sel p1 A) (.sel p2 A) ∧ c.okRoots ok = true) ∧
    (∃ c, CoTy Γ' CoEnv.empty none c (.sel p2 A) (.sel p1 A) ∧ c.okRoots ok = true) := by
  induction h with
  | refl => exact ⟨⟨.id, .id, rfl⟩, ⟨.id, .id, rfl⟩⟩
  | step hs =>
      obtain ⟨p0, q0, bs, P, rfl, rfl, hp, hP, hok⟩ := hctx _ _ hs
      rw [← hp]
      exact ⟨⟨_, .convSelF hP, hok⟩, ⟨_, .convSelB hP, hok⟩⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 =>
      obtain ⟨⟨c1, h1, o1⟩, ⟨d1, k1, p1⟩⟩ := ih1
      obtain ⟨⟨c2, h2, o2⟩, ⟨d2, k2, p2⟩⟩ := ih2
      exact ⟨⟨.seq c1 c2, .seq h1 h2, band_intro o1 o2⟩,
             ⟨.seq d2 d1, .seq k2 k1, band_intro p2 p1⟩⟩

private theorem AliasEq.toConvSngl_both {Γ Γ' : Ctx s} {ok : BVar s .var → Bool}
    (hctx : AliasCtxLift Γ Γ' ok) {p1 p2 : Path s} (h : AliasEq Γ p1 p2) :
    (∃ c, CoTy Γ' CoEnv.empty none c (.sngl p1) (.sngl p2) ∧ c.okRoots ok = true) ∧
    (∃ c, CoTy Γ' CoEnv.empty none c (.sngl p2) (.sngl p1) ∧ c.okRoots ok = true) := by
  induction h with
  | refl => exact ⟨⟨.id, .id, rfl⟩, ⟨.id, .id, rfl⟩⟩
  | step hs =>
      obtain ⟨p0, q0, bs, P, rfl, rfl, hp, hP, hok⟩ := hctx _ _ hs
      rw [← hp]
      exact ⟨⟨_, .convSnglF hP, hok⟩, ⟨_, .convSnglB hP, hok⟩⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 =>
      obtain ⟨⟨c1, h1, o1⟩, ⟨d1, k1, p1⟩⟩ := ih1
      obtain ⟨⟨c2, h2, o2⟩, ⟨d2, k2, p2⟩⟩ := ih2
      exact ⟨⟨.seq c1 c2, .seq h1 h2, band_intro o1 o2⟩,
             ⟨.seq d2 d1, .seq k2 k1, band_intro p2 p1⟩⟩

mutual

private theorem TyEq.toCo_aux {Γ Γ' : Ctx s} {ok : BVar s .var → Bool}
    (hctx : AliasCtxLift Γ Γ' ok) {S T : Ty s} :
    TyEq Γ S T →
    (∃ c, CoTy Γ' CoEnv.empty none c S T ∧ c.okRoots ok = true) ∧
    (∃ c, CoTy Γ' CoEnv.empty none c T S ∧ c.okRoots ok = true)
  | .top => ⟨⟨.id, .id, rfl⟩, ⟨.id, .id, rfl⟩⟩
  | .bot => ⟨⟨.id, .id, rfl⟩, ⟨.id, .id, rfl⟩⟩
  | .rcd hD => DecEq.toCo_aux hctx hD
  | .and h1 h2 => by
      obtain ⟨⟨c1, hc1, o1⟩, ⟨d1, hd1, p1⟩⟩ := TyEq.toCo_aux hctx h1
      obtain ⟨⟨c2, hc2, o2⟩, ⟨d2, hd2, p2⟩⟩ := TyEq.toCo_aux hctx h2
      exact ⟨⟨.pair (.andL c1) (.andR c2), .pair (.andL hc1) (.andR hc2), band_intro o1 o2⟩,
             ⟨.pair (.andL d1) (.andR d2), .pair (.andL hd1) (.andR hd2), band_intro p1 p2⟩⟩
  | .or h1 h2 => by
      obtain ⟨⟨c1, hc1, o1⟩, ⟨d1, hd1, p1⟩⟩ := TyEq.toCo_aux hctx h1
      obtain ⟨⟨c2, hc2, o2⟩, ⟨d2, hd2, p2⟩⟩ := TyEq.toCo_aux hctx h2
      exact ⟨⟨.case (.inl c1) (.inr c2), .case (.inl hc1) (.inr hc2), band_intro o1 o2⟩,
             ⟨.case (.inl d1) (.inr d2), .case (.inl hd1) (.inr hd2), band_intro p1 p2⟩⟩
  | .sel h => AliasEq.toConvSel_both hctx h _
  | .sngl h => AliasEq.toConvSngl_both hctx h
  | .mu hT => by
      obtain ⟨⟨c1, hc1, o1⟩, ⟨c2, hc2, o2⟩⟩ := TyEq.toCo_aux (hctx.cons .top) hT
      have hΦ : (CoEnv.empty (s := s)).weaken = CoEnv.empty := funext (fun i => Fin.elim0 i)
      rw [← hΦ] at hc1 hc2
      have hb1 : c1.okRoots blockHere = true :=
        Co.okRoots_mono (fun x hx => by cases x with | here => cases hx | there _ => rfl) c1 o1
      have hb2 : c2.okRoots blockHere = true :=
        Co.okRoots_mono (fun x hx => by cases x with | here => cases hx | there _ => rfl) c2 o2
      have hl1 : c1.okRoots (liftAllow ok) = true :=
        Co.okRoots_mono (fun x hx => by cases x with | here => cases hx | there _ => exact hx) c1 o1
      have hl2 : c2.okRoots (liftAllow ok) = true :=
        Co.okRoots_mono (fun x hx => by cases x with | here => cases hx | there _ => exact hx) c2 o2
      exact ⟨⟨.mu c1, .mu hb1 hc1, hl1⟩, ⟨.mu c2, .mu hb2 hc2, hl2⟩⟩
  | .all (S1 := S1) (S2 := S2) hS hT => by
      obtain ⟨⟨cS1, hS1, oS1⟩, ⟨cS2, hS2, oS2⟩⟩ := TyEq.toCo_aux hctx hS
      obtain ⟨⟨cT1, hT1, oT1⟩, _⟩ := TyEq.toCo_aux (hctx.cons S2) hT
      obtain ⟨_, ⟨cT2, hT2, oT2⟩⟩ := TyEq.toCo_aux (hctx.cons S1) hT
      have hΦ : (CoEnv.empty (s := s)).weaken = CoEnv.empty := funext (fun i => Fin.elim0 i)
      rw [← hΦ] at hT1 hT2
      have hl1 : cT1.okRoots (liftAllow ok) = true :=
        Co.okRoots_mono (fun x hx => by cases x with | here => cases hx | there _ => exact hx) cT1 oT1
      have hl2 : cT2.okRoots (liftAllow ok) = true :=
        Co.okRoots_mono (fun x hx => by cases x with | here => cases hx | there _ => exact hx) cT2 oT2
      exact ⟨⟨.all cS2 cT1, .all hS2 hT1, band_intro oS2 hl1⟩,
             ⟨.all cS1 cT2, .all hS1 hT2, band_intro oS1 hl2⟩⟩

private theorem DecEq.toCo_aux {Γ Γ' : Ctx s} {ok : BVar s .var → Bool}
    (hctx : AliasCtxLift Γ Γ' ok) {D1 D2 : Dec s} :
    DecEq Γ D1 D2 →
    (∃ c, CoTy Γ' CoEnv.empty none c (.rcd D1) (.rcd D2) ∧ c.okRoots ok = true) ∧
    (∃ c, CoTy Γ' CoEnv.empty none c (.rcd D2) (.rcd D1) ∧ c.okRoots ok = true)
  | .typ hS hT => by
      obtain ⟨⟨cS1, hS1, oS1⟩, ⟨cS2, hS2, oS2⟩⟩ := TyEq.toCo_aux hctx hS
      obtain ⟨⟨cT1, hT1, oT1⟩, ⟨cT2, hT2, oT2⟩⟩ := TyEq.toCo_aux hctx hT
      exact ⟨⟨.typ _ cS2 cT1, .typ hS2 hT1, band_intro oS2 oT1⟩,
             ⟨.typ _ cS1 cT2, .typ hS1 hT2, band_intro oS1 oT2⟩⟩
  | .trm hT => by
      obtain ⟨⟨c1, h1, o1⟩, ⟨c2, h2, o2⟩⟩ := TyEq.toCo_aux hctx hT
      exact ⟨⟨.fld _ c1, .fld h1, o1⟩, ⟨.fld _ c2, .fld h2, o2⟩⟩

end

theorem TyEq.toCo {Γ : Ctx s} {S T : Ty s} (h : TyEq Γ S T) :
    ∃ c, CoTy Γ CoEnv.empty none c S T :=
  let ⟨⟨c, hc, _⟩, _⟩ := TyEq.toCo_aux (AliasCtxLift.refl Γ) h
  ⟨c, hc⟩

end CoPDotFix


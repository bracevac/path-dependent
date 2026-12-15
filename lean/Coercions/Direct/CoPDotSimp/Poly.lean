/-!
# Constructive `< ω^ω` Polynomial Ordinals (`Poly`)

Represents ordinals `< ω^ω` as coefficient lists `List Nat` (least-significant power first:
`[a₀, a₁, a₂, ...]` represents `... + a₂·ω² + a₁·ω + a₀`), ordered by reverse lexicographic
order `PolyLt`. Proves `polyLt_wf : WellFounded PolyLt` strictly constructively (`[propext]`).
-/

namespace CoPDotSimp

def Poly.add : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: Poly.add xs ys

def Poly.shift : Nat → List Nat → List Nat
  | 0, p => p
  | k + 1, p => 0 :: Poly.shift k p

def Poly.shift2 (p : List Nat) : List Nat := 0 :: 0 :: p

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

def PolyEq (p q : List Nat) : Prop := ∀ i, p.getD i 0 = q.getD i 0

def PolyLt (p q : List Nat) : Prop :=
  ∃ k, p.getD k 0 < q.getD k 0 ∧ ∀ j, k < j → p.getD j 0 = q.getD j 0

def PolyLe (p q : List Nat) : Prop := PolyLt p q ∨ PolyEq p q

def PolyBound (n : Nat) (p : List Nat) : Prop := ∀ j, n ≤ j → p.getD j 0 = 0

theorem list_getD_eq_zero_of_ge : ∀ (p : List Nat) {j : Nat}, p.length ≤ j → p.getD j 0 = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: xs, j + 1, h => list_getD_eq_zero_of_ge xs (by simp at h; omega)

theorem list_getD_take : ∀ (n : Nat) (p : List Nat) (i : Nat),
    (p.take n).getD i 0 = if i < n then p.getD i 0 else 0
  | 0, _, _ => by simp
  | n + 1, [], _ => by simp
  | _ + 1, _ :: _, 0 => by simp
  | n + 1, _ :: xs, i + 1 => by
      simp only [List.take_succ_cons, List.getD_cons_succ, list_getD_take n xs i]
      by_cases h : i < n
      · have h' : i + 1 < n + 1 := Nat.succ_lt_succ h
        simp only [h, h', ↓reduceIte]
      · have h' : ¬ (i + 1 < n + 1) := fun hc => h (Nat.lt_of_succ_lt_succ hc)
        simp only [h, h', ↓reduceIte]

theorem Poly.getD_add : ∀ (p q : List Nat) (i : Nat),
    (Poly.add p q).getD i 0 = p.getD i 0 + q.getD i 0
  | [], _, _ => by simp [Poly.add]
  | _ :: _, [], _ => by simp [Poly.add]
  | _ :: _, _ :: _, 0 => rfl
  | _ :: xs, _ :: ys, i + 1 => Poly.getD_add xs ys i

theorem Poly.getD_shift : ∀ (k : Nat) (p : List Nat) (i : Nat),
    (Poly.shift k p).getD i 0 = if i < k then 0 else p.getD (i - k) 0
  | 0, _, _ => by simp [Poly.shift]
  | _ + 1, _, 0 => by simp [Poly.shift]
  | k + 1, p, i + 1 => by
      simp only [Poly.shift, List.getD_cons_succ, Poly.getD_shift k p i]
      by_cases h : i < k
      · have h' : i + 1 < k + 1 := Nat.succ_lt_succ h
        simp only [h, h', ↓reduceIte]
      · have h' : ¬ (i + 1 < k + 1) := fun hc => h (Nat.lt_of_succ_lt_succ hc)
        simp only [h, h', ↓reduceIte, Nat.add_sub_add_right]

theorem Poly.getD_shift2 (p : List Nat) : ∀ i,
    (Poly.shift2 p).getD i 0 = match i with | 0 => 0 | 1 => 0 | j + 2 => p.getD j 0
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

theorem Poly.isZero_iff : ∀ (p : List Nat), Poly.isZero p = true ↔ ∀ i, p.getD i 0 = 0
  | [] => ⟨fun _ _ => rfl, fun _ => rfl⟩
  | 0 :: xs => by
      constructor
      · intro h i; cases i with | zero => rfl | succ j => exact (Poly.isZero_iff xs).mp h j
      · intro h; exact (Poly.isZero_iff xs).mpr (fun j => h (j + 1))
  | (x + 1) :: _ => ⟨(fun h => by cases h), (fun h => absurd (h 0) (Nat.succ_ne_zero x))⟩

theorem Poly.maxNZ_none_iff : ∀ (p : List Nat), Poly.maxNZ p = none ↔ ∀ i, p.getD i 0 = 0
  | [] => ⟨fun _ _ => rfl, fun _ => rfl⟩
  | 0 :: xs => by
      simp only [Poly.maxNZ, Option.map_eq_none_iff, Poly.maxNZ_none_iff xs]
      exact ⟨(fun h i => by cases i with | zero => rfl | succ j => exact h j), (fun h j => h (j + 1))⟩
  | (x + 1) :: xs => by
      simp only [Poly.maxNZ]
      exact ⟨(fun h => by cases hxs : Poly.maxNZ xs <;> rw [hxs] at h <;> cases h),
        (fun h => absurd (h 0) (Nat.succ_ne_zero x))⟩

theorem Poly.maxNZ_spec : ∀ (p : List Nat) {m : Nat}, Poly.maxNZ p = some m →
    0 < p.getD m 0 ∧ ∀ j, m < j → p.getD j 0 = 0
  | [], _, h => by cases h
  | 0 :: xs, _, h => by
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
  | (x + 1) :: xs, _, h => by
      simp only [Poly.maxNZ] at h
      cases hxs : Poly.maxNZ xs with
      | none =>
          rw [hxs] at h; cases h
          have h0 := (Poly.maxNZ_none_iff xs).mp hxs
          exact ⟨Nat.zero_lt_succ x, fun j hj => by cases j with | zero => cases hj | succ j' => exact h0 j'⟩
      | some k =>
          rw [hxs] at h; cases h
          obtain ⟨hpos, hgt⟩ := Poly.maxNZ_spec xs hxs
          exact ⟨hpos, fun j hj => by cases j with | zero => cases hj | succ j' => exact hgt j' (by omega)⟩

theorem Poly.maxNZ_some_of_isZero_false (p : List Nat) (h : Poly.isZero p = false) :
    ∃ m, Poly.maxNZ p = some m := by
  cases hm : Poly.maxNZ p with
  | some m => exact ⟨m, rfl⟩
  | none =>
      have hz := (Poly.isZero_iff p).mpr ((Poly.maxNZ_none_iff p).mp hm)
      rw [hz] at h; cases h

theorem PolyEq.refl (p : List Nat) : PolyEq p p := fun _ => rfl
theorem PolyEq.symm {p q : List Nat} (h : PolyEq p q) : PolyEq q p := fun i => (h i).symm
theorem PolyEq.trans {p q r : List Nat} (h1 : PolyEq p q) (h2 : PolyEq q r) : PolyEq p r :=
  fun i => (h1 i).trans (h2 i)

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

theorem PolyEq.shift_zero (p : List Nat) : PolyEq (Poly.shift 0 p) p := fun _ => rfl

theorem PolyEq.shift_add_shift (k1 k2 : Nat) (p : List Nat) :
    PolyEq (Poly.shift k1 (Poly.shift k2 p)) (Poly.shift (k1 + k2) p) := fun i => by
  simp only [Poly.getD_shift]
  by_cases h1 : i < k1
  · have h12 : i < k1 + k2 := by omega
    simp [h1, h12]
  · by_cases h2 : i - k1 < k2
    · have h12 : i < k1 + k2 := by omega
      simp [h1, h2, h12]
    · have h12 : ¬ (i < k1 + k2) := by omega
      simp [h1, h2, h12, Nat.sub_sub]

theorem PolyEq.shift_add (k : Nat) (p q : List Nat) :
    PolyEq (Poly.shift k (Poly.add p q)) (Poly.add (Poly.shift k p) (Poly.shift k q)) := fun i => by
  simp only [Poly.getD_shift, Poly.getD_add]
  by_cases h : i < k <;> simp [h]

theorem PolyEq.shift_nil (k : Nat) : PolyEq (Poly.shift k []) [] := fun i => by
  rw [Poly.getD_shift]; split <;> rfl

theorem PolyEq.shift {k : Nat} {p q : List Nat} (h : PolyEq p q) :
    PolyEq (Poly.shift k p) (Poly.shift k q) := fun i => by
  rw [Poly.getD_shift, Poly.getD_shift]; split; rfl; exact h _

theorem PolyLt.congr {p1 p2 q1 q2 : List Nat}
    (hp : PolyEq p1 p2) (hq : PolyEq q1 q2) (h : PolyLt p1 q1) : PolyLt p2 q2 := by
  obtain ⟨k, hlt, heq⟩ := h
  exact ⟨k, by rw [← hp k, ← hq k]; exact hlt, fun j hj => by rw [← hp j, ← hq j]; exact heq j hj⟩

theorem PolyLt.trans {p q r : List Nat} (h1 : PolyLt p q) (h2 : PolyLt q r) : PolyLt p r := by
  obtain ⟨k1, hlt1, heq1⟩ := h1
  obtain ⟨k2, hlt2, heq2⟩ := h2
  rcases Nat.lt_trichotomy k1 k2 with h | rfl | h
  · exact ⟨k2, by rw [heq1 k2 h]; exact hlt2, fun j hj => (heq1 j (Nat.lt_trans h hj)).trans (heq2 j hj)⟩
  · exact ⟨k1, Nat.lt_trans hlt1 hlt2, fun j hj => (heq1 j hj).trans (heq2 j hj)⟩
  · exact ⟨k1, by rw [← heq2 k1 h]; exact hlt1, fun j hj => (heq1 j hj).trans (heq2 j (Nat.lt_trans h hj))⟩

theorem PolyLt.add_right {p q : List Nat} (r : List Nat) (h : PolyLt p q) :
    PolyLt (Poly.add p r) (Poly.add q r) := by
  obtain ⟨k, hlt, heq⟩ := h
  exact ⟨k, by rw [Poly.getD_add, Poly.getD_add]; omega,
    fun j hj => by rw [Poly.getD_add, Poly.getD_add, heq j hj]⟩

theorem PolyLt.add_left (r : List Nat) {p q : List Nat} (h : PolyLt p q) :
    PolyLt (Poly.add r p) (Poly.add r q) :=
  (h.add_right r).congr (PolyEq.add_comm _ _) (PolyEq.add_comm _ _)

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
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact .inl (h1.trans h2)
  · exact .inl (h1.congr (PolyEq.refl p) h2)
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

theorem PolyLe.zero_le (p : List Nat) : PolyLe [] p := by
  cases hz : Poly.isZero p with
  | true => exact .inr (fun i => ((Poly.isZero_iff p).mp hz i).symm)
  | false =>
      obtain ⟨m, hm⟩ := Poly.maxNZ_some_of_isZero_false p hz
      obtain ⟨hpos, hgt⟩ := Poly.maxNZ_spec p hm
      exact .inl ⟨m, hpos, fun j hj => (hgt j hj).symm⟩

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

theorem PolyLt.add_le_lt {p1 p2 q1 q2 : List Nat} (h1 : PolyLe p1 q1) (h2 : PolyLt p2 q2) :
    PolyLt (Poly.add p1 p2) (Poly.add q1 q2) :=
  PolyLt.lt_of_le_of_lt (h1.add_right p2) (h2.add_left q1)

theorem PolyLe.shift {k : Nat} {p q : List Nat} (h : PolyLe p q) :
    PolyLe (Poly.shift k p) (Poly.shift k q) := by
  rcases h with h | h
  · exact .inl (h.shift k)
  · exact .inr h.shift

theorem PolyLe.le_shift_of_le {k1 k2 : Nat} (hk : k1 ≤ k2) (p : List Nat) :
    PolyLe (Poly.shift k1 p) (Poly.shift k2 p) := by
  by_cases heq : k1 = k2
  · subst heq; exact PolyLe.refl _
  · cases hz : Poly.isZero p with
    | true =>
        refine .inr fun i => ?_
        have h0 := (Poly.isZero_iff p).mp hz
        simp only [Poly.getD_shift]; split <;> split <;> simp only [h0]
    | false =>
        obtain ⟨m, hm⟩ := Poly.maxNZ_some_of_isZero_false p hz
        obtain ⟨hpos, hgt⟩ := Poly.maxNZ_spec p hm
        refine .inl ⟨k2 + m, ?_, fun j hj => ?_⟩
        · simp only [Poly.getD_shift]
          have h2 : ¬ (k2 + m < k2) := by omega
          have h1 : ¬ (k2 + m < k1) := by omega
          simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
          rw [hgt (k2 + m - k1) (by omega)]; exact hpos
        · simp only [Poly.getD_shift]
          have h2 : ¬ (j < k2) := by omega
          have h1 : ¬ (j < k1) := by omega
          simp only [h1, h2, ↓reduceIte]
          rw [hgt (j - k1) (by omega), hgt (j - k2) (by omega)]

/-- Key `distL` inequality: `2·p + q + 1 < ω·(p + q) + 2` for ALL ordinals `p, q < ω^ω`. -/
theorem Poly.distL_lt (p q : List Nat) :
    PolyLt (Poly.add (Poly.add p p) (Poly.add q [1]))
      (Poly.add (Poly.shift 1 (Poly.add p q)) [2]) := by
  cases hz : Poly.isZero (Poly.add p q) with
  | true =>
      have h0 := (Poly.isZero_iff _).mp hz
      have hp0 : ∀ i, p.getD i 0 = 0 := fun i => by have := h0 i; rw [Poly.getD_add] at this; omega
      have hq0 : ∀ i, q.getD i 0 = 0 := fun i => by have := h0 i; rw [Poly.getD_add] at this; omega
      refine ⟨0, ?_, fun j hj => ?_⟩
      · simp only [Poly.getD_add, Poly.getD_shift, hp0, hq0]; decide
      · cases j with
        | zero => omega
        | succ j' =>
            simp only [Poly.getD_add, Poly.getD_shift, hp0, hq0]
            have h1 : ([1] : List Nat).getD (j' + 1) 0 = 0 := rfl
            have h2 : ([2] : List Nat).getD (j' + 1) 0 = 0 := rfl
            rw [h1, h2]; split <;> simp only [Nat.add_zero]
  | false =>
      obtain ⟨m, hm⟩ := Poly.maxNZ_some_of_isZero_false (Poly.add p q) hz
      obtain ⟨hpos, hgt⟩ := Poly.maxNZ_spec (Poly.add p q) hm
      have hp_gt : ∀ j, m < j → p.getD j 0 = 0 := fun j hj => by
        have := hgt j hj; rw [Poly.getD_add] at this; omega
      have hq_gt : ∀ j, m < j → q.getD j 0 = 0 := fun j hj => by
        have := hgt j hj; rw [Poly.getD_add] at this; omega
      refine ⟨m + 1, ?_, fun j hj => ?_⟩
      · simp only [Poly.getD_add, Poly.getD_shift]
        have hn : ¬ (m + 1 < 1) := by omega
        simp only [hn, ↓reduceIte, Nat.add_sub_cancel]
        rw [hp_gt (m + 1) (by omega), hq_gt (m + 1) (by omega)]
        have h1 : ([1] : List Nat).getD (m + 1) 0 = 0 := rfl
        have h2 : ([2] : List Nat).getD (m + 1) 0 = 0 := rfl
        rw [h1, h2]
        rw [Poly.getD_add] at hpos
        omega
      · simp only [Poly.getD_add, Poly.getD_shift]
        have hn : ¬ (j < 1) := by omega
        simp only [hn, ↓reduceIte]
        rw [hp_gt j (by omega), hq_gt j (by omega)]
        rw [hp_gt (j - 1) (by omega), hq_gt (j - 1) (by omega)]
        cases j with
        | zero => omega
        | succ _ => rfl

/-- `PolyLt` is constructively well-founded (`< ω^ω`). -/
private theorem poly_bound_of_lt {n : Nat} {p q : List Nat}
    (hp : PolyBound n p) (h : PolyLt q p) : PolyBound n q := by
  obtain ⟨k, hlt, heq⟩ := h
  intro j hj
  by_cases hkj : k < j
  · exact (heq j hkj).trans (hp j hj)
  · have hkn : n ≤ k := by omega
    rw [hp k hkn] at hlt; omega

private theorem poly_acc_step {n : Nat}
    (ih_n : ∀ r : List Nat, PolyBound n r → Acc PolyLt r) :
    ∀ (m : Nat) (p : List Nat), PolyBound (n + 1) p → p.getD n 0 = m → Acc PolyLt p := by
  intro m
  refine Nat.lt_wfRel.wf.induction (C := fun m => ∀ p, PolyBound (n + 1) p → p.getD n 0 = m → Acc PolyLt p)
    m fun m ihm => ?_
  have hlo : ∀ r : List Nat, Acc PolyLt r →
      ∀ p : List Nat, PolyBound (n + 1) p → p.getD n 0 = m → p.take n = r → Acc PolyLt p := by
    intro r hr
    induction hr with
    | intro r _ ihr =>
        intro p hp hpm htake
        refine Acc.intro p fun q hqp => ?_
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
        · rw [hp k hnk] at hk; exact absurd hk (Nat.not_lt_zero _)
  intro p hp hpm
  refine hlo (p.take n) (ih_n (p.take n) (fun j hj => ?_)) p hp hpm rfl
  rw [list_getD_take, if_neg (Nat.not_lt_of_ge hj)]

private theorem poly_acc_of_bound : ∀ (n : Nat) (p : List Nat), PolyBound n p → Acc PolyLt p
  | 0, p, hp =>
      Acc.intro p (fun _ ⟨k, hk, _⟩ => by rw [hp k (Nat.zero_le k)] at hk; exact absurd hk (Nat.not_lt_zero _))
  | n + 1, p, hp => poly_acc_step (poly_acc_of_bound n) (p.getD n 0) p hp rfl

theorem polyLt_wf : WellFounded PolyLt :=
  ⟨fun p => poly_acc_of_bound p.length p (fun _ hj => list_getD_eq_zero_of_ge p hj)⟩

end CoPDotSimp

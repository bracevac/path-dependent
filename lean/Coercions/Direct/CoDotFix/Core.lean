import Coercions.FC.DotMNF.Structural

/-!
# CoDot-Fix Core: recursive coercions, productivity guard, views, and `Step`
-/

namespace CoDotFix

open FCdot (Kind Sig BVar Rename Label)
open DotMNF (Ty Path)

/-! ## 1. Coercions with recursion depth `n` -/

inductive Co : Sig → Nat → Type where
  | id : Co s n
  | top : Co s n
  | bot : Co s n
  | seq : Co s n → Co s n → Co s n
  | unfold : Co s n
  | fold : Co s n
  | andL : Co s n → Co s n
  | andR : Co s n → Co s n
  | pair : Co s n → Co s n → Co s n
  | fld : Label → Co s n → Co s n
  | typ : Label → Co s n → Co s n → Co s n
  | all : Co s n → Co (s,x) n → Co s n
  | up : BVar s .var → Label → Co s n → Co s n
  | down : BVar s .var → Label → Co s n → Co s n
  /-- Tier 2: `boxDown x A k c : S <: x.A` from `k : Γ(x) <: {A : L..U}` and `c : S <: L`;
  seals the view lazily instead of applying `c` (it guards `cvar`s like `pair`). -/
  | boxDown : BVar s .var → Label → Co s n → Co s n → Co s n
  | cvar : Fin n → Co s n
  | fix : Co s (n + 1) → Co s n

def Co.rename : Co s1 n → Rename s1 s2 → Co s2 n
  | .id, _ => .id
  | .top, _ => .top
  | .bot, _ => .bot
  | .seq c d, ρ => .seq (c.rename ρ) (d.rename ρ)
  | .unfold, _ => .unfold
  | .fold, _ => .fold
  | .andL c, ρ => .andL (c.rename ρ)
  | .andR c, ρ => .andR (c.rename ρ)
  | .pair c d, ρ => .pair (c.rename ρ) (d.rename ρ)
  | .fld a c, ρ => .fld a (c.rename ρ)
  | .typ A c d, ρ => .typ A (c.rename ρ) (d.rename ρ)
  | .all c d, ρ => .all (c.rename ρ) (d.rename ρ.lift)
  | .up x A k, ρ => .up (ρ.var x) A (k.rename ρ)
  | .down x A k, ρ => .down (ρ.var x) A (k.rename ρ)
  | .boxDown x A k c, ρ => .boxDown (ρ.var x) A (k.rename ρ) (c.rename ρ)
  | .cvar i, _ => .cvar i
  | .fix c, ρ => .fix (c.rename ρ)

def Co.weaken (c : Co s n) : Co (s,x) n := c.rename Rename.succ

def Co.crename : Co s n1 → (Fin n1 → Fin n2) → Co s n2
  | .id, _ => .id
  | .top, _ => .top
  | .bot, _ => .bot
  | .seq c d, f => .seq (c.crename f) (d.crename f)
  | .unfold, _ => .unfold
  | .fold, _ => .fold
  | .andL c, f => .andL (c.crename f)
  | .andR c, f => .andR (c.crename f)
  | .pair c d, f => .pair (c.crename f) (d.crename f)
  | .fld a c, f => .fld a (c.crename f)
  | .typ A c d, f => .typ A (c.crename f) (d.crename f)
  | .all c d, f => .all (c.crename f) (d.crename f)
  | .up x A k, f => .up x A (k.crename f)
  | .down x A k, f => .down x A (k.crename f)
  | .boxDown x A k c, f => .boxDown x A (k.crename f) (c.crename f)
  | .cvar i, f => .cvar (f i)
  | .fix c, f => .fix (c.crename (Fin.cases 0 (fun j => (f j).succ)))

def Co.cweaken (c : Co s n) : Co s (n + 1) := c.crename Fin.succ

def Co.csubstCo : Co s n1 → (Fin n1 → Co s n2) → Co s n2
  | .id, _ => .id
  | .top, _ => .top
  | .bot, _ => .bot
  | .seq c d, f => .seq (c.csubstCo f) (d.csubstCo f)
  | .unfold, _ => .unfold
  | .fold, _ => .fold
  | .andL c, f => .andL (c.csubstCo f)
  | .andR c, f => .andR (c.csubstCo f)
  | .pair c d, f => .pair (c.csubstCo f) (d.csubstCo f)
  | .fld a c, f => .fld a (c.csubstCo f)
  | .typ A c d, f => .typ A (c.csubstCo f) (d.csubstCo f)
  | .all c d, f => .all (c.csubstCo f) (d.csubstCo (fun i => (f i).weaken))
  | .up x A k, f => .up x A (k.csubstCo f)
  | .down x A k, f => .down x A (k.csubstCo f)
  | .boxDown x A k c, f => .boxDown x A (k.csubstCo f) (c.csubstCo f)
  | .cvar i, f => f i
  | .fix c, f => .fix (c.csubstCo (Fin.cases (.cvar 0) (fun j => (f j).cweaken)))

def Co.subst0 (c : Co s (n + 1)) (e : Co s n) : Co s n :=
  c.csubstCo (Fin.cases e (fun j => .cvar j))

/-! ## 2. Productivity guard & bare-receiver discipline -/

def liftCoerced (bare : BVar s .var → Bool) : BVar (s,x) .var → Bool
  | .here => false
  | .there y => bare y

/-- Runtime purity (no `typ`, no `cvar`, no `fix`). -/
def PureK0 : Co s n → Bool
  | .id | .top | .bot | .unfold | .fold => true
  | .seq c d | .pair c d | .all c d => PureK0 c && PureK0 d
  | .andL c | .andR c | .fld _ c | .up _ _ c | .down _ _ c => PureK0 c
  | .typ _ _ _ | .cvar _ | .fix _ | .boxDown _ _ _ _ => false

/-- Static receiver purity under `b`: `PureK0` AND every receiver is bare under `b`. -/
def PureK (b : BVar s .var → Bool) : Co s n → Bool
  | .id | .top | .bot | .unfold | .fold => true
  | .seq c d | .pair c d => PureK b c && PureK b d
  | .andL c | .andR c | .fld _ c => PureK b c
  | .all c d => PureK b c && PureK (liftCoerced b) d
  | .up x _ k | .down x _ k => b x && PureK b k
  | .typ _ _ _ | .cvar _ | .fix _ | .boxDown _ _ _ _ => false

mutual
def ProdSpine (b : BVar s .var → Bool) : Co s n → Bool
  | .id | .top | .bot | .unfold | .fold => true
  | .cvar _ | .andL _ | .andR _ | .typ _ _ _ | .up _ _ _ => false
  | .seq c d => ProdSpine b c && ProdSpine b d
  | .pair c d => ProdPair b c && ProdPair b d
  | .fld _ c => ProdValid b c
  | .all c d => ProdValid b c && ProdValid (liftCoerced b) d
  | .down x _ k => b x && PureK b k
  | .boxDown x _ k c => b x && (PureK b k && ProdPair b c)
  | .fix c => ProdSpine b c

def ProdPair (b : BVar s .var → Bool) : Co s n → Bool
  | .id | .top | .bot | .unfold | .fold | .cvar _ => true
  | .andL _ | .andR _ | .typ _ _ _ | .up _ _ _ => false
  | .seq c d | .pair c d => ProdPair b c && ProdPair b d
  | .fld _ c => ProdValid b c
  | .all c d => ProdValid b c && ProdValid (liftCoerced b) d
  | .down x _ k => b x && PureK b k
  | .boxDown x _ k c => b x && (PureK b k && ProdPair b c)
  | .fix c => ProdSpine b c

def ProdValid (b : BVar s .var → Bool) : Co s n → Bool
  | .id | .top | .bot | .unfold | .fold | .cvar _ => true
  | .seq c d | .pair c d | .typ _ c d | .boxDown _ _ c d => ProdValid b c && ProdValid b d
  | .andL c | .andR c | .fld _ c | .up _ _ c | .down _ _ c => ProdValid b c
  | .all c d => ProdValid b c && ProdValid (liftCoerced b) d
  | .fix c => ProdSpine b c
end

/- Runtime spine safety (no `bare` predicate; used in `Step.fix` and termination). -/
mutual
def SpineSafe : Co s n → Bool
  | .id | .top | .bot | .unfold | .fold => true
  | .cvar _ | .andL _ | .andR _ | .typ _ _ _ | .up _ _ _ => false
  | .seq c d => SpineSafe c && SpineSafe d
  | .pair c d => UnderPair c && UnderPair d
  | .fld _ c => ValidCo c
  | .all c d => ValidCo c && ValidCo d
  | .down _ _ k => PureK0 k
  | .boxDown _ _ k c => PureK0 k && UnderPair c
  | .fix c => SpineSafe c

def UnderPair : Co s n → Bool
  | .id | .top | .bot | .unfold | .fold | .cvar _ => true
  | .andL _ | .andR _ | .typ _ _ _ | .up _ _ _ => false
  | .seq c d | .pair c d => UnderPair c && UnderPair d
  | .fld _ c => ValidCo c
  | .all c d => ValidCo c && ValidCo d
  | .down _ _ k => PureK0 k
  | .boxDown _ _ k c => PureK0 k && UnderPair c
  | .fix c => SpineSafe c

def ValidCo : Co s n → Bool
  | .id | .top | .bot | .unfold | .fold | .cvar _ => true
  | .seq c d | .pair c d | .typ _ c d | .boxDown _ _ c d => ValidCo c && ValidCo d
  | .andL c | .andR c | .fld _ c | .up _ _ c | .down _ _ c => ValidCo c
  | .all c d => ValidCo c && ValidCo d
  | .fix c => SpineSafe c
end

theorem band_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

theorem PureK_imp_PureK0 : ∀ {s n} {b : BVar s .var → Bool} (c : Co s n),
    PureK b c = true → PureK0 c = true
  | _, _, _, .id, _ | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _ => rfl
  | _, _, _, .seq c d, h | _, _, _, .pair c d, h | _, _, _, .all c d, h => by
      simp only [PureK, Bool.and_eq_true] at h
      exact band_intro (PureK_imp_PureK0 c h.1) (PureK_imp_PureK0 d h.2)
  | _, _, _, .andL c, h | _, _, _, .andR c, h | _, _, _, .fld _ c, h => PureK_imp_PureK0 c h
  | _, _, _, .up _ _ k, h | _, _, _, .down _ _ k, h => by
      simp only [PureK, Bool.and_eq_true] at h; exact PureK_imp_PureK0 k h.2
  | _, _, _, .typ _ _ _, h | _, _, _, .cvar _, h | _, _, _, .fix _, h
  | _, _, _, .boxDown _ _ _ _, h => by simp [PureK] at h

theorem PureK0_rename : ∀ {s1 s2 n} (c : Co s1 n) (ρ : Rename s1 s2),
    PureK0 (c.rename ρ) = PureK0 c
  | _, _, _, .seq c d, ρ | _, _, _, .pair c d, ρ => by
      simp only [Co.rename, PureK0, PureK0_rename c ρ, PureK0_rename d ρ]
  | _, _, _, .all c d, ρ => by
      simp only [Co.rename, PureK0, PureK0_rename c ρ, PureK0_rename d ρ.lift]
  | _, _, _, .andL c, ρ | _, _, _, .andR c, ρ | _, _, _, .fld _ c, ρ
  | _, _, _, .up _ _ c, ρ | _, _, _, .down _ _ c, ρ => by
      simp only [Co.rename, PureK0, PureK0_rename c ρ]
  | _, _, _, .id, _ | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _
  | _, _, _, .typ _ _ _, _ | _, _, _, .cvar _, _ | _, _, _, .fix _, _
  | _, _, _, .boxDown _ _ _ _, _ => rfl

theorem PureK0_crename : ∀ {s n1 n2} (c : Co s n1) (f : Fin n1 → Fin n2),
    PureK0 (c.crename f) = PureK0 c
  | _, _, _, .seq c d, f | _, _, _, .pair c d, f | _, _, _, .all c d, f => by
      simp only [Co.crename, PureK0, PureK0_crename c f, PureK0_crename d f]
  | _, _, _, .andL c, f | _, _, _, .andR c, f | _, _, _, .fld _ c, f
  | _, _, _, .up _ _ c, f | _, _, _, .down _ _ c, f => by
      simp only [Co.crename, PureK0, PureK0_crename c f]
  | _, _, _, .id, _ | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _
  | _, _, _, .typ _ _ _, _ | _, _, _, .cvar _, _ | _, _, _, .fix _, _
  | _, _, _, .boxDown _ _ _ _, _ => rfl

theorem PureK0_csubstCo : ∀ {s n1 n2} (c : Co s n1) (f : Fin n1 → Co s n2),
    PureK0 c = true → PureK0 (c.csubstCo f) = true
  | _, _, _, .seq c d, f, h | _, _, _, .pair c d, f, h => by
      simp only [PureK0, Bool.and_eq_true] at h
      exact band_intro (PureK0_csubstCo c f h.1) (PureK0_csubstCo d f h.2)
  | _, _, _, .all c d, f, h => by
      simp only [PureK0, Bool.and_eq_true] at h
      exact band_intro (PureK0_csubstCo c f h.1) (PureK0_csubstCo d _ h.2)
  | _, _, _, .andL c, f, h | _, _, _, .andR c, f, h | _, _, _, .fld _ c, f, h
  | _, _, _, .up _ _ c, f, h | _, _, _, .down _ _ c, f, h => PureK0_csubstCo c f h
  | _, _, _, .typ _ _ _, _, h | _, _, _, .cvar _, _, h | _, _, _, .fix _, _, h
  | _, _, _, .boxDown _ _ _ _, _, h => by simp [PureK0] at h
  | _, _, _, .id, _, _ | _, _, _, .top, _, _ | _, _, _, .bot, _, _ | _, _, _, .unfold, _, _ | _, _, _, .fold, _, _ => rfl

theorem PureK0_imp_ValidCo : ∀ {s n} (c : Co s n), PureK0 c = true → ValidCo c = true
  | _, _, .seq c d, h | _, _, .pair c d, h | _, _, .all c d, h => by
      simp only [PureK0, Bool.and_eq_true] at h
      exact band_intro (PureK0_imp_ValidCo c h.1) (PureK0_imp_ValidCo d h.2)
  | _, _, .andL c, h | _, _, .andR c, h | _, _, .fld _ c, h
  | _, _, .up _ _ c, h | _, _, .down _ _ c, h => PureK0_imp_ValidCo c h
  | _, _, .typ _ _ _, h | _, _, .cvar _, h | _, _, .fix _, h | _, _, .boxDown _ _ _ _, h => by
      simp [PureK0] at h
  | _, _, .id, _ | _, _, .top, _ | _, _, .bot, _ | _, _, .unfold, _ | _, _, .fold, _ => rfl

theorem SpineSafe_imp_UnderPair : ∀ {s n} (c : Co s n), SpineSafe c = true → UnderPair c = true
  | _, _, .id, _ | _, _, .top, _ | _, _, .bot, _ | _, _, .unfold, _ | _, _, .fold, _ => rfl
  | _, _, .cvar _, h | _, _, .andL _, h | _, _, .andR _, h | _, _, .typ _ _ _, h
  | _, _, .up _ _ _, h => by simp [SpineSafe] at h
  | _, _, .seq c d, h => by
      simp only [SpineSafe, Bool.and_eq_true] at h
      exact band_intro (SpineSafe_imp_UnderPair c h.1) (SpineSafe_imp_UnderPair d h.2)
  | _, _, .pair _ _, h | _, _, .fld _ _, h | _, _, .all _ _, h
  | _, _, .down _ _ _, h | _, _, .boxDown _ _ _ _, h | _, _, .fix _, h => h

theorem UnderPair_imp_ValidCo : ∀ {s n} (c : Co s n), UnderPair c = true → ValidCo c = true
  | _, _, .id, _ | _, _, .top, _ | _, _, .bot, _ | _, _, .unfold, _ | _, _, .fold, _ | _, _, .cvar _, _ => rfl
  | _, _, .andL _, h | _, _, .andR _, h | _, _, .typ _ _ _, h | _, _, .up _ _ _, h => by
      simp [UnderPair] at h
  | _, _, .seq c d, h | _, _, .pair c d, h => by
      simp only [UnderPair, Bool.and_eq_true] at h
      exact band_intro (UnderPair_imp_ValidCo c h.1) (UnderPair_imp_ValidCo d h.2)
  | _, _, .fld _ _, h | _, _, .all _ _, h | _, _, .fix _, h => h
  | _, _, .down _ _ k, h => PureK0_imp_ValidCo k h
  | _, _, .boxDown _ _ k c, h => by
      simp only [UnderPair, Bool.and_eq_true] at h
      exact band_intro (PureK0_imp_ValidCo k h.1) (UnderPair_imp_ValidCo c h.2)

mutual
theorem SpineSafe_rename : ∀ {s1 s2 n} (c : Co s1 n) (ρ : Rename s1 s2),
    SpineSafe (c.rename ρ) = SpineSafe c
  | _, _, _, .seq c d, ρ => by simp only [Co.rename, SpineSafe, SpineSafe_rename c ρ, SpineSafe_rename d ρ]
  | _, _, _, .pair c d, ρ => by simp only [Co.rename, SpineSafe, UnderPair_rename c ρ, UnderPair_rename d ρ]
  | _, _, _, .fld _ c, ρ => by simp only [Co.rename, SpineSafe, ValidCo_rename c ρ]
  | _, _, _, .all c d, ρ => by simp only [Co.rename, SpineSafe, ValidCo_rename c ρ, ValidCo_rename d ρ.lift]
  | _, _, _, .down _ _ k, ρ => by simp only [Co.rename, SpineSafe, PureK0_rename]
  | _, _, _, .boxDown _ _ k c, ρ => by
      simp only [Co.rename, SpineSafe, PureK0_rename, UnderPair_rename c ρ]
  | _, _, _, .fix c, ρ => by simp only [Co.rename, SpineSafe, SpineSafe_rename c ρ]
  | _, _, _, .id, _ | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _
  | _, _, _, .cvar _, _ | _, _, _, .andL _, _ | _, _, _, .andR _, _ | _, _, _, .typ _ _ _, _
  | _, _, _, .up _ _ _, _ => rfl

theorem UnderPair_rename : ∀ {s1 s2 n} (c : Co s1 n) (ρ : Rename s1 s2),
    UnderPair (c.rename ρ) = UnderPair c
  | _, _, _, .seq c d, ρ | _, _, _, .pair c d, ρ => by
      simp only [Co.rename, UnderPair, UnderPair_rename c ρ, UnderPair_rename d ρ]
  | _, _, _, .fld _ c, ρ => by simp only [Co.rename, UnderPair, ValidCo_rename c ρ]
  | _, _, _, .all c d, ρ => by simp only [Co.rename, UnderPair, ValidCo_rename c ρ, ValidCo_rename d ρ.lift]
  | _, _, _, .down _ _ k, ρ => by simp only [Co.rename, UnderPair, PureK0_rename]
  | _, _, _, .boxDown _ _ k c, ρ => by
      simp only [Co.rename, UnderPair, PureK0_rename, UnderPair_rename c ρ]
  | _, _, _, .fix c, ρ => by simp only [Co.rename, UnderPair, SpineSafe_rename c ρ]
  | _, _, _, .id, _ | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _
  | _, _, _, .cvar _, _ | _, _, _, .andL _, _ | _, _, _, .andR _, _ | _, _, _, .typ _ _ _, _
  | _, _, _, .up _ _ _, _ => rfl

theorem ValidCo_rename : ∀ {s1 s2 n} (c : Co s1 n) (ρ : Rename s1 s2),
    ValidCo (c.rename ρ) = ValidCo c
  | _, _, _, .seq c d, ρ | _, _, _, .pair c d, ρ | _, _, _, .typ _ c d, ρ
  | _, _, _, .boxDown _ _ c d, ρ => by
      simp only [Co.rename, ValidCo, ValidCo_rename c ρ, ValidCo_rename d ρ]
  | _, _, _, .andL c, ρ | _, _, _, .andR c, ρ | _, _, _, .fld _ c, ρ
  | _, _, _, .up _ _ c, ρ | _, _, _, .down _ _ c, ρ => by
      simp only [Co.rename, ValidCo, ValidCo_rename c ρ]
  | _, _, _, .all c d, ρ => by simp only [Co.rename, ValidCo, ValidCo_rename c ρ, ValidCo_rename d ρ.lift]
  | _, _, _, .fix c, ρ => by simp only [Co.rename, ValidCo, SpineSafe_rename c ρ]
  | _, _, _, .id, _ | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _
  | _, _, _, .cvar _, _ => rfl
end

mutual
theorem SpineSafe_crename : ∀ {s n1 n2} (c : Co s n1) (f : Fin n1 → Fin n2),
    SpineSafe (c.crename f) = SpineSafe c
  | _, _, _, .seq c d, f => by simp only [Co.crename, SpineSafe, SpineSafe_crename c f, SpineSafe_crename d f]
  | _, _, _, .pair c d, f => by simp only [Co.crename, SpineSafe, UnderPair_crename c f, UnderPair_crename d f]
  | _, _, _, .fld _ c, f => by simp only [Co.crename, SpineSafe, ValidCo_crename c f]
  | _, _, _, .all c d, f => by simp only [Co.crename, SpineSafe, ValidCo_crename c f, ValidCo_crename d f]
  | _, _, _, .down _ _ k, f => by simp only [Co.crename, SpineSafe, PureK0_crename]
  | _, _, _, .boxDown _ _ k c, f => by
      simp only [Co.crename, SpineSafe, PureK0_crename, UnderPair_crename c f]
  | _, _, _, .fix c, f => by simp only [Co.crename, SpineSafe, SpineSafe_crename c]
  | _, _, _, .id, _ | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _
  | _, _, _, .cvar _, _ | _, _, _, .andL _, _ | _, _, _, .andR _, _ | _, _, _, .typ _ _ _, _
  | _, _, _, .up _ _ _, _ => rfl

theorem UnderPair_crename : ∀ {s n1 n2} (c : Co s n1) (f : Fin n1 → Fin n2),
    UnderPair (c.crename f) = UnderPair c
  | _, _, _, .seq c d, f | _, _, _, .pair c d, f => by
      simp only [Co.crename, UnderPair, UnderPair_crename c f, UnderPair_crename d f]
  | _, _, _, .fld _ c, f => by simp only [Co.crename, UnderPair, ValidCo_crename c f]
  | _, _, _, .all c d, f => by simp only [Co.crename, UnderPair, ValidCo_crename c f, ValidCo_crename d f]
  | _, _, _, .down _ _ k, f => by simp only [Co.crename, UnderPair, PureK0_crename]
  | _, _, _, .boxDown _ _ k c, f => by
      simp only [Co.crename, UnderPair, PureK0_crename, UnderPair_crename c f]
  | _, _, _, .fix c, f => by simp only [Co.crename, UnderPair, SpineSafe_crename c]
  | _, _, _, .id, _ | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _
  | _, _, _, .cvar _, _ | _, _, _, .andL _, _ | _, _, _, .andR _, _ | _, _, _, .typ _ _ _, _
  | _, _, _, .up _ _ _, _ => rfl

theorem ValidCo_crename : ∀ {s n1 n2} (c : Co s n1) (f : Fin n1 → Fin n2),
    ValidCo (c.crename f) = ValidCo c
  | _, _, _, .seq c d, f | _, _, _, .pair c d, f | _, _, _, .typ _ c d, f
  | _, _, _, .boxDown _ _ c d, f => by
      simp only [Co.crename, ValidCo, ValidCo_crename c f, ValidCo_crename d f]
  | _, _, _, .andL c, f | _, _, _, .andR c, f | _, _, _, .fld _ c, f
  | _, _, _, .up _ _ c, f | _, _, _, .down _ _ c, f => by
      simp only [Co.crename, ValidCo, ValidCo_crename c f]
  | _, _, _, .all c d, f => by simp only [Co.crename, ValidCo, ValidCo_crename c f, ValidCo_crename d f]
  | _, _, _, .fix c, f => by simp only [Co.crename, ValidCo, SpineSafe_crename c]
  | _, _, _, .id, _ | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _
  | _, _, _, .cvar _, _ => rfl
end

mutual
theorem SpineSafe_csubstCo : ∀ {s n1 n2} (c : Co s n1) (f : Fin n1 → Co s n2),
    SpineSafe c = true → (∀ i, UnderPair (f i) = true) → SpineSafe (c.csubstCo f) = true
  | _, _, _, .id, _, _, _ | _, _, _, .top, _, _, _ | _, _, _, .bot, _, _, _
  | _, _, _, .unfold, _, _, _ | _, _, _, .fold, _, _, _ => rfl
  | _, _, _, .cvar _, _, hc, _ | _, _, _, .andL _, _, hc, _
  | _, _, _, .andR _, _, hc, _ | _, _, _, .typ _ _ _, _, hc, _
  | _, _, _, .up _ _ _, _, hc, _ => by simp [SpineSafe] at hc
  | _, _, _, .seq c d, f, hc, hf => by
      simp only [SpineSafe, Bool.and_eq_true] at hc
      exact band_intro (SpineSafe_csubstCo c f hc.1 hf) (SpineSafe_csubstCo d f hc.2 hf)
  | _, _, _, .pair c d, f, hc, hf => by
      simp only [SpineSafe, Bool.and_eq_true] at hc
      exact band_intro (UnderPair_csubstCo c f hc.1 hf) (UnderPair_csubstCo d f hc.2 hf)
  | _, _, _, .fld _ c, f, hc, hf => ValidCo_csubstCo c f hc hf
  | _, _, _, .all c d, f, hc, hf => by
      simp only [SpineSafe, Bool.and_eq_true] at hc
      exact band_intro (ValidCo_csubstCo c f hc.1 hf)
        (ValidCo_csubstCo d _ hc.2 (fun i => by rw [Co.weaken, UnderPair_rename]; exact hf i))
  | _, _, _, .down _ _ k, f, hc, _ => PureK0_csubstCo k f hc
  | _, _, _, .boxDown _ _ k c, f, hc, hf => by
      simp only [SpineSafe, Bool.and_eq_true] at hc
      exact band_intro (PureK0_csubstCo k f hc.1) (UnderPair_csubstCo c f hc.2 hf)
  | _, _, _, .fix c, f, hc, hf => by
      refine SpineSafe_csubstCo c _ hc (fun i => ?_)
      cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [Fin.cases_succ, Co.cweaken, UnderPair_crename]; exact hf j

theorem UnderPair_csubstCo : ∀ {s n1 n2} (c : Co s n1) (f : Fin n1 → Co s n2),
    UnderPair c = true → (∀ i, UnderPair (f i) = true) → UnderPair (c.csubstCo f) = true
  | _, _, _, .id, _, _, _ | _, _, _, .top, _, _, _ | _, _, _, .bot, _, _, _
  | _, _, _, .unfold, _, _, _ | _, _, _, .fold, _, _, _ => rfl
  | _, _, _, .cvar i, _, _, hf => hf i
  | _, _, _, .andL _, _, hc, _ | _, _, _, .andR _, _, hc, _ | _, _, _, .typ _ _ _, _, hc, _
  | _, _, _, .up _ _ _, _, hc, _ => by
      simp [UnderPair] at hc
  | _, _, _, .seq c d, f, hc, hf | _, _, _, .pair c d, f, hc, hf => by
      simp only [UnderPair, Bool.and_eq_true] at hc
      exact band_intro (UnderPair_csubstCo c f hc.1 hf) (UnderPair_csubstCo d f hc.2 hf)
  | _, _, _, .fld _ c, f, hc, hf => ValidCo_csubstCo c f hc hf
  | _, _, _, .all c d, f, hc, hf => by
      simp only [UnderPair, Bool.and_eq_true] at hc
      exact band_intro (ValidCo_csubstCo c f hc.1 hf)
        (ValidCo_csubstCo d _ hc.2 (fun i => by rw [Co.weaken, UnderPair_rename]; exact hf i))
  | _, _, _, .down _ _ k, f, hc, _ => PureK0_csubstCo k f hc
  | _, _, _, .boxDown _ _ k c, f, hc, hf => by
      simp only [UnderPair, Bool.and_eq_true] at hc
      exact band_intro (PureK0_csubstCo k f hc.1) (UnderPair_csubstCo c f hc.2 hf)
  | _, _, _, .fix c, f, hc, hf => by
      refine SpineSafe_csubstCo c _ hc (fun i => ?_)
      cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [Fin.cases_succ, Co.cweaken, UnderPair_crename]; exact hf j

theorem ValidCo_csubstCo : ∀ {s n1 n2} (c : Co s n1) (f : Fin n1 → Co s n2),
    ValidCo c = true → (∀ i, UnderPair (f i) = true) → ValidCo (c.csubstCo f) = true
  | _, _, _, .id, _, _, _ | _, _, _, .top, _, _, _ | _, _, _, .bot, _, _, _
  | _, _, _, .unfold, _, _, _ | _, _, _, .fold, _, _, _ => rfl
  | _, _, _, .cvar i, f, _, hf => UnderPair_imp_ValidCo (f i) (hf i)
  | _, _, _, .seq c d, f, hc, hf | _, _, _, .pair c d, f, hc, hf | _, _, _, .typ _ c d, f, hc, hf
  | _, _, _, .boxDown _ _ c d, f, hc, hf => by
      simp only [ValidCo, Bool.and_eq_true] at hc
      exact band_intro (ValidCo_csubstCo c f hc.1 hf) (ValidCo_csubstCo d f hc.2 hf)
  | _, _, _, .andL c, f, hc, hf | _, _, _, .andR c, f, hc, hf | _, _, _, .fld _ c, f, hc, hf
  | _, _, _, .up _ _ c, f, hc, hf | _, _, _, .down _ _ c, f, hc, hf => ValidCo_csubstCo c f hc hf
  | _, _, _, .all c d, f, hc, hf => by
      simp only [ValidCo, Bool.and_eq_true] at hc
      exact band_intro (ValidCo_csubstCo c f hc.1 hf)
        (ValidCo_csubstCo d _ hc.2 (fun i => by rw [Co.weaken, UnderPair_rename]; exact hf i))
  | _, _, _, .fix c, f, hc, hf => by
      refine SpineSafe_csubstCo c _ hc (fun i => ?_)
      cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [Fin.cases_succ, Co.cweaken, UnderPair_crename]; exact hf j
end

theorem SpineSafe_subst0 {c : Co s (n + 1)} (hc : SpineSafe c = true) :
    SpineSafe (c.subst0 (.fix c)) = true := by
  refine SpineSafe_csubstCo c _ hc (fun i => ?_)
  cases i using Fin.cases with
  | zero => exact hc
  | succ _ => rfl

mutual
theorem ProdSpine_imp_SpineSafe : ∀ {s n} {b : BVar s .var → Bool} (c : Co s n),
    ProdSpine b c = true → SpineSafe c = true
  | _, _, _, .id, _ | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _ => rfl
  | _, _, _, .cvar _, h | _, _, _, .andL _, h | _, _, _, .andR _, h | _, _, _, .typ _ _ _, h
  | _, _, _, .up _ _ _, h => by
      simp [ProdSpine] at h
  | _, _, _, .seq c d, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (ProdSpine_imp_SpineSafe c h.1) (ProdSpine_imp_SpineSafe d h.2)
  | _, _, _, .pair c d, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (ProdPair_imp_UnderPair c h.1) (ProdPair_imp_UnderPair d h.2)
  | _, _, _, .fld _ c, h => ProdValid_imp_ValidCo c h
  | _, _, _, .all c d, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (ProdValid_imp_ValidCo c h.1) (ProdValid_imp_ValidCo d h.2)
  | _, _, _, .down _ _ k, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h; exact PureK_imp_PureK0 k h.2
  | _, _, _, .boxDown _ _ k c, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (PureK_imp_PureK0 k h.2.1) (ProdPair_imp_UnderPair c h.2.2)
  | _, _, _, .fix c, h => ProdSpine_imp_SpineSafe c h

theorem ProdPair_imp_UnderPair : ∀ {s n} {b : BVar s .var → Bool} (c : Co s n),
    ProdPair b c = true → UnderPair c = true
  | _, _, _, .id, _ | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _
  | _, _, _, .cvar _, _ => rfl
  | _, _, _, .andL _, h | _, _, _, .andR _, h | _, _, _, .typ _ _ _, h | _, _, _, .up _ _ _, h => by
      simp [ProdPair] at h
  | _, _, _, .seq c d, h | _, _, _, .pair c d, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro (ProdPair_imp_UnderPair c h.1) (ProdPair_imp_UnderPair d h.2)
  | _, _, _, .fld _ c, h => ProdValid_imp_ValidCo c h
  | _, _, _, .all c d, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro (ProdValid_imp_ValidCo c h.1) (ProdValid_imp_ValidCo d h.2)
  | _, _, _, .down _ _ k, h => by
      simp only [ProdPair, Bool.and_eq_true] at h; exact PureK_imp_PureK0 k h.2
  | _, _, _, .boxDown _ _ k c, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro (PureK_imp_PureK0 k h.2.1) (ProdPair_imp_UnderPair c h.2.2)
  | _, _, _, .fix c, h => ProdSpine_imp_SpineSafe c h

theorem ProdValid_imp_ValidCo : ∀ {s n} {b : BVar s .var → Bool} (c : Co s n),
    ProdValid b c = true → ValidCo c = true
  | _, _, _, .id, _ | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _
  | _, _, _, .cvar _, _ => rfl
  | _, _, _, .seq c d, h | _, _, _, .pair c d, h | _, _, _, .typ _ c d, h | _, _, _, .all c d, h
  | _, _, _, .boxDown _ _ c d, h => by
      simp only [ProdValid, Bool.and_eq_true] at h
      exact band_intro (ProdValid_imp_ValidCo c h.1) (ProdValid_imp_ValidCo d h.2)
  | _, _, _, .andL c, h | _, _, _, .andR c, h | _, _, _, .fld _ c, h
  | _, _, _, .up _ _ c, h | _, _, _, .down _ _ c, h => ProdValid_imp_ValidCo c h
  | _, _, _, .fix c, h => ProdSpine_imp_SpineSafe c h
end

theorem PureK_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {ρ : Rename s1 s2}, (∀ x, b1 x = true → b2 (ρ.var x) = true) →
    (c : Co s1 n) → PureK b1 c = true → PureK b2 (c.rename ρ) = true
  | _, _, _, _, _, _, _, .id, _ | _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, _, .fold, _ => rfl
  | _, _, _, _, _, _, hb, .seq c d, h | _, _, _, _, _, _, hb, .pair c d, h => by
      simp only [PureK, Bool.and_eq_true] at h
      exact band_intro (PureK_rename hb c h.1) (PureK_rename hb d h.2)
  | _, _, _, _, _, _, hb, .andL c, h | _, _, _, _, _, _, hb, .andR c, h
  | _, _, _, _, _, _, hb, .fld _ c, h => PureK_rename hb c h
  | _, _, _, _, _, _, hb, .all c d, h => by
      simp only [PureK, Bool.and_eq_true] at h
      refine band_intro (PureK_rename hb c h.1) (PureK_rename (fun x hx => ?_) d h.2)
      cases x with | here => simp [liftCoerced] at hx | there y => exact hb y hx
  | _, _, _, _, _, _, hb, .up x _ k, h | _, _, _, _, _, _, hb, .down x _ k, h => by
      simp only [PureK, Bool.and_eq_true] at h
      exact band_intro (hb x h.1) (PureK_rename hb k h.2)
  | _, _, _, _, _, _, _, .typ _ _ _, h | _, _, _, _, _, _, _, .cvar _, h
  | _, _, _, _, _, _, _, .fix _, h | _, _, _, _, _, _, _, .boxDown _ _ _ _, h => by simp [PureK] at h

theorem PureK_crename : ∀ {s n1 n2} {b : BVar s .var → Bool} (c : Co s n1) (f : Fin n1 → Fin n2),
    PureK b c = true → PureK b (c.crename f) = true
  | _, _, _, _, .id, _, _ | _, _, _, _, .top, _, _ | _, _, _, _, .bot, _, _
  | _, _, _, _, .unfold, _, _ | _, _, _, _, .fold, _, _ => rfl
  | _, _, _, _, .seq c d, f, h | _, _, _, _, .pair c d, f, h | _, _, _, _, .all c d, f, h => by
      simp only [PureK, Bool.and_eq_true] at h
      exact band_intro (PureK_crename c f h.1) (PureK_crename d f h.2)
  | _, _, _, _, .andL c, f, h | _, _, _, _, .andR c, f, h | _, _, _, _, .fld _ c, f, h =>
      PureK_crename c f h
  | _, _, _, _, .up _ _ k, f, h | _, _, _, _, .down _ _ k, f, h => by
      simp only [PureK, Bool.and_eq_true] at h
      exact band_intro h.1 (PureK_crename k f h.2)
  | _, _, _, _, .typ _ _ _, _, h | _, _, _, _, .cvar _, _, h | _, _, _, _, .fix _, _, h
  | _, _, _, _, .boxDown _ _ _ _, _, h => by
      simp [PureK] at h

theorem PureK_csubstCo : ∀ {s n1 n2} {b : BVar s .var → Bool} (c : Co s n1) (f : Fin n1 → Co s n2),
    PureK b c = true → PureK b (c.csubstCo f) = true
  | _, _, _, _, .id, _, _ | _, _, _, _, .top, _, _ | _, _, _, _, .bot, _, _
  | _, _, _, _, .unfold, _, _ | _, _, _, _, .fold, _, _ => rfl
  | _, _, _, _, .seq c d, f, h | _, _, _, _, .pair c d, f, h => by
      simp only [PureK, Bool.and_eq_true] at h
      exact band_intro (PureK_csubstCo c f h.1) (PureK_csubstCo d f h.2)
  | _, _, _, _, .all c d, f, h => by
      simp only [PureK, Bool.and_eq_true] at h
      exact band_intro (PureK_csubstCo c f h.1) (PureK_csubstCo d _ h.2)
  | _, _, _, _, .andL c, f, h | _, _, _, _, .andR c, f, h | _, _, _, _, .fld _ c, f, h =>
      PureK_csubstCo c f h
  | _, _, _, _, .up _ _ k, f, h | _, _, _, _, .down _ _ k, f, h => by
      simp only [PureK, Bool.and_eq_true] at h
      exact band_intro h.1 (PureK_csubstCo k f h.2)
  | _, _, _, _, .typ _ _ _, _, h | _, _, _, _, .cvar _, _, h | _, _, _, _, .fix _, _, h
  | _, _, _, _, .boxDown _ _ _ _, _, h => by
      simp [PureK] at h

theorem PureK_imp_ProdValid : ∀ {s n} {b : BVar s .var → Bool} (c : Co s n),
    PureK b c = true → ProdValid b c = true
  | _, _, _, .id, _ | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _ => rfl
  | _, _, _, .seq c d, h | _, _, _, .pair c d, h | _, _, _, .all c d, h => by
      simp only [PureK, Bool.and_eq_true] at h
      exact band_intro (PureK_imp_ProdValid c h.1) (PureK_imp_ProdValid d h.2)
  | _, _, _, .andL c, h | _, _, _, .andR c, h | _, _, _, .fld _ c, h => PureK_imp_ProdValid c h
  | _, _, _, .up _ _ k, h | _, _, _, .down _ _ k, h => by
      simp only [PureK, Bool.and_eq_true] at h; exact PureK_imp_ProdValid k h.2
  | _, _, _, .typ _ _ _, h | _, _, _, .cvar _, h | _, _, _, .fix _, h
  | _, _, _, .boxDown _ _ _ _, h => by simp [PureK] at h

theorem ProdPair_imp_ProdValid : ∀ {s n} {b : BVar s .var → Bool} (c : Co s n),
    ProdPair b c = true → ProdValid b c = true
  | _, _, _, .id, _ | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _
  | _, _, _, .cvar _, _ => rfl
  | _, _, _, .andL _, h | _, _, _, .andR _, h | _, _, _, .typ _ _ _, h | _, _, _, .up _ _ _, h => by
      simp [ProdPair] at h
  | _, _, _, .seq c d, h | _, _, _, .pair c d, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro (ProdPair_imp_ProdValid c h.1) (ProdPair_imp_ProdValid d h.2)
  | _, _, _, .fld _ _, h | _, _, _, .all _ _, h | _, _, _, .fix _, h => h
  | _, _, _, .down _ _ k, h => by
      simp only [ProdPair, Bool.and_eq_true] at h; exact PureK_imp_ProdValid k h.2
  | _, _, _, .boxDown _ _ k c, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro (PureK_imp_ProdValid k h.2.1) (ProdPair_imp_ProdValid c h.2.2)

mutual
theorem ProdSpine_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {ρ : Rename s1 s2}, (∀ x, b1 x = true → b2 (ρ.var x) = true) →
    (c : Co s1 n) → ProdSpine b1 c = true → ProdSpine b2 (c.rename ρ) = true
  | _, _, _, _, _, _, _, .id, _ | _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, _, .fold, _ => rfl
  | _, _, _, _, _, _, _, .cvar _, h | _, _, _, _, _, _, _, .andL _, h
  | _, _, _, _, _, _, _, .andR _, h | _, _, _, _, _, _, _, .typ _ _ _, h
  | _, _, _, _, _, _, _, .up _ _ _, h => by simp [ProdSpine] at h
  | _, _, _, _, _, _, hb, .seq c d, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (ProdSpine_rename hb c h.1) (ProdSpine_rename hb d h.2)
  | _, _, _, _, _, _, hb, .pair c d, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (ProdPair_rename hb c h.1) (ProdPair_rename hb d h.2)
  | _, _, _, _, _, _, hb, .fld _ c, h => ProdValid_rename hb c h
  | _, _, _, _, _, _, hb, .all c d, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      refine band_intro (ProdValid_rename hb c h.1) (ProdValid_rename (fun x hx => ?_) d h.2)
      cases x with | here => simp [liftCoerced] at hx | there y => exact hb y hx
  | _, _, _, _, _, _, hb, .down x _ k, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (hb x h.1) (PureK_rename hb k h.2)
  | _, _, _, _, _, _, hb, .boxDown x _ k c, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (hb x h.1) (band_intro (PureK_rename hb k h.2.1) (ProdPair_rename hb c h.2.2))
  | _, _, _, _, _, _, hb, .fix c, h => ProdSpine_rename hb c h

theorem ProdPair_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {ρ : Rename s1 s2}, (∀ x, b1 x = true → b2 (ρ.var x) = true) →
    (c : Co s1 n) → ProdPair b1 c = true → ProdPair b2 (c.rename ρ) = true
  | _, _, _, _, _, _, _, .id, _ | _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, _, .fold, _ | _, _, _, _, _, _, _, .cvar _, _ => rfl
  | _, _, _, _, _, _, _, .andL _, h | _, _, _, _, _, _, _, .andR _, h
  | _, _, _, _, _, _, _, .typ _ _ _, h | _, _, _, _, _, _, _, .up _ _ _, h => by simp [ProdPair] at h
  | _, _, _, _, _, _, hb, .seq c d, h | _, _, _, _, _, _, hb, .pair c d, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro (ProdPair_rename hb c h.1) (ProdPair_rename hb d h.2)
  | _, _, _, _, _, _, hb, .fld _ c, h => ProdValid_rename hb c h
  | _, _, _, _, _, _, hb, .all c d, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      refine band_intro (ProdValid_rename hb c h.1) (ProdValid_rename (fun x hx => ?_) d h.2)
      cases x with | here => simp [liftCoerced] at hx | there y => exact hb y hx
  | _, _, _, _, _, _, hb, .down x _ k, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro (hb x h.1) (PureK_rename hb k h.2)
  | _, _, _, _, _, _, hb, .boxDown x _ k c, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro (hb x h.1) (band_intro (PureK_rename hb k h.2.1) (ProdPair_rename hb c h.2.2))
  | _, _, _, _, _, _, hb, .fix c, h => ProdSpine_rename hb c h

theorem ProdValid_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {ρ : Rename s1 s2}, (∀ x, b1 x = true → b2 (ρ.var x) = true) →
    (c : Co s1 n) → ProdValid b1 c = true → ProdValid b2 (c.rename ρ) = true
  | _, _, _, _, _, _, _, .id, _ | _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, _, .fold, _ | _, _, _, _, _, _, _, .cvar _, _ => rfl
  | _, _, _, _, _, _, hb, .seq c d, h | _, _, _, _, _, _, hb, .pair c d, h
  | _, _, _, _, _, _, hb, .typ _ c d, h | _, _, _, _, _, _, hb, .boxDown _ _ c d, h => by
      simp only [ProdValid, Bool.and_eq_true] at h
      exact band_intro (ProdValid_rename hb c h.1) (ProdValid_rename hb d h.2)
  | _, _, _, _, _, _, hb, .andL c, h | _, _, _, _, _, _, hb, .andR c, h
  | _, _, _, _, _, _, hb, .fld _ c, h | _, _, _, _, _, _, hb, .up _ _ c, h
  | _, _, _, _, _, _, hb, .down _ _ c, h => ProdValid_rename hb c h
  | _, _, _, _, _, _, hb, .all c d, h => by
      simp only [ProdValid, Bool.and_eq_true] at h
      refine band_intro (ProdValid_rename hb c h.1) (ProdValid_rename (fun x hx => ?_) d h.2)
      cases x with | here => simp [liftCoerced] at hx | there y => exact hb y hx
  | _, _, _, _, _, _, hb, .fix c, h => ProdSpine_rename hb c h
end

mutual
theorem ProdSpine_crename : ∀ {s n1 n2} {b : BVar s .var → Bool} (c : Co s n1) (f : Fin n1 → Fin n2),
    ProdSpine b c = true → ProdSpine b (c.crename f) = true
  | _, _, _, _, .id, _, _ | _, _, _, _, .top, _, _ | _, _, _, _, .bot, _, _
  | _, _, _, _, .unfold, _, _ | _, _, _, _, .fold, _, _ => rfl
  | _, _, _, _, .cvar _, _, h | _, _, _, _, .andL _, _, h
  | _, _, _, _, .andR _, _, h | _, _, _, _, .typ _ _ _, _, h
  | _, _, _, _, .up _ _ _, _, h => by simp [ProdSpine] at h
  | _, _, _, _, .seq c d, f, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (ProdSpine_crename c f h.1) (ProdSpine_crename d f h.2)
  | _, _, _, _, .pair c d, f, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (ProdPair_crename c f h.1) (ProdPair_crename d f h.2)
  | _, _, _, _, .fld _ c, f, h => ProdValid_crename c f h
  | _, _, _, _, .all c d, f, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (ProdValid_crename c f h.1) (ProdValid_crename d f h.2)
  | _, _, _, _, .down _ _ k, f, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro h.1 (PureK_crename k f h.2)
  | _, _, _, _, .boxDown _ _ k c, f, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro h.1 (band_intro (PureK_crename k f h.2.1) (ProdPair_crename c f h.2.2))
  | _, _, _, _, .fix c, _, h => ProdSpine_crename c _ h

theorem ProdPair_crename : ∀ {s n1 n2} {b : BVar s .var → Bool} (c : Co s n1) (f : Fin n1 → Fin n2),
    ProdPair b c = true → ProdPair b (c.crename f) = true
  | _, _, _, _, .id, _, _ | _, _, _, _, .top, _, _ | _, _, _, _, .bot, _, _
  | _, _, _, _, .unfold, _, _ | _, _, _, _, .fold, _, _ | _, _, _, _, .cvar _, _, _ => rfl
  | _, _, _, _, .andL _, _, h | _, _, _, _, .andR _, _, h | _, _, _, _, .typ _ _ _, _, h
  | _, _, _, _, .up _ _ _, _, h => by
      simp [ProdPair] at h
  | _, _, _, _, .seq c d, f, h | _, _, _, _, .pair c d, f, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro (ProdPair_crename c f h.1) (ProdPair_crename d f h.2)
  | _, _, _, _, .fld _ c, f, h => ProdValid_crename c f h
  | _, _, _, _, .all c d, f, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro (ProdValid_crename c f h.1) (ProdValid_crename d f h.2)
  | _, _, _, _, .down _ _ k, f, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro h.1 (PureK_crename k f h.2)
  | _, _, _, _, .boxDown _ _ k c, f, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro h.1 (band_intro (PureK_crename k f h.2.1) (ProdPair_crename c f h.2.2))
  | _, _, _, _, .fix c, _, h => ProdSpine_crename c _ h

theorem ProdValid_crename : ∀ {s n1 n2} {b : BVar s .var → Bool} (c : Co s n1) (f : Fin n1 → Fin n2),
    ProdValid b c = true → ProdValid b (c.crename f) = true
  | _, _, _, _, .id, _, _ | _, _, _, _, .top, _, _ | _, _, _, _, .bot, _, _
  | _, _, _, _, .unfold, _, _ | _, _, _, _, .fold, _, _ | _, _, _, _, .cvar _, _, _ => rfl
  | _, _, _, _, .seq c d, f, h | _, _, _, _, .pair c d, f, h
  | _, _, _, _, .typ _ c d, f, h | _, _, _, _, .all c d, f, h
  | _, _, _, _, .boxDown _ _ c d, f, h => by
      simp only [ProdValid, Bool.and_eq_true] at h
      exact band_intro (ProdValid_crename c f h.1) (ProdValid_crename d f h.2)
  | _, _, _, _, .andL c, f, h | _, _, _, _, .andR c, f, h | _, _, _, _, .fld _ c, f, h
  | _, _, _, _, .up _ _ c, f, h | _, _, _, _, .down _ _ c, f, h => ProdValid_crename c f h
  | _, _, _, _, .fix c, _, h => ProdSpine_crename c _ h
end

mutual
theorem ProdSpine_csubstCo : ∀ {s n1 n2} {b : BVar s .var → Bool} (c : Co s n1) (f : Fin n1 → Co s n2),
    ProdSpine b c = true → (∀ i, ProdPair b (f i) = true) → ProdSpine b (c.csubstCo f) = true
  | _, _, _, _, .id, _, _, _ | _, _, _, _, .top, _, _, _ | _, _, _, _, .bot, _, _, _
  | _, _, _, _, .unfold, _, _, _ | _, _, _, _, .fold, _, _, _ => rfl
  | _, _, _, _, .cvar _, _, hc, _ | _, _, _, _, .andL _, _, hc, _
  | _, _, _, _, .andR _, _, hc, _ | _, _, _, _, .typ _ _ _, _, hc, _
  | _, _, _, _, .up _ _ _, _, hc, _ => by simp [ProdSpine] at hc
  | _, _, _, _, .seq c d, f, hc, hf => by
      simp only [ProdSpine, Bool.and_eq_true] at hc
      exact band_intro (ProdSpine_csubstCo c f hc.1 hf) (ProdSpine_csubstCo d f hc.2 hf)
  | _, _, _, _, .pair c d, f, hc, hf => by
      simp only [ProdSpine, Bool.and_eq_true] at hc
      exact band_intro (ProdPair_csubstCo c f hc.1 hf) (ProdPair_csubstCo d f hc.2 hf)
  | _, _, _, _, .fld _ c, f, hc, hf => ProdValid_csubstCo c f hc hf
  | _, _, _, _, .all c d, f, hc, hf => by
      simp only [ProdSpine, Bool.and_eq_true] at hc
      exact band_intro (ProdValid_csubstCo c f hc.1 hf)
        (ProdValid_csubstCo d _ hc.2 (fun i => ProdPair_rename (fun _ hx => hx) (f i) (hf i)))
  | _, _, _, _, .down _ _ k, f, hc, _ => by
      simp only [ProdSpine, Bool.and_eq_true] at hc
      exact band_intro hc.1 (PureK_csubstCo k f hc.2)
  | _, _, _, _, .boxDown _ _ k c, f, hc, hf => by
      simp only [ProdSpine, Bool.and_eq_true] at hc
      exact band_intro hc.1 (band_intro (PureK_csubstCo k f hc.2.1) (ProdPair_csubstCo c f hc.2.2 hf))
  | _, _, _, _, .fix c, f, hc, hf => by
      refine ProdSpine_csubstCo c _ hc (fun i => ?_)
      cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [Fin.cases_succ, Co.cweaken]; exact ProdPair_crename (f j) _ (hf j)

theorem ProdPair_csubstCo : ∀ {s n1 n2} {b : BVar s .var → Bool} (c : Co s n1) (f : Fin n1 → Co s n2),
    ProdPair b c = true → (∀ i, ProdPair b (f i) = true) → ProdPair b (c.csubstCo f) = true
  | _, _, _, _, .id, _, _, _ | _, _, _, _, .top, _, _, _ | _, _, _, _, .bot, _, _, _
  | _, _, _, _, .unfold, _, _, _ | _, _, _, _, .fold, _, _, _ => rfl
  | _, _, _, _, .cvar i, _, _, hf => hf i
  | _, _, _, _, .andL _, _, hc, _ | _, _, _, _, .andR _, _, hc, _ | _, _, _, _, .typ _ _ _, _, hc, _
  | _, _, _, _, .up _ _ _, _, hc, _ => by
      simp [ProdPair] at hc
  | _, _, _, _, .seq c d, f, hc, hf | _, _, _, _, .pair c d, f, hc, hf => by
      simp only [ProdPair, Bool.and_eq_true] at hc
      exact band_intro (ProdPair_csubstCo c f hc.1 hf) (ProdPair_csubstCo d f hc.2 hf)
  | _, _, _, _, .fld _ c, f, hc, hf => ProdValid_csubstCo c f hc hf
  | _, _, _, _, .all c d, f, hc, hf => by
      simp only [ProdPair, Bool.and_eq_true] at hc
      exact band_intro (ProdValid_csubstCo c f hc.1 hf)
        (ProdValid_csubstCo d _ hc.2 (fun i => ProdPair_rename (fun _ hx => hx) (f i) (hf i)))
  | _, _, _, _, .down _ _ k, f, hc, _ => by
      simp only [ProdPair, Bool.and_eq_true] at hc
      exact band_intro hc.1 (PureK_csubstCo k f hc.2)
  | _, _, _, _, .boxDown _ _ k c, f, hc, hf => by
      simp only [ProdPair, Bool.and_eq_true] at hc
      exact band_intro hc.1 (band_intro (PureK_csubstCo k f hc.2.1) (ProdPair_csubstCo c f hc.2.2 hf))
  | _, _, _, _, .fix c, f, hc, hf => by
      refine ProdSpine_csubstCo c _ hc (fun i => ?_)
      cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [Fin.cases_succ, Co.cweaken]; exact ProdPair_crename (f j) _ (hf j)

theorem ProdValid_csubstCo : ∀ {s n1 n2} {b : BVar s .var → Bool} (c : Co s n1) (f : Fin n1 → Co s n2),
    ProdValid b c = true → (∀ i, ProdPair b (f i) = true) → ProdValid b (c.csubstCo f) = true
  | _, _, _, _, .id, _, _, _ | _, _, _, _, .top, _, _, _ | _, _, _, _, .bot, _, _, _
  | _, _, _, _, .unfold, _, _, _ | _, _, _, _, .fold, _, _, _ => rfl
  | _, _, _, _, .cvar i, f, _, hf => ProdPair_imp_ProdValid (f i) (hf i)
  | _, _, _, _, .seq c d, f, hc, hf | _, _, _, _, .pair c d, f, hc, hf
  | _, _, _, _, .typ _ c d, f, hc, hf | _, _, _, _, .boxDown _ _ c d, f, hc, hf => by
      simp only [ProdValid, Bool.and_eq_true] at hc
      exact band_intro (ProdValid_csubstCo c f hc.1 hf) (ProdValid_csubstCo d f hc.2 hf)
  | _, _, _, _, .andL c, f, hc, hf | _, _, _, _, .andR c, f, hc, hf | _, _, _, _, .fld _ c, f, hc, hf
  | _, _, _, _, .up _ _ c, f, hc, hf | _, _, _, _, .down _ _ c, f, hc, hf => ProdValid_csubstCo c f hc hf
  | _, _, _, _, .all c d, f, hc, hf => by
      simp only [ProdValid, Bool.and_eq_true] at hc
      exact band_intro (ProdValid_csubstCo c f hc.1 hf)
        (ProdValid_csubstCo d _ hc.2 (fun i => ProdPair_rename (fun _ hx => hx) (f i) (hf i)))
  | _, _, _, _, .fix c, f, hc, hf => by
      refine ProdSpine_csubstCo c _ hc (fun i => ?_)
      cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [Fin.cases_succ, Co.cweaken]; exact ProdPair_crename (f j) _ (hf j)
end

/-! ## 3. Contexts, CoTy, and CoSub (two-kind bare vs coerced variables) -/

structure Ctx (s : Sig) where
  lookup : BVar s .var → Ty s
  bare : BVar s .var → Bool

def Ctx.cons (Γ : Ctx s) (T : Ty s) (isBare : Bool := false) : Ctx (s,x) where
  lookup
    | .here => T.weaken
    | .there y => (Γ.lookup y).weaken
  bare
    | .here => isBare
    | .there y => Γ.bare y

abbrev CoEnv (s : Sig) (n : Nat) : Type := Fin n → Option (BVar s .var) × Ty s × Ty s

def CoEnv.empty : CoEnv s 0 := Fin.elim0

def CoEnv.cons (Φ : CoEnv s n) (e : Option (BVar s .var) × Ty s × Ty s) : CoEnv s (n + 1) :=
  Fin.cases e Φ

def CoEnv.rename (Φ : CoEnv s1 n) (ρ : Rename s1 s2) : CoEnv s2 n :=
  fun i => let (o, S, T) := Φ i; (o.map ρ.var, S.rename ρ, T.rename ρ)

def CoEnv.weaken (Φ : CoEnv s n) : CoEnv (s,x) n := Φ.rename Rename.succ

theorem CoEnv.weaken_rename (Φ : CoEnv s1 n) (ρ : Rename s1 s2) :
    Φ.weaken.rename ρ.lift = (Φ.rename ρ).weaken := by
  funext i
  simp only [CoEnv.weaken, CoEnv.rename]
  cases Φ i with
  | mk o' p =>
      cases p with
      | mk S' T' =>
          have ho : Option.map ρ.lift.var (Option.map (Rename.succ (k := .var)).var o') =
              Option.map (Rename.succ (k := .var)).var (Option.map ρ.var o') := by cases o' <;> rfl
          exact Prod.ext ho (Prod.ext (Ty.weaken_rename S' ρ) (Ty.weaken_rename T' ρ))

theorem CoEnv.cons_rename (Φ : CoEnv s1 n) (o : Option (BVar s1 .var)) (S T : Ty s1)
    (ρ : Rename s1 s2) :
    (Φ.cons (o, S, T)).rename ρ = (Φ.rename ρ).cons (o.map ρ.var, S.rename ρ, T.rename ρ) := by
  funext i; cases i using Fin.cases <;> rfl

inductive CoTy : {s : Sig} → {n : Nat} → Ctx s → CoEnv s n → Option (BVar s .var) →
    Co s n → Ty s → Ty s → Prop where
  | id : CoTy Γ Φ o .id S S
  | top : CoTy Γ Φ o .top S .top
  | bot : CoTy Γ Φ o .bot .bot T
  | seq : CoTy Γ Φ o c S T → CoTy Γ Φ o d T U → CoTy Γ Φ o (.seq c d) S U
  | unfold : CoTy Γ Φ (some x) .unfold (.mu T) (T.substVar x)
  | fold : CoTy Γ Φ (some x) .fold (T.substVar x) (.mu T)
  | andL : CoTy Γ Φ o c S T → CoTy Γ Φ o (.andL c) (.and S U) T
  | andR : CoTy Γ Φ o c U T → CoTy Γ Φ o (.andR c) (.and S U) T
  | pair : CoTy Γ Φ o c S T → CoTy Γ Φ o d S U → CoTy Γ Φ o (.pair c d) S (.and T U)
  | fld : CoTy Γ Φ none c T U → CoTy Γ Φ o (.fld a c) (.fld a T) (.fld a U)
  | typ : CoTy Γ Φ none c S2 S1 → CoTy Γ Φ none d T1 T2 →
      CoTy Γ Φ o (.typ A c d) (.typ A S1 T1) (.typ A S2 T2)
  | all : CoTy Γ Φ none c S2 S1 → CoTy (Γ.cons S2 false) Φ.weaken none d T1 T2 →
      CoTy Γ Φ o (.all c d) (.all S1 T1) (.all S2 T2)
  | up : CoTy Γ Φ (some x) k (Γ.lookup x) (.typ A S T) →
      CoTy Γ Φ o (.up x A k) (.sel (.var x) A) T
  | down : CoTy Γ Φ (some x) k (Γ.lookup x) (.typ A S T) →
      CoTy Γ Φ o (.down x A k) S (.sel (.var x) A)
  | boxDown : CoTy Γ Φ (some x) k (Γ.lookup x) (.typ A S T) → CoTy Γ Φ o c S' S →
      CoTy Γ Φ o (.boxDown x A k c) S' (.sel (.var x) A)
  | cvar : Φ i = (o', S, T) → (o' = none ∨ o' = o) → CoTy Γ Φ o (.cvar i) S T
  | fix : ProdSpine Γ.bare c = true →
      CoTy Γ (Φ.cons (o', S, T)) o' c S T → (o' = none ∨ o' = o) →
      CoTy Γ Φ o (.fix c) S T


/-! ## 4. Views, Evaluation `Step`, and Constructive Termination -/

def labels : Ty s → List Label
  | .typ A _ _ => [A]
  | .fld a _ => [a]
  | .and S T => labels S ++ labels T
  | _ => []

inductive Record : {s : Sig} → Ty s → Prop where
  | typ : Record (.typ A U U)
  | fld : Record (.fld a T)
  | and : Record S → Record T → (∀ ℓ, ℓ ∈ labels S → ℓ ∉ labels T) → Record (.and S T)

def member : Ty s → Label → Option (Ty s)
  | .typ B _ U, A => if A = B then some U else none
  | .and S T, A => (member T A).or (member S A)
  | _, _ => none

inductive Comp : {s : Sig} → Ty s → Ty s → Prop where
  | refl : Comp T T
  | left : Comp S C → Comp (.and S T) C
  | right : Comp T C → Comp (.and S T) C

def Ctx.WF (Γ : Ctx s) : Prop :=
  ∀ x, (∃ T0, Γ.lookup x = .mu T0 ∧ Record T0) ∨ (∃ S U, Γ.lookup x = .all S U)

def Ctx.Defines (Γ : Ctx s) (y : BVar s .var) (A : Label) : Prop :=
  ∃ T0 U, Γ.lookup y = .mu T0 ∧ member T0 A = some U

inductive Wrap (s : Sig) : Type where
  | fld : Label → Co s 0 → Wrap s
  | typ : Label → Co s 0 → Co s 0 → Wrap s
  | all : Co s 0 → Co (s,x) 0 → Wrap s
  | pair : Co s 0 → Co s 0 → Wrap s
  /-- Tier 2: the view was put into `y.A` by `boxDown`; `c` still has to be applied to read it
  back out (by `up`). -/
  | sealed : BVar s .var → Label → Co s 0 → Wrap s

structure View (s : Sig) where
  loc : BVar s .var
  ws : List (Wrap s)

inductive Ev (s : Sig) : Type where
  | ret : View s → Ev s
  | app : Ev s → Co s 0 → Ev s
  | up : Ev s → Label → Ev s → Ev s
  | down : Ev s → Label → Ev s → Ev s
  /-- Tier 2: `box e A c ev` evaluates the subject `e` and the evidence `ev`, then seals. -/
  | box : Ev s → Label → Co s 0 → Ev s → Ev s

def Ev.loc : Ev s → BVar s .var
  | .ret w => w.loc
  | .app e _ => e.loc
  | .up e _ _ => e.loc
  | .down e _ _ => e.loc
  | .box e _ _ _ => e.loc

inductive Step (D : BVar s .var → Label → Prop) : Ev s → Ev s → Prop where
  | appCtx : Step D e e' → Step D (.app e c) (.app e' c)
  | upSubj : Step D e e' → Step D (.up e A ev) (.up e' A ev)
  | upEv : Step D ev ev' → Step D (.up (.ret w) A ev) (.up (.ret w) A ev')
  | downSubj : Step D e e' → Step D (.down e A ev) (.down e' A ev)
  | downEv : Step D ev ev' → Step D (.down (.ret w) A ev) (.down (.ret w) A ev')
  | boxSubj : Step D e e' → Step D (.box e A c ev) (.box e' A c ev)
  | boxEv : Step D ev ev' → Step D (.box (.ret w) A c ev) (.box (.ret w) A c ev')
  | id : Step D (.app (.ret w) .id) (.ret w)
  /-- Tier 2: `top` clears the wrappers. -/
  | top : Step D (.app (.ret ⟨x, ws⟩) .top) (.ret ⟨x, []⟩)
  | unfold : Step D (.app (.ret w) .unfold) (.ret w)
  | fold : Step D (.app (.ret w) .fold) (.ret w)
  | seq : Step D (.app (.ret w) (.seq c d)) (.app (.app (.ret w) c) d)
  | andLPair :
      Step D (.app (.ret ⟨x, .pair c1 c2 :: ws⟩) (.andL c)) (.app (.app (.ret ⟨x, ws⟩) c1) c)
  | andLOther : (∀ c1 c2 ws', w.ws ≠ .pair c1 c2 :: ws') →
      Step D (.app (.ret w) (.andL c)) (.app (.ret w) c)
  | andRPair :
      Step D (.app (.ret ⟨x, .pair c1 c2 :: ws⟩) (.andR c)) (.app (.app (.ret ⟨x, ws⟩) c2) c)
  | andROther : (∀ c1 c2 ws', w.ws ≠ .pair c1 c2 :: ws') →
      Step D (.app (.ret w) (.andR c)) (.app (.ret w) c)
  | pair : Step D (.app (.ret ⟨x, ws⟩) (.pair c d)) (.ret ⟨x, .pair c d :: ws⟩)
  | fld : Step D (.app (.ret ⟨x, ws⟩) (.fld a c)) (.ret ⟨x, .fld a c :: ws⟩)
  | typ : Step D (.app (.ret ⟨x, ws⟩) (.typ A c d)) (.ret ⟨x, .typ A c d :: ws⟩)
  | all : Step D (.app (.ret ⟨x, ws⟩) (.all c d)) (.ret ⟨x, .all c d :: ws⟩)
  | upStart : Step D (.app (.ret w) (.up y A k)) (.up (.ret w) A (.app (.ret ⟨y, []⟩) k))
  | downStart : Step D (.app (.ret w) (.down y A k)) (.down (.ret w) A (.app (.ret ⟨y, []⟩) k))
  | upObj : D y A → (∀ c ws', w.ws ≠ .sealed y A c :: ws') →
      Step D (.up (.ret w) A (.ret ⟨y, []⟩)) (.ret w)
  /-- Tier 2: `up` on `y.A` unseals a view sealed at exactly `y.A`. -/
  | upSeal : Step D (.up (.ret ⟨x, .sealed y A c :: ws⟩) A (.ret ⟨y, []⟩)) (.app (.ret ⟨x, ws⟩) c)
  | boxStart : Step D (.app (.ret w) (.boxDown y A k c)) (.box (.ret w) A c (.app (.ret ⟨y, []⟩) k))
  | boxObj : D y A → Step D (.box (.ret ⟨x, ws⟩) A c (.ret ⟨y, []⟩)) (.ret ⟨x, .sealed y A c :: ws⟩)
  | boxTyp :
      Step D (.box (.ret w) A c (.ret ⟨y, .typ A c' d' :: ws⟩)) (.box (.ret w) A (.seq c c') (.ret ⟨y, ws⟩))
  | upTyp :
      Step D (.up (.ret w) A (.ret ⟨y, .typ A c d :: ws⟩)) (.app (.up (.ret w) A (.ret ⟨y, ws⟩)) d)
  | downObj : D y A → Step D (.down (.ret w) A (.ret ⟨y, []⟩)) (.ret w)
  | downTyp :
      Step D (.down (.ret w) A (.ret ⟨y, .typ A c d :: ws⟩))
        (.down (.app (.ret w) c) A (.ret ⟨y, ws⟩))
  | fix : SpineSafe c = true →
      Step D (.app (.ret w) (.fix c)) (.app (.ret w) (c.subst0 (.fix c)))


/-! ## 6. Unchanged `CoDot` views, canonical forms, preservation, and progress -/

inductive Res (Γ : Ctx s) (x : BVar s .var) : Ty s → Ty s → Prop where
  | mu : Res Γ x (.mu T) (T.substVar x)
  | sel : Γ.lookup y = .mu T0 → member T0 A = some U →
      Res Γ x (.sel (.var y) A) (U.substVar y)

inductive ResStar (Γ : Ctx s) (x : BVar s .var) : Ty s → Ty s → Prop where
  | refl : ResStar Γ x T T
  | head : Res Γ x S M → ResStar Γ x M T → ResStar Γ x S T

inductive WrapTy (Γ : Ctx s) (x : BVar s .var) : Wrap s → Ty s → Ty s → Prop where
  | fld : CoTy Γ CoEnv.empty none c T U → WrapTy Γ x (.fld a c) (.fld a T) (.fld a U)
  | typ : CoTy Γ CoEnv.empty none c S2 S1 → CoTy Γ CoEnv.empty none d T1 T2 →
      WrapTy Γ x (.typ A c d) (.typ A S1 T1) (.typ A S2 T2)
  | all : CoTy Γ CoEnv.empty none c S2 S1 →
      CoTy (Γ.cons S2 false) CoEnv.empty.weaken none d T1 T2 →
      WrapTy Γ x (.all c d) (.all S1 T1) (.all S2 T2)
  | pair : CoTy Γ CoEnv.empty (some x) c S T → CoTy Γ CoEnv.empty (some x) d S U →
      WrapTy Γ x (.pair c d) S (.and T U)

inductive VTy (Γ : Ctx s) : View s → Ty s → Prop where
  | self : ResStar Γ x T (Γ.lookup x) → VTy Γ ⟨x, []⟩ T
  | comp : Γ.lookup x = .mu T0 → Comp (T0.substVar x) C → ResStar Γ x T C →
      VTy Γ ⟨x, []⟩ T
  | wrap : VTy Γ ⟨x, ws⟩ S → WrapTy Γ x k S N → ResStar Γ x T N →
      VTy Γ ⟨x, k :: ws⟩ T
  /-- Tier 2: only raw views sit at types that resolve to `⊤`. -/
  | top : ResStar Γ x T .top → VTy Γ ⟨x, []⟩ T
  /-- Tier 2: a view sealed at `y.A`, where `y` defines `A = U`. -/
  | sealed : VTy Γ ⟨x, ws⟩ S → CoTy Γ CoEnv.empty (some x) c S (U.substVar y) →
      Γ.lookup y = .mu T0 → member T0 A = some U → ResStar Γ x T (.sel (.var y) A) →
      VTy Γ ⟨x, .sealed y A c :: ws⟩ T

inductive EvTy (Γ : Ctx s) : Ev s → Ty s → Prop where
  | ret : VTy Γ w T → EvTy Γ (.ret w) T
  | app : EvTy Γ e S → CoTy Γ CoEnv.empty (some e.loc) c S T → EvTy Γ (.app e c) T
  | up : EvTy Γ e (.sel (.var y) A) → EvTy Γ ev (.typ A S T) → ev.loc = y →
      EvTy Γ (.up e A ev) T
  | down : EvTy Γ e S → EvTy Γ ev (.typ A S T) → ev.loc = y →
      EvTy Γ (.down e A ev) (.sel (.var y) A)
  | box : EvTy Γ e S' → CoTy Γ CoEnv.empty (some e.loc) c S' S → EvTy Γ ev (.typ A S T) →
      ev.loc = y → EvTy Γ (.box e A c ev) (.sel (.var y) A)


end CoDotFix

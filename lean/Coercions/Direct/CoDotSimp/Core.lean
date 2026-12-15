import Coercions.FC.DotMNF.Structural

/-!
# CoDotSimp Core: direct `c ⟼ c'` coercion calculus with `in`/`out` and guarded `fix`

Eliminates `View`, `Wrap`, `Ev`, `Res`, `VTy`, `WrapTy`, `EvTy`, and the store parameter `D`
from `CoDotFix`. Coercions are snoc-lists `id | var x | c · e` reducing directly to coercions
under a single static typing judgment `CoTy Γ Φ o c src T`.
-/

namespace CoDotSimp

open FCdot (Kind Sig BVar Rename Label)
open DotMNF (Ty Path)

/-! ## 1. Coercion syntax (snoc-lists of atomic steps) -/

mutual

inductive Co : Sig → Nat → Type where
  | id : Co s n
  | var : BVar s .var → Co s n
  | snoc : Co s n → Elem s n → Co s n

inductive Elem : Sig → Nat → Type where
  | top : Elem s n
  | bot : Elem s n
  | unfold : Elem s n
  | fold : Elem s n
  | andL : Elem s n
  | andR : Elem s n
  | pair : Co s n → Co s n → Elem s n
  | fld : Label → Co s n → Elem s n
  | typ : Label → Co s n → Co s n → Elem s n
  | all : Co s n → Co (s,x) n → Elem s n
  | up : BVar s .var → Label → Co s n → Elem s n
  | dn : BVar s .var → Label → Co s n → Co s n → Elem s n
  | inC : BVar s .var → Label → Co s n → Elem s n
  | outC : BVar s .var → Label → Elem s n
  | cvar : Fin n → Elem s n
  | fix : Co s (n + 1) → Elem s n

end

/-- Single-step coercion `id · e`. -/
abbrev Co.one (e : Elem s n) : Co s n := .snoc .id e

/-- Meta-level coercion composition `c ; d` (defined for `d` with head `id`). -/
def Co.append (c : Co s n) : Co s n → Co s n
  | .id => c
  | .var x => .var x
  | .snoc d e => .snoc (c.append d) e

/-- Root variable of a grounded coercion, if any. -/
def Co.root : Co s n → Option (BVar s .var)
  | .id => none
  | .var x => some x
  | .snoc c _ => c.root

theorem Co.append_id (c : Co s n) : c.append .id = c := rfl

theorem Co.id_append : ∀ (c : Co s n), Co.id.append c = c
  | .id => rfl
  | .var _ => rfl
  | .snoc d _ => by simp only [Co.append, Co.id_append d]

theorem Co.append_assoc (c d : Co s n) : ∀ (k : Co s n),
    (c.append d).append k = c.append (d.append k)
  | .id => rfl
  | .var _ => rfl
  | .snoc k _ => by simp only [Co.append, Co.append_assoc c d k]

/-! ## 2. Variable renaming and coercion-variable substitution -/

mutual

def Co.rename : Co s1 n → Rename s1 s2 → Co s2 n
  | .id, _ => .id
  | .var x, ρ => .var (ρ.var x)
  | .snoc c e, ρ => .snoc (c.rename ρ) (e.rename ρ)

def Elem.rename : Elem s1 n → Rename s1 s2 → Elem s2 n
  | .top, _ => .top
  | .bot, _ => .bot
  | .unfold, _ => .unfold
  | .fold, _ => .fold
  | .andL, _ => .andL
  | .andR, _ => .andR
  | .pair c d, ρ => .pair (c.rename ρ) (d.rename ρ)
  | .fld a c, ρ => .fld a (c.rename ρ)
  | .typ A c d, ρ => .typ A (c.rename ρ) (d.rename ρ)
  | .all c d, ρ => .all (c.rename ρ) (d.rename ρ.lift)
  | .up x A k, ρ => .up (ρ.var x) A (k.rename ρ)
  | .dn x A k d, ρ => .dn (ρ.var x) A (k.rename ρ) (d.rename ρ)
  | .inC x A d, ρ => .inC (ρ.var x) A (d.rename ρ)
  | .outC x A, ρ => .outC (ρ.var x) A
  | .cvar i, _ => .cvar i
  | .fix body, ρ => .fix (body.rename ρ)

end

def Co.weaken (c : Co s n) : Co (s,x) n := c.rename Rename.succ

theorem Co.rename_append (c : Co s1 n) (ρ : Rename s1 s2) : ∀ (d : Co s1 n),
    (c.append d).rename ρ = (c.rename ρ).append (d.rename ρ)
  | .id => rfl
  | .var _ => rfl
  | .snoc d _ => by simp only [Co.append, Co.rename, Co.rename_append c ρ d]

mutual

def Co.crename : Co s n1 → (Fin n1 → Fin n2) → Co s n2
  | .id, _ => .id
  | .var x, _ => .var x
  | .snoc c e, f => .snoc (c.crename f) (e.crename f)

def Elem.crename : Elem s n1 → (Fin n1 → Fin n2) → Elem s n2
  | .top, _ => .top
  | .bot, _ => .bot
  | .unfold, _ => .unfold
  | .fold, _ => .fold
  | .andL, _ => .andL
  | .andR, _ => .andR
  | .pair c d, f => .pair (c.crename f) (d.crename f)
  | .fld a c, f => .fld a (c.crename f)
  | .typ A c d, f => .typ A (c.crename f) (d.crename f)
  | .all c d, f => .all (c.crename f) (d.crename f)
  | .up x A k, f => .up x A (k.crename f)
  | .dn x A k d, f => .dn x A (k.crename f) (d.crename f)
  | .inC x A d, f => .inC x A (d.crename f)
  | .outC x A, _ => .outC x A
  | .cvar i, f => .cvar (f i)
  | .fix body, f => .fix (body.crename (Fin.cases 0 (fun j => (f j).succ)))

end

def Co.cweaken (c : Co s n) : Co s (n + 1) := c.crename Fin.succ

mutual

def Co.csubstCo : Co s n1 → (Fin n1 → Co s n2) → Co s n2
  | .id, _ => .id
  | .var x, _ => .var x
  | .snoc c (.cvar i), f => (c.csubstCo f).append (f i)
  | .snoc c e, f => .snoc (c.csubstCo f) (e.csubstCo f)

def Elem.csubstCo : Elem s n1 → (Fin n1 → Co s n2) → Elem s n2
  | .top, _ => .top
  | .bot, _ => .bot
  | .unfold, _ => .unfold
  | .fold, _ => .fold
  | .andL, _ => .andL
  | .andR, _ => .andR
  | .pair c d, f => .pair (c.csubstCo f) (d.csubstCo f)
  | .fld a c, f => .fld a (c.csubstCo f)
  | .typ A c d, f => .typ A (c.csubstCo f) (d.csubstCo f)
  | .all c d, f => .all (c.csubstCo f) (d.csubstCo (fun i => (f i).weaken))
  | .up x A k, f => .up x A (k.csubstCo f)
  | .dn x A k d, f => .dn x A (k.csubstCo f) (d.csubstCo f)
  | .inC x A d, f => .inC x A (d.csubstCo f)
  | .outC x A, _ => .outC x A
  | .cvar _, _ => .top
  | .fix body, f => .fix (body.csubstCo (Fin.cases (.one (.cvar 0)) (fun j => (f j).cweaken)))

end

def Co.subst0 (body : Co s (n + 1)) (e : Co s n) : Co s n :=
  body.csubstCo (Fin.cases e (fun j => .one (.cvar j)))

theorem Co.csubstCo_append (c : Co s n1) (f : Fin n1 → Co s n2) : ∀ (d : Co s n1),
    (c.append d).csubstCo f = (c.csubstCo f).append (d.csubstCo f)
  | .id => rfl
  | .var _ => rfl
  | .snoc d (.cvar i) => by
      simp only [Co.append, Co.csubstCo, Co.csubstCo_append c f d, Co.append_assoc]
  | .snoc d .top | .snoc d .bot | .snoc d .unfold | .snoc d .fold
  | .snoc d .andL | .snoc d .andR | .snoc d (.pair _ _) | .snoc d (.fld _ _)
  | .snoc d (.typ _ _ _) | .snoc d (.all _ _) | .snoc d (.up _ _ _)
  | .snoc d (.dn _ _ _ _) | .snoc d (.inC _ _ _) | .snoc d (.outC _ _)
  | .snoc d (.fix _) => by
      simp only [Co.append, Co.csubstCo, Co.csubstCo_append c f d]

/-! ## 3. Productivity guard (`ProdSpine` / `SpineSafe`) and purity (`PureK` / `PureK0`) -/

theorem band_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

def liftCoerced (bare : BVar s .var → Bool) : BVar (s,x) .var → Bool
  | .here => false
  | .there y => bare y

mutual

/-- Runtime purity: no `typ`, no `cvar`, no `fix`. -/
def PureK0 : Co s n → Bool
  | .id | .var _ => true
  | .snoc c e => PureK0 c && PureK0Elem e

def PureK0Elem : Elem s n → Bool
  | .top | .bot | .unfold | .fold | .andL | .andR | .outC _ _ => true
  | .pair c d | .all c d => PureK0 c && PureK0 d
  | .fld _ c | .up _ _ c | .inC _ _ c => PureK0 c
  | .dn _ _ k d => PureK0 k && PureK0 d
  | .typ _ _ _ | .cvar _ | .fix _ => false

end

mutual

/-- Static receiver purity under `b`: `PureK0` AND every variable/receiver is bare under `b`. -/
def PureK (b : BVar s .var → Bool) : Co s n → Bool
  | .id => true
  | .var x => b x
  | .snoc c e => PureK b c && PureKElem b e

def PureKElem (b : BVar s .var → Bool) : Elem s n → Bool
  | .top | .bot | .unfold | .fold | .andL | .andR => true
  | .pair c d => PureK b c && PureK b d
  | .fld _ c => PureK b c
  | .all c d => PureK b c && PureK (liftCoerced b) d
  | .up x _ k => b x && PureK b k
  | .dn x _ k d => b x && PureK b k && PureK b d
  | .inC x _ d => b x && PureK b d
  | .outC x _ => b x
  | .typ _ _ _ | .cvar _ | .fix _ => false

end

mutual

def ProdSpine (b : BVar s .var → Bool) : Co s n → Bool
  | .id => true
  | .var _ => false
  | .snoc c e => ProdSpine b c && ProdSpineElem b e

def ProdSpineElem (b : BVar s .var → Bool) : Elem s n → Bool
  | .top | .bot | .unfold | .fold => true
  | .cvar _ | .andL | .andR | .typ _ _ _ | .up _ _ _ | .outC _ _ => false
  | .pair c d => ProdPair b c && ProdPair b d
  | .fld _ c => ProdValid b c
  | .all c d => ProdValid b c && ProdValid (liftCoerced b) d
  | .dn x _ k d => b x && PureK b k && ProdPair b d
  | .inC x _ d => b x && ProdPair b d
  | .fix body => ProdSpine b body

def ProdPair (b : BVar s .var → Bool) : Co s n → Bool
  | .id => true
  | .var _ => false
  | .snoc c e => ProdPair b c && ProdPairElem b e

def ProdPairElem (b : BVar s .var → Bool) : Elem s n → Bool
  | .top | .bot | .unfold | .fold | .cvar _ => true
  | .andL | .andR | .typ _ _ _ | .up _ _ _ | .outC _ _ => false
  | .pair c d => ProdPair b c && ProdPair b d
  | .fld _ c => ProdValid b c
  | .all c d => ProdValid b c && ProdValid (liftCoerced b) d
  | .dn x _ k d => b x && PureK b k && ProdPair b d
  | .inC x _ d => b x && ProdPair b d
  | .fix body => ProdSpine b body

def ProdValid (b : BVar s .var → Bool) : Co s n → Bool
  | .id | .var _ => true
  | .snoc c e => ProdValid b c && ProdValidElem b e

def ProdValidElem (b : BVar s .var → Bool) : Elem s n → Bool
  | .top | .bot | .unfold | .fold | .andL | .andR | .outC _ _ | .cvar _ => true
  | .pair c d | .typ _ c d | .dn _ _ c d => ProdValid b c && ProdValid b d
  | .fld _ c | .up _ _ c | .inC _ _ c => ProdValid b c
  | .all c d => ProdValid b c && ProdValid (liftCoerced b) d
  | .fix body => ProdSpine b body

end

mutual

def SpineSafe : Co s n → Bool
  | .id => true
  | .var _ => false
  | .snoc c e => SpineSafe c && SpineSafeElem e

def SpineSafeElem : Elem s n → Bool
  | .top | .bot | .unfold | .fold => true
  | .cvar _ | .andL | .andR | .typ _ _ _ | .up _ _ _ | .outC _ _ => false
  | .pair c d => UnderPair c && UnderPair d
  | .fld _ c => ValidCo c
  | .all c d => ValidCo c && ValidCo d
  | .dn _ _ k d => PureK0 k && UnderPair d
  | .inC _ _ d => UnderPair d
  | .fix body => SpineSafe body

def UnderPair : Co s n → Bool
  | .id => true
  | .var _ => false
  | .snoc c e => UnderPair c && UnderPairElem e

def UnderPairElem : Elem s n → Bool
  | .top | .bot | .unfold | .fold | .cvar _ => true
  | .andL | .andR | .typ _ _ _ | .up _ _ _ | .outC _ _ => false
  | .pair c d => UnderPair c && UnderPair d
  | .fld _ c => ValidCo c
  | .all c d => ValidCo c && ValidCo d
  | .dn _ _ k d => PureK0 k && UnderPair d
  | .inC _ _ d => UnderPair d
  | .fix body => SpineSafe body

def ValidCo : Co s n → Bool
  | .id | .var _ => true
  | .snoc c e => ValidCo c && ValidCoElem e

def ValidCoElem : Elem s n → Bool
  | .top | .bot | .unfold | .fold | .andL | .andR | .outC _ _ | .cvar _ => true
  | .pair c d | .typ _ c d | .dn _ _ c d => ValidCo c && ValidCo d
  | .fld _ c | .up _ _ c | .inC _ _ c => ValidCo c
  | .all c d => ValidCo c && ValidCo d
  | .fix body => SpineSafe body

end

/-! ## 4. Basic guard lemmas -/

theorem PureK0_append {c : Co s n} : ∀ {d : Co s n},
    PureK0 c = true → PureK0 d = true → PureK0 (c.append d) = true
  | .id, hc, _ => hc
  | .var _, _, _ => rfl
  | .snoc d e, hc, hd => by
      simp only [PureK0, Bool.and_eq_true] at hd
      simp only [Co.append, PureK0, Bool.and_eq_true]
      exact ⟨PureK0_append hc hd.1, hd.2⟩

theorem ValidCo_append {c : Co s n} : ∀ {d : Co s n},
    ValidCo c = true → ValidCo d = true → ValidCo (c.append d) = true
  | .id, hc, _ => hc
  | .var _, _, _ => rfl
  | .snoc d e, hc, hd => by
      simp only [ValidCo, Bool.and_eq_true] at hd
      simp only [Co.append, ValidCo, Bool.and_eq_true]
      exact ⟨ValidCo_append hc hd.1, hd.2⟩

theorem UnderPair_append {c : Co s n} : ∀ {d : Co s n},
    UnderPair c = true → UnderPair d = true → UnderPair (c.append d) = true
  | .id, hc, _ => hc
  | .var _, _, hd => by simp [UnderPair] at hd
  | .snoc d e, hc, hd => by
      simp only [UnderPair, Bool.and_eq_true] at hd
      simp only [Co.append, UnderPair, Bool.and_eq_true]
      exact ⟨UnderPair_append hc hd.1, hd.2⟩

mutual

theorem PureK_imp_PureK0 : ∀ {s n} {b : BVar s .var → Bool} (c : Co s n),
    PureK b c = true → PureK0 c = true
  | _, _, _, .id, _ => rfl
  | _, _, _, .var _, _ => rfl
  | _, _, _, .snoc c e, h => by
      simp only [PureK, Bool.and_eq_true] at h
      exact band_intro (PureK_imp_PureK0 c h.1) (PureKElem_imp_PureK0Elem e h.2)

theorem PureKElem_imp_PureK0Elem : ∀ {s n} {b : BVar s .var → Bool} (e : Elem s n),
    PureKElem b e = true → PureK0Elem e = true
  | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _
  | _, _, _, .andL, _ | _, _, _, .andR, _ | _, _, _, .outC _ _, _ => rfl
  | _, _, _, .pair c d, h | _, _, _, .all c d, h => by
      simp only [PureKElem, Bool.and_eq_true] at h
      exact band_intro (PureK_imp_PureK0 c h.1) (PureK_imp_PureK0 d h.2)
  | _, _, _, .fld _ c, h => PureK_imp_PureK0 c h
  | _, _, _, .up _ _ k, h | _, _, _, .inC _ _ k, h => by
      simp only [PureKElem, Bool.and_eq_true] at h
      exact PureK_imp_PureK0 k h.2
  | _, _, _, .dn _ _ k d, h => by
      simp only [PureKElem, Bool.and_eq_true] at h
      exact band_intro (PureK_imp_PureK0 k h.1.2) (PureK_imp_PureK0 d h.2)
  | _, _, _, .typ _ _ _, h | _, _, _, .cvar _, h | _, _, _, .fix _, h => by simp [PureKElem] at h

end

mutual

theorem PureK0_imp_ValidCo : ∀ {s n} (c : Co s n), PureK0 c = true → ValidCo c = true
  | _, _, .id, _ | _, _, .var _, _ => rfl
  | _, _, .snoc c e, h => by
      simp only [PureK0, Bool.and_eq_true] at h
      exact band_intro (PureK0_imp_ValidCo c h.1) (PureK0Elem_imp_ValidCoElem e h.2)

theorem PureK0Elem_imp_ValidCoElem : ∀ {s n} (e : Elem s n),
    PureK0Elem e = true → ValidCoElem e = true
  | _, _, .top, _ | _, _, .bot, _ | _, _, .unfold, _ | _, _, .fold, _
  | _, _, .andL, _ | _, _, .andR, _ | _, _, .outC _ _, _ => rfl
  | _, _, .pair c d, h | _, _, .all c d, h | _, _, .dn _ _ c d, h => by
      simp only [PureK0Elem, Bool.and_eq_true] at h
      exact band_intro (PureK0_imp_ValidCo c h.1) (PureK0_imp_ValidCo d h.2)
  | _, _, .fld _ c, h | _, _, .up _ _ c, h | _, _, .inC _ _ c, h => PureK0_imp_ValidCo c h
  | _, _, .typ _ _ _, h | _, _, .cvar _, h | _, _, .fix _, h => by simp [PureK0Elem] at h

end

mutual

theorem SpineSafe_imp_UnderPair : ∀ {s n} (c : Co s n), SpineSafe c = true → UnderPair c = true
  | _, _, .id, _ => rfl
  | _, _, .var _, h => by simp [SpineSafe] at h
  | _, _, .snoc c e, h => by
      simp only [SpineSafe, Bool.and_eq_true] at h
      exact band_intro (SpineSafe_imp_UnderPair c h.1) (SpineSafeElem_imp_UnderPairElem e h.2)

theorem SpineSafeElem_imp_UnderPairElem : ∀ {s n} (e : Elem s n),
    SpineSafeElem e = true → UnderPairElem e = true
  | _, _, .top, _ | _, _, .bot, _ | _, _, .unfold, _ | _, _, .fold, _ => rfl
  | _, _, .cvar _, h | _, _, .andL, h | _, _, .andR, h | _, _, .typ _ _ _, h
  | _, _, .up _ _ _, h | _, _, .outC _ _, h => by simp [SpineSafeElem] at h
  | _, _, .pair _ _, h | _, _, .fld _ _, h | _, _, .all _ _, h
  | _, _, .dn _ _ _ _, h | _, _, .inC _ _ _, h | _, _, .fix _, h => h

end

mutual

theorem UnderPair_imp_ValidCo : ∀ {s n} (c : Co s n), UnderPair c = true → ValidCo c = true
  | _, _, .id, _ => rfl
  | _, _, .var _, h => by simp [UnderPair] at h
  | _, _, .snoc c e, h => by
      simp only [UnderPair, Bool.and_eq_true] at h
      exact band_intro (UnderPair_imp_ValidCo c h.1) (UnderPairElem_imp_ValidCoElem e h.2)

theorem UnderPairElem_imp_ValidCoElem : ∀ {s n} (e : Elem s n),
    UnderPairElem e = true → ValidCoElem e = true
  | _, _, .top, _ | _, _, .bot, _ | _, _, .unfold, _ | _, _, .fold, _ | _, _, .cvar _, _ => rfl
  | _, _, .andL, h | _, _, .andR, h | _, _, .typ _ _ _, h
  | _, _, .up _ _ _, h | _, _, .outC _ _, h => by simp [UnderPairElem] at h
  | _, _, .pair c d, h => by
      simp only [UnderPairElem, Bool.and_eq_true] at h
      exact band_intro (UnderPair_imp_ValidCo c h.1) (UnderPair_imp_ValidCo d h.2)
  | _, _, .dn _ _ k d, h => by
      simp only [UnderPairElem, Bool.and_eq_true] at h
      exact band_intro (PureK0_imp_ValidCo k h.1) (UnderPair_imp_ValidCo d h.2)
  | _, _, .inC _ _ d, h => UnderPair_imp_ValidCo d h
  | _, _, .fld _ _, h | _, _, .all _ _, h | _, _, .fix _, h => h

end

mutual

theorem ProdSpine_imp_SpineSafe : ∀ {s n} {b : BVar s .var → Bool} (c : Co s n),
    ProdSpine b c = true → SpineSafe c = true
  | _, _, _, .id, _ => rfl
  | _, _, _, .var _, h => by simp [ProdSpine] at h
  | _, _, _, .snoc c e, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (ProdSpine_imp_SpineSafe c h.1) (ProdSpineElem_imp_SpineSafeElem e h.2)

theorem ProdSpineElem_imp_SpineSafeElem : ∀ {s n} {b : BVar s .var → Bool} (e : Elem s n),
    ProdSpineElem b e = true → SpineSafeElem e = true
  | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _ => rfl
  | _, _, _, .cvar _, h | _, _, _, .andL, h | _, _, _, .andR, h | _, _, _, .typ _ _ _, h
  | _, _, _, .up _ _ _, h | _, _, _, .outC _ _, h => by simp [ProdSpineElem] at h
  | _, _, _, .pair c d, h => by
      simp only [ProdSpineElem, Bool.and_eq_true] at h
      exact band_intro (ProdPair_imp_UnderPair c h.1) (ProdPair_imp_UnderPair d h.2)
  | _, _, _, .fld _ c, h => ProdValid_imp_ValidCo c h
  | _, _, _, .all c d, h => by
      simp only [ProdSpineElem, Bool.and_eq_true] at h
      exact band_intro (ProdValid_imp_ValidCo c h.1) (ProdValid_imp_ValidCo d h.2)
  | _, _, _, .dn _ _ k d, h => by
      simp only [ProdSpineElem, Bool.and_eq_true] at h
      exact band_intro (PureK_imp_PureK0 k h.1.2) (ProdPair_imp_UnderPair d h.2)
  | _, _, _, .inC _ _ d, h => by
      simp only [ProdSpineElem, Bool.and_eq_true] at h
      exact ProdPair_imp_UnderPair d h.2
  | _, _, _, .fix body, h => ProdSpine_imp_SpineSafe body h

theorem ProdPair_imp_UnderPair : ∀ {s n} {b : BVar s .var → Bool} (c : Co s n),
    ProdPair b c = true → UnderPair c = true
  | _, _, _, .id, _ => rfl
  | _, _, _, .var _, h => by simp [ProdPair] at h
  | _, _, _, .snoc c e, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro (ProdPair_imp_UnderPair c h.1) (ProdPairElem_imp_UnderPairElem e h.2)

theorem ProdPairElem_imp_UnderPairElem : ∀ {s n} {b : BVar s .var → Bool} (e : Elem s n),
    ProdPairElem b e = true → UnderPairElem e = true
  | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _
  | _, _, _, .cvar _, _ => rfl
  | _, _, _, .andL, h | _, _, _, .andR, h | _, _, _, .typ _ _ _, h
  | _, _, _, .up _ _ _, h | _, _, _, .outC _ _, h => by simp [ProdPairElem] at h
  | _, _, _, .pair c d, h => by
      simp only [ProdPairElem, Bool.and_eq_true] at h
      exact band_intro (ProdPair_imp_UnderPair c h.1) (ProdPair_imp_UnderPair d h.2)
  | _, _, _, .fld _ c, h => ProdValid_imp_ValidCo c h
  | _, _, _, .all c d, h => by
      simp only [ProdPairElem, Bool.and_eq_true] at h
      exact band_intro (ProdValid_imp_ValidCo c h.1) (ProdValid_imp_ValidCo d h.2)
  | _, _, _, .dn _ _ k d, h => by
      simp only [ProdPairElem, Bool.and_eq_true] at h
      exact band_intro (PureK_imp_PureK0 k h.1.2) (ProdPair_imp_UnderPair d h.2)
  | _, _, _, .inC _ _ d, h => by
      simp only [ProdPairElem, Bool.and_eq_true] at h
      exact ProdPair_imp_UnderPair d h.2
  | _, _, _, .fix body, h => ProdSpine_imp_SpineSafe body h

theorem ProdValid_imp_ValidCo : ∀ {s n} {b : BVar s .var → Bool} (c : Co s n),
    ProdValid b c = true → ValidCo c = true
  | _, _, _, .id, _ | _, _, _, .var _, _ => rfl
  | _, _, _, .snoc c e, h => by
      simp only [ProdValid, Bool.and_eq_true] at h
      exact band_intro (ProdValid_imp_ValidCo c h.1) (ProdValidElem_imp_ValidCoElem e h.2)

theorem ProdValidElem_imp_ValidCoElem : ∀ {s n} {b : BVar s .var → Bool} (e : Elem s n),
    ProdValidElem b e = true → ValidCoElem e = true
  | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _
  | _, _, _, .andL, _ | _, _, _, .andR, _ | _, _, _, .outC _ _, _ | _, _, _, .cvar _, _ => rfl
  | _, _, _, .pair c d, h | _, _, _, .typ _ c d, h | _, _, _, .dn _ _ c d, h
  | _, _, _, .all c d, h => by
      simp only [ProdValidElem, Bool.and_eq_true] at h
      exact band_intro (ProdValid_imp_ValidCo c h.1) (ProdValid_imp_ValidCo d h.2)
  | _, _, _, .fld _ c, h | _, _, _, .up _ _ c, h | _, _, _, .inC _ _ c, h =>
      ProdValid_imp_ValidCo c h
  | _, _, _, .fix body, h => ProdSpine_imp_SpineSafe body h

end

/-! ## 5. Records, contexts, and type-member definitions `Δ` -/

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
  | .typ B _ T, A => if A = B then some T else none
  | .and S T, A => (member T A).or (member S A)
  | _, _ => none

def fieldMember : Ty s → Label → Option (Ty s)
  | .fld b T, a => if a = b then some T else none
  | .and S T, a => (fieldMember T a).or (fieldMember S a)
  | _, _ => none

inductive Comp : {s : Sig} → Ty s → Ty s → Prop where
  | refl : Comp T T
  | left : Comp S C → Comp (.and S T) C
  | right : Comp T C → Comp (.and S T) C

theorem labels_rename : ∀ (T : Ty s1) (ρ : Rename s1 s2), labels (T.rename ρ) = labels T
  | .top, _ | .bot, _ | .sel _ _, _ | .all _ _, _ | .mu _, _ => rfl
  | .typ _ _ _, _ | .fld _ _, _ => rfl
  | .and S T, ρ => by simp only [Ty.rename, labels, labels_rename S ρ, labels_rename T ρ]

theorem Record.rename {T : Ty s1} (h : Record T) (ρ : Rename s1 s2) : Record (T.rename ρ) := by
  induction h with
  | typ => exact .typ
  | fld => exact .fld
  | and _ _ hd ih1 ih2 =>
      refine .and ih1 ih2 (fun ℓ h1 h2 => hd ℓ ?_ ?_)
      · rwa [labels_rename] at h1
      · rwa [labels_rename] at h2

theorem member_rename : ∀ (T : Ty s1) (ρ : Rename s1 s2) (A : Label),
    member (T.rename ρ) A = (member T A).map (fun U => U.rename ρ)
  | .top, _, _ | .bot, _, _ | .sel _ _, _, _ | .all _ _, _, _ | .mu _, _, _ | .fld _ _, _, _ => rfl
  | .typ B _ _, ρ, A => by
      simp only [Ty.rename, member]; split <;> rfl
  | .and S T, ρ, A => by
      simp only [Ty.rename, member, member_rename S ρ A, member_rename T ρ A]
      cases member T A <;> rfl

theorem fieldMember_rename : ∀ (T : Ty s1) (ρ : Rename s1 s2) (a : Label),
    fieldMember (T.rename ρ) a = (fieldMember T a).map (fun U => U.rename ρ)
  | .top, _, _ | .bot, _, _ | .sel _ _, _, _ | .all _ _, _, _ | .mu _, _, _ | .typ _ _ _, _, _ => rfl
  | .fld b _, ρ, a => by
      simp only [Ty.rename, fieldMember]; split <;> rfl
  | .and S T, ρ, a => by
      simp only [Ty.rename, fieldMember, fieldMember_rename S ρ a, fieldMember_rename T ρ a]
      cases fieldMember T a <;> rfl

theorem member_none_of_not_label {R : Ty s} (hr : Record R) {A : Label} (h : A ∉ labels R) :
    member R A = none := by
  induction hr with
  | typ =>
      simp only [labels, List.mem_singleton] at h
      simp [member, h]
  | fld => rfl
  | and _ _ _ ih1 ih2 =>
      simp only [labels, List.mem_append, not_or] at h
      simp [member, ih1 h.1, ih2 h.2]

theorem fieldMember_none_of_not_label {R : Ty s} (hr : Record R) {a : Label} (h : a ∉ labels R) :
    fieldMember R a = none := by
  induction hr with
  | typ => rfl
  | fld =>
      simp only [labels, List.mem_singleton] at h
      simp [fieldMember, h]
  | and _ _ _ ih1 ih2 =>
      simp only [labels, List.mem_append, not_or] at h
      simp [fieldMember, ih1 h.1, ih2 h.2]

theorem comp_typ_mem_labels {R : Ty s} (hr : Record R) {A : Label} {S T : Ty s}
    (hc : Comp R (.typ A S T)) : A ∈ labels R := by
  induction hr with
  | typ => cases hc; simp [labels]
  | fld => cases hc
  | and _ _ _ ih1 ih2 =>
      cases hc with
      | left h => simp [labels, ih1 h]
      | right h => simp [labels, ih2 h]

theorem comp_fld_mem_labels {R : Ty s} (hr : Record R) {a : Label} {T : Ty s}
    (hc : Comp R (.fld a T)) : a ∈ labels R := by
  induction hr with
  | typ => cases hc
  | fld => cases hc; simp [labels]
  | and _ _ _ ih1 ih2 =>
      cases hc with
      | left h => simp [labels, ih1 h]
      | right h => simp [labels, ih2 h]

theorem member_of_comp_typ {R : Ty s} (hr : Record R) {A : Label} {S T : Ty s}
    (hc : Comp R (.typ A S T)) : S = T ∧ member R A = some T := by
  induction hr with
  | typ => cases hc; exact ⟨rfl, by simp [member]⟩
  | fld => cases hc
  | and hr1 hr2 hd ih1 ih2 =>
      cases hc with
      | left hc1 =>
          obtain ⟨rfl, hm1⟩ := ih1 hc1
          have hnot2 := member_none_of_not_label hr2 (hd A (comp_typ_mem_labels hr1 hc1))
          exact ⟨rfl, by simp [member, hnot2, hm1]⟩
      | right hc2 =>
          obtain ⟨rfl, hm2⟩ := ih2 hc2
          exact ⟨rfl, by simp [member, hm2]⟩

theorem fieldMember_of_comp_fld {R : Ty s} (hr : Record R) {a : Label} {T : Ty s}
    (hc : Comp R (.fld a T)) : fieldMember R a = some T := by
  induction hr with
  | typ => cases hc
  | fld => cases hc; simp [fieldMember]
  | and hr1 hr2 hd ih1 ih2 =>
      cases hc with
      | left hc1 =>
          have hm1 := ih1 hc1
          have hnot2 := fieldMember_none_of_not_label hr2 (hd a (comp_fld_mem_labels hr1 hc1))
          simp [fieldMember, hnot2, hm1]
      | right hc2 =>
          simp [fieldMember, ih2 hc2]

structure Ctx (s : Sig) where
  lookup : BVar s .var → Ty s
  bare : BVar s .var → Bool

def Ctx.nil : Ctx [] where
  lookup x := nomatch x
  bare x := nomatch x

def Ctx.cons (Γ : Ctx s) (T : Ty s) (isBare : Bool := false) : Ctx (s,x) where
  lookup
    | .here => T.weaken
    | .there y => (Γ.lookup y).weaken
  bare
    | .here => isBare
    | .there y => Γ.bare y

def Ctx.consSelf (Γ : Ctx s) (T : Ty (s,x)) (isBare : Bool := true) : Ctx (s,x) where
  lookup
    | .here => T
    | .there y => (Γ.lookup y).weaken
  bare
    | .here => isBare
    | .there y => Γ.bare y

/-- Bare-value context invariant: every variable is bare and has a value type (`μ(Record)` or `∀`). -/
def Ctx.WF (Γ : Ctx s) : Prop :=
  ∀ x, Γ.bare x = true ∧
    ((∃ T0, Γ.lookup x = .mu T0 ∧ Record T0) ∨ (∃ S T, Γ.lookup x = .all S T))

/-- Type-member definition environment `Δ(y, A) = T` derived from bare objects in `Γ`. -/
def Ctx.Defs (Γ : Ctx s) (y : BVar s .var) (A : Label) (T : Ty s) : Prop :=
  Γ.bare y = true ∧ ∃ T0 U, Γ.lookup y = .mu T0 ∧ Record T0 ∧ member T0 A = some U ∧ T = U.substVar y

theorem Ctx.Defs.det {Γ : Ctx s} {y : BVar s .var} {A : Label} {T1 T2 : Ty s}
    (h1 : Γ.Defs y A T1) (h2 : Γ.Defs y A T2) : T1 = T2 := by
  obtain ⟨_, T0, U1, hl1, _, hm1, rfl⟩ := h1
  obtain ⟨_, T0', U2, hl2, _, hm2, rfl⟩ := h2
  rw [hl1] at hl2; cases hl2
  rw [hm1] at hm2; cases hm2
  rfl

/-! ## 6. Coercion-variable environments and ONE coercion typing judgment `CoTy` -/

abbrev CoEntry (s : Sig) := Option (BVar s .var) × Ty s × Ty s

abbrev CoEnv (s : Sig) (n : Nat) := Fin n → CoEntry s

def CoEnv.empty {s : Sig} : CoEnv s 0 := fun i => nomatch i

def CoEnv.cons {s : Sig} {n : Nat} (Φ : CoEnv s n) (e : CoEntry s) : CoEnv s (n + 1) :=
  Fin.cases e Φ

def CoEnv.rename {s1 s2 : Sig} {n : Nat} (Φ : CoEnv s1 n) (ρ : Rename s1 s2) : CoEnv s2 n :=
  fun i => let (o, S, T) := Φ i; (o.map ρ.var, S.rename ρ, T.rename ρ)

def CoEnv.weaken {s : Sig} {n : Nat} (Φ : CoEnv s n) : CoEnv (s,x) n :=
  Φ.rename Rename.succ

/-- Source of a coercion: either a type `S` (head `id`) or a variable `x` (head `var x`). -/
inductive Src (s : Sig) : Type where
  | ty : Ty s → Src s
  | var : BVar s .var → Src s

def Src.rename : Src s1 → Rename s1 s2 → Src s2
  | .ty S, ρ => .ty (S.rename ρ)
  | .var x, ρ => .var (ρ.var x)

/-- Subject compatibility: `none ⊑ o`, and `some x ⊑ some x`. -/
abbrev SubjLe (o' o : Option (BVar s .var)) : Prop := o' = none ∨ o' = o

/-- Single unified coercion typing judgment: `Γ; Φ ⊢_o c : src ⇒ T`. -/
inductive CoTy : {s : Sig} → {n : Nat} → Ctx s → CoEnv s n → Option (BVar s .var) →
    Co s n → Src s → Ty s → Prop where
  | id : CoTy Γ Φ o .id (.ty S) S
  | var : CoTy Γ Φ (some x) (.var x) (.var x) (Γ.lookup x)
  | top : CoTy Γ Φ o c src S → CoTy Γ Φ o (.snoc c .top) src .top
  | bot : CoTy Γ Φ o c src .bot → CoTy Γ Φ o (.snoc c .bot) src T
  | unfold : CoTy Γ Φ (some x) c src (.mu T) →
      CoTy Γ Φ (some x) (.snoc c .unfold) src (T.substVar x)
  | fold : CoTy Γ Φ (some x) c src (T.substVar x) →
      CoTy Γ Φ (some x) (.snoc c .fold) src (.mu T)
  | andL : CoTy Γ Φ o c src (.and S U) → CoTy Γ Φ o (.snoc c .andL) src S
  | andR : CoTy Γ Φ o c src (.and S U) → CoTy Γ Φ o (.snoc c .andR) src U
  | pair : CoTy Γ Φ o c src S →
      CoTy Γ Φ o d1 (.ty S) T1 → CoTy Γ Φ o d2 (.ty S) T2 →
      CoTy Γ Φ o (.snoc c (.pair d1 d2)) src (.and T1 T2)
  | fld : CoTy Γ Φ o c src (.fld a S) →
      CoTy Γ Φ none d (.ty S) T →
      CoTy Γ Φ o (.snoc c (.fld a d)) src (.fld a T)
  | typ : CoTy Γ Φ o c src (.typ A S1 T1) →
      CoTy Γ Φ none d1 (.ty S2) S1 → CoTy Γ Φ none d2 (.ty T1) T2 →
      CoTy Γ Φ o (.snoc c (.typ A d1 d2)) src (.typ A S2 T2)
  | all : CoTy Γ Φ o c src (.all S1 T1) →
      CoTy Γ Φ none d1 (.ty S2) S1 →
      CoTy (Γ.cons S2 false) Φ.weaken none d2 (.ty T1) T2 →
      CoTy Γ Φ o (.snoc c (.all d1 d2)) src (.all S2 T2)
  | up : CoTy Γ Φ o c src (.sel (.var y) A) →
      CoTy Γ Φ (some y) k (.var y) (.typ A S T) →
      CoTy Γ Φ o (.snoc c (.up y A k)) src T
  | dn : CoTy Γ Φ o c src S' →
      CoTy Γ Φ (some y) k (.var y) (.typ A S T) →
      CoTy Γ Φ o d (.ty S') S →
      CoTy Γ Φ o (.snoc c (.dn y A k d)) src (.sel (.var y) A)
  | inC : CoTy Γ Φ o c src S' →
      Γ.Defs y A T →
      CoTy Γ Φ o d (.ty S') T →
      CoTy Γ Φ o (.snoc c (.inC y A d)) src (.sel (.var y) A)
  | outC : CoTy Γ Φ o c src (.sel (.var y) A) →
      Γ.Defs y A T →
      CoTy Γ Φ o (.snoc c (.outC y A)) src T
  | cvar : CoTy Γ Φ o c src S →
      Φ i = (o', S, T) → SubjLe o' o →
      CoTy Γ Φ o (.snoc c (.cvar i)) src T
  | fix : CoTy Γ Φ o c src S →
      ProdSpine Γ.bare body = true →
      CoTy Γ (Φ.cons (o', S, T)) o' body (.ty S) T →
      SubjLe o' o →
      CoTy Γ Φ o (.snoc c (.fix body)) src T

theorem CoTy.subj_mono {Γ : Ctx s} {Φ : CoEnv s n} {o1 o2 : Option (BVar s .var)}
    {c : Co s n} {src : Src s} {T : Ty s}
    (h : CoTy Γ Φ o1 c src T) (ho : SubjLe o1 o2) : CoTy Γ Φ o2 c src T := by
  induction h with
  | id => exact .id
  | var =>
      rcases ho with h | rfl
      · cases h
      · exact .var
  | top _ ih => exact .top (ih ho)
  | bot _ ih => exact .bot (ih ho)
  | unfold _ ih =>
      rcases ho with h | rfl
      · cases h
      · exact .unfold (ih (.inr rfl))
  | fold _ ih =>
      rcases ho with h | rfl
      · cases h
      · exact .fold (ih (.inr rfl))
  | andL _ ih => exact .andL (ih ho)
  | andR _ ih => exact .andR (ih ho)
  | pair _ _ _ ihc ih1 ih2 => exact .pair (ihc ho) (ih1 ho) (ih2 ho)
  | fld _ hd ih _ => exact .fld (ih ho) hd
  | typ _ hd1 hd2 ih _ _ => exact .typ (ih ho) hd1 hd2
  | all _ hd1 hd2 ih _ _ => exact .all (ih ho) hd1 hd2
  | up _ hk ih _ => exact .up (ih ho) hk
  | dn _ hk _ ihc _ ihd => exact .dn (ihc ho) hk (ihd ho)
  | inC _ hdef _ ihc ihd => exact .inC (ihc ho) hdef (ihd ho)
  | outC _ hdef ih => exact .outC (ih ho) hdef
  | cvar _ hΦ hle ih =>
      refine .cvar (ih ho) hΦ ?_
      rcases hle with rfl | rfl
      · exact .inl rfl
      · exact ho
  | fix _ hp hbody hle ih _ =>
      refine .fix (ih ho) hp hbody ?_
      rcases hle with rfl | rfl
      · exact .inl rfl
      · exact ho

theorem CoTy.append {Γ : Ctx s} {Φ : CoEnv s n} {o : Option (BVar s .var)}
    {c d : Co s n} {src : Src s} {M T : Ty s}
    (hc : CoTy Γ Φ o c src M) (hd : CoTy Γ Φ o d (.ty M) T) :
    CoTy Γ Φ o (c.append d) src T := by
  generalize hs : Src.ty M = srcD at hd
  induction hd with
  | id => cases hs; exact hc
  | var => cases hs
  | top _ ih => exact .top (ih hc hs)
  | bot _ ih => exact .bot (ih hc hs)
  | unfold _ ih => exact .unfold (ih hc hs)
  | fold _ ih => exact .fold (ih hc hs)
  | andL _ ih => exact .andL (ih hc hs)
  | andR _ ih => exact .andR (ih hc hs)
  | pair _ hd1 hd2 ih _ _ => exact .pair (ih hc hs) hd1 hd2
  | fld _ hd1 ih _ => exact .fld (ih hc hs) hd1
  | typ _ hd1 hd2 ih _ _ => exact .typ (ih hc hs) hd1 hd2
  | all _ hd1 hd2 ih _ _ => exact .all (ih hc hs) hd1 hd2
  | up _ hk ih _ => exact .up (ih hc hs) hk
  | dn _ hk hd1 ih _ _ => exact .dn (ih hc hs) hk hd1
  | inC _ hdef hd1 ih _ => exact .inC (ih hc hs) hdef hd1
  | outC _ hdef ih => exact .outC (ih hc hs) hdef
  | cvar _ hΦ hle ih => exact .cvar (ih hc hs) hΦ hle
  | fix _ hp hbody hle ih _ => exact .fix (ih hc hs) hp hbody hle

theorem CoTy.validCo {Γ : Ctx s} {Φ : CoEnv s n} {o : Option (BVar s .var)}
    {c : Co s n} {src : Src s} {T : Ty s} (h : CoTy Γ Φ o c src T) :
    ValidCo c = true := by
  induction h with
  | id | var => rfl
  | top _ ih | bot _ ih | unfold _ ih | fold _ ih | andL _ ih | andR _ ih
  | outC _ _ ih | cvar _ _ _ ih => exact band_intro ih rfl
  | pair _ _ _ ihc ih1 ih2 => exact band_intro ihc (band_intro ih1 ih2)
  | fld _ _ ihc ihd | up _ _ ihc ihd | inC _ _ _ ihc ihd => exact band_intro ihc ihd
  | typ _ _ _ ihc ih1 ih2 | all _ _ _ ihc ih1 ih2 | dn _ _ _ ihc ih1 ih2 =>
      exact band_intro ihc (band_intro ih1 ih2)
  | fix _ hp _ _ ihc _ => exact band_intro ihc (ProdSpine_imp_SpineSafe _ hp)

/-! ## 7. Normal forms (`Base`, `NF`) and pure syntactic reduction `Step` -/

/-- Bare object projections: `var x`, followed by `unfold` / `andL` / `andR`. -/
inductive Base : Co s 0 → Prop where
  | var : Base (.var x)
  | unfold : Base c → Base (.snoc c .unfold)
  | andL : Base c → Base (.snoc c .andL)
  | andR : Base c → Base (.snoc c .andR)

/-- Normal grounded coercions. -/
inductive NF : Co s 0 → Prop where
  | base : Base c → NF c
  | top : NF c → NF (.snoc c .top)
  | fold : NF c → NF (.snoc c .fold)
  | pair : NF c → NF (.snoc c (.pair d1 d2))
  | fld : NF c → NF (.snoc c (.fld a d))
  | typ : NF c → NF (.snoc c (.typ A d1 d2))
  | all : NF c → NF (.snoc c (.all d1 d2))
  | inC : NF c → NF (.snoc c (.inC y A d))

/-- Pure syntactic one-step coercion reduction `c ⟼ c'` (12 rules, store-free, deterministic). -/
inductive Step : Co s 0 → Co s 0 → Prop where
  | snocL : Step c c' → Step (.snoc c e) (.snoc c' e)
  | upK : NF c → Step k k' → Step (.snoc c (.up y A k)) (.snoc c (.up y A k'))
  | dnK : NF c → Step k k' → Step (.snoc c (.dn y A k d)) (.snoc c (.dn y A k' d))
  | foldUnfold : NF c → Step (.snoc (.snoc c .fold) .unfold) c
  | pairAndL : NF c → Step (.snoc (.snoc c (.pair d1 d2)) .andL) (c.append d1)
  | pairAndR : NF c → Step (.snoc (.snoc c (.pair d1 d2)) .andR) (c.append d2)
  | upTyp : NF c → NF k →
      Step (.snoc c (.up y A (.snoc k (.typ A d1 d2)))) ((Co.snoc c (.up y A k)).append d2)
  | upBase : NF c → Base k →
      Step (.snoc c (.up y A k)) (.snoc c (.outC y A))
  | dnTyp : NF c → NF k →
      Step (.snoc c (.dn y A (.snoc k (.typ A d1 d2)) d)) (.snoc c (.dn y A k (d.append d1)))
  | dnBase : NF c → Base k →
      Step (.snoc c (.dn y A k d)) (.snoc c (.inC y A d))
  | inOut : NF c →
      Step (.snoc (.snoc c (.inC y A d)) (.outC y A)) (c.append d)
  | fix : NF c → SpineSafe body = true →
      Step (.snoc c (.fix body)) (c.append (body.subst0 (.one (.fix body))))

inductive Steps : Co s 0 → Co s 0 → Prop where
  | refl : Steps c c
  | step : Step c c' → Steps c' c'' → Steps c c''

theorem Base.not_step {c : Co s 0} (hb : Base c) : ∀ {c'}, Step c c' → False := by
  induction hb with
  | var => intro _ st; cases st
  | unfold hb ih =>
      intro _ st
      cases st with
      | snocL st' => exact ih st'
      | foldUnfold => cases hb
  | andL hb ih =>
      intro _ st
      cases st with
      | snocL st' => exact ih st'
      | pairAndL => cases hb
  | andR hb ih =>
      intro _ st
      cases st with
      | snocL st' => exact ih st'
      | pairAndR => cases hb

theorem NF.not_step {c : Co s 0} (hn : NF c) : ∀ {c'}, Step c c' → False := by
  induction hn with
  | base hb => exact fun st => hb.not_step st
  | top _ ih | fold _ ih | pair _ ih | fld _ ih | typ _ ih | all _ ih | inC _ ih =>
      intro _ st
      cases st with
      | snocL st' => exact ih st'

theorem Step.det {c c1 c2 : Co s 0} (h1 : Step c c1) (h2 : Step c c2) : c1 = c2 := by
  induction h1 generalizing c2 with
  | snocL st1 ih =>
      cases h2 with
      | snocL st2 => exact congrArg (fun x => Co.snoc x _) (ih st2)
      | upK hn _ | dnK hn _ | upTyp hn _ | upBase hn _ | dnTyp hn _ | dnBase hn _ | fix hn _ =>
          exact (hn.not_step st1).elim
      | foldUnfold hn => exact ((NF.fold hn).not_step st1).elim
      | pairAndL hn | pairAndR hn => exact ((NF.pair hn).not_step st1).elim
      | inOut hn => exact ((NF.inC hn).not_step st1).elim
  | upK hn st1 ih =>
      cases h2 with
      | snocL st2 => exact (hn.not_step st2).elim
      | upK _ st2 => exact congrArg (fun k => Co.snoc _ (.up _ _ k)) (ih st2)
      | upTyp _ hnk => exact ((NF.typ hnk).not_step st1).elim
      | upBase _ hbk => exact (hbk.not_step st1).elim
  | dnK hn st1 ih =>
      cases h2 with
      | snocL st2 => exact (hn.not_step st2).elim
      | dnK _ st2 => exact congrArg (fun k => Co.snoc _ (.dn _ _ k _)) (ih st2)
      | dnTyp _ hnk => exact ((NF.typ hnk).not_step st1).elim
      | dnBase _ hbk => exact (hbk.not_step st1).elim
  | foldUnfold hn =>
      cases h2 with
      | snocL st2 => exact ((NF.fold hn).not_step st2).elim
      | foldUnfold => rfl
  | pairAndL hn =>
      cases h2 with
      | snocL st2 => exact ((NF.pair hn).not_step st2).elim
      | pairAndL => rfl
  | pairAndR hn =>
      cases h2 with
      | snocL st2 => exact ((NF.pair hn).not_step st2).elim
      | pairAndR => rfl
  | upTyp hn hnk =>
      cases h2 with
      | snocL st2 => exact (hn.not_step st2).elim
      | upK _ st2 => exact ((NF.typ hnk).not_step st2).elim
      | upTyp => rfl
      | upBase _ hbk => cases hbk
  | upBase hn hbk =>
      cases h2 with
      | snocL st2 => exact (hn.not_step st2).elim
      | upK _ st2 => exact (hbk.not_step st2).elim
      | upTyp => cases hbk
      | upBase => rfl
  | dnTyp hn hnk =>
      cases h2 with
      | snocL st2 => exact (hn.not_step st2).elim
      | dnK _ st2 => exact ((NF.typ hnk).not_step st2).elim
      | dnTyp => rfl
      | dnBase _ hbk => cases hbk
  | dnBase hn hbk =>
      cases h2 with
      | snocL st2 => exact (hn.not_step st2).elim
      | dnK _ st2 => exact (hbk.not_step st2).elim
      | dnTyp => cases hbk
      | dnBase => rfl
  | inOut hn =>
      cases h2 with
      | snocL st2 => exact ((NF.inC hn).not_step st2).elim
      | inOut => rfl
  | fix hn _ =>
      cases h2 with
      | snocL st2 => exact (hn.not_step st2).elim
      | fix => rfl

end CoDotSimp

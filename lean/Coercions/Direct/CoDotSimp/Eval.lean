import Coercions.Direct.CoDotSimp.Core

/-!
# CoDotSimp Eval: substitution, canonical forms, preservation, progress, and constructive termination

All coercion metatheory on `Co` alone:
- `CoTy.rename`, `CoTy.crename`, `CoTy.csubstCo`, `CoTy.subst0`, `CoTy.csubst`
- Canonical forms for `Base` and `NF`
- `Step.preservation` (single static judgment `CoTy`)
- `Step.progress`
- `Step.terminates` via 3 measures `(Elim, Unf, Size)` on `Co` alone (`Size` suffices for `fix`-free DOT)
-/

namespace CoDotSimp

open FCdot (Kind Sig BVar Rename Label)
open DotMNF (Ty Path)

/-! ## 1. Guard preservation under renaming and coercion substitution -/

theorem liftCoerced_mono (ρ : Rename s1 s2)
    {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    (hb : ∀ x, b1 x = true → b2 (ρ.var x) = true) :
    ∀ x, liftCoerced b1 x = true → liftCoerced b2 (ρ.lift.var x) = true
  | .here, h => by simp [liftCoerced] at h
  | .there y, h => hb y h

mutual

theorem PureK_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    (c : Co s1 n) (ρ : Rename s1 s2),
    (∀ x, b1 x = true → b2 (ρ.var x) = true) →
    PureK b1 c = true → PureK b2 (c.rename ρ) = true
  | _, _, _, _, _, .id, _, _, _ => rfl
  | _, _, _, _, _, .var x, ρ, hb, h => hb x h
  | _, _, _, _, _, .snoc c e, ρ, hb, h => by
      simp only [PureK, Bool.and_eq_true] at h
      exact band_intro (PureK_rename c ρ hb h.1) (PureKElem_rename e ρ hb h.2)

theorem PureKElem_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    (e : Elem s1 n) (ρ : Rename s1 s2),
    (∀ x, b1 x = true → b2 (ρ.var x) = true) →
    PureKElem b1 e = true → PureKElem b2 (e.rename ρ) = true
  | _, _, _, _, _, .top, _, _, _ | _, _, _, _, _, .bot, _, _, _
  | _, _, _, _, _, .unfold, _, _, _ | _, _, _, _, _, .fold, _, _, _
  | _, _, _, _, _, .andL, _, _, _ | _, _, _, _, _, .andR, _, _, _ => rfl
  | _, _, _, _, _, .pair c d, ρ, hb, h => by
      simp only [PureKElem, Bool.and_eq_true] at h
      exact band_intro (PureK_rename c ρ hb h.1) (PureK_rename d ρ hb h.2)
  | _, _, _, _, _, .fld _ c, ρ, hb, h => PureK_rename c ρ hb h
  | _, _, _, _, _, .all c d, ρ, hb, h => by
      simp only [PureKElem, Bool.and_eq_true] at h
      exact band_intro (PureK_rename c ρ hb h.1) (PureK_rename d ρ.lift (liftCoerced_mono ρ hb) h.2)
  | _, _, _, _, _, .up x _ k, ρ, hb, h | _, _, _, _, _, .inC x _ k, ρ, hb, h => by
      simp only [PureKElem, Bool.and_eq_true] at h
      exact band_intro (hb x h.1) (PureK_rename k ρ hb h.2)
  | _, _, _, _, _, .dn x _ k d, ρ, hb, h => by
      simp only [PureKElem, Bool.and_eq_true] at h
      exact band_intro (band_intro (hb x h.1.1) (PureK_rename k ρ hb h.1.2)) (PureK_rename d ρ hb h.2)
  | _, _, _, _, _, .outC x _, ρ, hb, h => hb x h
  | _, _, _, _, _, .typ _ _ _, _, _, h | _, _, _, _, _, .cvar _, _, _, h
  | _, _, _, _, _, .fix _, _, _, h => by simp [PureKElem] at h

end

mutual

theorem ProdSpine_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    (c : Co s1 n) (ρ : Rename s1 s2),
    (∀ x, b1 x = true → b2 (ρ.var x) = true) →
    ProdSpine b1 c = true → ProdSpine b2 (c.rename ρ) = true
  | _, _, _, _, _, .id, _, _, _ => rfl
  | _, _, _, _, _, .var _, _, _, h => by simp [ProdSpine] at h
  | _, _, _, _, _, .snoc c e, ρ, hb, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (ProdSpine_rename c ρ hb h.1) (ProdSpineElem_rename e ρ hb h.2)

theorem ProdSpineElem_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    (e : Elem s1 n) (ρ : Rename s1 s2),
    (∀ x, b1 x = true → b2 (ρ.var x) = true) →
    ProdSpineElem b1 e = true → ProdSpineElem b2 (e.rename ρ) = true
  | _, _, _, _, _, .top, _, _, _ | _, _, _, _, _, .bot, _, _, _
  | _, _, _, _, _, .unfold, _, _, _ | _, _, _, _, _, .fold, _, _, _ => rfl
  | _, _, _, _, _, .cvar _, _, _, h | _, _, _, _, _, .andL, _, _, h
  | _, _, _, _, _, .andR, _, _, h | _, _, _, _, _, .typ _ _ _, _, _, h
  | _, _, _, _, _, .up _ _ _, _, _, h | _, _, _, _, _, .outC _ _, _, _, h => by
      simp [ProdSpineElem] at h
  | _, _, _, _, _, .pair c d, ρ, hb, h => by
      simp only [ProdSpineElem, Bool.and_eq_true] at h
      exact band_intro (ProdPair_rename c ρ hb h.1) (ProdPair_rename d ρ hb h.2)
  | _, _, _, _, _, .fld _ c, ρ, hb, h => ProdValid_rename c ρ hb h
  | _, _, _, _, _, .all c d, ρ, hb, h => by
      simp only [ProdSpineElem, Bool.and_eq_true] at h
      exact band_intro (ProdValid_rename c ρ hb h.1) (ProdValid_rename d ρ.lift (liftCoerced_mono ρ hb) h.2)
  | _, _, _, _, _, .dn x _ k d, ρ, hb, h => by
      simp only [ProdSpineElem, Bool.and_eq_true] at h
      exact band_intro (band_intro (hb x h.1.1) (PureK_rename k ρ hb h.1.2)) (ProdPair_rename d ρ hb h.2)
  | _, _, _, _, _, .inC x _ d, ρ, hb, h => by
      simp only [ProdSpineElem, Bool.and_eq_true] at h
      exact band_intro (hb x h.1) (ProdPair_rename d ρ hb h.2)
  | _, _, _, _, _, .fix body, ρ, hb, h => ProdSpine_rename body ρ hb h

theorem ProdPair_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    (c : Co s1 n) (ρ : Rename s1 s2),
    (∀ x, b1 x = true → b2 (ρ.var x) = true) →
    ProdPair b1 c = true → ProdPair b2 (c.rename ρ) = true
  | _, _, _, _, _, .id, _, _, _ => rfl
  | _, _, _, _, _, .var _, _, _, h => by simp [ProdPair] at h
  | _, _, _, _, _, .snoc c e, ρ, hb, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro (ProdPair_rename c ρ hb h.1) (ProdPairElem_rename e ρ hb h.2)

theorem ProdPairElem_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    (e : Elem s1 n) (ρ : Rename s1 s2),
    (∀ x, b1 x = true → b2 (ρ.var x) = true) →
    ProdPairElem b1 e = true → ProdPairElem b2 (e.rename ρ) = true
  | _, _, _, _, _, .top, _, _, _ | _, _, _, _, _, .bot, _, _, _
  | _, _, _, _, _, .unfold, _, _, _ | _, _, _, _, _, .fold, _, _, _
  | _, _, _, _, _, .cvar _, _, _, _ => rfl
  | _, _, _, _, _, .andL, _, _, h | _, _, _, _, _, .andR, _, _, h
  | _, _, _, _, _, .typ _ _ _, _, _, h | _, _, _, _, _, .up _ _ _, _, _, h
  | _, _, _, _, _, .outC _ _, _, _, h => by simp [ProdPairElem] at h
  | _, _, _, _, _, .pair c d, ρ, hb, h => by
      simp only [ProdPairElem, Bool.and_eq_true] at h
      exact band_intro (ProdPair_rename c ρ hb h.1) (ProdPair_rename d ρ hb h.2)
  | _, _, _, _, _, .fld _ c, ρ, hb, h => ProdValid_rename c ρ hb h
  | _, _, _, _, _, .all c d, ρ, hb, h => by
      simp only [ProdPairElem, Bool.and_eq_true] at h
      exact band_intro (ProdValid_rename c ρ hb h.1) (ProdValid_rename d ρ.lift (liftCoerced_mono ρ hb) h.2)
  | _, _, _, _, _, .dn x _ k d, ρ, hb, h => by
      simp only [ProdPairElem, Bool.and_eq_true] at h
      exact band_intro (band_intro (hb x h.1.1) (PureK_rename k ρ hb h.1.2)) (ProdPair_rename d ρ hb h.2)
  | _, _, _, _, _, .inC x _ d, ρ, hb, h => by
      simp only [ProdPairElem, Bool.and_eq_true] at h
      exact band_intro (hb x h.1) (ProdPair_rename d ρ hb h.2)
  | _, _, _, _, _, .fix body, ρ, hb, h => ProdSpine_rename body ρ hb h

theorem ProdValid_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    (c : Co s1 n) (ρ : Rename s1 s2),
    (∀ x, b1 x = true → b2 (ρ.var x) = true) →
    ProdValid b1 c = true → ProdValid b2 (c.rename ρ) = true
  | _, _, _, _, _, .id, _, _, _ | _, _, _, _, _, .var _, _, _, _ => rfl
  | _, _, _, _, _, .snoc c e, ρ, hb, h => by
      simp only [ProdValid, Bool.and_eq_true] at h
      exact band_intro (ProdValid_rename c ρ hb h.1) (ProdValidElem_rename e ρ hb h.2)

theorem ProdValidElem_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    (e : Elem s1 n) (ρ : Rename s1 s2),
    (∀ x, b1 x = true → b2 (ρ.var x) = true) →
    ProdValidElem b1 e = true → ProdValidElem b2 (e.rename ρ) = true
  | _, _, _, _, _, .top, _, _, _ | _, _, _, _, _, .bot, _, _, _
  | _, _, _, _, _, .unfold, _, _, _ | _, _, _, _, _, .fold, _, _, _
  | _, _, _, _, _, .andL, _, _, _ | _, _, _, _, _, .andR, _, _, _
  | _, _, _, _, _, .outC _ _, _, _, _ | _, _, _, _, _, .cvar _, _, _, _ => rfl
  | _, _, _, _, _, .pair c d, ρ, hb, h | _, _, _, _, _, .typ _ c d, ρ, hb, h
  | _, _, _, _, _, .dn _ _ c d, ρ, hb, h => by
      simp only [ProdValidElem, Bool.and_eq_true] at h
      exact band_intro (ProdValid_rename c ρ hb h.1) (ProdValid_rename d ρ hb h.2)
  | _, _, _, _, _, .fld _ c, ρ, hb, h | _, _, _, _, _, .up _ _ c, ρ, hb, h
  | _, _, _, _, _, .inC _ _ c, ρ, hb, h => ProdValid_rename c ρ hb h
  | _, _, _, _, _, .all c d, ρ, hb, h => by
      simp only [ProdValidElem, Bool.and_eq_true] at h
      exact band_intro (ProdValid_rename c ρ hb h.1) (ProdValid_rename d ρ.lift (liftCoerced_mono ρ hb) h.2)
  | _, _, _, _, _, .fix body, ρ, hb, h => ProdSpine_rename body ρ hb h

end

mutual

theorem PureK_crename : ∀ {s n1 n2} {b : BVar s .var → Bool} (c : Co s n1) (f : Fin n1 → Fin n2),
    PureK b (c.crename f) = PureK b c
  | _, _, _, _, .id, _ | _, _, _, _, .var _, _ => rfl
  | _, _, _, _, .snoc c e, f => by simp only [Co.crename, PureK, PureK_crename c f, PureKElem_crename e f]

theorem PureKElem_crename : ∀ {s n1 n2} {b : BVar s .var → Bool} (e : Elem s n1) (f : Fin n1 → Fin n2),
    PureKElem b (e.crename f) = PureKElem b e
  | _, _, _, _, .top, _ | _, _, _, _, .bot, _ | _, _, _, _, .unfold, _ | _, _, _, _, .fold, _
  | _, _, _, _, .andL, _ | _, _, _, _, .andR, _ | _, _, _, _, .outC _ _, _
  | _, _, _, _, .typ _ _ _, _ | _, _, _, _, .cvar _, _ | _, _, _, _, .fix _, _ => rfl
  | _, _, _, _, .pair c d, f | _, _, _, _, .all c d, f => by
      simp only [Elem.crename, PureKElem, PureK_crename c f, PureK_crename d f]
  | _, _, _, _, .fld _ c, f | _, _, _, _, .up _ _ c, f | _, _, _, _, .inC _ _ c, f => by
      simp only [Elem.crename, PureKElem, PureK_crename c f]
  | _, _, _, _, .dn _ _ k d, f => by
      simp only [Elem.crename, PureKElem, PureK_crename k f, PureK_crename d f]

end

mutual

theorem ProdSpine_crename : ∀ {s n1 n2} {b : BVar s .var → Bool} (c : Co s n1) (f : Fin n1 → Fin n2),
    ProdSpine b (c.crename f) = ProdSpine b c
  | _, _, _, _, .id, _ | _, _, _, _, .var _, _ => rfl
  | _, _, _, _, .snoc c e, f => by
      simp only [Co.crename, ProdSpine, ProdSpine_crename c f, ProdSpineElem_crename e f]

theorem ProdSpineElem_crename : ∀ {s n1 n2} {b : BVar s .var → Bool} (e : Elem s n1) (f : Fin n1 → Fin n2),
    ProdSpineElem b (e.crename f) = ProdSpineElem b e
  | _, _, _, _, .top, _ | _, _, _, _, .bot, _ | _, _, _, _, .unfold, _ | _, _, _, _, .fold, _
  | _, _, _, _, .cvar _, _ | _, _, _, _, .andL, _ | _, _, _, _, .andR, _
  | _, _, _, _, .typ _ _ _, _ | _, _, _, _, .up _ _ _, _ | _, _, _, _, .outC _ _, _ => rfl
  | _, _, _, _, .pair c d, f => by
      simp only [Elem.crename, ProdSpineElem, ProdPair_crename c f, ProdPair_crename d f]
  | _, _, _, _, .fld _ c, f => by simp only [Elem.crename, ProdSpineElem, ProdValid_crename c f]
  | _, _, _, _, .all c d, f => by
      simp only [Elem.crename, ProdSpineElem, ProdValid_crename c f, ProdValid_crename d f]
  | _, _, _, _, .dn _ _ k d, f => by
      simp only [Elem.crename, ProdSpineElem, PureK_crename k f, ProdPair_crename d f]
  | _, _, _, _, .inC _ _ d, f => by
      simp only [Elem.crename, ProdSpineElem, ProdPair_crename d f]
  | _, _, _, _, .fix body, f => by simp only [Elem.crename, ProdSpineElem, ProdSpine_crename body _]

theorem ProdPair_crename : ∀ {s n1 n2} {b : BVar s .var → Bool} (c : Co s n1) (f : Fin n1 → Fin n2),
    ProdPair b (c.crename f) = ProdPair b c
  | _, _, _, _, .id, _ | _, _, _, _, .var _, _ => rfl
  | _, _, _, _, .snoc c e, f => by
      simp only [Co.crename, ProdPair, ProdPair_crename c f, ProdPairElem_crename e f]

theorem ProdPairElem_crename : ∀ {s n1 n2} {b : BVar s .var → Bool} (e : Elem s n1) (f : Fin n1 → Fin n2),
    ProdPairElem b (e.crename f) = ProdPairElem b e
  | _, _, _, _, .top, _ | _, _, _, _, .bot, _ | _, _, _, _, .unfold, _ | _, _, _, _, .fold, _
  | _, _, _, _, .cvar _, _ | _, _, _, _, .andL, _ | _, _, _, _, .andR, _
  | _, _, _, _, .typ _ _ _, _ | _, _, _, _, .up _ _ _, _ | _, _, _, _, .outC _ _, _ => rfl
  | _, _, _, _, .pair c d, f => by
      simp only [Elem.crename, ProdPairElem, ProdPair_crename c f, ProdPair_crename d f]
  | _, _, _, _, .fld _ c, f => by simp only [Elem.crename, ProdPairElem, ProdValid_crename c f]
  | _, _, _, _, .all c d, f => by
      simp only [Elem.crename, ProdPairElem, ProdValid_crename c f, ProdValid_crename d f]
  | _, _, _, _, .dn _ _ k d, f => by
      simp only [Elem.crename, ProdPairElem, PureK_crename k f, ProdPair_crename d f]
  | _, _, _, _, .inC _ _ d, f => by
      simp only [Elem.crename, ProdPairElem, ProdPair_crename d f]
  | _, _, _, _, .fix body, f => by simp only [Elem.crename, ProdPairElem, ProdSpine_crename body _]

theorem ProdValid_crename : ∀ {s n1 n2} {b : BVar s .var → Bool} (c : Co s n1) (f : Fin n1 → Fin n2),
    ProdValid b (c.crename f) = ProdValid b c
  | _, _, _, _, .id, _ | _, _, _, _, .var _, _ => rfl
  | _, _, _, _, .snoc c e, f => by
      simp only [Co.crename, ProdValid, ProdValid_crename c f, ProdValidElem_crename e f]

theorem ProdValidElem_crename : ∀ {s n1 n2} {b : BVar s .var → Bool} (e : Elem s n1) (f : Fin n1 → Fin n2),
    ProdValidElem b (e.crename f) = ProdValidElem b e
  | _, _, _, _, .top, _ | _, _, _, _, .bot, _ | _, _, _, _, .unfold, _ | _, _, _, _, .fold, _
  | _, _, _, _, .andL, _ | _, _, _, _, .andR, _ | _, _, _, _, .outC _ _, _ | _, _, _, _, .cvar _, _ => rfl
  | _, _, _, _, .pair c d, f | _, _, _, _, .typ _ c d, f | _, _, _, _, .dn _ _ c d, f
  | _, _, _, _, .all c d, f => by
      simp only [Elem.crename, ProdValidElem, ProdValid_crename c f, ProdValid_crename d f]
  | _, _, _, _, .fld _ c, f | _, _, _, _, .up _ _ c, f | _, _, _, _, .inC _ _ c, f => by
      simp only [Elem.crename, ProdValidElem, ProdValid_crename c f]
  | _, _, _, _, .fix body, f => by simp only [Elem.crename, ProdValidElem, ProdSpine_crename body _]

end

theorem ProdPair_append {b : BVar s .var → Bool} {c : Co s n} : ∀ {d : Co s n},
    ProdPair b c = true → ProdPair b d = true → ProdPair b (c.append d) = true
  | .id, hc, _ => hc
  | .var _, _, hd => by simp [ProdPair] at hd
  | .snoc d e, hc, hd => by
      simp only [ProdPair, Bool.and_eq_true] at hd
      exact band_intro (ProdPair_append hc hd.1) hd.2

theorem ProdValid_append {b : BVar s .var → Bool} {c : Co s n} : ∀ {d : Co s n},
    ProdValid b c = true → ProdValid b d = true → ProdValid b (c.append d) = true
  | .id, hc, _ => hc
  | .var _, _, _ => rfl
  | .snoc d e, hc, hd => by
      simp only [ProdValid, Bool.and_eq_true] at hd
      exact band_intro (ProdValid_append hc hd.1) hd.2

theorem PureK_csubstCo : ∀ {s n1 n2} {b : BVar s .var → Bool} (c : Co s n1)
    (f : Fin n1 → Co s n2), PureK b c = true → PureK b (c.csubstCo f) = true
  | _, _, _, _, .id, _, _ => rfl
  | _, _, _, _, .var _, _, h => h
  | _, _, _, _, .snoc _ (.cvar _), _, h => by simp [PureK, PureKElem] at h
  | _, _, _, _, .snoc c .top, f, h | _, _, _, _, .snoc c .bot, f, h
  | _, _, _, _, .snoc c .unfold, f, h | _, _, _, _, .snoc c .fold, f, h
  | _, _, _, _, .snoc c .andL, f, h | _, _, _, _, .snoc c .andR, f, h
  | _, _, _, _, .snoc c (.outC _ _), f, h => by
      simp only [PureK, Bool.and_eq_true] at h
      exact band_intro (PureK_csubstCo c f h.1) h.2
  | _, _, _, _, .snoc c (.pair d1 d2), f, h => by
      simp only [PureK, PureKElem, Bool.and_eq_true] at h
      exact band_intro (PureK_csubstCo c f h.1)
        (band_intro (PureK_csubstCo d1 f h.2.1) (PureK_csubstCo d2 f h.2.2))
  | _, _, _, _, .snoc c (.fld _ d), f, h => by
      simp only [PureK, PureKElem, Bool.and_eq_true] at h
      exact band_intro (PureK_csubstCo c f h.1) (PureK_csubstCo d f h.2)
  | _, _, _, _, .snoc c (.all d1 d2), f, h => by
      simp only [PureK, PureKElem, Bool.and_eq_true] at h
      exact band_intro (PureK_csubstCo c f h.1)
        (band_intro (PureK_csubstCo d1 f h.2.1) (PureK_csubstCo d2 _ h.2.2))
  | _, _, _, _, .snoc c (.up _ _ k), f, h | _, _, _, _, .snoc c (.inC _ _ k), f, h => by
      simp only [PureK, PureKElem, Bool.and_eq_true] at h
      exact band_intro (PureK_csubstCo c f h.1) (band_intro h.2.1 (PureK_csubstCo k f h.2.2))
  | _, _, _, _, .snoc c (.dn _ _ k d), f, h => by
      simp only [PureK, PureKElem, Bool.and_eq_true] at h
      exact band_intro (PureK_csubstCo c f h.1)
        (band_intro (band_intro h.2.1.1 (PureK_csubstCo k f h.2.1.2)) (PureK_csubstCo d f h.2.2))
  | _, _, _, _, .snoc _ (.typ _ _ _), _, h | _, _, _, _, .snoc _ (.fix _), _, h => by
      simp [PureK, PureKElem] at h

theorem PureK0_csubstCo : ∀ {s n1 n2} (c : Co s n1) (f : Fin n1 → Co s n2),
    PureK0 c = true → PureK0 (c.csubstCo f) = true
  | _, _, _, .id, _, _ | _, _, _, .var _, _, _ => rfl
  | _, _, _, .snoc _ (.cvar _), _, h => by simp [PureK0, PureK0Elem] at h
  | _, _, _, .snoc c .top, f, h | _, _, _, .snoc c .bot, f, h
  | _, _, _, .snoc c .unfold, f, h | _, _, _, .snoc c .fold, f, h
  | _, _, _, .snoc c .andL, f, h | _, _, _, .snoc c .andR, f, h
  | _, _, _, .snoc c (.outC _ _), f, h => by
      simp only [PureK0, Bool.and_eq_true] at h
      exact band_intro (PureK0_csubstCo c f h.1) rfl
  | _, _, _, .snoc c (.pair d1 d2), f, h | _, _, _, .snoc c (.dn _ _ d1 d2), f, h => by
      simp only [PureK0, PureK0Elem, Bool.and_eq_true] at h
      exact band_intro (PureK0_csubstCo c f h.1)
        (band_intro (PureK0_csubstCo d1 f h.2.1) (PureK0_csubstCo d2 f h.2.2))
  | _, _, _, .snoc c (.all d1 d2), f, h => by
      simp only [PureK0, PureK0Elem, Bool.and_eq_true] at h
      exact band_intro (PureK0_csubstCo c f h.1)
        (band_intro (PureK0_csubstCo d1 f h.2.1) (PureK0_csubstCo d2 _ h.2.2))
  | _, _, _, .snoc c (.fld _ d), f, h | _, _, _, .snoc c (.up _ _ d), f, h
  | _, _, _, .snoc c (.inC _ _ d), f, h => by
      simp only [PureK0, PureK0Elem, Bool.and_eq_true] at h
      exact band_intro (PureK0_csubstCo c f h.1) (PureK0_csubstCo d f h.2)
  | _, _, _, .snoc _ (.typ _ _ _), _, h | _, _, _, .snoc _ (.fix _), _, h => by
      simp [PureK0, PureK0Elem] at h

theorem PureK_imp_ProdValid : ∀ {s n} {b : BVar s .var → Bool} (c : Co s n),
    PureK b c = true → ProdValid b c = true
  | _, _, _, .id, _ | _, _, _, .var _, _ => rfl
  | _, _, _, .snoc c e, h => by
      simp only [PureK, Bool.and_eq_true] at h
      refine band_intro (PureK_imp_ProdValid c h.1) ?_
      cases e with
      | top | bot | unfold | fold | andL | andR | outC _ _ => rfl
      | pair d1 d2 | all d1 d2 =>
          simp only [PureKElem, Bool.and_eq_true] at h
          exact band_intro (PureK_imp_ProdValid d1 h.2.1) (PureK_imp_ProdValid d2 h.2.2)
      | fld _ d => exact PureK_imp_ProdValid d h.2
      | up _ _ k | inC _ _ k =>
          simp only [PureKElem, Bool.and_eq_true] at h
          exact PureK_imp_ProdValid k h.2.2
      | dn _ _ k d =>
          simp only [PureKElem, Bool.and_eq_true] at h
          exact band_intro (PureK_imp_ProdValid k h.2.1.2) (PureK_imp_ProdValid d h.2.2)
      | typ _ _ _ | cvar _ | fix _ => simp [PureKElem] at h

theorem ProdPair_imp_ProdValid : ∀ {s n} {b : BVar s .var → Bool} (c : Co s n),
    ProdPair b c = true → ProdValid b c = true
  | _, _, _, .id, _ => rfl
  | _, _, _, .var _, h => by simp [ProdPair] at h
  | _, _, _, .snoc c e, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      refine band_intro (ProdPair_imp_ProdValid c h.1) ?_
      cases e with
      | top | bot | unfold | fold | cvar _ => rfl
      | andL | andR | typ _ _ _ | up _ _ _ | outC _ _ => simp [ProdPairElem] at h
      | pair d1 d2 =>
          simp only [ProdPairElem, Bool.and_eq_true] at h
          exact band_intro (ProdPair_imp_ProdValid d1 h.2.1) (ProdPair_imp_ProdValid d2 h.2.2)
      | fld _ _ | fix _ | all _ _ => exact h.2
      | dn _ _ k d =>
          simp only [ProdPairElem, Bool.and_eq_true] at h
          exact band_intro (PureK_imp_ProdValid k h.2.1.2) (ProdPair_imp_ProdValid d h.2.2)
      | inC _ _ d =>
          simp only [ProdPairElem, Bool.and_eq_true] at h
          exact ProdPair_imp_ProdValid d h.2.2

mutual

theorem ProdSpine_csubstCo : ∀ {s n1 n2} {b : BVar s .var → Bool} (c : Co s n1)
    (f : Fin n1 → Co s n2),
    (∀ i, ProdPair b (f i) = true) →
    ProdSpine b c = true → ProdSpine b (c.csubstCo f) = true
  | _, _, _, _, .id, _, _, _ => rfl
  | _, _, _, _, .var _, _, _, h => by simp [ProdSpine] at h
  | _, _, _, _, .snoc _ (.cvar _), _, _, h => by simp [ProdSpine, ProdSpineElem] at h
  | _, _, _, _, .snoc c .top, f, hf, h | _, _, _, _, .snoc c .bot, f, hf, h
  | _, _, _, _, .snoc c .unfold, f, hf, h | _, _, _, _, .snoc c .fold, f, hf, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (ProdSpine_csubstCo c f hf h.1) rfl
  | _, _, _, _, .snoc _ .andL, _, _, h | _, _, _, _, .snoc _ .andR, _, _, h
  | _, _, _, _, .snoc _ (.typ _ _ _), _, _, h | _, _, _, _, .snoc _ (.up _ _ _), _, _, h
  | _, _, _, _, .snoc _ (.outC _ _), _, _, h => by simp [ProdSpine, ProdSpineElem] at h
  | _, _, _, _, .snoc c (.pair d1 d2), f, hf, h => by
      simp only [ProdSpine, ProdSpineElem, Bool.and_eq_true] at h
      exact band_intro (ProdSpine_csubstCo c f hf h.1)
        (band_intro (ProdPair_csubstCo d1 f hf h.2.1) (ProdPair_csubstCo d2 f hf h.2.2))
  | _, _, _, _, .snoc c (.fld _ d), f, hf, h => by
      simp only [ProdSpine, ProdSpineElem, Bool.and_eq_true] at h
      exact band_intro (ProdSpine_csubstCo c f hf h.1) (ProdValid_csubstCo d f hf h.2)
  | _, _, _, _, .snoc c (.all d1 d2), f, hf, h => by
      simp only [ProdSpine, ProdSpineElem, Bool.and_eq_true] at h
      refine band_intro (ProdSpine_csubstCo c f hf h.1) (band_intro
        (ProdValid_csubstCo d1 f hf h.2.1)
        (ProdValid_csubstCo d2 _ (fun i => ProdPair_rename _ Rename.succ (fun _ hx => hx) (hf i)) h.2.2))
  | _, _, _, _, .snoc c (.dn _ _ k d), f, hf, h => by
      simp only [ProdSpine, ProdSpineElem, Bool.and_eq_true] at h
      exact band_intro (ProdSpine_csubstCo c f hf h.1)
        (band_intro (band_intro h.2.1.1 (PureK_csubstCo k f h.2.1.2))
          (ProdPair_csubstCo d f hf h.2.2))
  | _, _, _, _, .snoc c (.inC _ _ d), f, hf, h => by
      simp only [ProdSpine, ProdSpineElem, Bool.and_eq_true] at h
      exact band_intro (ProdSpine_csubstCo c f hf h.1)
        (band_intro h.2.1 (ProdPair_csubstCo d f hf h.2.2))
  | _, _, _, _, .snoc c (.fix body), f, hf, h => by
      simp only [ProdSpine, ProdSpineElem, Bool.and_eq_true] at h
      refine band_intro (ProdSpine_csubstCo c f hf h.1) ?_
      refine ProdSpine_csubstCo body _ ?_ h.2
      intro i; cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [Fin.cases_succ, Co.cweaken, ProdPair_crename]; exact hf j

theorem ProdPair_csubstCo : ∀ {s n1 n2} {b : BVar s .var → Bool} (c : Co s n1)
    (f : Fin n1 → Co s n2),
    (∀ i, ProdPair b (f i) = true) →
    ProdPair b c = true → ProdPair b (c.csubstCo f) = true
  | _, _, _, _, .id, _, _, _ => rfl
  | _, _, _, _, .var _, _, _, h => by simp [ProdPair] at h
  | _, _, _, _, .snoc c (.cvar i), f, hf, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact ProdPair_append (ProdPair_csubstCo c f hf h.1) (hf i)
  | _, _, _, _, .snoc c .top, f, hf, h | _, _, _, _, .snoc c .bot, f, hf, h
  | _, _, _, _, .snoc c .unfold, f, hf, h | _, _, _, _, .snoc c .fold, f, hf, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro (ProdPair_csubstCo c f hf h.1) rfl
  | _, _, _, _, .snoc _ .andL, _, _, h | _, _, _, _, .snoc _ .andR, _, _, h
  | _, _, _, _, .snoc _ (.typ _ _ _), _, _, h | _, _, _, _, .snoc _ (.up _ _ _), _, _, h
  | _, _, _, _, .snoc _ (.outC _ _), _, _, h => by simp [ProdPair, ProdPairElem] at h
  | _, _, _, _, .snoc c (.pair d1 d2), f, hf, h => by
      simp only [ProdPair, ProdPairElem, Bool.and_eq_true] at h
      exact band_intro (ProdPair_csubstCo c f hf h.1)
        (band_intro (ProdPair_csubstCo d1 f hf h.2.1) (ProdPair_csubstCo d2 f hf h.2.2))
  | _, _, _, _, .snoc c (.fld _ d), f, hf, h => by
      simp only [ProdPair, ProdPairElem, Bool.and_eq_true] at h
      exact band_intro (ProdPair_csubstCo c f hf h.1) (ProdValid_csubstCo d f hf h.2)
  | _, _, _, _, .snoc c (.all d1 d2), f, hf, h => by
      simp only [ProdPair, ProdPairElem, Bool.and_eq_true] at h
      refine band_intro (ProdPair_csubstCo c f hf h.1) (band_intro
        (ProdValid_csubstCo d1 f hf h.2.1)
        (ProdValid_csubstCo d2 _ (fun i => ProdPair_rename _ Rename.succ (fun _ hx => hx) (hf i)) h.2.2))
  | _, _, _, _, .snoc c (.dn _ _ k d), f, hf, h => by
      simp only [ProdPair, ProdPairElem, Bool.and_eq_true] at h
      exact band_intro (ProdPair_csubstCo c f hf h.1)
        (band_intro (band_intro h.2.1.1 (PureK_csubstCo k f h.2.1.2))
          (ProdPair_csubstCo d f hf h.2.2))
  | _, _, _, _, .snoc c (.inC _ _ d), f, hf, h => by
      simp only [ProdPair, ProdPairElem, Bool.and_eq_true] at h
      exact band_intro (ProdPair_csubstCo c f hf h.1)
        (band_intro h.2.1 (ProdPair_csubstCo d f hf h.2.2))
  | _, _, _, _, .snoc c (.fix body), f, hf, h => by
      simp only [ProdPair, ProdPairElem, Bool.and_eq_true] at h
      refine band_intro (ProdPair_csubstCo c f hf h.1) ?_
      refine ProdSpine_csubstCo body _ ?_ h.2
      intro i; cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [Fin.cases_succ, Co.cweaken, ProdPair_crename]; exact hf j

theorem ProdValid_csubstCo : ∀ {s n1 n2} {b : BVar s .var → Bool} (c : Co s n1)
    (f : Fin n1 → Co s n2),
    (∀ i, ProdPair b (f i) = true) →
    ProdValid b c = true → ProdValid b (c.csubstCo f) = true
  | _, _, _, _, .id, _, _, _ | _, _, _, _, .var _, _, _, _ => rfl
  | _, _, _, _, .snoc c (.cvar i), f, hf, h => by
      simp only [ProdValid, Bool.and_eq_true] at h
      exact ProdValid_append (ProdValid_csubstCo c f hf h.1) (ProdPair_imp_ProdValid _ (hf i))
  | _, _, _, _, .snoc c .top, f, hf, h | _, _, _, _, .snoc c .bot, f, hf, h
  | _, _, _, _, .snoc c .unfold, f, hf, h | _, _, _, _, .snoc c .fold, f, hf, h
  | _, _, _, _, .snoc c .andL, f, hf, h | _, _, _, _, .snoc c .andR, f, hf, h
  | _, _, _, _, .snoc c (.outC _ _), f, hf, h => by
      simp only [ProdValid, Bool.and_eq_true] at h
      exact band_intro (ProdValid_csubstCo c f hf h.1) rfl
  | _, _, _, _, .snoc c (.pair d1 d2), f, hf, h | _, _, _, _, .snoc c (.typ _ d1 d2), f, hf, h
  | _, _, _, _, .snoc c (.dn _ _ d1 d2), f, hf, h => by
      simp only [ProdValid, ProdValidElem, Bool.and_eq_true] at h
      exact band_intro (ProdValid_csubstCo c f hf h.1)
        (band_intro (ProdValid_csubstCo d1 f hf h.2.1) (ProdValid_csubstCo d2 f hf h.2.2))
  | _, _, _, _, .snoc c (.fld _ d), f, hf, h | _, _, _, _, .snoc c (.up _ _ d), f, hf, h
  | _, _, _, _, .snoc c (.inC _ _ d), f, hf, h => by
      simp only [ProdValid, ProdValidElem, Bool.and_eq_true] at h
      exact band_intro (ProdValid_csubstCo c f hf h.1) (ProdValid_csubstCo d f hf h.2)
  | _, _, _, _, .snoc c (.all d1 d2), f, hf, h => by
      simp only [ProdValid, ProdValidElem, Bool.and_eq_true] at h
      refine band_intro (ProdValid_csubstCo c f hf h.1) (band_intro
        (ProdValid_csubstCo d1 f hf h.2.1)
        (ProdValid_csubstCo d2 _ (fun i => ProdPair_rename _ Rename.succ (fun _ hx => hx) (hf i)) h.2.2))
  | _, _, _, _, .snoc c (.fix body), f, hf, h => by
      simp only [ProdValid, ProdValidElem, Bool.and_eq_true] at h
      refine band_intro (ProdValid_csubstCo c f hf h.1) ?_
      refine ProdSpine_csubstCo body _ ?_ h.2
      intro i; cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [Fin.cases_succ, Co.cweaken, ProdPair_crename]; exact hf j

end

/-! ## 2. `CoTy` renaming, `crename`, `csubstCo`, and `CoSub` -/

theorem Ctx.Defs.rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (hl : ∀ x, Γ1.bare x = true → Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    (hb : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true)
    {y : BVar s1 .var} {A : Label} {T : Ty s1}
    (hdef : Γ1.Defs y A T) : Γ2.Defs (ρ.var y) A (T.rename ρ) := by
  obtain ⟨hby, T0, U, hly, hrec, hmem, rfl⟩ := hdef
  refine ⟨hb y hby, T0.rename ρ.lift, U.rename ρ.lift, ?_, hrec.rename ρ.lift, ?_, ?_⟩
  · rw [hl y hby, hly]; rfl
  · rw [member_rename, hmem]; rfl
  · exact Ty.substVar_rename U y ρ

theorem CoEnv.rename_cons {Φ : CoEnv s1 n} {e : CoEntry s1} {ρ : Rename s1 s2} :
    (Φ.cons e).rename ρ = (Φ.rename ρ).cons (e.1.map ρ.var, e.2.1.rename ρ, e.2.2.rename ρ) := by
  funext i; cases i using Fin.cases <;> rfl

theorem CoEnv.rename_weaken {Φ : CoEnv s1 n} {ρ : Rename s1 s2} :
    Φ.weaken.rename ρ.lift = (Φ.rename ρ).weaken := by
  funext i
  simp only [CoEnv.weaken, CoEnv.rename]
  rcases Φ i with ⟨o, S, T⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · cases o <;> rfl
  · exact Ty.weaken_rename S ρ
  · exact Ty.weaken_rename T ρ

theorem CoEnv.empty_weaken {s : Sig} : (CoEnv.empty (s := s)).weaken = CoEnv.empty := by
  funext i; exact nomatch i

theorem SubjLe.map {o1 o2 : Option (BVar s1 .var)} (h : SubjLe o1 o2) (f : BVar s1 .var → BVar s2 .var) :
    SubjLe (o1.map f) (o2.map f) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

theorem CoTy.rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {Φ : CoEnv s1 n} {o : Option (BVar s1 .var)}
    {c : Co s1 n} {src : Src s1} {T : Ty s1} (h : CoTy Γ1 Φ o c src T)
    (ρ : Rename s1 s2)
    (hl : ∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    (hb : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true) :
    CoTy Γ2 (Φ.rename ρ) (o.map ρ.var) (c.rename ρ) (src.rename ρ) (T.rename ρ) := by
  induction h generalizing s2 Γ2 with
  | id => exact .id
  | var => rw [← hl _]; exact .var
  | top _ ih => exact .top (ih ρ hl hb)
  | bot _ ih => exact .bot (ih ρ hl hb)
  | unfold _ ih =>
      rw [Ty.substVar_rename]
      exact .unfold (ih ρ hl hb)
  | fold _ ih =>
      have h1 := ih ρ hl hb
      rw [Ty.substVar_rename] at h1
      exact .fold h1
  | andL _ ih => exact .andL (ih ρ hl hb)
  | andR _ ih => exact .andR (ih ρ hl hb)
  | pair _ _ _ ihc ih1 ih2 => exact .pair (ihc ρ hl hb) (ih1 ρ hl hb) (ih2 ρ hl hb)
  | fld _ _ ihc ihd => exact .fld (ihc ρ hl hb) (ihd ρ hl hb)
  | typ _ _ _ ihc ih1 ih2 => exact .typ (ihc ρ hl hb) (ih1 ρ hl hb) (ih2 ρ hl hb)
  | all _ _ _ ihc ih1 ih2 =>
      refine .all (ihc ρ hl hb) (ih1 ρ hl hb) ?_
      have h2 := ih2 (Γ2 := Γ2.cons _ false) ρ.lift
        (fun x => by
          cases x with
          | here => exact (Ty.weaken_rename _ ρ).symm
          | there y =>
              show (Γ2.lookup (ρ.var y)).weaken = (Ty.weaken _).rename ρ.lift
              rw [hl y, Ty.weaken_rename])
        (liftCoerced_mono ρ hb)
      rwa [CoEnv.rename_weaken] at h2
  | up _ _ ihc ihk => exact .up (ihc ρ hl hb) (ihk ρ hl hb)
  | dn _ _ _ ihc ihk ihd => exact .dn (ihc ρ hl hb) (ihk ρ hl hb) (ihd ρ hl hb)
  | inC _ hdef _ ihc ihd =>
      exact .inC (ihc ρ hl hb) (hdef.rename (fun x _ => hl x) hb) (ihd ρ hl hb)
  | outC _ hdef ih =>
      exact .outC (ih ρ hl hb) (hdef.rename (fun x _ => hl x) hb)
  | cvar _ hΦ hle ih =>
      refine .cvar (ih ρ hl hb) ?_ (hle.map ρ.var)
      simp only [CoEnv.rename, hΦ]
  | fix _ hp _ hle ihc ihb =>
      refine .fix (ihc ρ hl hb) (ProdSpine_rename _ ρ hb hp) ?_ (hle.map ρ.var)
      have hb' := ihb ρ hl hb
      rwa [CoEnv.rename_cons] at hb'

theorem CoTy.weaken {Γ : Ctx s} {Φ : CoEnv s n} {o : Option (BVar s .var)}
    {c : Co s n} {src : Src s} {T S : Ty s} {isBare : Bool}
    (h : CoTy Γ Φ o c src T) :
    CoTy (Γ.cons S isBare) Φ.weaken (o.map Rename.succ.var) c.weaken (src.rename Rename.succ) T.weaken :=
  h.rename Rename.succ (fun _ => rfl) (fun _ hx => hx)

theorem CoTy.crename {Γ : Ctx s} {Φ1 : CoEnv s n1} {Φ2 : CoEnv s n2} {o : Option (BVar s .var)}
    {c : Co s n1} {src : Src s} {T : Ty s} (h : CoTy Γ Φ1 o c src T)
    (f : Fin n1 → Fin n2) (hf : ∀ i, Φ2 (f i) = Φ1 i) :
    CoTy Γ Φ2 o (c.crename f) src T := by
  induction h generalizing n2 with
  | id => exact .id
  | var => exact .var
  | top _ ih => exact .top (ih f hf)
  | bot _ ih => exact .bot (ih f hf)
  | unfold _ ih => exact .unfold (ih f hf)
  | fold _ ih => exact .fold (ih f hf)
  | andL _ ih => exact .andL (ih f hf)
  | andR _ ih => exact .andR (ih f hf)
  | pair _ _ _ ihc ih1 ih2 => exact .pair (ihc f hf) (ih1 f hf) (ih2 f hf)
  | fld _ _ ihc ihd => exact .fld (ihc f hf) (ihd f hf)
  | typ _ _ _ ihc ih1 ih2 => exact .typ (ihc f hf) (ih1 f hf) (ih2 f hf)
  | all _ _ _ ihc ih1 ih2 =>
      refine .all (ihc f hf) (ih1 f hf)
        (ih2 (Φ2 := Φ2.weaken) f (fun i => by simp only [CoEnv.weaken, CoEnv.rename, hf]))
  | up _ _ ihc ihk => exact .up (ihc f hf) (ihk f hf)
  | dn _ _ _ ihc ihk ihd => exact .dn (ihc f hf) (ihk f hf) (ihd f hf)
  | inC _ hdef _ ihc ihd => exact .inC (ihc f hf) hdef (ihd f hf)
  | outC _ hdef ih => exact .outC (ih f hf) hdef
  | cvar _ hΦ hle ih => exact .cvar (ih f hf) (by rw [hf, hΦ]) hle
  | fix _ hp _ hle ihc ihb =>
      refine .fix (ihc f hf) (by rw [ProdSpine_crename]; exact hp) ?_ hle
      refine ihb (Φ2 := Φ2.cons _) (Fin.cases 0 (fun j => (f j).succ)) (fun i => ?_)
      cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [Fin.cases_succ, CoEnv.cons, hf]

def Co.ofClosed (c : Co s 0) : Co s n := c.crename (fun i => nomatch i)

theorem CoTy.ofClosed {Γ : Ctx s} {Φ : CoEnv s n} {o : Option (BVar s .var)}
    {c : Co s 0} {src : Src s} {T : Ty s} (h : CoTy Γ CoEnv.empty o c src T) :
    CoTy Γ Φ o c.ofClosed src T :=
  h.crename (fun i => nomatch i) (fun i => nomatch i)

theorem CoTy.csubstCo {Γ : Ctx s} {Φ1 : CoEnv s n1} {Φ2 : CoEnv s n2} {o : Option (BVar s .var)}
    {c : Co s n1} {src : Src s} {T : Ty s} (h : CoTy Γ Φ1 o c src T)
    (f : Fin n1 → Co s n2)
    (hf : ∀ i, let (o', S, U) := Φ1 i; CoTy Γ Φ2 o' (f i) (.ty S) U ∧ ProdPair Γ.bare (f i) = true) :
    CoTy Γ Φ2 o (c.csubstCo f) src T := by
  induction h generalizing n2 with
  | id => exact .id
  | var => exact .var
  | top _ ih => exact .top (ih f hf)
  | bot _ ih => exact .bot (ih f hf)
  | unfold _ ih => exact .unfold (ih f hf)
  | fold _ ih => exact .fold (ih f hf)
  | andL _ ih => exact .andL (ih f hf)
  | andR _ ih => exact .andR (ih f hf)
  | pair _ _ _ ihc ih1 ih2 => exact .pair (ihc f hf) (ih1 f hf) (ih2 f hf)
  | fld _ _ ihc ihd => exact .fld (ihc f hf) (ihd f hf)
  | typ _ _ _ ihc ih1 ih2 => exact .typ (ihc f hf) (ih1 f hf) (ih2 f hf)
  | all _ _ _ ihc ih1 ih2 =>
      refine .all (ihc f hf) (ih1 f hf)
        (ih2 (Φ2 := Φ2.weaken) (fun i => (f i).weaken) (fun i => ?_))
      have hfi := hf i
      simp only [CoEnv.weaken, CoEnv.rename]
      exact ⟨hfi.1.weaken, ProdPair_rename _ Rename.succ (fun _ hx => hx) hfi.2⟩
  | up _ _ ihc ihk => exact .up (ihc f hf) (ihk f hf)
  | dn _ _ _ ihc ihk ihd => exact .dn (ihc f hf) (ihk f hf) (ihd f hf)
  | inC _ hdef _ ihc ihd => exact .inC (ihc f hf) hdef (ihd f hf)
  | outC _ hdef ih => exact .outC (ih f hf) hdef
  | @cvar _ _ _ _ _ _ _ _ i _ _ _ hΦ hle ih =>
      have hfi := hf i
      rw [hΦ] at hfi
      exact (ih f hf).append (hfi.1.subj_mono hle)
  | fix _ hp _ hle ihc ihb =>
      refine .fix (ihc f hf) (ProdSpine_csubstCo _ _ (fun i => ?_) hp) ?_ hle
      · cases i using Fin.cases with
        | zero => rfl
        | succ j => simp only [Fin.cases_succ, Co.cweaken, ProdPair_crename]; exact (hf j).2
      · refine ihb (Φ2 := Φ2.cons _) (Fin.cases (.one (.cvar 0)) (fun j => (f j).cweaken)) (fun i => ?_)
        cases i using Fin.cases with
        | zero => exact ⟨.cvar .id rfl (.inr rfl), rfl⟩
        | succ j =>
            have hfj := hf j
            simp only [Fin.cases_succ, CoEnv.cons]
            exact ⟨hfj.1.crename Fin.succ (fun _ => rfl), by simp [Co.cweaken, ProdPair_crename, hfj.2]⟩

theorem CoTy.subst0 {Γ : Ctx s} {Φ : CoEnv s n} {o' : Option (BVar s .var)}
    {body : Co s (n + 1)} {e : Co s n} {S T : Ty s}
    (hb : CoTy Γ (Φ.cons (o', S, T)) o' body (.ty S) T)
    (he : CoTy Γ Φ o' e (.ty S) T) (hp : ProdPair Γ.bare e = true) :
    CoTy Γ Φ o' (body.subst0 e) (.ty S) T := by
  refine hb.csubstCo (Fin.cases e (fun j => .one (.cvar j))) (fun i => ?_)
  cases i using Fin.cases with
  | zero => exact ⟨he, hp⟩
  | succ j =>
      simp only [Fin.cases_succ, CoEnv.cons]
      rcases hΦ : Φ j with ⟨oj, Sj, Uj⟩
      exact ⟨.cvar .id hΦ (.inr rfl), rfl⟩

/-! ## 3. Coerced substitution `CoSub` -/

structure CoSub (s1 s2 : Sig) where
  ρ : Rename s1 s2
  η : BVar s1 .var → Co s2 0

def CoSub.lift (σ : CoSub s1 s2) : CoSub (s1,x) (s2,x) where
  ρ := σ.ρ.lift
  η
    | .here => .var .here
    | .there y => (σ.η y).weaken

def CoSub.inst (z : BVar s .var) (d : Co s 0) : CoSub (s,x) s where
  ρ := Rename.subst z
  η
    | .here => d
    | .there y => .var y

mutual

def Co.csubst : Co s1 n → CoSub s1 s2 → Co s2 n
  | .id, _ => .id
  | .var x, σ => (σ.η x).ofClosed
  | .snoc c e, σ => .snoc (c.csubst σ) (e.csubst σ)

def Elem.csubst : Elem s1 n → CoSub s1 s2 → Elem s2 n
  | .top, _ => .top
  | .bot, _ => .bot
  | .unfold, _ => .unfold
  | .fold, _ => .fold
  | .andL, _ => .andL
  | .andR, _ => .andR
  | .pair c d, σ => .pair (c.csubst σ) (d.csubst σ)
  | .fld a c, σ => .fld a (c.csubst σ)
  | .typ A c d, σ => .typ A (c.csubst σ) (d.csubst σ)
  | .all c d, σ => .all (c.csubst σ) (d.csubst σ.lift)
  | .up x A k, σ => .up (σ.ρ.var x) A (k.csubst σ)
  | .dn x A k d, σ => .dn (σ.ρ.var x) A (k.csubst σ) (d.csubst σ)
  | .inC x A d, σ => .inC (σ.ρ.var x) A (d.csubst σ)
  | .outC x A, σ => .outC (σ.ρ.var x) A
  | .cvar i, _ => .cvar i
  | .fix body, σ => .fix (body.csubst σ)

end

def CoSub.Ok (Γ1 : Ctx s1) (Γ2 : Ctx s2) (σ : CoSub s1 s2) : Prop :=
  (∀ x, CoTy Γ2 CoEnv.empty (some (σ.ρ.var x)) (σ.η x) (.var (σ.ρ.var x)) ((Γ1.lookup x).rename σ.ρ)) ∧
  (∀ x, Γ1.bare x = true →
    Γ2.bare (σ.ρ.var x) = true ∧
    σ.η x = .var (σ.ρ.var x) ∧
    Γ2.lookup (σ.ρ.var x) = (Γ1.lookup x).rename σ.ρ)

theorem CoSub.Ok.lift {Γ1 : Ctx s1} {Γ2 : Ctx s2} {σ : CoSub s1 s2}
    (hok : σ.Ok Γ1 Γ2) (S : Ty s1) (isBare : Bool) :
    σ.lift.Ok (Γ1.cons S isBare) (Γ2.cons (S.rename σ.ρ) isBare) := by
  constructor
  · intro x
    cases x with
    | here =>
        show CoTy (Γ2.cons (S.rename σ.ρ) isBare) CoEnv.empty (some .here) (.var .here) (.var .here)
          (S.weaken.rename σ.ρ.lift)
        rw [Ty.weaken_rename]
        exact .var
    | there y =>
        show CoTy (Γ2.cons (S.rename σ.ρ) isBare) CoEnv.empty (some (σ.ρ.var y).there)
          (σ.η y).weaken (.var (σ.ρ.var y).there) ((Γ1.lookup y).weaken.rename σ.ρ.lift)
        rw [Ty.weaken_rename]
        have h := (hok.1 y).weaken (S := S.rename σ.ρ) (isBare := isBare)
        rwa [CoEnv.empty_weaken] at h
  · intro x hbx
    cases x with
    | here =>
        refine ⟨hbx, rfl, ?_⟩
        exact (Ty.weaken_rename S σ.ρ).symm
    | there y =>
        obtain ⟨hb, hη, hl⟩ := hok.2 y hbx
        refine ⟨hb, by simp [CoSub.lift, Co.weaken, hη, Co.rename], ?_⟩
        show (Γ2.lookup (σ.ρ.var y)).weaken = (Γ1.lookup y).weaken.rename σ.ρ.lift
        rw [hl, Ty.weaken_rename]

theorem CoSub.Ok.inst {Γ : Ctx s} {S : Ty s} {z : BVar s .var} {d : Co s 0}
    (hd : CoTy Γ CoEnv.empty (some z) d (.var z) S) :
    (CoSub.inst z d).Ok (Γ.cons S false) Γ := by
  constructor
  · intro x
    cases x with
    | here =>
        show CoTy Γ CoEnv.empty (some z) d (.var z) (S.weaken.substVar z)
        rwa [Ty.weaken_substVar]
    | there y =>
        show CoTy Γ CoEnv.empty (some y) (.var y) (.var y) ((Γ.lookup y).weaken.substVar z)
        rw [Ty.weaken_substVar]
        exact .var
  · intro x hbx
    cases x with
    | here => simp [Ctx.cons] at hbx
    | there y =>
        refine ⟨hbx, rfl, ?_⟩
        show Γ.lookup y = (Γ.lookup y).weaken.substVar z
        exact (Ty.weaken_substVar (Γ.lookup y) z).symm

theorem CoSub.Ok.instBare {Γ : Ctx s} {T : Ty s} {z : BVar s .var}
    (hbl : Γ.bare z = true) (hl : Γ.lookup z = T) :
    (CoSub.inst z (.var z)).Ok (Γ.cons T true) Γ := by
  constructor
  · intro x
    cases x with
    | here =>
        show CoTy Γ CoEnv.empty (some z) (.var z) (.var z) (T.weaken.substVar z)
        rw [Ty.weaken_substVar, ← hl]
        exact .var
    | there y =>
        show CoTy Γ CoEnv.empty (some y) (.var y) (.var y) ((Γ.lookup y).weaken.substVar z)
        rw [Ty.weaken_substVar]
        exact .var
  · intro x hbx
    cases x with
    | here =>
        refine ⟨hbl, rfl, ?_⟩
        show Γ.lookup z = T.weaken.substVar z
        rw [Ty.weaken_substVar, hl]
    | there y =>
        refine ⟨hbx, rfl, ?_⟩
        show Γ.lookup y = (Γ.lookup y).weaken.substVar z
        exact (Ty.weaken_substVar (Γ.lookup y) z).symm

theorem CoSub.bare_lift {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool} {σ : CoSub s1 s2}
    (hb : ∀ x, b1 x = true → b2 (σ.ρ.var x) = true ∧ σ.η x = .var (σ.ρ.var x)) :
    ∀ x, liftCoerced b1 x = true →
      liftCoerced b2 (σ.lift.ρ.var x) = true ∧ σ.lift.η x = .var (σ.lift.ρ.var x)
  | .here, h => by simp [liftCoerced] at h
  | .there y, h => by
      obtain ⟨h1, h2⟩ := hb y h
      exact ⟨h1, by simp [CoSub.lift, Co.weaken, h2, Co.rename]⟩

mutual

theorem PureK_csubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    (c : Co s1 n) (σ : CoSub s1 s2),
    (∀ x, b1 x = true → b2 (σ.ρ.var x) = true ∧ σ.η x = .var (σ.ρ.var x)) →
    PureK b1 c = true → PureK b2 (c.csubst σ) = true
  | _, _, _, _, _, .id, _, _, _ => rfl
  | _, _, _, _, _, .var x, σ, hb, h => by
      obtain ⟨h1, h2⟩ := hb x h
      simp [Co.csubst, h2, Co.ofClosed, Co.crename, PureK, h1]
  | _, _, _, _, _, .snoc c e, σ, hb, h => by
      simp only [PureK, Bool.and_eq_true] at h
      exact band_intro (PureK_csubst c σ hb h.1) (PureKElem_csubst e σ hb h.2)

theorem PureKElem_csubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    (e : Elem s1 n) (σ : CoSub s1 s2),
    (∀ x, b1 x = true → b2 (σ.ρ.var x) = true ∧ σ.η x = .var (σ.ρ.var x)) →
    PureKElem b1 e = true → PureKElem b2 (e.csubst σ) = true
  | _, _, _, _, _, .top, _, _, _ | _, _, _, _, _, .bot, _, _, _
  | _, _, _, _, _, .unfold, _, _, _ | _, _, _, _, _, .fold, _, _, _
  | _, _, _, _, _, .andL, _, _, _ | _, _, _, _, _, .andR, _, _, _ => rfl
  | _, _, _, _, _, .pair c d, σ, hb, h => by
      simp only [PureKElem, Bool.and_eq_true] at h
      exact band_intro (PureK_csubst c σ hb h.1) (PureK_csubst d σ hb h.2)
  | _, _, _, _, _, .fld _ c, σ, hb, h => PureK_csubst c σ hb h
  | _, _, _, _, _, .all c d, σ, hb, h => by
      simp only [PureKElem, Bool.and_eq_true] at h
      exact band_intro (PureK_csubst c σ hb h.1) (PureK_csubst d σ.lift (CoSub.bare_lift hb) h.2)
  | _, _, _, _, _, .up x _ k, σ, hb, h | _, _, _, _, _, .inC x _ k, σ, hb, h => by
      simp only [PureKElem, Bool.and_eq_true] at h
      exact band_intro (hb x h.1).1 (PureK_csubst k σ hb h.2)
  | _, _, _, _, _, .dn x _ k d, σ, hb, h => by
      simp only [PureKElem, Bool.and_eq_true] at h
      exact band_intro (band_intro (hb x h.1.1).1 (PureK_csubst k σ hb h.1.2)) (PureK_csubst d σ hb h.2)
  | _, _, _, _, _, .outC x _, σ, hb, h => (hb x h).1
  | _, _, _, _, _, .typ _ _ _, _, _, h | _, _, _, _, _, .cvar _, _, _, h
  | _, _, _, _, _, .fix _, _, _, h => by simp [PureKElem] at h

end

theorem ProdValid_ofClosed {b : BVar s .var → Bool} {c : Co s 0} (h : ProdValid b c = true) :
    ProdValid b (c.ofClosed (n := n)) = true := by
  simp only [Co.ofClosed, ProdValid_crename]; exact h

theorem CoTy.prodValid {Γ : Ctx s} {Φ : CoEnv s n} {o : Option (BVar s .var)}
    {c : Co s n} {src : Src s} {T : Ty s} (h : CoTy Γ Φ o c src T) :
    ProdValid Γ.bare c = true := by
  induction h with
  | id | var => rfl
  | top _ ih | bot _ ih | unfold _ ih | fold _ ih | andL _ ih | andR _ ih
  | outC _ _ ih | cvar _ _ _ ih => exact band_intro ih rfl
  | pair _ _ _ ihc ih1 ih2 => exact band_intro ihc (band_intro ih1 ih2)
  | fld _ _ ihc ihd | up _ _ ihc ihd | inC _ _ _ ihc ihd => exact band_intro ihc ihd
  | typ _ _ _ ihc ih1 ih2 | all _ _ _ ihc ih1 ih2 | dn _ _ _ ihc ih1 ih2 =>
      exact band_intro ihc (band_intro ih1 ih2)
  | fix _ hp _ _ ihc _ => exact band_intro ihc hp

mutual

theorem ProdSpine_csubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    (c : Co s1 n) (σ : CoSub s1 s2),
    (∀ x, ProdValid b2 (σ.η x) = true) →
    (∀ x, b1 x = true → b2 (σ.ρ.var x) = true ∧ σ.η x = .var (σ.ρ.var x)) →
    ProdSpine b1 c = true → ProdSpine b2 (c.csubst σ) = true
  | _, _, _, _, _, .id, _, _, _, _ => rfl
  | _, _, _, _, _, .var _, _, _, _, h => by simp [ProdSpine] at h
  | _, _, _, _, _, .snoc c e, σ, hv, hb, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h
      exact band_intro (ProdSpine_csubst c σ hv hb h.1) (ProdSpineElem_csubst e σ hv hb h.2)

theorem ProdSpineElem_csubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    (e : Elem s1 n) (σ : CoSub s1 s2),
    (∀ x, ProdValid b2 (σ.η x) = true) →
    (∀ x, b1 x = true → b2 (σ.ρ.var x) = true ∧ σ.η x = .var (σ.ρ.var x)) →
    ProdSpineElem b1 e = true → ProdSpineElem b2 (e.csubst σ) = true
  | _, _, _, _, _, .top, _, _, _, _ | _, _, _, _, _, .bot, _, _, _, _
  | _, _, _, _, _, .unfold, _, _, _, _ | _, _, _, _, _, .fold, _, _, _, _ => rfl
  | _, _, _, _, _, .cvar _, _, _, _, h | _, _, _, _, _, .andL, _, _, _, h
  | _, _, _, _, _, .andR, _, _, _, h | _, _, _, _, _, .typ _ _ _, _, _, _, h
  | _, _, _, _, _, .up _ _ _, _, _, _, h | _, _, _, _, _, .outC _ _, _, _, _, h => by
      simp [ProdSpineElem] at h
  | _, _, _, _, _, .pair c d, σ, hv, hb, h => by
      simp only [ProdSpineElem, Bool.and_eq_true] at h
      exact band_intro (ProdPair_csubst c σ hv hb h.1) (ProdPair_csubst d σ hv hb h.2)
  | _, _, _, _, _, .fld _ c, σ, hv, hb, h => ProdValid_csubst c σ hv hb h
  | _, _, _, _, _, .all c d, σ, hv, hb, h => by
      simp only [ProdSpineElem, Bool.and_eq_true] at h
      refine band_intro (ProdValid_csubst c σ hv hb h.1) (ProdValid_csubst d σ.lift ?_ (CoSub.bare_lift hb) h.2)
      intro x; cases x with
      | here => rfl
      | there y => exact ProdValid_rename _ Rename.succ (fun _ hx => hx) (hv y)
  | _, _, _, _, _, .dn x _ k d, σ, hv, hb, h => by
      simp only [ProdSpineElem, Bool.and_eq_true] at h
      exact band_intro (band_intro (hb x h.1.1).1 (PureK_csubst k σ hb h.1.2))
        (ProdPair_csubst d σ hv hb h.2)
  | _, _, _, _, _, .inC x _ d, σ, hv, hb, h => by
      simp only [ProdSpineElem, Bool.and_eq_true] at h
      exact band_intro (hb x h.1).1 (ProdPair_csubst d σ hv hb h.2)
  | _, _, _, _, _, .fix body, σ, hv, hb, h => ProdSpine_csubst body σ hv hb h

theorem ProdPair_csubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    (c : Co s1 n) (σ : CoSub s1 s2),
    (∀ x, ProdValid b2 (σ.η x) = true) →
    (∀ x, b1 x = true → b2 (σ.ρ.var x) = true ∧ σ.η x = .var (σ.ρ.var x)) →
    ProdPair b1 c = true → ProdPair b2 (c.csubst σ) = true
  | _, _, _, _, _, .id, _, _, _, _ => rfl
  | _, _, _, _, _, .var _, _, _, _, h => by simp [ProdPair] at h
  | _, _, _, _, _, .snoc c e, σ, hv, hb, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      exact band_intro (ProdPair_csubst c σ hv hb h.1) (ProdPairElem_csubst e σ hv hb h.2)

theorem ProdPairElem_csubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    (e : Elem s1 n) (σ : CoSub s1 s2),
    (∀ x, ProdValid b2 (σ.η x) = true) →
    (∀ x, b1 x = true → b2 (σ.ρ.var x) = true ∧ σ.η x = .var (σ.ρ.var x)) →
    ProdPairElem b1 e = true → ProdPairElem b2 (e.csubst σ) = true
  | _, _, _, _, _, .top, _, _, _, _ | _, _, _, _, _, .bot, _, _, _, _
  | _, _, _, _, _, .unfold, _, _, _, _ | _, _, _, _, _, .fold, _, _, _, _
  | _, _, _, _, _, .cvar _, _, _, _, _ => rfl
  | _, _, _, _, _, .andL, _, _, _, h | _, _, _, _, _, .andR, _, _, _, h
  | _, _, _, _, _, .typ _ _ _, _, _, _, h | _, _, _, _, _, .up _ _ _, _, _, _, h
  | _, _, _, _, _, .outC _ _, _, _, _, h => by simp [ProdPairElem] at h
  | _, _, _, _, _, .pair c d, σ, hv, hb, h => by
      simp only [ProdPairElem, Bool.and_eq_true] at h
      exact band_intro (ProdPair_csubst c σ hv hb h.1) (ProdPair_csubst d σ hv hb h.2)
  | _, _, _, _, _, .fld _ c, σ, hv, hb, h => ProdValid_csubst c σ hv hb h
  | _, _, _, _, _, .all c d, σ, hv, hb, h => by
      simp only [ProdPairElem, Bool.and_eq_true] at h
      refine band_intro (ProdValid_csubst c σ hv hb h.1) (ProdValid_csubst d σ.lift ?_ (CoSub.bare_lift hb) h.2)
      intro x; cases x with
      | here => rfl
      | there y => exact ProdValid_rename _ Rename.succ (fun _ hx => hx) (hv y)
  | _, _, _, _, _, .dn x _ k d, σ, hv, hb, h => by
      simp only [ProdPairElem, Bool.and_eq_true] at h
      exact band_intro (band_intro (hb x h.1.1).1 (PureK_csubst k σ hb h.1.2))
        (ProdPair_csubst d σ hv hb h.2)
  | _, _, _, _, _, .inC x _ d, σ, hv, hb, h => by
      simp only [ProdPairElem, Bool.and_eq_true] at h
      exact band_intro (hb x h.1).1 (ProdPair_csubst d σ hv hb h.2)
  | _, _, _, _, _, .fix body, σ, hv, hb, h => ProdSpine_csubst body σ hv hb h

theorem ProdValid_csubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    (c : Co s1 n) (σ : CoSub s1 s2),
    (∀ x, ProdValid b2 (σ.η x) = true) →
    (∀ x, b1 x = true → b2 (σ.ρ.var x) = true ∧ σ.η x = .var (σ.ρ.var x)) →
    ProdValid b1 c = true → ProdValid b2 (c.csubst σ) = true
  | _, _, _, _, _, .id, _, _, _, _ => rfl
  | _, _, _, _, _, .var x, σ, hv, _, _ => ProdValid_ofClosed (hv x)
  | _, _, _, _, _, .snoc c e, σ, hv, hb, h => by
      simp only [ProdValid, Bool.and_eq_true] at h
      exact band_intro (ProdValid_csubst c σ hv hb h.1) (ProdValidElem_csubst e σ hv hb h.2)

theorem ProdValidElem_csubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    (e : Elem s1 n) (σ : CoSub s1 s2),
    (∀ x, ProdValid b2 (σ.η x) = true) →
    (∀ x, b1 x = true → b2 (σ.ρ.var x) = true ∧ σ.η x = .var (σ.ρ.var x)) →
    ProdValidElem b1 e = true → ProdValidElem b2 (e.csubst σ) = true
  | _, _, _, _, _, .top, _, _, _, _ | _, _, _, _, _, .bot, _, _, _, _
  | _, _, _, _, _, .unfold, _, _, _, _ | _, _, _, _, _, .fold, _, _, _, _
  | _, _, _, _, _, .andL, _, _, _, _ | _, _, _, _, _, .andR, _, _, _, _
  | _, _, _, _, _, .outC _ _, _, _, _, _ | _, _, _, _, _, .cvar _, _, _, _, _ => rfl
  | _, _, _, _, _, .pair c d, σ, hv, hb, h | _, _, _, _, _, .typ _ c d, σ, hv, hb, h
  | _, _, _, _, _, .dn _ _ c d, σ, hv, hb, h => by
      simp only [ProdValidElem, Bool.and_eq_true] at h
      exact band_intro (ProdValid_csubst c σ hv hb h.1) (ProdValid_csubst d σ hv hb h.2)
  | _, _, _, _, _, .fld _ c, σ, hv, hb, h | _, _, _, _, _, .up _ _ c, σ, hv, hb, h
  | _, _, _, _, _, .inC _ _ c, σ, hv, hb, h => ProdValid_csubst c σ hv hb h
  | _, _, _, _, _, .all c d, σ, hv, hb, h => by
      simp only [ProdValidElem, Bool.and_eq_true] at h
      refine band_intro (ProdValid_csubst c σ hv hb h.1) (ProdValid_csubst d σ.lift ?_ (CoSub.bare_lift hb) h.2)
      intro x; cases x with
      | here => rfl
      | there y => exact ProdValid_rename _ Rename.succ (fun _ hx => hx) (hv y)
  | _, _, _, _, _, .fix body, σ, hv, hb, h => ProdSpine_csubst body σ hv hb h

end

theorem CoTy.csubst {Γ1 : Ctx s1} {Γ2 : Ctx s2} {Φ : CoEnv s1 n} {o : Option (BVar s1 .var)}
    {c : Co s1 n} {src : Src s1} {T : Ty s1} (h : CoTy Γ1 Φ o c src T)
    {σ : CoSub s1 s2} (hok : σ.Ok Γ1 Γ2) :
    CoTy Γ2 (Φ.rename σ.ρ) (o.map σ.ρ.var) (c.csubst σ) (src.rename σ.ρ) (T.rename σ.ρ) := by
  induction h generalizing s2 Γ2 with
  | id => exact .id
  | var => exact (hok.1 _).ofClosed
  | top _ ih => exact .top (ih hok)
  | bot _ ih => exact .bot (ih hok)
  | unfold _ ih =>
      rw [Ty.substVar_rename]
      exact .unfold (ih hok)
  | fold _ ih =>
      have h1 := ih hok
      rw [Ty.substVar_rename] at h1
      exact .fold h1
  | andL _ ih => exact .andL (ih hok)
  | andR _ ih => exact .andR (ih hok)
  | pair _ _ _ ihc ih1 ih2 => exact .pair (ihc hok) (ih1 hok) (ih2 hok)
  | fld _ _ ihc ihd => exact .fld (ihc hok) (ihd hok)
  | typ _ _ _ ihc ih1 ih2 => exact .typ (ihc hok) (ih1 hok) (ih2 hok)
  | all _ _ _ ihc ih1 ih2 =>
      refine .all (ihc hok) (ih1 hok) ?_
      have h2 := ih2 (hok.lift _ false)
      simp only [CoSub.lift] at h2
      rwa [CoEnv.rename_weaken] at h2
  | up _ _ ihc ihk => exact .up (ihc hok) (ihk hok)
  | dn _ _ _ ihc ihk ihd => exact .dn (ihc hok) (ihk hok) (ihd hok)
  | inC _ hdef _ ihc ihd =>
      exact .inC (ihc hok)
        (hdef.rename (fun x hx => (hok.2 x hx).2.2) (fun x hx => (hok.2 x hx).1)) (ihd hok)
  | outC _ hdef ih =>
      exact .outC (ih hok)
        (hdef.rename (fun x hx => (hok.2 x hx).2.2) (fun x hx => (hok.2 x hx).1))
  | cvar _ hΦ hle ih =>
      refine .cvar (ih hok) ?_ (hle.map σ.ρ.var)
      simp only [CoEnv.rename, hΦ]
  | fix _ hp _ hle ihc ihb =>
      refine .fix (ihc hok)
        (ProdSpine_csubst _ σ (fun x => (hok.1 x).prodValid)
          (fun x hx => ⟨(hok.2 x hx).1, (hok.2 x hx).2.1⟩) hp) ?_ (hle.map σ.ρ.var)
      have hb' := ihb hok
      rwa [CoEnv.rename_cons] at hb'

/-! ## 4. Canonical forms for `Base` and `NF` -/

theorem Comp.trans {A B C : Ty s} (h1 : Comp A B) (h2 : Comp B C) : Comp A C := by
  induction h1 with
  | refl => exact h2
  | left _ ih => exact .left (ih h2)
  | right _ ih => exact .right (ih h2)

theorem Record.not_comp_bot {R : Ty s} (hr : Record R) (hc : Comp R .bot) : False := by
  induction hr with
  | typ | fld => cases hc
  | and _ _ _ ih1 ih2 => cases hc with | left h => exact ih1 h | right h => exact ih2 h

theorem Record.not_comp_sel {R : Ty s} (hr : Record R) {p : Path s} {A : Label}
    (hc : Comp R (.sel p A)) : False := by
  induction hr with
  | typ | fld => cases hc
  | and _ _ _ ih1 ih2 => cases hc with | left h => exact ih1 h | right h => exact ih2 h

theorem Record.not_comp_mu {R : Ty s} (hr : Record R) {U : Ty (s,x)}
    (hc : Comp R (.mu U)) : False := by
  induction hr with
  | typ | fld => cases hc
  | and _ _ _ ih1 ih2 => cases hc with | left h => exact ih1 h | right h => exact ih2 h

theorem Record.not_comp_all {R : Ty s} (hr : Record R) {S : Ty s} {U : Ty (s,x)}
    (hc : Comp R (.all S U)) : False := by
  induction hr with
  | typ | fld => cases hc
  | and _ _ _ ih1 ih2 => cases hc with | left h => exact ih1 h | right h => exact ih2 h

theorem Base.of_wf {Γ : Ctx s} (hwf : Γ.WF) {x : BVar s .var} {c : Co s 0} {T : Ty s}
    (hb : Base c) (ht : CoTy Γ CoEnv.empty (some x) c (.var x) T) :
    (c = .var x ∧ T = Γ.lookup x) ∨
    (∃ T0, Γ.lookup x = .mu T0 ∧ Record T0 ∧ Comp (T0.substVar x) T) := by
  induction hb generalizing T with
  | var =>
      cases ht
      exact .inl ⟨rfl, rfl⟩
  | unfold hb ih =>
      cases ht with
      | unfold ht0 =>
          rcases ih ht0 with ⟨rfl, hlu⟩ | ⟨T0, hlu, hrec, hcomp⟩
          · obtain ⟨_, ⟨T0, hlu', hrec⟩ | ⟨S1, T1, hlu'⟩⟩ := hwf x
            · rw [hlu'] at hlu; cases hlu
              exact .inr ⟨_, hlu', hrec, .refl⟩
            · rw [hlu'] at hlu; cases hlu
          · exact ((hrec.rename (Rename.subst x)).not_comp_mu hcomp).elim
  | andL hb ih =>
      cases ht with
      | andL ht0 =>
          rcases ih ht0 with ⟨rfl, hlu⟩ | ⟨T0, hlu, hrec, hcomp⟩
          · obtain ⟨_, ⟨T0, hlu', _⟩ | ⟨S1, T1, hlu'⟩⟩ := hwf x <;> rw [hlu'] at hlu <;> cases hlu
          · exact .inr ⟨T0, hlu, hrec, hcomp.trans (.left .refl)⟩
  | andR hb ih =>
      cases ht with
      | andR ht0 =>
          rcases ih ht0 with ⟨rfl, hlu⟩ | ⟨T0, hlu, hrec, hcomp⟩
          · obtain ⟨_, ⟨T0, hlu', _⟩ | ⟨S1, T1, hlu'⟩⟩ := hwf x <;> rw [hlu'] at hlu <;> cases hlu
          · exact .inr ⟨T0, hlu, hrec, hcomp.trans (.right .refl)⟩

theorem Base.of_typ {Γ : Ctx s} (hwf : Γ.WF) {y : BVar s .var} {k : Co s 0} {A : Label} {S T : Ty s}
    (hb : Base k) (ht : CoTy Γ CoEnv.empty (some y) k (.var y) (.typ A S T)) :
    S = T ∧ Γ.Defs y A T := by
  rcases hb.of_wf hwf ht with ⟨rfl, hlu⟩ | ⟨T0, hlu, hrec, hcomp⟩
  · obtain ⟨_, ⟨_, hlu', _⟩ | ⟨_, _, hlu'⟩⟩ := hwf y <;> rw [hlu'] at hlu <;> cases hlu
  · obtain ⟨hST, hmem⟩ := member_of_comp_typ (hrec.rename (Rename.subst y)) hcomp
    rw [member_rename] at hmem
    cases hm0 : member T0 A with
    | none => rw [hm0] at hmem; cases hmem
    | some U =>
        rw [hm0] at hmem; cases hmem
        exact ⟨hST, (hwf y).1, T0, U, hlu, hrec, hm0, rfl⟩

theorem Base.of_fld {Γ : Ctx s} (hwf : Γ.WF) {x : BVar s .var} {c : Co s 0} {a : Label} {T : Ty s}
    (hb : Base c) (ht : CoTy Γ CoEnv.empty (some x) c (.var x) (.fld a T)) :
    ∃ T0 U, Γ.lookup x = .mu T0 ∧ Record T0 ∧ fieldMember T0 a = some U ∧ T = U.substVar x := by
  rcases hb.of_wf hwf ht with ⟨rfl, hlu⟩ | ⟨T0, hlu, hrec, hcomp⟩
  · obtain ⟨_, ⟨_, hlu', _⟩ | ⟨_, _, hlu'⟩⟩ := hwf x <;> rw [hlu'] at hlu <;> cases hlu
  · have hmem := fieldMember_of_comp_fld (hrec.rename (Rename.subst x)) hcomp
    rw [fieldMember_rename] at hmem
    cases hm0 : fieldMember T0 a with
    | none => rw [hm0] at hmem; cases hmem
    | some U =>
        rw [hm0] at hmem; cases hmem
        exact ⟨T0, U, hlu, hrec, hm0, rfl⟩

theorem NF.not_bot {Γ : Ctx s} (hwf : Γ.WF) {x : BVar s .var} {c : Co s 0}
    (hn : NF c) (ht : CoTy Γ CoEnv.empty (some x) c (.var x) .bot) : False := by
  cases hn with
  | base hb =>
      rcases hb.of_wf hwf ht with ⟨rfl, hlu⟩ | ⟨_, _, hrec, hcomp⟩
      · obtain ⟨_, ⟨_, hlu', _⟩ | ⟨_, _, hlu'⟩⟩ := hwf x <;> rw [hlu'] at hlu <;> cases hlu
      · exact (hrec.rename (Rename.subst x)).not_comp_bot hcomp
  | top | fold | pair | fld | typ | all | inC => cases ht

theorem NF.of_sel {Γ : Ctx s} (hwf : Γ.WF) {x y : BVar s .var} {c : Co s 0} {A : Label}
    (hn : NF c) (ht : CoTy Γ CoEnv.empty (some x) c (.var x) (.sel (.var y) A)) :
    ∃ c' d, c = .snoc c' (.inC y A d) ∧ NF c' := by
  cases hn with
  | base hb =>
      rcases hb.of_wf hwf ht with ⟨rfl, hlu⟩ | ⟨_, _, hrec, hcomp⟩
      · obtain ⟨_, ⟨_, hlu', _⟩ | ⟨_, _, hlu'⟩⟩ := hwf x <;> rw [hlu'] at hlu <;> cases hlu
      · exact ((hrec.rename (Rename.subst x)).not_comp_sel hcomp).elim
  | inC hn' =>
      cases ht
      exact ⟨_, _, rfl, hn'⟩
  | top | fold | pair | fld | typ | all => cases ht

theorem NF.of_mu {Γ : Ctx s} {x : BVar s .var} {c : Co s 0} {U : Ty (s,x)}
    (hn : NF c) (ht : CoTy Γ CoEnv.empty (some x) c (.var x) (.mu U)) :
    Base c ∨ ∃ c', c = .snoc c' .fold ∧ NF c' := by
  cases hn with
  | base hb => exact .inl hb
  | fold hn' => exact .inr ⟨_, rfl, hn'⟩
  | top | pair | fld | typ | all | inC => cases ht

theorem NF.of_and {Γ : Ctx s} {x : BVar s .var} {c : Co s 0} {S U : Ty s}
    (hn : NF c) (ht : CoTy Γ CoEnv.empty (some x) c (.var x) (.and S U)) :
    Base c ∨ ∃ c' d1 d2, c = .snoc c' (.pair d1 d2) ∧ NF c' := by
  cases hn with
  | base hb => exact .inl hb
  | pair hn' => exact .inr ⟨_, _, _, rfl, hn'⟩
  | top | fold | fld | typ | all | inC => cases ht

theorem NF.of_typ {Γ : Ctx s} {y : BVar s .var} {k : Co s 0} {A : Label} {S T : Ty s}
    (hn : NF k) (ht : CoTy Γ CoEnv.empty (some y) k (.var y) (.typ A S T)) :
    Base k ∨ ∃ k' d1 d2, k = .snoc k' (.typ A d1 d2) ∧ NF k' := by
  cases hn with
  | base hb => exact .inl hb
  | typ hn' => cases ht; exact .inr ⟨_, _, _, rfl, hn'⟩
  | top | fold | pair | fld | all | inC => cases ht

theorem NF.of_fld {Γ : Ctx s} {x : BVar s .var} {c : Co s 0} {a : Label} {T : Ty s}
    (hn : NF c) (ht : CoTy Γ CoEnv.empty (some x) c (.var x) (.fld a T)) :
    Base c ∨ ∃ c' d, c = .snoc c' (.fld a d) ∧ NF c' := by
  cases hn with
  | base hb => exact .inl hb
  | fld hn' => cases ht; exact .inr ⟨_, _, rfl, hn'⟩
  | top | fold | pair | typ | all | inC => cases ht

theorem NF.of_all {Γ : Ctx s} (hwf : Γ.WF) {x : BVar s .var} {c : Co s 0} {S : Ty s} {U : Ty (s,x)}
    (hn : NF c) (ht : CoTy Γ CoEnv.empty (some x) c (.var x) (.all S U)) :
    (c = .var x ∧ Γ.lookup x = .all S U) ∨ ∃ c' d1 d2, c = .snoc c' (.all d1 d2) ∧ NF c' := by
  cases hn with
  | base hb =>
      rcases hb.of_wf hwf ht with ⟨rfl, hlu⟩ | ⟨_, _, hrec, hcomp⟩
      · exact .inl ⟨rfl, hlu.symm⟩
      · exact ((hrec.rename (Rename.subst x)).not_comp_all hcomp).elim
  | all hn' => exact .inr ⟨_, _, _, rfl, hn'⟩
  | top | fold | pair | fld | typ | inC => cases ht

/-! ## 5. Preservation and Progress of `Step` under the ONE judgment `CoTy` -/

theorem Step.preservation {Γ : Ctx s} (hwf : Γ.WF) {x : BVar s .var} {c c' : Co s 0} {T : Ty s}
    (ht : CoTy Γ CoEnv.empty (some x) c (.var x) T) (st : Step c c') :
    CoTy Γ CoEnv.empty (some x) c' (.var x) T := by
  induction st generalizing x T with
  | snocL st' ih =>
      cases ht with
      | top h => exact .top (ih h)
      | bot h => exact .bot (ih h)
      | unfold h => exact .unfold (ih h)
      | fold h => exact .fold (ih h)
      | andL h => exact .andL (ih h)
      | andR h => exact .andR (ih h)
      | pair h h1 h2 => exact .pair (ih h) h1 h2
      | fld h hd => exact .fld (ih h) hd
      | typ h h1 h2 => exact .typ (ih h) h1 h2
      | all h h1 h2 => exact .all (ih h) h1 h2
      | up h hk => exact .up (ih h) hk
      | dn h hk hd => exact .dn (ih h) hk hd
      | inC h hdef hd => exact .inC (ih h) hdef hd
      | outC h hdef => exact .outC (ih h) hdef
      | cvar => rename_i i _ _ _; exact nomatch i
      | fix h hp hb hle => exact .fix (ih h) hp hb hle
  | upK _ _ ih =>
      cases ht with
      | up hc hk => exact .up hc (ih hk)
  | dnK _ _ ih =>
      cases ht with
      | dn hc hk hd => exact .dn hc (ih hk) hd
  | foldUnfold _ =>
      cases ht with
      | unfold h =>
          cases h with
          | fold hc => exact hc
  | pairAndL _ =>
      cases ht with
      | andL h =>
          cases h with
          | pair hc h1 _ => exact hc.append h1
  | pairAndR _ =>
      cases ht with
      | andR h =>
          cases h with
          | pair hc _ h2 => exact hc.append h2
  | upTyp _ _ =>
      cases ht with
      | up hc hk =>
          cases hk with
          | typ hk' _ hd2 => exact (CoTy.up hc hk').append (hd2.subj_mono (.inl rfl))
  | upBase _ hbk =>
      cases ht with
      | up hc hk =>
          obtain ⟨_, hdef⟩ := hbk.of_typ hwf hk
          exact .outC hc hdef
  | dnTyp _ _ =>
      cases ht with
      | dn hc hk hd =>
          cases hk with
          | typ hk' hd1 _ => exact .dn hc hk' (hd.append (hd1.subj_mono (.inl rfl)))
  | dnBase _ hbk =>
      cases ht with
      | dn hc hk hd =>
          obtain ⟨hST, hdef⟩ := hbk.of_typ hwf hk
          rw [hST] at hd
          exact .inC hc hdef hd
  | inOut _ =>
      cases ht with
      | outC h hdef2 =>
          cases h with
          | inC hc hdef1 hd =>
              have heq := hdef1.det hdef2
              rw [← heq]
              exact hc.append hd
  | fix _ _ =>
      cases ht with
      | fix hc hp hbody hle =>
          exact hc.append
            ((hbody.subst0 (.fix .id hp hbody (.inr rfl)) (band_intro (a := true) rfl hp)).subj_mono hle)

theorem Step.progress_aux {Γ : Ctx s} {n : Nat} {Φ : CoEnv s n}
    {o : Option (BVar s .var)} {c : Co s n} {src : Src s} {T : Ty s}
    (ht : CoTy Γ Φ o c src T) :
    Γ.WF → ∀ (hn0 : n = 0), hn0 ▸ Φ = CoEnv.empty → ∀ (x : BVar s .var),
      src = .var x → o = some x →
      NF (hn0 ▸ c) ∨ ∃ c', Step (hn0 ▸ c) c' := by
  induction ht with
  | id => intro _ _ _ _ hs _; cases hs
  | var =>
      intro _ hn0 _ _ _ _
      subst hn0
      exact .inl (.base .var)
  | top _ ih =>
      intro hwf hn0 hΦ x hs ho; subst hn0
      rcases ih hwf rfl hΦ x hs ho with hn | ⟨c', st⟩
      · exact .inl (.top hn)
      · exact .inr ⟨_, .snocL st⟩
  | bot hc ih =>
      intro hwf hn0 hΦ x hs ho; subst hn0; subst hs; subst ho; subst hΦ
      rcases ih hwf rfl rfl x rfl rfl with hn | ⟨c', st⟩
      · exact (hn.not_bot hwf hc).elim
      · exact .inr ⟨_, .snocL st⟩
  | unfold hc ih =>
      intro hwf hn0 hΦ x hs ho; subst hn0; subst hs; cases ho; subst hΦ
      rcases ih hwf rfl rfl _ rfl rfl with hn | ⟨c', st⟩
      · rcases hn.of_mu hc with hb | ⟨c', rfl, hn'⟩
        · exact .inl (.base (.unfold hb))
        · exact .inr ⟨c', .foldUnfold hn'⟩
      · exact .inr ⟨_, .snocL st⟩
  | fold _ ih =>
      intro hwf hn0 hΦ x hs ho; subst hn0
      rcases ih hwf rfl hΦ x hs ho with hn | ⟨c', st⟩
      · exact .inl (.fold hn)
      · exact .inr ⟨_, .snocL st⟩
  | andL hc ih =>
      intro hwf hn0 hΦ x hs ho; subst hn0; subst hs; subst ho; subst hΦ
      rcases ih hwf rfl rfl x rfl rfl with hn | ⟨c', st⟩
      · rcases hn.of_and hc with hb | ⟨c', d1, d2, rfl, hn'⟩
        · exact .inl (.base (.andL hb))
        · exact .inr ⟨_, .pairAndL hn'⟩
      · exact .inr ⟨_, .snocL st⟩
  | andR hc ih =>
      intro hwf hn0 hΦ x hs ho; subst hn0; subst hs; subst ho; subst hΦ
      rcases ih hwf rfl rfl x rfl rfl with hn | ⟨c', st⟩
      · rcases hn.of_and hc with hb | ⟨c', d1, d2, rfl, hn'⟩
        · exact .inl (.base (.andR hb))
        · exact .inr ⟨_, .pairAndR hn'⟩
      · exact .inr ⟨_, .snocL st⟩
  | pair _ _ _ ihc _ _ =>
      intro hwf hn0 hΦ x hs ho; subst hn0
      rcases ihc hwf rfl hΦ x hs ho with hn | ⟨c', st⟩
      · exact .inl (.pair hn)
      · exact .inr ⟨_, .snocL st⟩
  | fld _ _ ihc _ =>
      intro hwf hn0 hΦ x hs ho; subst hn0
      rcases ihc hwf rfl hΦ x hs ho with hn | ⟨c', st⟩
      · exact .inl (.fld hn)
      · exact .inr ⟨_, .snocL st⟩
  | typ _ _ _ ihc _ _ =>
      intro hwf hn0 hΦ x hs ho; subst hn0
      rcases ihc hwf rfl hΦ x hs ho with hn | ⟨c', st⟩
      · exact .inl (.typ hn)
      · exact .inr ⟨_, .snocL st⟩
  | all _ _ _ ihc _ _ =>
      intro hwf hn0 hΦ x hs ho; subst hn0
      rcases ihc hwf rfl hΦ x hs ho with hn | ⟨c', st⟩
      · exact .inl (.all hn)
      · exact .inr ⟨_, .snocL st⟩
  | up _ hk ihc ihk =>
      intro hwf hn0 hΦ x hs ho; subst hn0; subst hΦ
      rcases ihc hwf rfl rfl x hs ho with hnc | ⟨c', stc⟩
      · rcases ihk hwf rfl rfl _ rfl rfl with hnk | ⟨k', stk⟩
        · rcases hnk.of_typ hk with hbk | ⟨k', d1, d2, rfl, hnk'⟩
          · exact .inr ⟨_, .upBase hnc hbk⟩
          · exact .inr ⟨_, .upTyp hnc hnk'⟩
        · exact .inr ⟨_, .upK hnc stk⟩
      · exact .inr ⟨_, .snocL stc⟩
  | dn _ hk _ ihc ihk _ =>
      intro hwf hn0 hΦ x hs ho; subst hn0; subst hΦ
      rcases ihc hwf rfl rfl x hs ho with hnc | ⟨c', stc⟩
      · rcases ihk hwf rfl rfl _ rfl rfl with hnk | ⟨k', stk⟩
        · rcases hnk.of_typ hk with hbk | ⟨k', d1, d2, rfl, hnk'⟩
          · exact .inr ⟨_, .dnBase hnc hbk⟩
          · exact .inr ⟨_, .dnTyp hnc hnk'⟩
        · exact .inr ⟨_, .dnK hnc stk⟩
      · exact .inr ⟨_, .snocL stc⟩
  | inC _ _ _ ihc _ =>
      intro hwf hn0 hΦ x hs ho; subst hn0
      rcases ihc hwf rfl hΦ x hs ho with hn | ⟨c', st⟩
      · exact .inl (.inC hn)
      · exact .inr ⟨_, .snocL st⟩
  | outC hc _ ihc =>
      intro hwf hn0 hΦ x hs ho; subst hn0; subst hs; subst ho; subst hΦ
      rcases ihc hwf rfl rfl x rfl rfl with hn | ⟨c', st⟩
      · rcases hn.of_sel hwf hc with ⟨c', d, rfl, hn'⟩
        exact .inr ⟨_, .inOut hn'⟩
      · exact .inr ⟨_, .snocL st⟩
  | @cvar _ _ _ _ _ _ _ _ i _ _ _ _ _ _ =>
      intro _ hn0 _ _ _ _; subst hn0; exact nomatch i
  | fix _ hp _ _ ihc _ =>
      intro hwf hn0 hΦ x hs ho; subst hn0
      rcases ihc hwf rfl hΦ x hs ho with hn | ⟨c', st⟩
      · exact .inr ⟨_, .fix hn (ProdSpine_imp_SpineSafe _ hp)⟩
      · exact .inr ⟨_, .snocL st⟩

theorem Step.progress {Γ : Ctx s} (hwf : Γ.WF) {x : BVar s .var} {c : Co s 0} {T : Ty s}
    (ht : CoTy Γ CoEnv.empty (some x) c (.var x) T) :
    NF c ∨ ∃ c', Step c c' :=
  Step.progress_aux ht hwf rfl rfl x rfl rfl

/-! ## 6. Constructive termination via 3 measures `(Elim, Unf, Size)` on `Co` alone -/

mutual

def Elim : Co s n → Nat
  | .id | .var _ => 0
  | .snoc c e => Elim c + Elem.elim e

def Elem.elim : Elem s n → Nat
  | .top | .bot | .unfold | .fold | .fld _ _ | .all _ _ | .cvar _ | .fix _ => 0
  | .andL | .andR | .outC _ _ => 1
  | .pair c d => Elim c + Elim d
  | .typ _ c d => 1 + Elim c + Elim d
  | .inC _ _ d => Elim d
  | .up _ _ k => 1 + (if PureK0 k then 0 else Elim k)
  | .dn _ _ k d => Elim d + (if PureK0 k then 0 else Elim k)

end

mutual

def Unf : Co s n → Nat
  | .id | .var _ => 0
  | .snoc c e => Unf c + Elem.unf e

def Elem.unf : Elem s n → Nat
  | .fix body => 1 + Unf body
  | .up _ _ k | .dn _ _ k _ => Unf k
  | _ => 0

end

mutual

def Size : Co s n → Nat
  | .id => 0
  | .var _ => 1
  | .snoc c e => Size c + Elem.size e

def Elem.size : Elem s n → Nat
  | .top | .bot | .unfold | .fold | .andL | .andR | .outC _ _ | .cvar _ | .fix _ => 1
  | .pair c d => 1 + Size c + Size d
  | .fld _ c => 1 + Size c
  | .typ _ c d => 1 + Size c + Size d
  | .all c d => 1 + Size c + Size d
  | .up _ _ k => 2 + Size k
  | .dn _ _ k d => 2 + Size k + Size d
  | .inC _ _ d => 1 + Size d

end

theorem Elim_append (c : Co s n) : ∀ (d : Co s n), Elim (c.append d) ≤ Elim c + Elim d
  | .id => by simp [Co.append, Elim]
  | .var _ => by simp [Co.append, Elim]
  | .snoc d e => by
      simp only [Co.append, Elim]
      have ih := Elim_append c d
      omega

theorem Unf_append (c : Co s n) : ∀ (d : Co s n), Unf (c.append d) ≤ Unf c + Unf d
  | .id => by simp [Co.append, Unf]
  | .var _ => by simp [Co.append, Unf]
  | .snoc d e => by
      simp only [Co.append, Unf]
      have ih := Unf_append c d
      omega

theorem Size_append (c : Co s n) : ∀ (d : Co s n), Size (c.append d) ≤ Size c + Size d
  | .id => by simp [Co.append, Size]
  | .var _ => by simp [Co.append, Size]
  | .snoc d e => by
      simp only [Co.append, Size]
      have ih := Size_append c d
      omega

theorem Base.size_pos {c : Co s 0} (hb : Base c) : 0 < Size c := by
  cases hb <;> simp [Size, Elem.size] <;> omega

theorem Elim_of_UnderPair : ∀ {s n} (c : Co s n), UnderPair c = true → Elim c = 0
  | _, _, .id, _ => rfl
  | _, _, .var _, h => by simp [UnderPair] at h
  | _, _, .snoc c e, h => by
      simp only [UnderPair, Bool.and_eq_true] at h
      have hc := Elim_of_UnderPair c h.1
      simp only [Elim, hc, Nat.zero_add]
      cases e with
      | top | bot | unfold | fold | cvar _ | fld _ _ | all _ _ | fix _ => rfl
      | andL | andR | typ _ _ _ | up _ _ _ | outC _ _ => simp [UnderPairElem] at h
      | pair d1 d2 =>
          simp only [UnderPairElem, Bool.and_eq_true] at h
          simp [Elem.elim, Elim_of_UnderPair d1 h.2.1, Elim_of_UnderPair d2 h.2.2]
      | dn _ _ k d =>
          simp only [UnderPairElem, Bool.and_eq_true] at h
          simp [Elem.elim, h.2.1, Elim_of_UnderPair d h.2.2]
      | inC _ _ d =>
          simp only [UnderPairElem] at h
          exact Elim_of_UnderPair d h.2

theorem Elim_of_SpineSafe {c : Co s n} (h : SpineSafe c = true) : Elim c = 0 :=
  Elim_of_UnderPair c (SpineSafe_imp_UnderPair c h)

theorem Unf_of_PureK0 : ∀ {s n} (c : Co s n), PureK0 c = true → Unf c = 0
  | _, _, .id, _ | _, _, .var _, _ => rfl
  | _, _, .snoc c e, h => by
      simp only [PureK0, Bool.and_eq_true] at h
      have hc := Unf_of_PureK0 c h.1
      simp only [Unf, hc, Nat.zero_add]
      cases e with
      | up _ _ k => exact Unf_of_PureK0 k h.2
      | dn _ _ k _ =>
          simp only [PureK0Elem, Bool.and_eq_true] at h
          exact Unf_of_PureK0 k h.2.1
      | fix _ => simp [PureK0Elem] at h
      | _ => rfl

theorem Unf_csubstCo_SpineSafe : ∀ {s n1 n2} (c : Co s n1) (f : Fin n1 → Co s n2),
    SpineSafe c = true → Unf (c.csubstCo f) = Unf c
  | _, _, _, .id, _, _ => rfl
  | _, _, _, .var _, _, h => by simp [SpineSafe] at h
  | _, _, _, .snoc _ (.cvar _), _, h => by simp [SpineSafe, SpineSafeElem] at h
  | _, _, _, .snoc c .top, f, h | _, _, _, .snoc c .bot, f, h
  | _, _, _, .snoc c .unfold, f, h | _, _, _, .snoc c .fold, f, h => by
      simp only [SpineSafe, Bool.and_eq_true] at h
      simp only [Co.csubstCo, Elem.csubstCo, Unf, Elem.unf, Unf_csubstCo_SpineSafe c f h.1]
  | _, _, _, .snoc _ .andL, _, h | _, _, _, .snoc _ .andR, _, h
  | _, _, _, .snoc _ (.typ _ _ _), _, h | _, _, _, .snoc _ (.up _ _ _), _, h
  | _, _, _, .snoc _ (.outC _ _), _, h => by simp [SpineSafe, SpineSafeElem] at h
  | _, _, _, .snoc c (.pair _ _), f, h | _, _, _, .snoc c (.fld _ _), f, h
  | _, _, _, .snoc c (.all _ _), f, h | _, _, _, .snoc c (.inC _ _ _), f, h => by
      simp only [SpineSafe, Bool.and_eq_true] at h
      simp only [Co.csubstCo, Elem.csubstCo, Unf, Elem.unf, Unf_csubstCo_SpineSafe c f h.1]
  | _, _, _, .snoc c (.dn _ _ k _), f, h => by
      simp only [SpineSafe, SpineSafeElem, Bool.and_eq_true] at h
      simp only [Co.csubstCo, Elem.csubstCo, Unf, Elem.unf, Unf_csubstCo_SpineSafe c f h.1,
        Unf_of_PureK0 _ (PureK0_csubstCo k f h.2.1), Unf_of_PureK0 _ h.2.1]
  | _, _, _, .snoc c (.fix body), f, h => by
      simp only [SpineSafe, SpineSafeElem, Bool.and_eq_true] at h
      simp only [Co.csubstCo, Elem.csubstCo, Unf, Elem.unf,
        Unf_csubstCo_SpineSafe c f h.1, Unf_csubstCo_SpineSafe body _ h.2]

theorem PureK0_rename : ∀ {s1 s2 n} (c : Co s1 n) (ρ : Rename s1 s2),
    PureK0 (c.rename ρ) = PureK0 c
  | _, _, _, .id, _ | _, _, _, .var _, _ => rfl
  | _, _, _, .snoc c e, ρ => by
      simp only [Co.rename, PureK0, PureK0_rename c ρ]
      cases e with
      | pair d1 d2 | dn _ _ d1 d2 =>
          simp only [Elem.rename, PureK0Elem, PureK0_rename d1 ρ, PureK0_rename d2 ρ]
      | all d1 d2 => simp only [Elem.rename, PureK0Elem, PureK0_rename d1 ρ, PureK0_rename d2 ρ.lift]
      | fld _ d | up _ _ d | inC _ _ d => simp only [Elem.rename, PureK0Elem, PureK0_rename d ρ]
      | _ => rfl

theorem PureK0_crename : ∀ {s n1 n2} (c : Co s n1) (f : Fin n1 → Fin n2),
    PureK0 (c.crename f) = PureK0 c
  | _, _, _, .id, _ | _, _, _, .var _, _ => rfl
  | _, _, _, .snoc c e, f => by
      simp only [Co.crename, PureK0, PureK0_crename c f]
      cases e with
      | pair d1 d2 | dn _ _ d1 d2 | all d1 d2 =>
          simp only [Elem.crename, PureK0Elem, PureK0_crename d1 f, PureK0_crename d2 f]
      | fld _ d | up _ _ d | inC _ _ d => simp only [Elem.crename, PureK0Elem, PureK0_crename d f]
      | _ => rfl

mutual

theorem SpineSafe_rename : ∀ {s1 s2 n} (c : Co s1 n) (ρ : Rename s1 s2),
    SpineSafe (c.rename ρ) = SpineSafe c
  | _, _, _, .id, _ | _, _, _, .var _, _ => rfl
  | _, _, _, .snoc c e, ρ => by
      simp only [Co.rename, SpineSafe, SpineSafe_rename c ρ, SpineSafeElem_rename e ρ]

theorem SpineSafeElem_rename : ∀ {s1 s2 n} (e : Elem s1 n) (ρ : Rename s1 s2),
    SpineSafeElem (e.rename ρ) = SpineSafeElem e
  | _, _, _, .pair d1 d2, ρ => by
      simp only [Elem.rename, SpineSafeElem, UnderPair_rename d1 ρ, UnderPair_rename d2 ρ]
  | _, _, _, .fld _ d, ρ => by simp only [Elem.rename, SpineSafeElem, ValidCo_rename d ρ]
  | _, _, _, .all d1 d2, ρ => by
      simp only [Elem.rename, SpineSafeElem, ValidCo_rename d1 ρ, ValidCo_rename d2 ρ.lift]
  | _, _, _, .dn _ _ k d, ρ => by
      simp only [Elem.rename, SpineSafeElem, PureK0_rename k ρ, UnderPair_rename d ρ]
  | _, _, _, .inC _ _ d, ρ => by simp only [Elem.rename, SpineSafeElem, UnderPair_rename d ρ]
  | _, _, _, .fix body, ρ => by simp only [Elem.rename, SpineSafeElem, SpineSafe_rename body ρ]
  | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _
  | _, _, _, .cvar _, _ | _, _, _, .andL, _ | _, _, _, .andR, _ | _, _, _, .typ _ _ _, _
  | _, _, _, .up _ _ _, _ | _, _, _, .outC _ _, _ => rfl

theorem UnderPair_rename : ∀ {s1 s2 n} (c : Co s1 n) (ρ : Rename s1 s2),
    UnderPair (c.rename ρ) = UnderPair c
  | _, _, _, .id, _ | _, _, _, .var _, _ => rfl
  | _, _, _, .snoc c e, ρ => by
      simp only [Co.rename, UnderPair, UnderPair_rename c ρ, UnderPairElem_rename e ρ]

theorem UnderPairElem_rename : ∀ {s1 s2 n} (e : Elem s1 n) (ρ : Rename s1 s2),
    UnderPairElem (e.rename ρ) = UnderPairElem e
  | _, _, _, .pair d1 d2, ρ => by
      simp only [Elem.rename, UnderPairElem, UnderPair_rename d1 ρ, UnderPair_rename d2 ρ]
  | _, _, _, .fld _ d, ρ => by simp only [Elem.rename, UnderPairElem, ValidCo_rename d ρ]
  | _, _, _, .all d1 d2, ρ => by
      simp only [Elem.rename, UnderPairElem, ValidCo_rename d1 ρ, ValidCo_rename d2 ρ.lift]
  | _, _, _, .dn _ _ k d, ρ => by
      simp only [Elem.rename, UnderPairElem, PureK0_rename k ρ, UnderPair_rename d ρ]
  | _, _, _, .inC _ _ d, ρ => by simp only [Elem.rename, UnderPairElem, UnderPair_rename d ρ]
  | _, _, _, .fix body, ρ => by simp only [Elem.rename, UnderPairElem, SpineSafe_rename body ρ]
  | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _
  | _, _, _, .cvar _, _ | _, _, _, .andL, _ | _, _, _, .andR, _ | _, _, _, .typ _ _ _, _
  | _, _, _, .up _ _ _, _ | _, _, _, .outC _ _, _ => rfl

theorem ValidCo_rename : ∀ {s1 s2 n} (c : Co s1 n) (ρ : Rename s1 s2),
    ValidCo (c.rename ρ) = ValidCo c
  | _, _, _, .id, _ | _, _, _, .var _, _ => rfl
  | _, _, _, .snoc c e, ρ => by
      simp only [Co.rename, ValidCo, ValidCo_rename c ρ, ValidCoElem_rename e ρ]

theorem ValidCoElem_rename : ∀ {s1 s2 n} (e : Elem s1 n) (ρ : Rename s1 s2),
    ValidCoElem (e.rename ρ) = ValidCoElem e
  | _, _, _, .pair d1 d2, ρ | _, _, _, .typ _ d1 d2, ρ | _, _, _, .dn _ _ d1 d2, ρ => by
      simp only [Elem.rename, ValidCoElem, ValidCo_rename d1 ρ, ValidCo_rename d2 ρ]
  | _, _, _, .fld _ d, ρ | _, _, _, .up _ _ d, ρ | _, _, _, .inC _ _ d, ρ => by
      simp only [Elem.rename, ValidCoElem, ValidCo_rename d ρ]
  | _, _, _, .all d1 d2, ρ => by
      simp only [Elem.rename, ValidCoElem, ValidCo_rename d1 ρ, ValidCo_rename d2 ρ.lift]
  | _, _, _, .fix body, ρ => by simp only [Elem.rename, ValidCoElem, SpineSafe_rename body ρ]
  | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _
  | _, _, _, .cvar _, _ | _, _, _, .andL, _ | _, _, _, .andR, _ | _, _, _, .outC _ _, _ => rfl

end

mutual

theorem SpineSafe_crename : ∀ {s n1 n2} (c : Co s n1) (f : Fin n1 → Fin n2),
    SpineSafe (c.crename f) = SpineSafe c
  | _, _, _, .id, _ | _, _, _, .var _, _ => rfl
  | _, _, _, .snoc c e, f => by
      simp only [Co.crename, SpineSafe, SpineSafe_crename c f, SpineSafeElem_crename e f]

theorem SpineSafeElem_crename : ∀ {s n1 n2} (e : Elem s n1) (f : Fin n1 → Fin n2),
    SpineSafeElem (e.crename f) = SpineSafeElem e
  | _, _, _, .pair d1 d2, f => by
      simp only [Elem.crename, SpineSafeElem, UnderPair_crename d1 f, UnderPair_crename d2 f]
  | _, _, _, .fld _ d, f => by simp only [Elem.crename, SpineSafeElem, ValidCo_crename d f]
  | _, _, _, .all d1 d2, f => by
      simp only [Elem.crename, SpineSafeElem, ValidCo_crename d1 f, ValidCo_crename d2 f]
  | _, _, _, .dn _ _ k d, f => by
      simp only [Elem.crename, SpineSafeElem, PureK0_crename k f, UnderPair_crename d f]
  | _, _, _, .inC _ _ d, f => by simp only [Elem.crename, SpineSafeElem, UnderPair_crename d f]
  | _, _, _, .fix body, f => by simp only [Elem.crename, SpineSafeElem, SpineSafe_crename body _]
  | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _
  | _, _, _, .cvar _, _ | _, _, _, .andL, _ | _, _, _, .andR, _ | _, _, _, .typ _ _ _, _
  | _, _, _, .up _ _ _, _ | _, _, _, .outC _ _, _ => rfl

theorem UnderPair_crename : ∀ {s n1 n2} (c : Co s n1) (f : Fin n1 → Fin n2),
    UnderPair (c.crename f) = UnderPair c
  | _, _, _, .id, _ | _, _, _, .var _, _ => rfl
  | _, _, _, .snoc c e, f => by
      simp only [Co.crename, UnderPair, UnderPair_crename c f, UnderPairElem_crename e f]

theorem UnderPairElem_crename : ∀ {s n1 n2} (e : Elem s n1) (f : Fin n1 → Fin n2),
    UnderPairElem (e.crename f) = UnderPairElem e
  | _, _, _, .pair d1 d2, f => by
      simp only [Elem.crename, UnderPairElem, UnderPair_crename d1 f, UnderPair_crename d2 f]
  | _, _, _, .fld _ d, f => by simp only [Elem.crename, UnderPairElem, ValidCo_crename d f]
  | _, _, _, .all d1 d2, f => by
      simp only [Elem.crename, UnderPairElem, ValidCo_crename d1 f, ValidCo_crename d2 f]
  | _, _, _, .dn _ _ k d, f => by
      simp only [Elem.crename, UnderPairElem, PureK0_crename k f, UnderPair_crename d f]
  | _, _, _, .inC _ _ d, f => by simp only [Elem.crename, UnderPairElem, UnderPair_crename d f]
  | _, _, _, .fix body, f => by simp only [Elem.crename, UnderPairElem, SpineSafe_crename body _]
  | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _
  | _, _, _, .cvar _, _ | _, _, _, .andL, _ | _, _, _, .andR, _ | _, _, _, .typ _ _ _, _
  | _, _, _, .up _ _ _, _ | _, _, _, .outC _ _, _ => rfl

theorem ValidCo_crename : ∀ {s n1 n2} (c : Co s n1) (f : Fin n1 → Fin n2),
    ValidCo (c.crename f) = ValidCo c
  | _, _, _, .id, _ | _, _, _, .var _, _ => rfl
  | _, _, _, .snoc c e, f => by
      simp only [Co.crename, ValidCo, ValidCo_crename c f, ValidCoElem_crename e f]

theorem ValidCoElem_crename : ∀ {s n1 n2} (e : Elem s n1) (f : Fin n1 → Fin n2),
    ValidCoElem (e.crename f) = ValidCoElem e
  | _, _, _, .pair d1 d2, f | _, _, _, .typ _ d1 d2, f | _, _, _, .dn _ _ d1 d2, f
  | _, _, _, .all d1 d2, f => by
      simp only [Elem.crename, ValidCoElem, ValidCo_crename d1 f, ValidCo_crename d2 f]
  | _, _, _, .fld _ d, f | _, _, _, .up _ _ d, f | _, _, _, .inC _ _ d, f => by
      simp only [Elem.crename, ValidCoElem, ValidCo_crename d f]
  | _, _, _, .fix body, f => by simp only [Elem.crename, ValidCoElem, SpineSafe_crename body _]
  | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .unfold, _ | _, _, _, .fold, _
  | _, _, _, .cvar _, _ | _, _, _, .andL, _ | _, _, _, .andR, _ | _, _, _, .outC _ _, _ => rfl

end

mutual

theorem SpineSafe_csubstCo : ∀ {s n1 n2} (c : Co s n1) (f : Fin n1 → Co s n2),
    (∀ i, UnderPair (f i) = true) → SpineSafe c = true → SpineSafe (c.csubstCo f) = true
  | _, _, _, .id, _, _, _ => rfl
  | _, _, _, .var _, _, _, h => by simp [SpineSafe] at h
  | _, _, _, .snoc _ (.cvar _), _, _, h => by simp [SpineSafe, SpineSafeElem] at h
  | _, _, _, .snoc c .top, f, hf, h | _, _, _, .snoc c .bot, f, hf, h
  | _, _, _, .snoc c .unfold, f, hf, h | _, _, _, .snoc c .fold, f, hf, h => by
      simp only [SpineSafe, Bool.and_eq_true] at h
      exact band_intro (SpineSafe_csubstCo c f hf h.1) rfl
  | _, _, _, .snoc _ .andL, _, _, h | _, _, _, .snoc _ .andR, _, _, h
  | _, _, _, .snoc _ (.typ _ _ _), _, _, h | _, _, _, .snoc _ (.up _ _ _), _, _, h
  | _, _, _, .snoc _ (.outC _ _), _, _, h => by simp [SpineSafe, SpineSafeElem] at h
  | _, _, _, .snoc c (.pair d1 d2), f, hf, h => by
      simp only [SpineSafe, SpineSafeElem, Bool.and_eq_true] at h
      exact band_intro (SpineSafe_csubstCo c f hf h.1)
        (band_intro (UnderPair_csubstCo d1 f hf h.2.1) (UnderPair_csubstCo d2 f hf h.2.2))
  | _, _, _, .snoc c (.fld _ d), f, hf, h => by
      simp only [SpineSafe, SpineSafeElem, Bool.and_eq_true] at h
      exact band_intro (SpineSafe_csubstCo c f hf h.1) (ValidCo_csubstCo d f hf h.2)
  | _, _, _, .snoc c (.all d1 d2), f, hf, h => by
      simp only [SpineSafe, SpineSafeElem, Bool.and_eq_true] at h
      refine band_intro (SpineSafe_csubstCo c f hf h.1) (band_intro
        (ValidCo_csubstCo d1 f hf h.2.1)
        (ValidCo_csubstCo d2 _ (fun i => by rw [Co.weaken, UnderPair_rename]; exact hf i) h.2.2))
  | _, _, _, .snoc c (.dn _ _ k d), f, hf, h => by
      simp only [SpineSafe, SpineSafeElem, Bool.and_eq_true] at h
      exact band_intro (SpineSafe_csubstCo c f hf h.1)
        (band_intro (PureK0_csubstCo k f h.2.1) (UnderPair_csubstCo d f hf h.2.2))
  | _, _, _, .snoc c (.inC _ _ d), f, hf, h => by
      simp only [SpineSafe, SpineSafeElem, Bool.and_eq_true] at h
      exact band_intro (SpineSafe_csubstCo c f hf h.1) (UnderPair_csubstCo d f hf h.2)
  | _, _, _, .snoc c (.fix body), f, hf, h => by
      simp only [SpineSafe, SpineSafeElem, Bool.and_eq_true] at h
      refine band_intro (SpineSafe_csubstCo c f hf h.1) (SpineSafe_csubstCo body _ ?_ h.2)
      intro i; cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [Fin.cases_succ, Co.cweaken, UnderPair_crename]; exact hf j

theorem UnderPair_csubstCo : ∀ {s n1 n2} (c : Co s n1) (f : Fin n1 → Co s n2),
    (∀ i, UnderPair (f i) = true) → UnderPair c = true → UnderPair (c.csubstCo f) = true
  | _, _, _, .id, _, _, _ => rfl
  | _, _, _, .var _, _, _, h => by simp [UnderPair] at h
  | _, _, _, .snoc c (.cvar i), f, hf, h => by
      simp only [UnderPair, Bool.and_eq_true] at h
      exact UnderPair_append (UnderPair_csubstCo c f hf h.1) (hf i)
  | _, _, _, .snoc c .top, f, hf, h | _, _, _, .snoc c .bot, f, hf, h
  | _, _, _, .snoc c .unfold, f, hf, h | _, _, _, .snoc c .fold, f, hf, h => by
      simp only [UnderPair, Bool.and_eq_true] at h
      exact band_intro (UnderPair_csubstCo c f hf h.1) rfl
  | _, _, _, .snoc _ .andL, _, _, h | _, _, _, .snoc _ .andR, _, _, h
  | _, _, _, .snoc _ (.typ _ _ _), _, _, h | _, _, _, .snoc _ (.up _ _ _), _, _, h
  | _, _, _, .snoc _ (.outC _ _), _, _, h => by simp [UnderPair, UnderPairElem] at h
  | _, _, _, .snoc c (.pair d1 d2), f, hf, h => by
      simp only [UnderPair, UnderPairElem, Bool.and_eq_true] at h
      exact band_intro (UnderPair_csubstCo c f hf h.1)
        (band_intro (UnderPair_csubstCo d1 f hf h.2.1) (UnderPair_csubstCo d2 f hf h.2.2))
  | _, _, _, .snoc c (.fld _ d), f, hf, h => by
      simp only [UnderPair, UnderPairElem, Bool.and_eq_true] at h
      exact band_intro (UnderPair_csubstCo c f hf h.1) (ValidCo_csubstCo d f hf h.2)
  | _, _, _, .snoc c (.all d1 d2), f, hf, h => by
      simp only [UnderPair, UnderPairElem, Bool.and_eq_true] at h
      refine band_intro (UnderPair_csubstCo c f hf h.1) (band_intro
        (ValidCo_csubstCo d1 f hf h.2.1)
        (ValidCo_csubstCo d2 _ (fun i => by rw [Co.weaken, UnderPair_rename]; exact hf i) h.2.2))
  | _, _, _, .snoc c (.dn _ _ k d), f, hf, h => by
      simp only [UnderPair, UnderPairElem, Bool.and_eq_true] at h
      exact band_intro (UnderPair_csubstCo c f hf h.1)
        (band_intro (PureK0_csubstCo k f h.2.1) (UnderPair_csubstCo d f hf h.2.2))
  | _, _, _, .snoc c (.inC _ _ d), f, hf, h => by
      simp only [UnderPair, UnderPairElem, Bool.and_eq_true] at h
      exact band_intro (UnderPair_csubstCo c f hf h.1) (UnderPair_csubstCo d f hf h.2)
  | _, _, _, .snoc c (.fix body), f, hf, h => by
      simp only [UnderPair, UnderPairElem, Bool.and_eq_true] at h
      refine band_intro (UnderPair_csubstCo c f hf h.1) (SpineSafe_csubstCo body _ ?_ h.2)
      intro i; cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [Fin.cases_succ, Co.cweaken, UnderPair_crename]; exact hf j

theorem ValidCo_csubstCo : ∀ {s n1 n2} (c : Co s n1) (f : Fin n1 → Co s n2),
    (∀ i, UnderPair (f i) = true) → ValidCo c = true → ValidCo (c.csubstCo f) = true
  | _, _, _, .id, _, _, _ | _, _, _, .var _, _, _, _ => rfl
  | _, _, _, .snoc c (.cvar i), f, hf, h => by
      simp only [ValidCo, Bool.and_eq_true] at h
      exact ValidCo_append (ValidCo_csubstCo c f hf h.1) (UnderPair_imp_ValidCo _ (hf i))
  | _, _, _, .snoc c .top, f, hf, h | _, _, _, .snoc c .bot, f, hf, h
  | _, _, _, .snoc c .unfold, f, hf, h | _, _, _, .snoc c .fold, f, hf, h
  | _, _, _, .snoc c .andL, f, hf, h | _, _, _, .snoc c .andR, f, hf, h
  | _, _, _, .snoc c (.outC _ _), f, hf, h => by
      simp only [ValidCo, Bool.and_eq_true] at h
      exact band_intro (ValidCo_csubstCo c f hf h.1) rfl
  | _, _, _, .snoc c (.pair d1 d2), f, hf, h | _, _, _, .snoc c (.typ _ d1 d2), f, hf, h
  | _, _, _, .snoc c (.dn _ _ d1 d2), f, hf, h => by
      simp only [ValidCo, ValidCoElem, Bool.and_eq_true] at h
      exact band_intro (ValidCo_csubstCo c f hf h.1)
        (band_intro (ValidCo_csubstCo d1 f hf h.2.1) (ValidCo_csubstCo d2 f hf h.2.2))
  | _, _, _, .snoc c (.fld _ d), f, hf, h | _, _, _, .snoc c (.up _ _ d), f, hf, h
  | _, _, _, .snoc c (.inC _ _ d), f, hf, h => by
      simp only [ValidCo, ValidCoElem, Bool.and_eq_true] at h
      exact band_intro (ValidCo_csubstCo c f hf h.1) (ValidCo_csubstCo d f hf h.2)
  | _, _, _, .snoc c (.all d1 d2), f, hf, h => by
      simp only [ValidCo, ValidCoElem, Bool.and_eq_true] at h
      refine band_intro (ValidCo_csubstCo c f hf h.1) (band_intro
        (ValidCo_csubstCo d1 f hf h.2.1)
        (ValidCo_csubstCo d2 _ (fun i => by rw [Co.weaken, UnderPair_rename]; exact hf i) h.2.2))
  | _, _, _, .snoc c (.fix body), f, hf, h => by
      simp only [ValidCo, ValidCoElem, Bool.and_eq_true] at h
      refine band_intro (ValidCo_csubstCo c f hf h.1) (SpineSafe_csubstCo body _ ?_ h.2)
      intro i; cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [Fin.cases_succ, Co.cweaken, UnderPair_crename]; exact hf j

end

theorem Step.pureK0_pres {c c' : Co s 0} (st : Step c c') (hp : PureK0 c = true) :
    PureK0 c' = true := by
  induction st with
  | snocL _ ih =>
      simp only [PureK0, Bool.and_eq_true] at hp ⊢
      exact ⟨ih hp.1, hp.2⟩
  | upK _ _ ih =>
      simp only [PureK0, PureK0Elem, Bool.and_eq_true] at hp ⊢
      exact ⟨hp.1, ih hp.2⟩
  | dnK _ _ ih =>
      simp only [PureK0, PureK0Elem, Bool.and_eq_true] at hp ⊢
      exact ⟨hp.1, ih hp.2.1, hp.2.2⟩
  | foldUnfold _ =>
      simp only [PureK0, PureK0Elem, Bool.and_eq_true] at hp
      exact hp.1.1
  | pairAndL _ =>
      simp only [PureK0, PureK0Elem, Bool.and_eq_true] at hp
      exact PureK0_append hp.1.1 hp.1.2.1
  | pairAndR _ =>
      simp only [PureK0, PureK0Elem, Bool.and_eq_true] at hp
      exact PureK0_append hp.1.1 hp.1.2.2
  | upTyp _ _ | dnTyp _ _ | fix _ _ => simp [PureK0, PureK0Elem] at hp
  | upBase _ _ =>
      simp only [PureK0, PureK0Elem, Bool.and_eq_true] at hp
      exact band_intro hp.1 rfl
  | dnBase _ _ =>
      simp only [PureK0, PureK0Elem, Bool.and_eq_true] at hp
      exact band_intro hp.1 hp.2.2
  | inOut _ =>
      simp only [PureK0, PureK0Elem, Bool.and_eq_true] at hp
      exact PureK0_append hp.1.1 hp.1.2

theorem Step.size_lt_of_pure : ∀ {s} {c c' : Co s 0}, Step c c' → PureK0 c = true → Size c' < Size c
  | _, _, _, .snocL st, hp => by
      simp only [PureK0, Bool.and_eq_true] at hp
      simp only [Size]; have := st.size_lt_of_pure hp.1; omega
  | _, _, _, .upK _ st, hp => by
      simp only [PureK0, PureK0Elem, Bool.and_eq_true] at hp
      simp only [Size, Elem.size]; have := st.size_lt_of_pure hp.2; omega
  | _, _, _, .dnK _ st, hp => by
      simp only [PureK0, PureK0Elem, Bool.and_eq_true] at hp
      simp only [Size, Elem.size]; have := st.size_lt_of_pure hp.2.1; omega
  | _, _, _, .foldUnfold _, _ => by simp only [Size, Elem.size]; omega
  | _, _, _, @Step.pairAndL _ c0 d1 d2 _, _ => by
      simp only [Size, Elem.size]; have := Size_append c0 d1; omega
  | _, _, _, @Step.pairAndR _ c0 d1 d2 _, _ => by
      simp only [Size, Elem.size]; have := Size_append c0 d2; omega
  | _, _, _, .upTyp _ _, hp | _, _, _, .dnTyp _ _, hp | _, _, _, .fix _ _, hp => by
      simp [PureK0, PureK0Elem] at hp
  | _, _, _, .upBase _ hbk, _ => by
      simp only [Size, Elem.size]; have := hbk.size_pos; omega
  | _, _, _, .dnBase _ hbk, _ => by
      simp only [Size, Elem.size]; have := hbk.size_pos; omega
  | _, _, _, @Step.inOut _ c0 y A d0 _, _ => by
      simp only [Size, Elem.size]; have := Size_append c0 d0; omega

/-- Lexicographic order on `(Elim, Unf, Size) ∈ ℕ³`. -/
def MeasureLt (c' c : Co s 0) : Prop :=
  Elim c' < Elim c ∨
  (Elim c' = Elim c ∧ Unf c' < Unf c) ∨
  (Elim c' = Elim c ∧ Unf c' = Unf c ∧ Size c' < Size c)

theorem Step.measure_lt : ∀ {s} {c c' : Co s 0}, Step c c' → MeasureLt c' c
  | _, _, _, .snocL st => by
      have ih := st.measure_lt
      simp only [MeasureLt, Elim, Unf, Size] at ih ⊢
      rcases ih with h | ⟨he, hu⟩ | ⟨he, hu, hs⟩
      · exact .inl (by omega)
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact .inr (.inr ⟨by omega, by omega, by omega⟩)
  | _, _, _, @Step.upK _ c0 k k' y A _ stk => by
      have ih := stk.measure_lt
      cases hpk : PureK0 k with
      | true =>
          have hpk' := stk.pureK0_pres hpk
          have hsz := stk.size_lt_of_pure hpk
          have hu := Unf_of_PureK0 k hpk
          have hu' := Unf_of_PureK0 k' hpk'
          refine .inr (.inr ⟨?_, ?_, ?_⟩)
          · simp [Elim, Elem.elim, hpk, hpk']
          · simp [Unf, Elem.unf, hu, hu']
          · simp [Size, Elem.size]; omega
      | false =>
          cases hpk' : PureK0 k' with
          | true =>
              simp only [MeasureLt] at ih
              rcases ih with he | ⟨he, hu⟩ | ⟨he, hu, hs⟩
              · exact .inl (by simp [Elim, Elem.elim, hpk, hpk']; omega)
              · by_cases h0 : Elim k = 0
                · refine .inr (.inl ⟨?_, ?_⟩)
                  · simp [Elim, Elem.elim, hpk, hpk', h0]
                  · simp [Unf, Elem.unf]; omega
                · exact .inl (by simp [Elim, Elem.elim, hpk, hpk']; omega)
              · by_cases h0 : Elim k = 0
                · refine .inr (.inr ⟨?_, ?_, ?_⟩)
                  · simp [Elim, Elem.elim, hpk, hpk', h0]
                  · simp [Unf, Elem.unf, hu]
                  · simp [Size, Elem.size]; omega
                · exact .inl (by simp [Elim, Elem.elim, hpk, hpk']; omega)
          | false =>
              simp only [MeasureLt] at ih
              rcases ih with he | ⟨he, hu⟩ | ⟨he, hu, hs⟩
              · exact .inl (by simp [Elim, Elem.elim, hpk, hpk']; omega)
              · exact .inr (.inl ⟨by simp [Elim, Elem.elim, hpk, hpk', he], by simp [Unf, Elem.unf]; omega⟩)
              · exact .inr (.inr ⟨by simp [Elim, Elem.elim, hpk, hpk', he],
                  by simp [Unf, Elem.unf, hu], by simp [Size, Elem.size]; omega⟩)
  | _, _, _, @Step.dnK _ c0 k k' y A d0 _ stk => by
      have ih := stk.measure_lt
      cases hpk : PureK0 k with
      | true =>
          have hpk' := stk.pureK0_pres hpk
          have hsz := stk.size_lt_of_pure hpk
          have hu := Unf_of_PureK0 k hpk
          have hu' := Unf_of_PureK0 k' hpk'
          refine .inr (.inr ⟨?_, ?_, ?_⟩)
          · simp [Elim, Elem.elim, hpk, hpk']
          · simp [Unf, Elem.unf, hu, hu']
          · simp [Size, Elem.size]; omega
      | false =>
          cases hpk' : PureK0 k' with
          | true =>
              simp only [MeasureLt] at ih
              rcases ih with he | ⟨he, hu⟩ | ⟨he, hu, hs⟩
              · exact .inl (by simp [Elim, Elem.elim, hpk, hpk']; omega)
              · by_cases h0 : Elim k = 0
                · refine .inr (.inl ⟨?_, ?_⟩)
                  · simp [Elim, Elem.elim, hpk, hpk', h0]
                  · simp [Unf, Elem.unf]; omega
                · exact .inl (by simp [Elim, Elem.elim, hpk, hpk']; omega)
              · by_cases h0 : Elim k = 0
                · refine .inr (.inr ⟨?_, ?_, ?_⟩)
                  · simp [Elim, Elem.elim, hpk, hpk', h0]
                  · simp [Unf, Elem.unf, hu]
                  · simp [Size, Elem.size]; omega
                · exact .inl (by simp [Elim, Elem.elim, hpk, hpk']; omega)
          | false =>
              simp only [MeasureLt] at ih
              rcases ih with he | ⟨he, hu⟩ | ⟨he, hu, hs⟩
              · exact .inl (by simp [Elim, Elem.elim, hpk, hpk']; omega)
              · exact .inr (.inl ⟨by simp [Elim, Elem.elim, hpk, hpk', he], by simp [Unf, Elem.unf]; omega⟩)
              · exact .inr (.inr ⟨by simp [Elim, Elem.elim, hpk, hpk', he],
                  by simp [Unf, Elem.unf, hu], by simp [Size, Elem.size]; omega⟩)
  | _, _, _, .foldUnfold _ =>
      .inr (.inr ⟨by simp [Elim, Elem.elim], by simp [Unf, Elem.unf], by simp [Size, Elem.size]; omega⟩)
  | _, _, _, @Step.pairAndL _ c0 d1 d2 _ => by
      have := Elim_append c0 d1
      exact .inl (by simp [Elim, Elem.elim]; omega)
  | _, _, _, @Step.pairAndR _ c0 d1 d2 _ => by
      have := Elim_append c0 d2
      exact .inl (by simp [Elim, Elem.elim]; omega)
  | _, _, _, @Step.upTyp _ c0 k y A d1 d2 _ _ => by
      have := Elim_append (.snoc c0 (.up y A k)) d2
      refine .inl ?_
      simp only [Elim, Elem.elim, PureK0, PureK0Elem, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at this ⊢
      split at this <;> omega
  | _, _, _, @Step.upBase _ c0 k y A _ hbk => by
      have hsz := hbk.size_pos
      cases hpk : PureK0 k with
      | true =>
          have hu := Unf_of_PureK0 k hpk
          exact .inr (.inr ⟨by simp [Elim, Elem.elim, hpk], by simp [Unf, Elem.unf, hu],
            by simp [Size, Elem.size]; omega⟩)
      | false =>
          by_cases h0 : Elim k = 0
          · by_cases hu0 : Unf k = 0
            · exact .inr (.inr ⟨by simp [Elim, Elem.elim, hpk, h0], by simp [Unf, Elem.unf, hu0],
                by simp [Size, Elem.size]; omega⟩)
            · exact .inr (.inl ⟨by simp [Elim, Elem.elim, hpk, h0], by simp [Unf, Elem.unf]; omega⟩)
          · exact .inl (by simp [Elim, Elem.elim, hpk]; omega)
  | _, _, _, @Step.dnTyp _ c0 k y A d1 d2 d0 _ _ => by
      have := Elim_append d0 d1
      refine .inl ?_
      simp only [Elim, Elem.elim, PureK0, PureK0Elem, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      split <;> omega
  | _, _, _, @Step.dnBase _ c0 k y A d0 _ hbk => by
      have hsz := hbk.size_pos
      cases hpk : PureK0 k with
      | true =>
          have hu := Unf_of_PureK0 k hpk
          exact .inr (.inr ⟨by simp [Elim, Elem.elim, hpk], by simp [Unf, Elem.unf, hu],
            by simp [Size, Elem.size]; omega⟩)
      | false =>
          by_cases h0 : Elim k = 0
          · by_cases hu0 : Unf k = 0
            · exact .inr (.inr ⟨by simp [Elim, Elem.elim, hpk, h0], by simp [Unf, Elem.unf, hu0],
                by simp [Size, Elem.size]; omega⟩)
            · exact .inr (.inl ⟨by simp [Elim, Elem.elim, hpk, h0], by simp [Unf, Elem.unf]; omega⟩)
          · exact .inl (by simp [Elim, Elem.elim, hpk]; omega)
  | _, _, _, @Step.inOut _ c0 y A d0 _ => by
      have := Elim_append c0 d0
      exact .inl (by simp [Elim, Elem.elim]; omega)
  | _, _, _, @Step.fix _ c0 body _ hsp => by
      have hsp' : SpineSafe (body.subst0 (.one (.fix body))) = true := by
        refine SpineSafe_csubstCo body _ ?_ hsp
        intro i; cases i using Fin.cases with
        | zero => exact band_intro (a := true) rfl hsp
        | succ j => exact nomatch j
      have helim := Elim_of_SpineSafe hsp'
      have hunf := Unf_csubstCo_SpineSafe body (Fin.cases (.one (.fix body)) (fun j => .one (.cvar j))) hsp
      have hae := Elim_append c0 (body.subst0 (.one (.fix body)))
      have hau := Unf_append c0 (body.subst0 (.one (.fix body)))
      by_cases hlt : Elim (c0.append (body.subst0 (.one (.fix body)))) < Elim c0
      · exact .inl (by simp [Elim, Elem.elim]; omega)
      · refine .inr (.inl ⟨?_, ?_⟩)
        · simp only [Elim, Elem.elim, Nat.add_zero] at hae hlt ⊢; rw [helim] at hae; omega
        · simp only [Unf, Elem.unf, Co.subst0] at hau ⊢; rw [hunf] at hau; omega

/-- Every coercion `c` terminates constructively under `Step` (even untyped!). -/
theorem Step.terminates (c : Co s 0) : Acc (fun c' c => Step c c') c := by
  suffices h : ∀ e u sz (c : Co s 0), Elim c = e → Unf c = u → Size c = sz →
      Acc (fun c' c => Step c c') c from h (Elim c) (Unf c) (Size c) c rfl rfl rfl
  intro e
  refine Nat.lt_wfRel.wf.induction (C := fun e => ∀ u sz (c : Co s 0),
      Elim c = e → Unf c = u → Size c = sz → Acc (fun c' c => Step c c') c) e fun e ihe => ?_
  intro u
  refine Nat.lt_wfRel.wf.induction (C := fun u => ∀ sz (c : Co s 0),
      Elim c = e → Unf c = u → Size c = sz → Acc (fun c' c => Step c c') c) u fun u ihu => ?_
  intro sz
  refine Nat.lt_wfRel.wf.induction (C := fun sz => ∀ (c : Co s 0),
      Elim c = e → Unf c = u → Size c = sz → Acc (fun c' c => Step c c') c) sz fun sz ihs => ?_
  intro c he hu hsz
  refine Acc.intro c fun c' st => ?_
  rcases st.measure_lt with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact ihe (Elim c') (show Elim c' < e by omega) (Unf c') (Size c') c' rfl rfl rfl
  · exact ihu (Unf c') (show Unf c' < u by omega) (Size c') c' (by omega) rfl rfl
  · exact ihs (Size c') (show Size c' < sz by omega) c' (by omega) (by omega) rfl

/-- Strong normalization + type preservation for every well-typed grounded coercion. -/
theorem CoTy.normalizes {Γ : Ctx s} (hwf : Γ.WF) {x : BVar s .var} {c : Co s 0} {T : Ty s}
    (ht : CoTy Γ CoEnv.empty (some x) c (.var x) T) :
    ∃ c', Steps c c' ∧ NF c' ∧ CoTy Γ CoEnv.empty (some x) c' (.var x) T := by
  have hacc := Step.terminates c
  induction hacc with
  | intro c _ ih =>
      rcases Step.progress hwf ht with hn | ⟨c', st⟩
      · exact ⟨c, .refl, hn, ht⟩
      · have ht' := st.preservation hwf ht
        obtain ⟨c'', hsteps, hn'', ht''⟩ := ih c' st ht'
        exact ⟨c'', .step st hsteps, hn'', ht''⟩

end CoDotSimp

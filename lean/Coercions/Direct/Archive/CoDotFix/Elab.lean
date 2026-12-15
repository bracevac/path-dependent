import Coercions.Direct.Archive.CoDotFix.Term
import Coercions.FC.DotMNF.Typing

/-!
# Elaboration: DOT-MNF and later-free cyclic `SubFix` into `CoDotFix`

1. Plain `DotMNF` elaboration (`elab_sub`, `elab_var`, `elab_tm`, `elab_defs`, `elaboration`):
   every derivation of `DotMNF/Typing.lean` elaborates to a `CoDotFix` derivation that erases
   to the exact same term.
2. Minimal later-free cyclic source subtyping (`SubFix`): Park induction (`SubFix.fix`)
   with a 3-mode productivity guard (`free`, `spine`, `pair`) that elaborates 1-to-1 into
   `CoDotFix.CoTy` without seal trees, claim environments, or later types (`▷`).
-/

namespace CoDotFix

open FCdot (Kind Sig BVar Rename Label)
open DotMNF (Ty Path)

/-! ## Erasure -/

mutual

def Tm.erase : Tm s → DotMNF.Tm s
  | .ref x _ => .path (.var x)
  | .val v _ => .val v.erase
  | .app x _ y _ => .app x y
  | .proj x _ a => .proj x a
  | .let t u => .let t.erase u.erase
  | .cast t _ => t.erase

def Value.erase : Value s → DotMNF.Value s
  | .obj d => .obj d.erase
  | .lam S t => .lam S t.erase

def Defs.erase : Defs s → DotMNF.Defs s
  | .typ A T => .typ A T
  | .trm a t => .trm a t.erase
  | .and d1 d2 => .and d1.erase d2.erase

end

theorem Defs.erase_labels : (d : Defs s) → d.erase.labels = d.labels
  | .typ _ _ | .trm _ _ => rfl
  | .and d1 d2 => by
      show d1.erase.labels ++ d2.erase.labels = d1.labels ++ d2.labels
      rw [Defs.erase_labels d1, Defs.erase_labels d2]

/-! ## Plain `DotMNF` elaboration -/

def ofDot (Γ : DotMNF.Ctx s) (b : BVar s .var → Bool) : Ctx s where
  lookup := Γ.lookup
  bare := b

def extBare (b : BVar s .var → Bool) (isBare : Bool) : BVar (s,x) .var → Bool
  | .here => isBare
  | .there y => b y

theorem ofDot_cons (Γ : DotMNF.Ctx s) (b : BVar s .var → Bool) (S : Ty s) (isBare : Bool) :
    ofDot (Γ.cons S) (extBare b isBare) = (ofDot Γ b).cons S isBare := by
  unfold ofDot Ctx.cons
  congr 1 <;> (funext y; cases y <;> rfl)

theorem ofDot_consSelf (Γ : DotMNF.Ctx s) (b : BVar s .var → Bool) (d : DotMNF.Defs (s,x))
    (T : Ty (s,x)) :
    ofDot (Γ.consSelf d T) (extBare b true) = (ofDot Γ b).cons (.mu T) true := by
  unfold ofDot Ctx.cons
  congr 1 <;> (funext y; cases y <;> rfl)

theorem CoEnv.empty_weaken (s : Sig) : (CoEnv.empty (s := s)).weaken = CoEnv.empty :=
  funext (fun i => Fin.elim0 i)

mutual

theorem elab_sub_aux {Γ : DotMNF.Ctx s} (b : BVar s .var → Bool) {S T : Ty s} :
    DotMNF.Sub Γ S T → ∃ c, CoTy (ofDot Γ b) CoEnv.empty none c S T
  | .top => ⟨_, .top⟩
  | .bot => ⟨_, .bot⟩
  | .refl => ⟨_, .id⟩
  | .trans h1 h2 =>
      let ⟨_, k1⟩ := elab_sub_aux b h1
      let ⟨_, k2⟩ := elab_sub_aux b h2
      ⟨_, .seq k1 k2⟩
  | .and1 => ⟨_, .andL .id⟩
  | .and2 => ⟨_, .andR .id⟩
  | .and h1 h2 =>
      let ⟨_, k1⟩ := elab_sub_aux b h1
      let ⟨_, k2⟩ := elab_sub_aux b h2
      ⟨_, .pair k1 k2⟩
  | .fld h =>
      let ⟨_, k⟩ := elab_sub_aux b h
      ⟨_, .fld k⟩
  | .typ h1 h2 =>
      let ⟨_, k1⟩ := elab_sub_aux b h1
      let ⟨_, k2⟩ := elab_sub_aux b h2
      ⟨_, .typ k1 k2⟩
  | .selUpper h =>
      let ⟨_, k⟩ := elab_var_aux b h _ rfl
      ⟨_, .up k⟩
  | .selLower h =>
      let ⟨_, k⟩ := elab_var_aux b h _ rfl
      ⟨_, .down k⟩
  | .all h1 h2 => by
      obtain ⟨_, k1⟩ := elab_sub_aux b h1
      obtain ⟨_, k2⟩ := elab_sub_aux (extBare b false) h2
      rw [ofDot_cons, ← CoEnv.empty_weaken] at k2
      exact ⟨_, .all k1 k2⟩

theorem elab_var_aux {Γ : DotMNF.Ctx s} (b : BVar s .var → Bool) {t : DotMNF.Tm s} {T : Ty s} :
    DotMNF.HasTy Γ t T → ∀ x, t = .path (.var x) →
      ∃ c, CoTy (ofDot Γ b) CoEnv.empty (some x) c ((ofDot Γ b).lookup x) T
  | .var, _, e => by cases e; exact ⟨_, .id⟩
  | .lam _, _, e => by cases e
  | .app _ _, _, e => by cases e
  | .obj _ _, _, e => by cases e
  | .proj _, _, e => by cases e
  | .let _ _, _, e => by cases e
  | .recI h, _, e => by
      cases e
      obtain ⟨_, k⟩ := elab_var_aux b h _ rfl
      exact ⟨_, .seq k .fold⟩
  | .recE h, _, e => by
      cases e
      obtain ⟨_, k⟩ := elab_var_aux b h _ rfl
      exact ⟨_, .seq k .unfold⟩
  | .andI h1 h2, _, e => by
      cases e
      obtain ⟨_, k1⟩ := elab_var_aux b h1 _ rfl
      obtain ⟨_, k2⟩ := elab_var_aux b h2 _ rfl
      exact ⟨_, .pair k1 k2⟩
  | .sub h hs, x, e => by
      obtain ⟨_, k1⟩ := elab_var_aux b h x e
      obtain ⟨_, k2⟩ := elab_sub_aux b hs
      exact ⟨_, .seq k1 (k2.anySubject _)⟩

theorem elab_tm_aux {Γ : DotMNF.Ctx s} (b : BVar s .var → Bool) {t : DotMNF.Tm s} {T : Ty s} :
    DotMNF.HasTy Γ t T → ∃ t', Typed (ofDot Γ b) (.tm t' T) ∧ t'.erase = t
  | .var => ⟨_, .ref .id, rfl⟩
  | .recI h => by
      obtain ⟨_, k⟩ := elab_var_aux b h _ rfl
      exact ⟨_, .ref (.seq k .fold), rfl⟩
  | .recE h => by
      obtain ⟨_, k⟩ := elab_var_aux b h _ rfl
      exact ⟨_, .ref (.seq k .unfold), rfl⟩
  | .andI h1 h2 => by
      obtain ⟨_, k1⟩ := elab_var_aux b h1 _ rfl
      obtain ⟨_, k2⟩ := elab_var_aux b h2 _ rfl
      exact ⟨_, .ref (.pair k1 k2), rfl⟩
  | .lam h => by
      obtain ⟨t', ht, he⟩ := elab_tm_aux (extBare b false) h
      rw [ofDot_cons] at ht
      exact ⟨.val (.lam _ t') .id, .val (.lam ht) .id, by simp [Tm.erase, Value.erase, he]⟩
  | .obj h hd => by
      obtain ⟨d', ht, he⟩ := elab_defs_aux (extBare b true) h hd
      rw [ofDot_consSelf] at ht
      exact ⟨.val (.obj d') .id, .val (.obj ht) .id, by simp [Tm.erase, Value.erase, he]⟩
  | .app hx hy => by
      obtain ⟨_, k1⟩ := elab_var_aux b hx _ rfl
      obtain ⟨_, k2⟩ := elab_var_aux b hy _ rfl
      exact ⟨_, .app k1 k2, rfl⟩
  | .proj hx => by
      obtain ⟨_, k⟩ := elab_var_aux b hx _ rfl
      exact ⟨_, .proj k, rfl⟩
  | .let h1 h2 => by
      obtain ⟨t', ht, he⟩ := elab_tm_aux b h1
      obtain ⟨u', hu, hue⟩ := elab_tm_aux (extBare b false) h2
      rw [ofDot_cons] at hu
      exact ⟨.let t' u', .let ht hu, by simp [Tm.erase, he, hue]⟩
  | .sub h hs => by
      obtain ⟨t', ht, he⟩ := elab_tm_aux b h
      obtain ⟨_, k⟩ := elab_sub_aux b hs
      exact ⟨.cast t' _, .cast ht k, by simp [Tm.erase, he]⟩

theorem elab_defs_aux {Γ : DotMNF.Ctx s} (b : BVar s .var → Bool) {d : DotMNF.Defs s} {T : Ty s} :
    DotMNF.DefsTy Γ d T → DotMNF.Defs.Distinct d →
      ∃ d', Typed (ofDot Γ b) (.defs d' T) ∧ d'.erase = d
  | .typ, _ => ⟨.typ _ _, .dtyp, rfl⟩
  | .trm h, _ => by
      obtain ⟨t', ht, he⟩ := elab_tm_aux b h
      exact ⟨.trm _ t', .dtrm ht, by simp [Defs.erase, he]⟩
  | .and h1 h2, hd => by
      cases hd with
      | and hd1 hd2 hdis =>
          obtain ⟨d1', ht1, he1⟩ := elab_defs_aux b h1 hd1
          obtain ⟨d2', ht2, he2⟩ := elab_defs_aux b h2 hd2
          refine ⟨.and d1' d2', .dand ht1 ht2 ?_, by simp [Defs.erase, he1, he2]⟩
          intro ℓ h1 h2
          rw [← Defs.erase_labels, he1] at h1
          rw [← Defs.erase_labels, he2] at h2
          exact hdis ℓ h1 h2

end

theorem elab_sub {Γ : DotMNF.Ctx s} (b : BVar s .var → Bool) {S T : Ty s} (h : DotMNF.Sub Γ S T) :
    ∃ c, CoTy (ofDot Γ b) CoEnv.empty none c S T :=
  elab_sub_aux b h

theorem elab_var {Γ : DotMNF.Ctx s} (b : BVar s .var → Bool) {x : BVar s .var} {T : Ty s}
    (h : DotMNF.HasTy Γ (.path (.var x)) T) :
    ∃ c, CoTy (ofDot Γ b) CoEnv.empty (some x) c ((ofDot Γ b).lookup x) T :=
  elab_var_aux b h x rfl

theorem elab_tm {Γ : DotMNF.Ctx s} (b : BVar s .var → Bool) {t : DotMNF.Tm s} {T : Ty s}
    (h : DotMNF.HasTy Γ t T) :
    ∃ t', Typed (ofDot Γ b) (.tm t' T) ∧ t'.erase = t :=
  elab_tm_aux b h

theorem elab_defs {Γ : DotMNF.Ctx s} (b : BVar s .var → Bool) {d : DotMNF.Defs s} {T : Ty s}
    (h : DotMNF.DefsTy Γ d T) (hd : DotMNF.Defs.Distinct d) :
    ∃ d', Typed (ofDot Γ b) (.defs d' T) ∧ d'.erase = d :=
  elab_defs_aux b h hd

def emptyBare : BVar [] .var → Bool := fun x => nomatch x

theorem elaboration {t : DotMNF.Tm []} {T : Ty []} (h : DotMNF.HasTy .nil t T) :
    ∃ t', Typed (ofDot .nil emptyBare) (.tm t' T) ∧ t'.erase = t :=
  elab_tm emptyBare h

/-! ## Minimal later-free cyclic source subtyping (`SubFix`) -/

/-- Productivity mode for source subtyping:
- `free`: unrestricted subtyping (outside `fix`, or inside `fld`/`all`).
- `spine`: eval-visible spine of `fix` (no `cvar`, no `andL`/`andR`/`typ`, bare receivers only).
- `pair`: under `∧`-intro inside `fix` (`cvar` allowed, still no `andL`/`andR`/`typ`). -/
inductive SubMode : Type where
  | free | spine | pair
  deriving DecidableEq

/-- Pure (typ-free, fix-free) member projection evidence on a bare object, used by
`SubFix.upPure` / `SubFix.downPure` inside `fix`. -/
inductive PureSub : {s : Sig} → {n : Nat} → Ctx s → CoEnv s n → Option (BVar s .var) →
    Ty s → Ty s → Prop where
  | id : PureSub Γ Φ o S S
  | top : PureSub Γ Φ o S .top
  | bot : PureSub Γ Φ o .bot T
  | seq : PureSub Γ Φ o S T → PureSub Γ Φ o T U → PureSub Γ Φ o S U
  | unfold : PureSub Γ Φ (some x) (.mu T) (T.substVar x)
  | fold : PureSub Γ Φ (some x) (T.substVar x) (.mu T)
  | andL : PureSub Γ Φ o S T → PureSub Γ Φ o (.and S U) T
  | andR : PureSub Γ Φ o U T → PureSub Γ Φ o (.and S U) T
  | pair : PureSub Γ Φ o S T → PureSub Γ Φ o S U → PureSub Γ Φ o S (.and T U)
  | fld : PureSub Γ Φ none T U → PureSub Γ Φ o (.fld a T) (.fld a U)
  | all : PureSub Γ Φ none S2 S1 → PureSub (Γ.cons S2 false) Φ.weaken none T1 T2 →
      PureSub Γ Φ o (.all S1 T1) (.all S2 T2)
  | up : Γ.bare x = true → PureSub Γ Φ (some x) (Γ.lookup x) (.typ A S T) →
      PureSub Γ Φ o (.sel (.var x) A) T
  | down : Γ.bare x = true → PureSub Γ Φ (some x) (Γ.lookup x) (.typ A S T) →
      PureSub Γ Φ o S (.sel (.var x) A)

theorem PureSub.elab {Γ : Ctx s} {Φ : CoEnv s n} {o} {S T : Ty s} (h : PureSub Γ Φ o S T) :
    ∃ c, CoTy Γ Φ o c S T ∧ PureK Γ.bare c = true := by
  induction h with
  | id => exact ⟨.id, .id, rfl⟩
  | top => exact ⟨.top, .top, rfl⟩
  | bot => exact ⟨.bot, .bot, rfl⟩
  | seq _ _ ih1 ih2 =>
      obtain ⟨c1, hc1, hp1⟩ := ih1; obtain ⟨c2, hc2, hp2⟩ := ih2
      exact ⟨.seq c1 c2, .seq hc1 hc2, band_intro hp1 hp2⟩
  | unfold => exact ⟨.unfold, .unfold, rfl⟩
  | fold => exact ⟨.fold, .fold, rfl⟩
  | andL _ ih => obtain ⟨c, hc, hp⟩ := ih; exact ⟨.andL c, .andL hc, hp⟩
  | andR _ ih => obtain ⟨c, hc, hp⟩ := ih; exact ⟨.andR c, .andR hc, hp⟩
  | pair _ _ ih1 ih2 =>
      obtain ⟨c1, hc1, hp1⟩ := ih1; obtain ⟨c2, hc2, hp2⟩ := ih2
      exact ⟨.pair c1 c2, .pair hc1 hc2, band_intro hp1 hp2⟩
  | fld _ ih => obtain ⟨c, hc, hp⟩ := ih; exact ⟨.fld _ c, .fld hc, hp⟩
  | all _ _ ih1 ih2 =>
      obtain ⟨c1, hc1, hp1⟩ := ih1; obtain ⟨c2, hc2, hp2⟩ := ih2
      exact ⟨.all c1 c2, .all hc1 hc2, band_intro hp1 hp2⟩
  | up hb _ ih =>
      obtain ⟨k, hk, hp⟩ := ih; exact ⟨.up _ _ k, .up hk, band_intro hb hp⟩
  | down hb _ ih =>
      obtain ⟨k, hk, hp⟩ := ih; exact ⟨.down _ _ k, .down hk, band_intro hb hp⟩

def SubMode.underPair : SubMode → SubMode
  | .free => .free
  | .spine => .pair
  | .pair => .pair

/-- Later-free coinductive source subtyping (Park induction `SubFix.fix`, zero seal trees). -/
inductive SubFix : SubMode → {s : Sig} → {n : Nat} → Ctx s → CoEnv s n → Option (BVar s .var) →
    Ty s → Ty s → Prop where
  | id : SubFix m Γ Φ o S S
  | top : SubFix m Γ Φ o S .top
  | bot : SubFix m Γ Φ o .bot T
  | seq : SubFix m Γ Φ o S T → SubFix m Γ Φ o T U → SubFix m Γ Φ o S U
  | unfold : SubFix m Γ Φ (some x) (.mu T) (T.substVar x)
  | fold : SubFix m Γ Φ (some x) (T.substVar x) (.mu T)
  | andL : SubFix .free Γ Φ o S T → SubFix .free Γ Φ o (.and S U) T
  | andR : SubFix .free Γ Φ o U T → SubFix .free Γ Φ o (.and S U) T
  | pair : SubFix m.underPair Γ Φ o S T → SubFix m.underPair Γ Φ o S U →
      SubFix m Γ Φ o S (.and T U)
  | fld : SubFix .free Γ Φ none T U → SubFix m Γ Φ o (.fld a T) (.fld a U)
  | typ : SubFix .free Γ Φ none S2 S1 → SubFix .free Γ Φ none T1 T2 →
      SubFix .free Γ Φ o (.typ A S1 T1) (.typ A S2 T2)
  | all : SubFix .free Γ Φ none S2 S1 → SubFix .free (Γ.cons S2 false) Φ.weaken none T1 T2 →
      SubFix m Γ Φ o (.all S1 T1) (.all S2 T2)
  | upFree : SubFix .free Γ Φ (some x) (Γ.lookup x) (.typ A S T) →
      SubFix .free Γ Φ o (.sel (.var x) A) T
  | downFree : SubFix .free Γ Φ (some x) (Γ.lookup x) (.typ A S T) →
      SubFix .free Γ Φ o S (.sel (.var x) A)
  /-- Tier 2: `up` is an eliminator (it unseals), so it is no longer allowed on a `fix` spine or
  under a spine `pair`; `upPure` is restricted to the free mode. -/
  | upPure : Γ.bare x = true → PureSub Γ Φ (some x) (Γ.lookup x) (.typ A S T) →
      SubFix .free Γ Φ o (.sel (.var x) A) T
  | downPure : Γ.bare x = true → PureSub Γ Φ (some x) (Γ.lookup x) (.typ A S T) →
      SubFix m Γ Φ o S (.sel (.var x) A)
  | cvar : m ≠ .spine → Φ i = (o', S, T) → (o' = none ∨ o' = o) → SubFix m Γ Φ o S T
  | fix : SubFix .spine Γ (Φ.cons (o', S, T)) o' S T → (o' = none ∨ o' = o) →
      SubFix m Γ Φ o S T

def SubMode.pred (m : SubMode) (b : BVar s .var → Bool) (c : Co s n) : Prop :=
  match m with
  | .free => True
  | .spine => ProdSpine b c = true
  | .pair => ProdPair b c = true

/-- **1-to-1 elaboration of later-free `SubFix` into `CoDotFix.CoTy`!** -/
theorem SubFix.elab : ∀ {m : SubMode} {s : Sig} {n : Nat} {Γ : Ctx s} {Φ : CoEnv s n}
    {o : Option (BVar s .var)} {S T : Ty s},
    SubFix m Γ Φ o S T → ∃ c, CoTy Γ Φ o c S T ∧ m.pred Γ.bare c
  | m, _, _, _, _, _, _, _, .id => ⟨.id, .id, by cases m <;> trivial⟩
  | m, _, _, _, _, _, _, _, .top => ⟨.top, .top, by cases m <;> trivial⟩
  | m, _, _, _, _, _, _, _, .bot => ⟨.bot, .bot, by cases m <;> trivial⟩
  | m, _, _, _, _, _, _, _, .seq h1 h2 => by
      obtain ⟨c1, hc1, hp1⟩ := h1.elab
      obtain ⟨c2, hc2, hp2⟩ := h2.elab
      refine ⟨.seq c1 c2, .seq hc1 hc2, ?_⟩
      cases m with
      | free => trivial
      | spine => exact band_intro hp1 hp2
      | pair => exact band_intro hp1 hp2
  | m, _, _, _, _, _, _, _, .unfold => ⟨.unfold, .unfold, by cases m <;> trivial⟩
  | m, _, _, _, _, _, _, _, .fold => ⟨.fold, .fold, by cases m <;> trivial⟩
  | .free, _, _, _, _, _, _, _, .andL h => by
      obtain ⟨c, hc, _⟩ := h.elab; exact ⟨.andL c, .andL hc, trivial⟩
  | .free, _, _, _, _, _, _, _, .andR h => by
      obtain ⟨c, hc, _⟩ := h.elab; exact ⟨.andR c, .andR hc, trivial⟩
  | m, _, _, _, _, _, _, _, .pair h1 h2 => by
      obtain ⟨c1, hc1, hp1⟩ := h1.elab
      obtain ⟨c2, hc2, hp2⟩ := h2.elab
      refine ⟨.pair c1 c2, .pair hc1 hc2, ?_⟩
      cases m with
      | free => trivial
      | spine => exact band_intro hp1 hp2
      | pair => exact band_intro hp1 hp2
  | m, _, _, _, _, _, _, _, .fld h => by
      obtain ⟨c, hc, _⟩ := h.elab
      refine ⟨.fld _ c, .fld hc, ?_⟩
      cases m with
      | free => trivial
      | spine => exact hc.prodValid
      | pair => exact hc.prodValid
  | .free, _, _, _, _, _, _, _, .typ h1 h2 => by
      obtain ⟨c1, hc1, _⟩ := h1.elab
      obtain ⟨c2, hc2, _⟩ := h2.elab
      exact ⟨.typ _ c1 c2, .typ hc1 hc2, trivial⟩
  | m, _, _, _, _, _, _, _, .all h1 h2 => by
      obtain ⟨c1, hc1, _⟩ := h1.elab
      obtain ⟨c2, hc2, _⟩ := h2.elab
      refine ⟨.all c1 c2, .all hc1 hc2, ?_⟩
      cases m with
      | free => trivial
      | spine => exact band_intro hc1.prodValid hc2.prodValid
      | pair => exact band_intro hc1.prodValid hc2.prodValid
  | .free, _, _, _, _, _, _, _, .upFree h => by
      obtain ⟨k, hk, _⟩ := h.elab; exact ⟨.up _ _ k, .up hk, trivial⟩
  | .free, _, _, _, _, _, _, _, .downFree h => by
      obtain ⟨k, hk, _⟩ := h.elab; exact ⟨.down _ _ k, .down hk, trivial⟩
  | .free, _, _, _, _, _, _, _, .upPure _ hpk => by
      obtain ⟨k, hk, _⟩ := hpk.elab
      exact ⟨.up _ _ k, .up hk, trivial⟩
  | m, _, _, _, _, _, _, _, .downPure hb hpk => by
      obtain ⟨k, hk, hp⟩ := hpk.elab
      refine ⟨.down _ _ k, .down hk, ?_⟩
      cases m with
      | free => trivial
      | spine => exact band_intro hb hp
      | pair => exact band_intro hb hp
  | m, _, _, _, _, _, _, _, .cvar hm heq hor => by
      refine ⟨.cvar _, .cvar heq hor, ?_⟩
      cases m with
      | free => trivial
      | spine => exact (hm rfl).elim
      | pair => rfl
  | m, _, _, _, _, _, _, _, .fix h hor => by
      obtain ⟨c, hc, hp⟩ := h.elab
      refine ⟨.fix c, .fix hp hc hor, ?_⟩
      cases m with
      | free => trivial
      | spine => exact hp
      | pair => exact hp

end CoDotFix

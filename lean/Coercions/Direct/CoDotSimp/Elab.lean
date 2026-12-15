import Coercions.Direct.CoDotSimp.Term
import Coercions.FC.DotMNF.Typing

/-!
# CoDotSimp Elaboration (Appendix): declarative DOT-MNF and cyclic `SubFix` into `CoDotSimp`

1. Plain declarative `DotMNF` (`DotMNF.HasTy`, `DotMNF.Sub`) elaborates into `CoDotSimp.Typed`
   and `CoDotSimp.CoTy` — closing the loop from declarative WadlerFest DOT to `erased_sound_closed`.
2. Later-free cyclic source subtyping (`SubFix`, 3-mode productivity guard `free`/`spine`/`pair`)
   elaborates 1-to-1 into `CoDotSimp.CoTy` with `ProdSpine`.
-/

namespace CoDotSimp

open FCdot (Kind Sig BVar Rename Label)
open DotMNF (Ty Path)

/-! ## 1. Context embedding from `DotMNF.Ctx` -/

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

theorem defs_labels_eq : ∀ {s} {Γ : DotMNF.Ctx s} {d : DotMNF.Defs s} {T : Ty s},
    DotMNF.DefsTy Γ d T → labels T = d.labels
  | _, _, _, _, .typ => rfl
  | _, _, _, _, .trm _ => rfl
  | _, _, _, _, .and h1 h2 => by
      simp only [labels, DotMNF.Defs.labels, defs_labels_eq h1, defs_labels_eq h2]

theorem defs_record : ∀ {s} {Γ : DotMNF.Ctx s} {d : DotMNF.Defs s} {T : Ty s},
    DotMNF.DefsTy Γ d T → d.Distinct → Record T
  | _, _, _, _, .typ, _ => .typ
  | _, _, _, _, .trm _, _ => .fld
  | _, _, _, _, .and h1 h2, .and hd1 hd2 hdisj =>
      .and (defs_record h1 hd1) (defs_record h2 hd2)
        (fun ℓ hℓ1 hℓ2 => hdisj ℓ (by rwa [← defs_labels_eq h1]) (by rwa [← defs_labels_eq h2]))

/-! ## 2. Declarative `DotMNF` elaboration into `CoDotSimp` -/

mutual

def eraseDotTm : DotMNF.Tm s → ETm s
  | .path (.var x) => .var x
  | .val v => .letVal (eraseDotVal v) (.var .here)
  | .app x y => .app x y
  | .proj x a => .proj x a
  | .let t1 t2 => .letTm (eraseDotTm t1) (eraseDotTm t2)

def eraseDotVal : DotMNF.Value s → EVal s
  | .obj d => .obj (eraseDotDefs d)
  | .lam _ t => .lam (eraseDotTm t)

def eraseDotDefs : DotMNF.Defs s → EDefs s
  | .typ A _ => .typ A
  | .trm a t => .trm a (eraseDotTm t)
  | .and d1 d2 => .and (eraseDotDefs d1) (eraseDotDefs d2)

end

mutual

theorem elab_sub {s : Sig} {Γ : DotMNF.Ctx s} (b : BVar s .var → Bool) {S T : Ty s} :
    DotMNF.Sub Γ S T → ∃ c, CoTy (ofDot Γ b) CoEnv.empty none c (.ty S) T
  | .top => ⟨.one .top, .top .id⟩
  | .bot => ⟨.one .bot, .bot .id⟩
  | .refl => ⟨.id, .id⟩
  | .trans h1 h2 =>
      let ⟨_, k1⟩ := elab_sub b h1
      let ⟨_, k2⟩ := elab_sub b h2
      ⟨_, k1.append k2⟩
  | .and1 => ⟨.one .andL, .andL .id⟩
  | .and2 => ⟨.one .andR, .andR .id⟩
  | .and h1 h2 =>
      let ⟨_, k1⟩ := elab_sub b h1
      let ⟨_, k2⟩ := elab_sub b h2
      ⟨_, .pair .id k1 k2⟩
  | .fld h =>
      let ⟨_, k⟩ := elab_sub b h
      ⟨_, .fld .id k⟩
  | .typ h1 h2 =>
      let ⟨_, k1⟩ := elab_sub b h1
      let ⟨_, k2⟩ := elab_sub b h2
      ⟨_, .typ .id k1 k2⟩
  | .selUpper h =>
      let ⟨_, k⟩ := elab_var b h _ rfl
      ⟨_, .up .id (CoTy.var.append k)⟩
  | .selLower h =>
      let ⟨_, k⟩ := elab_var b h _ rfl
      ⟨_, .dn .id (CoTy.var.append k) .id⟩
  | .all h1 h2 =>
      let ⟨_, k1⟩ := elab_sub b h1
      let ⟨_, k2⟩ := elab_sub (extBare b false) h2
      ⟨_, .all .id k1 (by rw [CoEnv.empty_weaken, ← ofDot_cons]; exact k2)⟩

theorem elab_var {s : Sig} {Γ : DotMNF.Ctx s} (b : BVar s .var → Bool)
    {t : DotMNF.Tm s} {T : Ty s} :
    DotMNF.HasTy Γ t T → ∀ x, t = .path (.var x) →
      ∃ c, CoTy (ofDot Γ b) CoEnv.empty (some x) c (.ty (Γ.lookup x)) T
  | .var, _, e => by cases e; exact ⟨.id, .id⟩
  | .lam _, _, e => by cases e
  | .obj _ _, _, e => by cases e
  | .app _ _, _, e => by cases e
  | .proj _, _, e => by cases e
  | .let _ _, _, e => by cases e
  | .recI h, _, e => by
      cases e
      obtain ⟨_, k⟩ := elab_var b h _ rfl
      exact ⟨_, .fold k⟩
  | .recE h, _, e => by
      cases e
      obtain ⟨_, k⟩ := elab_var b h _ rfl
      exact ⟨_, .unfold k⟩
  | .andI h1 h2, _, e => by
      cases e
      obtain ⟨_, k1⟩ := elab_var b h1 _ rfl
      obtain ⟨_, k2⟩ := elab_var b h2 _ rfl
      exact ⟨_, .pair .id k1 k2⟩
  | .sub h hs, x, e => by
      obtain ⟨_, k1⟩ := elab_var b h x e
      obtain ⟨_, k2⟩ := elab_sub b hs
      exact ⟨_, k1.append (k2.subj_mono (.inl rfl))⟩

end

mutual

theorem elab_tm {s : Sig} {Γ : DotMNF.Ctx s} (b : BVar s .var → Bool)
    {t : DotMNF.Tm s} {T : Ty s} :
    DotMNF.HasTy Γ t T → ∃ t', Typed (ofDot Γ b) t' T ∧ eraseTm t' = eraseDotTm t
  | .var => ⟨.ref _ (.var _), .ref .var, rfl⟩
  | .lam h => by
      obtain ⟨t', ht, he⟩ := elab_tm (extBare b false) h
      rw [ofDot_cons] at ht
      exact ⟨.letVal (.lam _ t') (.ref .here (.var .here)),
        .letVal (.lam ht) (.ref .var), by simp [eraseTm, eraseVal, eraseDotTm, eraseDotVal, he]⟩
  | .obj hd hdist => by
      obtain ⟨d', hd', he⟩ := elab_defs (extBare b true) hd hdist
      rw [ofDot_consSelf] at hd'
      exact ⟨.letVal (.obj d') (.ref .here (.var .here)),
        .letVal (.obj hd' (defs_record hd hdist)) (.ref .var),
        by simp [eraseTm, eraseVal, eraseDotTm, eraseDotVal, he]⟩
  | .app h1 h2 => by
      obtain ⟨c1, k1⟩ := elab_var b h1 _ rfl
      obtain ⟨c2, k2⟩ := elab_var b h2 _ rfl
      exact ⟨.app _ ((Co.var _).append c1) _ ((Co.var _).append c2),
        .app (CoTy.var.append k1) (CoTy.var.append k2), rfl⟩
  | .proj h => by
      obtain ⟨c, k⟩ := elab_var b h _ rfl
      exact ⟨.proj _ ((Co.var _).append c) _, .proj (CoTy.var.append k), rfl⟩
  | .let h1 h2 => by
      obtain ⟨t1', ht1, he1⟩ := elab_tm b h1
      obtain ⟨t2', ht2, he2⟩ := elab_tm (extBare b false) h2
      rw [ofDot_cons] at ht2
      exact ⟨.letTm t1' t2', .letTm ht1 ht2, by simp [eraseTm, eraseDotTm, he1, he2]⟩
  | .recI h => by
      obtain ⟨c, k⟩ := elab_var b h _ rfl
      exact ⟨.ref _ ((Co.var _).append (.snoc c .fold)),
        .ref (CoTy.var.append (.fold k)), rfl⟩
  | .recE h => by
      obtain ⟨c, k⟩ := elab_var b h _ rfl
      exact ⟨.ref _ ((Co.var _).append (.snoc c .unfold)),
        .ref (CoTy.var.append (.unfold k)), rfl⟩
  | .andI h1 h2 => by
      obtain ⟨c1, k1⟩ := elab_var b h1 _ rfl
      obtain ⟨c2, k2⟩ := elab_var b h2 _ rfl
      exact ⟨.ref _ ((Co.var _).append (.one (.pair c1 c2))),
        .ref (CoTy.var.append (.pair .id k1 k2)), rfl⟩
  | .sub h hs => by
      obtain ⟨t', ht, he⟩ := elab_tm b h
      obtain ⟨c, k⟩ := elab_sub b hs
      exact ⟨.cast t' c, .cast ht k, by simp [eraseTm, he]⟩

theorem elab_defs {s : Sig} {Γ : DotMNF.Ctx s} (b : BVar s .var → Bool)
    {d : DotMNF.Defs s} {T : Ty s} :
    DotMNF.DefsTy Γ d T → d.Distinct →
    ∃ d', DefsTy (ofDot Γ b) d' T ∧ eraseDefs d' = eraseDotDefs d
  | .typ, _ => ⟨.typ _ _, .typ, rfl⟩
  | .trm h, _ => by
      obtain ⟨t', ht, he⟩ := elab_tm b h
      exact ⟨.trm _ t', .trm ht, by simp [eraseDefs, eraseDotDefs, he]⟩
  | .and h1 h2, .and hd1 hd2 hdisj => by
      obtain ⟨d1', h1', he1⟩ := elab_defs b h1 hd1
      obtain ⟨d2', h2', he2⟩ := elab_defs b h2 hd2
      exact ⟨.and d1' d2',
        .and h1' h2' (fun ℓ hℓ1 hℓ2 => hdisj ℓ (by rwa [← defs_labels_eq h1]) (by rwa [← defs_labels_eq h2])),
        by simp [eraseDefs, eraseDotDefs, he1, he2]⟩

end

/-- Closed declarative `DotMNF` elaboration into `CoDotSimp`. -/
theorem elab_closed {t : DotMNF.Tm []} {T : Ty []} (h : DotMNF.HasTy .nil t T) :
    ∃ t', Typed Ctx.nil t' T ∧ eraseTm t' = eraseDotTm t := by
  let b0 : BVar [] .var → Bool := fun x => nomatch x
  have heq : ofDot DotMNF.Ctx.nil b0 = Ctx.nil := by
    unfold ofDot Ctx.nil; congr 1 <;> (funext x; exact nomatch x)
  obtain ⟨t', ht, he⟩ := elab_tm b0 h
  rw [heq] at ht
  exact ⟨t', ht, he⟩

/-- End-to-end erased soundness for declarative `DotMNF` programs through `CoDotSimp`. -/
theorem dot_erased_sound {t : DotMNF.Tm []} {T : Ty []} (h : DotMNF.HasTy .nil t T) :
    EAnswer (eraseDotTm t) ∨
    ∃ t', Typed Ctx.nil t' T ∧ EStep (eraseEnv ValEnv.empty) (eraseDotTm t) (eraseTm t') := by
  obtain ⟨t', ht, he⟩ := elab_closed h
  rw [← he]
  exact erased_sound_closed ht

/-! ## 3. Later-free cyclic source subtyping (`SubFix`) elaboration into `CoDotSimp` -/

theorem ProdSpine_append {b : BVar s .var → Bool} {c : Co s n} : ∀ {d : Co s n},
    ProdSpine b c = true → ProdSpine b d = true → ProdSpine b (c.append d) = true
  | .id, hc, _ => hc
  | .var _, _, hd => by simp [ProdSpine] at hd
  | .snoc d e, hc, hd => by
      simp only [ProdSpine, Bool.and_eq_true] at hd
      exact band_intro (ProdSpine_append hc hd.1) hd.2

inductive Mode : Type where
  | free : Mode
  | spine : Mode
  | pair : Mode

def Mode.ok (m : Mode) (b : BVar s .var → Bool) (c : Co s n) : Prop :=
  match m with
  | .free => ProdValid b c = true
  | .spine => ProdSpine b c = true
  | .pair => ProdPair b c = true

theorem Mode.ok_append {m : Mode} {b : BVar s .var → Bool} {c d : Co s n}
    (hc : m.ok b c) (hd : m.ok b d) : m.ok b (c.append d) := by
  cases m with
  | free => exact ProdValid_append hc hd
  | pair => exact ProdPair_append hc hd
  | spine => exact ProdSpine_append hc hd

def Mode.underPair : Mode → Mode
  | .free => .free
  | .spine => .pair
  | .pair => .pair

/-- Minimal 3-mode later-free cyclic source subtyping (Park induction without `▷`). -/
inductive SubFix : Mode → {s : Sig} → {n : Nat} → Ctx s → CoEnv s n → Option (BVar s .var) →
    Ty s → Ty s → Prop where
  | refl : SubFix m Γ Φ o S S
  | top : SubFix m Γ Φ o S .top
  | bot : SubFix m Γ Φ o .bot T
  | trans : SubFix m Γ Φ o S M → SubFix m Γ Φ o M T → SubFix m Γ Φ o S T
  | unfold : SubFix m Γ Φ (some x) (.mu T) (T.substVar x)
  | fold : SubFix m Γ Φ (some x) (T.substVar x) (.mu T)
  | andL : SubFix .free Γ Φ o (.and S U) S
  | andR : SubFix .free Γ Φ o (.and S U) U
  | pair : SubFix m.underPair Γ Φ o S T1 → SubFix m.underPair Γ Φ o S T2 →
      SubFix m Γ Φ o S (.and T1 T2)
  | fld : SubFix .free Γ Φ none S T → SubFix m Γ Φ o (.fld a S) (.fld a T)
  | typ : SubFix .free Γ Φ none S2 S1 → SubFix .free Γ Φ none T1 T2 →
      SubFix .free Γ Φ o (.typ A S1 T1) (.typ A S2 T2)
  | all : SubFix .free Γ Φ none S2 S1 →
      SubFix .free (Γ.cons S2 false) Φ.weaken none T1 T2 →
      SubFix m Γ Φ o (.all S1 T1) (.all S2 T2)
  | up : CoTy Γ Φ (some y) k (.var y) (.typ A S T) →
      SubFix .free Γ Φ o (.sel (.var y) A) T
  | dnFree : CoTy Γ Φ (some y) k (.var y) (.typ A S T) →
      SubFix .free Γ Φ o S' S →
      SubFix .free Γ Φ o S' (.sel (.var y) A)
  | dnPure : Γ.bare y = true → PureK Γ.bare k = true →
      CoTy Γ Φ (some y) k (.var y) (.typ A S T) →
      SubFix m.underPair Γ Φ o S' S →
      SubFix m Γ Φ o S' (.sel (.var y) A)
  | cvar : m ≠ .spine → Φ i = (o', S, T) → SubjLe o' o →
      SubFix m Γ Φ o S T
  | fix : SubFix .spine Γ (Φ.cons (o', S, T)) o' S T → SubjLe o' o →
      SubFix m Γ Φ o S T

theorem SubFix.elab : ∀ {m : Mode} {s : Sig} {n : Nat} {Γ : Ctx s} {Φ : CoEnv s n}
    {o : Option (BVar s .var)} {S T : Ty s},
    SubFix m Γ Φ o S T → ∃ c, CoTy Γ Φ o c (.ty S) T ∧ m.ok Γ.bare c
  | m, _, _, _, _, _, _, _, .refl => ⟨.id, .id, by cases m <;> rfl⟩
  | m, _, _, _, _, _, _, _, .top => ⟨.one .top, .top .id, by cases m <;> rfl⟩
  | m, _, _, _, _, _, _, _, .bot => ⟨.one .bot, .bot .id, by cases m <;> rfl⟩
  | _, _, _, _, _, _, _, _, .trans h1 h2 =>
      let ⟨c1, ht1, hm1⟩ := h1.elab
      let ⟨c2, ht2, hm2⟩ := h2.elab
      ⟨c1.append c2, ht1.append ht2, Mode.ok_append hm1 hm2⟩
  | m, _, _, _, _, _, _, _, .unfold => ⟨.one .unfold, .unfold .id, by cases m <;> rfl⟩
  | m, _, _, _, _, _, _, _, .fold => ⟨.one .fold, .fold .id, by cases m <;> rfl⟩
  | _, _, _, _, _, _, _, _, .andL => ⟨.one .andL, .andL .id, rfl⟩
  | _, _, _, _, _, _, _, _, .andR => ⟨.one .andR, .andR .id, rfl⟩
  | m, _, _, _, _, _, _, _, .pair h1 h2 =>
      let ⟨c1, ht1, hm1⟩ := h1.elab
      let ⟨c2, ht2, hm2⟩ := h2.elab
      ⟨.one (.pair c1 c2), .pair .id ht1 ht2,
        by cases m <;> exact band_intro (a := true) rfl (band_intro hm1 hm2)⟩
  | m, _, _, _, _, _, _, _, .fld h =>
      let ⟨c, ht, hm⟩ := h.elab
      ⟨.one (.fld _ c), .fld .id ht, by cases m <;> exact band_intro (a := true) rfl hm⟩
  | _, _, _, _, _, _, _, _, .typ h1 h2 =>
      let ⟨c1, ht1, hm1⟩ := h1.elab
      let ⟨c2, ht2, hm2⟩ := h2.elab
      ⟨.one (.typ _ c1 c2), .typ .id ht1 ht2, band_intro (a := true) rfl (band_intro hm1 hm2)⟩
  | m, _, _, _, _, _, _, _, .all h1 h2 =>
      let ⟨c1, ht1, hm1⟩ := h1.elab
      let ⟨c2, ht2, hm2⟩ := h2.elab
      ⟨.one (.all c1 c2), .all .id ht1 ht2,
        by cases m <;> exact band_intro (a := true) rfl (band_intro hm1 hm2)⟩
  | _, _, _, _, _, _, _, _, .up hk =>
      ⟨.one (.up _ _ _), .up .id hk, band_intro (a := true) rfl hk.prodValid⟩
  | _, _, _, _, _, _, _, _, .dnFree hk hd =>
      let ⟨d, htd, hm⟩ := hd.elab
      ⟨.one (.dn _ _ _ d), .dn .id hk htd,
        band_intro (a := true) rfl (band_intro hk.prodValid hm)⟩
  | m, _, _, _, _, _, _, _, .dnPure hby hpk hk hd =>
      let ⟨d, htd, hm⟩ := hd.elab
      ⟨.one (.dn _ _ _ d), .dn .id hk htd, by
        cases m with
        | free => exact band_intro (a := true) rfl (band_intro hk.prodValid hm)
        | spine | pair =>
            exact band_intro (a := true) rfl (band_intro (band_intro hby hpk) hm)⟩
  | m, _, _, _, _, _, _, _, .cvar hne hΦ hle =>
      ⟨.one (.cvar _), .cvar .id hΦ hle, by
        cases m with
        | spine => exact (hne rfl).elim
        | free | pair => rfl⟩
  | m, _, _, _, _, _, _, _, .fix hb hle =>
      let ⟨body, htb, hsp⟩ := hb.elab
      ⟨.one (.fix body), .fix .id hsp htb hle,
        by cases m <;> exact band_intro (a := true) rfl hsp⟩

end CoDotSimp

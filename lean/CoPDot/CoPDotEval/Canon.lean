import CoPDotEval.Views

/-!
# Canonical forms

Inversions of view typing at each type whose head takes no resolution step (required result 3).
Each is `cases` on the typing; the resolution closure from such a type is a conversion
(`ResStar.normal`), and conversion keeps the head, so the rules whose targets have another head
are excluded.  All are statements about the context reading.  None refers to a store.

* `VwTy.no_bot`: no view at `⊥`;
* `VwTy.canon_sngl`: a view at `q.type` is a bare path that joins `q` and is live.  This is alias
  soundness;
* `VwTy.canon_fld`: at `{a : T}`: a bare path that reaches a `μ` location with a field `a`
  declared at a type convertible to `T`; or a `fld a` wrapper; or a `fldI` at `a`;
* `VwTy.canon_typ`: at `{A : S..U}`: a bare path that reaches a `μ` location with a member
  `{A : V..V}`, `S ≈ V ≈ U`; or a `typ A` wrapper;
* `VwTy.canon_and`: at `T₁ ∧ T₂`: a bare path typed at both; or a pair wrapper; or a `both`;
* `VwTy.canon_all`: at `∀(z : S) U`: a bare path that reaches a location whose declared type is
  convertible to the function type; or an `all` wrapper;
* `VwTy.fun_loc`: a view at a function type, through any number of wrappers, has a subject whose
  lookup ends, in finitely many steps, at a location declared at a function type.
-/

namespace CoPDotEval

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv Head)
open CoPDotAnn (PEv Co PTy CTy)

theorem head_ne_elim {P : Prop} {h₁ h₂ : Head} (e : h₁ = h₂) (hne : h₁ ≠ h₂) : P :=
  (hne e).elim

section

variable {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} (hΓ : WF Γ)
include hΓ

/-- No view has the type `⊥`. -/
theorem VwTy.no_bot {w : View s} : ¬ VwTy Γ Ξ w .bot := by
  intro h
  have hJ := Joinable.admissible hΓ
  have hn : ∀ {p : Path s} {X : Ty s}, ResStar Γ p .bot X → Conv (Joinable Γ) .bot X :=
    fun hr => hr.normal (by simp [CoPDotProbe.head]) (by simp [CoPDotProbe.head])
  cases h with
  | loc hs hl h₀ =>
      have e := (hn h₀).head_eq
      rcases (hl.locTy hΓ).head_cases with h | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbe.head])
  | comp hs hl hsub h₀ =>
      have e := (hn h₀).head_eq
      rcases (hsub.shape (hl.shape_at hΓ)).head_cases with h | ⟨A, h⟩ | ⟨a, h⟩ | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbe.head])
  | sngl h₀ _ _ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | top _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | inj _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | wrap _ hc h₀ =>
      have e := (hn h₀).head_eq
      rcases Wrap.head_cases hJ _ hc with h | ⟨A, h⟩ | ⟨a, h⟩ | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbe.head])
  | both _ _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | fldI _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])

/-- Alias soundness: a view at a singleton type is a bare path that joins the path of the
singleton, and is live. -/
theorem VwTy.canon_sngl {w : View s} {q : Path s} (h : VwTy Γ Ξ w (.sngl q)) :
    ∃ p, w = .bare p ∧ Joinable Γ p q ∧ Live Γ p := by
  have hJ := Joinable.admissible hΓ
  have hn : ∀ {p : Path s} {X : Ty s}, ResStar Γ p (.sngl q) X →
      Conv (Joinable Γ) (.sngl q) X :=
    fun hr => hr.normal (by simp [CoPDotProbe.head]) (by simp [CoPDotProbe.head])
  cases h with
  | loc hs hl h₀ =>
      have e := (hn h₀).head_eq
      rcases (hl.locTy hΓ).head_cases with h | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbe.head])
  | comp hs hl hsub h₀ =>
      have e := (hn h₀).head_eq
      rcases (hsub.shape (hl.shape_at hΓ)).head_cases with h | ⟨A, h⟩ | ⟨a, h⟩ | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbe.head])
  | sngl h₀ hj hlive => exact ⟨_, rfl, hJ.trans hj (hJ.symm (hn h₀).sngl_inv), hlive⟩
  | top _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | inj _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | wrap _ hc h₀ =>
      have e := (hn h₀).head_eq
      rcases Wrap.head_cases hJ _ hc with h | ⟨A, h⟩ | ⟨a, h⟩ | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbe.head])
  | both _ _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | fldI _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])

/-- The canonical forms at a field declaration. -/
theorem VwTy.canon_fld {w : View s} {a : Label} {T₀ : Ty s}
    (h : VwTy Γ Ξ w (.rcd (.trm a T₀))) :
    (∃ (p l : Path s) (R : Ty (s,x)) (X : Ty s), w = .bare p ∧ LSteps Γ p l ∧
        Loc Γ l (.mu R) ∧ Comp (.trm a X) (R.substPath l) ∧ Conv (Joinable Γ) T₀ X) ∨
    (∃ (c : Co s) (w' : View s) (S₀ : Ty s), w = .wrap (.fld a c) w' ∧
        VwTy Γ Ξ w' (.rcd (.trm a S₀)) ∧ CTy (Joinable Γ) Γ c S₀ T₀) ∨
    (∃ (p : Path s) (w' : View s) (T' : Ty s), w = .fldI p a w' ∧ VwTy Γ Ξ w' T' ∧
        w'.path = p.sel a ∧ Conv (Joinable Γ) T₀ T') := by
  have hJ := Joinable.admissible hΓ
  have hn : ∀ {p : Path s} {X : Ty s}, ResStar Γ p (.rcd (.trm a T₀)) X →
      Conv (Joinable Γ) (.rcd (.trm a T₀)) X :=
    fun hr => hr.normal (by simp [CoPDotProbe.head]) (by simp [CoPDotProbe.head])
  cases h with
  | loc hs hl h₀ =>
      have e := (hn h₀).head_eq
      rcases (hl.locTy hΓ).head_cases with h | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbe.head])
  | comp hs hl hsub h₀ =>
      obtain ⟨X, e, hX⟩ := (hn h₀).trm_left
      subst e
      exact .inl ⟨_, _, _, X, rfl, hs, hl, hsub, hX⟩
  | sngl h₀ _ _ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | top _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | inj _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | @wrap k w' S N _ hw hc h₀ =>
      have hcN := hn h₀
      cases k with
      | fld b c =>
          obtain ⟨T₁, U₁, hS, hN, hc'⟩ := inv_fld hJ hc
          obtain ⟨U', e, hU⟩ := (Conv.trans hJ hcN (Conv.symm hJ hN)).trm_left
          cases e
          exact .inr (.inl ⟨c, w', T₁, rfl, hw.conv hΓ (Conv.symm hJ hS),
            .conv hc' (Conv.refl hJ _) (Conv.symm hJ hU)⟩)
      | pair c d =>
          obtain ⟨T, U, hN, _, _⟩ := inv_pair hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbe.head])
      | typ A c d =>
          obtain ⟨S₁, S₂, T₁, T₂, _, hN, _, _⟩ := inv_typ hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbe.head])
      | all c d =>
          obtain ⟨S₁, S₂, T₁, T₂, _, hN⟩ := inv_all hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbe.head])
  | both _ _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | @fldI p a' w' T' _ hw he h₀ =>
      obtain ⟨X, e, hX⟩ := (hn h₀).trm_left
      cases e
      exact .inr (.inr ⟨p, w', T', rfl, hw, he, hX⟩)

/-- The canonical forms at a type-member declaration.  A bare view gives a member with equal
bounds at the location reached, and both declared bounds convert to it. -/
theorem VwTy.canon_typ {w : View s} {A : Label} {S U : Ty s}
    (h : VwTy Γ Ξ w (.rcd (.typ A S U))) :
    (∃ (p l : Path s) (R : Ty (s,x)) (V : Ty s), w = .bare p ∧ LSteps Γ p l ∧
        Loc Γ l (.mu R) ∧ Comp (.typ A V V) (R.substPath l) ∧ Conv (Joinable Γ) S V ∧
        Conv (Joinable Γ) U V) ∨
    (∃ (c d : Co s) (w' : View s) (S₁ T₁ : Ty s), w = .wrap (.typ A c d) w' ∧
        VwTy Γ Ξ w' (.rcd (.typ A S₁ T₁)) ∧ CTy (Joinable Γ) Γ c S S₁ ∧
        CTy (Joinable Γ) Γ d T₁ U) := by
  have hJ := Joinable.admissible hΓ
  have hn : ∀ {p : Path s} {X : Ty s}, ResStar Γ p (.rcd (.typ A S U)) X →
      Conv (Joinable Γ) (.rcd (.typ A S U)) X :=
    fun hr => hr.normal (by simp [CoPDotProbe.head]) (by simp [CoPDotProbe.head])
  cases h with
  | loc hs hl h₀ =>
      have e := (hn h₀).head_eq
      rcases (hl.locTy hΓ).head_cases with h | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbe.head])
  | comp hs hl hsub h₀ =>
      obtain ⟨S', U', e, hS, hU⟩ := (hn h₀).typ_left
      subst e
      -- the component is a declaration of a shape, so its two bounds are one type
      have hD := Comp.dshape (hl.shape_at hΓ) hsub
      cases hD with
      | typ => exact .inl ⟨_, _, _, _, rfl, hs, hl, hsub, hS, hU⟩
  | sngl h₀ _ _ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | top _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | inj _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | @wrap k w' S₀ N _ hw hc h₀ =>
      have hcN := hn h₀
      cases k with
      | typ B c d =>
          obtain ⟨S₁, S₂, T₁, T₂, hS₀, hN, hc₁, hc₂⟩ := inv_typ hJ hc
          obtain ⟨S', U', e, hS, hU⟩ := (Conv.trans hJ hcN (Conv.symm hJ hN)).typ_left
          cases e
          exact .inr ⟨c, d, w', S₁, T₁, rfl, hw.conv hΓ (Conv.symm hJ hS₀),
            .conv hc₁ hS (Conv.refl hJ _), .conv hc₂ (Conv.refl hJ _) (Conv.symm hJ hU)⟩
      | pair c d =>
          obtain ⟨T, U, hN, _, _⟩ := inv_pair hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbe.head])
      | fld b c =>
          obtain ⟨T₁, U₁, _, hN, _⟩ := inv_fld hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbe.head])
      | all c d =>
          obtain ⟨S₁, S₂, T₁, T₂, _, hN⟩ := inv_all hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbe.head])
  | both _ _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | fldI _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])

/-- The canonical forms at an intersection. -/
theorem VwTy.canon_and {w : View s} {T₁ T₂ : Ty s} (h : VwTy Γ Ξ w (.and T₁ T₂)) :
    (∃ p : Path s, w = .bare p ∧ VwTy Γ Ξ (.bare p) T₁ ∧ VwTy Γ Ξ (.bare p) T₂) ∨
    (∃ (c d : Co s) (w' : View s) (S : Ty s), w = .wrap (.pair c d) w' ∧ VwTy Γ Ξ w' S ∧
        CTy (Joinable Γ) Γ c S T₁ ∧ CTy (Joinable Γ) Γ d S T₂) ∨
    (∃ w₁ w₂ : View s, w = .both w₁ w₂ ∧ VwTy Γ Ξ w₁ T₁ ∧ VwTy Γ Ξ w₂ T₂ ∧
        w₂.path = w₁.path) := by
  have hJ := Joinable.admissible hΓ
  have hn : ∀ {p : Path s} {X : Ty s}, ResStar Γ p (.and T₁ T₂) X →
      Conv (Joinable Γ) (.and T₁ T₂) X :=
    fun hr => hr.normal (by simp [CoPDotProbe.head]) (by simp [CoPDotProbe.head])
  cases h with
  | loc hs hl h₀ =>
      have e := (hn h₀).head_eq
      rcases (hl.locTy hΓ).head_cases with h | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbe.head])
  | comp hs hl hsub h₀ =>
      obtain ⟨C₁, C₂, e, h₁, h₂⟩ := (hn h₀).and_left
      subst e
      exact .inl ⟨_, rfl, .comp hs hl hsub.and_left (.refl h₁),
        .comp hs hl hsub.and_right (.refl h₂)⟩
  | sngl h₀ _ _ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | top _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | inj _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | @wrap k w' S N _ hw hc h₀ =>
      have hcN := hn h₀
      cases k with
      | pair c d =>
          obtain ⟨T, U, hN, hc₁, hc₂⟩ := inv_pair hJ hc
          obtain ⟨hT, hU⟩ : Conv (Joinable Γ) T₁ T ∧ Conv (Joinable Γ) T₂ U := by
            obtain ⟨C₁, C₂, e, h₁, h₂⟩ := (Conv.trans hJ hcN (Conv.symm hJ hN)).and_left
            cases e
            exact ⟨h₁, h₂⟩
          exact .inr (.inl ⟨c, d, w', S, rfl, hw,
            .conv hc₁ (Conv.refl hJ _) (Conv.symm hJ hT),
            .conv hc₂ (Conv.refl hJ _) (Conv.symm hJ hU)⟩)
      | fld b c =>
          obtain ⟨T₁', U₁, _, hN, _⟩ := inv_fld hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbe.head])
      | typ A c d =>
          obtain ⟨S₁, S₂, T₁', T₂', _, hN, _, _⟩ := inv_typ hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbe.head])
      | all c d =>
          obtain ⟨S₁, S₂, T₁', T₂', _, hN⟩ := inv_all hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbe.head])
  | @both w₁ w₂ U₁ U₂ _ h₁ h₂ he h₀ =>
      obtain ⟨C₁, C₂, e, hc₁, hc₂⟩ := (hn h₀).and_left
      cases e
      exact .inr (.inr ⟨w₁, w₂, rfl, h₁.conv hΓ hc₁, h₂.conv hΓ hc₂, he⟩)
  | fldI _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])

/-- The canonical forms at a function type. -/
theorem VwTy.canon_all {w : View s} {S : Ty s} {U : Ty (s,x)} (h : VwTy Γ Ξ w (.all S U)) :
    (∃ (p l : Path s) (D : Ty s), w = .bare p ∧ LSteps Γ p l ∧ Loc Γ l D ∧
        Conv (Joinable Γ) (.all S U) D) ∨
    (∃ (c : Co s) (d : Co (s,x)) (w' : View s) (S₀ : Ty s), w = .wrap (.all c d) w' ∧
        VwTy Γ Ξ w' S₀ ∧ CTy (Joinable Γ) Γ (.all c d) S₀ (.all S U)) := by
  have hJ := Joinable.admissible hΓ
  have hn : ∀ {p : Path s} {X : Ty s}, ResStar Γ p (.all S U) X →
      Conv (Joinable Γ) (.all S U) X :=
    fun hr => hr.normal (by simp [CoPDotProbe.head]) (by simp [CoPDotProbe.head])
  cases h with
  | loc hs hl h₀ => exact .inl ⟨_, _, _, rfl, hs, hl, hn h₀⟩
  | comp hs hl hsub h₀ =>
      have e := (hn h₀).head_eq
      rcases (hsub.shape (hl.shape_at hΓ)).head_cases with h | ⟨A, h⟩ | ⟨a, h⟩ | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbe.head])
  | sngl h₀ _ _ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | top _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | inj _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | @wrap k w' S₀ N _ hw hc h₀ =>
      have hcN := hn h₀
      cases k with
      | all c d =>
          exact .inr ⟨c, d, w', S₀, rfl, hw, .conv hc (Conv.refl hJ _) (Conv.symm hJ hcN)⟩
      | pair c d =>
          obtain ⟨T, U', hN, _, _⟩ := inv_pair hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbe.head])
      | fld b c =>
          obtain ⟨T₁, U₁, _, hN, _⟩ := inv_fld hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbe.head])
      | typ A c d =>
          obtain ⟨S₁, S₂, T₁, T₂, _, hN, _, _⟩ := inv_typ hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbe.head])
  | both _ _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | fldI _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])

/-- A view at a function type: through its wrappers, the subject's lookup ends in finitely many
steps at a location declared at a function type. -/
theorem VwTy.fun_loc {w : View s} : ∀ {S : Ty s} {U : Ty (s,x)}, VwTy Γ Ξ w (.all S U) →
    ∃ (l : Path s) (D : Ty s), LSteps Γ w.path l ∧ Loc Γ l D ∧
      CoPDotProbe.head D = .all := by
  have hJ := Joinable.admissible hΓ
  induction w with
  | bare p =>
      intro S U h
      rcases VwTy.canon_all hΓ h with ⟨p', l, D, e, hs, hl, hc⟩ | ⟨c, d, w', S₀, e, _, _⟩
      · cases e
        exact ⟨l, D, hs, hl, hc.head_eq.symm⟩
      · cases e
  | wrap k w' ih =>
      intro S U h
      rcases VwTy.canon_all hΓ h with ⟨p', l, D, e, _, _, _⟩ | ⟨c, d, w'', S₀, e, hw, hc⟩
      · cases e
      · cases e
        obtain ⟨S₁, S₂, T₁, T₂, hS₀, _⟩ := inv_all hJ hc
        exact ih (hw.conv hΓ (Conv.symm hJ hS₀))
  | both w₁ w₂ _ _ =>
      intro S U h
      rcases VwTy.canon_all hΓ h with ⟨p', l, D, e, _, _, _⟩ | ⟨c, d, w', S₀, e, _, _⟩ <;>
        cases e
  | fldI p a w' _ =>
      intro S U h
      rcases VwTy.canon_all hΓ h with ⟨p', l, D, e, _, _, _⟩ | ⟨c, d, w', S₀, e, _, _⟩ <;>
        cases e
  | inj y A w' _ =>
      -- a suspension is not a view at a function type
      intro S U h
      rcases VwTy.canon_all hΓ h with ⟨p', l, D, e, _, _, _⟩ | ⟨c, d, w', S₀, e, _, _⟩ <;>
        cases e

end

end CoPDotEval

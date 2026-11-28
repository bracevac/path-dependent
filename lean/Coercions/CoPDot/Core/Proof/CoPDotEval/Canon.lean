import Coercions.CoPDot.Core.Rules
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Relation
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Conversion
import Coercions.CoPDot.PDot.ReplU
import Coercions.CoPDot.PDot.TypingU
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Evidence
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Terms
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Reskel
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Occurs
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Typing
import Coercions.CoPDot.Core.Proof.CoPDotEval.Shape
import Coercions.CoPDot.Core.Proof.CoPDotEval.Lookup
import Coercions.CoPDot.Core.Proof.CoPDotEval.Resolution
import Coercions.CoPDot.Core.Proof.CoPDotEval.CoInv
import Coercions.CoPDot.Core.Proof.CoPDotEval.Seals
import Coercions.CoPDot.Core.Proof.CoPDotEval.Views

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotEval/Canon.lean` of the frozen GDOT-80 package (sha256 `67251e35f563b639f46097c9104a10508173ff4666406784a7d5684ff3d5d799`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotEval.Canon` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe3/CoPDotEval/Canon.lean` (sha256 `af25c1f3ca316ed5a3457c780355d3a39d59b1b3bc534b08ca9fa84af0523bd4`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotEvalW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv Head)

open CoPDotAnnW (PEv Co PTy CTy)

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
    fun hr => hr.normal (by simp [CoPDotProbeW.head]) (by simp [CoPDotProbeW.head])
  cases h with
  | loc hs hl h₀ =>
      have e := (hn h₀).head_eq
      rcases (hl.locTy hΓ).head_cases with h | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbeW.head])
  | comp hs hl hsub h₀ =>
      have e := (hn h₀).head_eq
      rcases (hsub.shape (hl.shape_at hΓ)).head_cases with h | ⟨A, h⟩ | ⟨a, h⟩ | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbeW.head])
  | sngl h₀ _ _ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | top _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | inj _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | wrap _ hc h₀ =>
      have e := (hn h₀).head_eq
      rcases Wrap.head_cases hJ _ hc with h | ⟨A, h⟩ | ⟨a, h⟩ | h | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbeW.head])
  | both _ _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | fldI _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])


/-- Alias soundness: a view at a singleton type is a bare path that joins the path of the
singleton, and is live. -/
theorem VwTy.canon_sngl {w : View s} {q : Path s} (h : VwTy Γ Ξ w (.sngl q)) :
    ∃ p, w = .bare p ∧ Joinable Γ p q ∧ Live Γ p := by
  have hJ := Joinable.admissible hΓ
  have hn : ∀ {p : Path s} {X : Ty s}, ResStar Γ p (.sngl q) X →
      Conv (Joinable Γ) (.sngl q) X :=
    fun hr => hr.normal (by simp [CoPDotProbeW.head]) (by simp [CoPDotProbeW.head])
  cases h with
  | loc hs hl h₀ =>
      have e := (hn h₀).head_eq
      rcases (hl.locTy hΓ).head_cases with h | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbeW.head])
  | comp hs hl hsub h₀ =>
      have e := (hn h₀).head_eq
      rcases (hsub.shape (hl.shape_at hΓ)).head_cases with h | ⟨A, h⟩ | ⟨a, h⟩ | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbeW.head])
  | sngl h₀ hj hlive => exact ⟨_, rfl, hJ.trans hj (hJ.symm (hn h₀).sngl_inv), hlive⟩
  | top _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | inj _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | wrap _ hc h₀ =>
      have e := (hn h₀).head_eq
      rcases Wrap.head_cases hJ _ hc with h | ⟨A, h⟩ | ⟨a, h⟩ | h | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbeW.head])
  | both _ _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | fldI _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])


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
    fun hr => hr.normal (by simp [CoPDotProbeW.head]) (by simp [CoPDotProbeW.head])
  cases h with
  | loc hs hl h₀ =>
      have e := (hn h₀).head_eq
      rcases (hl.locTy hΓ).head_cases with h | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbeW.head])
  | comp hs hl hsub h₀ =>
      obtain ⟨X, e, hX⟩ := (hn h₀).trm_left
      subst e
      exact .inl ⟨_, _, _, X, rfl, hs, hl, hsub, hX⟩
  | sngl h₀ _ _ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | top _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | inj _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | @wrap k w' S N _ hw hc h₀ =>
      have hcN := hn h₀
      cases k with
      | inl =>
          -- **GDOT-80**: a union wrapper has a union target
          obtain ⟨T', U', _, hN⟩ := inv_inl hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | inr =>
          obtain ⟨T', U', _, hN⟩ := inv_inr hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | fld b c =>
          obtain ⟨T₁, U₁, hS, hN, hc'⟩ := inv_fld hJ hc
          obtain ⟨U', e, hU⟩ := (Conv.trans hJ hcN (Conv.symm hJ hN)).trm_left
          cases e
          exact .inr (.inl ⟨c, w', T₁, rfl, hw.conv hΓ (Conv.symm hJ hS),
            .conv hc' (Conv.refl hJ _) (Conv.symm hJ hU)⟩)
      | pair c d =>
          obtain ⟨T, U, hN, _, _⟩ := inv_pair hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | typ A c d =>
          obtain ⟨S₁, S₂, T₁, T₂, _, hN, _, _⟩ := inv_typ hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | all c d =>
          obtain ⟨S₁, S₂, T₁, T₂, _, hN⟩ := inv_all hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
  | both _ _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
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
    fun hr => hr.normal (by simp [CoPDotProbeW.head]) (by simp [CoPDotProbeW.head])
  cases h with
  | loc hs hl h₀ =>
      have e := (hn h₀).head_eq
      rcases (hl.locTy hΓ).head_cases with h | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbeW.head])
  | comp hs hl hsub h₀ =>
      obtain ⟨S', U', e, hS, hU⟩ := (hn h₀).typ_left
      subst e
      -- the component is a declaration of a shape, so its two bounds are one type
      have hD := Comp.dshape (hl.shape_at hΓ) hsub
      cases hD with
      | typ => exact .inl ⟨_, _, _, _, rfl, hs, hl, hsub, hS, hU⟩
  | sngl h₀ _ _ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | top _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | inj _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | @wrap k w' S₀ N _ hw hc h₀ =>
      have hcN := hn h₀
      cases k with
      | inl =>
          -- **GDOT-80**: a union wrapper has a union target
          obtain ⟨T', U', _, hN⟩ := inv_inl hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | inr =>
          obtain ⟨T', U', _, hN⟩ := inv_inr hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | typ B c d =>
          obtain ⟨S₁, S₂, T₁, T₂, hS₀, hN, hc₁, hc₂⟩ := inv_typ hJ hc
          obtain ⟨S', U', e, hS, hU⟩ := (Conv.trans hJ hcN (Conv.symm hJ hN)).typ_left
          cases e
          exact .inr ⟨c, d, w', S₁, T₁, rfl, hw.conv hΓ (Conv.symm hJ hS₀),
            .conv hc₁ hS (Conv.refl hJ _), .conv hc₂ (Conv.refl hJ _) (Conv.symm hJ hU)⟩
      | pair c d =>
          obtain ⟨T, U, hN, _, _⟩ := inv_pair hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | fld b c =>
          obtain ⟨T₁, U₁, _, hN, _⟩ := inv_fld hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | all c d =>
          obtain ⟨S₁, S₂, T₁, T₂, _, hN⟩ := inv_all hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
  | both _ _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | fldI _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])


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
    fun hr => hr.normal (by simp [CoPDotProbeW.head]) (by simp [CoPDotProbeW.head])
  cases h with
  | loc hs hl h₀ =>
      have e := (hn h₀).head_eq
      rcases (hl.locTy hΓ).head_cases with h | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbeW.head])
  | comp hs hl hsub h₀ =>
      obtain ⟨C₁, C₂, e, h₁, h₂⟩ := (hn h₀).and_left
      subst e
      exact .inl ⟨_, rfl, .comp hs hl hsub.and_left (.refl h₁),
        .comp hs hl hsub.and_right (.refl h₂)⟩
  | sngl h₀ _ _ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | top _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | inj _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | @wrap k w' S N _ hw hc h₀ =>
      have hcN := hn h₀
      cases k with
      | inl =>
          -- **GDOT-80**: a union wrapper has a union target
          obtain ⟨T', U', _, hN⟩ := inv_inl hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | inr =>
          obtain ⟨T', U', _, hN⟩ := inv_inr hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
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
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | typ A c d =>
          obtain ⟨S₁, S₂, T₁', T₂', _, hN, _, _⟩ := inv_typ hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | all c d =>
          obtain ⟨S₁, S₂, T₁', T₂', _, hN⟩ := inv_all hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
  | @both w₁ w₂ U₁ U₂ _ h₁ h₂ he h₀ =>
      obtain ⟨C₁, C₂, e, hc₁, hc₂⟩ := (hn h₀).and_left
      cases e
      exact .inr (.inr ⟨w₁, w₂, rfl, h₁.conv hΓ hc₁, h₂.conv hΓ hc₂, he⟩)
  | fldI _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])


/-- **GDOT-80: the canonical forms at a union** (`OptW.CanonOrW`): an injection of a view at one
side.  No other rule concludes at a type that converts to a union, and resolution does not start
at a union. -/
theorem VwTy.canon_or {w : View s} {T U : Ty s} (h : VwTy Γ Ξ w (.or T U)) :
    (∃ w' : View s, w = .wrap .inl w' ∧ VwTy Γ Ξ w' T) ∨
      (∃ w' : View s, w = .wrap .inr w' ∧ VwTy Γ Ξ w' U) := by
  have hJ := Joinable.admissible hΓ
  have hn : ∀ {p : Path s} {X : Ty s}, ResStar Γ p (.or T U) X →
      Conv (Joinable Γ) (.or T U) X :=
    fun hr => hr.normal (by simp [CoPDotProbeW.head]) (by simp [CoPDotProbeW.head])
  cases h with
  | loc hs hl h₀ =>
      have e := (hn h₀).head_eq
      rcases (hl.locTy hΓ).head_cases with h | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbeW.head])
  | comp hs hl hsub h₀ =>
      have e := (hn h₀).head_eq
      rcases (hsub.shape (hl.shape_at hΓ)).head_cases with h | ⟨A, h⟩ | ⟨a, h⟩ | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbeW.head])
  | sngl h₀ _ _ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | top _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | inj _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | @wrap k w' S N _ hw hc h₀ =>
      have hcN := hn h₀
      cases k with
      | inl =>
          obtain ⟨T', U', hS, hN⟩ := inv_inl hJ hc
          obtain ⟨C₁, C₂, e, h₁, _⟩ := (Conv.trans hJ hcN (Conv.symm hJ hN)).or_left
          cases e
          exact .inl ⟨w', rfl, hw.conv hΓ (Conv.trans hJ h₁ (Conv.symm hJ hS))⟩
      | inr =>
          obtain ⟨T', U', hS, hN⟩ := inv_inr hJ hc
          obtain ⟨C₁, C₂, e, _, h₂⟩ := (Conv.trans hJ hcN (Conv.symm hJ hN)).or_left
          cases e
          exact .inr ⟨w', rfl, hw.conv hΓ (Conv.trans hJ h₂ (Conv.symm hJ hS))⟩
      | pair c d =>
          obtain ⟨T₁', U₁, hN, _, _⟩ := inv_pair hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | fld b c =>
          obtain ⟨T₁', U₁, _, hN, _⟩ := inv_fld hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | typ A c d =>
          obtain ⟨S₁, S₂, T₁', T₂', _, hN, _, _⟩ := inv_typ hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | all c d =>
          obtain ⟨S₁, S₂, T₁', T₂', _, hN⟩ := inv_all hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
  | both _ _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | fldI _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])


/-- The canonical forms at a function type. -/
theorem VwTy.canon_all {w : View s} {S : Ty s} {U : Ty (s,x)} (h : VwTy Γ Ξ w (.all S U)) :
    (∃ (p l : Path s) (D : Ty s), w = .bare p ∧ LSteps Γ p l ∧ Loc Γ l D ∧
        Conv (Joinable Γ) (.all S U) D) ∨
    (∃ (c : Co s) (d : Co (s,x)) (w' : View s) (S₀ : Ty s), w = .wrap (.all c d) w' ∧
        VwTy Γ Ξ w' S₀ ∧ CTy (Joinable Γ) Γ (.all c d) S₀ (.all S U)) := by
  have hJ := Joinable.admissible hΓ
  have hn : ∀ {p : Path s} {X : Ty s}, ResStar Γ p (.all S U) X →
      Conv (Joinable Γ) (.all S U) X :=
    fun hr => hr.normal (by simp [CoPDotProbeW.head]) (by simp [CoPDotProbeW.head])
  cases h with
  | loc hs hl h₀ => exact .inl ⟨_, _, _, rfl, hs, hl, hn h₀⟩
  | comp hs hl hsub h₀ =>
      have e := (hn h₀).head_eq
      rcases (hsub.shape (hl.shape_at hΓ)).head_cases with h | ⟨A, h⟩ | ⟨a, h⟩ | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbeW.head])
  | sngl h₀ _ _ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | top _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | inj _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | @wrap k w' S₀ N _ hw hc h₀ =>
      have hcN := hn h₀
      cases k with
      | inl =>
          -- **GDOT-80**: a union wrapper has a union target
          obtain ⟨T', U', _, hN⟩ := inv_inl hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | inr =>
          obtain ⟨T', U', _, hN⟩ := inv_inr hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | all c d =>
          exact .inr ⟨c, d, w', S₀, rfl, hw, .conv hc (Conv.refl hJ _) (Conv.symm hJ hcN)⟩
      | pair c d =>
          obtain ⟨T, U', hN, _, _⟩ := inv_pair hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | fld b c =>
          obtain ⟨T₁, U₁, _, hN, _⟩ := inv_fld hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | typ A c d =>
          obtain ⟨S₁, S₂, T₁, T₂, _, hN, _, _⟩ := inv_typ hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
  | both _ _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | fldI _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])


end


end CoPDotEvalW

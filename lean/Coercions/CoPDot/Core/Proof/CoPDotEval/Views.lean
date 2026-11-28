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

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotEval/Views.lean` of the frozen GDOT-80 package (sha256 `a902491beedbd22af0e2d18d651086b32993c7a87b12a248a03ed4d4a8a2e278`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotEval.Views` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe3/CoPDotEval/Views.lean` (sha256 `f610019afdc864fdbc8ecb8dd009fbb4dd30edea171ca251212703ff5a95aaaa`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotEvalW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv Head)

open CoPDotAnnW (PEv Co PTy CTy)

theorem View.repath_path : ∀ (w : View s) (p : Path s), (w.repath p).path = p
  | .bare _, _ => rfl
  | .wrap _ w, p => View.repath_path w p
  | .both w₁ _, p => View.repath_path w₁ p
  | .fldI _ _ _, _ => rfl
  | .inj _ _ w, p => View.repath_path w p


theorem LocTy.head_cases {s : Sig} {D : Ty s} (h : LocTy D) :
    CoPDotProbeW.head D = .mu ∨ CoPDotProbeW.head D = .all := by
  cases h with
  | all => exact .inr rfl
  | mu _ => exact .inl rfl


theorem Shape.head_cases {s : Sig} {C : Ty s} (h : Shape C) :
    CoPDotProbeW.head C = .and ∨ (∃ A, CoPDotProbeW.head C = .typ A) ∨
      (∃ a, CoPDotProbeW.head C = .trm a) ∨ CoPDotProbeW.head C = .top := by
  cases h with
  | top => exact .inr (.inr (.inr rfl))
  | one hD =>
      cases hD with
      | typ => exact .inr (.inl ⟨_, rfl⟩)
      | sngl => exact .inr (.inr (.inl ⟨_, rfl⟩))
      | all => exact .inr (.inr (.inl ⟨_, rfl⟩))
      | mu _ => exact .inr (.inr (.inl ⟨_, rfl⟩))
  | and _ _ _ => exact .inl rfl


/-- The target of a wrapper's coercion is an intersection, a declaration, a function type or
(**GDOT-80**, the changed conclusion of `option-design.md` 12.7) a union. -/
theorem Wrap.head_cases {s : Sig} {J : PRel s} (hJ : J.Admissible) {Γ : Ctx s} (k : Wrap s)
    {S N : Ty s} (h : CTy J Γ k.co S N) :
    CoPDotProbeW.head N = .and ∨ (∃ A, CoPDotProbeW.head N = .typ A) ∨
      (∃ a, CoPDotProbeW.head N = .trm a) ∨ CoPDotProbeW.head N = .all ∨
      CoPDotProbeW.head N = .or := by
  cases k with
  | pair c d =>
      obtain ⟨T, U, hN, _, _⟩ := inv_pair hJ h
      exact .inl hN.head_eq.symm
  | fld a c =>
      obtain ⟨T, U, _, hN, _⟩ := inv_fld hJ h
      exact .inr (.inr (.inl ⟨a, hN.head_eq.symm⟩))
  | typ A c d =>
      obtain ⟨S₁, S₂, T₁, T₂, _, hN, _, _⟩ := inv_typ hJ h
      exact .inr (.inl ⟨A, hN.head_eq.symm⟩)
  | all c d =>
      obtain ⟨S₁, S₂, T₁, T₂, _, hN⟩ := inv_all hJ h
      exact .inr (.inr (.inr (.inl hN.head_eq.symm)))
  | inl =>
      obtain ⟨T, U, _, hN⟩ := inv_inl hJ h
      exact .inr (.inr (.inr (.inr hN.head_eq.symm)))
  | inr =>
      obtain ⟨T, U, _, hN⟩ := inv_inr hJ h
      exact .inr (.inr (.inr (.inr hN.head_eq.symm)))


/-- A head that takes no resolution step. -/
def NormalHead (h : Head) : Prop := h ≠ .mu ∧ ∀ A, h ≠ .sel A


theorem Shape.normal {s : Sig} {C : Ty s} (h : Shape C) : NormalHead (CoPDotProbeW.head C) := by
  rcases h.head_cases with e | ⟨A, e⟩ | ⟨a, e⟩ | e <;> rw [e] <;> exact ⟨by simp, by simp⟩


theorem Wrap.target_normal {s : Sig} {J : PRel s} (hJ : J.Admissible) {Γ : Ctx s} (k : Wrap s)
    {S N : Ty s} (h : CTy J Γ k.co S N) : NormalHead (CoPDotProbeW.head N) := by
  rcases Wrap.head_cases hJ k h with e | ⟨A, e⟩ | ⟨a, e⟩ | e | e <;> rw [e] <;>
    exact ⟨by simp, by simp⟩


/-- A type that takes a resolution step is not convertible to a type with a normal head. -/
theorem Res.not_conv_normal {s : Sig} {Γ : Ctx s} {p : Path s} {T M X : Ty s}
    (hr : Res Γ p T M) (hc : Conv (Joinable Γ) T X) (hX : NormalHead (CoPDotProbeW.head X)) :
    False := by
  have e := hc.head_eq
  rcases hr.source_head with h | ⟨A, h⟩
  · exact hX.1 (e.symm.trans h)
  · exact hX.2 A (e.symm.trans h)


theorem ResStar.trans {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {p : Path s} {T M C : Ty s}
    (h₁ : ResStar Γ p T M) (h₂ : ResStar Γ p M C) : ResStar Γ p T C := by
  induction h₁ with
  | refl hc => exact ResStar.conv_left hΓ hc h₂
  | step hc hr _ ih => exact .step hc hr (ih h₂)


theorem VwTy.live {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} (hΓ : WF Γ) {w : View s} {T : Ty s}
    (h : VwTy Γ Ξ w T) : Live Γ w.path := by
  induction h with
  | loc hs hl _ => exact Reaches.live hΓ _ ⟨hs, hl⟩
  | comp hs hl _ _ => exact Reaches.live hΓ _ ⟨hs, hl⟩
  | sngl _ _ hlive => exact hlive
  | top _ _ ih => exact ih
  | wrap _ _ _ ih => exact ih
  | both _ _ _ _ ih₁ _ => exact ih₁
  | fldI _ he _ ih =>
      rw [he] at ih
      exact ih.sel_inv.1
  | inj _ _ _ ih => exact ih


/-- Typing moves backward along the resolution closure at the subject. -/
theorem VwTy.pre {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} (hΓ : WF Γ) {w : View s} {T T' : Ty s}
    (h : VwTy Γ Ξ w T) (hr : ResStar Γ w.path T' T) : VwTy Γ Ξ w T' := by
  cases h with
  | loc hs hl h₀ => exact .loc hs hl (hr.trans hΓ h₀)
  | comp hs hl hsub h₀ => exact .comp hs hl hsub (hr.trans hΓ h₀)
  | sngl h₀ hj hlive => exact .sngl (hr.trans hΓ h₀) hj hlive
  | top hw h₀ => exact .top hw (hr.trans hΓ h₀)
  | wrap hw hc h₀ => exact .wrap hw hc (hr.trans hΓ h₀)
  | both h₁ h₂ he h₀ => exact .both h₁ h₂ he (hr.trans hΓ h₀)
  | fldI hw he h₀ => exact .fldI hw he (hr.trans hΓ h₀)
  | inj hm hw h₀ => exact .inj hm hw (hr.trans hΓ h₀)


/-- View typing is closed under conversion. -/
theorem VwTy.conv {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} (hΓ : WF Γ) {w : View s} {T T' : Ty s}
    (h : VwTy Γ Ξ w T) (hc : Conv (Joinable Γ) T' T) : VwTy Γ Ξ w T' :=
  h.pre hΓ (.refl hc)


/-- Backward along a resolution step. -/
theorem VwTy.back {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} (hΓ : WF Γ) {w : View s} {T M : Ty s}
    (h : VwTy Γ Ξ w M) (hr : Res Γ w.path T M) : VwTy Γ Ξ w T :=
  h.pre hΓ (ResStar.cons hΓ hr (ResStar.rfl' hΓ M))


/-- **Forward along a resolution step, or a suspension at its anchor** (GDOT-4).

The accepted `VwTy.fwd` said: a view at `T` is a view at `M` when `T ▷ M`.  With suspensions that
is false: a suspension labelled `(l, A)` is a view at `l.A` and need not be a view at the
definition of `l.A`.  What is true: the view is a view at `M`, **or** it is a suspension labelled
`(l, A)` and `T` is convertible to the selection `l.A` at that anchor (a path, since GDOT-13;
a root variable before).  In the second case the
evaluator forces (`Step.up_force`); see `fwd_mu` for the first resolution rule, where the second
case cannot arise. -/
theorem VwTy.fwd' {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} (hΓ : WF Γ) {w : View s} {T M : Ty s}
    (h : VwTy Γ Ξ w T) (hr : Res Γ w.path T M) :
    VwTy Γ Ξ w M ∨
      ∃ (l : Path s) (A : Label) (w₀ : View s), w = .inj l A w₀ ∧
        Conv (Joinable Γ) T (.sel l A) := by
  have hJ := Joinable.admissible hΓ
  cases h with
  | loc hs hl h₀ =>
      rcases h₀.inv hΓ hr with hc | h'
      · cases hr with
        | mu =>
            -- `T` is a `μ` type convertible to the declared type: retype by the whole record
            obtain ⟨R, e, hTR⟩ := hc.mu_left
            subst e
            exact .inl (.comp hs hl .refl (.refl (Conv.open hJ hTR (Joinable.of_steps hs))))
        | sel _ _ _ =>
            obtain ⟨q', e, _⟩ := hc.sel_left
            subst e
            cases hl.locTy hΓ
      · exact .inl (.loc hs hl h')
  | comp hs hl hsub h₀ =>
      rcases h₀.inv hΓ hr with hc | h'
      · exact (hr.not_conv_normal hc (Shape.normal (hsub.shape (hl.shape_at hΓ)))).elim
      · exact .inl (.comp hs hl hsub h')
  | sngl h₀ hj hlive =>
      rcases h₀.inv hΓ hr with hc | h'
      · exact (hr.not_conv_normal hc ⟨by simp [CoPDotProbeW.head], by simp [CoPDotProbeW.head]⟩).elim
      · exact .inl (.sngl h' hj hlive)
  | top hw h₀ =>
      rcases h₀.inv hΓ hr with hc | h'
      · exact (hr.not_conv_normal hc ⟨by simp [CoPDotProbeW.head], by simp [CoPDotProbeW.head]⟩).elim
      · exact .inl (.top hw h')
  | wrap hw hc₀ h₀ =>
      rcases h₀.inv hΓ hr with hc | h'
      · exact (hr.not_conv_normal hc (Wrap.target_normal hJ _ hc₀)).elim
      · exact .inl (.wrap hw hc₀ h')
  | both h₁ h₂ he h₀ =>
      rcases h₀.inv hΓ hr with hc | h'
      · exact (hr.not_conv_normal hc ⟨by simp [CoPDotProbeW.head], by simp [CoPDotProbeW.head]⟩).elim
      · exact .inl (.both h₁ h₂ he h')
  | fldI hw he h₀ =>
      rcases h₀.inv hΓ hr with hc | h'
      · exact (hr.not_conv_normal hc ⟨by simp [CoPDotProbeW.head], by simp [CoPDotProbeW.head]⟩).elim
      · exact .inl (.fldI hw he h')
  | inj hm hw h₀ =>
      -- the one case in which the type may be the anchor itself
      rcases h₀.inv hΓ hr with hc | h'
      · exact .inr ⟨_, _, _, rfl, hc⟩
      · exact .inl (.inj hm hw h')


/-- **Forward along the unfolding of a recursive type**: this half of the accepted `VwTy.fwd`
survives for every view, suspensions included. -/
theorem VwTy.fwd_mu {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} (hΓ : WF Γ) {w : View s}
    {T₀ : Ty (s,x)} (h : VwTy Γ Ξ w (.mu T₀)) : VwTy Γ Ξ w (T₀.substPath w.path) := by
  rcases h.fwd' hΓ .mu with h' | ⟨_, _, _, _, hc⟩
  · exact h'
  · exact absurd hc.head_eq (by simp [CoPDotProbeW.head])


/-- **GDOT-80-R2**: a view at a self-independent recursive type `μ(z. T↑)` is a view at `T`
(`fwd_mu`, and `T↑` opened at any path is `T`).  The view account of `unmu`. -/
theorem VwTy.unmu {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} (hΓ : WF Γ) {w : View s}
    {T : Ty s} (h : VwTy Γ Ξ w (.mu T.weaken)) : VwTy Γ Ξ w T := by
  have h' := h.fwd_mu hΓ
  rwa [PDotU.Ty.weaken_substPath] at h'


/-- The payload of a suspension is a view at the claimed lower bound of its seal, at whatever type
the suspension itself is viewed. -/
theorem VwTy.inj_inv {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} {l : Path s} {A : Label}
    {w₀ : View s} : ∀ {w : View s} {T : Ty s}, VwTy Γ Ξ w T → w = .inj l A w₀ →
      ∃ m, Ξ l A = some m ∧ VwTy Γ Ξ w₀ m.L := by
  intro w T h
  induction h with
  | loc _ _ _ => intro e; cases e
  | comp _ _ _ _ => intro e; cases e
  | sngl _ _ _ => intro e; cases e
  | top _ _ ih => exact ih
  | wrap _ _ _ _ => intro e; cases e
  | both _ _ _ _ _ _ => intro e; cases e
  | fldI _ _ _ _ => intro e; cases e
  | inj hm hw _ _ =>
      intro e
      injection e with e₁ e₂ e₃
      subst e₁; subst e₂; subst e₃
      exact ⟨_, hm, hw⟩


/-- Transport of a typed view to a joinable subject that is live. -/
theorem VwTy.repath {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} (hΓ : WF Γ) {w : View s} {T : Ty s}
    (h : VwTy Γ Ξ w T) : ∀ p : Path s, Joinable Γ p w.path → Live Γ p → VwTy Γ Ξ (w.repath p) T := by
  have hJ := Joinable.admissible hΓ
  induction h with
  | loc hs hl h₀ =>
      intro p hj _
      exact .loc (Reaches.of_join hΓ hj ⟨hs, hl⟩).1 hl (h₀.join hΓ (hJ.symm hj))
  | comp hs hl hsub h₀ =>
      intro p hj _
      exact .comp (Reaches.of_join hΓ hj ⟨hs, hl⟩).1 hl hsub (h₀.join hΓ (hJ.symm hj))
  | sngl h₀ hj₀ _ =>
      intro p hj hp
      exact .sngl (h₀.join hΓ (hJ.symm hj)) (hJ.trans hj hj₀) hp
  | top _ h₀ ih =>
      intro p hj hp
      refine .top (ih p hj hp) ?_
      rw [View.repath_path]
      exact h₀.join hΓ (hJ.symm hj)
  | wrap _ hc h₀ ih =>
      intro p hj hp
      refine .wrap (ih p hj hp) hc ?_
      rw [View.repath_path]
      exact h₀.join hΓ (hJ.symm hj)
  | both _ _ he h₀ ih₁ ih₂ =>
      intro p hj hp
      refine .both (ih₁ p hj hp) (ih₂ p (by rw [he]; exact hj) hp) ?_ ?_
      · rw [View.repath_path, View.repath_path]
      · rw [View.repath_path]
        exact h₀.join hΓ (hJ.symm hj)
  | @fldI p₀ a w T' T hw he h₀ ih =>
      intro p hj hp
      -- the inner view moves to `p.a`, which is live because `FieldOK` moves along joinability
      have hlive := VwTy.live hΓ hw
      rw [he] at hlive
      have hp' : Live Γ (p.sel a) := .sel hp (FieldOK.of_join hΓ hj hlive.sel_inv.2)
      refine .fldI (ih (p.sel a) ?_ hp') (View.repath_path _ _) (h₀.join hΓ (hJ.symm hj))
      rw [he]
      exact hJ.sel a hj
  | inj hm _ h₀ ih =>
      -- the label stays; the payload moves to the new subject
      intro p hj hp
      refine .inj hm (ih p hj hp) ?_
      rw [View.repath_path]
      exact h₀.join hΓ (hJ.symm hj)


end CoPDotEvalW

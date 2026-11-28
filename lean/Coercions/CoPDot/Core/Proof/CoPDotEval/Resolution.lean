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

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotEval/Resolution.lean` of the frozen GDOT-80 package (sha256 `94b0bc9db4f8fd8d13fd53028848e50502c1f8f5b4f2eb9dda4c4ccc4b7895a0`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotEval.Resolution` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe3/CoPDotEval/Resolution.lean` (sha256 `4b24dceef21f289ee6aa884b265fb70c3d057f47a7a97f431217624c190a68a2`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotEvalW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv Head head)

/-- Determinism up to conversion. -/
theorem Res.conv_det {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {p p' : Path s} {T T' M M' : Ty s}
    (hj : Joinable Γ p p') (hc : Conv (Joinable Γ) T T') (h : Res Γ p T M)
    (h' : Res Γ p' T' M') : Conv (Joinable Γ) M M' := by
  have hJ := Joinable.admissible hΓ
  cases h with
  | mu =>
      cases h' with
      | mu => exact Conv.open hJ hc.mu_inv hj
      | sel _ _ _ => cases hc
  | sel hs hl hcomp =>
      cases h' with
      | mu => cases hc
      | sel hs' hl' hcomp' =>
          obtain ⟨hA, hq⟩ := hc.sel_inv
          subst hA
          obtain ⟨e₁, e₂⟩ := Reaches.unique hΓ (Reaches.of_join hΓ hq ⟨hs', hl'⟩) ⟨hs, hl⟩
          subst e₁
          cases e₂
          have e := Comp.unique (hl.shape_at hΓ) hcomp hcomp' rfl
          cases e
          exact Conv.refl hJ _


theorem ResStar.conv_left {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {p : Path s} {T T' C : Ty s}
    (hc : Conv (Joinable Γ) T T') (h : ResStar Γ p T' C) : ResStar Γ p T C := by
  have hJ := Joinable.admissible hΓ
  cases h with
  | refl h' => exact .refl (Conv.trans hJ hc h')
  | step h₁ hr rest => exact .step (Conv.trans hJ hc h₁) hr rest


theorem ResStar.rfl' {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {p : Path s} (T : Ty s) :
    ResStar Γ p T T :=
  .refl (Conv.refl (Joinable.admissible hΓ) T)


/-- Prepend a resolution step. -/
theorem ResStar.cons {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {p : Path s} {T M C : Ty s}
    (hr : Res Γ p T M) (h : ResStar Γ p M C) : ResStar Γ p T C :=
  .step (Conv.refl (Joinable.admissible hΓ) T) hr h


/-- Inversion: a closure from a type that steps either is a conversion or passes through the
step. -/
theorem ResStar.inv {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {p : Path s} {T M C : Ty s}
    (h : ResStar Γ p T C) (hr : Res Γ p T M) :
    Conv (Joinable Γ) T C ∨ ResStar Γ p M C := by
  have hJ := Joinable.admissible hΓ
  cases h with
  | refl h' => exact .inl h'
  | step h₁ hr' rest =>
      exact .inr (ResStar.conv_left hΓ (Res.conv_det hΓ (hJ.refl p) h₁ hr hr') rest)


/-- Only a `μ` type and a selection take a resolution step. -/
theorem Res.source_head {s : Sig} {Γ : Ctx s} {p : Path s} {T M : Ty s} (h : Res Γ p T M) :
    CoPDotProbeW.head T = .mu ∨ ∃ A, CoPDotProbeW.head T = .sel A := by
  cases h with
  | mu => exact .inl rfl
  | sel _ _ _ => exact .inr ⟨_, rfl⟩


/-- From a head that does not step, the closure is conversion. -/
theorem ResStar.normal {s : Sig} {Γ : Ctx s} {p : Path s} {T C : Ty s}
    (h : ResStar Γ p T C) (hn : CoPDotProbeW.head T ≠ .mu)
    (hs : ∀ A, CoPDotProbeW.head T ≠ .sel A) :
    Conv (Joinable Γ) T C := by
  cases h with
  | refl h' => exact h'
  | step h₁ hr _ =>
      have e := h₁.head_eq
      rcases hr.source_head with h | ⟨A, h⟩
      · exact (hn (e.trans h)).elim
      · exact (hs A (e.trans h)).elim


/-- The closure does not depend on the subject within its joinability class. -/
theorem ResStar.join {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {p p' : Path s} {T C : Ty s}
    (h : ResStar Γ p T C) (hj : Joinable Γ p p') : ResStar Γ p' T C := by
  have hJ := Joinable.admissible hΓ
  induction h with
  | refl h' => exact .refl h'
  | step h₁ hr _ ih =>
      cases hr with
      | mu =>
          exact .step h₁ .mu
            (ResStar.conv_left hΓ (Conv.open hJ (Conv.refl_lift _) (hJ.symm hj)) ih)
      | sel hs hl hc => exact .step h₁ (.sel hs hl hc) ih


end CoPDotEvalW

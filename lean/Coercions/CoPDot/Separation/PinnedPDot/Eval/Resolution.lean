import Coercions.CoPDot.Separation.PinnedPDot.Eval.Lookup

/-!
# Resolution, closed under the conversion that joinability induces

`Res Γ p T M` is one resolution step for a view whose subject is the path `p`:

* `μ(z. T) ▷ T⟨p⟩`: the recursive type is unfolded at the subject;
* `q.A ▷ U` when the lookup of `q` ends at a location declared at `μ(z. T)` and `{A : U..U}` is a
  component of `T⟨l⟩`.

The subject is explicit because the first rule depends on it.  `ResStar Γ p T C` is the closure of
`▷` together with probe 1's conversion `Conv` at the relation `Joinable Γ`.  The design's rule
unfolded at any path joinable to the subject; with conversion in the closure that is the same
closure (`ResStar.join`).

Results (required result 1), under `WF Γ`:

* `Res.conv_det`: determinism up to conversion.  Convertible types, at joinable subjects, step to
  convertible types.  The `μ` case is the opening corollary of probe 1; the selection case is that
  joinable receivers reach the same location, whose member `A` has one declaration;
* `ResStar.inv`: if `T ↠ C` and `T ▷ M` then `T ≈ C` or `M ↠ C`;
* `Res.source_head`, `ResStar.normal`: only a `μ` type and a selection step, so from any other head the
  closure is conversion;
* `ResStar.conv_left`, `ResStar.conv_right`, `ResStar.join`: closure under conversion on both
  sides and under joinability of the subject.
-/

namespace PinnedPDot.Eval

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv Head head)

/-- One resolution step at the subject `p`. -/
inductive Res {s : Sig} (Γ : Ctx s) (p : Path s) : Ty s → Ty s → Prop where
  | mu {T : Ty (s,x)} : Res Γ p (.mu T) (T.substPath p)
  | sel {q l : Path s} {T : Ty (s,x)} {A : Label} {U : Ty s} :
      LSteps Γ q l → Loc Γ l (.mu T) → Comp (.typ A U U) (T.substPath l) →
      Res Γ p (.sel q A) U

/-- `T ↠ C` at the subject `p`: conversions and resolution steps. -/
inductive ResStar {s : Sig} (Γ : Ctx s) (p : Path s) : Ty s → Ty s → Prop where
  | refl {T C : Ty s} : Conv (Joinable Γ) T C → ResStar Γ p T C
  | step {T T' M C : Ty s} :
      Conv (Joinable Γ) T T' → Res Γ p T' M → ResStar Γ p M C → ResStar Γ p T C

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

theorem ResStar.conv_right {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {p : Path s} {T C C' : Ty s}
    (h : ResStar Γ p T C) (hc : Conv (Joinable Γ) C C') : ResStar Γ p T C' := by
  have hJ := Joinable.admissible hΓ
  induction h with
  | refl h' => exact .refl (Conv.trans hJ h' hc)
  | step h₁ hr _ ih => exact .step h₁ hr (ih hc)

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
    CoPDotProbe.head T = .mu ∨ ∃ A, CoPDotProbe.head T = .sel A := by
  cases h with
  | mu => exact .inl rfl
  | sel _ _ _ => exact .inr ⟨_, rfl⟩

/-- From a head that does not step, the closure is conversion. -/
theorem ResStar.normal {s : Sig} {Γ : Ctx s} {p : Path s} {T C : Ty s}
    (h : ResStar Γ p T C) (hn : CoPDotProbe.head T ≠ .mu)
    (hs : ∀ A, CoPDotProbe.head T ≠ .sel A) :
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

end PinnedPDot.Eval

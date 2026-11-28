import CoPDotEval.Seals

/-!
# Ordinary views and their typing

A view is a raw path under structural wrappers (`design.md` 4.2), without the raw field-closure
views, which this probe leaves out:

```
w ::= ⟨p⟩ | k · w | both w w | fldI p a w        k ::= ⟨c, d⟩ | fld a c | typ A c d | all c d
```

`w.path` is the subject of the view.  `w.repath p` is the transport of `w` to the subject `p`
(the design's `w.at p`; `at` is a keyword of Lean), defined by recursion, with the inner view of a
`fldI` moved to `p.a`.  `w.Ok` is well-formedness: the two sides of a `both` have one path, and the
inner view of `fldI p a w` has the path `p.a`.

`VwTy Γ w T` is run-time view typing (`design.md` 5.2), named apart from probe 2's `VTy`, which
types values.  Its rules read the context only, through `Loc`, `LSteps`, `Joinable`, `Live` and the
resolution closure; `V-Wrap` uses probe 2's `CTy` at the relation `Joinable Γ`.  `V-Top` has the
well-formedness premise of R10.

Results (required result 2), under `WF Γ`:

* `VwTy.ok`, `VwTy.live`: a typed view is well-formed and its subject is live;
* `VwTy.pre`, `VwTy.conv`, `VwTy.back`: typing moves backward along the resolution closure, hence
  along conversion and along a resolution step;
* `VwTy.fwd`: typing moves forward along a resolution step;
* `VwTy.repath`: transport to a joinable subject that is live.  Liveness of the new subject is a
  hypothesis; the `fldI` case obtains the liveness of the new inner subject from `FieldOK`, which
  does move along joinability.
-/

namespace CoPDotEval

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv Head)
open CoPDotAnn (PEv Co PTy CTy)

/-- The structural wrappers. -/
inductive Wrap : Sig → Type where
  | pair : Co s → Co s → Wrap s
  | fld : Label → Co s → Wrap s
  | typ : Label → Co s → Co s → Wrap s
  | all : Co s → Co (s,x) → Wrap s

/-- The coercion a wrapper stands for. -/
def Wrap.co : Wrap s → Co s
  | .pair c d => .pair c d
  | .fld a c => .fld a c
  | .typ A c d => .typ A c d
  | .all c d => .all c d

/-- Ordinary views. -/
inductive View : Sig → Type where
  | bare : Path s → View s
  | wrap : Wrap s → View s → View s
  | both : View s → View s → View s
  | fldI : Path s → Label → View s → View s
  /-- A suspension (GDOT-4): the view injected into the type member `A` of the **anchor** `l`,
  not yet run.  Since GDOT-13 the anchor is a path, the literal location of the object whose seal
  justifies the suspension; before, it was a root variable.  The anchor is a label of the
  suspension: it is not the subject, and no transport of the view changes it. -/
  | inj : Path s → Label → View s → View s

/-- The subject of a view. -/
def View.path : View s → Path s
  | .bare p => p
  | .wrap _ w => w.path
  | .both w _ => w.path
  | .fldI p _ _ => p
  | .inj _ _ w => w.path

/-- Transport to another subject. -/
def View.repath : View s → Path s → View s
  | .bare _, p => .bare p
  | .wrap k w, p => .wrap k (w.repath p)
  | .both w₁ w₂, p => .both (w₁.repath p) (w₂.repath p)
  | .fldI _ a w, p => .fldI p a (w.repath (p.sel a))
  | .inj y A w, p => .inj y A (w.repath p)

theorem View.repath_path : ∀ (w : View s) (p : Path s), (w.repath p).path = p
  | .bare _, _ => rfl
  | .wrap _ w, p => View.repath_path w p
  | .both w₁ _, p => View.repath_path w₁ p
  | .fldI _ _ _, _ => rfl
  | .inj _ _ w, p => View.repath_path w p

/-- Well-formedness of a view. -/
inductive View.Ok {s : Sig} : View s → Prop where
  | bare {p : Path s} : View.Ok (.bare p)
  | wrap {k : Wrap s} {w : View s} : View.Ok w → View.Ok (.wrap k w)
  | both {w₁ w₂ : View s} : View.Ok w₁ → View.Ok w₂ → w₂.path = w₁.path → View.Ok (.both w₁ w₂)
  | fldI {p : Path s} {a : Label} {w : View s} :
      View.Ok w → w.path = p.sel a → View.Ok (.fldI p a w)
  | inj {l : Path s} {A : Label} {w : View s} : View.Ok w → View.Ok (.inj l A w)

/-- Transport keeps well-formedness. -/
theorem View.Ok.repath {s : Sig} {w : View s} (h : w.Ok) : ∀ p : Path s, (w.repath p).Ok := by
  induction h with
  | bare => intro p; exact .bare
  | wrap _ ih => intro p; exact .wrap (ih p)
  | both _ _ _ ih₁ ih₂ =>
      intro p
      exact .both (ih₁ p) (ih₂ p) (by rw [View.repath_path, View.repath_path])
  | fldI _ _ ih =>
      intro p
      exact .fldI (ih _) (View.repath_path _ _)
  | inj _ ih => intro p; exact .inj (ih p)

/-- `Γ; Ξ ⊨ w : T`, run-time typing of a view, over a context and a seal table.

Two changes from the accepted rules (GDOT-4).  `V-Top` asks that the view be typed at some type,
where the accepted rule asked only that it be well formed: a suspension must not be typed with an
untyped payload.  `V-Inj` is new. -/
inductive VwTy {s : Sig} (Γ : Ctx s) (Ξ : SealTab s) : View s → Ty s → Prop where
  /-- V-Loc: the subject reaches a location, and `T` resolves to its declared type. -/
  | loc {p l : Path s} {D T : Ty s} :
      LSteps Γ p l → Loc Γ l D → ResStar Γ p T D → VwTy Γ Ξ (.bare p) T
  /-- V-Comp: the subject reaches a `μ` location, and `T` resolves to a sub-intersection of its
  opened type. -/
  | comp {p l : Path s} {R : Ty (s,x)} {C T : Ty s} :
      LSteps Γ p l → Loc Γ l (.mu R) → SubInt C (R.substPath l) → ResStar Γ p T C →
      VwTy Γ Ξ (.bare p) T
  /-- V-Sngl: `T` resolves to the singleton of a path that the subject joins; the subject is
  live. -/
  | sngl {p q : Path s} {T : Ty s} :
      ResStar Γ p T (.sngl q) → Joinable Γ p q → Live Γ p → VwTy Γ Ξ (.bare p) T
  /-- V-Top: a typed view, at a type that resolves to `⊤`. -/
  | top {w : View s} {S T : Ty s} :
      VwTy Γ Ξ w S → ResStar Γ w.path T .top → VwTy Γ Ξ w T
  /-- V-Wrap. -/
  | wrap {k : Wrap s} {w : View s} {S N T : Ty s} :
      VwTy Γ Ξ w S → CTy (Joinable Γ) Γ k.co S N → ResStar Γ w.path T N → VwTy Γ Ξ (.wrap k w) T
  /-- V-Both. -/
  | both {w₁ w₂ : View s} {T₁ T₂ T : Ty s} :
      VwTy Γ Ξ w₁ T₁ → VwTy Γ Ξ w₂ T₂ → w₂.path = w₁.path → ResStar Γ w₁.path T (.and T₁ T₂) →
      VwTy Γ Ξ (.both w₁ w₂) T
  /-- V-FldI. -/
  | fldI {p : Path s} {a : Label} {w : View s} {T' T : Ty s} :
      VwTy Γ Ξ w T' → w.path = p.sel a → ResStar Γ p T (.rcd (.trm a T')) →
      VwTy Γ Ξ (.fldI p a w) T
  /-- V-Inj (GDOT-4; anchor at a path since GDOT-13): a suspension labelled by the anchor `l` and
  the member `A`.  The payload is a view at the claimed lower bound of the seal, and `T` resolves
  to the selection `l.A` **at the anchor**.  The subject of the payload is not constrained: it is
  the subject of the view. -/
  | inj {l : Path s} {A : Label} {w : View s} {m : MemSeal s} {T : Ty s} :
      Ξ l A = some m → VwTy Γ Ξ w m.L → ResStar Γ w.path T (.sel l A) →
      VwTy Γ Ξ (.inj l A w) T

/-! ## Heads of the targets of the rules -/

theorem LocTy.head_cases {s : Sig} {D : Ty s} (h : LocTy D) :
    CoPDotProbe.head D = .mu ∨ CoPDotProbe.head D = .all := by
  cases h with
  | all => exact .inr rfl
  | mu _ => exact .inl rfl

theorem Shape.head_cases {s : Sig} {C : Ty s} (h : Shape C) :
    CoPDotProbe.head C = .and ∨ (∃ A, CoPDotProbe.head C = .typ A) ∨
      (∃ a, CoPDotProbe.head C = .trm a) ∨ CoPDotProbe.head C = .top := by
  cases h with
  | top => exact .inr (.inr (.inr rfl))
  | one hD =>
      cases hD with
      | typ => exact .inr (.inl ⟨_, rfl⟩)
      | sngl => exact .inr (.inr (.inl ⟨_, rfl⟩))
      | all => exact .inr (.inr (.inl ⟨_, rfl⟩))
      | mu _ => exact .inr (.inr (.inl ⟨_, rfl⟩))
  | and _ _ _ => exact .inl rfl

/-- The target of a wrapper's coercion is an intersection, a declaration or a function type. -/
theorem Wrap.head_cases {s : Sig} {J : PRel s} (hJ : J.Admissible) {Γ : Ctx s} (k : Wrap s)
    {S N : Ty s} (h : CTy J Γ k.co S N) :
    CoPDotProbe.head N = .and ∨ (∃ A, CoPDotProbe.head N = .typ A) ∨
      (∃ a, CoPDotProbe.head N = .trm a) ∨ CoPDotProbe.head N = .all := by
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
      exact .inr (.inr (.inr hN.head_eq.symm))

/-- A head that takes no resolution step. -/
def NormalHead (h : Head) : Prop := h ≠ .mu ∧ ∀ A, h ≠ .sel A

theorem Shape.normal {s : Sig} {C : Ty s} (h : Shape C) : NormalHead (CoPDotProbe.head C) := by
  rcases h.head_cases with e | ⟨A, e⟩ | ⟨a, e⟩ | e <;> rw [e] <;> exact ⟨by simp, by simp⟩

theorem Wrap.target_normal {s : Sig} {J : PRel s} (hJ : J.Admissible) {Γ : Ctx s} (k : Wrap s)
    {S N : Ty s} (h : CTy J Γ k.co S N) : NormalHead (CoPDotProbe.head N) := by
  rcases Wrap.head_cases hJ k h with e | ⟨A, e⟩ | ⟨a, e⟩ | e <;> rw [e] <;>
    exact ⟨by simp, by simp⟩

/-- A type that takes a resolution step is not convertible to a type with a normal head. -/
theorem Res.not_conv_normal {s : Sig} {Γ : Ctx s} {p : Path s} {T M X : Ty s}
    (hr : Res Γ p T M) (hc : Conv (Joinable Γ) T X) (hX : NormalHead (CoPDotProbe.head X)) :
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

/-! ## Well-formedness and liveness -/

theorem VwTy.ok {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} {w : View s} {T : Ty s} (h : VwTy Γ Ξ w T) : w.Ok := by
  induction h with
  | loc _ _ _ => exact .bare
  | comp _ _ _ _ => exact .bare
  | sngl _ _ _ => exact .bare
  | top _ _ ih => exact ih
  | wrap _ _ _ ih => exact .wrap ih
  | both _ _ he _ ih₁ ih₂ => exact .both ih₁ ih₂ he
  | fldI _ he _ ih => exact .fldI ih he
  | inj _ _ _ ih => exact .inj ih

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

/-! ## Moving the type -/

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
      · exact (hr.not_conv_normal hc ⟨by simp [CoPDotProbe.head], by simp [CoPDotProbe.head]⟩).elim
      · exact .inl (.sngl h' hj hlive)
  | top hw h₀ =>
      rcases h₀.inv hΓ hr with hc | h'
      · exact (hr.not_conv_normal hc ⟨by simp [CoPDotProbe.head], by simp [CoPDotProbe.head]⟩).elim
      · exact .inl (.top hw h')
  | wrap hw hc₀ h₀ =>
      rcases h₀.inv hΓ hr with hc | h'
      · exact (hr.not_conv_normal hc (Wrap.target_normal hJ _ hc₀)).elim
      · exact .inl (.wrap hw hc₀ h')
  | both h₁ h₂ he h₀ =>
      rcases h₀.inv hΓ hr with hc | h'
      · exact (hr.not_conv_normal hc ⟨by simp [CoPDotProbe.head], by simp [CoPDotProbe.head]⟩).elim
      · exact .inl (.both h₁ h₂ he h')
  | fldI hw he h₀ =>
      rcases h₀.inv hΓ hr with hc | h'
      · exact (hr.not_conv_normal hc ⟨by simp [CoPDotProbe.head], by simp [CoPDotProbe.head]⟩).elim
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
  · exact absurd hc.head_eq (by simp [CoPDotProbe.head])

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

/-! ## Transport -/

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

end CoPDotEval

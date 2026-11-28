import Coercions.CoPDot.Separation.PinnedPDot.Eval.Shape

/-!
# Reading a context: locations, lookup, joinability, liveness

The context reading of `design.md` 5.1, on the source's contexts and types.  Nothing here refers
to a store, to typing of evidence, or to FCp.

* `Loc Γ l D`: `l` is a location declared at `D`.  A variable is a location at its context type; a
  field `b` of a location declared at `μ(z. T)` is a location when the component `{b : D}` of
  `T⟨l⟩` has `D` a `μ` or a function type.
* `LStep Γ p p'`, one lookup step: a field `a` of such a location whose component is
  `{a : q.type}` steps to `q`; a step of a prefix is a step.
* `LSteps` is the closure, `Joinable Γ p q` says the two lookups meet, `Reaches Γ p l D` says the
  lookup of `p` ends at the location `l`.
* `FieldOK Γ p a`: every location the lookup of `p` reaches is declared at `μ` of a type with a
  field `a`.  `Live Γ p`: every prefix `p₀.a` of `p` has `FieldOK Γ p₀ a`.

Results, all under the shape condition `WF Γ` of `Shape.lean`:

* `Loc.locTy`, `Loc.unique`, `Loc.normal`: a location has one declared type, a location type, and
  takes no step;
* `LStep.det`, `LSteps.confl`: lookup is deterministic;
* `Joinable.admissible`: joinability is an equivalence and a congruence for selection, so it is an
  alias relation in the sense of probe 1;
* `Reaches.unique`, `Reaches.of_join`: joinable paths reach the same location;
* `FieldOK.of_join`: `FieldOK` moves along joinability.  `Live` does not; see `Examples.lean`;
* `Live.steps`: a live path is a location or takes a step;
* `Reaches.live`: a path whose lookup ends at a location is live.
-/

namespace PinnedPDot.Eval

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv)

/-- `Γ ⊢ l loc : D`. -/
inductive Loc {s : Sig} (Γ : Ctx s) : Path s → Ty s → Prop where
  | var (y : BVar s .var) : Loc Γ (.var y) (Γ.lookup y)
  | fld {l : Path s} {T : Ty (s,x)} {b : Label} {D : Ty s} :
      Loc Γ l (.mu T) → Comp (.trm b D) (T.substPath l) → LocHead D → Loc Γ (l.sel b) D

/-- `Γ ⊢ p ⤳ p'`, one lookup step. -/
inductive LStep {s : Sig} (Γ : Ctx s) : Path s → Path s → Prop where
  | alias {l : Path s} {T : Ty (s,x)} {a : Label} {q : Path s} :
      Loc Γ l (.mu T) → Comp (.trm a (.sngl q)) (T.substPath l) → LStep Γ (l.sel a) q
  | pre {p p' : Path s} (a : Label) : LStep Γ p p' → LStep Γ (p.sel a) (p'.sel a)

/-- `Γ ⊢ p ⤳* q`. -/
inductive LSteps {s : Sig} (Γ : Ctx s) : Path s → Path s → Prop where
  | refl (p : Path s) : LSteps Γ p p
  | step {p q r : Path s} : LStep Γ p q → LSteps Γ q r → LSteps Γ p r

/-! ## Locations -/

theorem Loc.locTy {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {l : Path s} {D : Ty s} (h : Loc Γ l D) :
    LocTy D := by
  induction h with
  | var y => exact hΓ y
  | fld _ hc hh ih =>
      cases ih with
      | mu hT =>
          have hD := Comp.dshape (hT.subst _) hc
          cases hD with
          | sngl => cases hh
          | all => exact .all
          | mu hT' => exact .mu hT'

/-- The opened type of a `μ` location is a record shape. -/
theorem Loc.shape_at {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {l : Path s} {T : Ty (s,x)}
    (h : Loc Γ l (.mu T)) : Shape (T.substPath l) := by
  cases h.locTy hΓ with
  | mu hT => exact hT.subst _

theorem Loc.unique {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {l : Path s} {D D' : Ty s}
    (h : Loc Γ l D) (h' : Loc Γ l D') : D = D' := by
  induction h generalizing D' with
  | var y =>
      cases h' with
      | var => rfl
  | fld h₁ hc _ ih =>
      cases h' with
      | fld h₁' hc' _ =>
          have e := ih h₁'
          cases e
          have e' := Comp.unique (h₁.shape_at hΓ) hc hc' rfl
          cases e'
          rfl

/-- A location takes no lookup step. -/
theorem Loc.normal {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {l : Path s} {D : Ty s} (h : Loc Γ l D) :
    ∀ {p' : Path s}, ¬ LStep Γ l p' := by
  induction h with
  | var y =>
      intro p' hs
      cases hs
  | fld h₁ hc hh ih =>
      intro p' hs
      cases hs with
      | alias h₁' hc' =>
          have e := Loc.unique hΓ h₁ h₁'
          cases e
          have e' := Comp.unique (h₁.shape_at hΓ) hc hc' rfl
          cases e'
          cases hh
      | pre _ hs' => exact ih hs'

/-- A field of a `μ` location steps, when it is declared at a singleton, or is a location. -/
theorem Loc.field {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {l : Path s} {T : Ty (s,x)} {a : Label}
    {X : Ty s} (hl : Loc Γ l (.mu T)) (hc : Comp (.trm a X) (T.substPath l)) :
    (∃ q, X = .sngl q ∧ LStep Γ (l.sel a) q) ∨ (LocHead X ∧ Loc Γ (l.sel a) X) := by
  have hD := Comp.dshape (hl.shape_at hΓ) hc
  cases hD with
  | sngl => exact .inl ⟨_, rfl, .alias hl hc⟩
  | all => exact .inr ⟨.all, .fld hl hc .all⟩
  | mu _ => exact .inr ⟨.mu, .fld hl hc .mu⟩

/-! ## Lookup is deterministic -/

theorem LStep.det {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {p q₁ q₂ : Path s} (h₁ : LStep Γ p q₁)
    (h₂ : LStep Γ p q₂) : q₁ = q₂ := by
  induction h₁ generalizing q₂ with
  | alias hl hc =>
      cases h₂ with
      | alias hl' hc' =>
          have e := Loc.unique hΓ hl hl'
          cases e
          have e' := Comp.unique (hl.shape_at hΓ) hc hc' rfl
          cases e'
          rfl
      | pre _ hs => exact (hl.normal hΓ hs).elim
  | pre a hs ih =>
      cases h₂ with
      | alias hl' _ => exact (hl'.normal hΓ hs).elim
      | pre _ hs' => rw [ih hs']

theorem LSteps.trans {s : Sig} {Γ : Ctx s} {p q r : Path s} (h₁ : LSteps Γ p q)
    (h₂ : LSteps Γ q r) : LSteps Γ p r := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

theorem LSteps.single {s : Sig} {Γ : Ctx s} {p q : Path s} (h : LStep Γ p q) : LSteps Γ p q :=
  .step h (.refl q)

theorem LSteps.sel {s : Sig} {Γ : Ctx s} {p q : Path s} (a : Label) (h : LSteps Γ p q) :
    LSteps Γ (p.sel a) (q.sel a) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.pre a hs) ih

/-- Two lookups from one path are comparable. -/
theorem LSteps.confl {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {p r₁ r₂ : Path s}
    (h₁ : LSteps Γ p r₁) (h₂ : LSteps Γ p r₂) : LSteps Γ r₁ r₂ ∨ LSteps Γ r₂ r₁ := by
  induction h₁ generalizing r₂ with
  | refl => exact .inl h₂
  | step hs rest ih =>
      cases h₂ with
      | refl => exact .inr (.step hs rest)
      | step hs' rest' =>
          have e := LStep.det hΓ hs hs'
          subst e
          exact ih rest'

/-- A lookup from a location stays there. -/
theorem Loc.steps_eq {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {l r : Path s} {D : Ty s}
    (hl : Loc Γ l D) (h : LSteps Γ l r) : r = l := by
  cases h with
  | refl => rfl
  | step hs _ => exact (hl.normal hΓ hs).elim

/-- A lookup of `p.a` is a lookup of `p` under the field, or passes through an alias at the field
`a` of a location that `p` reaches. -/
theorem LSteps.sel_inv_aux {s : Sig} {Γ : Ctx s} {a : Label} {x r : Path s}
    (h : LSteps Γ x r) : ∀ p : Path s, x = p.sel a →
      (∃ r₀, r = r₀.sel a ∧ LSteps Γ p r₀) ∨
      (∃ (l : Path s) (T : Ty (s,x)) (q : Path s), LSteps Γ p l ∧ Loc Γ l (.mu T) ∧
        Comp (.trm a (.sngl q)) (T.substPath l) ∧ LSteps Γ q r) := by
  induction h with
  | refl x =>
      intro p hx
      subst hx
      exact .inl ⟨p, rfl, .refl p⟩
  | step hs rest ih =>
      intro p hx
      subst hx
      cases hs with
      | alias hl hc => exact .inr ⟨_, _, _, .refl _, hl, hc, rest⟩
      | pre _ hs' =>
          rcases ih _ rfl with ⟨r₀, hr, h₀⟩ | ⟨l, T, q, h₀, hl, hc, hq⟩
          · exact .inl ⟨r₀, hr, .step hs' h₀⟩
          · exact .inr ⟨l, T, q, .step hs' h₀, hl, hc, hq⟩

theorem LSteps.sel_inv {s : Sig} {Γ : Ctx s} {a : Label} {p r : Path s}
    (h : LSteps Γ (p.sel a) r) :
    (∃ r₀, r = r₀.sel a ∧ LSteps Γ p r₀) ∨
    (∃ (l : Path s) (T : Ty (s,x)) (q : Path s), LSteps Γ p l ∧ Loc Γ l (.mu T) ∧
      Comp (.trm a (.sngl q)) (T.substPath l) ∧ LSteps Γ q r) :=
  LSteps.sel_inv_aux h p rfl

/-! ## Joinability -/

/-- `p ⋈ q`: the two lookups meet. -/
def Joinable {s : Sig} (Γ : Ctx s) : PRel s := fun p q => ∃ r, LSteps Γ p r ∧ LSteps Γ q r

/-- Joinability is an alias relation: an equivalence and a congruence for selection. -/
theorem Joinable.admissible {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) : (Joinable Γ).Admissible where
  refl := fun p => ⟨p, .refl p, .refl p⟩
  symm := fun ⟨r, h₁, h₂⟩ => ⟨r, h₂, h₁⟩
  trans := by
    rintro p q r ⟨a, hpa, hqa⟩ ⟨b, hqb, hrb⟩
    rcases LSteps.confl hΓ hqa hqb with h | h
    · exact ⟨b, hpa.trans h, hrb⟩
    · exact ⟨a, hpa, hrb.trans h⟩
  sel := fun a ⟨r, h₁, h₂⟩ => ⟨r.sel a, h₁.sel a, h₂.sel a⟩

theorem Joinable.of_steps {s : Sig} {Γ : Ctx s} {p q : Path s} (h : LSteps Γ p q) :
    Joinable Γ p q :=
  ⟨q, h, .refl q⟩

/-! ## Reaching a location -/

/-- `p ⇓ l : D`: the lookup of `p` ends at the location `l`, declared at `D`. -/
def Reaches {s : Sig} (Γ : Ctx s) (p l : Path s) (D : Ty s) : Prop := LSteps Γ p l ∧ Loc Γ l D

theorem Reaches.unique {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {p l l' : Path s} {D D' : Ty s}
    (h : Reaches Γ p l D) (h' : Reaches Γ p l' D') : l = l' ∧ D = D' := by
  have e : l = l' := by
    rcases LSteps.confl hΓ h.1 h'.1 with hs | hs
    · exact (h.2.steps_eq hΓ hs).symm
    · exact h'.2.steps_eq hΓ hs
  subst e
  exact ⟨rfl, Loc.unique hΓ h.2 h'.2⟩

/-- Joinable paths reach the same location. -/
theorem Reaches.of_join {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {p q l : Path s} {D : Ty s}
    (hj : Joinable Γ p q) (h : Reaches Γ q l D) : Reaches Γ p l D := by
  obtain ⟨r, hpr, hqr⟩ := hj
  rcases LSteps.confl hΓ hqr h.1 with hs | hs
  · exact ⟨hpr.trans hs, h.2⟩
  · have e := h.2.steps_eq hΓ hs
    subst e
    exact ⟨hpr, h.2⟩

/-! ## Liveness -/

/-- Every location the lookup of `p` reaches is declared at `μ` of a type with a field `a`.
Vacuous when the lookup of `p` does not end at a location. -/
def FieldOK {s : Sig} (Γ : Ctx s) (p : Path s) (a : Label) : Prop :=
  ∀ (l : Path s) (D : Ty s), LSteps Γ p l → Loc Γ l D →
    ∃ (T : Ty (s,x)) (X : Ty s), D = .mu T ∧ Comp (.trm a X) (T.substPath l)

/-- A path is live when each of its field steps is `FieldOK`. -/
inductive Live {s : Sig} (Γ : Ctx s) : Path s → Prop where
  | var (y : BVar s .var) : Live Γ (.var y)
  | sel {p : Path s} {a : Label} : Live Γ p → FieldOK Γ p a → Live Γ (p.sel a)

theorem Live.sel_inv {s : Sig} {Γ : Ctx s} {p : Path s} {a : Label} (h : Live Γ (p.sel a)) :
    Live Γ p ∧ FieldOK Γ p a := by
  cases h with
  | sel h₁ h₂ => exact ⟨h₁, h₂⟩

/-- `FieldOK` moves along joinability. -/
theorem FieldOK.of_join {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {p q : Path s} {a : Label}
    (hj : Joinable Γ p q) (h : FieldOK Γ q a) : FieldOK Γ p a := by
  intro l D hpl hl
  exact h l D (Reaches.of_join hΓ ((Joinable.admissible hΓ).symm hj) ⟨hpl, hl⟩).1 hl

/-- `FieldOK` is kept by a lookup step, with no hypothesis on the context. -/
theorem FieldOK.of_step {s : Sig} {Γ : Ctx s} {p p' : Path s} {a : Label} (hs : LStep Γ p p')
    (h : FieldOK Γ p a) : FieldOK Γ p' a :=
  fun l D hl hloc => h l D (.step hs hl) hloc

/-- A path that reaches a `μ` location with a field `a` is `FieldOK` at `a`. -/
theorem Reaches.fieldOK {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {p l : Path s} {T : Ty (s,x)}
    {a : Label} {X : Ty s} (h : Reaches Γ p l (.mu T)) (hc : Comp (.trm a X) (T.substPath l)) :
    FieldOK Γ p a := by
  intro l' D' hl's hl'
  obtain ⟨e₁, e₂⟩ := Reaches.unique hΓ ⟨hl's, hl'⟩ h
  subst e₁
  subst e₂
  exact ⟨_, _, rfl, hc⟩

/-- A live path is a location or takes a lookup step. -/
theorem Live.steps {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {p : Path s} (h : Live Γ p) :
    (∃ D, Loc Γ p D) ∨ ∃ p', LStep Γ p p' := by
  induction h with
  | var y => exact .inl ⟨_, .var y⟩
  | sel _ hf ih =>
      rcases ih with ⟨D, hl⟩ | ⟨p', hs⟩
      · obtain ⟨T, X, e, hc⟩ := hf _ D (.refl _) hl
        subst e
        rcases hl.field hΓ hc with ⟨q, _, hs⟩ | ⟨_, hl'⟩
        · exact .inr ⟨q, hs⟩
        · exact .inl ⟨X, hl'⟩
      · exact .inr ⟨_, .pre _ hs⟩

/-- A path whose lookup ends at a location is live. -/
theorem Reaches.live {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) : ∀ (p : Path s) {l : Path s} {D : Ty s},
    Reaches Γ p l D → Live Γ p
  | .var y, _, _, _ => .var y
  | .sel p a, l, D, ⟨hs, hl⟩ => by
      rcases LSteps.sel_inv hs with ⟨r₀, hr, h₀⟩ | ⟨l₀, T, q, h₀, hl₀, hc, _⟩
      · subst hr
        cases hl with
        | fld hl₀ hc _ =>
            exact .sel (Reaches.live hΓ p ⟨h₀, hl₀⟩) (Reaches.fieldOK hΓ ⟨h₀, hl₀⟩ hc)
      · exact .sel (Reaches.live hΓ p ⟨h₀, hl₀⟩) (Reaches.fieldOK hΓ ⟨h₀, hl₀⟩ hc)

end PinnedPDot.Eval

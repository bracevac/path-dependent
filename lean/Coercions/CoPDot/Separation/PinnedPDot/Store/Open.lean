import Coercions.CoPDot.Separation.PinnedPDot.Store.Store

/-!
# Opening stored definitions at their locations

The reading of stored syntax is untyped; it is a relation on the store alone.

* `LitAt σ l T ds W`: at the path `l` the store has a literal with annotation `T`, stored
  definitions `ds` and self image `W`.  At a root variable `y` the self image is
  `unfold (var y)`.  A nested literal is read from the **opened** definitions of the enclosing
  literal, `ds.esubst (ESub.one W)`: its annotation and definitions have the enclosing opening
  applied under their own self binder, and its self image is the stored witness after that
  opening.  `opened_nested` is the composition law: opening the nested definitions with that
  image is the enclosing opening applied to the premise of `D-New`.
* `LamAt σ l S t oc`: a lambda at `l`.  At a root variable there is no coercion (`oc = none`).
  A lambda field is read from the opened definitions of its literal, with its stored coercion,
  both under the opening of the literal at the location reached.
* Definitions read at a label of a typed list: `DsTy.of_get` (the definition is typed at a
  component of the list's type) and `DsTy.get_of_comp` (each component of the type is the type of
  the definition read at its label).

**Lemma Open**, for a typed store `σ : Γ`, at `Joinable Γ`:

1. `LitAt.typed`: the self image has the path `l`; `l` is a context location at `μ(z. T)`; the
   self image is typed (`SelfTy`: `unfold (var y)` at the opened type for a root, the witness at
   `μ(z. T)` with tightness for a nested literal);
2. in the same theorem, the opened definitions are typed at their index location:
   `DsTy (Joinable Γ) Γ l (ds.esubst (ESub.one W)) (T.substPath l)`;
3. the inversions of the selected definition: `LitAt.path_field` (a path field gives typed target
   evidence), `LamAt.typed` (a lambda is typed exactly at its own function type; a lambda field
   has its opened stored coercion from that type to the declared type; a root lambda has none,
   `FieldCo.none`), `LitAt.typ_field`.

No nested literal is typed as a value under a new self binder: the nested definitions are typed
only opened.

The converse reading: `Loc.lit` and `Loc.lam` (every context location has its stored syntax).
`LitAt.unique`, `LamAt.unique`: the reading is a partial function.  `LitAt.weaken`,
`LamAt.weaken`, `opened_weaken`: old locations and their openings are stable under store
extension.  `opened_erase`: opening commutes with erasure.
-/

namespace PinnedPDot.Store

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store)
open CoPDotProbe (PRel Conv)
open PinnedPDot.Ann
open PinnedPDot.Eval (Shape DShape LocHead LocTy WF SubInt Comp Loc LStep LSteps Joinable decLabel)

/-! ## The reading -/

/-- `LitAt σ l T ds W`: the literal at `l`, with its self image. -/
inductive LitAt {s : Sig} (σ : AStore s) : Path s → Ty (s,x) → ADefs (s,x) → PEv s → Prop where
  /-- A root literal.  Its self opens with `unfold (var y)`. -/
  | root {y : BVar s .var} {T : Ty (s,x)} {ds : ADefs (s,x)} :
      σ.get y = .new T ds → LitAt σ (.var y) T ds (.unfold (.var y))
  /-- A nested literal, read from the opened definitions of the enclosing one. -/
  | nested {l : Path s} {T : Ty (s,x)} {ds : ADefs (s,x)} {W : PEv s} {b : Label}
      {T' : Ty (s,x)} {ds' : ADefs (s,x)} {P' : PEv s} :
      LitAt σ l T ds W → ADefs.get? (ds.esubst (ESub.one W)) b = some (.new b T' ds' P') →
      LitAt σ (l.sel b) T' ds' P'

/-- `LamAt σ l S t oc`: the lambda at `l`, with the stored coercion of a lambda field. -/
inductive LamAt {s : Sig} (σ : AStore s) : Path s → Ty s → ATm (s,x) → Option (Co s) → Prop where
  | root {y : BVar s .var} {S : Ty s} {t : ATm (s,x)} :
      σ.get y = .lam S t → LamAt σ (.var y) S t none
  | field {l : Path s} {T : Ty (s,x)} {ds : ADefs (s,x)} {W : PEv s} {b : Label} {S : Ty s}
      {t : ATm (s,x)} {c : Co s} :
      LitAt σ l T ds W → ADefs.get? (ds.esubst (ESub.one W)) b = some (.lam b S t c) →
      LamAt σ (l.sel b) S t (some c)

/-- The annotated value at a location. -/
inductive ValAt {s : Sig} (σ : AStore s) : Path s → AVal s → Prop where
  | lit {l : Path s} {T : Ty (s,x)} {ds : ADefs (s,x)} {W : PEv s} :
      LitAt σ l T ds W → ValAt σ l (.new T ds)
  | lam {l : Path s} {S : Ty s} {t : ATm (s,x)} {oc : Option (Co s)} :
      LamAt σ l S t oc → ValAt σ l (.lam S t)

/-- The composition law of nested opening.  When the stored definition at `b` is the literal
`ν(T₀) ds₀` with witness `P₀`, the nested definitions opened with their own self image are the
premise of `D-New`, `ds₀.esubst (ESub.one P₀)`, under the enclosing opening. -/
theorem opened_nested {s : Sig} (ds₀ : ADefs (s,x,x)) (P₀ : PEv (s,x)) (W : PEv s) :
    (ds₀.esubst (ESub.one W).lift).esubst (ESub.one (P₀.esubst (ESub.one W)))
      = (ds₀.esubst (ESub.one P₀)).esubst (ESub.one W) :=
  (ADefs.esubst_one_esubst ds₀ P₀ (ESub.one W)).symm

/-- Opening commutes with erasure: the erased opened definitions are the source's opening of the
erased definitions at the path of the self image. -/
theorem opened_erase {s : Sig} (ds : ADefs (s,x)) (W : PEv s) :
    (ds.esubst (ESub.one W)).erase = ds.erase.substPath W.path := by
  rw [ADefs.erase_esubst, ESub.one_paths]
  rfl

/-! ## The reading is a partial function -/

theorem LitAt.unique {s : Sig} {σ : AStore s} {l : Path s} {T₁ T₂ : Ty (s,x)}
    {ds₁ ds₂ : ADefs (s,x)} {W₁ W₂ : PEv s} (h₁ : LitAt σ l T₁ ds₁ W₁)
    (h₂ : LitAt σ l T₂ ds₂ W₂) : T₁ = T₂ ∧ ds₁ = ds₂ ∧ W₁ = W₂ := by
  induction h₁ generalizing T₂ ds₂ W₂ with
  | root hg =>
      cases h₂ with
      | root hg' =>
          rw [hg] at hg'
          cases hg'
          exact ⟨rfl, rfl, rfl⟩
  | nested _ hg ih =>
      cases h₂ with
      | nested h₀' hg' =>
          obtain ⟨rfl, rfl, rfl⟩ := ih h₀'
          rw [hg] at hg'
          cases hg'
          exact ⟨rfl, rfl, rfl⟩

theorem LamAt.unique {s : Sig} {σ : AStore s} {l : Path s} {S₁ S₂ : Ty s} {t₁ t₂ : ATm (s,x)}
    {oc₁ oc₂ : Option (Co s)} (h₁ : LamAt σ l S₁ t₁ oc₁) (h₂ : LamAt σ l S₂ t₂ oc₂) :
    S₁ = S₂ ∧ t₁ = t₂ ∧ oc₁ = oc₂ := by
  cases h₁ with
  | root hg =>
      cases h₂ with
      | root hg' =>
          rw [hg] at hg'
          cases hg'
          exact ⟨rfl, rfl, rfl⟩
  | field h₀ hg =>
      cases h₂ with
      | field h₀' hg' =>
          obtain ⟨rfl, rfl, rfl⟩ := h₀.unique h₀'
          rw [hg] at hg'
          cases hg'
          exact ⟨rfl, rfl, rfl⟩

/-! ## Definitions read at a label of a typed list -/

/-- The label of a typed definition is the label of its declaration. -/
theorem _root_.PinnedPDot.Ann.DTy.label {s : Sig} {J : PRel s} {Γ : Ctx s} {r : Path s} {d : ADef s}
    {D : Dec s} (h : DTy J Γ r d D) : ADef.label d = decLabel D := by
  rw [← ADef.erase_label]
  exact (PinnedPDot.Eval.DTy.shape h).2.symm

/-- The definition read at a label of a typed list is typed at a component of the list's type. -/
theorem _root_.PinnedPDot.Ann.DsTy.of_get {s : Sig} {J : PRel s} {Γ : Ctx s} {r : Path s}
    {ds : ADefs s} {T : Ty s} (h : DsTy J Γ r ds T) {b : Label} {d : ADef s}
    (hg : ADefs.get? ds b = some d) : ∃ D, DTy J Γ r d D ∧ Comp D T ∧ decLabel D = b := by
  match h with
  | .one (d := d₀) hd =>
      simp only [ADefs.get?] at hg
      by_cases hl : ADef.label d₀ = b
      · simp only [hl, if_true, Option.some.injEq] at hg
        subst hg
        exact ⟨_, hd, .refl, hd.label.symm.trans hl⟩
      · simp only [hl, if_false] at hg
        cases hg
  | .cons (d := d₀) hds hd _ =>
      simp only [ADefs.get?] at hg
      by_cases hl : ADef.label d₀ = b
      · simp only [hl, if_true, Option.some.injEq] at hg
        subst hg
        exact ⟨_, hd, .right .refl, hd.label.symm.trans hl⟩
      · simp only [hl, if_false] at hg
        obtain ⟨D, hD, hc, hb⟩ := hds.of_get hg
        exact ⟨D, hD, .left hc, hb⟩

/-- Each component of the type of a typed list is the type of the definition read at its
label. -/
theorem _root_.PinnedPDot.Ann.DsTy.get_of_comp {s : Sig} {J : PRel s} {Γ : Ctx s} {r : Path s}
    {ds : ADefs s} {T : Ty s} (h : DsTy J Γ r ds T) {D : Dec s} (hc : Comp D T) :
    ∃ d, ADefs.get? ds (decLabel D) = some d ∧ DTy J Γ r d D := by
  match h with
  | .one (d := d₀) hd =>
      cases hc with
      | refl =>
          refine ⟨d₀, ?_, hd⟩
          simp only [ADefs.get?, hd.label, if_true]
  | .cons (ds := ds₀) (d := d₀) hds hd hn =>
      cases hc with
      | left hc' =>
          obtain ⟨d, hg, hD⟩ := hds.get_of_comp hc'
          refine ⟨d, ?_, hD⟩
          have hne : ADef.label d₀ ≠ decLabel D := by
            intro e
            have h₁ : ds₀.erase.get (decLabel D) = none := by
              rw [← e, ← ADef.erase_label]
              exact hn
            rw [ADefs.erase_get, hg] at h₁
            cases h₁
          simp only [ADefs.get?, hne, if_false]
          exact hg
      | right hc' =>
          cases hc' with
          | refl =>
              refine ⟨d₀, ?_, hd⟩
              simp only [ADefs.get?, hd.label, if_true]

/-! ## Inversions of exact definition typing -/

theorem _root_.PinnedPDot.Ann.DTy.new_inv {s : Sig} {J : PRel s} {Γ : Ctx s} {r : Path s} {b : Label}
    {T : Ty (s,x)} {ds : ADefs (s,x)} {P : PEv s} {D : Dec s} (h : DTy J Γ r (.new b T ds P) D) :
    D = .trm b (.mu T) ∧ (Ty.mu T).tight = true ∧ PTy J Γ P (.mu T) ∧ P.path = r.sel b ∧
      DsTy J Γ (r.sel b) (ds.esubst (ESub.one P)) (T.substPath (r.sel b)) := by
  cases h with
  | new ht hP hp hds => exact ⟨rfl, ht, hP, hp, hds⟩

theorem _root_.PinnedPDot.Ann.DTy.lam_inv {s : Sig} {J : PRel s} {Γ : Ctx s} {r : Path s} {b : Label}
    {S : Ty s} {t : ATm (s,x)} {c : Co s} {D : Dec s} (h : DTy J Γ r (.lam b S t c) D) :
    ∃ (T₀ : Ty (s,x)) (U : Ty s) (V : Ty (s,x)), D = .trm b (.all U V) ∧
      VTy J Γ (.lam S t) (.all S T₀) ∧ CTy J Γ c (.all S T₀) (.all U V) := by
  cases h with
  | lam hv hc => exact ⟨_, _, _, rfl, hv, hc⟩

theorem _root_.PinnedPDot.Ann.DTy.path_inv {s : Sig} {J : PRel s} {Γ : Ctx s} {r : Path s}
    {b : Label} {q : Path s} {Q : PEv s} {D : Dec s} (h : DTy J Γ r (.path b q Q) D) :
    D = .trm b (.sngl q) ∧ ∃ U, PTy J Γ Q U ∧ Q.path = q := by
  cases h with
  | path hQ hq => exact ⟨rfl, _, hQ, hq⟩

theorem _root_.PinnedPDot.Ann.DTy.typ_inv {s : Sig} {J : PRel s} {Γ : Ctx s} {r : Path s} {A : Label}
    {U : Ty s} {D : Dec s} (h : DTy J Γ r (.typ A U) D) : D = .typ A U U := by
  cases h with
  | typ => rfl

/-- A definition declared at `μ` is a nested literal. -/
theorem _root_.PinnedPDot.Ann.DTy.mu_inv {s : Sig} {J : PRel s} {Γ : Ctx s} {r : Path s} {d : ADef s}
    {b : Label} {T : Ty (s,x)} (h : DTy J Γ r d (.trm b (.mu T))) :
    ∃ ds P, d = .new b T ds P := by
  cases h with
  | new _ _ _ _ => exact ⟨_, _, rfl⟩

/-- A definition declared at a function type is a lambda field. -/
theorem _root_.PinnedPDot.Ann.DTy.all_inv {s : Sig} {J : PRel s} {Γ : Ctx s} {r : Path s} {d : ADef s}
    {b : Label} {U : Ty s} {V : Ty (s,x)} (h : DTy J Γ r d (.trm b (.all U V))) :
    ∃ S t c, d = .lam b S t c := by
  cases h with
  | lam _ _ => exact ⟨_, _, _, rfl⟩

/-- A definition declared at a singleton is a path field, with typed evidence for its target. -/
theorem _root_.PinnedPDot.Ann.DTy.sngl_inv {s : Sig} {J : PRel s} {Γ : Ctx s} {r : Path s}
    {d : ADef s} {b : Label} {q : Path s} (h : DTy J Γ r d (.trm b (.sngl q))) :
    ∃ Q U, d = .path b q Q ∧ PTy J Γ Q U ∧ Q.path = q := by
  cases h with
  | path hQ hq => exact ⟨_, _, rfl, hQ, hq⟩

/-! ## Lemma Open -/

/-- The typing of a self image.  A root opens with `unfold (var y)`, typed at the opened
annotation.  A nested literal opens with its witness, typed at the un-opened `μ` type, which is
tight. -/
inductive SelfTy {s : Sig} (Γ : Ctx s) : Path s → Ty (s,x) → PEv s → Prop where
  | root {y : BVar s .var} {T : Ty (s,x)} :
      Γ.lookup y = .mu T →
      PTy (Joinable Γ) Γ (.unfold (.var y)) (T.substPath (.var y)) →
      SelfTy Γ (.var y) T (.unfold (.var y))
  | nested {l : Path s} {b : Label} {T : Ty (s,x)} {P : PEv s} :
      (Ty.mu T).tight = true → PTy (Joinable Γ) Γ P (.mu T) → SelfTy Γ (l.sel b) T P

/-- Lemma Open, parts 1 and 2: the self image is typed and has the location as its path, the
location is a context location at the literal's annotation, and the opened definitions are typed
at the location. -/
theorem LitAt.typed {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {l : Path s}
    {T : Ty (s,x)} {ds : ADefs (s,x)} {W : PEv s} (h : LitAt σ l T ds W) :
    W.path = l ∧ Loc Γ l (.mu T) ∧
      DsTy (Joinable Γ) Γ l (ds.esubst (ESub.one W)) (T.substPath l) ∧ SelfTy Γ l T W := by
  have hJ := Joinable.admissible hσ.wf
  induction h with
  | root hg =>
      rename_i y T ds
      have hv := hσ.get_typed y
      rw [hg] at hv
      obtain ⟨hV, hds⟩ := hv.new_inv
      have h0 : PTy (Joinable Γ) Γ (.var y) (.mu T) := hV ▸ PTy.var
      have hW : PTy (Joinable Γ) Γ (.unfold (.var y)) (T.substPath (.var y)) := PTy.unfold h0
      refine ⟨rfl, ?_, hds.open_self hJ.refl hW, .root hV hW⟩
      rw [← hV]
      exact .var y
  | nested _ hg ih =>
      obtain ⟨_, hl, hds, _⟩ := ih
      obtain ⟨D, hd, hc, _⟩ := hds.of_get hg
      obtain ⟨rfl, ht, hP, hp, hds'⟩ := hd.new_inv
      exact ⟨hp, .fld hl hc .mu, hds', .nested ht hP⟩

/-- Evidence at the `μ` type of a literal, with the location as its path. -/
theorem LitAt.evidence {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {l : Path s}
    {T : Ty (s,x)} {ds : ADefs (s,x)} {W : PEv s} (h : LitAt σ l T ds W) :
    ∃ P, PTy (Joinable Γ) Γ P (.mu T) ∧ P.path = l := by
  obtain ⟨hp, _, _, hs⟩ := h.typed hσ
  cases hs with
  | root hV _ => exact ⟨.var _, hV ▸ PTy.var, rfl⟩
  | nested _ hP => exact ⟨_, hP, hp⟩

/-- Lemma Open, part 3, path fields: the opened definition is typed evidence for the target, and
the context declares the field at the singleton of that target. -/
theorem LitAt.path_field {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {l : Path s}
    {T : Ty (s,x)} {ds : ADefs (s,x)} {W : PEv s} (h : LitAt σ l T ds W) {a : Label}
    {q : Path s} {Q : PEv s} (hg : ADefs.get? (ds.esubst (ESub.one W)) a = some (.path a q Q)) :
    Comp (.trm a (.sngl q)) (T.substPath l) ∧ ∃ U, PTy (Joinable Γ) Γ Q U ∧ Q.path = q := by
  obtain ⟨_, _, hds, _⟩ := h.typed hσ
  obtain ⟨D, hd, hc, _⟩ := hds.of_get hg
  obtain ⟨rfl, hQ⟩ := hd.path_inv
  exact ⟨hc, hQ⟩

/-- Lemma Open, part 3, type members. -/
theorem LitAt.typ_field {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {l : Path s}
    {T : Ty (s,x)} {ds : ADefs (s,x)} {W : PEv s} (h : LitAt σ l T ds W) {A : Label} {U : Ty s}
    (hg : ADefs.get? (ds.esubst (ESub.one W)) A = some (.typ A U)) :
    Comp (.typ A U U) (T.substPath l) := by
  obtain ⟨_, _, hds, _⟩ := h.typed hσ
  obtain ⟨D, hd, hc, _⟩ := hds.of_get hg
  cases hd.typ_inv
  exact hc

/-- The coercion data of a lambda: none at a root, the stored coercion from the lambda's own type
to the declared type at a field. -/
inductive FieldCo {s : Sig} (J : PRel s) (Γ : Ctx s) : Option (Co s) → Ty s → Ty s → Prop where
  | none {D : Ty s} : FieldCo J Γ none D D
  | some {c : Co s} {D₀ : Ty s} {U : Ty s} {V : Ty (s,x)} :
      CTy J Γ c D₀ (.all U V) → FieldCo J Γ (some c) D₀ (.all U V)

/-- Lemma Open, part 3, lambdas: the opened lambda is typed exactly at its own function type, the
location is declared at `D`, and the coercion data relates the two. -/
theorem LamAt.typed {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {l : Path s}
    {S : Ty s} {t : ATm (s,x)} {oc : Option (Co s)} (h : LamAt σ l S t oc) :
    ∃ (T₀ : Ty (s,x)) (D : Ty s), VTy (Joinable Γ) Γ (.lam S t) (.all S T₀) ∧ Loc Γ l D ∧
      FieldCo (Joinable Γ) Γ oc (.all S T₀) D := by
  cases h with
  | root hg =>
      rename_i y
      have hv := hσ.get_typed y
      rw [hg] at hv
      obtain ⟨T₀, hV, _⟩ := hv.lam_inv
      refine ⟨T₀, .all S T₀, hV ▸ hv, ?_, .none⟩
      rw [← hV]
      exact .var y
  | field h₀ hg =>
      obtain ⟨_, hl, hds, _⟩ := h₀.typed hσ
      obtain ⟨D, hd, hc, _⟩ := hds.of_get hg
      obtain ⟨T₀, U, V, rfl, hv, hco⟩ := hd.lam_inv
      exact ⟨T₀, .all U V, hv, .fld hl hc .all, .some hco⟩

/-- The body of the opened lambda, typed under its own domain. -/
theorem LamAt.body_typed {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {l : Path s}
    {S : Ty s} {t : ATm (s,x)} {oc : Option (Co s)} (h : LamAt σ l S t oc) :
    ∃ T₀ : Ty (s,x), TTy (Joinable Γ).lift (Γ.cons S) t T₀ := by
  obtain ⟨T₀, _, hv, _, _⟩ := h.typed hσ
  obtain ⟨T₁, e, ht⟩ := hv.lam_inv
  exact ⟨T₁, ht⟩

/-! ## Every context location has its stored syntax -/

theorem Loc.lit_aux {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {l : Path s}
    {D : Ty s} (h : Loc Γ l D) : ∀ {T : Ty (s,x)}, D = .mu T → ∃ ds W, LitAt σ l T ds W := by
  induction h with
  | var y =>
      intro T e
      have hv := hσ.get_typed y
      rw [e] at hv
      obtain ⟨ds, hg, _⟩ := hv.mu_inv
      exact ⟨ds, _, .root hg⟩
  | fld _ hc _ ih =>
      intro T e
      subst e
      obtain ⟨ds, W, hlit⟩ := ih rfl
      obtain ⟨_, _, hds, _⟩ := hlit.typed hσ
      obtain ⟨d, hg, hd⟩ := hds.get_of_comp hc
      obtain ⟨ds', P', rfl⟩ := hd.mu_inv
      exact ⟨ds', P', .nested hlit hg⟩

/-- A context location at a `μ` type has a stored literal with that annotation. -/
theorem _root_.PinnedPDot.Eval.Loc.lit {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ)
    {l : Path s} {T : Ty (s,x)} (h : Loc Γ l (.mu T)) : ∃ ds W, LitAt σ l T ds W :=
  Loc.lit_aux hσ h rfl

theorem Loc.lam_aux {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {l : Path s}
    {D : Ty s} (h : Loc Γ l D) :
    ∀ {U : Ty s} {V : Ty (s,x)}, D = .all U V → ∃ S t oc, LamAt σ l S t oc := by
  cases h with
  | var y =>
      intro U V e
      have hv := hσ.get_typed y
      rw [e] at hv
      obtain ⟨t, hg, _⟩ := hv.all_inv
      exact ⟨U, t, none, .root hg⟩
  | fld hl hc _ =>
      intro U V e
      subst e
      obtain ⟨ds, W, hlit⟩ := hl.lit hσ
      obtain ⟨_, _, hds, _⟩ := hlit.typed hσ
      obtain ⟨d, hg, hd⟩ := hds.get_of_comp hc
      obtain ⟨S, t, c, rfl⟩ := hd.all_inv
      exact ⟨S, t, some c, .field hlit hg⟩

/-- A context location at a function type has a stored lambda. -/
theorem _root_.PinnedPDot.Eval.Loc.lam {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ)
    {l : Path s} {U : Ty s} {V : Ty (s,x)} (h : Loc Γ l (.all U V)) :
    ∃ S t oc, LamAt σ l S t oc :=
  Loc.lam_aux hσ h rfl

/-- Every context location has a stored value. -/
theorem _root_.PinnedPDot.Eval.Loc.valAt {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ)
    {l : Path s} {D : Ty s} (h : Loc Γ l D) : ∃ v, ValAt σ l v := by
  have hD := h.locTy hσ.wf
  cases hD with
  | all =>
      obtain ⟨S, t, oc, hlam⟩ := h.lam hσ
      exact ⟨_, .lam hlam⟩
  | mu _ =>
      obtain ⟨ds, W, hlit⟩ := h.lit hσ
      exact ⟨_, .lit hlit⟩

/-- Every stored value read at a path is at a context location. -/
theorem ValAt.loc {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {l : Path s}
    {v : AVal s} (h : ValAt σ l v) : ∃ D, Loc Γ l D := by
  cases h with
  | lit hlit => exact ⟨_, (hlit.typed hσ).2.1⟩
  | lam hlam =>
      obtain ⟨_, D, _, hl, _⟩ := hlam.typed hσ
      exact ⟨D, hl⟩

/-! ## Stability under store extension -/

/-- The opened definitions of an old literal, after an extension, are the old opened definitions,
weakened. -/
theorem opened_weaken {s : Sig} (ds : ADefs (s,x)) (W : PEv s) :
    (ds.rename (Rename.succ (k := .var)).lift).esubst (ESub.one W.weaken)
      = (ds.esubst (ESub.one W)).rename Rename.succ :=
  (ADefs.esubst_one_rename ds W Rename.succ).symm

/-- An old literal is read at the same location of an extended store, weakened. -/
theorem LitAt.weaken {s : Sig} {σ : AStore s} (v : AVal s) {l : Path s} {T : Ty (s,x)}
    {ds : ADefs (s,x)} {W : PEv s} (h : LitAt σ l T ds W) :
    LitAt (σ.cons v) l.weaken (T.rename Rename.succ.lift) (ds.rename Rename.succ.lift)
      W.weaken := by
  induction h with
  | root hg =>
      rename_i y T ds
      refine LitAt.root (y := .there y) ?_
      rw [AStore.get_there, hg]
      rfl
  | nested _ hg ih =>
      refine LitAt.nested ih ?_
      rw [opened_weaken, ADefs.get?_rename, hg]
      rfl

/-- An old lambda is read at the same location of an extended store, weakened. -/
theorem LamAt.weaken {s : Sig} {σ : AStore s} (v : AVal s) {l : Path s} {S : Ty s}
    {t : ATm (s,x)} {oc : Option (Co s)} (h : LamAt σ l S t oc) :
    LamAt (σ.cons v) l.weaken (S.rename Rename.succ) (t.rename Rename.succ.lift)
      (oc.map (·.rename Rename.succ)) := by
  cases h with
  | root hg =>
      rename_i y
      refine LamAt.root (y := .there y) ?_
      rw [AStore.get_there, hg]
      rfl
  | field h₀ hg =>
      refine LamAt.field (h₀.weaken v) ?_
      rw [opened_weaken, ADefs.get?_rename, hg]
      rfl

/-- An old value is read at the same location of an extended store, weakened. -/
theorem ValAt.weaken {s : Sig} {σ : AStore s} (v' : AVal s) {l : Path s} {v : AVal s}
    (h : ValAt σ l v) : ValAt (σ.cons v') l.weaken (v.rename Rename.succ) := by
  cases h with
  | lit hlit => exact .lit (hlit.weaken v')
  | lam hlam => exact .lam (hlam.weaken v')

end PinnedPDot.Store

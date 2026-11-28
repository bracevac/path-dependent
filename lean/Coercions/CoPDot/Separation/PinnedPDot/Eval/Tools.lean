import Coercions.CoPDot.Separation.PinnedPDot.Eval.Safety

/-!
# Tools for the examples

General lemmas that the examples use to build and to invert facts about concrete contexts.  None
is part of the required results.

* `Steps.trans` and the congruences of `Steps`; `Steps.preservation`.
* `comps` lists the components of an intersection, so that a hypothesis `Comp D T` at a concrete
  `T` becomes a list membership.
* `Loc.var_inv`, `Loc.sel_inv`, `LStep.var_inv`: inversions at a variable and at a selection.
* `ctx R`, the context with one variable declared at `μ(z. R)`, and its root lemmas: the root is a
  location, its opened type is `R` (`root_open`, the de Bruijn identity of root opening), the
  fields of `R` give lookup steps and locations, and conversely; `wf_ctx`.
* `flat_loc`: when no field of `R` is declared at a location type, the root is the only location.
-/

namespace PinnedPDot.Eval

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv Head)
open PinnedPDot.Ann (PEv Co PTy CTy)

/-! ## Sequences of evaluator steps -/

theorem Steps.trans {s : Sig} {e₁ e₂ e₃ : St s} (h₁ : Steps e₁ e₂) (h₂ : Steps e₂ e₃) :
    Steps e₁ e₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

theorem Steps.one {s : Sig} {e e' : St s} (h : Step e e') : Steps e e' := .step h (.refl _)

/-- A congruence of `Step` is a congruence of `Steps`. -/
theorem Steps.congr {s : Sig} {f : St s → St s} (hf : ∀ {e e' : St s}, Step e e' → Step (f e) (f e'))
    {e e' : St s} (h : Steps e e') : Steps (f e) (f e') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (hf hs) ih

theorem Steps.preservation {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {e e' : St s} (hs : Steps e e') :
    ∀ {T : Ty s}, EvTy Γ e T → EvTy Γ e' T := by
  induction hs with
  | refl => exact id
  | step h _ ih => exact fun ht => ih (h.preservation hΓ ht).1

/-- The view a typed state has run to is typed. -/
theorem Steps.view {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {e : St s} {w : View s} {T : Ty s}
    (hs : Steps e (.ret w)) (ht : EvTy Γ e T) : VwTy Γ w T := by
  have h := hs.preservation hΓ ht
  cases h with
  | ret hw => exact hw

/-! ## Components as a list -/

/-- The declarations of an intersection of declarations. -/
def comps {s : Sig} : Ty s → List (Dec s)
  | .rcd D => [D]
  | .and T U => comps T ++ comps U
  | _ => []

theorem SubInt.mem_comps {s : Sig} {C T : Ty s} (h : SubInt C T) :
    ∀ {D : Dec s}, C = .rcd D → D ∈ comps T := by
  induction h with
  | refl =>
      intro D hC
      subst hC
      simp [comps]
  | left _ ih =>
      intro D hC
      simp only [comps, List.mem_append]
      exact .inl (ih hC)
  | right _ ih =>
      intro D hC
      simp only [comps, List.mem_append]
      exact .inr (ih hC)

theorem Comp.mem_comps {s : Sig} {D : Dec s} {T : Ty s} (h : Comp D T) : D ∈ comps T :=
  SubInt.mem_comps h rfl

/-! ## Inversions of the context reading -/

theorem Loc.var_inv {s : Sig} {Γ : Ctx s} {y : BVar s .var} {D : Ty s}
    (h : Loc Γ (.var y) D) : D = Γ.lookup y := by
  cases h with
  | var => rfl

theorem Loc.sel_inv {s : Sig} {Γ : Ctx s} {l : Path s} {b : Label} {D : Ty s}
    (h : Loc Γ (l.sel b) D) :
    ∃ T : Ty (s,x), Loc Γ l (.mu T) ∧ Comp (.trm b D) (T.substPath l) ∧ LocHead D := by
  cases h with
  | fld hl hc hh => exact ⟨_, hl, hc, hh⟩

/-- A variable takes no lookup step. -/
theorem LStep.var_inv {s : Sig} {Γ : Ctx s} {y : BVar s .var} {p' : Path s} :
    ¬ LStep Γ (.var y) p' := by
  intro h
  cases h

theorem LStep.sel_inv {s : Sig} {Γ : Ctx s} {p : Path s} {a : Label} {p' : Path s}
    (h : LStep Γ (p.sel a) p') :
    (∃ T : Ty (s,x), Loc Γ p (.mu T) ∧ Comp (.trm a (.sngl p')) (T.substPath p)) ∨
    (∃ p₀, p' = p₀.sel a ∧ LStep Γ p p₀) := by
  cases h with
  | alias hl hc => exact .inl ⟨_, hl, hc⟩
  | pre _ hs => exact .inr ⟨_, rfl, hs⟩

/-! ## Contexts with one variable -/

/-- The scope with one variable, the root `x`. -/
abbrev S1 : Sig := ([] : Sig),x

/-- The root variable. -/
abbrev rootP : Path S1 := .var .here

/-- `x : μ(z. R)`. -/
abbrev ctx (R : Ty S1) : Ctx S1 := Ctx.nil.cons (.mu R)

/-- The body of the root's type as the context reads it: `R` weakened under its binder. -/
abbrev up1 (R : Ty S1) : Ty (S1,x) := R.rename Rename.succ.lift

/-- The de Bruijn identity of root opening: the context's body opened at the root is `R`. -/
theorem root_open (R : Ty S1) : (up1 R).substPath rootP = R := by
  have h : (PathSubst.ofRename ((Rename.succ (s := ([] : Sig)) (k := .var)).lift (k := .var))).comp
      (PathSubst.one rootP) = PathSubst.ofRename Rename.id := by
    apply PathSubst.funext'
    intro y
    cases y <;> rfl
  show (R.rename Rename.succ.lift).subst (PathSubst.one rootP) = R
  rw [← Ty.subst_ofRename, Ty.subst_subst, h, Ty.subst_ofRename, Ty.rename_id]

theorem root_loc (R : Ty S1) : Loc (ctx R) rootP (.mu (up1 R)) := Loc.var .here

theorem root_loc_inv {R : Ty S1} {y : BVar S1 .var} {D : Ty S1} (h : Loc (ctx R) (.var y) D) :
    y = .here ∧ D = .mu (up1 R) := by
  have e := h.var_inv
  cases y with
  | here => exact ⟨rfl, e⟩
  | there y => nomatch y

theorem wf_ctx {R : Ty S1} (hR : Shape R) : WF (ctx R) := by
  intro y
  cases y with
  | here =>
      have e : (ctx R).lookup .here = .mu (R.subst (PathSubst.ofRename Rename.succ.lift)) := by
        show (Ty.mu R).rename Rename.succ = _
        simp only [Ty.rename, Ty.subst_ofRename]
      rw [e]
      exact .mu (hR.subst _)
  | there y => nomatch y

/-- A component of `R` is a component of the root's opened type. -/
theorem root_comp {R : Ty S1} {D : Dec S1} (h : Comp D R) : Comp D ((up1 R).substPath rootP) := by
  rw [root_open]
  exact h

/-- A path field of the root steps to its target. -/
theorem root_step {R : Ty S1} {a : Label} {q : Path S1} (h : Comp (.trm a (.sngl q)) R) :
    LStep (ctx R) (rootP.sel a) q :=
  .alias (root_loc R) (root_comp h)

/-- A value field of the root is a location. -/
theorem root_field_loc {R : Ty S1} {b : Label} {D : Ty S1} (h : Comp (.trm b D) R)
    (hh : LocHead D) : Loc (ctx R) (rootP.sel b) D :=
  .fld (root_loc R) (root_comp h) hh

/-- Inversion of a location at a field of the root. -/
theorem root_field_loc_inv {R : Ty S1} {y : BVar S1 .var} {b : Label} {D : Ty S1}
    (h : Loc (ctx R) ((Path.var y).sel b) D) : Comp (.trm b D) R ∧ LocHead D := by
  obtain ⟨T, hl, hc, hh⟩ := h.sel_inv
  obtain ⟨ey, eT⟩ := root_loc_inv hl
  subst ey
  cases eT
  rw [root_open] at hc
  exact ⟨hc, hh⟩

/-- Inversion of a lookup step at a field of the root. -/
theorem root_step_inv {R : Ty S1} {y : BVar S1 .var} {a : Label} {q : Path S1}
    (h : LStep (ctx R) ((Path.var y).sel a) q) : Comp (.trm a (.sngl q)) R := by
  rcases h.sel_inv with ⟨T, hl, hc⟩ | ⟨p₀, _, hs⟩
  · obtain ⟨ey, eT⟩ := root_loc_inv hl
    subst ey
    cases eT
    rw [root_open] at hc
    exact hc
  · exact (LStep.var_inv hs).elim

/-- When no field of `R` is declared at a location type, the root is the only location. -/
theorem flat_loc {R : Ty S1} (hflat : ∀ (b : Label) (D : Ty S1), Comp (.trm b D) R → ¬ LocHead D)
    {l : Path S1} {D : Ty S1} (h : Loc (ctx R) l D) : l = rootP ∧ D = .mu (up1 R) := by
  induction h with
  | var y =>
      cases y with
      | here => exact ⟨rfl, rfl⟩
      | there y => nomatch y
  | fld _ hc hh ih =>
      obtain ⟨el, eT⟩ := ih
      subst el
      cases eT
      rw [root_open] at hc
      exact (hflat _ _ hc hh).elim

end PinnedPDot.Eval

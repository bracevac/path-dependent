import Coercions.CoPDot.Separation.PinnedPDot.Store.Corollaries

/-!
# Concrete stores and staged store typing

* `AStore`, stores of annotated values, newest last; `AStore.get`, the value of a root variable,
  weakened into the whole scope as the source's `Store.get` does; `AStore.erase`, the source store,
  with `AStore.erase_get`.
* `StoreTy σ Γ`, staged: an entry is a value typed **exactly**, in the context of the store before
  it, at that context's joinability; extending the store extends the context by the value's type.
  Nothing about shapes or about targets of fields is a premise.
* The context reading of probe 3 under a renaming that respects context lookup (`RenCtx`):
  `Loc.rename`, `LStep.rename`, `LSteps.rename`, `Joinable.rename`.  Only renamings are used;
  nothing here says that joinability commutes with a path substitution.
* Store extension: `Joinable.lift_le`, the lifted joinability of the old context is included in the
  joinability of the extended one, which is clause (S2) of weakening and of allocation;
  `Joinable.lift_lift_le` is the same inclusion below one further opaque binder.
* Consequences of `StoreTy`: `StoreTy.wf` (`WF Γ` is derived), `StoreTy.get_typed` (the value of
  each root variable is typed exactly, at the variable's context type, in the whole context at its
  joinability).
* Allocation: `StoreTy.alloc` (the body of a `let` of a value after the store is extended),
  `StoreTy.alloc_new` (the definitions of a new literal opened at its root), `opened_root` (that
  opening is the one the reading of `Open` uses).
-/

namespace PinnedPDot.Store

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store)
open CoPDotProbe (PRel Conv)
open PinnedPDot.Ann
open PinnedPDot.Eval (Shape DShape LocHead LocTy WF SubInt Comp Loc LStep LSteps Joinable)

/-! ## Stores -/

/-- Stores of annotated values, newest binding last. -/
inductive AStore : Sig → Type where
  | nil : AStore []
  | cons : AStore s → AVal s → AStore (s,x)

/-- The value of a root variable, in the scope of the whole store. -/
def AStore.get : AStore s → BVar s .var → AVal s
  | .cons _ v, .here => v.rename Rename.succ
  | .cons σ _, .there y => (σ.get y).rename Rename.succ

/-- The source store. -/
def AStore.erase : AStore s → Store s
  | .nil => .nil
  | .cons σ v => .cons σ.erase v.erase

/-- Reading a root variable commutes with erasure. -/
theorem AStore.erase_get : ∀ (σ : AStore s) (y : BVar s .var), σ.erase.get y = (σ.get y).erase
  | .cons σ v, .here => by
      simp only [AStore.erase, Store.get, AStore.get, Val.weaken, AVal.erase_rename]
  | .cons σ v, .there y => by
      simp only [AStore.erase, Store.get, AStore.get, Val.weaken, AVal.erase_rename,
        AStore.erase_get σ y]

/-- The value of an old variable after an extension is its old value, weakened. -/
theorem AStore.get_there (σ : AStore s) (v : AVal s) (y : BVar s .var) :
    (σ.cons v).get (.there y) = (σ.get y).rename Rename.succ := rfl

theorem AStore.get_here (σ : AStore s) (v : AVal s) :
    (σ.cons v).get .here = v.rename Rename.succ := rfl

/-! ## Staged typing -/

/-- `σ : Γ`.  Each value is typed exactly in the context of the store before it. -/
inductive StoreTy : {s : Sig} → AStore s → Ctx s → Prop where
  | nil : StoreTy .nil .nil
  | cons {s : Sig} {σ : AStore s} {Γ : Ctx s} {v : AVal s} {V : Ty s} :
      StoreTy σ Γ → VTy (Joinable Γ) Γ v V → StoreTy (σ.cons v) (Γ.cons V)

/-! ## The context reading under a renaming -/

/-- A renaming that carries the lookup of `Γ₁` to that of `Γ₂`. -/
def RenCtx {s₁ s₂ : Sig} (ρ : Rename s₁ s₂) (Γ₁ : Ctx s₁) (Γ₂ : Ctx s₂) : Prop :=
  ∀ y : BVar s₁ .var, Γ₂.lookup (ρ.var y) = (Γ₁.lookup y).rename ρ

theorem RenCtx.succ {s : Sig} (Γ : Ctx s) (V : Ty s) : RenCtx Rename.succ Γ (Γ.cons V) :=
  fun _ => rfl

theorem _root_.PinnedPDot.Eval.SubInt.rename {s₁ s₂ : Sig} {C T : Ty s₁} (ρ : Rename s₁ s₂)
    (h : SubInt C T) : SubInt (C.rename ρ) (T.rename ρ) := by
  rw [← Ty.subst_ofRename, ← Ty.subst_ofRename]
  exact h.subst _

theorem _root_.PinnedPDot.Eval.LocHead.rename {s₁ s₂ : Sig} {D : Ty s₁} (h : LocHead D)
    (ρ : Rename s₁ s₂) : LocHead (D.rename ρ) := by
  cases h with
  | mu => simp only [Ty.rename]; exact .mu
  | all => simp only [Ty.rename]; exact .all

theorem _root_.PinnedPDot.Eval.LocTy.subst {s₁ s₂ : Sig} {D : Ty s₁} (h : LocTy D)
    (σ : PathSubst s₁ s₂) : LocTy (D.subst σ) := by
  cases h with
  | all => simp only [Ty.subst]; exact .all
  | mu hT => simp only [Ty.subst]; exact .mu (hT.subst _)

theorem _root_.PinnedPDot.Eval.LocTy.weaken {s : Sig} {D : Ty s} (h : LocTy D) :
    LocTy D.weaken := by
  show LocTy (D.rename Rename.succ)
  rw [← Ty.subst_ofRename]
  exact h.subst _

/-- A component of an opened record, renamed. -/
theorem comp_rename {s₁ s₂ : Sig} {b : Label} {D : Ty s₁} {T : Ty (s₁,x)} {l : Path s₁}
    (ρ : Rename s₁ s₂) (h : Comp (.trm b D) (T.substPath l)) :
    Comp (.trm b (D.rename ρ)) ((T.rename ρ.lift).substPath (l.rename ρ)) := by
  have h' := h.rename ρ
  rw [Ty.substPath_rename] at h'
  simp only [Ty.rename, Dec.rename] at h'
  exact h'

theorem _root_.PinnedPDot.Eval.Loc.rename {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {Γ₁ : Ctx s₁}
    {Γ₂ : Ctx s₂} (hρ : RenCtx ρ Γ₁ Γ₂) {l : Path s₁} {D : Ty s₁} (h : Loc Γ₁ l D) :
    Loc Γ₂ (l.rename ρ) (D.rename ρ) := by
  induction h with
  | var y =>
      rw [← hρ y]
      exact .var _
  | fld _ hc hh ih =>
      simp only [Ty.rename] at ih
      exact .fld ih (comp_rename ρ hc) (hh.rename ρ)

theorem _root_.PinnedPDot.Eval.LStep.rename {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {Γ₁ : Ctx s₁}
    {Γ₂ : Ctx s₂} (hρ : RenCtx ρ Γ₁ Γ₂) {p q : Path s₁} (h : LStep Γ₁ p q) :
    LStep Γ₂ (p.rename ρ) (q.rename ρ) := by
  induction h with
  | alias hl hc =>
      have hl' := hl.rename hρ
      simp only [Ty.rename] at hl'
      have hc' := comp_rename ρ hc
      simp only [Ty.rename] at hc'
      exact .alias hl' hc'
  | pre a _ ih => exact .pre a ih

theorem _root_.PinnedPDot.Eval.LSteps.rename {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {Γ₁ : Ctx s₁}
    {Γ₂ : Ctx s₂} (hρ : RenCtx ρ Γ₁ Γ₂) {p q : Path s₁} (h : LSteps Γ₁ p q) :
    LSteps Γ₂ (p.rename ρ) (q.rename ρ) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (hs.rename hρ) ih

/-- Joinable paths stay joinable under a renaming that respects context lookup. -/
theorem Joinable.rename {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {Γ₁ : Ctx s₁} {Γ₂ : Ctx s₂}
    (hρ : RenCtx ρ Γ₁ Γ₂) {p q : Path s₁} (h : Joinable Γ₁ p q) :
    Joinable Γ₂ (p.rename ρ) (q.rename ρ) := by
  obtain ⟨r, h₁, h₂⟩ := h
  exact ⟨r.rename ρ, h₁.rename hρ, h₂.rename hρ⟩

/-! ## Store extension -/

/-- An old location is a location of the extended context, at its weakened type. -/
theorem _root_.PinnedPDot.Eval.Loc.weaken {s : Sig} {Γ : Ctx s} (V : Ty s) {l : Path s} {D : Ty s}
    (h : Loc Γ l D) : Loc (Γ.cons V) l.weaken D.weaken :=
  h.rename (RenCtx.succ Γ V)

/-- An old lookup step is a lookup step of the extended context. -/
theorem _root_.PinnedPDot.Eval.LStep.weaken {s : Sig} {Γ : Ctx s} (V : Ty s) {p q : Path s}
    (h : LStep Γ p q) : LStep (Γ.cons V) p.weaken q.weaken :=
  h.rename (RenCtx.succ Γ V)

theorem _root_.PinnedPDot.Eval.LSteps.weaken {s : Sig} {Γ : Ctx s} (V : Ty s) {p q : Path s}
    (h : LSteps Γ p q) : LSteps (Γ.cons V) p.weaken q.weaken :=
  h.rename (RenCtx.succ Γ V)

/-- Old joinable paths are joinable in the extended context. -/
theorem Joinable.weaken {s : Sig} {Γ : Ctx s} (V : Ty s) {p q : Path s} (h : Joinable Γ p q) :
    Joinable (Γ.cons V) p.weaken q.weaken :=
  Joinable.rename (RenCtx.succ Γ V) h

/-- The lifted joinability of the old context is included in the joinability of the extended
context.  This is clause (S2) of weakening past a store extension, and of allocation. -/
theorem Joinable.lift_le {s : Sig} (Γ : Ctx s) (V : Ty s) :
    ∀ p q, (Joinable Γ).lift p q → Joinable (Γ.cons V) p q := by
  intro p q h
  cases h with
  | refl => exact ⟨p, .refl p, .refl p⟩
  | weaken h => exact Joinable.weaken V h

/-- The same inclusion below one further opaque binder. -/
theorem Joinable.lift_lift_le {s : Sig} (Γ : Ctx s) (V : Ty s) :
    ∀ p q, (Joinable Γ).lift.lift p q → (Joinable (Γ.cons V)).lift p q :=
  PRel.lift_mono (Joinable.lift_le Γ V)

/-! ## Consequences of store typing -/

/-- `WF` is a consequence of store typing. -/
theorem StoreTy.wf {s : Sig} {σ : AStore s} {Γ : Ctx s} (h : StoreTy σ Γ) : WF Γ := by
  induction h with
  | nil => exact fun y => nomatch y
  | cons _ hv ih =>
      intro y
      cases y with
      | here => exact (PinnedPDot.Eval.VTy.locTy hv).weaken
      | there y => exact (ih y).weaken

/-- The value of each root variable is typed exactly, at the variable's type, in the whole
context. -/
theorem StoreTy.get_typed {s : Sig} {σ : AStore s} {Γ : Ctx s} (h : StoreTy σ Γ) :
    ∀ y : BVar s .var, VTy (Joinable Γ) Γ (σ.get y) (Γ.lookup y) := by
  induction h with
  | nil => exact fun y => nomatch y
  | cons _ hv ih =>
      intro y
      cases y with
      | here => exact hv.weaken (Joinable.lift_le _ _) _
      | there y => exact (ih y).weaken (Joinable.lift_le _ _) _

/-! ## Allocation -/

/-- Allocation of a value under a coercion: the extended store is typed, and the body of the `let`
is typed over the extended context **at its joinability**, with the new variable cast by the
coercion.  Clause (S2) is `Joinable.lift_le`. -/
theorem StoreTy.alloc {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {v : AVal s}
    {V T : Ty s} {c : Co s} {u : ATm (s,x)} {U : Ty (s,x)} (hv : VTy (Joinable Γ) Γ v V)
    (hc : CTy (Joinable Γ) Γ c V T) (hu : TTy (Joinable Γ).lift (Γ.cons T) u U) :
    StoreTy (σ.cons v) (Γ.cons V) ∧
      TTy (Joinable (Γ.cons V)) (Γ.cons V) (u.esubst (ESub.narrow c)) U :=
  ⟨.cons hσ hv, hu.narrow (Joinable.lift_le Γ V) hc⟩

/-- Allocation of a literal: its definitions, opened at the new root, are typed over the extended
context at its joinability. -/
theorem StoreTy.alloc_new {s : Sig} {σ : AStore s} {Γ : Ctx s} (_ : StoreTy σ Γ) {T : Ty (s,x)}
    {ds : ADefs (s,x)} (hv : VTy (Joinable Γ) Γ (.new T ds) (.mu T)) :
    DsTy (Joinable (Γ.cons (.mu T))) (Γ.cons (.mu T)) (.var .here) (ds.esubst ESub.openRoot) T := by
  cases hv with
  | new hds => exact hds.open_root (Joinable.lift_le Γ (.mu T))

/-- The root opening is the reading's opening: the stored definitions of a new root, weakened
into the extended scope and opened with `unfold (var x)`. -/
theorem opened_root {s : Sig} (ds : ADefs (s,x)) :
    (ds.rename (Rename.succ (k := .var)).lift).esubst (ESub.one (.unfold (.var .here)))
      = ds.esubst ESub.openRoot := by
  rw [ADefs.rename_esubst]
  congr 1
  exact ESub.ext (fun y => by cases y <;> rfl)

/-! ## Inversions of exact value typing -/

theorem _root_.PinnedPDot.Ann.VTy.mu_inv {s : Sig} {J : PRel s} {Γ : Ctx s} {v : AVal s}
    {T : Ty (s,x)} (h : VTy J Γ v (.mu T)) :
    ∃ ds, v = .new T ds ∧ DsTy J.lift (Γ.consSelf T) (.var .here) ds T := by
  cases h with
  | new hds => exact ⟨_, rfl, hds⟩

theorem _root_.PinnedPDot.Ann.VTy.all_inv {s : Sig} {J : PRel s} {Γ : Ctx s} {v : AVal s} {S : Ty s}
    {T : Ty (s,x)} (h : VTy J Γ v (.all S T)) :
    ∃ t, v = .lam S t ∧ TTy J.lift (Γ.cons S) t T := by
  cases h with
  | lam ht => exact ⟨_, rfl, ht⟩

theorem _root_.PinnedPDot.Ann.VTy.new_inv {s : Sig} {J : PRel s} {Γ : Ctx s} {T : Ty (s,x)}
    {ds : ADefs (s,x)} {V : Ty s} (h : VTy J Γ (.new T ds) V) :
    V = .mu T ∧ DsTy J.lift (Γ.consSelf T) (.var .here) ds T := by
  cases h with
  | new hds => exact ⟨rfl, hds⟩

theorem _root_.PinnedPDot.Ann.VTy.lam_inv {s : Sig} {J : PRel s} {Γ : Ctx s} {S : Ty s}
    {t : ATm (s,x)} {V : Ty s} (h : VTy J Γ (.lam S t) V) :
    ∃ T, V = .all S T ∧ TTy J.lift (Γ.cons S) t T := by
  cases h with
  | lam ht => exact ⟨_, rfl, ht⟩

end PinnedPDot.Store

import CoPDotStore.Corollaries
import CoPDotStore.CtxRename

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

namespace CoPDotStore

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval (Shape DShape LocHead LocTy WF SubInt Comp Loc LStep LSteps Joinable)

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

-- GDOT-5: the sections "The context reading under a renaming" and "Store extension" of the
-- accepted file (its lines 74 to 186) are in `CtxRename.lean`, imported above.

/-! ## Consequences of store typing -/

/-- `WF` is a consequence of store typing. -/
theorem StoreTy.wf {s : Sig} {σ : AStore s} {Γ : Ctx s} (h : StoreTy σ Γ) : WF Γ := by
  induction h with
  | nil => exact fun y => nomatch y
  | cons _ hv ih =>
      intro y
      cases y with
      | here => exact (CoPDotEval.VTy.locTy hv).weaken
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

theorem _root_.CoPDotAnn.VTy.mu_inv {s : Sig} {J : PRel s} {Γ : Ctx s} {v : AVal s}
    {T : Ty (s,x)} (h : VTy J Γ v (.mu T)) :
    ∃ ds, v = .new T ds ∧ DsTy J.lift (Γ.consSelf T) (.var .here) ds T := by
  cases h with
  | new hds => exact ⟨_, rfl, hds⟩

theorem _root_.CoPDotAnn.VTy.all_inv {s : Sig} {J : PRel s} {Γ : Ctx s} {v : AVal s} {S : Ty s}
    {T : Ty (s,x)} (h : VTy J Γ v (.all S T)) :
    ∃ t, v = .lam S t ∧ TTy J.lift (Γ.cons S) t T := by
  cases h with
  | lam ht => exact ⟨_, rfl, ht⟩

theorem _root_.CoPDotAnn.VTy.new_inv {s : Sig} {J : PRel s} {Γ : Ctx s} {T : Ty (s,x)}
    {ds : ADefs (s,x)} {V : Ty s} (h : VTy J Γ (.new T ds) V) :
    V = .mu T ∧ DsTy J.lift (Γ.consSelf T) (.var .here) ds T := by
  cases h with
  | new hds => exact ⟨rfl, hds⟩

theorem _root_.CoPDotAnn.VTy.lam_inv {s : Sig} {J : PRel s} {Γ : Ctx s} {S : Ty s}
    {t : ATm (s,x)} {V : Ty s} (h : VTy J Γ (.lam S t) V) :
    ∃ T, V = .all S T ∧ TTy J.lift (Γ.cons S) t T := by
  cases h with
  | lam ht => exact ⟨_, rfl, ht⟩

end CoPDotStore

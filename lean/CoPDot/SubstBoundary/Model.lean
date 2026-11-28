import SealSource.Rules

/-!
# A model of the source types by values (GDOT-32, new)

A tool for proving that a sequent of the accepted source judgment has **no derivation**.  Nothing
here changes a rule.  The soundness theorems are in `SubstBoundary/Sound.lean`.

**A model** is a set of values with three operations: the field of a value at a label, the
members of a value at a type label (a set of values), and an application relation.  All three
are total and arbitrary: a model does not say which values are objects or functions.

**An environment** gives a value to every variable of a scope.  A path is evaluated by following
fields (`eval`).  A type denotes a set of values (`den`), by recursion on the type:

```text
⟦⊤⟧ρ = all        ⟦⊥⟧ρ = ∅        ⟦T ∧ U⟧ρ = ⟦T⟧ρ ∩ ⟦U⟧ρ
⟦p.A⟧ρ          = mem (ρ p) A
⟦{a : T}⟧ρ      = { v | fld v a ∈ ⟦T⟧ρ }
⟦{A : L..U}⟧ρ   = { v | ⟦L⟧ρ ⊆ mem v A ⊆ ⟦U⟧ρ }
⟦μ(z. T)⟧ρ      = { v | v ∈ ⟦T⟧(ρ, z ↦ v) }
⟦∀(z : S) T⟧ρ   = { f | for all a ∈ ⟦S⟧ρ and r with app f a r,  r ∈ ⟦T⟧(ρ, z ↦ a) }
⟦q.type⟧ρ       = { ρ q }
```

The members of a value are given by the model, so the denotation is defined by recursion on the
type alone; there is no step index.  A value with no application result is in every function
type.

* `eval_subst`, `eval_rename`, `eval_weaken`: evaluation of a substituted, renamed, weakened
  path.
* `den_subst`: **the denotation of a substituted type** is the denotation of the type in the
  environment that evaluates the images.  `den_rename`, `den_weaken`, `den_substPath`: its
  instances.
* `den_repl`: **singleton replacement does not change the denotation** when the two paths have
  the same value, by the hole of the replacement (`Repl.hole_spec`, vendored).
-/

namespace SubstBoundary

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Repl)
open SealSource

/-- A model: values, the field of a value, the members of a value at a type label, and an
application relation. -/
structure Model where
  V : Type
  fld : V → Label → V
  mem : V → Label → V → Prop
  app : V → V → V → Prop

/-- An environment: a value for every variable. -/
abbrev Env (M : Model) (s : Sig) : Type := BVar s .var → M.V

/-- The environment with a value for the new variable. -/
def econs {M : Model} {s : Sig} (ρ : Env M s) (v : M.V) : Env M (s,x) := fun
  | .here => v
  | .there y => ρ y

/-- The value of a path. -/
def eval {M : Model} {s : Sig} (ρ : Env M s) : Path s → M.V
  | .var y => ρ y
  | .sel p a => M.fld (eval ρ p) a

mutual
/-- **The denotation of a type**: a set of values, in an environment. -/
def den {M : Model} : {s : Sig} → Ty s → Env M s → M.V → Prop
  | _, .top, _, _ => True
  | _, .bot, _, _ => False
  | _, .rcd D, ρ, v => denD D ρ v
  | _, .and T U, ρ, v => den T ρ v ∧ den U ρ v
  | _, .sel p A, ρ, v => M.mem (eval ρ p) A v
  | _, .mu T, ρ, v => den T (econs ρ v) v
  | _, .all S T, ρ, v => ∀ a r, den S ρ a → M.app v a r → den T (econs ρ a) r
  | _, .sngl q, ρ, v => v = eval ρ q
/-- The denotation of a declaration. -/
def denD {M : Model} : {s : Sig} → Dec s → Env M s → M.V → Prop
  | _, .typ A L U, ρ, v => (∀ w, den L ρ w → M.mem v A w) ∧ (∀ w, M.mem v A w → den U ρ w)
  | _, .trm a T, ρ, v => den T ρ (M.fld v a)
end

section
variable {M : Model}

/-! ## Evaluation of paths -/

/-- The value of a substituted path. -/
theorem eval_subst {s t : Sig} (σ : PathSubst s t) (ρ : Env M t) (ρ' : Env M s)
    (h : ∀ y, eval ρ (σ.var y) = ρ' y) : ∀ p : Path s, eval ρ (p.subst σ) = eval ρ' p
  | .var y => h y
  | .sel p a => congrArg (fun v => M.fld v a) (eval_subst σ ρ ρ' h p)

/-- The value of a renamed path. -/
theorem eval_rename {s t : Sig} (r : Rename s t) (ρ : Env M t) (ρ' : Env M s)
    (h : ∀ y, ρ (r.var y) = ρ' y) : ∀ p : Path s, eval ρ (p.rename r) = eval ρ' p
  | .var y => h y
  | .sel p a => congrArg (fun v => M.fld v a) (eval_rename r ρ ρ' h p)

/-- The value of a weakened path. -/
theorem eval_weaken {s : Sig} (ρ : Env M s) (v : M.V) (p : Path s) :
    eval (econs ρ v) (p.weaken (k := .var)) = eval ρ p :=
  eval_rename Rename.succ (econs ρ v) ρ (fun _ => rfl) p

/-- The images of a lifted substitution, under a new variable. -/
theorem lift_env {s t : Sig} {σ : PathSubst s t} {ρ : Env M t} {ρ' : Env M s}
    (h : ∀ y, eval ρ (σ.var y) = ρ' y) (v : M.V) :
    ∀ y, eval (econs ρ v) (σ.lift.var y) = econs ρ' v y
  | .here => rfl
  | .there y => (eval_weaken ρ v (σ.var y)).trans (h y)

/-! ## The denotation of a substituted type -/

mutual
/-- **The denotation of a substituted type.** -/
theorem den_subst : ∀ {s t : Sig} (T : Ty s) (σ : PathSubst s t) (ρ : Env M t) (ρ' : Env M s),
    (∀ y, eval ρ (σ.var y) = ρ' y) → ∀ v, den (T.subst σ) ρ v ↔ den T ρ' v
  | _, _, .top, _, _, _, _, _ => Iff.rfl
  | _, _, .bot, _, _, _, _, _ => Iff.rfl
  | _, _, .rcd D, σ, ρ, ρ', h, v => denD_subst D σ ρ ρ' h v
  | _, _, .and T U, σ, ρ, ρ', h, v =>
      and_congr (den_subst T σ ρ ρ' h v) (den_subst U σ ρ ρ' h v)
  | _, _, .sel p A, σ, ρ, ρ', h, v => by
      show M.mem (eval ρ (p.subst σ)) A v ↔ M.mem (eval ρ' p) A v
      rw [eval_subst σ ρ ρ' h p]
  | _, _, .mu T, σ, ρ, ρ', h, v =>
      den_subst T σ.lift (econs ρ v) (econs ρ' v) (lift_env h v) v
  | _, _, .all S T, σ, ρ, ρ', h, v =>
      forall_congr' fun a => forall_congr' fun r =>
        imp_congr (den_subst S σ ρ ρ' h a)
          (imp_congr Iff.rfl (den_subst T σ.lift (econs ρ a) (econs ρ' a) (lift_env h a) r))
  | _, _, .sngl q, σ, ρ, ρ', h, v => by
      show v = eval ρ (q.subst σ) ↔ v = eval ρ' q
      rw [eval_subst σ ρ ρ' h q]
/-- The denotation of a substituted declaration. -/
theorem denD_subst : ∀ {s t : Sig} (D : Dec s) (σ : PathSubst s t) (ρ : Env M t) (ρ' : Env M s),
    (∀ y, eval ρ (σ.var y) = ρ' y) → ∀ v, denD (D.subst σ) ρ v ↔ denD D ρ' v
  | _, _, .typ _ L U, σ, ρ, ρ', h, _ =>
      and_congr (forall_congr' fun w => imp_congr (den_subst L σ ρ ρ' h w) Iff.rfl)
        (forall_congr' fun w => imp_congr Iff.rfl (den_subst U σ ρ ρ' h w))
  | _, _, .trm a T, σ, ρ, ρ', h, v => den_subst T σ ρ ρ' h (M.fld v a)
end

/-- The denotation of a renamed type. -/
theorem den_rename {s t : Sig} (T : Ty s) (r : Rename s t) (ρ : Env M t) (ρ' : Env M s)
    (h : ∀ y, ρ (r.var y) = ρ' y) (v : M.V) : den (T.rename r) ρ v ↔ den T ρ' v := by
  rw [← Ty.subst_ofRename]
  exact den_subst T (PathSubst.ofRename r) ρ ρ' h v

/-- **The denotation of a weakened type.** -/
theorem den_weaken {s : Sig} (T : Ty s) (ρ : Env M s) (a v : M.V) :
    den T.weaken (econs ρ a) v ↔ den T ρ v :=
  den_rename T Rename.succ (econs ρ a) ρ (fun _ => rfl) v

/-- **The denotation of a type opened at a path**: the new variable has the value of the
path. -/
theorem den_substPath {s : Sig} (T : Ty (s,x)) (p : Path s) (ρ : Env M s) (v : M.V) :
    den (T.substPath p) ρ v ↔ den T (econs ρ (eval ρ p)) v :=
  den_subst T (PathSubst.one p) ρ (econs ρ (eval ρ p)) (fun y => by cases y <;> rfl) v

/-- **Singleton replacement**: the two types have the same denotation when the two paths have
the same value. -/
theorem den_repl {s : Sig} {p q : Path s} {T T' : Ty s} (r : Repl p q T T') (ρ : Env M s)
    (h : eval ρ p = eval ρ q) (v : M.V) : den T ρ v ↔ den T' ρ v := by
  have e1 : den T ρ v ↔ den r.hole (econs ρ (eval ρ p)) v := by
    have := den_substPath r.hole p ρ v
    rwa [(Repl.hole_spec r).1] at this
  have e2 : den T' ρ v ↔ den r.hole (econs ρ (eval ρ q)) v := by
    have := den_substPath r.hole q ρ v
    rwa [(Repl.hole_spec r).2] at this
  rw [h] at e1
  exact e1.trans e2.symm

end

end SubstBoundary

import SealSource.Rules

/-!
# Opening a weakened recursive type at the new variable (GDOT-23, new)

Two facts about the pinned type syntax, used to state public types generically.

* `open_lift`: for a type `T` under a self, `T` weakened under that self and then opened at the
  new variable is `T`: `(T.rename succ.lift).substPath x = T`.  So a variable `x` declared at
  `μ(z. T)`, whose declared type in the context is `(μ(z. T))↑`, unfolds to `T` read at `x`, and
  `x` folds to `(μ(z. T))↑` from `T` read at `x`.
* `open_weaken`: the special case of a type of the outer scope.

Nothing here mentions a typing judgment.
-/

namespace RelBounds

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)

/-- A type under a self, weakened under the self and opened at the new variable, is itself. -/
theorem open_lift {s : Sig} (T : Ty (s,x)) :
    (T.rename (Rename.succ (k := .var)).lift).substPath (.var .here) = T := by
  have h : (PathSubst.ofRename (Rename.succ (k := .var) (s := s)).lift).comp
      (PathSubst.one (Path.var .here)) = PathSubst.ofRename Rename.id := by
    apply PathSubst.funext'
    intro y
    cases y with
    | here => rfl
    | there y' => rfl
  rw [Ty.substPath, ← Ty.subst_ofRename, Ty.subst_subst, h, Ty.subst_ofRename, Ty.rename_id]

/-- The same for a weakened type of the outer scope. -/
theorem open_weaken {s : Sig} (L : Ty s) :
    (L.weaken.rename (Rename.succ (k := .var)).lift).substPath (.var .here) = L.weaken :=
  open_lift L.weaken

end RelBounds

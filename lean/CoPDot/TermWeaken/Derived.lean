import TermWeaken.Terms

/-!
# Application of two terms in `let` form (GDOT-30, new)

One schema derived from the weakening theorem of `TermWeaken/Terms.lean`.

* `app2_type`: the type of the inner application, under the two bound variables, is the twice
  weakened result type.  From `weaken_rename` of GDOT-28 and the vendored `Ty.weaken_substPath`.
* `app2_let`: **two terms applied, in `let` form**: from `t : ∀(x : S) R↑` and `u : S`, the
  term `let f = t in let x = u↑ in f↑ x` has the type `R`.  `S` and `R` are types of the outer
  scope: the result type does not depend on the argument.  Both `t` and `u` are any terms.  Both
  binders are ordinary `let`s, with the lifted claims.  **The second operand is typed under the
  first bound variable by `weaken_tm`**; that is the use of weakening for a term that need not
  be a path.

A rule for target terms.  Not a translation of an application of the primary calculus, and not a
dependent result type for an argument that is not a path.
-/

namespace TermWeaken

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open SrcWeaken
open NestedRel (retype)

variable {s : Sig}

/-- **The type of the inner application is the twice weakened result type.** -/
theorem app2_type (R : Ty s) :
    ((R.weaken.rename (Rename.succ (k := .var)).lift).rename
      (Rename.succ (k := .var)).lift).substPath (.var .here) = R.weaken.weaken := by
  rw [weaken_rename, weaken_rename]
  exact Ty.weaken_substPath _ _

/-- **Two terms applied, in `let` form**: `let f = t in let x = u↑ in f↑ x : R`. -/
def app2_let {G : Ctx s} {Δ : SCl s} {t u : Tm s} {S R : Ty s}
    (ht : STy G Δ t (.all S R.weaken)) (hu : STy G Δ u S) :
    STy G Δ (.lett t (.lett u.weaken (.app (.var (.there .here)) (.var .here)))) R :=
  .ty_let ht
    (.ty_let (weaken_tm (.all S R.weaken) (fun _ _ => none) hu)
      (retype (app2_type R)
        (.ty_all_elim (S := S.weaken.weaken)
          (T := (R.weaken.rename (Rename.succ (k := .var)).lift).rename
            (Rename.succ (k := .var)).lift)
          (.ty_var rfl) (.ty_var rfl))))

end TermWeaken

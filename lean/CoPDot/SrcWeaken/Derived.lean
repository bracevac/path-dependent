import SrcWeaken.Rename
import NestedRel.Nested

/-!
# Premises removed by weakening (GDOT-28, new)

Three schemas derived from the weakening theorems of `SrcWeaken/Rename.lean`.  In each, a premise
that an accepted statement asked for in an extended context is obtained from a premise in the
outer context.

* `open_weaken`: the codomain of a weakened function type, opened at the weakened argument, is
  the weakened result type.
* `app_let`: **a term at a dependent function type applied to a path, in `let` form**:
  from `t : ∀(x : S) T` and `q : S`, the term `let f = t in f q↑` has the type `T[q]`.  The
  receiver is any term; the argument is a path.  The argument is typed in the continuation by
  `weaken_path`.  Not a statement about an application of two arbitrary terms.
* `lit_premise`, `lit_pub_outer`: the premise of the accepted `RelBounds.lit_pub`, in the
  allocation context with the claims of the family's tree, from a comparison `L <: R` **in the
  outer context**; and the packaging with that premise.
* `wrap_premise`, `wrap_pub_outer`: the same for the accepted `NestedRel.wrap_pub`.

The definitions, trees and tree proofs of the two accepted constructions are reused unchanged.
The corollaries strengthen sufficient premises.  They do not say that every comparison in the
allocation context comes from the outer one.
-/

namespace SrcWeaken

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open NestedRel (retype NTy wtree wrap PubN wrap_pub)
open RelBounds (Shape Eof treeOf litOf PubL lit_pub)

variable {s : Sig}

/-! ## Application in `let` form -/

/-- **The opened codomain is the weakened result type.** -/
theorem open_weaken (T : Ty (s,x)) (q : Path s) :
    (T.rename (Rename.succ (k := .var)).lift).substPath q.weaken = (T.substPath q).weaken :=
  (open_rename T q Rename.succ).symm

/-- **A term at a dependent function type applied to a path**: `let f = t in f q↑ : T[q]`. -/
def app_let {G : Ctx s} {Δ : SCl s} {t : Tm s} {q : Path s} {S : Ty s} {T : Ty (s,x)}
    (ht : STy G Δ t (.all S T)) (hq : STy G Δ (.path q) S) :
    STy G Δ (.lett t (.app (.var .here) q.weaken)) (T.substPath q) :=
  .ty_let ht
    (retype (open_weaken T q)
      (.ty_all_elim (S := S.weaken) (T := T.rename (Rename.succ (k := .var)).lift)
        (.ty_var rfl) (weaken_path (.all S T) (fun _ _ => none) hq)))

/-! ## Relative-seal packaging from an outer comparison -/

/-- The premise of `lit_pub`, from `L <: R` in the outer context. -/
def lit_premise (f : Shape) (R L : Ty s) (G : Ctx s) (Δ : SCl s) (hLR : SSub G Δ L R) :
    SSub (G.cons (.mu (Eof f R))) (Δ.cons (claims (treeOf f R).flat)) L.weaken R.weaken :=
  weaken_sub _ _ hLR

/-- **The literal of the family at `PubL L`, from `L <: R` in the outer context.** -/
def lit_pub_outer (f : Shape) (R L : Ty s) (G : Ctx s) (Δ : SCl s) (hLR : SSub G Δ L R) :
    STy G Δ (litOf f R) (PubL L) :=
  lit_pub f R L G Δ (lit_premise f R L G Δ hLR)

/-- The premise of `wrap_pub`, from `L <: R` in the outer context. -/
def wrap_premise (f : Shape) (R L : Ty s) (G : Ctx s) (Δ : SCl s) (hLR : SSub G Δ L R) :
    SSub (G.cons (.mu (NTy f R))) (Δ.cons (claims (wtree f R).flat)) L.weaken R.weaken :=
  weaken_sub _ _ hLR

/-- **The nested construction at `PubN L`, from `L <: R` in the outer context.** -/
def wrap_pub_outer (f : Shape) (R L : Ty s) (G : Ctx s) (Δ : SCl s) (hLR : SSub G Δ L R) :
    STy G Δ (wrap f R) (PubN L) :=
  wrap_pub f R L G Δ (wrap_premise f R L G Δ hLR)

end SrcWeaken

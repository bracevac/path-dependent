import SubstBoundary.Negative

/-!
# The reverse instance: contrasts (GDOT-32, new)

Three facts beside the result of `SubstBoundary/Negative.lean`.  None is used by it.

* `rev_lit_pdot`: **the same literal at a path typed in pDOT has a derivation.**  At
  `x := y.a`, for `y : {a : {B : ⊤..⊤}}`, by the complete substitution theorem of GDOT-31.  So
  the failure at `o` is at a replacement typed only by a claim.
* `rev_child_fits`, `rev_root_fits`: **the interface tree of the accepted reconstruction fits
  the reverse literal too**: the child at `g` declaring `C : ⊤..⊤`.  So the trees that
  `tree_satCl` quantifies over are not only the empty ones.  `rev_tree_claim`: its claim
  `z.g.C : ⊤..⊤`.  It bounds `z.g.C`; `rev_comparison_refuted` applies to its environment
  (`rev_tree_no_comparison`).
* `forward_true`: in the first model the comparison of the accepted reconstruction,
  `w.C <: z.g.C` at the fresh self, holds.  The model separates one direction only.
-/

namespace SubstBoundary

open Paths.FCdot (Sig BVar Kind Label Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy)
open SealSource
open SrcSubst (Fa)
open SelfAlloc (lg lB Δc)
open TermSubst (lC TB x4 o4 zg ya4 ya_pdot subst_tm_pdot candChild candRoot)
open TermSubst.Candidate (Go)
open ResultInterface.Source (single)

variable {s : Sig}

/-- **The literal at `x := y.a`, a path typed in pDOT**: by the complete theorem. -/
def rev_lit_pdot (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons (Fa TB)) Δ (.val (.new (TrrAt ya4) (drrAt ya4))) (.mu (TrrAt ya4)) :=
  subst_tm_pdot (ya_pdot G) (rev_lit (G.cons (Fa TB)) Δ.lift)

/-- The child tree `C : ⊤..⊤` fits the stored literal of the reverse instance. -/
def rev_child_fits :
    TreeTy (([] : Sig),x).length (Go.consSelf Tr)
      ((Δc (s := ([] : Sig))).cons (claims (candRoot (s := (([] : Sig),x))).flat))
      Wr dnr candChild :=
  .node (fun e he => by cases List.mem_singleton.mp he; rfl)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
    (single (.inj rfl)) (single .top) .nil

/-- **The tree of the accepted reconstruction fits the reverse literal.** -/
def rev_root_fits : TreeTy (([] : Sig),x).length Go Δc Tr dsr candRoot :=
  .node (fun _ h => nomatch h)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (.cons .nil rfl rev_child_fits)

/-- Its claim: `z.g.C : ⊤..⊤`. -/
theorem rev_tree_claim :
    ((Δc (s := ([] : Sig))).cons (claims (candRoot (s := (([] : Sig),x))).flat))
      ((Path.var .here).sel lg) lC = some (.top, .top) := rfl

/-- With that tree the comparison `z.g.C <: w.C` has no derivation under the fresh self. -/
theorem rev_tree_no_comparison :
    ¬ Nonempty (SSub ((Go.consSelf Tr).consSelf Wr)
        ((Δc (s := ([] : Sig))).cons (claims (candRoot (s := (([] : Sig),x))).flat)).lift
        (.sel ((Path.var (.there .here)).sel lg) lC) (.sel (.var .here) lC)) :=
  rev_comparison_refuted (tree_satCl rev_root_fits)

/-- In the first model the forward comparison holds at the fresh self: `w.C` has no element. -/
theorem forward_true (v : Vl) (h : den (M := M1) (.sel (.var .here) lC) ρ3 v) :
    den (M := M1) (.sel ((Path.var (.there .here)).sel lg) lC) ρ3 v := (h rfl).elim

end SubstBoundary

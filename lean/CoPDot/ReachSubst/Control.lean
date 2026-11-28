import ReachSubst.Reached

/-!
# The alternative derivation at a public type (GDOT-33, new)

A control beside the result of `ReachSubst/Reached.lean`.  The initializer `vO` also has **the
ordinary type `{B : ⊤..⊤}`**, by the accepted rule for a literal at a public type.  An ordinary
`let` at that type gives its continuation the context `o : {B : ⊤..⊤}` and no claim at `o`.
There `o` has its type by the variable rule, in pDOT too, and the opened rule for the stored
literal applies.

```text
Q = let o = vO in e_rev(o)
```

* `vO_public`: **`vO : {B : ⊤..⊤}`**, by `ty_new_pub` with the tree `I_O`: the allocation
  variable has that type by the claim of the tree.
* `Q_typed`: **the closed term `Q` has a source derivation at `⊤`**: the ordinary `let` at the
  public type; the continuation is the accepted source derivation `rev_lit` in the context
  `o : {B : ⊤..⊤}`, with no claim at `o`; the last subsumption removes `o` from the type.
  `Q_body`: the continuation of `Q` is the reverse literal at `o`, the term that
  `star_not_typed` is about, in another context.
* `P_typed_pub`: **the program `P` has a second derivation**, with the same public-type choice at
  its outer `let`.  `Gp`, `Δp`: the context and the claims of the call in that derivation:
  `o : {B : ⊤..⊤}, h : …`, no claim.
* `reduct_typed_pub`: **in that context the exact reduct is typed**, at the precise dependent
  result type, by the complete substitution theorem of GDOT-31: `o` is typed in pDOT.

**What the control shows, and what it does not.**  The closed term `Q` and the program `P` have
derivations whose contexts type the substituted body.  That does not give the substituted body
a typing in the context `G*, h; Δ*↑` of the first derivation of `P`: `reached_not_typed` stands.
Conversely, `reached_not_typed` does not say that `Q` is untyped or that the reached
configuration has no typing: it is about one context and one claim environment.
-/

namespace ReachSubst

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy)
open SealSource
open TermSubst (TB x4 o4 subst_tm_pdot)
open SubstBoundary (TrrAt drrAt rev_lit)

/-- **`vO` at the ordinary type `{B : ⊤..⊤}`**, by the rule for a literal at a public type. -/
def vO_public : STy Ctx.nil SCl.empty (.val (vO (t := ([] : Sig)))) TB :=
  .ty_new_pub IO (vO_defs _ _) vO_tree o_TB

/-- `Q = let o = vO in e_rev(o)`. -/
abbrev Q : Tm ([] : Sig) :=
  .lett (.val vO) (.val (.new (TrrAt (o4 (t := ([] : Sig)))) (drrAt o4)))

/-- The continuation of `Q` is the generic reverse literal at the bound variable. -/
theorem Q_body :
    (Tm.val (.new (TrrAt (o4 (t := ([] : Sig)))) (drrAt o4)))
      = .val (.new (TrrAt (x4 (t := ([] : Sig)))) (drrAt x4)) := rfl

/-- **`Q` has a source derivation at `⊤`**, with the public type `{B : ⊤..⊤}` for `vO` and the
ordinary `let`: the continuation has `o : {B : ⊤..⊤}` and no claim at `o`. -/
def Q_typed : STy Ctx.nil SCl.empty Q .top :=
  .ty_let (U := .top) vO_public (.ty_sub (rev_lit Ctx.nil SCl.empty.lift) .subtyp_top)

/-- The context of the call in the derivation at the public type: `o : {B : ⊤..⊤}, h : …`. -/
abbrev Gp : Ctx ((([] : Sig),x),x) := (Ctx.nil.cons TB).cons Th

/-- Its claim environment: no claim. -/
abbrev Δp : SCl ((([] : Sig),x),x) := SCl.empty.lift.lift

/-- The call in that context: the argument by the variable rule. -/
def call_typed_pub : STy Gp Δp callTm (.mu (TrrAt o5)) :=
  .ty_all_elim (S := TB) (T := .mu (TrrAt x4)) (.ty_var rfl) (.ty_var rfl)

/-- **The program `P` has a second source derivation**, with the public type at its outer
`let`. -/
def P_typed_pub : STy Ctx.nil SCl.empty P .top :=
  .ty_let (U := .top) vO_public
    (.ty_let (U := .top) (.ty_all_intro (rev_lit (Ctx.nil.cons TB) SCl.empty.lift.lift))
      (.ty_sub call_typed_pub .subtyp_top))

/-- **In the context of the call of that derivation the exact reduct is typed**, at the precise
dependent result type: `o` is typed in pDOT, and the complete substitution theorem applies. -/
def reduct_typed_pub : STy Gp Δp reduct (.mu (TrrAt o5)) :=
  subst_tm_pdot (V := TB) (.ty_var rfl) (rev_lit Gp Δp.lift)

end ReachSubst

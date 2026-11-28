import OpenedAlloc.Elab

/-!
# The closed caller, in the outer judgment (GDOT-39, new)

The program of GDOT-33 (`ReachSubst/Closed.lean`, accepted, unchanged):

```text
P = let o = ν(o : {B : o.B..o.B}) { B = o.B } in
    let h = λ(x : {B : ⊤..⊤}). e_rev(x) in
    h o
```

* `vO_gdefs`: the definitions of the outer literal, in the outer judgment, under its self with
  the claims of the tree `IO`.
* `lam_G`: the function `λ(x : {B : ⊤..⊤}). e_rev(x)` at its dependent type, in `Gs; Δs`: the
  context `o : O` and **the claim `o.B : ⊤..⊤`, which the allocation rule has put there**.  Its
  body is the inclusion into the fragment, and then into the outer judgment, of the accepted
  derivation `rev_lit` of `e_rev(x)`; the stored literal is typed by the opened rule.
* `call_G`: the call `h o` in `Gh; Δh`, the inclusion of `OpenedSubst.call_F`: the argument is
  typed by the claim.
* `P_G`: **the exact `P`, typed at `⊤` from the empty context and no claim**: the allocation
  rule at the outer `let`, with the tree `IO` and the accepted tree derivation `vO_tree`; `o` is
  bound at its precise recursive type `O`; then the ordinary `let` of the function; then the
  call.  The public-interface derivation of GDOT-33 is not used.

**The general results, applied to `P_G`.**

* `P_G_adm`, `P_G_lift`, `P_G_safety`: closed admissibility; one admissible annotation fixed
  before all executions, from which every source execution of `P` is lifted; safety of every
  configuration that `P` reaches.
* `P_G_reached`: **the lifting at the accepted source trace** (`ReachSubst.trace`): from the
  annotation of `P_G`, a machine run to a state that satisfies the invariant and erases exactly
  to the configuration `⟨γ2, reduct⟩`, after the two allocations and the application.  The
  initial annotation is the one that `galloc_adm P_G` gives.  The hand-written `aP` of GDOT-34
  is not used.

**In the context of the call.**

* `red_G`: the reduct in the outer judgment at its precise type, the inclusion of
  `OpenedSubst.red_by_subst`: its typing comes from the substitution theorem of the fragment.
* `call_reduct_G`: the call and the reduct, typed in the outer judgment at one type in
  `Gh; Δh`; the reduct has no typing in the accepted source judgment there.
* `P_G_and_reduct`: the conjunction: `P` is typed in the outer judgment from nothing; it
  reduces to the reduct; the reduct is typed in the outer judgment in the context and claims of
  the call; and not in the accepted source judgment.

This is one program and one call.  It is not a preservation theorem for configurations of the
outer judgment: the typing of the function body and the context of the call are the displayed
ones, and no typing of stores is defined.
-/

namespace OpenedAlloc

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Conf Reds NormForm PathSafe Store)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval (SealTab MemSeal)
open CoPDotMach
open SealStore
open TermSubst (TB x4)
open SubstBoundary (TrrAt drrAt rev_lit)
open SealSource
open ReachSubst
open OpenedFragment
open OpenedRec
open OpenedSubst

/-! ## The derivation of the closed caller -/

/-- The definitions of the outer literal, under its self, with the claims of its tree. -/
def vO_gdefs (G : Ctx s) (Δ : SCl (s,x)) : GDefs (G.consSelf OBody) Δ (.var .here) dO OBody :=
  .ty_defs_one .ty_def_typ

/-- **The function, at its dependent type**, in the context `o : O` with the claim
`o.B : ⊤..⊤`.  Its body is typed in the fragment; the stored literal by the opened rule. -/
def lam_G : GTy Gs Δs (.val lamV) Th :=
  .ty_all_intro (ginc (incl (rev_lit Gs Δs.lift) trivial))

/-- **The call**, in its context, at the precise dependent result type: the argument is typed by
the claim. -/
def call_G : GTy Gh Δh callTm (.mu (TrrAt o5)) := ginc call_F

/-- **The closed caller, in the outer judgment, from the empty context and no claim.**  The
allocation rule at the outer `let`, with the tree `IO`: the claim `o.B : ⊤..⊤` is generated
there. -/
def P_G : GTy Ctx.nil SCl.empty P .top :=
  .ty_let_tree IO (vO_gdefs _ _) vO_tree
    (.ty_let (U := .top) lam_G (.ty_sub call_G .subtyp_top))

/-! ## The general results, at the closed caller -/

/-- **An admissible annotation of `P`**, from the derivation in the outer judgment. -/
theorem P_G_adm : ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = P :=
  galloc_adm P_G

/-- **Execution lifting for `P`**: one admissible annotation, fixed before the executions. -/
theorem P_G_lift :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = P ∧
      ∀ {c : Conf}, Reds ⟨[], .nil, P⟩ c →
        ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
          MSteps (Cfg.init a) st ρ ∧ Ok st (Ty.top.rename ρ) ∧ st.erase = c :=
  galloc_lift P_G

/-- **Safety for `P`**, from the derivation in the outer judgment. -/
theorem P_G_safety {c : Conf} (hc : Reds ⟨[], .nil, P⟩ c) :
    (NormForm c.tm ∨ ∃ c', PDot.Source.Step c c') ∧
      (∀ p, c.tm = .path p → PathSafe c.store p) :=
  galloc_safety P_G hc

/-- **The lifting at the accepted source trace**: from the annotation of `P_G`, a machine run to
a state that satisfies the invariant and erases exactly to the configuration of the reduct,
after two allocations and the application. -/
theorem P_G_reached :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = P ∧
      ∃ (st : Cfg ((([] : Sig),x),x)) (ρ : Rename [] ((([] : Sig),x),x)),
        MSteps (Cfg.init a) st ρ ∧ Ok st (Ty.top.rename ρ) ∧
          st.erase = ⟨((([] : Sig),x),x), γ2, reduct⟩ :=
  galloc_lift_known P_G trace

/-! ## In the context of the call -/

/-- **The reduct, in the outer judgment, at its precise recursive type**: the inclusion of the
typing that the substitution theorem of the fragment gives. -/
def red_G : GTy Gh Δh reduct (.mu (TrrAt o5)) := ginc red_by_subst

/-- **The call and its reduct, in the outer judgment**, at one type, in the context and claims
of the call; the reduct has no typing in the accepted source judgment there. -/
theorem call_reduct_G :
    Nonempty (GTy Gh Δh callTm (.mu (TrrAt o5))) ∧
      Nonempty (GTy Gh Δh reduct (.mu (TrrAt o5))) ∧
      ∀ T : Ty ((([] : Sig),x),x), ¬ Nonempty (STy Gh Δh reduct T) :=
  ⟨⟨call_G⟩, ⟨red_G⟩, reached_not_typed⟩

/-- **The closed caller and its reduct, in one judgment.**  `P` is typed in the outer judgment
from the empty context and no claim; it reduces to the reduct; the reduct is typed in the outer
judgment in the context and claims of the call; it is not typed in the accepted source judgment
there. -/
theorem P_G_and_reduct :
    Nonempty (GTy Ctx.nil SCl.empty P .top) ∧
      Reds ⟨([] : Sig), Store.nil, P⟩ ⟨((([] : Sig),x),x), γ2, reduct⟩ ∧
      Nonempty (GTy Gh Δh reduct (.mu (TrrAt o5))) ∧
      ∀ T : Ty ((([] : Sig),x),x), ¬ Nonempty (STy Gh Δh reduct T) :=
  ⟨⟨P_G⟩, trace, ⟨red_G⟩, reached_not_typed⟩

end OpenedAlloc

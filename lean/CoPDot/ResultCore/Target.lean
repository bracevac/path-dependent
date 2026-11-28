import NestedStore.Exact

/-!
# The exact returned-candidate program of GDOT-18, for reference (generated)

The declarations below are **extracted verbatim** by a script from the accepted
`probes/nested-seal-values/`:

* `NestedValues/NoEvidence.lean` (sha256 8e1d88f71fcf41b22d73d0c7bba25a0b1dccf6b864f464080fa7a15f6ab68c92):
  S0, S1, S2, o, on, onm;
* `NestedValues/Interface.lean` (sha256 35d40abd49852eafe0cad100c243870b09b4f07bff68288f7f9ebf611f98e68a):
  candVal, cand, g1, ret_prog.

Only the namespace and the `open` lines are supplied.  `ret_prog` is the program

```text
let g = λ(u : ⊤). ν(z : {n : μ(w. C(w))}) { n = ν(w : C(w)) { A = w.A; m = λ(v : w.A). v } }
in let o = g(g) in o.n.m(o.n)
C(w) = {A : w.A..w.A} ∧ {m : ∀(v : w.A) w.A}
```

with the literal annotations of the accepted nested program.  In the accepted project it has no
admissible annotation (`ret_not_admissible`) and no source derivation (`ret_not_typed`); those
theorems are about the calculus before GDOT-20 and are not copied.
-/

namespace NestedValues.Interface

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealStore.Examples (LA)
open SealMachine.Traces (lm)
open NestedBoundary (ln C1 innerDefs To outerDefs)

abbrev S0 : Sig := []

abbrev S1 : Sig := S0,x

abbrev S2 : Sig := S1,x

abbrev o : Path S2 := .var .here

abbrev on : Path S2 := o.sel ln

abbrev onm : Path S2 := on.sel lm

/-- The candidate literal, in any scope. -/
abbrev candVal {s : Sig} : Val s := .new To outerDefs

abbrev cand {s : Sig} : Tm s := .val candVal

abbrev g1 : Path S1 := .var .here

/-- `let g = λ(u : ⊤). cand in let o = g(g) in o.n.m(o.n)`. -/
abbrev ret_prog : Tm [] := .lett (.val (.lam .top cand)) (.lett (.app g1 g1) (.app onm on))

end NestedValues.Interface

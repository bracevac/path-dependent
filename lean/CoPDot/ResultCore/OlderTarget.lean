import NestedStore.Candidate

/-!
# The pilot's programs that return an older object, for reference (generated)

The declarations below are **extracted verbatim** by a script from
`ResultInterface/Source.lean` of the accepted `probes/result-interface-pilot/`
(sha256 496a2f4c40cd237e44f9233bd662cf2af1a1cf85b72b6f497b7fd7c2f247cfba):
S0, S1, S2, S3, innerDefs, outerDefs, cand, on, onm, p0, pm, g2, older_prog, older_nested_prog, g3, alias_prog.
Only the namespace and the `open` lines are supplied.  The three programs are

```text
older_prog         let y = cand in let g = λ(u : ⊤). y   in let o = g(g) in o.n.m(o.n)
older_nested_prog  let y = cand in let g = λ(u : ⊤). y.n in let p = g(g) in p.m(p)
alias_prog         let y = cand in let a = y.n in let g = λ(u : ⊤). a in let p = g(g) in p.m(p)
```

with `cand` the candidate literal.  The pilot gave source derivations of them in the accepted
source judgment; those derivations are not copied.  `ResultCore/Older.lean` gives annotations and
connected machine runs.
-/

namespace ResultInterface.Source

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open LocSeals.Witness (LA lm ln C1 To)

abbrev S0 : Sig := []

abbrev S1 : Sig := S0,x

abbrev S2 : Sig := S1,x

abbrev S3 : Sig := S2,x

abbrev innerDefs {s : Sig} : Defs ((s,x),x) :=
  .cons (.cons .nil (.typ LA (.sel (.var .here) LA)))
    (.trm lm (.defv (.lam (.sel (.var .here) LA) (.path (.var .here)))))

abbrev outerDefs {s : Sig} : Defs (s,x) := .cons .nil (.trm ln (.defv (.new C1 innerDefs)))

/-- The candidate literal, with its precise annotations. -/
abbrev cand {s : Sig} : Tm s := .val (.new To outerDefs)

abbrev on {s : Sig} : Path (s,x) := (Path.var .here).sel ln

abbrev onm {s : Sig} : Path (s,x) := on.sel lm

abbrev p0 {s : Sig} : Path (s,x) := .var .here

abbrev pm {s : Sig} : Path (s,x) := (p0 (s := s)).sel lm

abbrev g2 : Path S2 := .var .here

/-- `let y = cand in let g = λ(u : ⊤). y in let o = g(g) in o.n.m(o.n)`. -/
abbrev older_prog : Tm [] :=
  .lett cand (.lett (.val (.lam .top (.path (.var (.there .here)))))
    (.lett (.app g2 g2) (.app onm on)))

/-- `let y = cand in let g = λ(u : ⊤). y.n in let p = g(g) in p.m(p)`. -/
abbrev older_nested_prog : Tm [] :=
  .lett cand (.lett (.val (.lam .top (.path ((Path.var (.there .here)).sel ln))))
    (.lett (.app g2 g2) (.app pm p0)))

abbrev g3 : Path S3 := .var .here

/-- `let y = cand in let a = y.n in let g = λ(u : ⊤). a in let p = g(g) in p.m(p)`. -/
abbrev alias_prog : Tm [] :=
  .lett cand (.lett (.path ((Path.var .here).sel ln))
    (.lett (.val (.lam .top (.path (.var (.there .here)))))
      (.lett (.app g3 g3) (.app pm p0))))

end ResultInterface.Source

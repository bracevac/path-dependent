# Coercions

Lean 4 formalizations of DOT, pDOT, and coercive calculi, organized into five thematic subtrees:

| Directory | Focus | Accompanying report |
| --- | --- | --- |
| [`FC/`](FC/README.md) | Type-preserving compilation of WadlerFest DOT (`DotMNF` → `FCdot`), OOPSLA'16 DOT (`Oopsla16` → `FCdotR`), `Paths`, full `PDot`, and `Nominal` classes/traits into explicit-evidence FC targets with decidable checkers, plus earlier standalone targets in [`FC/Archive/`](FC/Archive/README.md) | [`papers/fcdot/`](../../papers/fcdot/) & [`papers/presentation/`](../../papers/presentation/README.md) |
| [`Captures/`](Captures/README.md) | Scala 3 capture checking (`Base`), scopes/levels/fresh capabilities (`CC`), and Capless(K) capability classifiers (`Classifiers`) built on the FCdot line | [`papers/fcdot-captures/`](../../papers/fcdot-captures/) |
| [`Direct/`](Direct/README.md) | Direct constructive type soundness via pure coercion evaluation into views — `CoDot`, `CoDotFix`, and `CoPDotFix` (full pDOT + guarded cycles + native unions) without an FC target or proxy store | [`papers/codot-fix/`](../../papers/codot-fix/) |
| [`Selective/`](Selective/README.md) | Nontransitive primitive subtyping with transitivity-only coercions (`step` and `;`) for System F-sub and DOT-MNF | — |
| [`Scala/`](Scala/README.md) | Shared kernel Scala 3 syntax reader/printer (`Syntax`) and build-time corpus checks (`Corpus`) backing the `FC/` frontends against `scalac 3.8.4` | [`scala/README.md`](../../scala/README.md) |

## Building

From the repository root:

```sh
lake build
```

builds every default metatheory library (`DotMNF`, `FCdot`, `DotToFCdot`, `Runtime`, `Oopsla16`, `FCdotR`, `Paths`, `PDot`, `Nominal`, `Captures`, `CapturesCC`, `Classifiers`, `CoDot`, `CoDotFix`, `CoPDotFix`, `Selective`, `FCsub`, `ManySortedFC`). Surface frontends (`Frontend`, `PDotFrontend`, `NominalFrontend`, etc.) and `Scala/` corpus targets are built on demand so the metatheory does not wait on them.

Each subtree's README lists its modules, headline theorems, and build/audit commands.

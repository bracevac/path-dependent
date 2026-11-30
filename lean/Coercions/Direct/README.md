# Direct coercion evaluation (`Direct/`)

Direct, constructive type soundness for DOT and full pDOT — **without** compiling to a separate FC target and **without** runtime proxy objects.

**Core idea:** instead of interleaving coercions with terms during reduction, the calculus keeps ordinary DOT/pDOT types, attaches explicit coercions to references and paths, and evaluates coercions **purely** into canonical *views* of stored values. Separating coercion evaluation from term reduction makes substitution, narrowing, canonical forms, and erasure lifting clean and elementary — even with guarded cyclic subtyping and native union types.

The three developments build on each other:

1. **[`CoDot/`](CoDot/README.md)** — **WadlerFest DOT-MNF.** Proves direct safety for coerced DOT-MNF, elaboration from unannotated `DotMNF`, administrative-step termination, and safety for all WadlerFest presentations (`CoDot.source_safety`).
2. **[`CoDotFix/`](CoDotFix/README.md)** — **Guarded cyclic subtyping + constructive termination.** Adds productive recursive coercions (`fix`) and lazy lower-bound sealing (`boxDown`) to support both guarded and unguarded cyclic abstract type members (`BoolModule`, `Figure2`, `Option`, `List`), with unconditional constructive termination (zero `Classical.choice`) and a proved-sound computable runner.
3. **[`CoPDotFix/`](CoPDotFix/README.md)** — **Full pDOT + cycles + native union types.** Scales `CoDotFix` to all 33 rules of pDOT (multi-step paths, nested literals, singleton aliases, `PathSafe`) plus guarded cycles, native union types with distributivity (`distL`), non-dependent unfolding (`unfoldFree`), and kernel-checked execution traces.

**Write-ups:** [`papers/codot-report/`](../../../papers/codot-report/) (coercion-first technical report covering `CoDot`, `CoDotFix`, and `CoPDotFix`) and [`papers/codot-fix/`](../../../papers/codot-fix/) (original `acmart` paper draft).

**Build:** `lake build CoDot CoDotFix CoPDotFix`

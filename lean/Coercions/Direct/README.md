# Direct coercion evaluation (`Direct/`)

Direct constructive type soundness for DOT and full pDOT without translating to a separate FC target or allocating runtime proxy objects.

Instead of interleaving coercions with terms, the calculus keeps DOT/pDOT types unchanged, attaches explicit casts directly to references/terms, and evaluates coercions **purely** into canonical *views* of stored values. That cleanly separates coercion normalization from term reduction and keeps substitution, narrowing, and canonical forms straightforward — even in the presence of guarded recursive subtyping cycles, native union types with distributivity, and multi-step path aliases.

- **[`CoDot/`](CoDot/README.md)** (library `CoDot`): direct coercion-evaluation safety for WadlerFest DOT-MNF, including elaboration from `DotMNF`, administrative-step termination, erasure lifting, and safety for all WadlerFest presentations (`CoDot.source_safety`).
- **[`CoDotFix/`](CoDotFix/README.md)** (library `CoDotFix`): extends `CoDot` with guarded coinductive subtyping (`fix` + lazy lower-bound sealing `boxDown`), constructive termination without `Classical.choice`, cyclic source typing (`SourceFix`), a proved-sound computable runner, and benchmarks (`BoolModule`, `Figure2`, `Option`, `List`).
- **[`CoPDotFix/`](CoPDotFix/README.md)** (library `CoPDotFix`): scales `CoDotFix` to all 33 rules of full pDOT (multi-step paths, nested object literals, singleton aliases, `PathSafe`) plus guarded cycles, native union types with distributivity (`distL`), non-dependent unfolding (`unfoldFree`), and kernel-checked execution traces.

The accompanying technical report is in [`../../../papers/codot-fix/`](../../../papers/codot-fix/).

## Building

All three libraries are default targets:

```sh
lake build CoDot CoDotFix CoPDotFix
```

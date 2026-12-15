# Archive

Superseded earlier view/wrapper/CEK-machine prototypes preserved for reference alongside [`papers/codot-fix/`](../../../../papers/codot-fix/):

- **[`CoDot/`](CoDot/README.md)** — Earlier view-based direct coercion evaluation for WadlerFest DOT-MNF with separate coercion views, wrapper stacks, and an abstract CEK machine.
- **[`CoDotFix/`](CoDotFix/README.md)** — Earlier view/wrapper/CEK prototype adding guarded recursive coercions (`fix`), lazy lower-bound sealing (`boxDown`), and computable runners.
- **[`CoPDotFix/`](CoPDotFix/README.md)** — Earlier view/wrapper prototype for full pDOT + guarded cycles + native union types (`distL`, `unfoldFree`), superseded by the unified snoc-list calculus in [`../CoPDotSimp/`](../CoPDotSimp/).

All three archived targets share [`../Types.lean`](../Types.lean) (for `CoPDotFix`) and remain buildable via `lake build CoDot CoDotFix CoPDotFix`.

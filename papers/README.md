# Papers and Reports

Technical reports, tutorials, and slides accompanying the formalizations in [`../lean/`](../lean/).

| Directory | Topic | Corresponding Lean code | Build |
| --- | --- | --- | --- |
| [`codot-fix/`](codot-fix/) | Technical report on direct coercion evaluation into views, guarded cyclic subtyping, and native union types (`CoDotFix` and `CoPDotFix`) | [`lean/Coercions/Direct/`](../lean/Coercions/Direct/README.md) | `make -C papers/codot-fix` |
| [`fcdot/`](fcdot/) | Tutorial report on compiling DOT-MNF into the explicit-evidence calculus `FCdot` | [`lean/Coercions/FC/`](../lean/Coercions/FC/README.md) | `make -C papers/fcdot` |
| [`fcdot-captures/`](fcdot-captures/) | Sequel tutorial report on capture checking, scopes/levels, and capability classifiers | [`lean/Coercions/Captures/`](../lean/Coercions/Captures/README.md) | `make -C papers/fcdot-captures` (builds `fcdot/` first for cross-references) |
| [`lambdapcc/`](lambdapcc/) | Report on `LambdaPCC` (paths through dependent pairs with capturing types) | [`lean/LambdaPCC/`](../lean/LambdaPCC/) | `make -C papers/lambdapcc` |
| [`presentation/`](presentation/) | Beamer slide deck and speaker notes for the DOT-MNF → `FCdot` line | [`lean/Coercions/FC/`](../lean/Coercions/FC/README.md) | `latexmk -pdf dot-mnf-fcdot.tex` (inside `presentation/`) |

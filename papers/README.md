# Papers and Reports

Write-ups, tutorials, and slides explaining the calculi and proofs in [`lean/`](../lean/README.md).

- **[`codot-report/`](codot-report/)** — *Direct Syntactic Coercion Calculi for DOT and pDOT* (25-page multi-colored TAPL-style technical report covering the unified snoc-list `CoDot` and `CoPDot` calculi, local cut-elimination, constructive $\mathbb{N}^3$ and $<\omega^\omega$ termination, worked traces, and Lean 4 mechanization).
  → Code: [`lean/Coercions/Direct/`](../lean/Coercions/Direct/README.md) · Build: `make -C papers/codot-report`
- **[`codot-fix/`](codot-fix/)** — *Direct coercion evaluation for DOT and pDOT* (conference-style `acmart` paper draft covering the earlier view-based `CoDotFix` and `CoPDotFix` prototypes).
  → Code: [`lean/Coercions/Direct/Archive/`](../lean/Coercions/Direct/Archive/README.md) · Build: `make -C papers/codot-fix`
- **[`fcdot/`](fcdot/)** — *Tutorial on DOT-MNF → FCdot*: compiling DOT into an explicit-evidence System FC-style calculus, aimed at readers who know System F but not DOT.
  → Code: [`lean/Coercions/FC/`](../lean/Coercions/FC/README.md) · Build: `make -C papers/fcdot`
- **[`fcdot-captures/`](fcdot-captures/)** — *Tutorial on capture checking in FCdot*: capturing types, scopes/levels, and Capless(K) capability classifiers.
  → Code: [`lean/Coercions/FC/Captures/`](../lean/Coercions/FC/Captures/README.md) · Build: `make -C papers/fcdot-captures`
- **[`lambdapcc/`](lambdapcc/)** — *LambdaPCC*: soundness of a minimal path-dependent dependent-pair calculus with capturing types.
  → Code: [`lean/LambdaPCC/`](../lean/LambdaPCC/) · Build: `make -C papers/lambdapcc`
- **[`presentation/`](presentation/README.md)** — Beamer slide deck and speaker notes for the DOT-MNF → `FCdot` compilation line.
  → Build: `latexmk -pdf dot-mnf-fcdot.tex` (inside `presentation/`)

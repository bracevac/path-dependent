# Lean developments

Two lines of Lean 4 formalizations, depending on nothing beyond Lean's core (no Mathlib).

## Paths through dependent pairs (`LambdaP*`)

A minimal calculus where immutable dependent pairs are the only structured values and paths select through them. Every directory is self-contained and proves closed type safety:

- **`LambdaP/`**: the original calculus, with pair subtyping restricted to singleton-typed first components.
- **`LambdaPFC/`**: the general pair rule, proven by compiling subtyping to store-indexed coercions.
- **`LambdaPFCI/`**: `LambdaPFC` plus intersection and union types.
- **`LambdaPCC/`**: `LambdaPFC` plus capture checking, with use-set coverage and capture bounds (see [`../papers/lambdapcc/`](../papers/lambdapcc/)).
- **`LambdaPCCI/`**: `LambdaPCC` plus intersection and union types.

Rocq ports of `LambdaP`, `LambdaPFC`, and `LambdaPCC` live in [`../rocq/`](../rocq/README.md).

## DOT, pDOT, and coercive calculi (`Coercions/`)

- **[`Coercions/`](Coercions/README.md)**: organized into five subtrees:
  - [`Coercions/FC/`](Coercions/FC/README.md) — compilation of DOT, OOPSLA'16 DOT, pDOT, and nominal classes into explicit-evidence FC targets with decidable checkers.
  - [`Coercions/Captures/`](Coercions/Captures/README.md) — Scala 3 capture checking, scopes/levels, and Capless(K) capability classifiers.
  - [`Coercions/Direct/`](Coercions/Direct/README.md) — direct constructive safety for DOT and pDOT with guarded cyclic subtyping and native unions via pure coercion evaluation into views.
  - [`Coercions/Selective/`](Coercions/Selective/README.md) — selective-transitivity calculi for System F-sub and DOT.
  - [`Coercions/Scala/`](Coercions/Scala/README.md) — shared kernel Scala 3 reader/printer and corpus verification suites.

## Building & trust base

`lake build` from the repository root builds all default metatheory libraries (frontends and Scala corpora are opt-in targets). Axioms: at most `propext` and `Quot.sound` (and `Classical.choice` in `Direct/CoDot` only; `CoDotFix` and `CoPDotFix` are strictly constructive). No `sorry`, `axiom`, `partial`, or `native_decide` outside example/test files.

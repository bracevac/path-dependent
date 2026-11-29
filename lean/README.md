# Lean developments

All Lean 4 proofs in this repository depend only on Lean's core (no Mathlib). They split into two tracks:

## 1. Minimal path-dependent types (`LambdaP*`)

A small calculus where immutable dependent pairs are the only structured values and paths project through them. Each folder is self-contained and proves closed type safety, building up step by step:

- **`LambdaP/`** — Base calculus, with pair subtyping restricted to singleton-typed first components.
- **`LambdaPFC/`** — Lifts that restriction to general pair subtyping by compiling subtyping into store-indexed coercions.
- **`LambdaPFCI/`** — Adds intersection and union types to `LambdaPFC`.
- **`LambdaPCC/`** — Adds Scala 3-style capture checking (use-set coverage and capture bounds) to `LambdaPFC`. ([report](../papers/lambdapcc/))
- **`LambdaPCCI/`** — Adds intersection and union types to `LambdaPCC`.

Rocq ports of `LambdaP`, `LambdaPFC`, and `LambdaPCC` live in [`../rocq/`](../rocq/README.md).

## 2. DOT, pDOT, and coercive calculi (`Coercions/`)

The main body of work on full Dependent Object Types (DOT) and path-dependent object calculi — using explicit coercions either via compilation to System FC-style targets or via direct evaluation into views.

→ See **[`Coercions/README.md`](Coercions/README.md)** for the full map (`FC/`, `Direct/`, `Selective/`, `Scala/`).

---

Run `lake build` from the repository root to build all default metatheory libraries.

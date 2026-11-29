# Rocq ports

Independent Rocq ports of the `LambdaP*` calculi from [`lean/`](../lean/README.md), maintained as a sanity check against Lean. Development happens in Lean first, so this folder lags behind.

- **`LambdaP/`** — Minimal dependent-pair calculus (singleton-only pair subtyping).
- **`LambdaPFC/`** — General pair subtyping via store-indexed coercions.
- **`LambdaPCC/`** — `LambdaPFC` plus capturing types, use-set coverage, and capture bounds.
- **`Assumptions.v`** — `Print Assumptions` audit checking that all published theorems use zero axioms.

Build and audit from the repository root (`opam install . --deps-only --locked` first):

```sh
make rocq
make rocq-audit
```

Separate Coq 8.19 proofs over the OOPSLA 2016 `minidot` artifact live in [`coq/oopsla16/`](../coq/oopsla16/README.md).

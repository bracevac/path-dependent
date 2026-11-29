# Rocq ports

Ports of the dependent-pair calculi from [`../lean/`](../lean/), kept as an independent check against Lean. Development happens in Lean first, so these ports typically lag behind.

- **`LambdaP/`**: minimal path-dependent calculus with singleton-typed first components (`Tm_Ty_closed_type_safety` and counterexample regressions).
- **`LambdaPFC/`**: general pair subtyping via store-indexed coercions (`tm_ty_closed_type_safety`).
- **`LambdaPCC/`**: `LambdaPFC` extended with capturing types, use-set coverage, and capture bounds (`tm_ty_closed_type_safety` and capture safety/bounds).
- **`Assumptions.v`**: central `Print Assumptions` audit verifying that the published theorems are closed under the global context (zero axioms).

## Building

From the repository root (after `opam install . --deps-only --locked`):

```sh
make rocq
make rocq-audit
```

Separate Coq 8.19 proofs for the OOPSLA 2016 DOT reference artifact live in [`../coq/oopsla16/`](../coq/oopsla16/README.md).

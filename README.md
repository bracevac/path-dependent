# Exploring Path-Dependent Types

[![Lean proofs](https://github.com/bracevac/path-dependent/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/bracevac/path-dependent/actions/workflows/lean.yml)
[![Rocq proofs](https://github.com/bracevac/path-dependent/actions/workflows/rocq.yml/badge.svg?branch=main)](https://github.com/bracevac/path-dependent/actions/workflows/rocq.yml)

*I know that you always think about me,  
So let me thank thee,  
For letting me live,  
In your head, rent free.*

*Your wrath, your spite, your envy,  
Prove your blood is running low on T.  
Come wake me up,  
Should you have found  
A semblance of humanity.*


Most development happens first and foremost in Lean. Rocq versions are ports and a safety net to rule out Lean bugs
and typically lag behind.

I **absolutely** use coding agents as my trusted research assistants (and love them!).
It's a lot more fun to work on this topic area this way, because one can iterate and explore faster.

## Some interesting results so far:

* Full soundness proof of a minimal path-dependent types calculus (`LambdaP`, as suggested by Martin Odersky), scaling up to general pair subtyping, intersections, and unions (`LambdaPFC`, `LambdaPFCI`).
* The world's first (to the best of my knowledge) soundness proof of such a lambda calculus with [capturing types](https://nightly.scala-lang.org/docs/reference/experimental/capture-checking/index.html) in `LambdaPCC` and `LambdaPCCI`.
* A (long sought after) type-preserving compilation of DOT into System FC-style calculi (Sulzmann et al. 2007) with explicit coercions/evidence and decidable checking — scaling from WadlerFest DOT (`FCdot`) to OOPSLA'16 recursive subtyping (`FCdotR`), full pDOT (`PDot` / `FCp`), nominal classes and traits (`Nominal` / `FCn`), capture checking with scopes, levels, and classifiers (`Captures`, `CapturesCC`, `Classifiers`), and kernel-verified Scala 3 frontends tested against `scalac 3.8.4`.
* Direct constructive type soundness for DOT and full pDOT with guarded cyclic subtyping and native union types via pure coercion evaluation into views ([`lean/Coercions/Direct/`](lean/Coercions/Direct/README.md) — `CoDot`, `CoDotFix`, `CoPDotFix`), avoiding both an FC target translation and runtime proxy objects, with zero `Classical.choice`.
* Selective transitivity calculi for full System F-sub and DOT ([`lean/Coercions/Selective/`](lean/Coercions/Selective/README.md)).

## Repository layout

* [`lean/`](lean/README.md) — Main Lean 4 developments: dependent-pair calculi (`LambdaP*`) and DOT/coercion calculi ([`lean/Coercions/`](lean/Coercions/README.md)).
* [`papers/`](papers/README.md) — Technical reports, tutorials, and presentation slides.
* [`rocq/`](rocq/README.md) — Rocq ports of `LambdaP`, `LambdaPFC`, and `LambdaPCC` with axiom audit.
* [`coq/oopsla16/`](coq/oopsla16/README.md) — Coq 8.19 proofs over Rompf & Amin's OOPSLA'16 `minidot` artifact.
* [`scala/`](scala/README.md) & [`scripts/scala/`](scripts/scala/) — Scala 3 test corpora (`vanilla/`, `pdot/`, `nominal/`) and the `scalac 3.8.4` agreement harness.

## Papers and Reports

See [`papers/README.md`](papers/README.md) for build commands and details:

* [`papers/codot-fix/`](papers/codot-fix/) — Technical report on direct coercion evaluation (`CoDotFix` and `CoPDotFix`).
* [`papers/fcdot/`](papers/fcdot/) — Tutorial report on the DOT-MNF → `FCdot` compilation line.
* [`papers/fcdot-captures/`](papers/fcdot-captures/) — Tutorial report on capture checking (`Captures`, `CapturesCC`, `Classifiers`).
* [`papers/lambdapcc/`](papers/lambdapcc/) — Report on `LambdaPCC`.
* [`papers/presentation/`](papers/presentation/README.md) — Slides for the DOT-MNF → `FCdot` line.

## Compiling

Set up [Lean 4](https://lean-lang.org/install/) and
[Rocq with opam](https://rocq-prover.org/docs/using-opam), then run the
corresponding build from the repository root.

### Lean

```sh
lake build
```

### Rocq

```sh
opam install . --deps-only --locked
make rocq
```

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

## Some interesting results so far

* **Minimal path-dependent types (`LambdaP` → `LambdaPFCI`)** — Soundness of a minimal dependent-pair calculus (as suggested by Martin Odersky), scaling from singleton-only pair subtyping to general pair subtyping via store-indexed coercions, intersections, and unions. → [`lean/`](lean/README.md) · [`rocq/`](rocq/README.md)
* **Capturing types in a path-dependent lambda calculus (`LambdaPCC`, `LambdaPCCI`)** — The world's first (to the best of my knowledge) soundness proof of a path-dependent lambda calculus with [capturing types](https://nightly.scala-lang.org/docs/reference/experimental/capture-checking/index.html), proving use-set coverage and capture bounds, up to intersections and unions. → [`lean/LambdaPCC/`](lean/LambdaPCC/) · [report](papers/lambdapcc/)
* **Compiling DOT into System FC (`FCdot`)** — A long-sought-after type-preserving compilation of WadlerFest DOT into a System FC-style calculus (Sulzmann et al. 2007) with explicit coercions, a decidable checker, exact erasure, store consistency, and retained-let safety — unlocking for Scala what FC bought for Haskell. → [`lean/Coercions/FC/`](lean/Coercions/FC/README.md) · [report](papers/fcdot/) · [slides](papers/presentation/README.md)
* **Recursive subtyping (`Oopsla16` → `FCdotR`)** — FC compilation and decidable checking for Rompf & Amin's OOPSLA'16 DOT (`stp_bindx`, unions), plus a mechanized proof (in Lean and in Coq over the original `minidot` artifact) that adding packing to `htp` is unsound. → [`Oopsla16/`](lean/Coercions/FC/Oopsla16/README.md) · [`FCdotR/`](lean/Coercions/FC/FCdotR/README.md) · [`coq/oopsla16/`](coq/oopsla16/README.md)
* **Paths, full pDOT, and nominal classes (`Paths`, `PDot`, `Nominal`)** — Scaling FC compilation to multi-step field paths (`x.a.b`), full OOPSLA'19 pDOT (nested literals, singleton aliases, path replacement, path safety), and pDOT with nominal classes, traits, and sealed introductions. → [`Paths/`](lean/Coercions/FC/Paths/README.md) · [`PDot/`](lean/Coercions/FC/PDot/README.md) · [`Nominal/`](lean/Coercions/FC/Nominal/README.md)
* **Capture checking, scopes, and classifiers on DOT (`Captures`, `CapturesCC`, `Classifiers`)** — Extending `FCdot` with Scala 3 capturing types (`capture_prediction`, `effect_safety`), scopes/levels/fresh capabilities (level safety and `withFile` non-escape), and Capless(K) capability classifiers (`classified_effect_safety` for `cap.only[Control]`). → [`lean/Coercions/FC/Captures/`](lean/Coercions/FC/Captures/README.md) · [report](papers/fcdot-captures/)
* **Direct coercion evaluation into views (`CoDot`, `CoDotFix`, `CoPDotFix`)** — Direct constructive type soundness (no FC target, no runtime proxy objects, zero `Classical.choice`) for DOT and full pDOT with guarded cyclic subtyping and native union types with distributivity, by evaluating coercions purely into views of stored values instead of interleaving them with terms. → [`lean/Coercions/Direct/`](lean/Coercions/Direct/README.md) · [technical report](papers/codot-report/) · [paper draft](papers/codot-fix/)
* **Selective transitivity (`Selective`)** — Soundness of nontransitive primitive subtyping with transitivity-only coercions (`step` and `;`) for both full System F-sub and DOT-MNF. → [`lean/Coercions/Selective/`](lean/Coercions/Selective/README.md)
* **Kernel-verified Scala 3 frontends (`Scala/`, `scala/`)** — Sound-by-construction elaborators and typers for vanilla DOT, pDOT, and nominal classes, kernel-checked on 360+ `.scala` files and differentially tested against `scalac 3.8.4`. → [`lean/Coercions/Scala/`](lean/Coercions/Scala/README.md) · [`scala/`](scala/README.md)

## Navigating the repository

* [`lean/`](lean/README.md) — All Lean 4 formalizations (`LambdaP*` and [`Coercions/`](lean/Coercions/README.md)). Start here for proofs.
* [`papers/`](papers/README.md) — Technical reports, tutorials, and slides for each major line of work.
* [`rocq/`](rocq/README.md) — Rocq ports of `LambdaP`, `LambdaPFC`, and `LambdaPCC`.
* [`coq/oopsla16/`](coq/oopsla16/README.md) — Coq 8.19 proofs over Rompf & Amin's OOPSLA'16 `minidot` artifact.
* [`scala/`](scala/README.md) — Scala 3 test corpora (`vanilla/`, `pdot/`, `nominal/`) and `scalac 3.8.4` agreement tables (harness in [`scripts/scala/`](scripts/scala/)).

## Compiling

Set up [Lean 4](https://lean-lang.org/install/) and
[Rocq with opam](https://rocq-prover.org/docs/using-opam), then run from the repository root:

```sh
# Lean (builds all default metatheory libraries)
lake build

# Rocq
opam install . --deps-only --locked
make rocq
```

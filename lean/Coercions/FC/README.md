# FC-target calculi (`FC/`)

Type-preserving translations from DOT family calculi into System FC-style target calculi with explicit evidence and decidable type checkers. Each line proves source type safety by elaborating source derivations into the target, normalizing closed evidence over a typed store, and erasing evidence back to the untyped runtime or source machine.

## Main line: DOT-MNF → FCdot

- **[`DotMNF/`](DotMNF/README.md)**: WadlerFest DOT in monadic normal form, plus correspondence with the annotated WadlerFest rules, retained-let operational semantics, and label-sorted public syntax.
- **[`FCdot/`](FCdot/README.md)**: explicit-evidence target calculus with telescope object types, decidable checker (`checkTm_iff`), head-form normalizer, canonical forms, preservation, progress, and store consistency.
- **[`DotToFCdot/`](DotToFCdot/README.md)**: derivation-driven translation from `DotMNF` to `FCdot`, exact erasure (`⌊h.translate⌋ = ⌊t⌋`), coherence, and `dot_safety`.
- **`Runtime.lean`**: shared untyped runtime language that both `DotMNF` and `FCdot` erase into.
- **[`Frontend/`](Frontend/README.md)**: surface syntax (`dot%`), Scala-3-style elaborator and typer (sound by construction), and Scala file reader. Not a default build target (`lake build Frontend`).

The tutorial report for this line is in [`../../../papers/fcdot/`](../../../papers/fcdot/) and slides are in [`../../../papers/presentation/`](../../../papers/presentation/README.md).

## Recursive subtyping: OOPSLA 2016 DOT → FCdotR

- **[`Oopsla16/`](Oopsla16/README.md)**: Lean port of Rompf and Amin's OOPSLA 2016 DOT (`minidot`), featuring recursive subtyping (`stp_bindx`), unions, and a counterexample showing packing in `htp` is unsound (backed by Coq proofs in [`../../../coq/oopsla16/`](../../../coq/oopsla16/README.md)). Includes `Oopsla16/Frontend/` (`Oopsla16Frontend`).
- **[`FCdotR/`](FCdotR/README.md)**: explicit-evidence target keeping `Oopsla16` types directly and checking `bindx` under a self assumption; proves `Oopsla16.oopsla16_safety`, decidable checking, and store consistency.

## Paths, full pDOT, and nominal classes

- **[`Paths/`](Paths/README.md)**: extension of the main line with multi-step field paths (`x.a.b`) and singleton types, keeping `dot_safety` (`Paths`, `PathsFrontend`).
- **[`PDot/`](PDot/README.md)**: full pDOT (Rapoport and Lhoták, OOPSLA 2019) compiled into `FCp` with unrestricted path fields, nested literals, singleton aliases, and path safety (`PDot.safety`, `PDot.reachable_typed`). Includes `PDot/Frontend/` (`PDotFrontend`, `PDotScala`).
- **[`Nominal/`](Nominal/README.md)**: pDOT-C (pDOT with nominal classes, traits, and sealed class introductions) compiled into `FCn`, proving `Nominal.safety` and `Nominal.reachable_typed`. Includes `Nominal/Frontend/` (`NominalFrontend`, `NominalScala`).

## Earlier standalone targets

- **[`Archive/`](Archive/README.md)**: earlier standalone FC targets (`FCsub/` and `ManySortedFC/`) kept for their theorems.

## Building

All metatheory libraries (`DotMNF`, `FCdot`, `DotToFCdot`, `Runtime`, `Oopsla16`, `FCdotR`, `Paths`, `PDot`, `Nominal`, `FCsub`, `ManySortedFC`) are default targets built by `lake build`. Frontends (`Frontend`, `Oopsla16Frontend`, `PathsFrontend`, `PDotFrontend`, `NominalFrontend`, etc.) are built on demand so the metatheory does not wait on them. Axioms throughout: at most `propext` and `Quot.sound`.

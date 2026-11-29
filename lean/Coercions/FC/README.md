# FC-target calculi (`FC/`)

Type-preserving compilations from DOT-family source calculi into System FC-style target calculi with explicit evidence and decidable type checking.

**Core idea:** compile implicit source subtyping derivations into explicit proof terms (coercions) in a target with no subsumption rule. At runtime, closed evidence normalizes over an inert store into canonical head forms and erases completely — giving source type safety, store consistency, and a decidable target checker.

## Main line: WadlerFest DOT → FCdot

Start here for the core compilation (tutorial report: [`papers/fcdot/`](../../../papers/fcdot/), slides: [`papers/presentation/`](../../../papers/presentation/README.md)):

- **[`DotMNF/`](DotMNF/README.md)** — Source calculus: WadlerFest DOT in monadic normal form, plus correspondence with the annotated WadlerFest rules, retained-let reduction, and label-sorted public syntax.
- **[`FCdot/`](FCdot/README.md)** — Target calculus: explicit-evidence coercion calculus with telescope object types, decidable checker, normalizer, canonical forms, preservation, and progress.
- **[`DotToFCdot/`](DotToFCdot/README.md)** — Translation from `DotMNF` derivations to `FCdot` terms, exact erasure (`⌊h.translate⌋ = ⌊t⌋`), coherence, and `dot_safety`.
- **`Runtime.lean`** — Shared untyped runtime that both `DotMNF` and `FCdot` erase into.
- **[`Frontend/`](Frontend/README.md)** — Surface notation (`dot%`), Scala-3-style elaborator/typer (sound by construction), and `.scala` file reader (`lake build Frontend`).

## Scaling up: recursion, paths, classes, and captures

Each line below extends the FC approach to a major Scala feature (each with its own opt-in `*Frontend` library):

- **[`Oopsla16/`](Oopsla16/README.md) & [`FCdotR/`](FCdotR/README.md)** — **Recursive subtyping.** Lean port of Rompf & Amin's OOPSLA 2016 DOT (`stp_bindx`, unions, plus a proof that packing in `htp` is unsound — also proved in Coq in [`coq/oopsla16/`](../../../coq/oopsla16/README.md)) and its explicit-evidence target `FCdotR` (`Oopsla16.oopsla16_safety`).
- **[`Paths/`](Paths/README.md)** — **Multi-step field paths.** Extends the main `FCdot` line with paths `x.a.b` and singleton types.
- **[`PDot/`](PDot/README.md)** — **Full pDOT.** Compiles Rapoport & Lhoták's OOPSLA 2019 pDOT (paths of any length, nested object literals, singleton aliases, path replacement) into `FCp` (`PDot.safety`).
- **[`Nominal/`](Nominal/README.md)** — **Classes and traits (pDOT-C).** Extends `PDot/` with nominal class definitions and sealed class introductions compiled into `FCn` (`Nominal.safety`).
- **[`Captures/`](Captures/README.md)** — **Capture checking.** Three stacked extensions of `FCdot` for Scala 3 capturing types (`Base/`), scopes/levels (`CC/`), and Capless(K) capability classifiers (`Classifiers/`). Report: [`papers/fcdot-captures/`](../../../papers/fcdot-captures/).

## Earlier prototypes

- **[`Archive/`](Archive/README.md)** — Earlier standalone FC targets (`FCsub/` for System F-sub, `ManySortedFC/` for a two-sorted type/capture static layer).

---

All metatheory libraries build with `lake build`; frontends (`Frontend`, `Oopsla16Frontend`, `PathsFrontend`, `PDotFrontend`, `NominalFrontend`, `Captures*Frontend`) are opt-in targets.

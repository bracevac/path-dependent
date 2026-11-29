# Scala syntax and corpora (`Scala/`)

Infrastructure connecting the Lean frontends in [`FC/`](../FC/README.md) to real `.scala` files and `scalac 3.8.4`.

- **[`Syntax/`](Syntax/README.md)** (`ScalaSyntax`) — Structural lexer, parser, layout/scope checker, and printer for the Scala 3 subset shared by the vanilla, pDOT, and nominal frontends. Runs directly inside Lean's kernel on raw file bytes.
- **[`Corpus/`](Corpus/README.md)** (`ScalaCorpusVanilla`, `ScalaCorpusPDot`, `ScalaCorpusNominal`) — Build-time kernel proofs of our frontends' verdicts on all `.scala` programs in [`scala/`](../../../scala/README.md) (`vanilla/`: 169 files, `pdot/`: 78 files, `nominal/`: 115 files).

For the test files, `scalac 3.8.4` agreement tables, and the differential test harness ([`scripts/scala/Agree.lean`](../../../scripts/scala/Agree.lean)), see [`scala/README.md`](../../../scala/README.md).

**Build** (opt-in targets, not run by default `lake build`):

```sh
lake build ScalaSyntax
lake build ScalaCorpusVanilla
lake build ScalaCorpusPDot
lake build ScalaCorpusNominal   # ~6 min, ~12 GB peak RAM
```

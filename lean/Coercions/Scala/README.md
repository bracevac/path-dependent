# Scala syntax and corpora (`Scala/`)

Shared Scala 3 source reader/printer and kernel-verified corpus suites used to check the `FC/` frontends against `scalac 3.8.4`.

- **[`Syntax/`](Syntax/README.md)** (library `ScalaSyntax`): structural lexer, parser, scope/layout checker, and printer for the Scala 3 subset shared by the vanilla, pDOT, and nominal frontends. Runs directly inside Lean's kernel on file bytes.
- **[`Corpus/`](Corpus/README.md)** (libraries `ScalaCorpusVanilla`, `ScalaCorpusPDot`, `ScalaCorpusNominal`): kernel-checked verdicts for all `.scala` programs in [`../../../scala/`](../../../scala/README.md) (`vanilla/`: 169 files, `pdot/`: 78 files, `nominal/`: 115 files), proving our frontend's outcome on each file's bytes at build time.

Agreement with `scalac 3.8.4` is tested by the differential harness [`../../../scripts/scala/Agree.lean`](../../../scripts/scala/Agree.lean); see [`../../../scala/README.md`](../../../scala/README.md) for how to run it and inspect the generated verdict tables.

## Building

None of these libraries are default targets (so `lake build` on the metatheory stays fast):

```sh
lake build ScalaSyntax
lake build ScalaCorpusVanilla
lake build ScalaCorpusPDot
lake build ScalaCorpusNominal   # ~6 min, ~12 GB peak RAM
```

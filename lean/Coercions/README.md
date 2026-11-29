# Coercions

Soundness proofs, type-preserving translations, and Scala 3 frontends for DOT and pDOT built around **explicit coercions** (subtyping evidence).

The big question this folder explores: *traditional DOT soundness proofs struggle with bad bounds, narrowing, and transitivity because subtyping happens silently everywhere. What happens if we make subtyping evidence explicit?*

There are four subdirectories:

- **[`FC/`](FC/README.md)** — **Compile DOT to a System FC-style target.**
  Translates source typing derivations into an explicit-evidence target calculus with a decidable type checker, then proves soundness by normalizing closed evidence over the store. Covers WadlerFest DOT (`FCdot`), OOPSLA'16 recursive subtyping (`FCdotR`), multi-step paths & full pDOT (`Paths`, `PDot`), nominal classes/traits (`Nominal`), and Scala 3 capture checking ([`FC/Captures/`](FC/Captures/README.md)).
  → Reports: [`papers/fcdot/`](../../papers/fcdot/) · [`papers/fcdot-captures/`](../../papers/fcdot-captures/) · [slides](../../papers/presentation/README.md)

- **[`Direct/`](Direct/README.md)** — **Evaluate coercions directly into views (no FC target).**
  Keeps DOT/pDOT types unchanged and attaches casts to references/terms, but instead of interleaving casts with term reduction, evaluates coercions purely into *views* of stored values. Gives direct, constructive soundness (no proxy store, no `Classical.choice`) for DOT (`CoDot`), cyclic subtyping (`CoDotFix`), and full pDOT with cycles and native union types (`CoPDotFix`).
  → Report: [`papers/codot-fix/`](../../papers/codot-fix/)

- **[`Selective/`](Selective/README.md)** — **Transitivity-only coercions.**
  A minimalist study where primitive subtyping is nontransitive and coercions record only `step[S,T]` and composition `c ; d`, worked out for System F-sub and DOT-MNF.

- **[`Scala/`](Scala/README.md)** — **Scala 3 reader and kernel-checked corpora.**
  The shared `.scala` lexer/parser/printer (`Syntax/`) and build-time verdict proofs (`Corpus/`) used to test the `FC/` frontends against `scalac 3.8.4`.
  → Test files & tables: [`scala/`](../../scala/README.md)

---

Run `lake build` from the repository root to build every default metatheory library; frontends and `Scala/` corpus targets are opt-in.

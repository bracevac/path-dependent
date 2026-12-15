# Direct syntactic coercion calculi (`Direct/`)

Direct, constructive type soundness for DOT and full pDOT — **without** compiling to a separate System FC target, **without** runtime proxy objects, and **without** layered typing hierarchies (`⊢`, `⊢#`, `⊢##`, `⊢!`).

**Core idea:** represent subtyping derivations explicitly as first-class snoc-list syntactic coercions (`c`) attached to terms, and treat coercion reduction (`c ⟼ c'`) as deterministic local cut-elimination on subtyping proofs. Under a System-$F_C$-style small-step operational semantics, coercion normalization, cast composition, and wrapper pushing proceed through *silent* steps that leave erased terms unchanged and terminate constructively, while *real* computational steps simulate unmodified bare DOT and pDOT one-to-one.

The active developments (16,208 LOC across 13 core modules, 0 `sorry`, strictly constructive with zero `Classical.choice`):

1. **[`CoDotSimp/`](CoDotSimp/)** (4,556 LOC) — **Store-free DOT core + guarded `fix`.** Unified snoc-list coercion grammar, single `CoTy` judgment, deterministic 12-rule `Step`, constructive $\mathbb{N}^3$ termination (`Elim`, `Unf`, `Size`), bare DOT-MNF soundness, declarative `DotMNF` and 3-mode `SubFix` elaborations, and worked examples (including the bareness counterexample).
2. **[`CoPDotSimp/`](CoPDotSimp/)** (11,652 LOC) — **Full store-based pDOT + unions + guarded `fix` + paths/singletons.** Extends the same snoc-list architecture to all 33 rules of pDOT with binary unions and left distributivity (`distL`), guarded coinductive subtyping (`fix`), arbitrary-length paths and singleton types, constructive $<\omega^\omega$ polynomial-ordinal termination (`Poly.lean`, `Norm.lean`), `PathSafe`, extended-reduction safety for bare pDOT, and all 8 pDOT benchmarks (`E1`–`E8`).
3. **[`Types.lean`](Types.lean)** — Shared pDOT type/declaration AST extended with binary unions (`Ty.or`) and exact embedding/erasure to `PDot.Source`.

**Superseded prototypes:** [`Archive/`](Archive/README.md) preserves the earlier view/wrapper/CEK prototypes (`CoDot`, `CoDotFix`, `CoPDotFix`) for reference.

**Write-ups:** [`papers/codot-report/`](../../../papers/codot-report/) (25-page direct syntactic coercion technical report covering `CoDotSimp` and `CoPDotSimp`) and [`papers/codot-fix/`](../../../papers/codot-fix/) (earlier `acmart` paper draft covering the archived view-based prototypes).

**Build:** `lake build CoDotSimp CoPDotSimp` (or `lake build CoDot CoDotFix CoPDotFix` for the archived prototypes)

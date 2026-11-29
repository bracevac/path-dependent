# CoPDotFix

Direct constructive type soundness for **full pDOT** (all 33 source rules) extended with **guarded cyclic subtyping** (`fix` + lazy sealing `boxDown`) and **native union types** (including intersection-over-union distributivity `distL` and non-dependent recursive unfolding `unfoldFree`).

Instead of translating pDOT into a separate FC target or allocating runtime proxies, `CoPDotFix` keeps pDOT types directly (adding `S ∨ T`), attaches explicit coercions to terms and paths, and normalizes coercions purely into views of stored values. Coercion evaluation terminates unconditionally on an elementary exponential polynomial measure (`Step.wf`) without any typing hypothesis or `Classical.choice`.

See the accompanying technical report in [`papers/codot-fix/`](../../../../papers/codot-fix/).

## Modules

- **Syntax & coercions:** `Types.lean` (pDOT types + unions, multi-step paths), `Core.lean` (coercions, `CoTy` / `PathCoTy`, alias equivalence `AliasEq`), `Subst.lean` (substitution, `unfoldFix`, path replacement elaboration).
- **Pure view evaluation:** `Eval.lean` — views (`VTy`), pure evaluation (`Step`), unconditional termination (`polyLt_wf`, `Step.wf`), canonical forms (`canon_sngl`, `canon_fld`, `canon_all`, `canon_typ`, `canon_or`, `canon_and_or`), and `TyEq.toCo`.
- **Terms, elaboration, and safety:** `Term.lean` (cast-bearing terms/stores), `Elab.lean` (elaboration of all 33 `PDot.Source` rules + computable `SubFix.elabCo`), `Safety.lean` (preservation, progress, `StoreTy.path_safe`, `pdot_source_safety`, `pdot_source_ext_safety`).
- **Cyclic + union source calculus & case studies:** `SourceFix.lean` (`pdotfix_source_safety`, `ChurchBool`, `FlatOption`, `UnionDist`), `FlatList.lean` (covariant cyclic flat list), `Examples.lean` (pDOT E1–E8, cyclic nested aliases, covariant `Option` and `List`, `distR`, `unfoldFree`).
- **Execution & audit:** `Runner.lean` (proved-sound computable term and coercion evaluators + kernel-checked execution traces), `Axioms.lean` (standalone audit verifying strict `[propext]` / `[propext, Quot.sound]` dependence).

## Build

```sh
lake build CoPDotFix
lake env lean lean/Coercions/Direct/CoPDotFix/Axioms.lean
```

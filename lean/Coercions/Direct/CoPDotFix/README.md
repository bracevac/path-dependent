# CoPDotFix

Direct constructive type soundness for **full pDOT** extended with **guarded cyclic subtyping** (`fix` + lazy sealing `boxDown`) and **native union types** (including intersection-over-union distributivity `distL` and non-dependent recursive unfolding `unfoldFree`).

`CoPDotFix` keeps pDOT's source types unchanged (adding only native union types `S ∨ T`), attaches explicit coercions to terms and paths, and normalizes coercions purely into views of stored values without a separate FC target or runtime proxy allocations. Coercion evaluation terminates unconditionally on an elementary exponential polynomial measure (`polyLt_wf`, `Step.wf`) with no typing assumption and no `Classical.choice`.

See the technical report in [`../../../../papers/codot-fix/`](../../../../papers/codot-fix/) for the full exposition.

## Modules

| Module | Contents |
| --- | --- |
| `Types` | pDOT types extended with native unions (`S ∨ T`), multi-step paths, and structural renaming/substitution |
| `Core` | coercion syntax (`fix`, `boxDown`, `unfoldFree`, union/distributivity casts, path coercions), typing `CoTy` / `PathCoTy`, and alias equivalence (`AliasEq`) |
| `Subst` | variable and coercion substitution (`esubst`, `psubst_one`), `unfoldFix`, and replacement elaboration (`Repl.elab`) |
| `Eval` | views (`VTy`), pure coercion evaluation (`Step`), unconditional termination (`polyLt_wf`, `Step.wf`), canonical forms (`canon_sngl`, `canon_fld`, `canon_all`, `canon_typ`, `canon_or`, `canon_and_or`), and `TyEq.toCo` |
| `Term` | cast-bearing terms, values, stores, typing (`TypedTm`), and substitution |
| `Elab` | elaboration of all 33 rules of `PDot.Source` (`elaboration`) and computable `SubFix.elabCo` |
| `Safety` | preservation, progress (`step_or_nf`), `PathSafe` (`StoreTy.path_safe`), direct safety (`TypedTm.safety`, `TypedTm.ext_safety`), and erased source safety (`pdot_source_safety`, `pdot_source_ext_safety`) |
| `SourceFix` | unified cyclic + union source calculus (`elaborationFix`, `pdotfix_source_safety`, `embedding`), plus `ChurchBool`, `FlatOption`, and `UnionDist` case studies |
| `FlatList` | covariant cyclic flat list case study (`list_covariant`, `moduleFlat_typed`, `prog_safe`) |
| `Runner` | proved-sound computable evaluators for terms (`Red?_sound`, `run_sound`) and coercions (`Ev.step?_sound`), plus kernel-checked execution traces (`Traces.*`) |
| `Examples` | pDOT examples E1–E8, cyclic nested aliases, covariant `Option` and cyclic `List`, `distR`, and `unfoldFree` |
| `Axioms` | standalone axiom audit (not imported by the library) |

## Building & Axiom Audit

From the repository root:

```sh
lake build CoPDotFix
lake env lean lean/Coercions/Direct/CoPDotFix/Axioms.lean
```

Every audited theorem depends strictly on `[propext]` or `[propext, Quot.sound]` — zero `Classical.choice`, zero `sorryAx`, and zero custom axioms.

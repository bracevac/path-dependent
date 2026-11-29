# Capture checking (`Captures/`)

Extensions of the `FCdot` line for Scala 3's capture checking. Each directory is a self-contained copy of the preceding layer (recorded in its `BASE` file), preserving every metatheoretic result of the base while adding stronger capture and effect guarantees.

- **[`Base/`](Base/README.md)** (library `Captures`, frontend `CapturesFrontend`): DOT-style capture checking with capturing types `S ^ C` and capture members on objects. Proves use-set shrinking (`capture_prediction`), root coverage (`inspects_covered`), and `effect_safety` / `dot_effect_safety` (capabilities outside a program's use set are never read).
- **[`CC/`](CC/README.md)** (library `CapturesCC`, frontend `CapturesCCFrontend`): extends `Base/` with Scala 3 scopes, levels, and fresh capabilities. Proves `source_lvl_safety` and `W5_no_escape` (rejecting the `withFile` capability escape), while keeping all prediction and safety theorems of `Base/`.
- **[`Classifiers/`](Classifiers/README.md)** (library `Classifiers`, frontend `ClassifiersFrontend`): extends `CC/` with Capless(K) capability classifiers (`cap.only[Control]`). Proves `classified_effect_safety` and `dot_classified_effect_safety` (a program whose use set has kind `φ` never reads capabilities outside `φ`).

The accompanying tutorial report is in [`../../../papers/fcdot-captures/`](../../../papers/fcdot-captures/).

## Building

All three metatheory libraries are default targets:

```sh
lake build Captures CapturesCC Classifiers
```

Their frontends (`CapturesFrontend`, `CapturesCCFrontend`, `ClassifiersFrontend`) are optional targets built on demand. Axioms throughout: at most `propext` and `Quot.sound`.

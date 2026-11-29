# Capture checking (`FC/Captures/`)

Three stacked extensions of the `DotMNF` → `FCdot` compilation line for Scala 3's capture checking. Each folder is a self-contained copy of the layer before it (recorded in its `BASE` file), preserving every earlier theorem while adding stronger effect and scoping guarantees:

1. **[`Base/`](Base/README.md)** (`Captures`, `CapturesFrontend`) — **DOT-style capturing types.** Adds capturing types `S ^ C` and capture members on objects. Proves that use sets only shrink during execution (`capture_prediction`) and that a program never reads a capability outside its use set (`effect_safety` / `dot_effect_safety`).
2. **[`CC/`](CC/README.md)** (`CapturesCC`, `CapturesCCFrontend`) — **Scopes, levels, and fresh capabilities.** Models Scala 3's level discipline on top of `Base/`, proving level safety (`source_lvl_safety`) and non-escape of local capabilities (`W5_no_escape` for `withFile`).
3. **[`Classifiers/`](Classifiers/README.md)** (`Classifiers`, `ClassifiersFrontend`) — **Capability classifiers (Capless(K)).** Adds classified capabilities like `cap.only[Control]` on top of `CC/`, proving `classified_effect_safety` (a run with use-set kind `φ` never touches capabilities outside `φ`).

**Report:** [`papers/fcdot-captures/`](../../../../papers/fcdot-captures/) (tutorial walkthrough of all three layers).

**Build:** `lake build Captures CapturesCC Classifiers` (frontends are opt-in).

# CoPDot

CoPDot is a later-free coercive DOT calculus mechanized in Lean 4. It proves type safety *directly* for full pDOT on its ANF store machine—without compiling to an FC-style intermediate language or using a step-indexed logical relation—and extends pDOT with gDOT-style cyclic type members without `▷` (later) types or `skip` terms in surface syntax.

## How it works

Typing derivations elaborate into evidence-bearing terms whose erasure is the exact source term. Safety and safe path lookup follow directly from preservation, progress, and termination of administrative coercion reduction.

To handle cyclic member definitions without surface laters, an object can attach *sealed* bounds to its type members:

```text
let x = ν(z : {A : z.A..z.A} ∧ {m : ∀(v : z.A) z.A}) {
  type A = z.A
  m = λ(v : z.A). v
} in x.m(x)
```

With the precise definition `A = z.A`, unfolding `x.A` loops and provides no way to pass `x` to `x.m`. Sealing `A : ⊤..⊤` lets the caller inject `x` into `x.A`:

* **Suspended self-injection:** injecting into an object's own sealed member stores a suspended coercion instead of eagerly unfolding `A = z.A`, forcing it only when lookup reaches the anchor.
* **Stratified justification:** projecting an upper bound while justifying a seal must target a strictly older allocation root. This gives an allocation-depth potential that guarantees termination of administrative coercion evaluation.
* **Public packaging & local seals:** an object can publish its justified bounds in an ordinary recursive type (`μ(z. {A : ⊤..⊤} ∧ …)`), keeping seals internal so callers use ordinary `let` bindings with no leaked claims. Cross-member and cross-object upper-bound refinements happen in this ordinary-mode public certificate using simple local seal trees, without weakening the stratified justification rules.

Lean proves that the annotated program above has type `⊤` in CoPDot and **no type at all** in pinned pDOT ([separation proof](SourceSeparation/Negative.lean), [public-let derivation](CoPDot/ClaimScope.lean)).

## Executable surface checker

[CoPDot/Checker/Core.lean](CoPDot/Checker/Core.lean) (~670 lines) implements a fuel-structural, proof-producing typechecker (`check : Nat → Tm [] → Ty [] → Outcome`) taking only plain later-free terms and requested public types—no marks, sealing trees, claim environments, or coercions in the input:

* **Local seal inference** detects type members lying on cycles of direct self-selections among top-level intersection conjuncts (not under unions or other type formers) and infers local lower bounds automatically from the remaining non-self conjuncts (including nested stored literals).
* **Ordinary + avoiding search** supports goal-directed path typing, algorithmic subtyping with loop detection, avoiding-mode `μ`-to-`μ` subtyping, self-independent `μ`-elimination (`μ(z. T↑) <: T`), opened nested literals, and `let` type strengthening—all without claim-bearing `let`s.
* **Sound by construction:** every `.accept` constructs an `STyA` derivation at empty external claims (`check_sound`), yielding direct closed safety (`check_safe`) and uniform execution lifting (`check_lift`).
* **Full benchmark suite verified by kernel evaluation (`decide +kernel`):** [Checker/Bench.lean](CoPDot/Checker/Bench.lean) accepts all **14** benchmarks automatically at fuel 30—the cyclic method, four-member object, sealed Church Boolean module and client, Wall 1 literal and client, Wall 2, returned cyclic factory, Option at concrete/intermediate/exported interfaces, Covariant Lists, the Figure 2 mutually recursive module adaptation (`progFS`, where `newTypeTop` allocates `{X = ⊤}`), and the opened nested sealed literal. [Checker/Refusals.lean](CoPDot/Checker/Refusals.lean) demonstrates both a provably untypable literal refusal and a clean incompleteness refusal (a `let` whose inferred body type depends on its bound variable).

## What is proved

| Area | Summary | Entry point |
| --- | --- | --- |
| **Unified core safety & lifting** | Direct closed type safety (`NormForm` or step, plus safe path lookup) and uniform execution lifting: one pre-execution annotation lifts every source run to a typed machine run. Opened nested literals are fully absorbed into the main typing judgment, making the legacy pDOT nested-literal rule redundant. | [Core](CoPDot/Core.lean), [Absorbed](CoPDot/CoreReview/Absorbed.lean), [Elab](CoPDot/CoreReview/Elab.lean), [DefNew](CoPDot/CoreReview/DefNew.lean) |
| **Executable surface checker** | Proof-producing later-free checker with automatic local seal inference, avoiding-mode recursive subtyping, and `decide +kernel` acceptances across all 14 benchmarks, plus soundness/safety/lifting theorems. | [Checker](CoPDot/Checker/Core.lean), [Bench](CoPDot/Checker/Bench.lean), [Refusals](CoPDot/Checker/Refusals.lean) |
| **Full pinned pDOT bridge** | Direct safety, consistency, and execution lifting for every closed derivation of original pDOT via the unsealed coercive machine. | [Bridge](PinnedPDot/Bridge/Lift.lean) |
| **Strict separation from pDOT** | The cyclic method above is well-typed and safe in CoPDot, and provably untypable at every type in pinned pDOT. | [Benchmarks](CoPDot/Benchmarks.lean), [Negative](SourceSeparation/Negative.lean) |
| **Sealed cyclic Church Booleans & necessity** | A Church Boolean module with cyclic carrier `B = z.B ∧ R`, constructors, `not`, public packaging at empty outer claims, and a verified 13-step client run (`x.not t` returns a fresh selector whose `pick` selects the stored `ff` path). A full semantic model of ordinary path typing/subtyping proves no empty-tree derivation can type this module at its public interface. | [BoolModule](CoPDot/Sealed/BoolModule.lean), [Ordinary](CoPDot/Sealed/Ordinary.lean), [Necessity](CoPDot/Sealed/Necessity.lean) |
| **Later-free gDOT benchmarks** | Covariant Lists (including divergent `nil.head`), Option (concrete, intermediate, and abstract exported interfaces via unions, singletons, and self-independent `μ`-unfolding), mutually recursive modules (gDOT Figure 2), returned cyclic factories, a four-member self-dependent interface, and an opened nested literal returning a sealed object. | [Benchmarks](CoPDot/Benchmarks.lean), [Option](OptWApps.lean), [Lists](ListIface/Run.lean), [OpenedSealed](CoPDot/CoreReview/OpenedSealed.lean) |
| **Justification walls & claim scope** | Semantic countermodels show where justification mode rejects same-tree sibling upper bounds and older-object upper bounds without leaked claims—and checked derivations show how ordinary-mode public certificates recover both interfaces using local seal trees and ordinary `let`s. | [Walls](CoPDot/Sealed/Walls.lean), [ClaimScope](CoPDot/ClaimScope/Downstream.lean), [Model](CoPDot/ClaimScope/Model.lean), [RelBounds](RelBounds/Counter.lean) |

## Build and verify

From `lean/CoPDot/`:

```sh
lake build
python3 validation/check.py
```

`validation/check.py` builds the full package, scans every source file for proof holes or unsafe escapes, and runs an environment-wide Lean census confirming that every declaration's safe dependency closure uses only `propext` and `Quot.sound`.

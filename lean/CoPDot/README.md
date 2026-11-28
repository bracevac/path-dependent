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
* **Public packaging:** an object can publish its justified bounds in an ordinary recursive type (`μ(z. {A : ⊤..⊤} ∧ …)`), keeping seals internal so callers use ordinary `let` bindings with no leaked claims.

Lean proves that the annotated program above has type `⊤` in CoPDot and **no type at all** in pinned pDOT ([separation proof](SourceSeparation/Negative.lean), [public-let derivation](CoPDot/ClaimScope.lean)).

## What is proved

| Area | Summary | Entry point |
| --- | --- | --- |
| **Unified core safety & lifting** | Direct closed type safety (`NormForm` or step, plus safe path lookup) and uniform execution lifting: one pre-execution annotation lifts every source run to a typed machine run. Opened nested literals are fully absorbed into the main typing judgment, making the legacy pDOT nested-literal rule redundant. | [Core](CoPDot/Core.lean), [Absorbed](CoPDot/CoreReview/Absorbed.lean), [Elab](CoPDot/CoreReview/Elab.lean), [DefNew](CoPDot/CoreReview/DefNew.lean) |
| **Full pinned pDOT bridge** | Direct safety, consistency, and execution lifting for every closed derivation of original pDOT via the unsealed coercive machine. | [Bridge](PinnedPDot/Bridge/Lift.lean) |
| **Strict separation from pDOT** | The cyclic method above is well-typed and safe in CoPDot, and provably untypable at every type in pinned pDOT. | [Benchmarks](CoPDot/Benchmarks.lean), [Negative](SourceSeparation/Negative.lean) |
| **Later-free gDOT benchmarks** | Covariant Lists (including divergent `nil.head`), Option (concrete, intermediate, and abstract exported interfaces via unions, singletons, and self-independent `μ`-unfolding), mutually recursive modules (gDOT Figure 2), returned cyclic factories, a four-member self-dependent interface, and an opened nested literal returning a sealed object. | [Benchmarks](CoPDot/Benchmarks.lean), [Option](OptWApps.lean), [Lists](ListIface/Run.lean), [OpenedSealed](CoPDot/CoreReview/OpenedSealed.lean) |
| **Claim scope & justification boundaries** | Justification mode reads older claims rather than ordinary types of older variables; checked countermodels isolate where claim-bearing `let` bindings and upper-bound justifications differ from ordinary public packaging. | [ClaimScope](CoPDot/ClaimScope/Downstream.lean), [Model](CoPDot/ClaimScope/Model.lean), [RelBounds](RelBounds/Counter.lean) |

## Open work

* **Realistic sealed cyclic modules:** The larger module benchmarks (Lists, Option, Figure 2, four-member object) currently typecheck with empty seal trees; testing seals on realistic mutually recursive cyclic modules and mapping the upper-bound / same-tree boundaries is next.
* **Surface typechecker:** [SurfaceContract](CoPDot/SurfaceContract.lean) specifies a minimal partial checker contract for the cyclic method and four-member object; a general executable checker covering the full benchmark suite and its soundness proof are open.

## Build and verify

From `lean/CoPDot/`:

```sh
lake build
python3 validation/check.py
```

`validation/check.py` builds the full package, scans every source file for proof holes or unsafe escapes, and runs an environment-wide Lean census confirming that every declaration's safe dependency closure uses only `propext` and `Quot.sound`.

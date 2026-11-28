# CoPDot

CoPDot is a later-free coercive DOT calculus. Its source judgment `OptW.STyw Γ Δ t T` assigns a type to an ordinary pDOT term with unions. A derivation can supply extra bounds for a cyclic type member. Elaboration turns each use of those bounds into coercion evidence in an annotated DOT machine. Erasing that evidence gives back exactly the source term. The operational semantics is pDOT's ANF store machine. [Syntax](OptPDot.lean) · [Typing and evidence](OptW.lean)

## What a seal buys

```text
let x = ν(z : {A : z.A..z.A} ∧ {m : ∀(v : z.A) z.A}) {
  type A = z.A
  m = λ(v : z.A). v
} in x.m(x)
```

The method needs an argument of type `x.A`. Its definition `A = z.A` only leads back to the same selection. A checked seal gives the client the lower bound `⊤ <: x.A`, so it can pass `x` to the method. The injection into the object's own member stores a suspended witness, `dnS`. Justifying a seal by upper selection uses a strictly older allocation root. Ordinary terms and types contain no later, skip, seal or coercion syntax. Lean proves that this precise annotated program has type `⊤` in CoPDot and has **no type at all** in pinned pDOT. [Positive typing](SurfQ/Checker.lean) · [Separation](SourceSeparation/Negative.lean)

The cyclic client can also use an ordinary let. The literal publishes `μ(z. {A : ⊤..⊤} ∧ {m : ∀(v : z.A) z.A})`. The caller reads those bounds from the public type in any claim environment. The seal stays inside the literal. The necessity of claim-bearing lets for other programs remains open. [Checked derivation](CoPDot/ClaimScope.lean)

## Theorems and examples

| Result | What the theorem establishes |
| --- | --- |
| [Closed safety and lifting](CoPDot/Core.lean) | For every closed `STyw` derivation, every reached configuration is a normal form or can step. A focused path has safe lookup. One admissible annotation, fixed before choosing any execution, lifts every source run to a typed machine run with the same erasure. [Exact statements](CoPDot/SafetyContracts.lean) |
| [Full pinned pDOT bridge](PinnedPDot/Bridge/Lift.lean) | `source_reach` and `source_safety` cover every closed derivation of the original pDOT `HasTy` on its own reduction. The proof uses its directly verified, unsealed coercion machine. |
| [Returned factory, Covariant Lists and Figure 2](CoPDot/Benchmarks.lean) | A returned cyclic object is used at a public interface. The list client and Figure 2 retain their later-free targets and safe execution. The list development also checks a divergent `nil.head`. [List runs](ListIface/Run.lean) |
| [Option](OptWApps.lean) | The same module has its concrete, intermediate and exported types. Recursive elimination, singleton reasoning and unions let the export hide the precise implementation. |
| [Four-member object](FourQ/Target.lean) | The object exposes its requested interface using precise-body subsumption with an empty seal tree. This example does not establish that a nonempty seal is necessary. |
| [Upper-bound counterexample](RelBounds/Counter.lean) and [model](PublicClaim/Model.lean) | In the examined justification judgment, an ordinary public result supplies no claim for the required upper projection. The model proves nonderivability of the indicated judgments. Extending that conclusion to all `OptW` typings would require a separate theorem. |

## Surface checking and current scope

A prospective checker takes just a closed term and its requested public type. The programmer writes the precise self annotation on each object literal and the types of function parameters. The GDOT-88 contract specifies a partial check and how to distinguish an out-of-fragment term from a refusal within the fragment. The cyclic method and the four-member object have checked instances. A general executable checker and its proof of soundness are open. The opened-literal rules and the scope of claims across a let are the current work. [Checker contract](CoPDot/SurfaceContract.lean) · [Fidelity checks](CoPDot/SurfaceChecks.lean)

## Build and verify

From this directory, run:

```sh
lake build
python3 validation/check.py
```

The second command also inventories all library source modules, checks for proof holes, and queries Lean's environment for every declaration, including private and generated ones. It verifies the safe dependency closure against `propext` and `Quot.sound`. Generated recursion helpers are counted separately and checked to be unreachable from safe declarations. The package uses the pinned Lean toolchain and has no external Lake package dependency.

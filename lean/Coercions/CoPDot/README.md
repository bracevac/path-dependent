# CoPDot

A direct, syntactic type-safety proof for **pDOT with unions and cyclic abstract type members**, with **no `▷` later types and no `skip` terms** in surface programs.

In pDOT (Rapoport and Lhoták, OOPSLA 2019), types may select through arbitrary paths `x.a.b` and track path identity via singleton types `p.type`, but the typing rules cannot handle genuinely cyclic abstract type definitions such as `type A = z.A` or `type B = z.B ∧ R`. Guarded DOT / gDOT (Giarrusso et al., ICFP 2020) types such definitions by moving to a step-indexed semantic model in Iris, exposing a later modality `▷T` in types and explicit `skip` operations in terms.

**CoPDot** keeps the operational semantics and surface syntax later-free. Following the explicit-coercion approach used throughout `Coercions/`, source typing derivations elaborate into an internal coercion calculus whose terms erase back to the unmodified source program. Every closed well-typed source program never gets stuck, every source execution lifts to a well-typed run of the coercion machine, and a proof-producing executable checker decides typing for all 14 benchmark programs inside the Lean kernel.

## How it works

### 1. Explicit coercions and run-time views

The surface language is pDOT in A-normal form extended with union types `T ∨ U` (written `PDotU`). Subtyping is not primitive at run time: elaboration translates every typing derivation into an internal annotated language where every subtyping step is an explicit coercion term and every object value carries its coercion evidence. Erasure strips all annotations and recovers the exact source term (`a.erase = t`).

Over a well-typed store, closed coercions normalize to **views** of allocated objects. Canonical forms for views establish preservation and progress for the coercion machine, and because every source reduction step simulates cleanly on the machine, closed type safety for the unmodified source reduction semantics follows directly.

### 2. Sealing cyclic type members without laters

To type a cyclic type member without admitting unsound bad bounds (such as `⊤ <: ⊥`), an object literal may attach a **local seal tree** assigning public bounds `L..U` to selected type definitions (at the literal itself or inside nested stored literals). Soundness is maintained by separating typing into two modes:

- **Justification mode** checks that every sealed member `{ A = T }` claimed at bounds `L..U` satisfies `L <: T` and `T <: U`. To prevent circular upper-bound reasoning from fabricating bad bounds, justification mode tracks the current allocation depth and allows upper-bound unfolding (`p.A <: U`) only for objects allocated at strictly older depths. Self-injection (`L <: z.A`) remains available locally, so cyclic definitions like `A = z.A` or `B = z.B ∧ R` can be justified directly.
- **Ordinary mode** types the object's definitions and packages the literal at a public interface type using the justified claims locally, then drops those claims once the interface is formed (`ty_new_pub`). Callers interact only with the ordinary public interface type — no internal seal claims leak into the surrounding context.

Nested object literals stored in fields are handled uniformly inside the same typing judgment: a nested literal may be typed either under a fresh self or opened along its enclosing path (`ty_def_open`), allowing nested literals to use both their own local seals and seals on enclosing objects.

### 3. Proof-producing surface checker

Rather than requiring users to construct seal trees or typing derivations by hand, [`Checker/Core.lean`](Checker/Core.lean) implements a structurally recursive, fuel-bounded surface checker (`check`). Given a closed later-free program and a requested ordinary type, it:

1. Infers local seal trees automatically from syntactic self-cycles in type definitions (`treeOf`).
2. Checks definitions, subtyping (including recursive `μ`-to-`μ` subtyping in avoiding mode and `let` strengthening), and ordinary-mode interface packaging without ever using claim-leaking `let` rules.
3. On `.accept`, constructs a genuine Lean proof term of the source typing judgment (`check_sound`), immediately yielding closed type safety (`check_safe`) and execution lifting (`check_lift`).

Every benchmark acceptance is proved by `decide +kernel`, so the Lean kernel itself runs the checker.

## Key examples

### Separation from pinned pDOT

Consider the closed program with a self-cyclic type member and a method whose signature uses that member:

```scala
let x = ν(z : { A : z.A..z.A } ∧ { m : ∀(v : z.A) z.A }) {
  type A = z.A
  val  m = λ(v : z.A). v
} in x.m x
```

No sealing syntax appears in the surface program; sealed bounds enter in the typing derivation (or are inferred automatically by `treeOf` in [`Checker/Core.lean`](Checker/Core.lean)):

1. **Why plain pDOT gets stuck:** the literal's precise self-type only gives `z : { A : z.A..z.A }`. At the call `x.m x`, showing `x : x.A` requires a lower bound `L <: x.A` with `x : L`, but `x.A`'s only lower bound is `x.A` itself. `SourceSeparation.cyc_not_pdot_any` proves this exact program has **no typing derivation at any type** in the vendored pDOT typing rules. (Every closed pDOT-typed program embeds into CoPDot, giving strict inclusion.)
2. **Justifying a sealed bound:** CoPDot attaches the local seal `A : ⊤..⊤` to `type A = z.A`. In justification mode, `⊤ <: z.A` holds by local self-injection (`JSub.inj`) and `z.A <: ⊤` holds by `JSub.top`.
3. **Applying the sealed bound at packaging and call time:** inside `ty_new_pub`, `.ty_claim` reads the justified bound `z : { A : ⊤..⊤ }` to export the literal at the ordinary public interface `μ(z. { A : ⊤..⊤ } ∧ { m : ∀(v : z.A) z.A })` (dropping the internal seal claim afterward). The caller then proves `x : ⊤ <: x.A` by standard `subtyp_sel2` and types `x.m x : ⊤` (`ClaimScope/PublicLet.lean`; accepted automatically by `Checker.cyc_accepted`).

### Sealed Church Booleans and necessity of sealing

A Church Boolean module whose carrier type `B` refers to itself ([`Sealed/BoolModule.lean`](Sealed/BoolModule.lean)):

```scala
R = { pick : ⊤ → ⊤ → ⊤ }

M = ν(z : { B : (z.B ∧ R)..(z.B ∧ R) } ∧ { tt : ⊤ → z.B } ∧ { ff : ⊤ → z.B } ∧ { not : z.B → z.B }) {
  type B   = z.B ∧ R
  val  tt  = λ(u : ⊤).   ν(t : R) { pick = λ(a : ⊤). λ(b : ⊤). a }
  val  ff  = λ(u : ⊤).   ν(f : R) { pick = λ(a : ⊤). λ(b : ⊤). b }
  val  not = λ(c : z.B). ν(n : R) { pick = λ(a : ⊤). λ(b : ⊤). let g = c.pick b in g a }
}
```

Here sealed bounds are used in **both** directions:

1. **Justifying the seal `B : R..R`:** in justification mode, the lower bound `R <: z.B ∧ R` holds by local self-injection (`R <: z.B`) and reflexivity (`R <: R`); the upper bound `z.B ∧ R <: R` holds directly by intersection projection (no circular unfolding). *(The automatic checker infers `B : R..⊤`, since `z.B ∧ R <: R` is already available from the precise type in ordinary mode.)*
2. **Applying the lower bound `R <: z.B`:** `tt`, `ff`, and `not` each allocate an object of type `R` and inject it into `z.B` via `.subtyp_sel2 (.ty_claim rfl)`.
3. **Applying the upper bound `z.B <: R`:** inside `not`, the parameter `c : z.B` is widened to `R` via `.subtyp_sel1 (.ty_claim rfl)` so `c.pick b` typechecks.
4. **Packaging and running:** `ty_new_pub` exports `M` at `Pub = μ(z. { B : R..R } ∧ { tt : ⊤ → z.B } ∧ { ff : ⊤ → z.B } ∧ { not : z.B → z.B })`. A client computing `(not tt).pick tt ff` executes in 13 concrete source reduction steps to `ff` and lifts to the coercion machine (`Sealed/BoolModule.lean`).
5. **Necessity of sealing:** [`Sealed/Necessity.lean`](Sealed/Necessity.lean) constructs an ordinary-mode path model ([`Sealed/Ordinary.lean`](Sealed/Ordinary.lean)) and proves `pub_needs_tree`: **no unsealed derivation** (with an empty seal tree) can type `M` at `Pub`. Both the module and its client are accepted automatically by `decide +kernel` in [`Checker/Bench.lean`](Checker/Bench.lean).

### Benchmark suite

All 14 benchmark programs in [`Checker/Bench.lean`](Checker/Bench.lean) are accepted by `check 30` via `decide +kernel`:

- **Cyclic & sealed examples:** separating cyclic method, four-member object, sealed Church Boolean module and client, same-tree sealed sibling upper bound (literal and client), downstream cyclic upper bound referencing an older sealed member, returned cyclic factory, and an opened nested sealed literal reading both inner and outer claims.
- **Library & module benchmarks:** Scala-style `Option` module at its concrete, intermediate, and exported (union-hiding) interfaces; covariant lists (`nil`, `cons`, `isEmpty`, `head`, `tail`) with an 11-step client execution and divergence proof for `nil.head`; and the mutually recursive `types`/`symbols` modules from gDOT Figure 2.
- **Refusals (`Checker/Refusals.lean`):** an ill-typed literal `ν(z : {A : ⊤..⊥}) { A = ⊤ }` is both refused by the checker and proved untypable at every type (`bad_untypable`), while a valid term outside the checker's strengthening heuristic is refused yet proved typable (`letDep_typable`), illustrating that refusal does not claim untypability.

## What is proved

- **Closed type safety (`CoPDot.safetyA`, [`Core/Target.lean`](Core/Target.lean)):** every configuration reachable from a closed well-typed program under the unmodified `PDotU` store reduction semantics is either a normal form or takes a step, and any path in focus looks up safely without getting stuck.
- **Uniform execution lifting (`CoPDot.liftA`, [`Core/Target.lean`](Core/Target.lean)):** every closed well-typed program elaborates to an admissible annotated term with identical erasure (`a.erase = t`), and every source execution lifts step-for-step to a well-typed run of the coercion machine.
- **Redundancy of legacy nested-literal rules (`Core/Review/DefNew.lean`):** `ty_def_new` is proved derivable from the unified opened-literal rule `ty_def_open`.
- **Soundness of the surface checker (`CoPDot.Checker.check_sound`, `check_safe`, `check_lift`, [`Checker/Core.lean`](Checker/Core.lean), [`Checker/Bench.lean`](Checker/Bench.lean)):** every `.accept` result produces an `STyA` derivation, closed safety, and execution lifting, with all 14 benchmarks decided inside the kernel.
- **Necessity of sealing (`CoPDot.Sealed.Necessity.pub_needs_tree`, [`Sealed/Necessity.lean`](Sealed/Necessity.lean)):** the sealed Church Boolean module has no ordinary-mode derivation with an empty seal tree.
- **Claim-scoping bounds (`ClaimScope/Downstream.lean`, `ClaimScope/LetLit.lean`):** characterizes exactly where the claim-retaining `let` rule (`ty_let_tree`) can apply and shows that all 14 checker acceptances avoid it completely.
- **Strict separation from pinned pDOT (`SourceSeparation.cyc_not_pdot_any`, `strict_inclusion`, [`Separation/Negative.lean`](Separation/Negative.lean)):** the cyclic method is typed in CoPDot and untypable at any type in pinned pDOT.

## Scope and limitations

- **Explicit surface annotations:** as in the pinned pDOT source syntax, object literals carry their precise self-body annotation and lambdas carry their parameter type; the checker does not perform general type inference for unannotated programs.
- **Incomplete checker:** the surface checker is sound (`check_sound`) and structurally terminating on fuel, not complete. It infers seal trees only from syntactic self-cycles and refuses terms whose `let` body type cannot be strengthened out of the bound variable (`Checker/Refusals.lean`).
- **Scope of the separation theorem:** `cyc_not_pdot_any` and `strict_inclusion` are proved against the vendored pDOT typing rules in `PDot/Typing.lean` (via the seal-free coercion bridge in `Separation/PinnedPDot/`).
- **No `ty_let_tree` in the checker:** the source judgment retains `ty_let_tree` for generality (and `ClaimScope/Downstream.lean` exhibits a two-literal seal tree that depends on it), but the surface checker never emits `ty_let_tree` and relies solely on local packaging via `ty_new_pub`.

## Layout

CoPDot lives under `lean/Coercions/CoPDot/` and shares the path/de Bruijn infrastructure of [`../Paths/FCdot/`](../Paths/FCdot/README.md) without duplicating it.

| Directory | Contents |
|---|---|
| [`PDot/`](PDot/) | Pinned pDOT syntax, substitution, lookup, store reduction, and typing, plus the union extension `PDotU` (`Union.lean`, `Embed.lean`) |
| [`Core/`](Core/) | The later-free coercive calculus: source and justification rules (`Rules.lean`), unified typing judgment `STyA` (`Review/`), coercion machine, view canonical forms, preservation, progress, elaboration, and safety/lifting (`Proof/`, `Target.lean`) |
| [`Checker/`](Checker/) | Proof-producing executable surface checker (`Core.lean`), 14 kernel-decided benchmarks (`Bench.lean`), and refusal theorems (`Refusals.lean`) |
| [`Sealed/`](Sealed/) | Sealed Church Boolean module and 13-step run (`BoolModule.lean`), ordinary-mode path model (`Ordinary.lean`), necessity of sealing (`Necessity.lean`), and sibling/downstream justification examples (`Walls.lean`) |
| [`ClaimScope/`](ClaimScope/) | Justification-mode semantic model (`Model.lean`), public-interface packaging (`PublicLet.lean`), downstream claim-scope separation (`Downstream.lean`), and syntactic `ty_let_tree` bounds (`LetLit.lean`) |
| [`Benchmarks/`](Benchmarks/) | Standalone source definitions of the benchmark programs (`Option.lean`, `CovariantLists.lean` with 11-step run and divergence proof, `Figure2.lean`, `FourMember.lean`, `ReturnedFactory.lean`) |
| [`Separation/`](Separation/) | Seal-free pDOT coercion bridge and proof that the cyclic method is untypable in pinned pDOT (`Negative.lean`) |
| [`validation/`](validation/) | Build and kernel-environment axiom/safety audit (`check.py`, `Census.lean`) |

## Building and auditing

From the repository root:

```bash
lake build CoPDot
```

`CoPDot` is registered in the root [`lakefile.toml`](../../../lakefile.toml) as a default target (`roots = ["Coercions.CoPDot"]`).

To build `CoPDot`, scan every source file for forbidden keywords (`sorry`, `admit`, `axiom`, `unsafe`, `partial`, `native_decide`), and run a kernel-environment axiom census across all 133 compiled modules:

```bash
python3 lean/Coercions/CoPDot/validation/check.py
```

Every theorem in `CoPDot` depends only on `propext` and `Quot.sound`, with zero `sorry`, `admit`, `axiom`, `unsafe`, `partial`, or `native_decide`.

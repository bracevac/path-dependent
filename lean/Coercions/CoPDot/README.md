# CoPDot

A direct, syntactic type-safety proof for **pDOT extended with union types and cyclic abstract type members**, with **no `▷` later modality and no `skip` terms** in surface syntax.

## The problem

In pDOT (Rapoport and Lhoták, OOPSLA 2019), types select through arbitrary paths `x.a.b` and track path identity with singleton types `p.type`, but genuinely cyclic type members are untypable. Consider:

```scala
let x = ν(z : { A : z.A..z.A } ∧ { m : ∀(v : z.A) z.A }) {
  type A = z.A
  val  m = λ(v : z.A). v
} in x.m x
```

To type the call `x.m x`, we must show `x : x.A`, which requires a lower bound `L <: x.A` with `x : L`. Because `A` is defined as `z.A`, its only lower bound is `x.A` itself, so the derivation loops. In fact, [`SourceSeparation.cyc_not_pdot_any`](Separation/Negative.lean) proves this program has **no typing derivation at any type** in the vendored pDOT typing rules.

Guarded DOT / gDOT (Giarrusso et al., ICFP 2020) types cyclic type members by moving to a step-indexed semantic model in Iris, exposing a later modality `▷T` in types and explicit `skip` operations in terms.

**CoPDot** keeps both the surface syntax and the operational semantics later-free. Typing derivations attach **local sealed bounds** to cyclic type members and elaborate into an explicit-coercion calculus whose terms erase back to the exact unmodified source program. Closed type safety follows directly by simulating source runs on the coercion machine.

## The surface language

The surface calculus (`PDotU`, in [`PDot/Union.lean`](PDot/Union.lean)) is pDOT in A-normal form plus union types `T ∨ U`:

```text
Paths        p, q  ::=  x  |  p.a
Types        S, T  ::=  ⊤  |  ⊥  |  { A : S..T }  |  { a : T }  |  S ∧ T  |  S ∨ T
                     |  p.A  |  μ(z. T)  |  ∀(x : S) T  |  p.type
Terms        t, u  ::=  v  |  p q  |  let x = t in u  |  p
Values          v  ::=  ν(z : T) ds  |  λ(x : S) t
Definitions    ds  ::=  ∅  |  ds; type A = T  |  ds; val a = r
Right sides     r  ::=  p  |  v
```

There are no `▷` types, no `skip` terms, and no sealing annotations in surface programs. As in pDOT, every object literal carries its precise self-body annotation `T` and every lambda carries its parameter type `S`. Reduction is standard call-by-value store reduction (`PDotU.Red`) and does not inspect types.

## How sealing works without bad bounds

If an object defines a cyclic type member `type A = V` (where `V` mentions `z.A`), the typing derivation may assign it **claimed bounds** `A : L..U` in a local **seal tree** `M` (covering the object and any nested object literals stored directly in its fields). Claims are tracked in a claim environment `Δ` mapping anchor paths and labels `(l, A)` to `(L, U)`.

The calculus separates typing into two modes:

### 1. Ordinary mode (`Γ; Δ ⊢ t : T` and `Γ; Δ ⊢ S <: T`)

Ordinary mode has the standard pDOT rules, union introduction/elimination, recursive `μ`-to-`μ` subtyping (in an avoiding judgment that prevents reading the recursive self as evidence), plus two rules for seals ([`Core/Review/Absorbed.lean`](Core/Review/Absorbed.lean)):

```text
  Δ(l, A) = (L, U)
───────────────────────  (S-Claim)
Γ; Δ ⊢ l : { A : L..U }
```

```text
Γ, z :ˢ T; Δ, M ⊢[z] ds :: T        TreeTy(|Γ|, Γ, Δ, T, ds, M)
Γ, x : μ(z. T); Δ, M ⊢ x : V
─────────────────────────────────────────────────────────────────  (S-NewPub)
                   Γ; Δ ⊢ ν(z : T) ds : V
```

Read `S-NewPub` in three steps:
1. Type the object's definitions `ds` under its self `z` with the seal claims of `M` in scope.
2. Check that every claimed bound in `M` is **justified** at the current allocation depth `n = |Γ|` (below).
3. Package the allocated variable `x : μ(z. T)` at an ordinary public type `V` using `M`'s claims locally, and **drop `M` from the conclusion**. Callers see only the ordinary type `V`; no private seal claims leak into `Δ`.

Nested object literals stored in fields are typed uniformly in the same judgment, either under a fresh self or opened along their enclosing path (`ty_def_open`), so nested literals can use both their own local seals and seals from enclosing objects.

### 2. Justification mode (`Γ; Δ ⊢ⱼⁿ S <: T`)

For every sealed member `(type A = V)` claimed at bounds `L..U`, `TreeTy` checks both obligations in justification mode at the current allocation depth `n`:

```text
Γ, z :ˢ T; Δ, M ⊢ⱼⁿ L <: V          Γ, z :ˢ T; Δ, M ⊢ⱼⁿ V <: U
```

Justification mode enforces one key asymmetry ([`Core/Rules.lean`](Core/Rules.lean)):

```text
  Δ(l, A) = (L, U)                               Γ; Δ ⊢ⱼⁿ p : { A : S..U }     depth(p) < n
────────────────────  (J-Inj, any depth)       ──────────────────────────────────────────────  (J-Sel1, strictly older only)
 Γ; Δ ⊢ⱼⁿ L <: l.A                                           Γ; Δ ⊢ⱼⁿ p.A <: U
```

- **Why cyclic definitions work:** lower-bound injection `J-Inj` is allowed at the current allocation depth `n`, so `L <: z.A` can be used to justify `L <: V`.
- **Why bad bounds are impossible:** suppose a program defines `type A = z.A` and tries to claim the unsound bound `A : ⊤..⊥`.
  - The lower bound `⊤ <: z.A` succeeds by `J-Inj`.
  - The upper bound `z.A <: ⊥` **fails**: `z` is at depth `n` (not `< n`), so `J-Sel1` cannot unfold `z.A` to `⊥`. The only provable upper bound on `z.A` is `⊤` (or, for `type B = z.B ∧ R`, `R` by intersection projection `z.B ∧ R <: R`).
- **Why coercion normalization terminates:** elaboration translates `S-Claim` and `J-Inj` into explicit coercions whose cyclic self-injections are suspended rather than unfolded at the same depth. Every run-time resolution step moves strictly downward in allocation depth or structural measure, so closed coercions normalize to canonical **views** of allocated objects. View canonical forms yield preservation and progress for the coercion machine, and lifting source runs gives closed safety for `PDotU`.

## Worked examples

### 1. The separating cyclic method

```scala
let x = ν(z : { A : z.A..z.A } ∧ { m : ∀(v : z.A) z.A }) {
  type A = z.A
  val  m = λ(v : z.A). v
} in x.m x
```

1. **Seal:** choose `A : ⊤..⊤` for `type A = z.A`.
2. **Justify:** `⊤ <: z.A` by `J-Inj`; `z.A <: ⊤` by top subtyping.
3. **Package (`S-NewPub`):** `S-Claim` gives `x : { A : ⊤..⊤ }`, packaging the object at the ordinary type `μ(z. { A : ⊤..⊤ } ∧ { m : ∀(v : z.A) z.A })` and dropping the internal seal.
4. **Call:** with `x` bound at that public type, `x : ⊤ <: x.A` by ordinary lower-bound selection, so `x.m x : ⊤`.

Formalized by hand in [`ClaimScope/PublicLet.lean`](ClaimScope/PublicLet.lean) and accepted automatically by `Checker.cyc_accepted` in [`Checker/Bench.lean`](Checker/Bench.lean); proved untypable at any type in pinned pDOT by [`SourceSeparation.cyc_not_pdot_any`](Separation/Negative.lean).

### 2. Sealed Church Booleans (using both bounds)

A Church Boolean module whose carrier `B` refers to itself ([`Sealed/BoolModule.lean`](Sealed/BoolModule.lean)):

```scala
R = { pick : ⊤ → ⊤ → ⊤ }

M = ν(z : { B : (z.B ∧ R)..(z.B ∧ R) } ∧ { tt : ⊤ → z.B } ∧ { ff : ⊤ → z.B } ∧ { not : z.B → z.B }) {
  type B   = z.B ∧ R
  val  tt  = λ(u : ⊤).   ν(t : R) { pick = λ(a : ⊤). λ(b : ⊤). a }
  val  ff  = λ(u : ⊤).   ν(f : R) { pick = λ(a : ⊤). λ(b : ⊤). b }
  val  not = λ(c : z.B). ν(n : R) { pick = λ(a : ⊤). λ(b : ⊤). let g = c.pick b in g a }
}
```

1. **Seal & justify `B : R..R`:**
   - Lower bound `R <: z.B ∧ R` holds by `J-Inj` (`R <: z.B`) and reflexivity (`R <: R`).
   - Upper bound `z.B ∧ R <: R` holds directly by intersection projection (no unfolding of `z.B`).
2. **Use the lower bound `R <: z.B`:** `tt`, `ff`, and `not` each allocate an object of type `R` and inject it into `z.B` via `S-Claim`.
3. **Use the upper bound `z.B <: R`:** inside `not`, the parameter `c : z.B` is widened to `R` via `S-Claim` so `c.pick b` typechecks.
4. **Package & run:** `S-NewPub` exports `M` at `Pub = μ(z. { B : R..R } ∧ { tt : ⊤ → z.B } ∧ { ff : ⊤ → z.B } ∧ { not : z.B → z.B })`. A client computing `(not tt).pick tt ff` steps in 13 concrete source reductions to `ff`.
5. **Sealing is necessary:** [`Sealed/Necessity.lean`](Sealed/Necessity.lean) builds a semantic model of ordinary mode ([`Sealed/Ordinary.lean`](Sealed/Ordinary.lean)) and proves `pub_needs_tree`: **no unsealed derivation** (empty seal tree) can type `M` at `Pub`.

## Proof-producing surface checker

[`Checker/Core.lean`](Checker/Core.lean) implements a structurally recursive, fuel-bounded checker `check : Nat → Tm [] → Ty [] → Outcome` that infers local seal trees automatically from syntactic self-cycles (`treeOf`), checks definitions and subtyping (including `μ`-to-`μ` subtyping and `let` strengthening), and on `.accept` returns a Lean proof term of the typing judgment (`check_sound`). Closed safety (`check_safe`) and execution lifting (`check_lift`) follow immediately.

All 14 benchmarks in [`Checker/Bench.lean`](Checker/Bench.lean) are decided inside the Lean kernel (`by decide +kernel`):

- **Cyclic and sealed programs:** the separating cyclic method, the sealed Church Boolean module and client, a four-member interdependent object, sibling and downstream sealed-bound patterns ([`Sealed/Walls.lean`](Sealed/Walls.lean)), a function returning a cyclic nested object, and an opened nested sealed literal referencing both inner and outer claims.
- **Library and module benchmarks:** a Scala-style `Option` module at its concrete, intermediate, and union-hiding exported interfaces ([`Benchmarks/Option.lean`](Benchmarks/Option.lean)); covariant lists with an 11-step client run and divergence proof for `nil.head` ([`Benchmarks/CovariantLists.lean`](Benchmarks/CovariantLists.lean)); and the mutually recursive `types`/`symbols` modules of gDOT Figure 2 ([`Benchmarks/Figure2.lean`](Benchmarks/Figure2.lean)).
- **Refusals ([`Checker/Refusals.lean`](Checker/Refusals.lean)):** an ill-typed literal `ν(z : { A : ⊤..⊥ }) { A = ⊤ }` is refused and proved untypable at every type (`bad_untypable`), while a valid term outside the checker's `let`-strengthening heuristic is refused yet proved typable (`letDep_typable`).

## What is proved

- **Closed type safety (`CoPDot.safetyA`, [`Core/Target.lean`](Core/Target.lean)):** every configuration reachable from a closed well-typed program under `PDotU.Reds` is a normal form or takes a step, and any path in focus looks up safely.
- **Uniform execution lifting (`CoPDot.liftA`, [`Core/Target.lean`](Core/Target.lean)):** every closed derivation elaborates to an admissible annotated term with equal erasure (`a.erase = t`) whose coercion-machine runs simulate every source run.
- **Checker soundness (`check_sound`, `check_safe`, `check_lift`, [`Checker/Core.lean`](Checker/Core.lean), [`Checker/Bench.lean`](Checker/Bench.lean)):** every `.accept` result yields a typing derivation, closed safety, and lifting; all 14 benchmarks pass via `decide +kernel`.
- **Strict separation from pinned pDOT (`cyc_not_pdot_any`, `strict_inclusion`, [`Separation/Negative.lean`](Separation/Negative.lean)):** every closed pDOT-typed program embeds into CoPDot, and the cyclic method is typed in CoPDot but untypable at any type in the vendored pDOT rules.
- **Necessity of sealing (`pub_needs_tree`, [`Sealed/Necessity.lean`](Sealed/Necessity.lean)):** no unsealed derivation types the Church Boolean module at its public interface.
- **Claim-scope bounds (`ClaimScope/`):** characterizes justification mode semantically ([`ClaimScope/Model.lean`](ClaimScope/Model.lean)) and separates seal trees that rely on the claim-retaining `let` rule (`ty_let_tree`) from `S-NewPub` ([`ClaimScope/Downstream.lean`](ClaimScope/Downstream.lean), [`ClaimScope/LetLit.lean`](ClaimScope/LetLit.lean)).

## Scope and open boundaries

- **No general translation from gDOT:** CoPDot is proved safe on its own terms and handles the main gDOT idioms above, without claiming to encode all of gDOT (e.g., guarded recursion in negative positions or gDOT's union-distribution rules).
- **Explicit annotations and incomplete checking:** the surface syntax carries explicit precise literal bodies and lambda parameter types. The checker is sound, not complete: `treeOf` infers seals only from top-level syntactic self-selection cycles, and `let` strengthening refuses body types that still mention the bound variable.
- **`ty_let_tree` in `STyA`:** the typing judgment retains `ty_let_tree` (which keeps claims across a `let` of a literal) and `ClaimScope/Downstream.lean` exhibits a two-literal seal tree that depends on it, though the surface checker never uses it and whether any *program* strictly requires it over `S-NewPub` remains open.
- **Scope of separation:** `cyc_not_pdot_any` is proved against the Lean port of pDOT's typing rules in [`PDot/Typing.lean`](PDot/Typing.lean).

## Layout

CoPDot lives under `lean/Coercions/CoPDot/` and directly imports the shared de Bruijn and path modules from [`../Paths/FCdot/`](../Paths/FCdot/README.md).

| Directory | Contents |
|---|---|
| [`PDot/`](PDot/) | Pinned pDOT syntax, lookup, reduction, and typing, plus the union extension `PDotU` (`Union.lean`, `Embed.lean`) |
| [`Core/`](Core/) | Typing and justification rules (`Rules.lean`, `Review/Absorbed.lean`), coercion machine, view canonical forms, elaboration, safety, and lifting (`Proof/`, `Target.lean`) |
| [`Checker/`](Checker/) | Proof-producing surface checker (`Core.lean`), 14 kernel-decided benchmarks (`Bench.lean`), and refusal theorems (`Refusals.lean`) |
| [`Sealed/`](Sealed/) | Sealed Church Boolean module and 13-step run (`BoolModule.lean`), ordinary-mode path model (`Ordinary.lean`), necessity (`Necessity.lean`), and justification patterns (`Walls.lean`) |
| [`ClaimScope/`](ClaimScope/) | Justification-mode model (`Model.lean`), public-interface packaging (`PublicLet.lean`), and `ty_let_tree` scope analysis (`Downstream.lean`, `LetLit.lean`) |
| [`Benchmarks/`](Benchmarks/) | Standalone source definitions of `Option`, `CovariantLists` (with 11-step run), `Figure2`, `FourMember`, and `ReturnedFactory` |
| [`Separation/`](Separation/) | Seal-free pDOT coercion bridge and `cyc_not_pdot_any` separation proof (`Negative.lean`) |
| [`validation/`](validation/) | Build and kernel-environment axiom/safety audit (`check.py`, `Census.lean`) |

## Building and auditing

From the repository root:

```bash
lake build CoPDot
```

To build `CoPDot`, scan every source file for forbidden keywords (`sorry`, `admit`, `axiom`, `unsafe`, `partial`, `native_decide`), and verify in the Lean kernel that every declaration across all 133 modules depends only on `propext` and `Quot.sound`:

```bash
python3 lean/Coercions/CoPDot/validation/check.py
```

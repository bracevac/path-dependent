# CoDot-Fix (Tier 2)

`CoDot` extended directly with **productive recursive coercions (`Co.fix`)** and **lazy sealed lower-bound coercions (`Co.boxDown` / `Wrap.sealed`)** to support both **guarded** (`type B = z.B ∧ R`, `type A = z.A → ⊥`, mutual objects, `BoolModule`, `Figure2`, `Option`, `List`) and **unguarded** (`type A = z.A`, mutual alias chains `A1 = z.A2; A2 = z.A1`) cyclic abstract type members — without Iris/later types (`▷`), without seal-tree typing towers, and without `Classical.choice`.

## Architecture

1. **Coercions (`Core.lean`, `Subst.lean`):**
   - `Co.cvar` / `Co.fix` for productive recursive coercions + `Co.boxDown x A k c` for lazy lower-bound sealing.
   - Two-kind variables (`Ctx.bare`: store locations, `obj` selfs, and self-bound `Tm.val v c` packaging selfs are bare; `λ`/`let` binders are coerced) preserve `ProdSpine` under `CoTy.csubst` and statically reject `λ(w)` + `typ` callback divergence (`ChurchBool.counterexample_blocked`).
2. **Views & constructive termination (`Eval.lean`, `Admin.lean`):**
   - Adds a single lazy wrapper `Wrap.sealed y A c` (unsealed by `Step.upSeal`; `Step.upObj` guarded on matching `(y, A)`; `Step.top` clears wrappers; `VTy.top` restricted to bare views).
   - `VTy.no_bot` and `VTy.canon_{fld,all,typ}` are preserved unchanged.
   - Both `Step.wf` (coercion evaluation) and `AStep.wf` (administrative machine steps) terminate unconditionally on the lexicographic triple `(Elim, Unf, Pend) : Nat × Nat × Nat` with **no typing assumption**.
3. **Machine, source safety, & benchmarks (`Term`, `Machine`, `Elab`, `Bridge`, `WadlerFest`, `SourceFix`, `Run`, `Tier2Examples`, `Benchmarks/`):**
   - `CoDotFix.safety` proves direct safety for coerced terms; `Bridge.normalize` uses `AStep.wf` constructively to prove all 4 `DotMNF`/`WadlerFest` source safety theorems (`WadlerFest.lean`) plus unannotated cyclic `HasTyFix` safety (`SourceFix.dot_safety_fix`).
   - Computable sound runner (`Run.lean`) kernel-executes full `BoolModule` (`tt`/`ff`/`not`/`and`, 660 steps), `SelfAlias` (`type A = z.A`, 32 steps), and `AliasChain` (`A1 = z.A2; A2 = z.A1`, 36 steps).

## Build & Axiom Audit

```sh
lake build CoDotFix
lake env lean lean/Coercions/Direct/CoDotFix/Axioms.lean
```

Every audited theorem depends **strictly on `[propext, Quot.sound]`** (zero `Classical.choice`, zero `sorryAx`).

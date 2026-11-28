# CoDot-Fix (Tier 1)

`CoDot` extended directly with **productive recursive coercions (`Co.fix`)** to support cyclic abstract type members (Church Booleans `type B = z.B ∧ R`, mutual objects `type A = y.B ∧ R; type B = x.A ∧ R`, contravariant cycles `type A = z.A → ⊥`) without Iris/later types (`▷`) and without seal-tree typing towers.

## Key ideas

1. **Zero changes to `CoDot` views, canonical forms, or `Res`:** `Wrap`, `View`, `VTy`, `Res`, `VTy.no_bot`, and `VTy.canon_{fld,all,typ}` are untouched from `CoDot`. `Step` adds one rule (`Step.fix`).
2. **Syntactic productivity guard (`ProdSpine` / `ProdPair`) + two-kind variables (`Ctx.bare`):**
   - Inside `fld` and `all`: unrestricted (`Step` never enters them).
   - On the eval-visible spine of `fix`: `cvar 0` must lie under `pair`/`fld`/`all`; `andL`/`andR`/`typ` are forbidden; `up`/`down` receivers must be bare (`Ctx.bare x = true`: store locations, `obj` selfs, and self-bound `val v c` packaging selfs) with `PureK` evidence.
   - This preserves `ProdSpine` under coerced substitution (`CoTy.csubst`) and blocks divergent `λ(w)` + `typ` callbacks (`ChurchBool.counterexample_blocked`).
3. **Constructive termination with zero `Classical.choice`:**
   - Coercion evaluation (`Step.wf`) and administrative machine steps (`AStep.wf`) terminate unconditionally on the lexicographic triple `(Elim, Unf, Pend)` (`Nat × Nat × Nat`) with **no typing assumption**.
   - `Bridge.normalize` uses `AStep.wf` + `State.Ok.progress` constructively, proving all four `DotMNF` / `WadlerFest` source safety theorems with strictly `[propext, Quot.sound]`.
4. **Minimal later-free cyclic source subtyping (`SubFix`):** `Elab.lean` includes Park induction (`SubFix.fix`) elaborating 1-to-1 into `CoDotFix.CoTy` (`SubFix.elab`).

## Build & Axiom Audit

```sh
lake build CoDotFix
lake env lean lean/Coercions/CoDotFix/Axioms.lean
```

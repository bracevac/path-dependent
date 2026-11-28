import Coercions.CoDotFix.Core
import Coercions.CoDotFix.Subst
import Coercions.CoDotFix.Eval
import Coercions.CoDotFix.Elimination
import Coercions.CoDotFix.Term
import Coercions.CoDotFix.Machine
import Coercions.CoDotFix.Admin
import Coercions.CoDotFix.Elab
import Coercions.CoDotFix.Bridge
import Coercions.CoDotFix.WadlerFest
import Coercions.CoDotFix.SourceFix
import Coercions.CoDotFix.Examples
import Coercions.CoDotFix.Run
import Coercions.CoDotFix.Tier2Examples
import Coercions.CoDotFix.Benchmarks.BoolModule
import Coercions.CoDotFix.Benchmarks.Figure2
import Coercions.CoDotFix.Benchmarks.OptionList

/-!
# CoDot-Fix (Tier 2 — Full Guarded & Unguarded Cyclic Coercions on `CoDot`)

`CoDot` extended directly with productive recursive coercions (`Co.fix`), lazy sealed
lower-bound coercions (`Co.boxDown` / `Wrap.sealed`), bare-vs-coerced variables
(`Ctx.bare`), and self-bound value packaging (`Tm.val v c`).

- Handles **both** productive cycles (`type B = z.B ∧ R`, `type A = z.A → ⊥`, mutual
  objects, `BoolModule`, `Figure2`, `Option`, `List`) **and** unguarded cycles
  (`type A = z.A`, mutual alias chains `A1 = z.A2; A2 = z.A1`).
- Unconditional constructive termination of coercion evaluation (`Step.wf`) and
  administrative machine steps (`AStep.wf`) via `(Elim, Unf, Pend)` — strictly
  `[propext, Quot.sound]`, zero `Classical.choice`.
- Direct safety for coerced terms (`CoDotFix.safety`), plain `DotMNF` / `WadlerFest`
  (`Bridge`, `WadlerFest`), and unannotated cyclic DOT-MNF (`SourceFix.dot_safety_fix`).

The axiom audit, `CoDotFix/Axioms.lean`, is not imported here.
-/

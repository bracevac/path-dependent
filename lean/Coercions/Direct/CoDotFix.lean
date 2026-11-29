import Coercions.Direct.CoDotFix.Core
import Coercions.Direct.CoDotFix.Subst
import Coercions.Direct.CoDotFix.Eval
import Coercions.Direct.CoDotFix.Elimination
import Coercions.Direct.CoDotFix.Term
import Coercions.Direct.CoDotFix.Machine
import Coercions.Direct.CoDotFix.Admin
import Coercions.Direct.CoDotFix.Elab
import Coercions.Direct.CoDotFix.Bridge
import Coercions.Direct.CoDotFix.WadlerFest
import Coercions.Direct.CoDotFix.SourceFix
import Coercions.Direct.CoDotFix.Examples
import Coercions.Direct.CoDotFix.Run
import Coercions.Direct.CoDotFix.Tier2Examples
import Coercions.Direct.CoDotFix.Benchmarks.BoolModule
import Coercions.Direct.CoDotFix.Benchmarks.Figure2
import Coercions.Direct.CoDotFix.Benchmarks.OptionList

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

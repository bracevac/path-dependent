import Coercions.Direct.Archive.CoDotFix.Core
import Coercions.Direct.Archive.CoDotFix.Subst
import Coercions.Direct.Archive.CoDotFix.Eval
import Coercions.Direct.Archive.CoDotFix.Elimination
import Coercions.Direct.Archive.CoDotFix.Term
import Coercions.Direct.Archive.CoDotFix.Machine
import Coercions.Direct.Archive.CoDotFix.Admin
import Coercions.Direct.Archive.CoDotFix.Elab
import Coercions.Direct.Archive.CoDotFix.Bridge
import Coercions.Direct.Archive.CoDotFix.WadlerFest
import Coercions.Direct.Archive.CoDotFix.SourceFix
import Coercions.Direct.Archive.CoDotFix.Examples
import Coercions.Direct.Archive.CoDotFix.Run
import Coercions.Direct.Archive.CoDotFix.Tier2Examples
import Coercions.Direct.Archive.CoDotFix.Benchmarks.BoolModule
import Coercions.Direct.Archive.CoDotFix.Benchmarks.Figure2
import Coercions.Direct.Archive.CoDotFix.Benchmarks.OptionList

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

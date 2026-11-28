import CovProof.Instances
import ListIface.Client
import OpenedAlloc.Caller

/-!
GDOT-69: two exact benchmark memberships. Codex, 2026-11-26.

These are new contract types over the accepted GDOT-68 definitions; no witness is declared here.
They do not change F1, its image, its target, or either benchmark.
The program and result type are indices, not fields chosen by the witness.
-/

namespace GDOT69

structure BenchmarkMembership (program : PDot.Source.Tm []) (result : PDot.Source.Ty []) where
  source : Coverage.GTm []
  sourceType : RuleAudit.GTy []
  derivation : Coverage.F1top .nil source sourceType
  image_eq : derivation.img = program
  result_eq : sourceType.erase = result

abbrev ListMembership : Type :=
  BenchmarkMembership ListIface.prog ListIface.Elt

abbrev CallerMembership : Type :=
  BenchmarkMembership ReachSubst.P .top

end GDOT69

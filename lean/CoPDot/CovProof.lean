import Coverage
import CovProof.Instances
import CovProof.Axioms

/-!
# Coverage of the marked gDOT fragment: the proofs (GDOT-68)

The umbrella of the project: the frozen scaffold `probes/coverage-scaffold/`, copied unchanged
(through `Coverage`, which also has every module of the accepted `probes/call-lookup/` and the
axiom reports of both), and the proof modules:

* `CovProof/Recovery.lean`: `r1 : R1`, `r2 : R2`, `r2₀ : R2₀`.
* `CovProof/Image.lean`: `c2 : C2`, `c2R : C2R`.
* `CovProof/Erase.lean`: erasure, and the context relations under binders.
* `CovProof/Modes.lean`: `c1gNP : C1gNP`, `c1gNS : C1gNS`, `c1gOP : C1gOP`, `c1gOS : C1gOS`,
  `c1gJ : C1gJ`.
* `CovProof/Lists.lean`, `Objects.lean`, `Tree.lean`, `Self.lean`: the object rule: claims of a
  flattened tree, the definitions of an object, its interface tree, its self at its declared
  type.
* `CovProof/Terms.lean`: `c1g : C1g`, `c1 : C1`, `c3 : C3`.
* `CovProof/Instances.lean`: the general results at the two frozen derivations.
* `CovProof/Axioms.lean`: axiom reports.

The thirteen contracts are the declarations of `Coverage/Contracts.lean`, unchanged.
-/

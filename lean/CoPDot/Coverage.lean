import CallLookup
import Coverage.Instances
import Coverage.Axioms

/-!
# A statement and definition scaffold for gDOT coverage (GDOT-67)

The umbrella of the project: every module copied from the accepted `probes/call-lookup/`
(through `CallLookup`, with its axiom reports), the two historical modules that define the
cyclic-method program (`SealSourceOld`), and the new modules:

* `Coverage/Syntax.lean`: the transcribed gDOT syntax, type equivalence, anchors, sealings.
* `Coverage/Rules.lean`: the five transcribed gDOT judgments, 42 rules.
* `Coverage/Marked.lean`: the marked fragment `F1` with its classes, and the forgetting map.
* `Coverage/Image.lean`: the image of a marked derivation, and the two context relations.
* `Coverage/Recovery.lean`: the observable source, `⇝`, the readback, `≈`.
* `Coverage/Contracts.lean`: the contracts `C1`, `C1g` with its modes, `C2`, `R1`, `R2`, `R2₀`,
  `C3`, as closed types.  **None is proved.**
* `Coverage/Instances.lean`: two marked derivations and the equalities of their images with the
  accepted programs.
* `Coverage/Axioms.lean`: axiom reports.
-/

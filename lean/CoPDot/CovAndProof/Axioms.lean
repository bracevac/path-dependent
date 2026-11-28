import CovAndProof.Instances

/-!
# Axiom reports (GDOT-71)

Generated.  Every `theorem`, `def`, `abbrev`, `structure` and `inductive` line of the nine proof
modules of this project: 39 theorems and 26 definitions.  Among them the seven inhabitants
proved here, `c1a`, `c1ga`, `c1gOPa`, `c1gOSa`, `c2a`, `c2Ra`, `c3a`; the record `contracts` of
all thirteen; `callerBoundary`; and the instances at the list client and at the two example
programs.  The copied modules are reported by the copied `CovAnd/Axioms.lean`,
`Bench/Axioms.lean`, `CovProof/Axioms.lean`, `Coverage/Axioms.lean` and
`CallLookup/Axioms.lean`, which are part of the default build through `CovAnd`.
-/

-- CovAndProof/Modes.lean: 0 theorems, 6 definitions
#print axioms CovAndProof.trOP
#print axioms CovAndProof.trOS
#print axioms CovAndProof.trOSp
#print axioms CovAndProof.c1gOPa
#print axioms CovAndProof.c1gOSa
#print axioms CovAndProof.trOSpId

-- CovAndProof/Objects.lean: 12 theorems, 0 definitions
#print axioms CovAndProof.mems_labels
#print axioms CovAndProof.mems_nodup
#print axioms CovAndProof.defs_nodup
#print axioms CovAndProof.decs_tight
#print axioms CovAndProof.prec_tight
#print axioms CovAndProof.sealed_def
#print axioms CovAndProof.sealed_label
#print axioms CovAndProof.sealed_nodup
#print axioms CovAndProof.kids_label
#print axioms CovAndProof.kids_nodup
#print axioms CovAndProof.mems_flat_nodup
#print axioms CovAndProof.mems_kids_nodup

-- CovAndProof/Tree.lean: 1 theorems, 4 definitions
#print axioms CovAndProof.sealed_get
#print axioms CovAndProof.jlow
#print axioms CovAndProof.jup
#print axioms CovAndProof.kids
#print axioms CovAndProof.treeNode

-- CovAndProof/Self.lean: 0 theorems, 1 definitions
#print axioms CovAndProof.selfWit

-- CovAndProof/Terms.lean: 2 theorems, 10 definitions
#print axioms CovAndProof.decs_ne
#print axioms CovAndProof.c3a
#print axioms CovAndProof.accDone
#print axioms CovAndProof.objInvD
#print axioms CovAndProof.objSelf
#print axioms CovAndProof.objInvB
#print axioms CovAndProof.objAlloc
#print axioms CovAndProof.childSelf
#print axioms CovAndProof.trF1
#print axioms CovAndProof.trDefs
#print axioms CovAndProof.c1ga
#print axioms CovAndProof.c1a

-- CovAndProof/Image.lean: 4 theorems, 0 definitions
#print axioms CovAndProof.c2Tm
#print axioms CovAndProof.c2M
#print axioms CovAndProof.c2a
#print axioms CovAndProof.c2Ra

-- CovAndProof/Inversion.lean: 9 theorems, 0 definitions
#print axioms CovAndProof.mems_defs_eq
#print axioms CovAndProof.mems_decs_eq
#print axioms CovAndProof.inv_lam
#print axioms CovAndProof.inv_new
#print axioms CovAndProof.inv_let_new
#print axioms CovAndProof.inv_app_lam
#print axioms CovAndProof.mems_head_stored
#print axioms CovAndProof.mems_head_typ
#print axioms CovAndProof.mems_head_fn

-- CovAndProof/Caller.lean: 1 theorems, 0 definitions
#print axioms CovAndProof.caller_not_image

-- CovAndProof/Instances.lean: 10 theorems, 5 definitions
#print axioms CovAndProof.callerBoundary
#print axioms CovAndProof.list_tr
#print axioms CovAndProof.list_back
#print axioms CovAndProof.list_safe
#print axioms CovAndProof.cyc_safe
#print axioms CovAndProof.ret_safe
#print axioms CovAndProof.cyc_tr
#print axioms CovAndProof.ret_tr
#print axioms CovAndProof.cyc_recovered
#print axioms CovAndProof.ret_recovered
#print axioms CovAndProof.Contracts
#print axioms CovAndProof.contracts
#print axioms CovAndProof.list_typed
#print axioms CovAndProof.cyc_typed
#print axioms CovAndProof.ret_typed

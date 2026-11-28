import CovOpenProof.Instances

/-!
# Axiom reports (GDOT-74)

Generated.  Every `theorem`, `def`, `abbrev`, `structure` and `inductive` line of the fourteen
proof modules of this project: 69 theorems and 78 definitions.  Among them the sixteen
inhabitants of the contracts that the scaffold left open (`tElab`, `tAdm`, `tSafety`, `tLift`,
`c1o`, `c1go`, `c1gIPo`, `c1gISo`, `c1gISpo`, `c1gIFo`, `wIo`, `c1gIMo`, `c1gMo`, `c2o`, `c2Ro`,
`c3o`), the record `contracts`, and the twenty consequences for the five programs.  The copied
modules are reported by the copied `CovOpen/Axioms.lean`, `CovAndProof/Axioms.lean`,
`CovAnd/Axioms.lean`, `Bench/Axioms.lean`, `CovProof/Axioms.lean`, `Coverage/Axioms.lean` and
`CallLookup/Axioms.lean`, which are part of the default build through `CovOpen`.
-/

-- CovOpenProof/Target.lean: 8 theorems, 0 definitions
#print axioms CovOpenProof.oelab
#print axioms CovOpenProof.oelab_sub
#print axioms CovOpenProof.oelab_def
#print axioms CovOpenProof.oelab_defs
#print axioms CovOpenProof.tElab
#print axioms CovOpenProof.tAdm
#print axioms CovOpenProof.tSafety
#print axioms CovOpenProof.tLift

-- CovOpenProof/Rename.lean: 1 theorems, 13 definitions
#print axioms CovOpenProof.clSubOfRen
#print axioms CovOpenProof.fctxOfRen
#print axioms CovOpenProof.frn_tm
#print axioms CovOpenProof.frn_sub
#print axioms CovOpenProof.frn_defs
#print axioms CovOpenProof.fweaken_tm
#print axioms CovOpenProof.toSO
#print axioms CovOpenProof.toSsubO
#print axioms CovOpenProof.toSpathO
#print axioms CovOpenProof.oretype
#print axioms CovOpenProof.orn_tm
#print axioms CovOpenProof.orn_def
#print axioms CovOpenProof.orn_defs
#print axioms CovOpenProof.oweaken_tm

-- CovOpenProof/Apps.lean: 4 theorems, 12 definitions
#print axioms CovOpenProof.succ_comp_lift
#print axioms CovOpenProof.tm_weaken_subst
#print axioms CovOpenProof.App_subst
#print axioms CovOpenProof.Proj_subst
#print axioms CovOpenProof.app_letO
#print axioms CovOpenProof.pathAppLetO
#print axioms CovOpenProof.app2_letO
#print axioms CovOpenProof.appPathTyO
#print axioms CovOpenProof.appTmTyO
#print axioms CovOpenProof.projTmTyO
#print axioms CovOpenProof.app_letF
#print axioms CovOpenProof.pathAppLetF
#print axioms CovOpenProof.app2_letF
#print axioms CovOpenProof.appPathTyF
#print axioms CovOpenProof.appTmTyF
#print axioms CovOpenProof.projTmTyF

-- CovOpenProof/Repl.lean: 5 theorems, 0 definitions
#print axioms CovOpenProof.prepl_subst
#print axioms CovOpenProof.lift_eq
#print axioms CovOpenProof.trepl_subst
#print axioms CovOpenProof.drepl_subst
#print axioms CovOpenProof.replStar_subst

-- CovOpenProof/InnerModes.lean: 1 theorems, 7 definitions
#print axioms CovOpenProof.erase_mu_weaken_subst
#print axioms CovOpenProof.b1'
#print axioms CovOpenProof.trIP
#print axioms CovOpenProof.trIS
#print axioms CovOpenProof.trISp
#print axioms CovOpenProof.c1gIPo
#print axioms CovOpenProof.c1gISo
#print axioms CovOpenProof.c1gISpo

-- CovOpenProof/InnerTerms.lean: 1 theorems, 3 definitions
#print axioms CovOpenProof.erase_weaken_subst
#print axioms CovOpenProof.fcastTm
#print axioms CovOpenProof.trIF
#print axioms CovOpenProof.c1gIFo

-- CovOpenProof/InnerMems.lean: 11 theorems, 11 definitions
#print axioms CovOpenProof.imems_labels
#print axioms CovOpenProof.imems_nodup
#print axioms CovOpenProof.idefs_nodup
#print axioms CovOpenProof.idecs_ne
#print axioms CovOpenProof.idecs_tight
#print axioms CovOpenProof.iprec_tight
#print axioms CovOpenProof.foldl_and_subst
#print axioms CovOpenProof.andL_subst
#print axioms CovOpenProof.defsσ_eq
#print axioms CovOpenProof.accOσ_some
#print axioms CovOpenProof.freshTailσ
#print axioms CovOpenProof.andLProjσ
#print axioms CovOpenProof.defsσ
#print axioms CovOpenProof.accOσ
#print axioms CovOpenProof.AccOKF
#print axioms CovOpenProof.stepOKF
#print axioms CovOpenProof.iaccDone
#print axioms CovOpenProof.wIaux
#print axioms CovOpenProof.wIobj
#print axioms CovOpenProof.trIMems
#print axioms CovOpenProof.wIo
#print axioms CovOpenProof.c1gIMo

-- CovOpenProof/Objects.lean: 12 theorems, 0 definitions
#print axioms CovOpenProof.mems_labels
#print axioms CovOpenProof.mems_nodup
#print axioms CovOpenProof.defs_nodup
#print axioms CovOpenProof.decs_tight
#print axioms CovOpenProof.prec_tight
#print axioms CovOpenProof.sealed_def
#print axioms CovOpenProof.sealed_label
#print axioms CovOpenProof.sealed_nodup
#print axioms CovOpenProof.kids_label
#print axioms CovOpenProof.kids_nodup
#print axioms CovOpenProof.mems_flat_nodup
#print axioms CovOpenProof.mems_kids_nodup

-- CovOpenProof/Tree.lean: 1 theorems, 4 definitions
#print axioms CovOpenProof.sealed_get
#print axioms CovOpenProof.jlow
#print axioms CovOpenProof.jup
#print axioms CovOpenProof.kids
#print axioms CovOpenProof.treeNode

-- CovOpenProof/Entry.lean: 2 theorems, 6 definitions
#print axioms CovOpenProof.fpath_id
#print axioms CovOpenProof.AtSelf.eq
#print axioms CovOpenProof.invOpenD
#print axioms CovOpenProof.invOpenB
#print axioms CovOpenProof.wOuter
#print axioms CovOpenProof.openedBody
#print axioms CovOpenProof.AtSelf
#print axioms CovOpenProof.openedDef

-- CovOpenProof/Self.lean: 0 theorems, 1 definitions
#print axioms CovOpenProof.selfWit

-- CovOpenProof/Terms.lean: 2 theorems, 13 definitions
#print axioms CovOpenProof.decs_ne
#print axioms CovOpenProof.c3o
#print axioms CovOpenProof.AccOKo
#print axioms CovOpenProof.stepOKo
#print axioms CovOpenProof.accDone
#print axioms CovOpenProof.objInvD
#print axioms CovOpenProof.objSelf
#print axioms CovOpenProof.objInvB
#print axioms CovOpenProof.objAlloc
#print axioms CovOpenProof.childSelf
#print axioms CovOpenProof.trF1
#print axioms CovOpenProof.trDefs
#print axioms CovOpenProof.c1gMo
#print axioms CovOpenProof.c1go
#print axioms CovOpenProof.c1o

-- CovOpenProof/Image.lean: 6 theorems, 0 definitions
#print axioms CovOpenProof.c2IF
#print axioms CovOpenProof.c2IM
#print axioms CovOpenProof.c2Tm
#print axioms CovOpenProof.c2M
#print axioms CovOpenProof.c2o
#print axioms CovOpenProof.c2Ro

-- CovOpenProof/Instances.lean: 15 theorems, 8 definitions
#print axioms CovOpenProof.list_tr
#print axioms CovOpenProof.list_back
#print axioms CovOpenProof.list_safe
#print axioms CovOpenProof.cyc_tr
#print axioms CovOpenProof.cyc_back
#print axioms CovOpenProof.cyc_safe
#print axioms CovOpenProof.ret_tr
#print axioms CovOpenProof.ret_back
#print axioms CovOpenProof.ret_safe
#print axioms CovOpenProof.mod_tr
#print axioms CovOpenProof.mod_back
#print axioms CovOpenProof.mod_safe
#print axioms CovOpenProof.caller_tr
#print axioms CovOpenProof.caller_back
#print axioms CovOpenProof.caller_safe
#print axioms CovOpenProof.contracts
#print axioms CovOpenProof.ClosedResult
#print axioms CovOpenProof.closedResult
#print axioms CovOpenProof.list_typed
#print axioms CovOpenProof.cyc_typed
#print axioms CovOpenProof.ret_typed
#print axioms CovOpenProof.mod_typed
#print axioms CovOpenProof.caller_typed

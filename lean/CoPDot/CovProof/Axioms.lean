import CovProof.Instances

/-!
# Axiom reports (GDOT-68)

Generated.  Every `theorem`, `def`, `abbrev`, `structure` and `inductive` line of the ten proof
modules of this project: 122 theorems and 66 definitions.  Among them the thirteen inhabitants
of the frozen contracts: `c1`, `c1g`, `c1gOP`, `c1gOS`, `c1gNP`, `c1gNS`, `c1gJ`, `c2`, `c2R`,
`r1`, `r2`, `r2₀`, `c3`.  The copied modules are reported by the copied `Coverage/Axioms.lean`
and `CallLookup/Axioms.lean`, which are part of the default build through `Coverage`.
-/

-- CovProof/Recovery.lean: 46 theorems, 3 definitions
#print axioms CovProof.and_split
#print axioms CovProof.r1Tm
#print axioms CovProof.r1Vl
#print axioms CovProof.r1Dm
#print axioms CovProof.r1Ds
#print axioms CovProof.r1
#print axioms CovProof.down_path2tm
#print axioms CovProof.eraseSkip_path2tm
#print axioms CovProof.path2tm_rename
#print axioms CovProof.path_or_np
#print axioms CovProof.not_path_app
#print axioms CovProof.not_path_abs
#print axioms CovProof.not_path_obj
#print axioms CovProof.np_back
#print axioms CovProof.embed_rename
#print axioms CovProof.embedDec_rename
#print axioms CovProof.snoc_rename
#print axioms CovProof.label_rename
#print axioms CovProof.toDm_rename
#print axioms CovProof.back_rename
#print axioms CovProof.backV_rename
#print axioms CovProof.backD_rename
#print axioms CovProof.backDs_rename
#print axioms CovProof.backR_rename
#print axioms CovProof.back_weaken
#print axioms CovProof.App_pn
#print axioms CovProof.App_np
#print axioms CovProof.App_nn
#print axioms CovProof.Proj_n
#print axioms CovProof.back_App
#print axioms CovProof.back_Proj
#print axioms CovProof.gappend_nil
#print axioms CovProof.snoc_gappend
#print axioms CovProof.backDs_foldl
#print axioms CovProof.backDs_toDefs
#print axioms CovProof.r2Tm
#print axioms CovProof.r2Ds
#print axioms CovProof.r2D
#print axioms CovProof.r2
#print axioms CovProof.embed_erase
#print axioms CovProof.embedDec_erase
#print axioms CovProof.down_plain
#print axioms CovProof.downV_plain
#print axioms CovProof.downD_plain
#print axioms CovProof.downDs_plain
#print axioms CovProof.r2₀
#print axioms CovProof.NotPath
#print axioms CovProof.gappend
#print axioms CovProof.ofList

-- CovProof/Image.lean: 4 theorems, 0 definitions
#print axioms CovProof.c2Tm
#print axioms CovProof.c2M
#print axioms CovProof.c2
#print axioms CovProof.c2R

-- CovProof/Erase.lean: 7 theorems, 11 definitions
#print axioms CovProof.erase_lookup
#print axioms CovProof.geq_erase
#print axioms CovProof.gcons_at_new
#print axioms CovProof.gcons_at_old
#print axioms CovProof.anchCons
#print axioms CovProof.anchLiftCons
#print axioms CovProof.anchLift
#print axioms CovProof.sretype
#print axioms CovProof.nsretype
#print axioms CovProof.jretype
#print axioms CovProof.invUnderVar
#print axioms CovProof.invUnderSelf
#print axioms CovProof.invParam
#print axioms CovProof.invSelfReadable
#print axioms CovProof.invStrip
#print axioms CovProof.invToN
#print axioms CovProof.invNUnderSelf
#print axioms CovProof.invNParam

-- CovProof/Modes.lean: 1 theorems, 13 definitions
#print axioms CovProof.erase_mu_weaken
#print axioms CovProof.trNP
#print axioms CovProof.trNS
#print axioms CovProof.trNSp
#print axioms CovProof.c1gNP
#print axioms CovProof.c1gNS
#print axioms CovProof.trOP
#print axioms CovProof.trOS
#print axioms CovProof.trOSp
#print axioms CovProof.c1gOP
#print axioms CovProof.c1gOS
#print axioms CovProof.trOSpId
#print axioms CovProof.trJS
#print axioms CovProof.c1gJ

-- CovProof/Lists.lean: 14 theorems, 5 definitions
#print axioms CovProof.sels_fieldPath
#print axioms CovProof.fieldPath_inj
#print axioms CovProof.unweaken_fieldPath
#print axioms CovProof.claims_cons
#print axioms CovProof.claims_of_mem
#print axioms CovProof.claims_some_mem
#print axioms CovProof.get_foldl_notin
#print axioms CovProof.get_foldl_mem
#print axioms CovProof.get_toDefs
#print axioms CovProof.inst_erase
#print axioms CovProof.flat_erase
#print axioms CovProof.flatWith_erase
#print axioms CovProof.claims_erase
#print axioms CovProof.anch_erase
#print axioms CovProof.sels
#print axioms CovProof.foldProjAcc
#print axioms CovProof.foldProjMem
#print axioms CovProof.andLProj
#print axioms CovProof.memFam

-- CovProof/Objects.lean: 24 theorems, 4 definitions
#print axioms CovProof.hasnt_notin
#print axioms CovProof.mems_labels
#print axioms CovProof.mems_nodup
#print axioms CovProof.defs_nodup
#print axioms CovProof.foldl_tight
#print axioms CovProof.andL_tight
#print axioms CovProof.typ_tight
#print axioms CovProof.decs_tight
#print axioms CovProof.prec_tight
#print axioms CovProof.sealed_def
#print axioms CovProof.sealed_label
#print axioms CovProof.sealed_nodup
#print axioms CovProof.sfields_erase
#print axioms CovProof.kids_label
#print axioms CovProof.kids_nodup
#print axioms CovProof.nodup_map_inj
#print axioms CovProof.flatWith_cons
#print axioms CovProof.flatWith_key_head
#print axioms CovProof.flatWith_nodup
#print axioms CovProof.flat_node
#print axioms CovProof.flat_node_nodup
#print axioms CovProof.erase_labels
#print axioms CovProof.mems_flat_nodup
#print axioms CovProof.mems_kids_nodup
#print axioms CovProof.glabels
#print axioms CovProof.gfields
#print axioms CovProof.sfields
#print axioms CovProof.SKidsAll

-- CovProof/Tree.lean: 2 theorems, 4 definitions
#print axioms CovProof.sealed_get
#print axioms CovProof.anchNode
#print axioms CovProof.jlow
#print axioms CovProof.jup
#print axioms CovProof.kids
#print axioms CovProof.treeNode

-- CovProof/Self.lean: 3 theorems, 2 definitions
#print axioms CovProof.flat_root_mem
#print axioms CovProof.flatWith_kid_mem
#print axioms CovProof.flat_kid_mem
#print axioms CovProof.gkids
#print axioms CovProof.selfWit

-- CovProof/Terms.lean: 9 theorems, 20 definitions
#print axioms CovProof.keep_there
#print axioms CovProof.keep_here
#print axioms CovProof.or_false_split
#print axioms CovProof.flat_of_unsealed
#print axioms CovProof.flatWith_of_unsealed
#print axioms CovProof.accO_some
#print axioms CovProof.freshTail
#print axioms CovProof.decs_ne
#print axioms CovProof.c3
#print axioms CovProof.castClaims
#print axioms CovProof.AccOK
#print axioms CovProof.pushTy
#print axioms CovProof.accO
#print axioms CovProof.stepOK
#print axioms CovProof.accDone
#print axioms CovProof.pathAppLet
#print axioms CovProof.appPathTy
#print axioms CovProof.appTmTy
#print axioms CovProof.projTmTy
#print axioms CovProof.objInvD
#print axioms CovProof.objSelf
#print axioms CovProof.objInvB
#print axioms CovProof.objAlloc
#print axioms CovProof.childSelf
#print axioms CovProof.trF1
#print axioms CovProof.trDefs
#print axioms CovProof.c1g
#print axioms CovProof.invTop
#print axioms CovProof.c1

-- CovProof/Instances.lean: 12 theorems, 4 definitions
#print axioms CovProof.Instances.cyc_img_safe
#print axioms CovProof.Instances.ret_img_safe
#print axioms CovProof.Instances.cyc_prog_safe
#print axioms CovProof.Instances.ret_prog_safe
#print axioms CovProof.Instances.cyc_tr
#print axioms CovProof.Instances.ret_tr
#print axioms CovProof.Instances.cyc_back
#print axioms CovProof.Instances.ret_back
#print axioms CovProof.Instances.cyc_e_eraseSkip
#print axioms CovProof.Instances.ret_e_eraseSkip
#print axioms CovProof.Instances.cyc_recovered
#print axioms CovProof.Instances.ret_recovered
#print axioms CovProof.Instances.cyc_img_typed
#print axioms CovProof.Instances.ret_img_typed
#print axioms CovProof.Instances.cyc_prog_typed
#print axioms CovProof.Instances.ret_prog_typed

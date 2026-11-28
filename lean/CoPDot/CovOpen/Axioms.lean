import CovOpen.ModuleTyped

/-!
# Axiom reports (GDOT-73)

Generated.  Every `theorem`, `def`, `abbrev`, `structure` and `inductive` line of the eleven new
modules of this project: 54 theorems and 257 definitions.  Among them the judgments of the
extended target and of the extended transcription, the seven marked families with their
forgetting maps and images, the inclusions with their equations, the invariant with its five
entry and binder obligations, every contract type, the structural inhabitants, the module
witness with the direct typing of its image, and the caller witness.  A contract type that is reported here is a **type**: the
report says which axioms its statement depends on, not that it is inhabited.  The copied
modules are reported by the copied `CovAndProof/Axioms.lean`, `CovAnd/Axioms.lean`,
`Bench/Axioms.lean`, `CovProof/Axioms.lean`, `Coverage/Axioms.lean` and
`CallLookup/Axioms.lean`, which are part of the default build through `CovAndProof`.
-/

-- CovOpen/Target.lean: 0 theorems, 16 definitions
#print axioms CovOpen.STyo
#print axioms CovOpen.SDefo
#print axioms CovOpen.SDefso
#print axioms CovOpen.SSubo
#print axioms CovOpen.sincl
#print axioms CovOpen.sinclDef
#print axioms CovOpen.sinclDefs
#print axioms CovOpen.sinclSub
#print axioms CovOpen.gincl
#print axioms CovOpen.ginclDef
#print axioms CovOpen.ginclDefs
#print axioms CovOpen.ginclSub
#print axioms CovOpen.fincl
#print axioms CovOpen.finclDef
#print axioms CovOpen.finclDefs
#print axioms CovOpen.finclSub

-- CovOpen/Raw.lean: 1 theorems, 17 definitions
#print axioms CovOpen.ReplStar.one
#print axioms CovOpen.PRepl
#print axioms CovOpen.TRepl
#print axioms CovOpen.DRepl
#print axioms CovOpen.ReplStar
#print axioms CovOpen.GPatho
#print axioms CovOpen.GSubo
#print axioms CovOpen.GTypo
#print axioms CovOpen.GDmsTyo
#print axioms CovOpen.GDmTyo
#print axioms CovOpen.rawPath
#print axioms CovOpen.rawSub
#print axioms CovOpen.rawTyp
#print axioms CovOpen.rawDms
#print axioms CovOpen.rawDm
#print axioms CovOpen.GPatho.up
#print axioms CovOpen.GPatho.upTo
#print axioms CovOpen.GPatho.sym

-- CovOpen/Inv.lean: 17 theorems, 25 definitions
#print axioms CovOpen.ext_here
#print axioms CovOpen.ext_there
#print axioms CovOpen.path_weaken_ext
#print axioms CovOpen.ty_weaken_ext
#print axioms CovOpen.weaken_of_unweaken
#print axioms CovOpen.lift_anchor
#print axioms CovOpen.map_none
#print axioms CovOpen.map_some
#print axioms CovOpen.weaken_and
#print axioms CovOpen.open_eqn
#print axioms CovOpen.open_anch
#print axioms CovOpen.lift_eqn
#print axioms CovOpen.lift_anch
#print axioms CovOpen.no_empty_fdefs
#print axioms CovOpen.open_lift_ty
#print axioms CovOpen.open_lift_defs
#print axioms CovOpen.ext_id
#print axioms CovOpen.Op
#print axioms CovOpen.Op.none
#print axioms CovOpen.Op.lift
#print axioms CovOpen.Op.opened
#print axioms CovOpen.ext
#print axioms CovOpen.InvΩ
#print axioms CovOpen.E0
#print axioms CovOpen.E1
#print axioms CovOpen.E2
#print axioms CovOpen.B1
#print axioms CovOpen.B2
#print axioms CovOpen.e0
#print axioms CovOpen.b2
#print axioms CovOpen.open_wit
#print axioms CovOpen.open_decl
#print axioms CovOpen.e1
#print axioms CovOpen.e2
#print axioms CovOpen.lift_wit
#print axioms CovOpen.lift_decl
#print axioms CovOpen.b1
#print axioms CovOpen.evidence_down
#print axioms CovOpen.evidence_member
#print axioms CovOpen.path_to_F
#print axioms CovOpen.path_of_F
#print axioms CovOpen.sub_to_F

-- CovOpen/Marked.lean: 0 theorems, 16 definitions
#print axioms CovOpen.IP
#print axioms CovOpen.IS
#print axioms CovOpen.ISp
#print axioms CovOpen.IF
#print axioms CovOpen.IMems
#print axioms CovOpen.F1o
#print axioms CovOpen.Memso
#print axioms CovOpen.F1otop
#print axioms CovOpen.selfSngl
#print axioms CovOpen.IP.forget
#print axioms CovOpen.IS.forget
#print axioms CovOpen.ISp.forget
#print axioms CovOpen.IF.forget
#print axioms CovOpen.IMems.forget
#print axioms CovOpen.F1o.forget
#print axioms CovOpen.Memso.forget

-- CovOpen/Image.lean: 0 theorems, 11 definitions
#print axioms CovOpen.IF.img
#print axioms CovOpen.IMems.decs
#print axioms CovOpen.IMems.prec
#print axioms CovOpen.IMems.defs
#print axioms CovOpen.Memso.decs
#print axioms CovOpen.Memso.prec
#print axioms CovOpen.F1o.img
#print axioms CovOpen.Memso.defs
#print axioms CovOpen.Memso.lit
#print axioms CovOpen.Memso.tree
#print axioms CovOpen.Memso.itree

-- CovOpen/Include.lean: 11 theorems, 3 definitions
#print axioms CovOpen.inclF1_img
#print axioms CovOpen.inclMems_img
#print axioms CovOpen.inclMems_decs
#print axioms CovOpen.inclMems_defs
#print axioms CovOpen.inclMems_prec
#print axioms CovOpen.inclMems_lit
#print axioms CovOpen.inclMems_tree
#print axioms CovOpen.inclMems_itree
#print axioms CovOpen.inclTop_img
#print axioms CovOpen.inclF1_forget
#print axioms CovOpen.inclMems_forget
#print axioms CovOpen.inclF1
#print axioms CovOpen.inclMems
#print axioms CovOpen.inclTop

-- CovOpen/Contracts.lean: 1 theorems, 43 definitions
#print axioms CovOpen.safeImage_of_styo
#print axioms CovOpen.TargetInclusion
#print axioms CovOpen.RawInclusion
#print axioms CovOpen.SourceFidelity
#print axioms CovOpen.Inclusion
#print axioms CovOpen.TElab
#print axioms CovOpen.TAdm
#print axioms CovOpen.TSafety
#print axioms CovOpen.TLift
#print axioms CovOpen.C1o
#print axioms CovOpen.C1go
#print axioms CovOpen.C1gOPo
#print axioms CovOpen.C1gOSo
#print axioms CovOpen.C1gNPo
#print axioms CovOpen.C1gNSo
#print axioms CovOpen.C1gJo
#print axioms CovOpen.C2o
#print axioms CovOpen.C2Ro
#print axioms CovOpen.R1o
#print axioms CovOpen.R2o
#print axioms CovOpen.R2₀o
#print axioms CovOpen.C3o
#print axioms CovOpen.IPFam
#print axioms CovOpen.ISFam
#print axioms CovOpen.IFFam
#print axioms CovOpen.IMFam
#print axioms CovOpen.MFam
#print axioms CovOpen.DefsJ
#print axioms CovOpen.C1gIP
#print axioms CovOpen.C1gIS
#print axioms CovOpen.C1gISp
#print axioms CovOpen.C1gIF
#print axioms CovOpen.WI
#print axioms CovOpen.C1gIM
#print axioms CovOpen.C1gM
#print axioms CovOpen.C1gIPo
#print axioms CovOpen.C1gISo
#print axioms CovOpen.C1gISpo
#print axioms CovOpen.C1gIFo
#print axioms CovOpen.WIo
#print axioms CovOpen.C1gIMo
#print axioms CovOpen.C1gMo
#print axioms CovOpen.Contracts
#print axioms CovOpen.CallerWitness

-- CovOpen/Module.lean: 6 theorems, 52 definitions
#print axioms CovOpen.Module.Γw_strip
#print axioms CovOpen.Module.D_mod_img
#print axioms CovOpen.Module.R_erase
#print axioms CovOpen.Module.modTr
#print axioms CovOpen.Module.modBack
#print axioms CovOpen.Module.modSafe
#print axioms CovOpen.Module.lTypes
#print axioms CovOpen.Module.lSymbols
#print axioms CovOpen.Module.lGet
#print axioms CovOpen.Module.lTpe
#print axioms CovOpen.Module.LType
#print axioms CovOpen.Module.LSymbol
#print axioms CovOpen.Module.TypeAt
#print axioms CovOpen.Module.SymAt
#print axioms CovOpen.Module.Vsym
#print axioms CovOpen.Module.TvAt
#print axioms CovOpen.Module.TwAt
#print axioms CovOpen.Module.TzAt
#print axioms CovOpen.Module.Tz
#print axioms CovOpen.Module.getBody
#print axioms CovOpen.Module.dw
#print axioms CovOpen.Module.dv
#print axioms CovOpen.Module.dz
#print axioms CovOpen.Module.srcE
#print axioms CovOpen.Module.R
#print axioms CovOpen.Module.Γw
#print axioms CovOpen.Module.Γw'
#print axioms CovOpen.Module.Γb
#print axioms CovOpen.Module.zB
#print axioms CovOpen.Module.wB
#print axioms CovOpen.Module.sB
#print axioms CovOpen.Module.Ωb
#print axioms CovOpen.Module.z_decl
#print axioms CovOpen.Module.zs_mu
#print axioms CovOpen.Module.zs_sym
#print axioms CovOpen.Module.s_later
#print axioms CovOpen.Module.s_tpe
#print axioms CovOpen.Module.type_repl
#print axioms CovOpen.Module.get_body
#print axioms CovOpen.Module.typMems
#print axioms CovOpen.Module.symMems
#print axioms CovOpen.Module.D_mod
#print axioms CovOpen.Module.D_mod_forget
#print axioms CovOpen.Module.tVsym
#print axioms CovOpen.Module.tTv
#print axioms CovOpen.Module.tTw
#print axioms CovOpen.Module.tTz
#print axioms CovOpen.Module.tdw
#print axioms CovOpen.Module.tdv
#print axioms CovOpen.Module.tdz
#print axioms CovOpen.Module.prog
#print axioms CovOpen.Module.ModWitness
#print axioms CovOpen.Module.modWitness
#print axioms CovOpen.Module.ModTyped
#print axioms CovOpen.Module.ModTr
#print axioms CovOpen.Module.ModBack
#print axioms CovOpen.Module.ModSafe
#print axioms CovOpen.Module.modTyped

-- CovOpen/Caller.lean: 3 theorems, 31 definitions
#print axioms CovOpen.Caller.o_anchor
#print axioms CovOpen.Caller.Γg_strip
#print axioms CovOpen.Caller.D_caller_img
#print axioms CovOpen.Caller.oB
#print axioms CovOpen.Caller.To
#print axioms CovOpen.Caller.dso
#print axioms CovOpen.Caller.Io
#print axioms CovOpen.Caller.o_leaf
#print axioms CovOpen.Caller.oMems
#print axioms CovOpen.Caller.TBg
#print axioms CovOpen.Caller.wC
#print axioms CovOpen.Caller.Twc
#print axioms CovOpen.Caller.Tzc
#print axioms CovOpen.Caller.dg
#print axioms CovOpen.Caller.dzc
#print axioms CovOpen.Caller.erevE
#print axioms CovOpen.Caller.Γg
#print axioms CovOpen.Caller.Γg'
#print axioms CovOpen.Caller.Ωf
#print axioms CovOpen.Caller.f_body
#print axioms CovOpen.Caller.a_body
#print axioms CovOpen.Caller.gMems
#print axioms CovOpen.Caller.erev_obj
#print axioms CovOpen.Caller.S1
#print axioms CovOpen.Caller.S2
#print axioms CovOpen.Caller.Thg
#print axioms CovOpen.Caller.Γo
#print axioms CovOpen.Caller.Γh
#print axioms CovOpen.Caller.callerE
#print axioms CovOpen.Caller.o_TB
#print axioms CovOpen.Caller.call
#print axioms CovOpen.Caller.D_caller
#print axioms CovOpen.Caller.D_caller_forget
#print axioms CovOpen.Caller.callerWitness

-- CovOpen/Instances.lean: 14 theorems, 20 definitions
#print axioms CovOpen.r1o
#print axioms CovOpen.r2o
#print axioms CovOpen.r2₀o
#print axioms CovOpen.D_list_o_img
#print axioms CovOpen.D_cyc_o_img
#print axioms CovOpen.D_ret_o_img
#print axioms CovOpen.D_list_o_result
#print axioms CovOpen.D_list_o_forget
#print axioms CovOpen.D_cyc_o_forget
#print axioms CovOpen.D_ret_o_forget
#print axioms CovOpen.listSafeO
#print axioms CovOpen.cycSafeO
#print axioms CovOpen.retSafeO
#print axioms CovOpen.image_strict
#print axioms CovOpen.targetInclusion
#print axioms CovOpen.rawInclusion
#print axioms CovOpen.sourceFidelity
#print axioms CovOpen.inclusion
#print axioms CovOpen.c1gOPo
#print axioms CovOpen.c1gOSo
#print axioms CovOpen.c1gNPo
#print axioms CovOpen.c1gNSo
#print axioms CovOpen.c1gJo
#print axioms CovOpen.D_list_o
#print axioms CovOpen.D_cyc_o
#print axioms CovOpen.D_ret_o
#print axioms CovOpen.list_typed_o
#print axioms CovOpen.cyc_typed_o
#print axioms CovOpen.ret_typed_o
#print axioms CovOpen.listTypedO
#print axioms CovOpen.cycTypedO
#print axioms CovOpen.retTypedO
#print axioms CovOpen.callerTypedO
#print axioms CovOpen.caller_typed_o

-- CovOpen/ModuleTyped.lean: 1 theorems, 23 definitions
#print axioms CovOpen.Module.R_erase_at
#print axioms CovOpen.Module.Gz
#print axioms CovOpen.Module.tSym1
#print axioms CovOpen.Module.tType2
#print axioms CovOpen.Module.tV2
#print axioms CovOpen.Module.tTvAt
#print axioms CovOpen.Module.zsym
#print axioms CovOpen.Module.get_typed
#print axioms CovOpen.Module.types_opened
#print axioms CovOpen.Module.root_defs
#print axioms CovOpen.Module.AwAt
#print axioms CovOpen.Module.AvAt
#print axioms CovOpen.Module.RzAt
#print axioms CovOpen.Module.S1
#print axioms CovOpen.Module.Gx
#print axioms CovOpen.Module.px
#print axioms CovOpen.Module.x_open
#print axioms CovOpen.Module.xt_open
#print axioms CovOpen.Module.xs_open
#print axioms CovOpen.Module.xt_abs
#print axioms CovOpen.Module.xs_abs
#print axioms CovOpen.Module.x_iface
#print axioms CovOpen.Module.prog_typed
#print axioms CovOpen.Module.prog_typed_closed

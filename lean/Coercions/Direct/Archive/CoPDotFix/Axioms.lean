import Coercions.Direct.Archive.CoPDotFix

/-!
# Constructive Axiom Audit for `CoPDotFix`

Every theorem in `CoPDotFix` (core, unions, `distL`, `unfoldFree`, `SourceFix`, `Runner`, and
all examples) must depend strictly on `[propext]` or `[propext, Quot.sound]` —
ZERO `Classical.choice`, ZERO `sorryAx`, ZERO custom axioms.
-/

-- Core & Subst
#print axioms CoPDotFix.AliasEq.reaches_node_iff
#print axioms CoPDotFix.AliasEq.node_eq
#print axioms CoPDotFix.CoTy.unfoldFix
#print axioms CoPDotFix.CoTy.psubst_one
#print axioms CoPDotFix.CoTy.esubst
#print axioms CoPDotFix.PathCoTy.esubst
#print axioms CoPDotFix.Repl.elab

-- Eval (unconditional EPoly termination, canonical forms including unions & distL, TyEq.toCo)
#print axioms CoPDotFix.polyLt_wf
#print axioms CoPDotFix.Step.wf
#print axioms CoPDotFix.VTy.no_bot
#print axioms CoPDotFix.VTy.canon_sngl
#print axioms CoPDotFix.VTy.canon_fld
#print axioms CoPDotFix.VTy.canon_all
#print axioms CoPDotFix.VTy.canon_typ
#print axioms CoPDotFix.VTy.canon_or
#print axioms CoPDotFix.VTy.canon_and_or
#print axioms CoPDotFix.EvTy.preservation
#print axioms CoPDotFix.EvTy.progress
#print axioms CoPDotFix.EvTy.eval
#print axioms CoPDotFix.PathCoTy.live
#print axioms CoPDotFix.TyEq.toCo

-- Term & Elab (full PDot.Source 33 rules + computable SubFix.elabCo)
#print axioms CoPDotFix.TypedTm.rename
#print axioms CoPDotFix.TypedTm.esubst
#print axioms CoPDotFix.elaboration
#print axioms CoPDotFix.SubFix.elabCo_typed
#print axioms CoPDotFix.SubFix.elab

-- Safety (direct Progress + Preservation + PathSafe + ExtRed on PDot.Source)
#print axioms CoPDotFix.StoreTy.path_safe
#print axioms CoPDotFix.peel_co_all
#print axioms CoPDotFix.TypedTm.step_or_nf
#print axioms CoPDotFix.TypedTm.reds_preservation
#print axioms CoPDotFix.TypedTm.safety
#print axioms CoPDotFix.TypedTm.ext_safety
#print axioms CoPDotFix.pdot_source_safety
#print axioms CoPDotFix.pdot_source_ext_safety

-- Unified cyclic + union source calculus (SourceFix) + ChurchBool + FlatOption + FlatList + UnionDist
#print axioms CoPDotFix.SourceFix.elaborationFix
#print axioms CoPDotFix.SourceFix.pdotfix_source_safety
#print axioms CoPDotFix.SourceFix.pdotfix_source_ext_safety
#print axioms CoPDotFix.SourceFix.embedding
#print axioms CoPDotFix.SourceFix.pdot_source_safety_via_fix
#print axioms CoPDotFix.SourceFix.ChurchBool.prog_typed
#print axioms CoPDotFix.SourceFix.ChurchBool.prog_safe
#print axioms CoPDotFix.SourceFix.ChurchBool.prog_ext_safe
#print axioms CoPDotFix.SourceFix.FlatOption.moduleFlat_typed
#print axioms CoPDotFix.SourceFix.FlatOption.prog_typed
#print axioms CoPDotFix.SourceFix.FlatOption.prog_safe
#print axioms CoPDotFix.SourceFix.FlatOption.prog_ext_safe
#print axioms CoPDotFix.SourceFix.FlatList.list_covariant
#print axioms CoPDotFix.SourceFix.FlatList.subNilFlat
#print axioms CoPDotFix.SourceFix.FlatList.subConsFlat
#print axioms CoPDotFix.SourceFix.FlatList.mod_pub_flat
#print axioms CoPDotFix.SourceFix.FlatList.moduleFlat_typed
#print axioms CoPDotFix.SourceFix.FlatList.prog_typed
#print axioms CoPDotFix.SourceFix.FlatList.prog_safe
#print axioms CoPDotFix.SourceFix.FlatList.prog_ext_safe
#print axioms CoPDotFix.SourceFix.UnionDist.prog_typed
#print axioms CoPDotFix.SourceFix.UnionDist.prog_safe
#print axioms CoPDotFix.SourceFix.UnionDist.prog_ext_safe

-- Computable runners & kernel-checked traces (Runner)
#print axioms CoPDotFix.Runner.LStep?_sound
#print axioms CoPDotFix.Runner.pathSafeB_sound
#print axioms CoPDotFix.Runner.Red?_sound
#print axioms CoPDotFix.Runner.run_sound
#print axioms CoPDotFix.Ev.step?_sound
#print axioms CoPDotFix.Ev.run_sound_ctx
#print axioms CoPDotFix.Runner.Traces.distL_left_star
#print axioms CoPDotFix.Runner.Traces.distL_right_star
#print axioms CoPDotFix.Runner.Traces.unfoldFree_star
#print axioms CoPDotFix.Runner.Traces.flatSomeGet_star
#print axioms CoPDotFix.Runner.Traces.flatListExport_run
#print axioms CoPDotFix.Runner.Traces.flatNilA_run
#print axioms CoPDotFix.Runner.Traces.flatNilA_star
#print axioms CoPDotFix.Runner.Traces.flatConsA_run
#print axioms CoPDotFix.Runner.Traces.flatConsA_star
#print axioms CoPDotFix.Runner.Traces.churchFix_run
#print axioms CoPDotFix.Runner.Traces.cyclicListCons_run
#print axioms CoPDotFix.Runner.Traces.churchBool_exec
#print axioms CoPDotFix.Runner.Traces.flatOption_exec
#print axioms CoPDotFix.Runner.Traces.flatList_exec
#print axioms CoPDotFix.Runner.Traces.flatList_head
#print axioms CoPDotFix.Runner.Traces.unionDist_exec
#print axioms CoPDotFix.Runner.Traces.E5_exec
#print axioms CoPDotFix.Runner.Traces.E7_exec
#print axioms CoPDotFix.Runner.Traces.E8_exec

-- Examples (E1-E8 + cyclic nested alias + Option + cyclic List + distR + unfoldFree)
#print axioms CoPDotFix.Examples.E1_safety
#print axioms CoPDotFix.Examples.E2_safety
#print axioms CoPDotFix.Examples.E3_compiler_safety
#print axioms CoPDotFix.Examples.E4_list_safety
#print axioms CoPDotFix.Examples.E5_singleton_safety
#print axioms CoPDotFix.Examples.E6_safety
#print axioms CoPDotFix.Examples.E7_safety
#print axioms CoPDotFix.Examples.E8_safety
#print axioms CoPDotFix.Examples.cyclic_nested_alias_sub
#print axioms CoPDotFix.Examples.cyclic_nested_alias_program_safe
#print axioms CoPDotFix.Examples.option_covariant_sub
#print axioms CoPDotFix.Examples.option_program_safe
#print axioms CoPDotFix.Examples.cyclic_list_covariant_sub
#print axioms CoPDotFix.Examples.cyclic_list_program_safe
#print axioms CoPDotFix.Examples.union_distR_typed
#print axioms CoPDotFix.Examples.unfoldFree_typed

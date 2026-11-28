import Coercions.CoPDotFix.Examples

/-!
# Constructive Axiom Audit for `CoPDotFix`

Every theorem in `CoPDotFix` must depend strictly on `[propext]` or `[propext, Quot.sound]` —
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

-- Eval (termination, canonical forms, PathCoTy.live, TyEq.toCo)
#print axioms CoPDotFix.polyLt_wf
#print axioms CoPDotFix.Step.wf
#print axioms CoPDotFix.VTy.no_bot
#print axioms CoPDotFix.VTy.canon_sngl
#print axioms CoPDotFix.VTy.canon_fld
#print axioms CoPDotFix.VTy.canon_all
#print axioms CoPDotFix.VTy.canon_typ
#print axioms CoPDotFix.VTy.canon_or
#print axioms CoPDotFix.EvTy.preservation
#print axioms CoPDotFix.EvTy.progress
#print axioms CoPDotFix.EvTy.eval
#print axioms CoPDotFix.PathCoTy.live
#print axioms CoPDotFix.TyEq.toCo

-- Term & Elab (full PDot.Source 33 rules + cyclic SubFix)
#print axioms CoPDotFix.TypedTm.rename
#print axioms CoPDotFix.TypedTm.esubst
#print axioms CoPDotFix.elaboration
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

-- Examples (E1-E8 + cyclic nested alias pDOT program)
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
#print axioms CoPDotFix.Examples.cyclic_list_width_subFix
#print axioms CoPDotFix.Examples.cyclic_list_program_safe

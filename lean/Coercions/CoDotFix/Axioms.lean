import Coercions.CoDotFix

/-!
# Axiom audit of `CoDotFix`

Run `lake env lean lean/Coercions/CoDotFix/Axioms.lean`.
Every theorem in `CoDotFix` depends **at most on `propext` and `Quot.sound`**
(zero `Classical.choice`, zero `sorryAx`). This module is not imported by `Coercions.CoDotFix`.
-/

/-! ## `Subst.lean` -/
#print axioms CoDotFix.CoTy.anySubject
#print axioms CoDotFix.CoTy.rename
#print axioms CoDotFix.CoTy.crename
#print axioms CoDotFix.CoTy.csubstCo
#print axioms CoDotFix.CoTy.unfoldFix
#print axioms CoDotFix.CoTy.csubst
#print axioms CoDotFix.CoSub.inst_ok
#print axioms CoDotFix.CoSub.instBare_ok
#print axioms CoDotFix.CoSub.narrow_ok

/-! ## `Eval.lean` -/
#print axioms CoDotFix.Step.lex_lt
#print axioms CoDotFix.Step.wf
#print axioms CoDotFix.VTy.no_bot
#print axioms CoDotFix.VTy.canon_fld
#print axioms CoDotFix.VTy.canon_all
#print axioms CoDotFix.VTy.canon_typ
#print axioms CoDotFix.EvTy.preservation
#print axioms CoDotFix.EvTy.progress
#print axioms CoDotFix.EvTy.eval

/-! ## `Elimination.lean` -/
#print axioms CoDotFix.sel_step_wrapper
#print axioms CoDotFix.app_step_wrapper

/-! ## `Term.lean` -/
#print axioms CoDotFix.Typed.rename
#print axioms CoDotFix.Typed.csubst
#print axioms CoDotFix.Typed.inst
#print axioms CoDotFix.Typed.instBare
#print axioms CoDotFix.Typed.letRef
#print axioms CoDotFix.Typed.alloc
#print axioms CoDotFix.Typed.defs_record
#print axioms CoDotFix.Typed.defs_field

/-! ## `Machine.lean` & `Admin.lean` -/
#print axioms CoDotFix.StoreTy.wf
#print axioms CoDotFix.StoreTy.defines
#print axioms CoDotFix.State.Ok.init
#print axioms CoDotFix.State.Ok.step
#print axioms CoDotFix.State.Ok.progress
#print axioms CoDotFix.safety
#print axioms CoDotFix.MStep.split
#print axioms CoDotFix.AStep.adm_lt
#print axioms CoDotFix.AStep.wf

/-! ## `Elab.lean`, `Bridge.lean`, & `WadlerFest.lean` -/
#print axioms CoDotFix.elab_sub
#print axioms CoDotFix.elab_tm
#print axioms CoDotFix.elaboration
#print axioms CoDotFix.SubFix.elab
#print axioms CoDotFix.normalize
#print axioms CoDotFix.lift_step
#print axioms CoDotFix.erase_not_stuck
#print axioms CoDotFix.source_reach
#print axioms CoDotFix.source_safety
#print axioms CoDotFixSafety.dot_safety
#print axioms WadlerFest.codotfix_safety
#print axioms WadlerFest.Retained.codotfix_safety
#print axioms WadlerFest.Sorted.codotfix_safety

/-! ## `SourceFix.lean` -/
#print axioms CoDotFix.elab_tm_fix
#print axioms CoDotFix.dot_safety_fix
#print axioms CoDotFix.ChurchBoolSource.prog_typed
#print axioms CoDotFix.ChurchBoolSource.prog_safe

/-! ## `Examples.lean` -/
#print axioms CoDotFix.ChurchBool.c_in1_typed
#print axioms CoDotFix.ChurchBool.c_in1_source
#print axioms CoDotFix.ChurchBool.c_pub_typed
#print axioms CoDotFix.ChurchBool.run_inject
#print axioms CoDotFix.ChurchBool.run_project
#print axioms CoDotFix.ChurchBool.run_via_pub
#print axioms CoDotFix.ChurchBool.counterexample_blocked
#print axioms CoDotFix.ChurchBoolProg.prog_typed
#print axioms CoDotFix.ChurchBoolProg.prog_safe
#print axioms CoDotFix.MutualObjects.c_A_typed
#print axioms CoDotFix.MutualObjects.c_B_typed
#print axioms CoDotFix.ContravariantCycle.c_self_typed
#print axioms CoDotFix.ContravariantCycle.enter_A

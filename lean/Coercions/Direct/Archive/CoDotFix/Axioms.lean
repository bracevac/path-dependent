import Coercions.Direct.Archive.CoDotFix

/-!
# Axiom audit of `CoDotFix` (Tier 2 + `SourceFix` + Benchmarks)

Run `lake env lean lean/Coercions/Direct/CoDotFix/Axioms.lean`.
Every theorem depends **at most on `propext` and `Quot.sound`**
(zero `Classical.choice`, zero `sorryAx`). This module is not imported by `Coercions.Direct.CoDotFix`.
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

/-! ## `Elab.lean`, `Bridge.lean`, `WadlerFest.lean`, & `SourceFix.lean` -/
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
#print axioms CoDotFix.elab_tm_fix
#print axioms CoDotFix.dot_safety_fix
#print axioms CoDotFix.ChurchBoolSource.prog_typed
#print axioms CoDotFix.ChurchBoolSource.prog_safe

/-! ## `Examples.lean`, `Run.lean`, & `Tier2Examples.lean` -/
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
#print axioms CoDotFix.ContravariantCycle.c_self_rejected
#print axioms CoDotFix.ContravariantCycle.c_self2_typed
#print axioms CoDotFix.ContravariantCycle.enter_A
#print axioms CoDotFix.Ev.step?_sound
#print axioms CoDotFix.State.step?_sound
#print axioms CoDotFix.State.run_sound
#print axioms CoDotFix.RunSmoke.prog_runs
#print axioms CoDotFix.SelfAlias.cin_typed
#print axioms CoDotFix.SelfAlias.cpub_typed
#print axioms CoDotFix.SelfAlias.module_typed
#print axioms CoDotFix.SelfAlias.E_eval
#print axioms CoDotFix.SelfAlias.E_mid_sealed
#print axioms CoDotFix.AliasChain.cin2_typed
#print axioms CoDotFix.AliasChain.E_eval
#print axioms CoDotFix.AliasChain.up_other_label
#print axioms CoDotFix.AliasChain.up_same_label

/-! ## `Benchmarks/` (`BoolModule`, `Figure2`, `OptionList`) -/
#print axioms CoDotFix.BoolModule.modPub_typed
#print axioms CoDotFix.BoolModule.progA_safe
#print axioms CoDotFix.BoolModule.progB_safe
#print axioms CoDotFix.BoolModule.progA_returns_a
#print axioms CoDotFix.BoolModule.progB_returns_b
#print axioms CoDotFix.Gauntlet.Figure2.module_typed
#print axioms CoDotFix.Gauntlet.Figure2.prog_safe
#print axioms CoDotFix.Gauntlet.OptionList.Opt.module_typed
#print axioms CoDotFix.Gauntlet.OptionList.Opt.prog_safe
#print axioms CoDotFix.Gauntlet.OptionList.Opt.export2_no_cofree
#print axioms CoDotFix.Gauntlet.OptionList.Lst.module_typed
#print axioms CoDotFix.Gauntlet.OptionList.Lst.prog_safe
#print axioms CoDotFix.Gauntlet.OptionList.Lst.export2_no_cofree

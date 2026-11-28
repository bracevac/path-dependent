import AllocDecomp.Checks
import AllocDecomp.Next
import AllocDecomp.Record
import AllocSubst.Instances
import AllocSubst.Paths
import AllocSubst.Subst
import CallDecomp.Checks
import CallDecomp.Narrow
import CallDecomp.Next
import CallDecomp.Output
import CallParts.Checks
import CallParts.Instances
import CallParts.Parts
import ClassSubst.Boundary
import ClassSubst.Image
import ClassSubst.Lifted
import ClassSubst.Param
import ClassSubst.Syntax
import ClassSubst.Transport
import ConditionalStep.Checks
import ConditionalStep.Ready
import ConditionalStep.Step
import ConditionalStep.Terminal
import DeclCall.Boundary
import DeclCall.Call
import DeclCall.Chain
import DeclSub.Bounds
import DeclSub.Include
import DeclSub.Param
import FnAlloc.Alloc
import FnAlloc.Chain
import FnAlloc.Spine
import FnCompare.Boundary
import FnCompare.Call
import FnCompare.Instances
import FnStore.Apply
import FnStore.Entry
import FnStore.Instances
import InitCompare.Checks
import InitCompare.Families
import InitCompare.Record
import LetAlloc.Alloc
import LetAlloc.Boundary
import LetAlloc.Chain
import LetDecomp.Boundary
import LetDecomp.Chain
import LetDecomp.Families
import LetDecomp.Policy
import LetDecomp.Split
import LetFrames.Boundary
import LetFrames.Chain
import LetFrames.Families
import LetFrames.Frames
import LetInit.Boundary
import LetInit.Chain
import LetInit.Outer
import ListIface.Bool
import ListIface.Client
import ListIface.Module
import ListIface.Run
import ListIface.Syntax
import LocSeals.Finite
import LocSeals.Opening
import LocSeals.Witness
import NestedMachine.Candidate
import NestedRel.Factory
import NestedRel.Nested
import NestedStore.Candidate
import NestedStore.Collect
import NestedStore.Exact
import NestedStore.Meta
import NestedStore.Store
import NestedStore.Subst
import NestedValues.NoClaim
import OpenedAlloc.Caller
import OpenedAlloc.Elab
import OpenedAlloc.Old
import OpenedAlloc.Rules
import OpenedFragment.Clause
import OpenedFragment.Elab
import OpenedFragment.Instances
import OpenedFragment.Source
import OpenedPilot.Counter
import OpenedPilot.Instance
import OpenedPilot.Reskel
import OpenedPilot.Rule
import OpenedPilot.Sealed
import OpenedRec.Closure
import OpenedRec.Elab
import OpenedRec.Examples
import OpenedRec.Rules
import OpenedSubst.Instances
import OpenedSubst.Paths
import OpenedSubst.Subst
import OuterStore.Canon
import OuterStore.Defs
import OuterStore.Instances
import OuterStore.Lookup
import OuterStore.Store
import OuterStore.Structure
import PathDecomp.Checks
import PathDecomp.Output
import PathDecomp.Subst
import PathLet.Bind
import PathLet.Boundary
import PathLet.Chain
import PreciseSel.Canon
import PreciseSel.Claims
import PreciseSel.Controls
import PreciseSel.Meaning
import PublicClaim.Control
import PublicClaim.Cyclic
import PublicClaim.Mode
import PublicClaim.Model
import PublicClaim.Run
import ReachElab.Annot
import ReachElab.Bridge
import ReachElab.Run
import ReachSubst.Closed
import ReachSubst.Control
import ReachSubst.General
import ReachSubst.Reached
import ReachSubst.Trace
import RelBounds.Counter
import RelBounds.Family
import RelBounds.Instances
import RelBounds.Narrow
import RelBounds.Open
import RelBounds.Two
import ResultCore.Candidate
import ResultCore.OlderTarget
import ResultCore.Target
import ResultSource.Candidate
import ResultSource.Lifted
import ResultSource.Pilot
import ReturnedDecomp.Checks
import ReturnedDecomp.Compose
import ReturnedDecomp.Next
import ReturnedDecomp.Plugged
import RuleAudit.Erasure
import RuleAudit.Limits
import RuleAudit.Packaging
import SealPaths.Alloc
import SealPaths.Rank
import SealSource.Coverage
import SealSource.Elab
import SealSource.Fresh
import SealSource.Plain
import SealSource.Rules
import SealStore.Static
import SealStore.Tables
import SelfAlloc.Checks
import SelfAlloc.Transport
import SrcSubst.Checks
import SrcSubst.Subst
import SrcWeaken.Checks
import SrcWeaken.Derived
import SrcWeaken.Rename
import StoppedBase.Boundary
import StoppedBase.Chain
import StoppedBase.Classify
import StoppedBase.Extract
import StoppedBase.Families
import SubAlloc.Alloc
import SubAlloc.Boundary
import SubAlloc.Chain
import SubCall.Boundary
import SubCall.Calls
import SubCall.Chain
import SubCall.Wraps
import SubstBoundary.Checks
import SubstBoundary.Instance
import SubstBoundary.JSound
import SubstBoundary.Model
import SubstBoundary.Negative
import SubstBoundary.Sound
import SubstBoundary.Trees
import SubstBoundary.Values
import TermClass.Boundary
import TermClass.Class
import TermClass.Subst
import TermClass.Suffix
import TermSubst.Candidate
import TermSubst.Checks
import TermSubst.PDot
import TermSubst.Sep
import TermSubst.Terms
import TermSubst.Trees
import TermWeaken.Checks
import TermWeaken.Derived
import TermWeaken.PDot
import TermWeaken.Terms
import TermWeaken.Trees
import CoPDotProbe.Conversion
import CoPDotProbe.Relation
import CoPDotAnn.Annotation
import CoPDotAnn.Evidence
import CoPDotAnn.Occurs
import CoPDotAnn.Reskel
import CoPDotAnn.Terms
import CoPDotAnn.Typing
import CoPDotEval.Backed
import CoPDotEval.Canon
import CoPDotEval.CoInv
import CoPDotEval.Eval
import CoPDotEval.Local
import CoPDotEval.Lookup
import CoPDotEval.Measure
import CoPDotEval.Normal
import CoPDotEval.Resolution
import CoPDotEval.Safety
import CoPDotEval.Seals
import CoPDotEval.Shape
import CoPDotEval.Views
import CoPDotStore.Binding
import CoPDotStore.Corollaries
import CoPDotStore.CtxRename
import CoPDotStore.Instantiate
import CoPDotStore.Open
import CoPDotStore.Renaming
import CoPDotStore.SourceLookup
import CoPDotStore.Store
import CoPDotStore.Substitution
import CoPDotMach.Admin
import CoPDotMach.Erase
import CoPDotMach.Machine
import CoPDotMach.Raw
import CoPDotMach.Runtime
import CoPDotMach.Tools
import CoPDotBridge.Lift
import CallLookup.Lookup
import CallLookup.Checks

/-!
# Axiom reports

Generated.  Part 1: every `theorem` line of every non-vendored module of this project, the copied
ones included.  Part 2: every `def`, `abbrev`, `structure` and `inductive` line of every
non-vendored module: among them the accepted source judgments, the pilot judgments, the four
judgments of the fragment, the four outer judgments, the typing of stores and the meaning of
types (inductive types and predicates), the four mutual predicates on derivations of the
declaration class, the rows of the image condition and the condition on a family of images,
the recursive certificate of a term typing, the certificate of the function entries of a
store and the extraction of the entry of a function variable, the class of function-path
typings that are the variable rule under subsumptions by reflexivity, the condition that a
call is at the declared function type of its variable with the output derivation of such a
call, the form of a call through one comparison of function types with the transported body
and the output derivation of such a call, the sequences of comparisons around a typing, the
parts of a typing of an application and the outputs of a call under subsumptions, the
weakened sequence of comparisons and the record of the store extension at a function value
under subsumptions, the output of a let of a path with its wrapped form, the output of a
step inside a let initializer with its three instances, the continuation premise weakened
below its binder and the output of an allocation inside a let initializer, and, in this
finite stacks of let frames with their operations on terms and on typings, their
certificate, the stack weakened once and the output of an allocation under a stack, and,
in this project, the stopping policy on terms with the focus, the peeled continuations and
their count, the result of a decomposition with its transport and its three operations,
the structural function that computes the frames and the base of a derivation and the
base typing at a named term, and, in this project, the views of a typing of a let and of
a typing of a value with the structural functions that compute them, the parts of a
certified let and of a function value, the forms of a certified stopped base with the
classification, the parts of a computed base and the output of a path binding at parts,
and, in this project, the comparison composed from a list of comparisons, the record of
the store extension as a function of the inversion of a value typing, the record at a
function value under comparisons and the derivations of its four checks, the type of the
supported cases at a computed base, the record of a certified typing of the target of a
step with its transport and its two shapes, the function that returns that record from a
supported case and a step, the witnesses and returned records of its examples, the
concatenation of two stacks and the frame below a stack, the view of a
stack from its first frame with the function that computes it and the stack that a view
presents, a decomposition with one more wrapped frame and under further frames, the
decomposition of a result that is not followed and of any typing plugged into a stack,
the witnesses for a returned record with their transports, the parts at a base typing,
the witnesses from the located conditions, the conditions located by the view of a stack,
the transport of data over a base and of a witness along equal bases, the witnesses, the
stack and the input of its examples, the continuation premise, the
list of comparisons, the stack and the decomposition along a substitution with its data,
a decomposition and a list of comparisons moved along an equation of a type, the second
list of comparisons after the first, a list of comparisons around a decomposition, the
decomposition of the output of a let of a path from its continuation premise, the
transports between the witnesses for that output, for the substituted base typing and for
the returned record, the terms, the premises, the frames, the input, the output and the
witnesses of its examples, a decomposition at an equal term and
along the accepted narrowing, the decompositions of the two call outputs from the stored
function body, the transports of witnesses at a located base, for a stored body with
computed frames and for the returned records of the two call cases, the store, the
stored body, the premises, the calls, the outputs, the records and the witnesses of its
examples, the weakened composed comparison of an allocation, the
decomposition of the continuation of the accepted record from its continuation premise,
the transports of witnesses at equal records, at the narrowed base typing and for the
returned record of the allocation case, the comparisons, the premises, the frames,
the input, the returned continuation, the record and the witnesses of its examples,
a list of comparisons moved along an equation of its first type,
the parts of a call typing at an equal type, at equal paths and an equal type, along a
substitution with its data and along the accepted narrowing, the number of subsumptions
at the root of a typing, the wrapped call and the comparison of the narrowing of its
examples, and, in this project, the function type of the parts of a call typing, the
substituted typing at the variable that is the image of its function variable, and the
witnesses, the path, the calls and the path typing of the examples (definitions of data).
The non-vendored modules of this project have two declarations of another kind: two instances
without a name, the decidability of `Avoids` for coercions and for evidence
(`probe2/CoPDotAnn/Occurs.lean`).  They have no line here.  There is no macro, notation,
class, opaque constant or axiom declaration in these
modules.
-/

-- Part 1: theorems

-- AllocDecomp/Checks.lean
#print axioms AllocDecomp.aRecord
#print axioms AllocDecomp.aCompose
#print axioms AllocDecomp.aCont_split
#print axioms AllocDecomp.aCont_stop
#print axioms AllocDecomp.out1_under
#print axioms AllocDecomp.pRecord
#print axioms AllocDecomp.pBaseCont_narrow
#print axioms AllocDecomp.pBaseCont_split
#print axioms AllocDecomp.pBaseCont_stop
#print axioms AllocDecomp.outO_term
#print axioms AllocDecomp.outO_cond
#print axioms AllocDecomp.o_alloc
#print axioms AllocDecomp.selCompose
#print axioms AllocDecomp.selOut_split
#print axioms AllocDecomp.selOut_stop
#print axioms AllocDecomp.sel_alloc
#print axioms AllocDecomp.ctlOut_split
#print axioms AllocDecomp.ctlOut_stop
#print axioms AllocDecomp.ctl_alloc
#print axioms AllocDecomp.mRecord
#print axioms AllocDecomp.mCompose
#print axioms AllocDecomp.mCont_split
#print axioms AllocDecomp.mOut_split
#print axioms AllocDecomp.mNarrow_here
#print axioms AllocDecomp.mOut_form
#print axioms AllocDecomp.mOut_plug
#print axioms AllocDecomp.mOut_depth
#print axioms AllocDecomp.mInit_tm
#print axioms AllocDecomp.mCont_tm
#print axioms AllocDecomp.mIn_tm
#print axioms AllocDecomp.mStep
#print axioms AllocDecomp.outM_under
#print axioms AllocDecomp.gM_declared
#print axioms AllocDecomp.mBase_base

-- AllocDecomp/Next.lean
#print axioms AllocDecomp.record_cont_tm
#print axioms AllocDecomp.record_plug_tm
#print axioms AllocDecomp.record_plugSplit
#print axioms AllocDecomp.initAlloc_split_follow
#print axioms AllocDecomp.initAlloc_split_nil
#print axioms AllocDecomp.initAlloc_split_cons
#print axioms AllocDecomp.alloc_base_tm
#print axioms AllocDecomp.stepOut_letFn_alloc
#print axioms AllocDecomp.stepOut_letFn_under
#print axioms AllocDecomp.stepOut_letFn_term
#print axioms AllocDecomp.alloc_out_tm
#print axioms AllocDecomp.alloc_cont_tm
#print axioms AllocDecomp.alloc_init_tm
#print axioms AllocDecomp.alloc_init_plug_tm
#print axioms AllocDecomp.next_alloc_path

-- AllocDecomp/Record.lean
#print axioms AllocDecomp.initAlloc_W
#print axioms AllocDecomp.initAlloc_N
#print axioms AllocDecomp.initAlloc_store
#print axioms AllocDecomp.initAlloc_cont
#print axioms AllocDecomp.split_alloc_narrow
#print axioms AllocDecomp.split_initAlloc_cont
#print axioms AllocDecomp.allocSplit_plug
#print axioms AllocDecomp.allocSplit_stopped
#print axioms AllocDecomp.alloc_narrow_pos
#print axioms AllocDecomp.allocSplit_frames
#print axioms AllocDecomp.allocSplit_snoc
#print axioms AllocDecomp.record_cont_split
#print axioms AllocDecomp.record_W
#print axioms AllocDecomp.record_N
#print axioms AllocDecomp.record_store
#print axioms AllocDecomp.record_cont
#print axioms AllocDecomp.split_letVal_init
#print axioms AllocDecomp.split_xinit_cont

-- AllocSubst/Instances.lean
#print axioms AllocSubst.call_gsubst
#print axioms AllocSubst.red_gsubst_elab
#print axioms AllocSubst.eL_subst_eq
#print axioms AllocSubst.ML_subst_eq
#print axioms AllocSubst.eLo_elab
#print axioms AllocSubst.eL_root_tree
#print axioms AllocSubst.gsubst_claims

-- AllocSubst/Paths.lean

-- AllocSubst/Subst.lean

-- CallDecomp/Checks.lean
#print axioms CallDecomp.aPath_split
#print axioms CallDecomp.aPath_stop
#print axioms CallDecomp.out2_term
#print axioms CallDecomp.ffOut_split
#print axioms CallDecomp.ffOut_stop
#print axioms CallDecomp.outFF_term
#print axioms CallDecomp.ovD_split
#print axioms CallDecomp.ovC_split
#print axioms CallDecomp.ov_stops
#print axioms CallDecomp.ov_splits_ne
#print axioms CallDecomp.stK_fn
#print axioms CallDecomp.gK_declared
#print axioms CallDecomp.kTmW_form
#print axioms CallDecomp.kStored_eq
#print axioms CallDecomp.kStored_split
#print axioms CallDecomp.kStored_not_stopped
#print axioms CallDecomp.kOutD_split
#print axioms CallDecomp.kOutD_form
#print axioms CallDecomp.kOutD_plug
#print axioms CallDecomp.kOutC_split
#print axioms CallDecomp.kNarrow_here
#print axioms CallDecomp.kOutC_form
#print axioms CallDecomp.kOutC_plug
#print axioms CallDecomp.kOuts_ne
#print axioms CallDecomp.kArg_img
#print axioms CallDecomp.kCallD_tm
#print axioms CallDecomp.kStep
#print axioms CallDecomp.outKD_under
#print axioms CallDecomp.kCallC_tm
#print axioms CallDecomp.outKC_under
#print axioms CallDecomp.hK_declared
#print axioms CallDecomp.kBaseD_base
#print axioms CallDecomp.kBaseC_base

-- CallDecomp/Narrow.lean
#print axioms CallDecomp.reterm_rfl
#print axioms CallDecomp.reterm_T
#print axioms CallDecomp.reterm_base
#print axioms CallDecomp.reterm_typing
#print axioms CallDecomp.reterm_frames
#print axioms CallDecomp.reterm_plug
#print axioms CallDecomp.gtm_cast_heq2
#print axioms CallDecomp.gtm_cast_gretype
#print axioms CallDecomp.split_gtm_cast
#print axioms CallDecomp.sb_gty_heq
#print axioms CallDecomp.depth_pos_of_not_stopped
#print axioms CallDecomp.follow_of_not_stopped
#print axioms CallDecomp.split_pos
#print axioms CallDecomp.gnarrowCore_def
#print axioms CallDecomp.gnarrow_def
#print axioms CallDecomp.gctx_narrow_here
#print axioms CallDecomp.gctx_narrow_there
#print axioms CallDecomp.split_gnarrowCore
#print axioms CallDecomp.split_gnarrow
#print axioms CallDecomp.narrow_T
#print axioms CallDecomp.narrow_base
#print axioms CallDecomp.narrow_typing
#print axioms CallDecomp.narrow_depth
#print axioms CallDecomp.narrow_plug
#print axioms CallDecomp.split_narrow_plug
#print axioms CallDecomp.narrow_stop
#print axioms CallDecomp.narrow_snoc

-- CallDecomp/Next.lean
#print axioms CallDecomp.base_tm_of
#print axioms CallDecomp.decl_base_tm
#print axioms CallDecomp.cmp_base_tm
#print axioms CallDecomp.stepOut_decl_under
#print axioms CallDecomp.stepOut_decl_term
#print axioms CallDecomp.decl_out_tm
#print axioms CallDecomp.stepOut_cmp_under
#print axioms CallDecomp.stepOut_cmp_term
#print axioms CallDecomp.cmp_out_tm

-- CallDecomp/Output.lean
#print axioms CallDecomp.appOut_def
#print axioms CallDecomp.declOut_def
#print axioms CallDecomp.declWrapOut_def
#print axioms CallDecomp.declPartsOut_def
#print axioms CallDecomp.cmpWrapOut_def
#print axioms CallDecomp.split_appOut
#print axioms CallDecomp.split_declWrapOut
#print axioms CallDecomp.split_declPartsOut
#print axioms CallDecomp.declSplit_plug
#print axioms CallDecomp.declSplit_stopped
#print axioms CallDecomp.declSplit_frames
#print axioms CallDecomp.split_cmpBody
#print axioms CallDecomp.split_cmpOut
#print axioms CallDecomp.split_cmpWrapOut
#print axioms CallDecomp.cmpSplit_plug
#print axioms CallDecomp.cmpSplit_stopped
#print axioms CallDecomp.cmpBody_pos
#print axioms CallDecomp.cmpSplit_frames

-- CallParts/Checks.lean
#print axioms CallParts.kInit_parts
#print axioms CallParts.kB_parts
#print axioms CallParts.kB_form
#print axioms CallParts.kB_arg
#print axioms CallParts.kB_length
#print axioms CallParts.kB_plug
#print axioms CallParts.kW_parts
#print axioms CallParts.kW_form
#print axioms CallParts.kD_parts
#print axioms CallParts.kD_form
#print axioms CallParts.kD_plug
#print axioms CallParts.kC_parts
#print axioms CallParts.kN_form
#print axioms CallParts.kC_form
#print axioms CallParts.kC_plug
#print axioms CallParts.kD_arg_subs
#print axioms CallParts.kC_arg_subs
#print axioms CallParts.kDC_args_ne
#print axioms CallParts.mInit_parts
#print axioms CallParts.mN_parts
#print axioms CallParts.mN_form
#print axioms CallParts.mN_cmp
#print axioms CallParts.mN_plug
#print axioms CallParts.ov_parts
#print axioms CallParts.ovW_parts
#print axioms CallParts.ovN_parts
#print axioms CallParts.ovN_outer
#print axioms CallParts.ovN_form
#print axioms CallParts.ovN_length
#print axioms CallParts.ovN_plug
#print axioms CallParts.ov_kept

-- CallParts/Instances.lean
#print axioms CallParts.sb_var
#print axioms CallParts.appParts_gsubst
#print axioms CallParts.appParts_gsubst_plug
#print axioms CallParts.one_cons_here
#print axioms CallParts.one_cons_there
#print axioms CallParts.idS_lift
#print axioms CallParts.ty_id_lift
#print axioms CallParts.appParts_gnarrowCore
#print axioms CallParts.appParts_gnarrow
#print axioms CallParts.parts_narrow_dom
#print axioms CallParts.parts_narrow_res
#print axioms CallParts.parts_narrow_dom_eq
#print axioms CallParts.parts_narrow_res_eq
#print axioms CallParts.parts_narrow_fn_sb
#print axioms CallParts.parts_narrow_fn
#print axioms CallParts.parts_narrow_arg_sb
#print axioms CallParts.parts_narrow_arg
#print axioms CallParts.parts_narrow_wraps
#print axioms CallParts.parts_narrow_length
#print axioms CallParts.parts_narrow_typing
#print axioms CallParts.appParts_gnarrowCore_plug
#print axioms CallParts.sb_var_narrow_here
#print axioms CallParts.sb_var_narrow_there
#print axioms CallParts.appParts_gsubst_gnarrow
#print axioms CallParts.appParts_gsubst_gnarrow_plug

-- CallParts/Parts.lean
#print axioms CallParts.restart_rfl
#print axioms CallParts.restart_heq
#print axioms CallParts.restart_nil
#print axioms CallParts.restart_snoc
#print axioms CallParts.restart_length
#print axioms CallParts.restart_app
#print axioms CallParts.retype_app
#print axioms CallParts.retype_length
#print axioms CallParts.retype_wraps_heq
#print axioms CallParts.parts_retype_rfl
#print axioms CallParts.appParts_gretype
#print axioms CallParts.parts_retype_typing
#print axioms CallParts.parts_cast_rfl
#print axioms CallParts.appParts_gtm_cast
#print axioms CallParts.parts_cast_dom
#print axioms CallParts.parts_cast_res
#print axioms CallParts.parts_cast_fn
#print axioms CallParts.parts_cast_arg
#print axioms CallParts.parts_cast_length
#print axioms CallParts.parts_cast_wraps
#print axioms CallParts.parts_cast_typing
#print axioms CallParts.sb_app
#print axioms CallParts.parts_sb_dom
#print axioms CallParts.parts_sb_res
#print axioms CallParts.parts_sb_fn
#print axioms CallParts.parts_sb_arg
#print axioms CallParts.parts_sb_wraps
#print axioms CallParts.parts_sb_wraps_heq
#print axioms CallParts.sbWraps_length
#print axioms CallParts.parts_sb_length
#print axioms CallParts.parts_sb_nil
#print axioms CallParts.parts_sb_snoc
#print axioms CallParts.parts_sb_typing
#print axioms CallParts.appParts_sb_typing
#print axioms CallParts.appParts_sb
#print axioms CallParts.appParts_sb_plug
#print axioms CallParts.appParts_sb_app
#print axioms CallParts.appParts_sb_sub

-- ClassSubst/Boundary.lean
#print axioms ClassSubst.xRead_prec
#print axioms ClassSubst.xRead_decl
#print axioms ClassSubst.xRead_out
#print axioms ClassSubst.xRead_not_prec
#print axioms ClassSubst.one_cons_dclTy
#print axioms ClassSubst.cMu_dcl
#print axioms ClassSubst.oVar_img
#print axioms ClassSubst.cMu_prec_image
#print axioms ClassSubst.oRefl_dclTy
#print axioms ClassSubst.oRefl_not_prec
#print axioms ClassSubst.oRefl_family
#print axioms ClassSubst.cMu_out
#print axioms ClassSubst.cMu_fails
#print axioms ClassSubst.dclTy_only_fails_mu
#print axioms ClassSubst.cTyp_dcl
#print axioms ClassSubst.cTyp_holds
#print axioms ClassSubst.oTrans_dclTy
#print axioms ClassSubst.oTrans_not_decl
#print axioms ClassSubst.oTrans_family
#print axioms ClassSubst.cTyp_out
#print axioms ClassSubst.cTyp_fails
#print axioms ClassSubst.dclTy_only_fails_typ
#print axioms ClassSubst.wb_img
#print axioms ClassSubst.cFld_image
#print axioms ClassSubst.typOK_tgt
#print axioms ClassSubst.declOK_prec

-- ClassSubst/Image.lean
#print axioms ClassSubst.need_rename
#print axioms ClassSubst.need_weaken
#print axioms ClassSubst.need_subst
#print axioms ClassSubst.imgAt.dcl
#print axioms ClassSubst.imgAt_of_prec
#print axioms ClassSubst.imgAt_gretype
#print axioms ClassSubst.imgOK_congr
#print axioms ClassSubst.imgOK.decl
#print axioms ClassSubst.imgAt_var
#print axioms ClassSubst.prec_subst
#print axioms ClassSubst.prec_subst_mu
#print axioms ClassSubst.prec_subst_trm
#print axioms ClassSubst.prec_subst_and
#print axioms ClassSubst.prec_subst_typ

-- ClassSubst/Lifted.lean
#print axioms ClassSubst.tyTF_retype
#print axioms ClassSubst.ginc_incl_retype
#print axioms ClassSubst.tyTF_isPath
#print axioms ClassSubst.isPath_rename
#print axioms ClassSubst.renG_eq
#print axioms ClassSubst.renG_var
#print axioms ClassSubst.renG_new_elim
#print axioms ClassSubst.renG_rcd_intro
#print axioms ClassSubst.renG_sngl
#print axioms ClassSubst.renG_path_elim
#print axioms ClassSubst.renG_rec_intro
#print axioms ClassSubst.renG_rec_elim
#print axioms ClassSubst.renG_and_intro
#print axioms ClassSubst.renG_sub
#print axioms ClassSubst.renG_claim
#print axioms ClassSubst.renGsub_top
#print axioms ClassSubst.renGsub_bot
#print axioms ClassSubst.renGsub_refl
#print axioms ClassSubst.renGsub_trans
#print axioms ClassSubst.renGsub_and11
#print axioms ClassSubst.renGsub_and12
#print axioms ClassSubst.renGsub_and2
#print axioms ClassSubst.renGsub_fld
#print axioms ClassSubst.renGsub_typ
#print axioms ClassSubst.renGsub_sngl_pq
#print axioms ClassSubst.renGsub_sngl_qp
#print axioms ClassSubst.renGsub_sel2
#print axioms ClassSubst.renGsub_sel1
#print axioms ClassSubst.renGsub_all
#print axioms ClassSubst.isAndProj_ren
#print axioms ClassSubst.precTy_ren
#print axioms ClassSubst.dclTy_ren
#print axioms ClassSubst.dclSub_ren
#print axioms ClassSubst.declOK_ren
#print axioms ClassSubst.typOK_ren
#print axioms ClassSubst.imgAt_ren
#print axioms ClassSubst.imgAt_incl_retype
#print axioms ClassSubst.ImgOK.consN
#print axioms ClassSubst.ImgOK.cons
#print axioms ClassSubst.ImgOK.consSelfN
#print axioms ClassSubst.ImgOK.consSelf
#print axioms ClassSubst.imgOK_one_cons
#print axioms ClassSubst.imgOK_one_self
#print axioms ClassSubst.imgOK_self_of_prec
#print axioms ClassSubst.imgOK_gctx_wk
#print axioms ClassSubst.imgOK_gctx_wkSelf
#print axioms ClassSubst.dclTy_gsubst_tm
#print axioms ClassSubst.dclApp_gsubst_tm
#print axioms ClassSubst.declOK_gsubst_tm
#print axioms ClassSubst.dclSub_gsubst_sub
#print axioms ClassSubst.typOK_gsubst_sub
#print axioms ClassSubst.dclApp_subst_under
#print axioms ClassSubst.dclTy_subst_under
#print axioms ClassSubst.dclTy_gweaken
#print axioms ClassSubst.dclApp_gweaken
#print axioms ClassSubst.declOK_gweaken
#print axioms ClassSubst.dclSub_gweakenSub
#print axioms ClassSubst.gweakenUnder_heq
#print axioms ClassSubst.dclApp_gweakenUnder
#print axioms ClassSubst.dclTy_gweakenUnder

-- ClassSubst/Param.lean
#print axioms ClassSubst.hBody_intro
#print axioms ClassSubst.yxBody_app
#print axioms ClassSubst.dArgP_img
#print axioms ClassSubst.dArgP_not_prec
#print axioms ClassSubst.dArgC_img
#print axioms ClassSubst.dArgC_not_prec
#print axioms ClassSubst.famP_img
#print axioms ClassSubst.famC_img
#print axioms ClassSubst.kBodyP_premise
#print axioms ClassSubst.kBodyC_premise
#print axioms ClassSubst.kBodyP_app
#print axioms ClassSubst.kBodyC_app
#print axioms ClassSubst.famWk_img
#print axioms ClassSubst.kBody4_app
#print axioms ClassSubst.kBodyC4_app
#print axioms ClassSubst.fArg_img
#print axioms ClassSubst.fArgC_img
#print axioms ClassSubst.foP_cert
#print axioms ClassSubst.foC_cert
#print axioms ClassSubst.fo_reduct
#print axioms ClassSubst.foC_reduct

-- ClassSubst/Syntax.lean
#print axioms ClassSubst.noMuSel_subst
#print axioms ClassSubst.noMuSelDec_subst
#print axioms ClassSubst.noMuSel_rename
#print axioms ClassSubst.replOK_at_sngl
#print axioms ClassSubst.replOK_at_all
#print axioms ClassSubst.replOK_subst
#print axioms ClassSubst.replDecOK_subst
#print axioms ClassSubst.heq_mp
#print axioms ClassSubst.heq_mpr
#print axioms ClassSubst.replOK_heq
#print axioms ClassSubst.replOK_rename
#print axioms ClassSubst.isAndProj_and
#print axioms ClassSubst.isAndProj_dcl
#print axioms ClassSubst.isAndProj_subst
#print axioms ClassSubst.dclTy_gretype
#print axioms ClassSubst.declOK_gretype
#print axioms ClassSubst.precTy_gretype
#print axioms ClassSubst.dclApp_gretype
#print axioms ClassSubst.dclTy_gtm_cast
#print axioms ClassSubst.declOK_gtm_cast
#print axioms ClassSubst.precTy_gtm_cast
#print axioms ClassSubst.dclApp_gtm_cast
#print axioms ClassSubst.dclSub_gsubCast
#print axioms ClassSubst.dclTy_heq
#print axioms ClassSubst.declOK_heq
#print axioms ClassSubst.precTy_heq
#print axioms ClassSubst.dclApp_heq
#print axioms ClassSubst.dclSub_heq

-- ClassSubst/Transport.lean
#print axioms ClassSubst.typOK_src
#print axioms ClassSubst.dclTy_subst
#print axioms ClassSubst.dclSub_subst
#print axioms ClassSubst.declOK_subst
#print axioms ClassSubst.typOK_subst
#print axioms ClassSubst.dclApp_subst
#print axioms ClassSubst.imgOK_subst
#print axioms ClassSubst.dclTy_subst_path
#print axioms ClassSubst.declOK_subst_path

-- ConditionalStep/Checks.lean
#print axioms ConditionalStep.out1_eq
#print axioms ConditionalStep.in2_fn
#print axioms ConditionalStep.in2_tm
#print axioms ConditionalStep.out2_eq
#print axioms ConditionalStep.in3_fn
#print axioms ConditionalStep.in3_tm
#print axioms ConditionalStep.out3_eq
#print axioms ConditionalStep.in4_fn
#print axioms ConditionalStep.in4_tm
#print axioms ConditionalStep.out4_eq
#print axioms ConditionalStep.in5_fn
#print axioms ConditionalStep.in5_tm
#print axioms ConditionalStep.out4_typing
#print axioms ConditionalStep.out4_dcl
#print axioms ConditionalStep.chain_end
#print axioms ConditionalStep.outFF_eq
#print axioms ConditionalStep.ovCall_tm
#print axioms ConditionalStep.ovD_form
#print axioms ConditionalStep.ovC_form
#print axioms ConditionalStep.outOvD_typing
#print axioms ConditionalStep.outOvC_typing
#print axioms ConditionalStep.ov_outs_ne
#print axioms ConditionalStep.selLet_not_ready
#print axioms ConditionalStep.sel_scope
#print axioms ConditionalStep.ctlLet_not_ready
#print axioms ConditionalStep.ctl_scope
#print axioms ConditionalStep.outO_eq
#print axioms ConditionalStep.inO3_fn
#print axioms ConditionalStep.inO3_tm
#print axioms ConditionalStep.oOut2_not_ready
#print axioms ConditionalStep.o_scope

-- ConditionalStep/Ready.lean
#print axioms ConditionalStep.cmp_parts
#print axioms ConditionalStep.classify_cast
#print axioms ConditionalStep.classify_path
#print axioms ConditionalStep.classify_app
#print axioms ConditionalStep.classify_letPath
#print axioms ConditionalStep.form_lam
#print axioms ConditionalStep.letForm_lam
#print axioms ConditionalStep.classify_fn
#print axioms ConditionalStep.classify_letFn
#print axioms ConditionalStep.base_stopped
#print axioms ConditionalStep.base_tm
#print axioms ConditionalStep.splitForm_at
#print axioms ConditionalStep.splitForm_path
#print axioms ConditionalStep.splitForm_fn
#print axioms ConditionalStep.splitForm_app
#print axioms ConditionalStep.splitForm_letPath
#print axioms ConditionalStep.splitForm_letFn

-- ConditionalStep/Step.lean
#print axioms ConditionalStep.gretype_heq
#print axioms ConditionalStep.cast_G
#print axioms ConditionalStep.cast_Δ
#print axioms ConditionalStep.cast_store
#print axioms ConditionalStep.cast_typing
#print axioms ConditionalStep.idOut_typing
#print axioms ConditionalStep.ready_step
#print axioms ConditionalStep.stepOut_decl_typing
#print axioms ConditionalStep.stepOut_decl_store
#print axioms ConditionalStep.stepOut_cmp_typing
#print axioms ConditionalStep.stepOut_cmp_store
#print axioms ConditionalStep.stepOut_letPath_typing
#print axioms ConditionalStep.stepOut_letPath_store
#print axioms ConditionalStep.stepOut_letFn_typing
#print axioms ConditionalStep.stepOut_letFn_store
#print axioms ConditionalStep.stepOut_letFn_G
#print axioms ConditionalStep.stepOut_letFn_Δ

-- ConditionalStep/Terminal.lean
#print axioms ConditionalStep.focus_path
#print axioms ConditionalStep.focus_val
#print axioms ConditionalStep.base_path_term
#print axioms ConditionalStep.base_val_term
#print axioms ConditionalStep.base_path_stop
#print axioms ConditionalStep.base_val_stop
#print axioms ConditionalStep.base_path_depth
#print axioms ConditionalStep.base_val_depth
#print axioms ConditionalStep.no_red_path
#print axioms ConditionalStep.no_red_val
#print axioms ConditionalStep.base_path_no_red
#print axioms ConditionalStep.base_val_no_red

-- DeclCall/Boundary.lean
#print axioms DeclCall.ff_declared
#print axioms DeclCall.stP2_fn
#print axioms DeclCall.ffCall_tm
#print axioms DeclCall.ffCall_not_decl
#print axioms DeclCall.ffCall_not_spine
#print axioms DeclCall.ffCall_app
#print axioms DeclCall.f2_lookups
#print axioms DeclCall.ff_step
#print axioms DeclCall.ffCall_reduct
#print axioms DeclCall.ffCall_boundary
#print axioms DeclCall.callBad_decl
#print axioms DeclCall.callBad_decl_boundary

-- DeclCall/Call.lean
#print axioms DeclCall.declCall_app
#print axioms DeclCall.declCall_bare
#print axioms DeclCall.declCall_of_reflVar
#print axioms DeclCall.declOut_eq
#print axioms DeclCall.declOut_def
#print axioms DeclCall.call_img
#print axioms DeclCall.decl_app_tm
#print axioms DeclCall.declOut_tm
#print axioms DeclCall.declCall_tm
#print axioms DeclCall.declRed_tm
#print axioms DeclCall.decl_app_certified
#print axioms DeclCall.red_app_decl
#print axioms DeclCall.declOut_spine
#print axioms DeclCall.declOut_indep

-- DeclCall/Chain.lean
#print axioms DeclCall.foR_form
#print axioms DeclCall.foR_decl
#print axioms DeclCall.foR_call_tm
#print axioms DeclCall.oOut_tm
#print axioms DeclCall.oOut_dcl
#print axioms DeclCall.fEntry_ty
#print axioms DeclCall.oOut_def
#print axioms DeclCall.oOut_eq
#print axioms DeclCall.step_fo
#print axioms DeclCall.fo_red
#print axioms DeclCall.reds_snoc
#print axioms DeclCall.chain_trace6
#print axioms DeclCall.kfRefl_decl
#print axioms DeclCall.foP_form
#print axioms DeclCall.foP_decl
#print axioms DeclCall.oOutP_tm
#print axioms DeclCall.oOutP_eq
#print axioms DeclCall.foC_form
#print axioms DeclCall.foC_decl
#print axioms DeclCall.oOutC_tm
#print axioms DeclCall.oOutC_eq
#print axioms DeclCall.oOutC_ne

-- DeclSub/Bounds.lean
#print axioms DeclSub.prec_bounds
#print axioms DeclSub.gisClaim_claim
#print axioms DeclSub.claim_bounds
#print axioms DeclSub.dmn_path
#print axioms DeclSub.dmn_sub
#print axioms DeclSub.decl_bounds
#print axioms DeclSub.typ_bounds
#print axioms DeclSub.dcl_canon
#print axioms DeclSub.dcl_app_core
#print axioms DeclSub.dcl_app_typed
#print axioms DeclSub.dcl_red_app_typed

-- DeclSub/Include.lean
#print axioms DeclSub.declOK_of_prec
#print axioms DeclSub.declOK_of_claim
#print axioms DeclSub.selTy_dcl
#print axioms DeclSub.selSub_dcl
#print axioms DeclSub.selApp_dcl
#print axioms DeclSub.detour_dcl
#print axioms DeclSub.call_dcl
#print axioms DeclSub.claimCall_dcl
#print axioms DeclSub.bottom_followed_dcl
#print axioms DeclSub.chain_dcl

-- DeclSub/Param.lean
#print axioms DeclSub.stP3_plain
#print axioms DeclSub.stP3_root
#print axioms DeclSub.stP3_j
#print axioms DeclSub.o3_claim
#print axioms DeclSub.h3_lookups
#print axioms DeclSub.ho_from_store
#print axioms DeclSub.stP4_plain
#print axioms DeclSub.stP4_root
#print axioms DeclSub.stP4_j
#print axioms DeclSub.stC4_plain
#print axioms DeclSub.stC4_root
#print axioms DeclSub.stC4_j
#print axioms DeclSub.o4_claim
#print axioms DeclSub.k4_lookups
#print axioms DeclSub.kf_from_store
#print axioms DeclSub.foP_shape
#print axioms DeclSub.foC_shape
#print axioms DeclSub.oDecl4_decl
#print axioms DeclSub.dArg4_decl
#print axioms DeclSub.dArgC4_decl
#print axioms DeclSub.foFun_dcl
#print axioms DeclSub.foFunC_dcl
#print axioms DeclSub.foP_dcl
#print axioms DeclSub.foC_dcl
#print axioms DeclSub.dArg4_not_base
#print axioms DeclSub.dArgC4_not_base
#print axioms DeclSub.foP_not_sel
#print axioms DeclSub.foC_not_sel
#print axioms DeclSub.f4_lookups'
#print axioms DeclSub.fo_body
#print axioms DeclSub.fo_from_store
#print axioms DeclSub.foC_from_store
#print axioms DeclSub.dChain4_decl
#print axioms DeclSub.chainFun4_dcl
#print axioms DeclSub.chain2_from_store
#print axioms DeclSub.prog_trace
#print axioms DeclSub.stores_from_prog
#print axioms DeclSub.stP4_from_let

-- FnAlloc/Alloc.lean
#print axioms FnAlloc.letVal_W
#print axioms FnAlloc.letVal_N
#print axioms FnAlloc.letVal_store
#print axioms FnAlloc.letVal_cont
#print axioms FnAlloc.alloc_fn
#print axioms FnAlloc.alloc_tm
#print axioms FnAlloc.letVal_certified
#print axioms FnAlloc.letVal_certified_of_eq
#print axioms FnAlloc.red_let_val_certified

-- FnAlloc/Chain.lean
#print axioms FnAlloc.lvO_fn
#print axioms FnAlloc.lvO_form
#print axioms FnAlloc.lvF_cert
#print axioms FnAlloc.lvF_form
#print axioms FnAlloc.lvH_cert
#print axioms FnAlloc.lvH_prem
#print axioms FnAlloc.hoRefl_form
#print axioms FnAlloc.hSpine_refl
#print axioms FnAlloc.hoOutR_tm
#print axioms FnAlloc.hoOutR_eq
#print axioms FnAlloc.cont_id
#print axioms FnAlloc.step_ho
#print axioms FnAlloc.kLetR_tm
#print axioms FnAlloc.kLetR_form
#print axioms FnAlloc.lvK_cert
#print axioms FnAlloc.lvK_store
#print axioms FnAlloc.kSpine_refl
#print axioms FnAlloc.lvK_cont
#print axioms FnAlloc.foR_tm
#print axioms FnAlloc.step_kf
#print axioms FnAlloc.foR_def
#print axioms FnAlloc.foR_shape
#print axioms FnAlloc.foR_ne_foP
#print axioms FnAlloc.step_f
#print axioms FnAlloc.step_h
#print axioms FnAlloc.step_k
#print axioms FnAlloc.chain_trace
#print axioms FnAlloc.hoRefl_spine
#print axioms FnAlloc.kfRefl_spine
#print axioms FnAlloc.foR_not_spine
#print axioms FnAlloc.foP_not_spine
#print axioms FnAlloc.foC_not_spine
#print axioms FnAlloc.callBad_spine_boundary

-- FnAlloc/Spine.lean
#print axioms FnAlloc.reflVar_var
#print axioms FnAlloc.reflVar_wrap
#print axioms FnAlloc.isRefl_eq
#print axioms FnAlloc.isRefl_dcl
#print axioms FnAlloc.reflVar_lookup
#print axioms FnAlloc.reflVar_dcl
#print axioms FnAlloc.spineOut_tm
#print axioms FnAlloc.spineOut_bare
#print axioms FnAlloc.spineOut_wrap
#print axioms FnAlloc.spineOut_indep
#print axioms FnAlloc.spineRed_tm
#print axioms FnAlloc.app_spine_certified
#print axioms FnAlloc.red_app_spine

-- FnCompare/Boundary.lean
#print axioms FnCompare.narrow_param_image
#print axioms FnCompare.narrow_family_fails
#print axioms FnCompare.g_declared
#print axioms FnCompare.gCmp_tm
#print axioms FnCompare.gCmp_cmp
#print axioms FnCompare.g_row
#print axioms FnCompare.g_narrow_img
#print axioms FnCompare.g_family
#print axioms FnCompare.gNarrow_form
#print axioms FnCompare.gNarrow_not_tm
#print axioms FnCompare.gBody_not_tm
#print axioms FnCompare.gOutC_form
#print axioms FnCompare.gOutC_not_tm
#print axioms FnCompare.gCmp_decl
#print axioms FnCompare.gOutD_tm
#print axioms FnCompare.gOutD_eq
#print axioms FnCompare.gCmp_boundary
#print axioms FnCompare.cDom_not_dcl
#print axioms FnCompare.domCall_tm
#print axioms FnCompare.domCall_cmp
#print axioms FnCompare.domOut_form
#print axioms FnCompare.domOut_not_tm
#print axioms FnCompare.rrArg_tm
#print axioms FnCompare.domCall_boundary
#print axioms FnCompare.cResI_not_dcl
#print axioms FnCompare.resCall_tm
#print axioms FnCompare.resCall_cmp
#print axioms FnCompare.resBody_not_tm
#print axioms FnCompare.resOut_form
#print axioms FnCompare.resOut_not_tm
#print axioms FnCompare.resAlt_tm
#print axioms FnCompare.resCall_boundary
#print axioms FnCompare.argCall_cmp
#print axioms FnCompare.argCall_not_tm
#print axioms FnCompare.argCall_conditions
#print axioms FnCompare.argOut_form
#print axioms FnCompare.argOut_tm
#print axioms FnCompare.argCall_boundary

-- FnCompare/Call.lean
#print axioms FnCompare.cmpCall_app
#print axioms FnCompare.cmpCall_tm_iff
#print axioms FnCompare.cmp_decl_iff
#print axioms FnCompare.cmpBody_def
#print axioms FnCompare.cmpOut_def
#print axioms FnCompare.tmOK_sub_iff
#print axioms FnCompare.cmpNarrow_tm
#print axioms FnCompare.cmpBody_tm_iff
#print axioms FnCompare.cmpBody_tm
#print axioms FnCompare.cmp_app_tm
#print axioms FnCompare.cmp_app_tm_uniform
#print axioms FnCompare.cmpCall_out_tm
#print axioms FnCompare.cmp_lookup_dom
#print axioms FnCompare.cmpRed_tm
#print axioms FnCompare.cmp_app_certified
#print axioms FnCompare.red_app_cmp

-- FnCompare/Instances.lean
#print axioms FnCompare.cmpOut_root
#print axioms FnCompare.ffCall_form
#print axioms FnCompare.ffCall_cmp
#print axioms FnCompare.ffBody_form
#print axioms FnCompare.ffOut_tm
#print axioms FnCompare.ffOut_form
#print axioms FnCompare.ffOut_ne
#print axioms FnCompare.ffOut_dcl
#print axioms FnCompare.ff_red
#print axioms FnCompare.detCall_tm
#print axioms FnCompare.detCall_cmp
#print axioms FnCompare.detOut_tm
#print axioms FnCompare.detOut_form
#print axioms FnCompare.stI_fn
#print axioms FnCompare.i_declared
#print axioms FnCompare.iCall_tm
#print axioms FnCompare.iCall_cmp
#print axioms FnCompare.iCall_not_decl
#print axioms FnCompare.i_body_path
#print axioms FnCompare.iOut_tm
#print axioms FnCompare.iOut_form
#print axioms FnCompare.iOut_dcl
#print axioms FnCompare.i_lookups
#print axioms FnCompare.i_step
#print axioms FnCompare.i_red
#print axioms FnCompare.stW_fn
#print axioms FnCompare.w_declared
#print axioms FnCompare.cRes_not_dcl
#print axioms FnCompare.wCall_tm
#print axioms FnCompare.wCall_cmp
#print axioms FnCompare.w_body_not_path
#print axioms FnCompare.wOut_tm
#print axioms FnCompare.wOut_form
#print axioms FnCompare.w_lookups
#print axioms FnCompare.w_step
#print axioms FnCompare.w_red
#print axioms FnCompare.wCall_conditional
#print axioms FnCompare.rrCall_tm
#print axioms FnCompare.rrCall_cmp
#print axioms FnCompare.rrCall_decl
#print axioms FnCompare.rrOutD_tm
#print axioms FnCompare.rrOutC_tm
#print axioms FnCompare.rrOutD_form
#print axioms FnCompare.rrOutC_form
#print axioms FnCompare.rrOut_ne

-- FnStore/Apply.lean
#print axioms FnStore.bare_tm
#print axioms FnStore.appOut_tm
#print axioms FnStore.redOut_tm
#print axioms FnStore.app_certified
#print axioms FnStore.red_app_certified
#print axioms FnStore.red_app_certified'

-- FnStore/Entry.lean
#print axioms FnStore.fnOK_nil
#print axioms FnStore.fnOK_lam
#print axioms FnStore.fnOK_new
#print axioms FnStore.isAll_rename
#print axioms FnStore.isAll_weaken
#print axioms FnStore.isAll_of_eq
#print axioms FnStore.entry_here
#print axioms FnStore.entry_there_lam
#print axioms FnStore.entry_there_new
#print axioms FnStore.entry_tm
#print axioms FnStore.tmOK_bodyCast
#print axioms FnStore.fnBody_ty
#print axioms FnStore.fnBody_tm
#print axioms FnStore.lookups_var
#print axioms FnStore.fnBody_lookup

-- FnStore/Instances.lean
#print axioms FnStore.stP3_fn
#print axioms FnStore.stP4_fn
#print axioms FnStore.stC4_fn
#print axioms FnStore.stM_fn
#print axioms FnStore.hoP_bare
#print axioms FnStore.hoC_bare
#print axioms FnStore.contP_bare
#print axioms FnStore.contC_bare
#print axioms FnStore.callGood_bare
#print axioms FnStore.foP_not_bare
#print axioms FnStore.foC_not_bare
#print axioms FnStore.lvH_cont
#print axioms FnStore.hoRefl_tm
#print axioms FnStore.hoRefl_not_bare
#print axioms FnStore.hEntry_ty
#print axioms FnStore.hEntry_eq
#print axioms FnStore.hoOut_tm
#print axioms FnStore.hoOut_eq
#print axioms FnStore.ho_red
#print axioms FnStore.hoOutC_tm
#print axioms FnStore.hoOutC_eq
#print axioms FnStore.hoC_red
#print axioms FnStore.kEntry_ty
#print axioms FnStore.kfOut_tm
#print axioms FnStore.kfOut_eq
#print axioms FnStore.kf_red
#print axioms FnStore.kEntryC_ty
#print axioms FnStore.kfOutC_tm
#print axioms FnStore.kfOutC_eq
#print axioms FnStore.kfC_red
#print axioms FnStore.gEntry_ty
#print axioms FnStore.gEntry_eq
#print axioms FnStore.gOut_tm
#print axioms FnStore.gOut_eq
#print axioms FnStore.g_red
#print axioms FnStore.badOut_eq
#print axioms FnStore.badOut_not_tm
#print axioms FnStore.callBad_boundary
#print axioms FnStore.dArg4_img
#print axioms FnStore.hoP4_tm
#print axioms FnStore.hEntry4_ty
#print axioms FnStore.hoOut4_tm
#print axioms FnStore.stL_fn
#print axioms FnStore.bL_claim
#print axioms FnStore.dArgL_img
#print axioms FnStore.callL_tm
#print axioms FnStore.hL_lookups
#print axioms FnStore.hEntryL_ty
#print axioms FnStore.outL_tm
#print axioms FnStore.hL_red

-- InitCompare/Checks.lean
#print axioms InitCompare.r_lam
#print axioms InitCompare.r_compose
#print axioms InitCompare.r_record
#print axioms InitCompare.rOut_cont
#print axioms InitCompare.rOut_certs
#print axioms InitCompare.rOut_form
#print axioms InitCompare.rIn_tm
#print axioms InitCompare.split_rIn
#print axioms InitCompare.rf_record
#print axioms InitCompare.rfOut_certs
#print axioms InitCompare.rfOut_form
#print axioms InitCompare.rf_step
#print axioms InitCompare.rf_red
#print axioms InitCompare.selLet_tm
#print axioms InitCompare.sel_lam
#print axioms InitCompare.sel_compose
#print axioms InitCompare.sel_W
#print axioms InitCompare.sel_store
#print axioms InitCompare.selOut_cont
#print axioms InitCompare.selOut_form
#print axioms InitCompare.selOut_not_tm
#print axioms InitCompare.sel_narrow_not_tm
#print axioms InitCompare.sel_plain
#print axioms InitCompare.sel_not_dcl
#print axioms InitCompare.selAlt_tm
#print axioms InitCompare.sel_boundary
#print axioms InitCompare.ctlLet_tm
#print axioms InitCompare.ctl_compose
#print axioms InitCompare.ctlOut_cont
#print axioms InitCompare.ctlOut_form
#print axioms InitCompare.ctlOut_tm
#print axioms InitCompare.ctl_not_dcl
#print axioms InitCompare.ctl_control

-- InitCompare/Families.lean
#print axioms InitCompare.parts_typing_lam
#print axioms InitCompare.parts_record
#print axioms InitCompare.xinit_record
#print axioms InitCompare.xinit_W
#print axioms InitCompare.xinit_N
#print axioms InitCompare.xinit_base_tm
#print axioms InitCompare.xinit_fn
#print axioms InitCompare.xinit_out_iff
#print axioms InitCompare.xinit_cont_exact
#print axioms InitCompare.xinit_exact
#print axioms InitCompare.xinit_narrow_suff
#print axioms InitCompare.xinit_suff_iff
#print axioms InitCompare.xinit_suff_tm
#print axioms InitCompare.xinit_suff_tm_orig
#print axioms InitCompare.xinit_suff_certified
#print axioms InitCompare.lam_noWraps
#print axioms InitCompare.xinit_of_noWraps
#print axioms InitCompare.xinit_cond_of_noWraps
#print axioms InitCompare.red_xinit

-- InitCompare/Record.lean
#print axioms InitCompare.compose_nil
#print axioms InitCompare.compose_snoc
#print axioms InitCompare.compose_one
#print axioms InitCompare.compose_dcl
#print axioms InitCompare.valInv_init
#print axioms InitCompare.letVal_recOf
#print axioms InitCompare.initAlloc_nil
#print axioms InitCompare.letVal_init_nil
#print axioms InitCompare.letVal_init
#print axioms InitCompare.letVal_init_W
#print axioms InitCompare.letVal_init_N
#print axioms InitCompare.letVal_init_store
#print axioms InitCompare.letVal_init_cont
#print axioms InitCompare.init_base_tm
#print axioms InitCompare.init_fn
#print axioms InitCompare.init_cont_exact
#print axioms InitCompare.narrow_suff
#print axioms InitCompare.init_cont_suff_iff
#print axioms InitCompare.init_cont_suff_tm
#print axioms InitCompare.init_cont_suff_tm_orig
#print axioms InitCompare.init_suff_certified
#print axioms InitCompare.init_nil_iff

-- LetAlloc/Alloc.lean
#print axioms LetAlloc.weakCont_def
#print axioms LetAlloc.weakCont_tm
#print axioms LetAlloc.letAllocOut_nil
#print axioms LetAlloc.letAllocOut_one
#print axioms LetAlloc.letAllocOut_snoc
#print axioms LetAlloc.letAllocOut_iff
#print axioms LetAlloc.letAllocOut_cont_iff
#print axioms LetAlloc.let_alloc_parts
#print axioms LetAlloc.let_alloc_fn
#print axioms LetAlloc.let_alloc_out_iff
#print axioms LetAlloc.let_alloc_iff
#print axioms LetAlloc.let_alloc_tm
#print axioms LetAlloc.let_alloc_tm_orig
#print axioms LetAlloc.let_alloc_tm_uniform
#print axioms LetAlloc.let_alloc_certified
#print axioms LetAlloc.let_alloc_of_eq
#print axioms LetAlloc.let_alloc_step
#print axioms LetAlloc.let_alloc_det
#print axioms LetAlloc.red_let_alloc

-- LetAlloc/Boundary.lean
#print axioms LetAlloc.bad_step
#print axioms LetAlloc.badIn_tm
#print axioms LetAlloc.badStore_eq
#print axioms LetAlloc.badCont_eq
#print axioms LetAlloc.weakCont_bCont
#print axioms LetAlloc.badOut_form
#print axioms LetAlloc.badOut_not_tm
#print axioms LetAlloc.badAlt_tm
#print axioms LetAlloc.badInner_boundary
#print axioms LetAlloc.outIn_tm
#print axioms LetAlloc.outStore_eq
#print axioms LetAlloc.outCont_eq
#print axioms LetAlloc.outOut_tm
#print axioms LetAlloc.outOut_form
#print axioms LetAlloc.outWrap_control

-- LetAlloc/Chain.lean
#print axioms LetAlloc.aIn_tm
#print axioms LetAlloc.aIn_wraps
#print axioms LetAlloc.aRec_eq
#print axioms LetAlloc.stA3_form
#print axioms LetAlloc.hA_declared
#print axioms LetAlloc.aCont_form
#print axioms LetAlloc.weakCont_zc2
#print axioms LetAlloc.aOut_certs
#print axioms LetAlloc.aOut_form
#print axioms LetAlloc.aOut_wraps
#print axioms LetAlloc.aCont_parts
#print axioms LetAlloc.aCont_decl
#print axioms LetAlloc.aPath_form
#print axioms LetAlloc.aOut2_tm
#print axioms LetAlloc.aOut2_form
#print axioms LetAlloc.aOut2_wraps
#print axioms LetAlloc.aPath_img
#print axioms LetAlloc.aOut3_tm
#print axioms LetAlloc.aOut3_form
#print axioms LetAlloc.aOut3_dcl
#print axioms LetAlloc.a_step1
#print axioms LetAlloc.hA_lookups
#print axioms LetAlloc.a_step2
#print axioms LetAlloc.a_step3
#print axioms LetAlloc.a_red1
#print axioms LetAlloc.a_red2
#print axioms LetAlloc.a_red3
#print axioms LetAlloc.a_trace

-- LetDecomp/Boundary.lean
#print axioms LetDecomp.focus_progI2
#print axioms LetDecomp.split_bIn2
#print axioms LetDecomp.split_oIn2
#print axioms LetDecomp.split_in2_ne
#print axioms LetDecomp.sbOut2_eq
#print axioms LetDecomp.sb_store
#print axioms LetDecomp.sbOut2_iff
#print axioms LetDecomp.sbOut2_not_tm
#print axioms LetDecomp.sbAlt2_tm
#print axioms LetDecomp.sbAlt2_eq
#print axioms LetDecomp.split_bad2_boundary
#print axioms LetDecomp.soOut2_eq
#print axioms LetDecomp.soOut2_certs
#print axioms LetDecomp.split_out2_control
#print axioms LetDecomp.split_oOut2
#print axioms LetDecomp.split_soOut2
#print axioms LetDecomp.soIn3_tm
#print axioms LetDecomp.so_img
#print axioms LetDecomp.soOut3_eq
#print axioms LetDecomp.soOut3_iff
#print axioms LetDecomp.soOut3_not_tm
#print axioms LetDecomp.soAlt3_tm
#print axioms LetDecomp.soAlt3_eq
#print axioms LetDecomp.split_out2_next
#print axioms LetDecomp.sb_step
#print axioms LetDecomp.so_step
#print axioms LetDecomp.sb_red
#print axioms LetDecomp.so_step3

-- LetDecomp/Chain.lean
#print axioms LetDecomp.focus_progC
#print axioms LetDecomp.depth_progC
#print axioms LetDecomp.split_cIn
#print axioms LetDecomp.split_cOut1
#print axioms LetDecomp.split_cOut2
#print axioms LetDecomp.split_cOut3
#print axioms LetDecomp.split_cOut3_stop
#print axioms LetDecomp.split_cOut4
#print axioms LetDecomp.split_chain_depths
#print axioms LetDecomp.sOut1_certs
#print axioms LetDecomp.sOut1_eq
#print axioms LetDecomp.split_sOut1
#print axioms LetDecomp.sIn2_tm
#print axioms LetDecomp.sOut2_tm
#print axioms LetDecomp.sOut2_eq
#print axioms LetDecomp.split_sOut2
#print axioms LetDecomp.sIn3_tm
#print axioms LetDecomp.sPath_img
#print axioms LetDecomp.sOut3_tm
#print axioms LetDecomp.sOut3_eq
#print axioms LetDecomp.split_sOut3
#print axioms LetDecomp.sIn4_tm
#print axioms LetDecomp.sPath2_img
#print axioms LetDecomp.sOut4_tm
#print axioms LetDecomp.sOut4_eq
#print axioms LetDecomp.sOut4_form
#print axioms LetDecomp.sOut4_dcl
#print axioms LetDecomp.split_sOut4
#print axioms LetDecomp.aInit_form
#print axioms LetDecomp.aCont0_form
#print axioms LetDecomp.s_step1
#print axioms LetDecomp.s_step2
#print axioms LetDecomp.s_step3
#print axioms LetDecomp.s_step4
#print axioms LetDecomp.s_red1
#print axioms LetDecomp.s_red2
#print axioms LetDecomp.s_red3
#print axioms LetDecomp.s_red4
#print axioms LetDecomp.s_trace

-- LetDecomp/Families.lean
#print axioms LetDecomp.baseAt_rfl
#print axioms LetDecomp.baseAt_tm
#print axioms LetDecomp.split_tm_at
#print axioms LetDecomp.split_base_tm
#print axioms LetDecomp.split_frames_ok
#print axioms LetDecomp.split_step
#print axioms LetDecomp.split_det
#print axioms LetDecomp.split_step_id
#print axioms LetDecomp.split_det_id
#print axioms LetDecomp.split_step_succ
#print axioms LetDecomp.split_det_succ
#print axioms LetDecomp.split_parts_tm
#print axioms LetDecomp.split_decl_iff
#print axioms LetDecomp.split_app_step
#print axioms LetDecomp.red_split_parts
#print axioms LetDecomp.split_cmp_tm
#print axioms LetDecomp.red_split_cmp
#print axioms LetDecomp.split_path_iff
#print axioms LetDecomp.split_path_tm
#print axioms LetDecomp.split_path_img
#print axioms LetDecomp.split_path_tm_plain
#print axioms LetDecomp.split_path_step
#print axioms LetDecomp.red_split_path
#print axioms LetDecomp.split_alloc_fn
#print axioms LetDecomp.split_alloc_out_iff
#print axioms LetDecomp.split_alloc_iff
#print axioms LetDecomp.split_alloc_tm
#print axioms LetDecomp.split_alloc_tm_orig
#print axioms LetDecomp.split_alloc_certified
#print axioms LetDecomp.split_alloc_step
#print axioms LetDecomp.red_split_alloc

-- LetDecomp/Policy.lean
#print axioms LetDecomp.plugTm_append
#print axioms LetDecomp.plugTm_snoc
#print axioms LetDecomp.focus_follow
#print axioms LetDecomp.conts_follow
#print axioms LetDecomp.depth_follow
#print axioms LetDecomp.focus_of_stopped
#print axioms LetDecomp.conts_of_stopped
#print axioms LetDecomp.depth_of_stopped
#print axioms LetDecomp.depth_pos
#print axioms LetDecomp.focus_stopped
#print axioms LetDecomp.stopped_iff
#print axioms LetDecomp.plug_focus
#print axioms LetDecomp.frames_tm_conts
#print axioms LetDecomp.frames_depth_conts

-- LetDecomp/Split.lean
#print axioms LetDecomp.Split.plug_heq
#print axioms LetDecomp.Split.plug_tm
#print axioms LetDecomp.stop_plug
#print axioms LetDecomp.frame_plug
#print axioms LetDecomp.sub_snoc
#print axioms LetDecomp.sub_nil
#print axioms LetDecomp.sub_plug
#print axioms LetDecomp.sub_base
#print axioms LetDecomp.sub_conts
#print axioms LetDecomp.pos_snoc
#print axioms LetDecomp.split_let
#print axioms LetDecomp.split_sub
#print axioms LetDecomp.split_let_stop
#print axioms LetDecomp.split_sub_stop
#print axioms LetDecomp.split_stopped
#print axioms LetDecomp.split_path
#print axioms LetDecomp.split_val
#print axioms LetDecomp.split_app
#print axioms LetDecomp.split_let_path
#print axioms LetDecomp.split_let_val
#print axioms LetDecomp.split_let_tree
#print axioms LetDecomp.letAt_plug
#print axioms LetDecomp.subAt_plug
#print axioms LetDecomp.split_plug
#print axioms LetDecomp.split_heq
#print axioms LetDecomp.split_tm_iff
#print axioms LetDecomp.split_plug_tm
#print axioms LetDecomp.letAt_base
#print axioms LetDecomp.subAt_base
#print axioms LetDecomp.letAt_conts
#print axioms LetDecomp.subAt_conts
#print axioms LetDecomp.split_base
#print axioms LetDecomp.split_conts
#print axioms LetDecomp.split_depth
#print axioms LetDecomp.split_base_stopped
#print axioms LetDecomp.split_depth_pos
#print axioms LetDecomp.split_depth_stopped

-- LetFrames/Boundary.lean
#print axioms LetFrames.alloc_alt_tm
#print axioms LetFrames.alloc_frames_boundary
#print axioms LetFrames.iFrames_boundary
#print axioms LetFrames.zFrames_boundary
#print axioms LetFrames.pRec_W
#print axioms LetFrames.pRec_N
#print axioms LetFrames.pFramesOut_not_tm
#print axioms LetFrames.pFramesAlt_tm
#print axioms LetFrames.pFrames_boundary
#print axioms LetFrames.pFrames_step
#print axioms LetFrames.bFs_ok
#print axioms LetFrames.bIn2_form
#print axioms LetFrames.bIn2_tm
#print axioms LetFrames.weakFrames_bFs
#print axioms LetFrames.bOut2_frames
#print axioms LetFrames.bOut2_badOut
#print axioms LetFrames.bOut2_form
#print axioms LetFrames.bOut2_not_tm
#print axioms LetFrames.bAlt2_badAlt
#print axioms LetFrames.bAlt2_tm
#print axioms LetFrames.bad2_step
#print axioms LetFrames.bad2_red
#print axioms LetFrames.bad2_boundary
#print axioms LetFrames.oFs_ok
#print axioms LetFrames.oIn2_form
#print axioms LetFrames.oIn2_tm
#print axioms LetFrames.weakFrames_oFs
#print axioms LetFrames.oOut2_outOut
#print axioms LetFrames.oOut2_form
#print axioms LetFrames.oOut2_tm
#print axioms LetFrames.out2_step
#print axioms LetFrames.out2_control
#print axioms LetFrames.oFs1_ok
#print axioms LetFrames.oOut2_plug
#print axioms LetFrames.oBase3_eq
#print axioms LetFrames.oOut3_not_tm
#print axioms LetFrames.oAlt3_tm
#print axioms LetFrames.out3_step
#print axioms LetFrames.out2_next

-- LetFrames/Chain.lean
#print axioms LetFrames.cIn_tm
#print axioms LetFrames.cIn_plug
#print axioms LetFrames.fs2_ok
#print axioms LetFrames.weakFrames_fs2
#print axioms LetFrames.cOut1_certs
#print axioms LetFrames.cOut1_form
#print axioms LetFrames.cOut2_tm
#print axioms LetFrames.cOut2_form
#print axioms LetFrames.cOut2_plug
#print axioms LetFrames.cPath_img
#print axioms LetFrames.cOut3_tm
#print axioms LetFrames.cOut3_form
#print axioms LetFrames.cOut3_plug
#print axioms LetFrames.cPath2_img
#print axioms LetFrames.cOut4_tm
#print axioms LetFrames.cOut4_form
#print axioms LetFrames.cOut4_dcl
#print axioms LetFrames.c_step1
#print axioms LetFrames.c_step2
#print axioms LetFrames.c_step3
#print axioms LetFrames.c_step4
#print axioms LetFrames.c_red1
#print axioms LetFrames.c_red2
#print axioms LetFrames.c_red3
#print axioms LetFrames.c_red4
#print axioms LetFrames.c_trace

-- LetFrames/Families.lean
#print axioms LetFrames.frames_decl_iff
#print axioms LetFrames.frames_decl_tm
#print axioms LetFrames.frames_decl_one
#print axioms LetFrames.frames_parts_tm
#print axioms LetFrames.frames_parts_of_eq
#print axioms LetFrames.frames_parts_one
#print axioms LetFrames.frames_app_step
#print axioms LetFrames.red_frames_decl
#print axioms LetFrames.red_frames_parts
#print axioms LetFrames.frames_cmp_tm
#print axioms LetFrames.frames_cmp_one
#print axioms LetFrames.red_frames_cmp
#print axioms LetFrames.frames_path_tm
#print axioms LetFrames.frames_path_tm_plain
#print axioms LetFrames.frames_path_of_eq
#print axioms LetFrames.frames_path_plain_of_eq
#print axioms LetFrames.frames_path_one
#print axioms LetFrames.frames_path_step
#print axioms LetFrames.red_frames_path
#print axioms LetFrames.allocPlug_nil
#print axioms LetFrames.allocPlug_one
#print axioms LetFrames.allocPlug_snoc
#print axioms LetFrames.allocPlug_iff
#print axioms LetFrames.allocPlug_cont_iff
#print axioms LetFrames.allocPlug_not_tm
#print axioms LetFrames.frames_alloc_parts
#print axioms LetFrames.frames_alloc_fn
#print axioms LetFrames.frames_alloc_out_iff
#print axioms LetFrames.frames_alloc_iff
#print axioms LetFrames.frames_alloc_tm
#print axioms LetFrames.frames_alloc_tm_orig
#print axioms LetFrames.frames_alloc_tm_uniform
#print axioms LetFrames.frames_alloc_certified
#print axioms LetFrames.frames_alloc_of_eq
#print axioms LetFrames.frames_alloc_step
#print axioms LetFrames.red_frames_alloc

-- LetFrames/Frames.lean
#print axioms LetFrames.tm_nil
#print axioms LetFrames.tm_snoc
#print axioms LetFrames.plug_nil
#print axioms LetFrames.plug_snoc
#print axioms LetFrames.plug_one
#print axioms LetFrames.ok_nil
#print axioms LetFrames.ok_snoc
#print axioms LetFrames.plug_iff
#print axioms LetFrames.plug_out_tm
#print axioms LetFrames.plug_out_iff
#print axioms LetFrames.plug_not_tm
#print axioms LetFrames.tmRen_id
#print axioms LetFrames.weakFrames_nil
#print axioms LetFrames.weakFrames_snoc
#print axioms LetFrames.weakFrames_tm
#print axioms LetFrames.weakFrames_ok
#print axioms LetFrames.weak_plug_iff
#print axioms LetFrames.weak_plug_tm
#print axioms LetFrames.weak_plug_out_iff
#print axioms LetFrames.frames_step
#print axioms LetFrames.frames_det
#print axioms LetFrames.frames_step_id
#print axioms LetFrames.frames_det_id
#print axioms LetFrames.frames_step_succ
#print axioms LetFrames.frames_det_succ

-- LetInit/Boundary.lean
#print axioms LetInit.iLet_tm
#print axioms LetInit.iLetWrapped_tm
#print axioms LetInit.iLetOut_tm
#print axioms LetInit.iLetOut_eq
#print axioms LetInit.iLetOut_form
#print axioms LetInit.iPath_eq
#print axioms LetInit.iPath_img
#print axioms LetInit.iLetOut2_eq
#print axioms LetInit.iLetOut2_not_tm
#print axioms LetInit.iLet_step1
#print axioms LetInit.iLet_step2
#print axioms LetInit.iLet_boundary

-- LetInit/Chain.lean
#print axioms LetInit.nestBody_tm
#print axioms LetInit.stN_fn
#print axioms LetInit.n_declared
#print axioms LetInit.fN_declared
#print axioms LetInit.nCall_tm
#print axioms LetInit.nCall_cmp
#print axioms LetInit.nOut_tm
#print axioms LetInit.nOut_form
#print axioms LetInit.nOut_wraps
#print axioms LetInit.nInner_parts
#print axioms LetInit.nInner_decl
#print axioms LetInit.nPath_form
#print axioms LetInit.nOut2_tm
#print axioms LetInit.nOut2_form
#print axioms LetInit.nOut2_wraps
#print axioms LetInit.nPath_img
#print axioms LetInit.nOut3_tm
#print axioms LetInit.nOut3_form
#print axioms LetInit.nOut3_dcl
#print axioms LetInit.n_lookups
#print axioms LetInit.fN_lookups
#print axioms LetInit.n_step1
#print axioms LetInit.n_step2
#print axioms LetInit.n_step3
#print axioms LetInit.n_red1
#print axioms LetInit.n_red2
#print axioms LetInit.n_red3
#print axioms LetInit.n_trace
#print axioms LetInit.ffLet_tm
#print axioms LetInit.ffLetOut_tm
#print axioms LetInit.ffLetOut_form
#print axioms LetInit.ffLet_step
#print axioms LetInit.ffLet_red
#print axioms LetInit.pinLet_tm
#print axioms LetInit.pinOut_tm
#print axioms LetInit.pinOut_eq
#print axioms LetInit.pinLet_step
#print axioms LetInit.pinLet_red

-- LetInit/Outer.lean
#print axioms LetInit.letInitOut_nil
#print axioms LetInit.letInitOut_one
#print axioms LetInit.letInitOut_snoc
#print axioms LetInit.let_init_input
#print axioms LetInit.letInitOut_iff
#print axioms LetInit.letInitOut_tm
#print axioms LetInit.rename_lift_id
#print axioms LetInit.red_let_tgt_id
#print axioms LetInit.let_tgt_det
#print axioms LetInit.entry_lookups
#print axioms LetInit.entry_step
#print axioms LetInit.let_decl_tm
#print axioms LetInit.let_decl_step
#print axioms LetInit.red_let_decl
#print axioms LetInit.let_parts_tm
#print axioms LetInit.let_parts_of_eq
#print axioms LetInit.red_let_parts
#print axioms LetInit.let_cmp_tm
#print axioms LetInit.let_cmp_step
#print axioms LetInit.red_let_cmp
#print axioms LetInit.let_pathin_tm
#print axioms LetInit.let_pathin_tm_plain
#print axioms LetInit.let_pathin_step
#print axioms LetInit.red_let_pathin
#print axioms LetInit.red_let_pathin_store

-- ListIface/Bool.lean
#print axioms ListIface.empty_no_claim

-- ListIface/Client.lean
#print axioms ListIface.prog_typed
#print axioms ListIface.prog_adm
#print axioms ListIface.prog_safety
#print axioms ListIface.prog_lift

-- ListIface/Module.lean
#print axioms ListIface.list_tight

-- ListIface/Run.lean
#print axioms ListIface.r1
#print axioms ListIface.r2
#print axioms ListIface.r3
#print axioms ListIface.r4
#print axioms ListIface.look_cons
#print axioms ListIface.r5
#print axioms ListIface.r6
#print axioms ListIface.r7
#print axioms ListIface.r8
#print axioms ListIface.r9
#print axioms ListIface.r10
#print axioms ListIface.look_head
#print axioms ListIface.r11
#print axioms ListIface.prog_run
#print axioms ListIface.prog_end
#print axioms ListIface.prog_end_safe
#print axioms ListIface.prog_lifted
#print axioms ListIface.stores
#print axioms ListIface.look_nil
#print axioms ListIface.look_nil_isEmpty
#print axioms ListIface.look_isEmpty
#print axioms ListIface.look_tail
#print axioms ListIface.look_true
#print axioms ListIface.look_false
#print axioms ListIface.loop_step
#print axioms ListIface.reds_fixed
#print axioms ListIface.loop_diverges
#print axioms ListIface.nil_head_run
#print axioms ListIface.nil_head_diverges

-- ListIface/Syntax.lean
#print axioms ListIface.nil_stored
#print axioms ListIface.list_def
#print axioms ListIface.cons_returns_literal
#print axioms ListIface.nil_explicit
#print axioms ListIface.cell_explicit
#print axioms ListIface.module_explicit
#print axioms ListIface.body_explicit

-- LocSeals/Finite.lean
#print axioms LocSeals.listTab_mem
#print axioms LocSeals.list_bound
#print axioms LocSeals.listTab_bound
#print axioms SealPaths.SealedR.consList
#print axioms LocSeals.idN_below
#print axioms LocSeals.idN_size
#print axioms LocSeals.unbounded_inv
#print axioms LocSeals.unbounded_ranked
#print axioms LocSeals.unbounded_no_potential

-- LocSeals/Opening.lean
#print axioms LocSeals.sealSub_one_open
#print axioms LocSeals.backed_open_at
#print axioms LocSeals.seal_open_at
#print axioms LocSeals.below_open_at

-- LocSeals/Witness.lean
#print axioms LocSeals.Witness.To_loc
#print axioms LocSeals.Witness.on_loc
#print axioms LocSeals.Witness.seal_on
#print axioms LocSeals.Witness.e0_inv
#print axioms LocSeals.Witness.no_seal_at_root
#print axioms LocSeals.Witness.sealed0
#print axioms LocSeals.Witness.wf0
#print axioms LocSeals.Witness.Po_typed
#print axioms LocSeals.Witness.Pon_typed
#print axioms LocSeals.Witness.Qn_typed
#print axioms LocSeals.Witness.Qn_path
#print axioms LocSeals.Witness.Qn_backed
#print axioms LocSeals.Witness.Pn_typed
#print axioms LocSeals.Witness.Pn_path
#print axioms LocSeals.Witness.Pn_backed
#print axioms LocSeals.Witness.witness_run
#print axioms LocSeals.Witness.witness_eval
#print axioms LocSeals.Witness.bon_top
#print axioms LocSeals.Witness.In_view
#print axioms LocSeals.Witness.claimN_typed
#print axioms LocSeals.Witness.claimN_backed
#print axioms LocSeals.Witness.project_typed
#print axioms LocSeals.Witness.Pproj_typed
#print axioms LocSeals.Witness.Pproj_backed
#print axioms LocSeals.Witness.force_run
#print axioms LocSeals.Witness.Rn_typed
#print axioms LocSeals.Witness.Pprec_typed
#print axioms LocSeals.Witness.Pprec_backed
#print axioms LocSeals.Witness.precise_force_run
#print axioms LocSeals.Witness.seal_self
#print axioms LocSeals.Witness.open_c
#print axioms LocSeals.Witness.open_d
#print axioms LocSeals.Witness.nself_open
#print axioms LocSeals.Witness.self_typed
#print axioms LocSeals.Witness.self_backed
#print axioms LocSeals.Witness.opened_typed
#print axioms LocSeals.Witness.opened_backed
#print axioms LocSeals.Witness.opened_below
#print axioms LocSeals.Witness.Qmu_typed
#print axioms LocSeals.Witness.Qmu_path
#print axioms LocSeals.Witness.Qmu_backed
#print axioms LocSeals.Witness.cSelf_typed
#print axioms LocSeals.Witness.cSelf_below
#print axioms LocSeals.Witness.open_image_matters

-- NestedMachine/Candidate.lean
#print axioms NestedMachine.Candidate.prog₀_erase
#print axioms NestedMachine.Candidate.v₀_typed
#print axioms NestedMachine.Candidate.meta₀_typed
#print axioms NestedMachine.Candidate.lit₀_typed
#print axioms NestedMachine.Candidate.lit₀_backed
#print axioms NestedMachine.Candidate.Pon_typed
#print axioms NestedMachine.Candidate.Pm_typed
#print axioms NestedMachine.Candidate.Pn_typed
#print axioms NestedMachine.Candidate.call₀_typed
#print axioms NestedMachine.Candidate.exposed₀
#print axioms NestedMachine.Candidate.call₀_backed
#print axioms NestedMachine.Candidate.prog₀_adm
#print axioms NestedMachine.Candidate.call₀_needs_table
#print axioms NestedMachine.Candidate.Pm'_eq
#print axioms NestedMachine.Candidate.Pn'_eq
#print axioms NestedMachine.Candidate.lamAt₀
#print axioms NestedMachine.Candidate.alloc₀
#print axioms NestedMachine.Candidate.store₀
#print axioms NestedMachine.Candidate.store_ctx₀
#print axioms NestedMachine.Candidate.store_seals₀
#print axioms NestedMachine.Candidate.run₀_b
#print axioms NestedMachine.Candidate.run₀_c
#print axioms NestedMachine.Candidate.run₀_d
#print axioms NestedMachine.Candidate.run₀_e
#print axioms NestedMachine.Candidate.run₀_f
#print axioms NestedMachine.Candidate.run₀_g
#print axioms NestedMachine.Candidate.run₀
#print axioms NestedMachine.Candidate.final₀
#print axioms NestedMachine.Candidate.ok_final₀
#print axioms NestedMachine.Candidate.ok_raw₀
#print axioms NestedMachine.Candidate.erase_run₀
#print axioms NestedMachine.Candidate.arg_backed₀
#print axioms NestedMachine.Candidate.result_eval₀

-- NestedRel/Factory.lean
#print axioms NestedRel.Factory.make_explicit
#print axioms NestedRel.Factory.res_explicit
#print axioms NestedRel.Factory.make_closed
#print axioms NestedRel.Factory.make_from_closed
#print axioms NestedRel.Factory.body_at
#print axioms NestedRel.Factory.res_at
#print axioms NestedRel.Factory.body_injective
#print axioms NestedRel.Factory.caller_no_claim
#print axioms NestedRel.Factory.res_o1
#print axioms NestedRel.Factory.body_o1
#print axioms NestedRel.Factory.fac_typed
#print axioms NestedRel.Factory.fac_adm
#print axioms NestedRel.Factory.fac_safety
#print axioms NestedRel.Factory.fac_lift
#print axioms NestedRel.Factory.r1
#print axioms NestedRel.Factory.r2
#print axioms NestedRel.Factory.r3
#print axioms NestedRel.Factory.r4
#print axioms NestedRel.Factory.r5
#print axioms NestedRel.Factory.r6
#print axioms NestedRel.Factory.look_n
#print axioms NestedRel.Factory.look_nk
#print axioms NestedRel.Factory.r7
#print axioms NestedRel.Factory.fac_run
#print axioms NestedRel.Factory.fac_end
#print axioms NestedRel.Factory.fac_stores
#print axioms NestedRel.Factory.stored_member
#print axioms NestedRel.Factory.stored_type
#print axioms NestedRel.Factory.stored_at_argument
#print axioms NestedRel.Factory.fac_end_safe
#print axioms NestedRel.Factory.fac_lifted

-- NestedRel/Nested.lean
#print axioms NestedRel.shape_subst
#print axioms NestedRel.field_def
#print axioms NestedRel.method_def
#print axioms NestedRel.nested_self_level
#print axioms NestedRel.inner_tight
#print axioms NestedRel.wtree_flat
#print axioms NestedRel.anchor_decl
#print axioms NestedRel.nested_claim
#print axioms NestedRel.claims_only
#print axioms NestedRel.root_no_claim
#print axioms NestedRel.kTy_open
#print axioms NestedRel.pubBody_open
#print axioms NestedRel.wrap_pub_adm

-- NestedStore/Candidate.lean
#print axioms NestedStore.Candidate.v₀_typed
#print axioms NestedStore.Candidate.get_n
#print axioms NestedStore.Candidate.M₀_flat
#print axioms NestedStore.Candidate.keyCoh_single
#print axioms NestedStore.Candidate.entry₀
#print axioms NestedStore.Candidate.typed₀
#print axioms NestedStore.Candidate.seals₀
#print axioms NestedStore.Candidate.sealedR₀
#print axioms NestedStore.Candidate.seal_at_n
#print axioms NestedStore.Candidate.seal_origin₀
#print axioms NestedStore.Candidate.nested_literal_read
#print axioms NestedStore.Candidate.no_meta_at_method
#print axioms NestedStore.Candidate.no_seal_at_o
#print axioms NestedStore.Candidate.witness₀
#print axioms NestedStore.Candidate.witness_eval₀
#print axioms NestedStore.Candidate.force_run₀
#print axioms NestedStore.Candidate.consistent₀
#print axioms NestedStore.Candidate.bad_not_typed
#print axioms NestedStore.Candidate.bad_not_ok

-- NestedStore/Collect.lean
#print axioms NestedStore.selPath_depth
#print axioms NestedStore.selPath_inj_aux
#print axioms NestedStore.selPath_inj
#print axioms NestedStore.selPath_subst
#print axioms NestedStore.flatTab_mem
#print axioms NestedStore.listTab_some_of_mem
#print axioms NestedStore.flatTab_of
#print axioms NestedStore.flatTab_nil
#print axioms NestedStore.flatTab_root
#print axioms NestedStore.MetaBacked.flat_backed
#print axioms NestedStore.MetasBacked.flat_backed

-- NestedStore/Exact.lean
#print axioms NestedStore.Candidate.erase₀
#print axioms NestedStore.Candidate.value_erase₀
#print axioms NestedStore.Candidate.ctx₀
#print axioms NestedStore.Candidate.C1_exact
#print axioms NestedStore.Candidate.C1_is_T1
#print axioms NestedStore.Candidate.To_exact
#print axioms NestedStore.Candidate.on_exact

-- NestedStore/Meta.lean
#print axioms NestedStore.selPath_root
#print axioms NestedStore.flat_root
#print axioms NestedStore.flat_empty
#print axioms NestedStore.MetaOk.keyCoh
#print axioms NestedStore.evBelow_ofPath
#print axioms NestedStore.instSeal_L
#print axioms NestedStore.instSeal_U
#print axioms NestedStore.instSeal_V
#print axioms NestedStore.inst_below
#print axioms NestedStore.inst_onlyRoot
#print axioms NestedStore.noSelf_of_onlyRoot
#print axioms NestedStore.selfOnly_of_onlyRoot
#print axioms NestedStore.onlyRoot_of_selfOnly
#print axioms NestedStore.MetaOk.flat_ok
#print axioms NestedStore.MetasOk.flat_ok
#print axioms NestedStore.MetaTy.flat_typed
#print axioms NestedStore.MetasTy.flat_typed

-- NestedStore/Store.lean
#print axioms NestedStore.NStoreTy.plain
#print axioms NestedStore.MetaOk.flat_located
#print axioms NestedStore.MetasOk.flat_located
#print axioms NestedStore.NStoreTy.sealedR
#print axioms NestedStore.NStoreTy.get_backed
#print axioms NestedStore.LitAt.backed
#print axioms NestedStore.LamAt.backed
#print axioms NestedStore.LamAt.enter
#print axioms NestedStore.NStoreTy.targetsTyped
#print axioms NestedStore.seals_here_iff
#print axioms NestedStore.seals_there
#print axioms NestedStore.NStoreTy.seal_at_literal
#print axioms NestedStore.NStoreTy.alloc_lit
#print axioms NestedStore.alloc_collects
#print axioms NestedStore.consTab_nil
#print axioms NestedStore.entryOk_empty
#print axioms NestedStore.entryOk_root
#print axioms NestedStore.valS_inv
#print axioms NestedStore.entryOk_of_term
#print axioms NestedStore.NStoreTy.alloc_term
#print axioms NestedStore.entryOk_unsealed
#print axioms NestedStore.cert_at_store
#print axioms NestedStore.NStoreTy.alloc_let
#print axioms NestedStore.NStoreTy.alloc_frame
#print axioms NestedStore.NStoreTy.alloc_val
#print axioms NestedStore.erase_repl
#print axioms NestedStore.erase_narrow
#print axioms NestedStore.NStoreTy.consistent
#print axioms NestedStore.NStoreTy.no_bad_seal
#print axioms NestedStore.NStoreTy.eval
#print axioms NestedStore.NStoreTy.lookup_safe
#print axioms NestedStore.NStoreTy.path_safe
#print axioms NestedStore.NStoreTy.no_bad_meta
#print axioms NestedStore.nil_seals
#print axioms NestedStore.consistent_nil_store
#print axioms NestedStore.NStoreTy.seals_backed

-- NestedStore/Subst.lean
#print axioms NestedStore.instSeal_esubst
#print axioms NestedStore.Meta.flat_esubst
#print axioms NestedStore.Metas.flatWith_esubst
#print axioms NestedStore.levelMap_lift_outer
#print axioms NestedStore.LevelMap.lift
#print axioms NestedStore.below_levelMap
#print axioms NestedStore.onlyRoot_levelMap
#print axioms NestedStore.KeyCoh.map
#print axioms NestedStore.MetaOk.esubst
#print axioms NestedStore.MetasOk.esubst
#print axioms NestedStore.MetaOk.esubst_outer
#print axioms NestedStore.flatTab_esubst
#print axioms NestedStore.MetaBacked.esubst
#print axioms NestedStore.MetasBacked.esubst
#print axioms NestedStore.path_subst_ecomp_id
#print axioms NestedStore.ty_subst_ecomp_id
#print axioms NestedStore.ecomp_id_lift
#print axioms NestedStore.Meta.rename_eq
#print axioms NestedStore.ADefs.rename_eq
#print axioms NestedStore.MetaOk.rename_outer
#print axioms NestedStore.SealRen.toSub
#print axioms NestedStore.flatTab_rename
#print axioms NestedStore.MetaBacked.rename

-- NestedValues/NoClaim.lean
#print axioms SealSource.NoClaims.empty
#print axioms SealSource.NoClaims.lift
#print axioms SealSource.NoClaims.matches

-- OpenedAlloc/Caller.lean
#print axioms OpenedAlloc.P_G_adm
#print axioms OpenedAlloc.P_G_lift
#print axioms OpenedAlloc.P_G_safety
#print axioms OpenedAlloc.P_G_reached
#print axioms OpenedAlloc.call_reduct_G
#print axioms OpenedAlloc.P_G_and_reduct

-- OpenedAlloc/Elab.lean
#print axioms OpenedAlloc.gelab
#print axioms OpenedAlloc.gelab_sub
#print axioms OpenedAlloc.gelab_def
#print axioms OpenedAlloc.gelab_defs
#print axioms OpenedAlloc.galloc_elab
#print axioms OpenedAlloc.galloc_adm
#print axioms OpenedAlloc.galloc_lift
#print axioms OpenedAlloc.galloc_lift_known
#print axioms OpenedAlloc.galloc_safety

-- OpenedAlloc/Old.lean
#print axioms OpenedAlloc.P_typed_np
#print axioms OpenedAlloc.P_G_is_old

-- OpenedAlloc/Rules.lean

-- OpenedFragment/Clause.lean
#print axioms OpenedFragment.fragment_opened
#print axioms OpenedFragment.fragment_clause
#print axioms OpenedFragment.pdef_clause
#print axioms OpenedFragment.plit_elab

-- OpenedFragment/Elab.lean
#print axioms OpenedFragment.noS_tm_esubst
#print axioms OpenedFragment.noS_val_esubst
#print axioms OpenedFragment.noS_def_esubst
#print axioms OpenedFragment.noS_defs_esubst
#print axioms OpenedFragment.plain_tm_noS
#print axioms OpenedFragment.plain_val_noS
#print axioms OpenedFragment.plain_def_noS
#print axioms OpenedFragment.plain_defs_noS
#print axioms OpenedFragment.NAnnot.path
#print axioms OpenedFragment.NAnnot.val
#print axioms OpenedFragment.NAnnot.toB
#print axioms OpenedFragment.NAnnot.lam
#print axioms OpenedFragment.NAnnot.tm
#print axioms OpenedFragment.NAnnot.init
#print axioms OpenedFragment.NAnnot.sub
#print axioms OpenedFragment.fselab
#print axioms OpenedFragment.fselab_def
#print axioms OpenedFragment.fselab_defs
#print axioms OpenedFragment.fragment_elab

-- OpenedFragment/Instances.lean
#print axioms OpenedFragment.red_opened_tf
#print axioms OpenedFragment.red_clause_src
#print axioms OpenedFragment.red_plit_tf
#print axioms OpenedFragment.red_lit_src
#print axioms OpenedFragment.red_gain
#print axioms OpenedFragment.ctr_src_plain_tf
#print axioms OpenedFragment.ctr_src_not_tf
#print axioms OpenedFragment.ctr_clause_src
#print axioms OpenedFragment.tf_is_of_the_derivation

-- OpenedFragment/Source.lean
#print axioms OpenedFragment.tyTF_of_path
#print axioms OpenedFragment.subTF_all
#print axioms OpenedFragment.tyTF_path
#print axioms OpenedFragment.embed_tf
#print axioms OpenedFragment.embedDef_tf
#print axioms OpenedFragment.embedDefs_tf
#print axioms OpenedFragment.embedSub_tf

-- OpenedPilot/Counter.lean
#print axioms OpenedPilot.dk_open
#print axioms OpenedPilot.Tk_open
#print axioms OpenedPilot.Mctr_shape
#print axioms OpenedPilot.Mctr_typed
#print axioms OpenedPilot.Mctr_ok
#print axioms OpenedPilot.Mctr_backed
#print axioms OpenedPilot.ctrD_typed
#print axioms OpenedPilot.ctrD_erase
#print axioms OpenedPilot.ctrD_backed
#print axioms OpenedPilot.ctr_reskel_eq
#print axioms OpenedPilot.ctr_reskel_not_backed
#print axioms OpenedPilot.reskel_backing_refuted
#print axioms OpenedPilot.shape_forces
#print axioms OpenedPilot.erase_forces
#print axioms OpenedPilot.sealed_form_fails
#print axioms OpenedPilot.ctrD2_typed
#print axioms OpenedPilot.ctrD2_erase
#print axioms OpenedPilot.ctrD2_backed
#print axioms OpenedPilot.ctrD2_noS
#print axioms OpenedPilot.ctrD2_reskel_backed
#print axioms OpenedPilot.ctr_clause_alt

-- OpenedPilot/Instance.lean
#print axioms OpenedPilot.DOo_noS
#print axioms OpenedPilot.DOo_backed
#print axioms OpenedPilot.red_clause
#print axioms OpenedPilot.red_lit_elab
#print axioms OpenedPilot.stored_is_reskel_o
#print axioms OpenedPilot.red_built_is_redA
#print axioms OpenedPilot.redA_uniform
#print axioms OpenedPilot.pilot_buys

-- OpenedPilot/Reskel.lean
#print axioms OpenedPilot.noS_bound
#print axioms OpenedPilot.noS_reskel_bound
#print axioms OpenedPilot.tm_reskel_backed
#print axioms OpenedPilot.val_reskel_backed
#print axioms OpenedPilot.def_reskel_backed
#print axioms OpenedPilot.defs_reskel_backed
#print axioms OpenedPilot.reskelSelf_backed

-- OpenedPilot/Rule.lean
#print axioms OpenedPilot.pilot_stored
#print axioms OpenedPilot.pilot_def_of
#print axioms OpenedPilot.pilot_def_noS
#print axioms OpenedPilot.plit_of_clause

-- OpenedPilot/Sealed.lean
#print axioms OpenedPilot.metaOk_iff_agree
#print axioms OpenedPilot.valS_reskel_backed_iff
#print axioms OpenedPilot.valS_reskel_backed_noS_iff
#print axioms OpenedPilot.ctr_sealed_iff
#print axioms OpenedPilot.ctr_exact

-- OpenedRec/Closure.lean
#print axioms OpenedRec.noS_tm_rename
#print axioms OpenedRec.noS_val_rename
#print axioms OpenedRec.noS_def_rename
#print axioms OpenedRec.noS_defs_rename
#print axioms OpenedRec.noS_tm_reskel
#print axioms OpenedRec.noS_val_reskel
#print axioms OpenedRec.noS_def_reskel
#print axioms OpenedRec.noS_defs_reskel
#print axioms OpenedRec.noS_reskelSelf

-- OpenedRec/Elab.lean
#print axioms OpenedRec.felab
#print axioms OpenedRec.felab_sub
#print axioms OpenedRec.felab_def
#print axioms OpenedRec.felab_defs
#print axioms OpenedRec.frag_elab
#print axioms OpenedRec.frag_adm
#print axioms OpenedRec.frag_lift
#print axioms OpenedRec.frag_safety

-- OpenedRec/Examples.lean
#print axioms OpenedRec.red_openedF_incl
#print axioms OpenedRec.red_F_elab
#print axioms OpenedRec.red_new_and_old
#print axioms OpenedRec.no_translation_back
#print axioms OpenedRec.wr_open1_ty
#print axioms OpenedRec.wr_open1_ds
#print axioms OpenedRec.wr_elab
#print axioms OpenedRec.red_depth
#print axioms OpenedRec.wr_depth
#print axioms OpenedRec.empty_lift

-- OpenedRec/Rules.lean

-- OpenedSubst/Instances.lean
#print axioms OpenedSubst.call_subst_F
#print axioms OpenedSubst.subst_fragment_and_old
#print axioms OpenedSubst.call_and_reduct
#print axioms OpenedSubst.red_subst_elab
#print axioms OpenedSubst.WIq_at_o
#print axioms OpenedSubst.wrX_open1
#print axioms OpenedSubst.wrX_subst_eq
#print axioms OpenedSubst.wr_subst_elab
#print axioms OpenedSubst.wrO_subst_eq
#print axioms OpenedSubst.wrX_depth
#print axioms OpenedSubst.wrO_depth
#print axioms OpenedSubst.subst_depths
#print axioms OpenedSubst.subst_claims

-- OpenedSubst/Paths.lean

-- OpenedSubst/Subst.lean

-- OuterStore/Canon.lean
#print axioms OuterStore.sem_alias
#print axioms OuterStore.sem_alias_dec
#print axioms OuterStore.bridge_pq
#print axioms OuterStore.bridge_qp
#print axioms OuterStore.sem_repl
#print axioms OuterStore.sem_path
#print axioms OuterStore.sem_sub
#print axioms OuterStore.canon
#print axioms OuterStore.app_inv
#print axioms OuterStore.app_of_canon
#print axioms OuterStore.app_of_canonical
#print axioms OuterStore.app_typed_core
#print axioms OuterStore.app_typed
#print axioms OuterStore.red_app_typed

-- OuterStore/Defs.lean
#print axioms OuterStore.DefOK.subst
#print axioms OuterStore.DefsOK.subst
#print axioms OuterStore.fmethod
#print axioms OuterStore.gmethod
#print axioms OuterStore.DefsOK.openAt
#print axioms OuterStore.fconvDef
#print axioms OuterStore.fconvDefs
#print axioms OuterStore.gconvDef
#print axioms OuterStore.gconvDefs
#print axioms OuterStore.defs_open_lift
#print axioms OuterStore.storeOK_there
#print axioms OuterStore.storeOK_lam
#print axioms OuterStore.storeOK_new
#print axioms OuterStore.storeOK

-- OuterStore/Instances.lean
#print axioms OuterStore.store2_plain
#print axioms OuterStore.stores_from_program
#print axioms OuterStore.call_spine
#print axioms OuterStore.call_from_store
#print axioms OuterStore.h_canon
#print axioms OuterStore.store3_plain
#print axioms OuterStore.fieldCall_spine
#print axioms OuterStore.m_id_step
#print axioms OuterStore.fieldCall_from_store
#print axioms OuterStore.aliasCall_spine
#print axioms OuterStore.w_al_step
#print axioms OuterStore.w_al_id_lookups
#print axioms OuterStore.aliasCall_from_store
#print axioms OuterStore.storek_plain
#print axioms OuterStore.claimCall_spine
#print axioms OuterStore.k_lookups
#print axioms OuterStore.claimCall_from_store
#print axioms OuterStore.stored_plain
#print axioms OuterStore.f_lookups
#print axioms OuterStore.detour
#print axioms OuterStore.sel1_not_sem

-- OuterStore/Lookup.lean
#print axioms OuterStore.LEq.refl
#print axioms OuterStore.LEq.symm
#print axioms OuterStore.LEq.trans
#print axioms OuterStore.LEq.sel
#print axioms OuterStore.LEq.ext
#print axioms OuterStore.lstep_ext
#print axioms OuterStore.lookups_after_step
#print axioms OuterStore.LEq.of_step
#print axioms OuterStore.lookups_step_val
#print axioms OuterStore.tySize_subst
#print axioms OuterStore.decSize_subst
#print axioms OuterStore.tySize_pos
#print axioms OuterStore.sem_top
#print axioms OuterStore.sem_bot
#print axioms OuterStore.sem_and
#print axioms OuterStore.sem_fld
#print axioms OuterStore.sem_typ
#print axioms OuterStore.sem_sel
#print axioms OuterStore.sem_sngl
#print axioms OuterStore.sem_mu
#print axioms OuterStore.sem_all
#print axioms OuterStore.get_last
#print axioms OuterStore.get_older
#print axioms OuterStore.sem_def
#print axioms OuterStore.sem_defs
#print axioms OuterStore.sem_var

-- OuterStore/Store.lean

-- OuterStore/Structure.lean
#print axioms OuterStore.ty_wk
#print axioms OuterStore.tm_wk
#print axioms OuterStore.defs_wk
#print axioms OuterStore.path_wk
#print axioms OuterStore.ty_id
#print axioms OuterStore.tm_id
#print axioms OuterStore.defs_id
#print axioms OuterStore.path_id
#print axioms OuterStore.clSub_wk
#print axioms OuterStore.clSub_id

-- PathDecomp/Checks.lean
#print axioms PathDecomp.aSub3
#print axioms PathDecomp.aOut3_split
#print axioms PathDecomp.aOut3_stop
#print axioms PathDecomp.out3_term
#print axioms PathDecomp.cOut3_view
#print axioms PathDecomp.out3_next
#print axioms PathDecomp.aSub4
#print axioms PathDecomp.cOut4_from
#print axioms PathDecomp.cOut4_stop
#print axioms PathDecomp.out4_term
#print axioms PathDecomp.out4_next
#print axioms PathDecomp.kCont_split
#print axioms PathDecomp.kOut_split
#print axioms PathDecomp.kBody'_tm
#print axioms PathDecomp.kOut_form
#print axioms PathDecomp.kOut_plug
#print axioms PathDecomp.kOut_depth
#print axioms PathDecomp.kInit_tm
#print axioms PathDecomp.kCont_tm
#print axioms PathDecomp.kIn_tm
#print axioms PathDecomp.kOut_tm
#print axioms PathDecomp.kBase_tm
#print axioms PathDecomp.oSub3
#print axioms PathDecomp.pOut_split
#print axioms PathDecomp.pOut_stop
#print axioms PathDecomp.soOut3_split
#print axioms PathDecomp.so_boundary

-- PathDecomp/Output.lean
#print axioms PathDecomp.retype_rfl
#print axioms PathDecomp.split_gretype
#print axioms PathDecomp.retype_heq
#print axioms PathDecomp.retype_T
#print axioms PathDecomp.retype_base
#print axioms PathDecomp.retype_typing
#print axioms PathDecomp.retype_frames
#print axioms PathDecomp.retype_depth
#print axioms PathDecomp.retype_plug
#print axioms PathDecomp.retype_nil
#print axioms PathDecomp.retype_snoc
#print axioms PathDecomp.append_app
#print axioms PathDecomp.split_ty_sub_stopped
#print axioms PathDecomp.split_ty_sub
#print axioms PathDecomp.split_wraps
#print axioms PathDecomp.subs_snoc
#print axioms PathDecomp.subs_nil
#print axioms PathDecomp.subs_stop
#print axioms PathDecomp.subs_base
#print axioms PathDecomp.subs_plug
#print axioms PathDecomp.sub_pos
#print axioms PathDecomp.subs_pos
#print axioms PathDecomp.typing_heq_of_eq
#print axioms PathDecomp.tmOK_heq
#print axioms PathDecomp.split_letPathOut
#print axioms PathDecomp.split_letPathWrapOut
#print axioms PathDecomp.split_pathOut
#print axioms PathDecomp.pathSplit_plug
#print axioms PathDecomp.pathSplit_base
#print axioms PathDecomp.pathSplit_stopped
#print axioms PathDecomp.pathBase_depth
#print axioms PathDecomp.pathSplit_let
#print axioms PathDecomp.pathLet_base_tm
#print axioms PathDecomp.stepOut_letPath_under
#print axioms PathDecomp.stepOut_letPath_term
#print axioms PathDecomp.pathOut_tm
#print axioms PathDecomp.next_path_path
#print axioms PathDecomp.next_path_fn

-- PathDecomp/Subst.lean
#print axioms PathDecomp.sb_let
#print axioms PathDecomp.sb_sub
#print axioms PathDecomp.subst_lett
#print axioms PathDecomp.follow_subst
#print axioms PathDecomp.not_follow_subst
#print axioms PathDecomp.follow_subst_iff
#print axioms PathDecomp.stopped_subst
#print axioms PathDecomp.stopped_subst_iff
#print axioms PathDecomp.sbWraps_nil
#print axioms PathDecomp.sbWraps_snoc
#print axioms PathDecomp.sbWraps_length
#print axioms PathDecomp.sb_wraps
#print axioms PathDecomp.sbFrames_nil
#print axioms PathDecomp.sbFrames_snoc
#print axioms PathDecomp.sbFrames_depth
#print axioms PathDecomp.sbFrames_tm
#print axioms PathDecomp.sbFrames_plug
#print axioms PathDecomp.sbFrames_plug_cast
#print axioms PathDecomp.stop_sb
#print axioms PathDecomp.wrap_sb
#print axioms PathDecomp.frame_sb
#print axioms PathDecomp.sub_sb
#print axioms PathDecomp.sb_plug
#print axioms PathDecomp.split_sb_stopped
#print axioms PathDecomp.split_sb_let
#print axioms PathDecomp.split_sb_sub
#print axioms PathDecomp.split_sb
#print axioms PathDecomp.split_sb_plug
#print axioms PathDecomp.split_sb_depth
#print axioms PathDecomp.gsubst_tm_def
#print axioms PathDecomp.split_gsubst

-- PathLet/Bind.lean
#print axioms PathLet.letPathOut_def
#print axioms PathLet.letPathWrapOut_nil
#print axioms PathLet.letPathWrapOut_one
#print axioms PathLet.letPathWrapOut_snoc
#print axioms PathLet.let_path_input
#print axioms PathLet.letPathOut_tm
#print axioms PathLet.let_path_base_tm
#print axioms PathLet.imgOK_of_plain
#print axioms PathLet.let_path_base_tm_plain
#print axioms PathLet.let_path_wrap_iff
#print axioms PathLet.let_path_wrap_tm
#print axioms PathLet.let_path_wrap_tm_uniform
#print axioms PathLet.let_path_wrap_tm_plain
#print axioms PathLet.let_path_iff_of_eq
#print axioms PathLet.let_path_of_eq
#print axioms PathLet.let_path_plain_of_eq
#print axioms PathLet.red_let_path_wrap
#print axioms PathLet.red_let_path_wrap_plain
#print axioms PathLet.red_let_path_store

-- PathLet/Boundary.lean
#print axioms PathLet.imgCont_tm
#print axioms PathLet.imgLet_tm
#print axioms PathLet.imgLet_row
#print axioms PathLet.imgOut_form
#print axioms PathLet.imgOut_full
#print axioms PathLet.imgOut_not_tm
#print axioms PathLet.imgLetGood_tm
#print axioms PathLet.imgGood_row
#print axioms PathLet.imgGoodOut_tm
#print axioms PathLet.imgGoodOut_form
#print axioms PathLet.imgLet_boundary
#print axioms PathLet.zLet_tm
#print axioms PathLet.zWrapped_tm
#print axioms PathLet.zImg
#print axioms PathLet.zBaseOut_tm
#print axioms PathLet.zBaseOut_eq
#print axioms PathLet.zOut_form
#print axioms PathLet.zOut_eq
#print axioms PathLet.zOut_not_tm
#print axioms PathLet.zLet_boundary
#print axioms PathLet.lamLet_tm
#print axioms PathLet.lamWrapped_tm
#print axioms PathLet.lamOut_tm
#print axioms PathLet.lamOut_form
#print axioms PathLet.lamLet_conditional

-- PathLet/Chain.lean
#print axioms PathLet.binderBody_tm
#print axioms PathLet.stB_fn
#print axioms PathLet.b_declared
#print axioms PathLet.fB_declared
#print axioms PathLet.bCall_tm
#print axioms PathLet.bCall_cmp
#print axioms PathLet.bOut_tm
#print axioms PathLet.bOut_form
#print axioms PathLet.bOut_wraps
#print axioms PathLet.bInit_img
#print axioms PathLet.bOut2_tm
#print axioms PathLet.bOut2_form
#print axioms PathLet.bOut2_parts
#print axioms PathLet.bOut2_decl
#print axioms PathLet.bOut3_tm
#print axioms PathLet.bOut3_form
#print axioms PathLet.bOut3_dcl
#print axioms PathLet.b_lookups
#print axioms PathLet.fB_lookups
#print axioms PathLet.b_step1
#print axioms PathLet.b_step2
#print axioms PathLet.b_step3
#print axioms PathLet.b_red1
#print axioms PathLet.b_red2
#print axioms PathLet.b_red3
#print axioms PathLet.b_trace

-- PreciseSel/Canon.lean
#print axioms PreciseSel.mn_alias
#print axioms PreciseSel.mn_alias_dec
#print axioms PreciseSel.mn_repl
#print axioms PreciseSel.mn_replDec
#print axioms PreciseSel.precTy_var
#print axioms PreciseSel.precTy_rec_elim
#print axioms PreciseSel.precTy_new_elim
#print axioms PreciseSel.precTy_sub
#print axioms PreciseSel.andProj_prec
#print axioms PreciseSel.prec_at
#print axioms PreciseSel.gclaim_inv
#print axioms PreciseSel.storeFacts
#print axioms PreciseSel.mn_path
#print axioms PreciseSel.mn_sub
#print axioms PreciseSel.sel_canon
#print axioms PreciseSel.sel_app_core
#print axioms PreciseSel.sel_app_typed
#print axioms PreciseSel.sel_red_app_typed

-- PreciseSel/Claims.lean
#print axioms PreciseSel.rhs_substPath_weaken
#print axioms PreciseSel.lstep_weaken
#print axioms PreciseSel.Ext.refl
#print axioms PreciseSel.Ext.older
#print axioms PreciseSel.MemDef.ext
#print axioms PreciseSel.mn_sel_elim
#print axioms PreciseSel.mn_sel_upper
#print axioms PreciseSel.jclaim_inv
#print axioms PreciseSel.jOK_trans
#print axioms PreciseSel.jOK_and2
#print axioms PreciseSel.jOK_fld
#print axioms PreciseSel.jOK_sngl_pq
#print axioms PreciseSel.jOK_sngl_qp
#print axioms PreciseSel.jOK_sel2
#print axioms PreciseSel.jOK_sel1
#print axioms PreciseSel.jsub_sound
#print axioms PreciseSel.claims_old
#print axioms PreciseSel.claims_lam
#print axioms PreciseSel.claims_decls
#print axioms PreciseSel.claims_root
#print axioms PreciseSel.claims_new
#print axioms PreciseSel.claimsOK
#print axioms PreciseSel.claims_ok

-- PreciseSel/Controls.lean
#print axioms PreciseSel.jOK_top
#print axioms PreciseSel.jOK_refl
#print axioms PreciseSel.jOK_inj
#print axioms PreciseSel.single_ok
#print axioms PreciseSel.empty_j
#print axioms PreciseSel.stored_root
#print axioms PreciseSel.stored_j
#print axioms PreciseSel.a_F_prec
#print axioms PreciseSel.detourFun_spine
#print axioms PreciseSel.detourCall_spine
#print axioms PreciseSel.detour_body
#print axioms PreciseSel.detour_from_store
#print axioms PreciseSel.vO_tree_j
#print axioms PreciseSel.store1_root
#print axioms PreciseSel.store1_j
#print axioms PreciseSel.store2_root
#print axioms PreciseSel.store2_j
#print axioms PreciseSel.storek_root
#print axioms PreciseSel.storek_j
#print axioms PreciseSel.cyclic_member
#print axioms PreciseSel.cyclic_witness
#print axioms PreciseSel.cyclic_compat
#print axioms PreciseSel.cyclic_unfold
#print axioms PreciseSel.cyclic_alone_aux
#print axioms PreciseSel.cyclic_alone
#print axioms PreciseSel.call_sel_spine
#print axioms PreciseSel.call_sel
#print axioms PreciseSel.claimCall_sel
#print axioms PreciseSel.storeb_plain
#print axioms PreciseSel.storeb_root
#print axioms PreciseSel.storeb_j
#print axioms PreciseSel.bottom_member
#print axioms PreciseSel.bottom_no_witness
#print axioms PreciseSel.bA_bot_spine
#print axioms PreciseSel.bottom_followed
#print axioms PreciseSel.a_claim_self
#print axioms PreciseSel.loB4_ok
#print axioms PreciseSel.store4_plain
#print axioms PreciseSel.store4_root
#print axioms PreciseSel.treeA4_j
#print axioms PreciseSel.treeB4_j
#print axioms PreciseSel.store4_j
#print axioms PreciseSel.a4_claim
#print axioms PreciseSel.b4_claim
#print axioms PreciseSel.b4_member
#print axioms PreciseSel.older_upper_compat
#print axioms PreciseSel.b4_decl_prec
#print axioms PreciseSel.chainFun_spine
#print axioms PreciseSel.f4_lookups
#print axioms PreciseSel.chain_from_store

-- PreciseSel/Meaning.lean
#print axioms PreciseSel.MemDef.unique
#print axioms PreciseSel.src_member
#print axioms PreciseSel.mn_def
#print axioms PreciseSel.mn_defs
#print axioms PreciseSel.mn_var
#print axioms PreciseSel.covers_at
#print axioms PreciseSel.get_single
#print axioms PreciseSel.Covers.older
#print axioms PreciseSel.Covers.last
#print axioms PreciseSel.part_pinv
#print axioms PreciseSel.prec_inv
#print axioms PreciseSel.prec_decl

-- PublicClaim/Control.lean
#print axioms PublicClaim.Control.claim_lift
#print axioms PublicClaim.Control.valid_claim_free
#print axioms PublicClaim.Control.Dz_root
#print axioms PublicClaim.Control.no_lower_claim_free
#print axioms PublicClaim.Control.tree_rejected_claim_free
#print axioms PublicClaim.Control.caller_no_claim
#print axioms PublicClaim.Control.ret_tree_rejected
#print axioms PublicClaim.Control.ret_down_typed
#print axioms PublicClaim.Control.ret_down_adm
#print axioms PublicClaim.Control.ret_down_safety
#print axioms PublicClaim.Control.ret_down_lift
#print axioms PublicClaim.Control.direct_claim
#print axioms PublicClaim.Control.direct_down_adm
#print axioms PublicClaim.Control.direct_down_safety

-- PublicClaim/Cyclic.lean
#print axioms PublicClaim.Cyclic.Ez_root
#print axioms PublicClaim.Cyclic.no_lowerE_claim_free
#print axioms PublicClaim.Cyclic.treeE_rejected_claim_free
#print axioms PublicClaim.Cyclic.rel_claim
#print axioms PublicClaim.Cyclic.ret_treeE_rejected
#print axioms PublicClaim.Cyclic.ret_cdown_typed
#print axioms PublicClaim.Cyclic.ret_cdown_adm
#print axioms PublicClaim.Cyclic.ret_cdown_safety
#print axioms PublicClaim.Cyclic.ret_cdown_lift
#print axioms PublicClaim.Cyclic.direct_cdown_adm
#print axioms PublicClaim.Cyclic.direct_cdown_safety

-- PublicClaim/Mode.lean
#print axioms PublicClaim.Agree.consSelf
#print axioms PublicClaim.Agree.top
#print axioms PublicClaim.tree_ctx_irrelevant
#print axioms PublicClaim.jsub_ctx_irrelevant
#print axioms PublicClaim.Control.control_tree_any_ctx
#print axioms PublicClaim.Control.control_tree_no_ctx

-- PublicClaim/Model.lean
#print axioms PublicClaim.tySize_subst
#print axioms PublicClaim.decSize_subst
#print axioms PublicClaim.tySize_substPath
#print axioms PublicClaim.interp_top
#print axioms PublicClaim.interp_bot
#print axioms PublicClaim.interp_and
#print axioms PublicClaim.interp_trm
#print axioms PublicClaim.interp_typ
#print axioms PublicClaim.interp_sel
#print axioms PublicClaim.interp_sngl
#print axioms PublicClaim.interp_all
#print axioms PublicClaim.interp_mu
#print axioms PublicClaim.jpath_sound
#print axioms PublicClaim.jsub_sound
#print axioms PublicClaim.no_jsub
#print axioms PublicClaim.no_jpath
#print axioms PublicClaim.level_lt
#print axioms PublicClaim.level_here_only

-- PublicClaim/Run.lean
#print axioms PublicClaim.Run.r1
#print axioms PublicClaim.Run.r2
#print axioms PublicClaim.Run.r3
#print axioms PublicClaim.Run.r4
#print axioms PublicClaim.Run.r5
#print axioms PublicClaim.Run.cyc_run
#print axioms PublicClaim.Run.cyc_end
#print axioms PublicClaim.Run.cyc_end_safe
#print axioms PublicClaim.Run.cyc_lifted

-- ReachElab/Annot.lean
#print axioms ReachElab.MO_shape
#print axioms ReachElab.vOA_typed
#print axioms ReachElab.MO_typed
#print axioms ReachElab.MO_ok
#print axioms ReachElab.MO_tab
#print axioms ReachElab.MO_backed
#print axioms ReachElab.litAt_erase
#print axioms ReachElab.dOpen_erase
#print axioms ReachElab.stored_is_reskel
#print axioms ReachElab.litVar_typed
#print axioms ReachElab.litAt_backed
#print axioms ReachElab.litVar_backed
#print axioms ReachElab.Qo_typed
#print axioms ReachElab.Qo_path
#print axioms ReachElab.callA_typed
#print axioms ReachElab.Qo_backed
#print axioms ReachElab.callA_backed
#print axioms ReachElab.aP_erase
#print axioms ReachElab.aP_typed
#print axioms ReachElab.aP_backed
#print axioms ReachElab.aP_adm
#print axioms ReachElab.aP_lift
#print axioms ReachElab.aP_reached
#print axioms ReachElab.aP_safety

-- ReachElab/Bridge.lean
#print axioms ReachElab.P_initial
#print axioms ReachElab.P_lifting
#print axioms ReachElab.P_reached
#print axioms ReachElab.P_reached_safe
#print axioms ReachElab.P_annotated_and_source

-- ReachElab/Run.lean
#print axioms ReachElab.seal1
#print axioms ReachElab.seal2
#print axioms ReachElab.arg_ev_run
#print axioms ReachElab.store_erase
#print axioms ReachElab.rest_repl
#print axioms ReachElab.call_narrow
#print axioms ReachElab.lamAt2
#print axioms ReachElab.arg_weakened
#print axioms ReachElab.call_subst
#print axioms ReachElab.s01
#print axioms ReachElab.s12
#print axioms ReachElab.s23
#print axioms ReachElab.s34
#print axioms ReachElab.s45
#print axioms ReachElab.s56
#print axioms ReachElab.s67
#print axioms ReachElab.run01
#print axioms ReachElab.run13
#print axioms ReachElab.run35
#print axioms ReachElab.run56
#print axioms ReachElab.run67
#print axioms ReachElab.run06
#print axioms ReachElab.run
#print axioms ReachElab.final7
#print axioms ReachElab.erase1
#print axioms ReachElab.erase3
#print axioms ReachElab.erase5
#print axioms ReachElab.erase6
#print axioms ReachElab.erase7
#print axioms ReachElab.ok0
#print axioms ReachElab.ok1
#print axioms ReachElab.ok3
#print axioms ReachElab.ok5
#print axioms ReachElab.ok6
#print axioms ReachElab.ok7
#print axioms ReachElab.redA_typed
#print axioms ReachElab.redA_backed
#print axioms ReachElab.redA_erase
#print axioms ReachElab.opened_annotated
#print axioms ReachElab.opened_erase
#print axioms ReachElab.opened_not_pdot
#print axioms ReachElab.annotated_not_source

-- ReachSubst/Closed.lean
#print axioms ReachSubst.Δs_lookup
#print axioms ReachSubst.Δh_lookup

-- ReachSubst/Control.lean
#print axioms ReachSubst.Q_body

-- ReachSubst/General.lean
#print axioms ReachSubst.z_ok1
#print axioms ReachSubst.w_ok1
#print axioms ReachSubst.z_ok2g
#print axioms ReachSubst.full_z
#print axioms ReachSubst.full_zg
#print axioms ReachSubst.level_root
#print axioms ReachSubst.jvalid_child_g
#print axioms ReachSubst.child_full_g
#print axioms ReachSubst.kids_full_g
#print axioms ReachSubst.tree_flat_full_g
#print axioms ReachSubst.tree_satCl_g
#print axioms ReachSubst.no_fresh_g
#print axioms ReachSubst.no_opened_g
#print axioms ReachSubst.no_root_defs_g
#print axioms ReachSubst.rev_gen

-- ReachSubst/Reached.lean
#print axioms ReachSubst.sat_Gs1
#print axioms ReachSubst.sat_Gs2
#print axioms ReachSubst.full_s
#print axioms ReachSubst.satCl_Δs
#print axioms ReachSubst.star_not_typed
#print axioms ReachSubst.sat_Gh1
#print axioms ReachSubst.sat_Gh2
#print axioms ReachSubst.full_h
#print axioms ReachSubst.satCl_Δh
#print axioms ReachSubst.reached_not_typed
#print axioms ReachSubst.arg_not_pdot
#print axioms ReachSubst.reached_subst
#print axioms ReachSubst.reached_boundary

-- ReachSubst/Trace.lean
#print axioms ReachSubst.body_weaken
#print axioms ReachSubst.h_get
#print axioms ReachSubst.h_lookups
#print axioms ReachSubst.reduct_eq
#print axioms ReachSubst.reduct_ty_eq
#print axioms ReachSubst.step1
#print axioms ReachSubst.step2
#print axioms ReachSubst.step3
#print axioms ReachSubst.trace

-- RelBounds/Counter.lean
#print axioms RelBounds.Counter.unweaken_succ
#print axioms RelBounds.Counter.claim_weaken
#print axioms RelBounds.Counter.valid_q
#print axioms RelBounds.Counter.cex_upper_claim_free
#print axioms RelBounds.Counter.cex_lower_rewrite_rejected
#print axioms RelBounds.Counter.cex_rejected

-- RelBounds/Family.lean
#print axioms RelBounds.own_claim
#print axioms RelBounds.lit_pub_adm

-- RelBounds/Instances.lean
#print axioms RelBounds.cyc_lit
#print axioms RelBounds.cyc_type
#print axioms RelBounds.cyc_tree
#print axioms RelBounds.cyc_pubty

-- RelBounds/Narrow.lean
#print axioms RelBounds.Narrow.oneClaim_at
#print axioms RelBounds.Narrow.valid_two
#print axioms RelBounds.Narrow.narrow_rejected

-- RelBounds/Open.lean
#print axioms RelBounds.open_lift
#print axioms RelBounds.open_weaken

-- RelBounds/Two.lean
#print axioms RelBounds.Two.member_def
#print axioms RelBounds.Two.anchors_distinct
#print axioms RelBounds.Two.caller_no_claim
#print axioms RelBounds.Two.two_tree
#print axioms RelBounds.Two.two_typed
#print axioms RelBounds.Two.two_adm
#print axioms RelBounds.Two.two_safety
#print axioms RelBounds.Two.two_lift
#print axioms RelBounds.Two.r1
#print axioms RelBounds.Two.r2
#print axioms RelBounds.Two.r3
#print axioms RelBounds.Two.r4
#print axioms RelBounds.Two.r5
#print axioms RelBounds.Two.r6
#print axioms RelBounds.Two.r7
#print axioms RelBounds.Two.two_run
#print axioms RelBounds.Two.two_end
#print axioms RelBounds.Two.two_stores
#print axioms RelBounds.Two.two_end_safe
#print axioms RelBounds.Two.two_lifted

-- ResultCore/Candidate.lean
#print axioms ResultCore.Candidate.candA_typed
#print axioms ResultCore.Candidate.get_n
#print axioms ResultCore.Candidate.MG_typed
#print axioms ResultCore.Candidate.MG_ok
#print axioms ResultCore.Candidate.MG_backed
#print axioms ResultCore.Candidate.outerA_backed
#print axioms ResultCore.Candidate.Pxn_typed
#print axioms ResultCore.Candidate.Q₀_typed
#print axioms ResultCore.Candidate.Q₀_path
#print axioms ResultCore.Candidate.tabG
#print axioms ResultCore.Candidate.tabG_cons
#print axioms ResultCore.Candidate.Q₀_backed
#print axioms ResultCore.Candidate.candS_typed
#print axioms ResultCore.Candidate.candS_backed
#print axioms ResultCore.Candidate.candS_erase
#print axioms ResultCore.Candidate.Rn_typed
#print axioms ResultCore.Candidate.Parg_typed
#print axioms ResultCore.Candidate.Pm_typed
#print axioms ResultCore.Candidate.client_typed
#print axioms ResultCore.Candidate.client_backed
#print axioms ResultCore.Candidate.ret_erase
#print axioms ResultCore.Candidate.gcall_typed
#print axioms ResultCore.Candidate.ret_adm
#print axioms ResultCore.Candidate.lamAt2
#print axioms ResultCore.Candidate.seal2
#print axioms ResultCore.Candidate.client_repl
#print axioms ResultCore.Candidate.id_run
#print axioms ResultCore.Candidate.cert_run
#print axioms ResultCore.Candidate.head_run
#print axioms ResultCore.Candidate.run_a
#print axioms ResultCore.Candidate.run_b
#print axioms ResultCore.Candidate.run_c
#print axioms ResultCore.Candidate.run_d
#print axioms ResultCore.Candidate.run_e
#print axioms ResultCore.Candidate.run_f
#print axioms ResultCore.Candidate.run_g
#print axioms ResultCore.Candidate.run_h
#print axioms ResultCore.Candidate.run_i
#print axioms ResultCore.Candidate.run_j
#print axioms ResultCore.Candidate.run_k
#print axioms ResultCore.Candidate.run_l
#print axioms ResultCore.Candidate.ret_run
#print axioms ResultCore.Candidate.final
#print axioms ResultCore.Candidate.alloc_store
#print axioms ResultCore.Candidate.ret_ok_final
#print axioms ResultCore.Candidate.ret_source_run
#print axioms ResultCore.Candidate.arg_run
#print axioms ResultCore.Candidate.arg_typed_backed
#print axioms ResultCore.Candidate.cert_needs_seal
#print axioms ResultCore.Candidate.ret_safety
#print axioms ResultCore.Candidate.ret_lift
#print axioms ResultCore.Candidate.ret_endpoint
#print axioms ResultCore.Candidate.ret_endpoint_path

-- ResultCore/OlderTarget.lean

-- ResultCore/Target.lean

-- ResultSource/Candidate.lean
#print axioms ResultSource.Candidate.cand_same
#print axioms ResultSource.Candidate.cand_pub_premises
#print axioms ResultSource.Candidate.cert_claim
#print axioms ResultSource.Candidate.caller_no_claim
#print axioms ResultSource.Candidate.ret_typed
#print axioms ResultSource.Candidate.ret_adm
#print axioms ResultSource.Candidate.ret_safety
#print axioms ResultSource.Candidate.ret_lift
#print axioms ResultSource.Candidate.ret_lift_known
#print axioms ResultSource.Candidate.ret_end_safe
#print axioms ResultSource.Candidate.fun_body_annot
#print axioms ResultSource.Candidate.two_annotations

-- ResultSource/Lifted.lean
#print axioms ResultSource.lift_known

-- ResultSource/Pilot.lean
#print axioms ResultInterface.Source.claim_under_param
#print axioms ResultInterface.Source.alias_no_claim
#print axioms ResultInterface.Source.hoisted_typed
#print axioms ResultInterface.Source.older_typed
#print axioms ResultInterface.Source.older_nested_typed
#print axioms ResultInterface.Source.alias_typed

-- ReturnedDecomp/Checks.lean
#print axioms ReturnedDecomp.out1_split
#print axioms ReturnedDecomp.cOut1_split
#print axioms ReturnedDecomp.cOut1_base
#print axioms ReturnedDecomp.cOut1_frames
#print axioms ReturnedDecomp.aCont_cert
#print axioms ReturnedDecomp.fs3_cons
#print axioms ReturnedDecomp.out2_split
#print axioms ReturnedDecomp.cOut2_split
#print axioms ReturnedDecomp.cOut2_certs
#print axioms ReturnedDecomp.cOut2_next
#print axioms ReturnedDecomp.out3_split
#print axioms ReturnedDecomp.cOut3_split
#print axioms ReturnedDecomp.cOut3_certs
#print axioms ReturnedDecomp.cOut3_next
#print axioms ReturnedDecomp.out4_split
#print axioms ReturnedDecomp.cOut4_split
#print axioms ReturnedDecomp.cOut4_depth
#print axioms ReturnedDecomp.oFs_cons
#print axioms ReturnedDecomp.outO_split
#print axioms ReturnedDecomp.oOut2_split
#print axioms ReturnedDecomp.oOut2_certs
#print axioms ReturnedDecomp.oOut2_next
#print axioms ReturnedDecomp.oOut2_img
#print axioms ReturnedDecomp.oOut2_wraps_not_dcl
#print axioms ReturnedDecomp.oOut2_no_witness
#print axioms ReturnedDecomp.outO_no_next
#print axioms ReturnedDecomp.o_located
#print axioms ReturnedDecomp.rIn_form
#print axioms ReturnedDecomp.rIn_tm
#print axioms ReturnedDecomp.rIn_split
#print axioms ReturnedDecomp.rIn_init
#print axioms ReturnedDecomp.rInit_parts
#print axioms ReturnedDecomp.rInit_wraps_length
#print axioms ReturnedDecomp.rIn_next
#print axioms ReturnedDecomp.rIn_view
#print axioms ReturnedDecomp.rFs_view

-- ReturnedDecomp/Compose.lean
#print axioms ReturnedDecomp.append_nil
#print axioms ReturnedDecomp.append_snoc
#print axioms ReturnedDecomp.nil_append
#print axioms ReturnedDecomp.append_tm
#print axioms ReturnedDecomp.frame_heq
#print axioms ReturnedDecomp.append_plug
#print axioms ReturnedDecomp.gtm_cast_heq
#print axioms ReturnedDecomp.append_plug_cast
#print axioms ReturnedDecomp.append_ok
#print axioms ReturnedDecomp.append_depth
#print axioms ReturnedDecomp.append_conts
#print axioms ReturnedDecomp.weakFrames_append
#print axioms ReturnedDecomp.cons_nil
#print axioms ReturnedDecomp.cons_snoc
#print axioms ReturnedDecomp.cons_tm
#print axioms ReturnedDecomp.cons_plug
#print axioms ReturnedDecomp.cons_plug_cast
#print axioms ReturnedDecomp.cons_ok
#print axioms ReturnedDecomp.plug_cons_iff
#print axioms ReturnedDecomp.cons_depth
#print axioms ReturnedDecomp.weakFrames_cons
#print axioms ReturnedDecomp.view_frames
#print axioms ReturnedDecomp.view_nil
#print axioms ReturnedDecomp.view_snoc
#print axioms ReturnedDecomp.view_cons
#print axioms ReturnedDecomp.view_pos

-- ReturnedDecomp/Next.lean
#print axioms ReturnedDecomp.split_heq_ty
#print axioms ReturnedDecomp.split_agree_id
#print axioms ReturnedDecomp.split_agree_succ
#print axioms ReturnedDecomp.stepOut_decl_G
#print axioms ReturnedDecomp.stepOut_decl_Δ
#print axioms ReturnedDecomp.stepOut_cmp_G
#print axioms ReturnedDecomp.stepOut_cmp_Δ
#print axioms ReturnedDecomp.stepOut_letPath_G
#print axioms ReturnedDecomp.stepOut_letPath_Δ
#print axioms ReturnedDecomp.stepOut_decl_split
#print axioms ReturnedDecomp.stepOut_cmp_split
#print axioms ReturnedDecomp.stepOut_letPath_split
#print axioms ReturnedDecomp.stepOut_letFn_split
#print axioms ReturnedDecomp.split_plug_at
#print axioms ReturnedDecomp.alloc_split_follow
#print axioms ReturnedDecomp.alloc_split_nil
#print axioms ReturnedDecomp.alloc_split_cons
#print axioms ReturnedDecomp.splitLet_partsAt
#print axioms ReturnedDecomp.letParts_at
#print axioms ReturnedDecomp.parts_at_let
#print axioms ReturnedDecomp.let_base
#print axioms ReturnedDecomp.let_parts
#print axioms ReturnedDecomp.let_parts_T
#print axioms ReturnedDecomp.let_parts_init
#print axioms ReturnedDecomp.let_parts_cont
#print axioms ReturnedDecomp.let_parts_wraps
#print axioms ReturnedDecomp.let_base_certs
#print axioms ReturnedDecomp.let_path_cond
#print axioms ReturnedDecomp.ready_let_path
#print axioms ReturnedDecomp.let_fn_cond
#print axioms ReturnedDecomp.ready_let_fn
#print axioms ReturnedDecomp.ready_cons_path
#print axioms ReturnedDecomp.ready_cons_fn
#print axioms ReturnedDecomp.ready_path_view
#print axioms ReturnedDecomp.ready_fn_view

-- ReturnedDecomp/Plugged.lean
#print axioms ReturnedDecomp.stopped_of_not_follow
#print axioms ReturnedDecomp.not_follow_iff
#print axioms ReturnedDecomp.tm_follow
#print axioms ReturnedDecomp.cons_tm_follow
#print axioms ReturnedDecomp.wrap_nil
#print axioms ReturnedDecomp.wrap_snoc
#print axioms ReturnedDecomp.split_wraps_let
#print axioms ReturnedDecomp.under_nil
#print axioms ReturnedDecomp.under_snoc
#print axioms ReturnedDecomp.under_plug
#print axioms ReturnedDecomp.stop_under
#print axioms ReturnedDecomp.split_plug_follow
#print axioms ReturnedDecomp.split_plug_cons
#print axioms ReturnedDecomp.split_plug_view
#print axioms ReturnedDecomp.split_plug_eq
#print axioms ReturnedDecomp.plugSplit_follow
#print axioms ReturnedDecomp.plugSplit_term
#print axioms ReturnedDecomp.plugSplit_nil
#print axioms ReturnedDecomp.plugSplit_cons
#print axioms ReturnedDecomp.plugSplit_plug
#print axioms ReturnedDecomp.plug_follow_T
#print axioms ReturnedDecomp.plug_follow_base
#print axioms ReturnedDecomp.plug_follow_typing
#print axioms ReturnedDecomp.plug_follow_frames
#print axioms ReturnedDecomp.plug_follow_depth
#print axioms ReturnedDecomp.plug_cons_T
#print axioms ReturnedDecomp.plug_cons_base
#print axioms ReturnedDecomp.plug_cons_typing
#print axioms ReturnedDecomp.plug_cons_frames
#print axioms ReturnedDecomp.plug_cons_baseAt
#print axioms ReturnedDecomp.split_cons_path
#print axioms ReturnedDecomp.split_cons_val
#print axioms ReturnedDecomp.split_nil_path
#print axioms ReturnedDecomp.split_nil_val

-- RuleAudit/Erasure.lean
#print axioms RuleAudit.GTy.erase_rename
#print axioms RuleAudit.GDec.erase_rename
#print axioms RuleAudit.GTy.erase_subst
#print axioms RuleAudit.GDec.erase_subst
#print axioms RuleAudit.GTy.erase_weaken
#print axioms RuleAudit.GTy.erase_substPath
#print axioms RuleAudit.GTy.erase_later
#print axioms RuleAudit.GTy.erase_laterN
#print axioms RuleAudit.GTy.erase_and_later
#print axioms RuleAudit.GTy.erase_mu_later
#print axioms RuleAudit.GDec.erase_typL
#print axioms RuleAudit.erase_embed
#print axioms RuleAudit.erase_embedDec
#print axioms RuleAudit.Strip.erase
#print axioms RuleAudit.erase_self_later
#print axioms RuleAudit.CtxStrip.erase

-- RuleAudit/Limits.lean
#print axioms RuleAudit.def_typ_exact
#print axioms RuleAudit.def_new_exact
#print axioms RuleAudit.def_path_exact
#print axioms RuleAudit.def_lam_shape
#print axioms RuleAudit.no_empty_defs
#print axioms RuleAudit.empty_literal_untyped
#print axioms RuleAudit.no_path_of_no_var
#print axioms RuleAudit.no_closed_var
#print axioms RuleAudit.no_closed_path
#print axioms RuleAudit.ssub_head
#print axioms RuleAudit.mu_not_below_rcd
#print axioms RuleAudit.rcd_not_below_mu
#print axioms RuleAudit.iMu_Sub_erased_refuted
#print axioms RuleAudit.iSub_Mu_erased_refuted
#print axioms RuleAudit.iSub_Bind_1_erased_not_admissible
#print axioms RuleAudit.no_npath
#print axioms RuleAudit.nsub_sound
#print axioms RuleAudit.self_all_avoided
#print axioms RuleAudit.ssub_sound
#print axioms RuleAudit.selfread_avoiding_refuted
#print axioms RuleAudit.selfread_conclusion_refuted
#print axioms RuleAudit.mu_mu_unrestricted_not_admissible

-- RuleAudit/Packaging.lean
#print axioms RuleAudit.lift_empty

-- SealPaths/Alloc.lean
#print axioms SealPaths.consTab_cases
#print axioms SealPaths.consTab_of
#print axioms SealPaths.consTab_new
#print axioms SealPaths.sealRen_succ_cons
#print axioms SealPaths.SealedR.sealed
#print axioms SealPaths.SealedR.nil
#print axioms SealPaths.SealedR.cons
#print axioms SealPaths.atRoot_inv
#print axioms SealPaths.SealedR.consRoot
#print axioms SealPaths.SealedR.consistent
#print axioms SealPaths.consistent_nil
#print axioms SealPaths.seal_open
#print axioms SealPaths.sealSub_openRoot
#print axioms SealPaths.backed_open
#print axioms SealPaths.below_open

-- SealPaths/Rank.lean
#print axioms SealPaths.lvl_root_weaken
#print axioms SealPaths.evBelow_rename_succ
#print axioms SealPaths.coBelow_rename_succ
#print axioms SealPaths.evBelow_esubst
#print axioms SealPaths.coBelow_esubst
#print axioms SealPaths.evCh_congr
#print axioms SealPaths.coCh_congr
#print axioms SealPaths.evCh_rename_succ
#print axioms SealPaths.coCh_rename_succ
#print axioms SealPaths.coBelow_mono
#print axioms SealPaths.evBelow_esubst_occ
#print axioms SealPaths.coBelow_esubst_occ
#print axioms SealPaths.lvl_root_lift
#print axioms SealPaths.coBelow_esubst_lift
#print axioms SealPaths.evAvoids_esubst_occ
#print axioms SealPaths.coAvoids_esubst_occ
#print axioms SealPaths.selfOnly_esubst_lift

-- SealSource/Coverage.lean
#print axioms SealSource.PAnnot.path
#print axioms SealSource.PAnnot.val
#print axioms SealSource.PAnnot.tm
#print axioms SealSource.PAnnot.sub
#print axioms SealSource.pannot
#print axioms SealSource.pannot_sub
#print axioms SealSource.pannot_def
#print axioms SealSource.pannot_defs
#print axioms SealSource.coverage
#print axioms SealSource.coverage_backed
#print axioms SealSource.coverage_sub
#print axioms SealSource.coverage_new
#print axioms SealSource.coverage_adm
#print axioms SealSource.old_source_safety
#print axioms SealSource.old_source_lift

-- SealSource/Elab.lean
#print axioms SealSource.unweaken_eq
#print axioms SealSource.level_eq
#print axioms SealSource.fieldPath_eq
#print axioms SealSource.Matches.empty
#print axioms SealSource.Matches.cons
#print axioms SealSource.Matches.lift
#print axioms SealSource.jpath
#print axioms SealSource.jsub
#print axioms SealSource.npath
#print axioms SealSource.nsub
#print axioms SealSource.seals_exist
#print axioms SealSource.decl_inst
#print axioms SealSource.flat_shape
#print axioms SealSource.flatWith_shape
#print axioms SealSource.claims_flatTab
#print axioms SealSource.matches_tree
#print axioms SealSource.shape_esubst
#print axioms SealSource.shapes_esubst
#print axioms SealSource.matches_subst
#print axioms SealSource.keyCoh_of_nodup
#print axioms SealSource.get_typ_of_erase
#print axioms SealSource.get_new_of_erase
#print axioms SealSource.tree_elab
#print axioms SealSource.kids_elab
#print axioms SealSource.tree_elab_subst
#print axioms SealSource.bound_none
#print axioms SealSource.ordinary_wrap
#print axioms SealSource.BAnnot.path
#print axioms SealSource.BAnnot.val
#print axioms SealSource.BAnnot.lam
#print axioms SealSource.BAnnot.tm
#print axioms SealSource.BAnnot.init
#print axioms SealSource.BAnnot.sub
#print axioms SealSource.selab
#print axioms SealSource.selab_sub
#print axioms SealSource.selab_def
#print axioms SealSource.selab_defs
#print axioms SealSource.new_pub_annot
#print axioms SealSource.new_pub_sub_annot
#print axioms SealSource.new_pub_let_annot
#print axioms SealSource.new_tree_annot
#print axioms SealSource.ordinary_let_annot
#print axioms SealSource.elaboration
#print axioms SealSource.source_adm
#print axioms SealSource.source_safety
#print axioms SealSource.source_lift

-- SealSource/Fresh.lean
#print axioms SealSource.openRoot_one
#print axioms SealSource.defs_openRoot_one
#print axioms SealSource.sub_empty_self
#print axioms SealSource.new_fresh
#print axioms SealSource.stored_body_backed
#print axioms SealSource.stored_body_erase

-- SealSource/Plain.lean
#print axioms SealSource.plain_ev_rename
#print axioms SealSource.plain_co_rename
#print axioms SealSource.plain_tm_rename
#print axioms SealSource.plain_val_rename
#print axioms SealSource.plain_def_rename
#print axioms SealSource.plain_defs_rename
#print axioms SealSource.plain_tm_reskel
#print axioms SealSource.plain_val_reskel
#print axioms SealSource.plain_def_reskel
#print axioms SealSource.plain_defs_reskel
#print axioms SealSource.plain_ev_backed
#print axioms SealSource.plain_co_backed
#print axioms SealSource.plain_tm_backed
#print axioms SealSource.plain_val_backed
#print axioms SealSource.plain_def_backed
#print axioms SealSource.plain_defs_backed

-- SealSource/Rules.lean
#print axioms SealSource.embedding
#print axioms SealSource.embedding_sub
#print axioms SealSource.embedding_defs

-- SealStore/Static.lean
#print axioms SealStore.bound_root
#print axioms SealStore.bound_not_literal
#print axioms SealStore.bound_rename
#print axioms SealStore.bound_esubst
#print axioms SealStore.tmBacked_rename
#print axioms SealStore.valBacked_rename
#print axioms SealStore.defBacked_rename
#print axioms SealStore.defsBacked_rename
#print axioms SealStore.tmBacked_esubst
#print axioms SealStore.valBacked_esubst
#print axioms SealStore.defBacked_esubst
#print axioms SealStore.defsBacked_esubst
#print axioms SealStore.defsBacked_get
#print axioms SealStore.sealSub_narrow
#print axioms SealStore.sealSub_repl
#print axioms SealStore.sealSub_repl_lift
#print axioms SealStore.tmBacked_subst_arg
#print axioms SealStore.tmBacked_let_body
#print axioms SealStore.defsBacked_open_nested
#print axioms SealStore.defsBacked_open_root
#print axioms SealStore.Adm.esubst
#print axioms SealStore.Adm.rename
#print axioms SealStore.Adm.subst_arg
#print axioms SealStore.metaOk_root
#print axioms SealStore.backed_valS_root
#print axioms SealStore.backed_valS_empty
#print axioms SealStore.backed_valSc
#print axioms SealStore.backed_valSc_root
#print axioms SealStore.backed_valSc_empty

-- SealStore/Tables.lean
#print axioms SealStore.sealAt_mem
#print axioms SealStore.sealAt_map
#print axioms SealStore.sealTab_some
#print axioms SealStore.sealTab_of
#print axioms SealStore.consTab_none
#print axioms SealStore.SealsOk.same_label
#print axioms SealStore.consTab_empty
#print axioms SealStore.evBelow_rename
#print axioms SealStore.coBelow_rename
#print axioms SealStore.coBelow_rename_lift
#print axioms SealStore.evAvoids_rename_occ
#print axioms SealStore.coAvoids_rename_occ
#print axioms SealStore.selfOnly_rename_lift
#print axioms SealStore.SealRen.cons
#print axioms SealStore.SealSub.cons
#print axioms SealStore.atRoot_ren
#print axioms SealStore.atRoot_sub
#print axioms SealStore.sealTab_rename
#print axioms SealStore.sealTab_esubst
#print axioms SealStore.SealsOk.rename
#print axioms SealStore.SealsOk.esubst

-- SelfAlloc/Checks.lean
#print axioms SelfAlloc.selfread_transported
#print axioms SelfAlloc.changed_at_depth
#print axioms SelfAlloc.rec_modes
#print axioms SelfAlloc.claim_present

-- SelfAlloc/Transport.lean
#print axioms SelfAlloc.open_there

-- SrcSubst/Checks.lean
#print axioms SrcSubst.older_claim
#print axioms SrcSubst.older_claim_found
#print axioms SrcSubst.older_modes
#print axioms SrcSubst.older_claim2
#print axioms SrcSubst.ordinary_replacement_insufficient
#print axioms SrcSubst.selfread_path_not_global
#print axioms SrcSubst.rekey_compat

-- SrcSubst/Subst.lean
#print axioms SrcSubst.weaken_subst
#print axioms SrcSubst.unweaken_subst_lift
#print axioms SrcSubst.unweaken_one
#print axioms SrcSubst.ClSub.lift
#print axioms SrcSubst.ctxRen_id
#print axioms SrcSubst.clRen_id
#print axioms SrcSubst.ClSub.one_cons
#print axioms SrcSubst.ClSub.one

-- SrcWeaken/Checks.lean
#print axioms SrcWeaken.fun_weak_shape
#print axioms SrcWeaken.rec_weak_shape
#print axioms SrcWeaken.weak_modes
#print axioms SrcWeaken.insert_shape
#print axioms SrcWeaken.fresh_claim
#print axioms SrcWeaken.old_claim_kept
#print axioms SrcWeaken.claim_weak_shape

-- SrcWeaken/Derived.lean
#print axioms SrcWeaken.open_weaken

-- SrcWeaken/Rename.lean
#print axioms SrcWeaken.weaken_rename
#print axioms SrcWeaken.open_rename
#print axioms SrcWeaken.unweaken_lift
#print axioms SrcWeaken.cons_at_old
#print axioms SrcWeaken.cons_at_new
#print axioms SrcWeaken.old_claims
#print axioms SrcWeaken.CtxRen.cons
#print axioms SrcWeaken.CtxRen.consSelf
#print axioms SrcWeaken.ClRen.lift
#print axioms SrcWeaken.AvRen.lift
#print axioms SrcWeaken.AvRen.self
#print axioms SrcWeaken.AvRen.none
#print axioms SrcWeaken.CtxRen.succ_cons
#print axioms SrcWeaken.CtxRen.succ_consSelf
#print axioms SrcWeaken.ClRen.succ_cons
#print axioms SrcWeaken.AvRen.succ_lift
#print axioms SrcWeaken.AvRen.succ_self

-- StoppedBase/Boundary.lean
#print axioms StoppedBase.form_bIn2
#print axioms StoppedBase.xb_parts
#print axioms StoppedBase.xb_intro
#print axioms StoppedBase.xbOut2_eq
#print axioms StoppedBase.xb_store
#print axioms StoppedBase.xbOut2_iff
#print axioms StoppedBase.xbOut2_not_tm
#print axioms StoppedBase.x_bad2_boundary
#print axioms StoppedBase.form_oIn2
#print axioms StoppedBase.xo_parts
#print axioms StoppedBase.xo_intro
#print axioms StoppedBase.xoOut2_eq
#print axioms StoppedBase.xoOut2_oOut
#print axioms StoppedBase.xoOut2_certs
#print axioms StoppedBase.xoIn3_tm
#print axioms StoppedBase.form_oOut2
#print axioms StoppedBase.xo_parts3
#print axioms StoppedBase.xo_img
#print axioms StoppedBase.xoOut3_eq
#print axioms StoppedBase.xoOut3_iff
#print axioms StoppedBase.xoOut3_not_tm
#print axioms StoppedBase.xoAlt3_tm
#print axioms StoppedBase.x_out2_next
#print axioms StoppedBase.rLet_tm
#print axioms StoppedBase.split_rLet
#print axioms StoppedBase.form_rLet
#print axioms StoppedBase.rLet_typing
#print axioms StoppedBase.rLet_wraps
#print axioms StoppedBase.rLet_residual

-- StoppedBase/Chain.lean
#print axioms StoppedBase.form_cIn
#print axioms StoppedBase.xParts1
#print axioms StoppedBase.xIntro1
#print axioms StoppedBase.xOut1_certs
#print axioms StoppedBase.xOut1_eq
#print axioms StoppedBase.xOut1_cOut
#print axioms StoppedBase.xIn2_tm
#print axioms StoppedBase.form_cOut1
#print axioms StoppedBase.xFn_form
#print axioms StoppedBase.xOut2_tm
#print axioms StoppedBase.xOut2_eq
#print axioms StoppedBase.xOut2_cOut
#print axioms StoppedBase.xIn3_tm
#print axioms StoppedBase.form_cOut2
#print axioms StoppedBase.xParts3
#print axioms StoppedBase.xPath_img
#print axioms StoppedBase.xOut3_tm
#print axioms StoppedBase.xOut3_eq
#print axioms StoppedBase.xOut3_cOut
#print axioms StoppedBase.xIn4_tm
#print axioms StoppedBase.form_cOut3
#print axioms StoppedBase.xParts4
#print axioms StoppedBase.xPath2_img
#print axioms StoppedBase.xOut4_tm
#print axioms StoppedBase.xOut4_eq
#print axioms StoppedBase.xOut4_cOut
#print axioms StoppedBase.xOut4_form
#print axioms StoppedBase.xOut4_dcl
#print axioms StoppedBase.xIn5_tm
#print axioms StoppedBase.form_cOut4
#print axioms StoppedBase.x_red1
#print axioms StoppedBase.x_red3
#print axioms StoppedBase.x_red4

-- StoppedBase/Classify.lean
#print axioms StoppedBase.form_tm
#print axioms StoppedBase.val_form_typing
#print axioms StoppedBase.val_letForm_typing
#print axioms StoppedBase.let_form_typing
#print axioms StoppedBase.classify_typing
#print axioms StoppedBase.classify_cert
#print axioms StoppedBase.splitForm_typing
#print axioms StoppedBase.splitForm_cert
#print axioms StoppedBase.ov_both
#print axioms StoppedBase.ov_fn

-- StoppedBase/Extract.lean
#print axioms StoppedBase.letView_let
#print axioms StoppedBase.letView_tree
#print axioms StoppedBase.letView_sub
#print axioms StoppedBase.view_sub_typing
#print axioms StoppedBase.letView_typing
#print axioms StoppedBase.letView_wraps
#print axioms StoppedBase.letView_tree_wraps
#print axioms StoppedBase.tree_not_tm
#print axioms StoppedBase.LetParts.typing_tm
#print axioms StoppedBase.view_parts_typing
#print axioms StoppedBase.view_parts_of_eq
#print axioms StoppedBase.letParts_typing
#print axioms StoppedBase.letParts_wraps
#print axioms StoppedBase.letParts_of_eq
#print axioms StoppedBase.letParts_tm
#print axioms StoppedBase.valView_fn
#print axioms StoppedBase.valView_lit
#print axioms StoppedBase.valView_sub
#print axioms StoppedBase.val_sub_typing
#print axioms StoppedBase.valView_typing
#print axioms StoppedBase.valView_fn_wraps
#print axioms StoppedBase.tmOK_wraps_val
#print axioms StoppedBase.lit_not_tm
#print axioms StoppedBase.view_lit_not_tm
#print axioms StoppedBase.val_lit_not_tm
#print axioms StoppedBase.view_let_lit_not_tm
#print axioms StoppedBase.let_lit_not_tm
#print axioms StoppedBase.LamParts.typing_tm
#print axioms StoppedBase.view_lam_typing
#print axioms StoppedBase.lamParts_typing
#print axioms StoppedBase.lamParts_wraps
#print axioms StoppedBase.lamParts_tm

-- StoppedBase/Families.lean
#print axioms StoppedBase.splitLet_typing
#print axioms StoppedBase.splitLet_of_eq
#print axioms StoppedBase.splitLet_plug_tm
#print axioms StoppedBase.xpath_iff
#print axioms StoppedBase.xpath_tm
#print axioms StoppedBase.xpath_img
#print axioms StoppedBase.xpath_tm_plain
#print axioms StoppedBase.xpath_out_eq
#print axioms StoppedBase.red_xpath
#print axioms StoppedBase.intro_cases
#print axioms StoppedBase.parts_alloc_fn
#print axioms StoppedBase.parts_alloc_out_iff
#print axioms StoppedBase.parts_alloc_iff
#print axioms StoppedBase.xalloc_fn
#print axioms StoppedBase.xalloc_out_iff
#print axioms StoppedBase.xalloc_iff
#print axioms StoppedBase.xalloc_tm
#print axioms StoppedBase.xalloc_tm_orig
#print axioms StoppedBase.xalloc_certified
#print axioms StoppedBase.xalloc_intro_of_eq
#print axioms StoppedBase.xalloc_cond_of_eq
#print axioms StoppedBase.red_xalloc

-- SubAlloc/Alloc.lean
#print axioms SubAlloc.weak_nil
#print axioms SubAlloc.weak_snoc
#print axioms SubAlloc.weak_one
#print axioms SubAlloc.weak_dcl
#print axioms SubAlloc.tmOK_wraps_let
#print axioms SubAlloc.letVal_wraps
#print axioms SubAlloc.letVal_wraps_nil
#print axioms SubAlloc.letVal_wraps_one
#print axioms SubAlloc.wrapAlloc_nil_cont
#print axioms SubAlloc.wrapAlloc_one_cont
#print axioms SubAlloc.wrapAlloc_snoc_cont
#print axioms SubAlloc.letVal_wraps_W
#print axioms SubAlloc.letVal_wraps_N
#print axioms SubAlloc.letVal_wraps_store
#print axioms SubAlloc.letVal_wraps_cont
#print axioms SubAlloc.wrap_base_tm
#print axioms SubAlloc.wrap_alloc_fn
#print axioms SubAlloc.wrap_base_cont_tm
#print axioms SubAlloc.wrap_alloc_iff
#print axioms SubAlloc.wrap_alloc_tm
#print axioms SubAlloc.wrap_alloc_tm_uniform
#print axioms SubAlloc.wrap_alloc_certified
#print axioms SubAlloc.wrap_alloc_iff_of_eq
#print axioms SubAlloc.wrap_alloc_of_eq
#print axioms SubAlloc.red_let_val_wrap
#print axioms SubAlloc.red_let_val_wrap_orig

-- SubAlloc/Boundary.lean
#print axioms SubAlloc.cOutI_weak
#print axioms SubAlloc.cOutI_weak_not_dcl
#print axioms SubAlloc.pLet_tm
#print axioms SubAlloc.pWrapped_tm
#print axioms SubAlloc.stI4_form
#print axioms SubAlloc.stI4_fn
#print axioms SubAlloc.pBaseCont_tm
#print axioms SubAlloc.pBaseCont_form
#print axioms SubAlloc.pOut_form
#print axioms SubAlloc.pOut_not_tm
#print axioms SubAlloc.resAlt4_tm
#print axioms SubAlloc.resAlt4_form
#print axioms SubAlloc.pLet_boundary
#print axioms SubAlloc.qLet_tm
#print axioms SubAlloc.qWrapped_tm
#print axioms SubAlloc.qStore_eq
#print axioms SubAlloc.qOut_tm
#print axioms SubAlloc.qOut_form
#print axioms SubAlloc.qWraps_not_dcl
#print axioms SubAlloc.qWeak_not_dcl
#print axioms SubAlloc.qLet_conditional

-- SubAlloc/Chain.lean
#print axioms SubAlloc.makerBody_tm
#print axioms SubAlloc.stK_fn
#print axioms SubAlloc.mk_declared
#print axioms SubAlloc.fM_declared
#print axioms SubAlloc.mkCall_tm
#print axioms SubAlloc.mkCall_cmp
#print axioms SubAlloc.mkOut_tm
#print axioms SubAlloc.mkOut_form
#print axioms SubAlloc.mkOut_wraps
#print axioms SubAlloc.mkAlloc_eq
#print axioms SubAlloc.stK4_form
#print axioms SubAlloc.alloc_certs
#print axioms SubAlloc.hM4_declared
#print axioms SubAlloc.allocCont_form
#print axioms SubAlloc.allocCont_parts
#print axioms SubAlloc.allocCont_decl
#print axioms SubAlloc.allocCont_spine
#print axioms SubAlloc.finalOut_tm
#print axioms SubAlloc.finalOut_form
#print axioms SubAlloc.finalOut_dcl
#print axioms SubAlloc.mk_lookups
#print axioms SubAlloc.hM4_lookups
#print axioms SubAlloc.mk_step1
#print axioms SubAlloc.mk_step2
#print axioms SubAlloc.mk_step3
#print axioms SubAlloc.mk_red1
#print axioms SubAlloc.mk_red2
#print axioms SubAlloc.mk_red3
#print axioms SubAlloc.mk_trace

-- SubCall/Boundary.lean
#print axioms SubCall.iDecl_tm
#print axioms SubCall.iDecl_decl
#print axioms SubCall.cOutI_not_dcl
#print axioms SubCall.iWrapped_parts
#print axioms SubCall.iWrapped_tm
#print axioms SubCall.iBaseOut_tm
#print axioms SubCall.iBaseOut_eq
#print axioms SubCall.iWrapOut_form
#print axioms SubCall.iWrapOut_parts
#print axioms SubCall.iWrapOut_not_tm
#print axioms SubCall.iWrap_boundary
#print axioms SubCall.wDecl_tm
#print axioms SubCall.wDecl_decl
#print axioms SubCall.cOutW_not_dcl
#print axioms SubCall.wWrapped_tm
#print axioms SubCall.wWraps_not_dcl
#print axioms SubCall.wWrapOut_tm
#print axioms SubCall.wWrapOut_form
#print axioms SubCall.wWrapOut_eq
#print axioms SubCall.wWrapped_ne
#print axioms SubCall.wWrap_conditional

-- SubCall/Calls.lean
#print axioms SubCall.entry_isPath
#print axioms SubCall.lookup_isPath
#print axioms SubCall.declWrapOut_nil
#print axioms SubCall.declWrapOut_one
#print axioms SubCall.declWrapOut_snoc
#print axioms SubCall.decl_wrap_iff
#print axioms SubCall.decl_wrap_tm
#print axioms SubCall.decl_wrap_tm_uniform
#print axioms SubCall.decl_sub_iff
#print axioms SubCall.declWrapRed_eq
#print axioms SubCall.declWrapRed_tm
#print axioms SubCall.decl_wrap_certified
#print axioms SubCall.red_wrap_decl
#print axioms SubCall.cmpWrapOut_nil
#print axioms SubCall.cmpWrapOut_one
#print axioms SubCall.cmpWrapOut_snoc
#print axioms SubCall.cmp_wrap_iff
#print axioms SubCall.cmp_wrap_tm
#print axioms SubCall.cmp_wrap_tm_uniform
#print axioms SubCall.cmp_sub_iff
#print axioms SubCall.cmpWrapRed_eq
#print axioms SubCall.cmpWrapRed_tm
#print axioms SubCall.cmp_wrap_certified
#print axioms SubCall.red_wrap_cmp
#print axioms SubCall.declParts_tm
#print axioms SubCall.red_parts_decl

-- SubCall/Chain.lean
#print axioms SubCall.relayBody_tm
#print axioms SubCall.stR_fn
#print axioms SubCall.rel_declared
#print axioms SubCall.fR_declared
#print axioms SubCall.relCall_tm
#print axioms SubCall.relCall_cmp
#print axioms SubCall.relOut_tm
#print axioms SubCall.relOut_form
#print axioms SubCall.relOut_parts
#print axioms SubCall.relOut_decl
#print axioms SubCall.relOut2_tm
#print axioms SubCall.relOut2_explicit
#print axioms SubCall.relBase_eq
#print axioms SubCall.relOut2_form
#print axioms SubCall.relOut2_ne
#print axioms SubCall.relOut2_dcl
#print axioms SubCall.rel_lookups
#print axioms SubCall.fR_lookups
#print axioms SubCall.rel_step1
#print axioms SubCall.rel_step2
#print axioms SubCall.rel_red1
#print axioms SubCall.rel_red2
#print axioms SubCall.rel_trace
#print axioms SubCall.ffWrapped_form
#print axioms SubCall.ffWrapped_tm
#print axioms SubCall.ffWrapOut_tm
#print axioms SubCall.ffWrapOut_form
#print axioms SubCall.rrWrap_ne

-- SubCall/Wraps.lean
#print axioms SubCall.app_nil
#print axioms SubCall.app_snoc
#print axioms SubCall.app_one
#print axioms SubCall.dcl_nil
#print axioms SubCall.dcl_snoc
#print axioms SubCall.dcl_one
#print axioms SubCall.wraps_gtm_cast
#print axioms SubCall.appParts_app
#print axioms SubCall.appParts_sub
#print axioms SubCall.appParts_typing
#print axioms SubCall.appParts_wraps
#print axioms SubCall.tmOK_wraps_iff
#print axioms SubCall.tmOK_wraps_app
#print axioms SubCall.tmOK_appParts
#print axioms SubCall.isPath_subst
#print axioms SubCall.isPath_substPath
#print axioms SubCall.sub_out_iff
#print axioms SubCall.wraps_out_iff

-- SubstBoundary/Checks.lean
#print axioms SubstBoundary.rev_tree_claim
#print axioms SubstBoundary.rev_tree_no_comparison
#print axioms SubstBoundary.forward_true

-- SubstBoundary/Instance.lean
#print axioms SubstBoundary.rev_opened_defs_eq
#print axioms SubstBoundary.rev_opened_ty_eq
#print axioms SubstBoundary.rev_open_same_defs
#print axioms SubstBoundary.rev_open_same_ty
#print axioms SubstBoundary.rev_lit_opened
#print axioms SubstBoundary.rev_substPath
#print axioms SubstBoundary.rev_replacement

-- SubstBoundary/JSound.lean
#print axioms SubstBoundary.jpath_sound
#print axioms SubstBoundary.jsub_sound
#print axioms SubstBoundary.upper_of_satCl
#print axioms SubstBoundary.upper_cons

-- SubstBoundary/Model.lean
#print axioms SubstBoundary.eval_subst
#print axioms SubstBoundary.eval_rename
#print axioms SubstBoundary.eval_weaken
#print axioms SubstBoundary.lift_env
#print axioms SubstBoundary.den_subst
#print axioms SubstBoundary.denD_subst
#print axioms SubstBoundary.den_rename
#print axioms SubstBoundary.den_weaken
#print axioms SubstBoundary.den_substPath
#print axioms SubstBoundary.den_repl

-- SubstBoundary/Negative.lean
#print axioms SubstBoundary.no_opened
#print axioms SubstBoundary.no_fresh
#print axioms SubstBoundary.no_root_defs
#print axioms SubstBoundary.lit_inv
#print axioms SubstBoundary.rev_not_typed
#print axioms SubstBoundary.rev_boundary
#print axioms SubstBoundary.natural_subst_refuted
#print axioms SubstBoundary.rev_comparison_refuted

-- SubstBoundary/Sound.lean
#print axioms SubstBoundary.sat_cons
#print axioms SubstBoundary.sat_consSelf
#print axioms SubstBoundary.unweaken_some
#print axioms SubstBoundary.unweaken_none_root
#print axioms SubstBoundary.satCl_cons
#print axioms SubstBoundary.satCl_lift
#print axioms SubstBoundary.satCl_empty
#print axioms SubstBoundary.npath_sound
#print axioms SubstBoundary.nsub_sound
#print axioms SubstBoundary.sty_sound
#print axioms SubstBoundary.ssub_sound
#print axioms SubstBoundary.lam_id_sound

-- SubstBoundary/Trees.lean
#print axioms SubstBoundary.drr_get_typ
#print axioms SubstBoundary.drr_get_new
#print axioms SubstBoundary.dnr_get_typ
#print axioms SubstBoundary.dnr_get_new
#print axioms SubstBoundary.no_grandkids
#print axioms SubstBoundary.claims_mem
#print axioms SubstBoundary.level_one
#print axioms SubstBoundary.jvalid_child
#print axioms SubstBoundary.child_full
#print axioms SubstBoundary.kids_full
#print axioms SubstBoundary.tree_flat_full
#print axioms SubstBoundary.tree_satCl

-- SubstBoundary/Values.lean
#print axioms SubstBoundary.fld_ne_w
#print axioms SubstBoundary.fld_no_app
#print axioms SubstBoundary.app_i
#print axioms SubstBoundary.no_app1
#print axioms SubstBoundary.no_app2
#print axioms SubstBoundary.full_eval
#print axioms SubstBoundary.full_econs
#print axioms SubstBoundary.full_e0
#print axioms SubstBoundary.full_1
#print axioms SubstBoundary.full_2
#print axioms SubstBoundary.full_t
#print axioms SubstBoundary.z_ok
#print axioms SubstBoundary.w_ok
#print axioms SubstBoundary.sat1
#print axioms SubstBoundary.sat2
#print axioms SubstBoundary.sat3
#print axioms SubstBoundary.satCl1
#print axioms SubstBoundary.z_ok2
#print axioms SubstBoundary.sat1'
#print axioms SubstBoundary.sat2'

-- TermClass/Boundary.lean
#print axioms TermClass.muBody_tm
#print axioms TermClass.stM_plain
#print axioms TermClass.stM_root
#print axioms TermClass.stM_j
#print axioms TermClass.g_lookups
#print axioms TermClass.oReflM_dclTy
#print axioms TermClass.oReflM_not_prec
#print axioms TermClass.callGood_tm
#print axioms TermClass.callBad_app
#print axioms TermClass.callBad_not_tm
#print axioms TermClass.callBad_reduct
#print axioms TermClass.subGood_tm
#print axioms TermClass.subBad_out
#print axioms TermClass.subBad_not_tm
#print axioms TermClass.argument_row_used
#print axioms TermClass.imgOK_gctx_narrow
#print axioms TermClass.tmOK_gnarrow
#print axioms TermClass.narrow_not_prec
#print axioms TermClass.isAndProj_gsubCast
#print axioms TermClass.narrow_refl_mu

-- TermClass/Class.lean
#print axioms TermClass.tmOK_path
#print axioms TermClass.tmOK_app
#print axioms TermClass.tmOK_lam
#print axioms TermClass.tmOK_let
#print axioms TermClass.tmOK_sub_path
#print axioms TermClass.tmOK_sub
#print axioms TermClass.tmOK_new
#print axioms TermClass.tmOK_let_tree
#print axioms TermClass.tmOK_dclApp
#print axioms TermClass.tmOK_app_dclApp
#print axioms TermClass.tmOK_gretype
#print axioms TermClass.tmOK_gtm_cast
#print axioms TermClass.tmOK_heq

-- TermClass/Subst.lean
#print axioms TermClass.imgOK_subst_ty
#print axioms TermClass.tmOK_subst_path
#print axioms TermClass.tmOK_subst
#print axioms TermClass.tmOK_gsubst_tm
#print axioms TermClass.tmOK_beta
#print axioms TermClass.tmOK_subst_under
#print axioms TermClass.tmOK_gweaken
#print axioms TermClass.tmOK_gweakenUnder

-- TermClass/Suffix.lean
#print axioms TermClass.prog_ty_cont
#print axioms TermClass.lvO_cont
#print axioms TermClass.prog_ty_excluded
#print axioms TermClass.yxBody_tm
#print axioms TermClass.hBody_tm
#print axioms TermClass.hoP_tm
#print axioms TermClass.contP_tm
#print axioms TermClass.suffix_tm
#print axioms TermClass.lvO_cont_tm
#print axioms TermClass.kTyP_tm
#print axioms TermClass.kLet_tm
#print axioms TermClass.kBodyP_tm
#print axioms TermClass.kTyP_intro
#print axioms TermClass.kTyP_iff
#print axioms TermClass.kBody4_tm
#print axioms TermClass.foP_tm
#print axioms TermClass.foP_app
#print axioms TermClass.fo_reduct_tm
#print axioms TermClass.hoC_tm
#print axioms TermClass.contC_tm
#print axioms TermClass.kTyC_tm
#print axioms TermClass.kBodyC_tm
#print axioms TermClass.kBodyC4_tm
#print axioms TermClass.foC_tm
#print axioms TermClass.foC_app
#print axioms TermClass.foC_reduct_tm

-- TermSubst/Candidate.lean
#print axioms TermSubst.cand_root_claim
#print axioms TermSubst.cand_substPath
#print axioms TermSubst.cand_at_claim_open_free
#print axioms TermSubst.cand_settled

-- TermSubst/Checks.lean
#print axioms TermSubst.anchor_claim
#print axioms TermSubst.anchor_compat
#print axioms TermSubst.anchor_below_subst
#print axioms TermSubst.new_pub_open
#print axioms TermSubst.cyc_pub_open_free
#print axioms TermSubst.opened_claim_only
#print axioms TermSubst.cand_outside

-- TermSubst/PDot.lean
#print axioms TermSubst.hasnt_label_subst

-- TermSubst/Sep.lean
#print axioms TermSubst.triv_subst
#print axioms TermSubst.triv_rename
#print axioms TermSubst.triv_ty
#print axioms TermSubst.triv_sub
#print axioms TermSubst.no_pdot_rcd
#print axioms TermSubst.no_pdot_sngl
#print axioms TermSubst.trivCtx_top
#print axioms TermSubst.claim_only_path

-- TermSubst/Terms.lean
#print axioms TermSubst.orl
#print axioms TermSubst.orr
#print axioms TermSubst.tmOpened_path

-- TermSubst/Trees.lean
#print axioms TermSubst.LvSub.outer
#print axioms TermSubst.LvSub.lift
#print axioms TermSubst.LvSub.old_root
#print axioms TermSubst.fieldPath_subst
#print axioms TermSubst.root_subst_lift_there
#print axioms TermSubst.root_here_of_subst_lift
#print axioms TermSubst.subst_lift_inj_here
#print axioms TermSubst.claims_subst
#print axioms TermSubst.clSub_cons_tree
#print axioms TermSubst.get_subst
#print axioms TermSubst.get_decls_subst
#print axioms TermSubst.nodup_node_subst

-- TermWeaken/Checks.lean
#print axioms TermWeaken.nest_claim
#print axioms TermWeaken.anchor_below
#print axioms TermWeaken.nest_tree_claim
#print axioms TermWeaken.o_claim
#print axioms TermWeaken.nest_claim_kept
#print axioms TermWeaken.anchor_below_weak
#print axioms TermWeaken.claim_under_fun

-- TermWeaken/Derived.lean
#print axioms TermWeaken.app2_type

-- TermWeaken/PDot.lean
#print axioms TermWeaken.defs_open_rename
#print axioms TermWeaken.hasnt_label_rename

-- TermWeaken/Terms.lean

-- TermWeaken/Trees.lean
#print axioms TermWeaken.LvRen.outer
#print axioms TermWeaken.LvRen.lift
#print axioms TermWeaken.LvRen.succ
#print axioms TermWeaken.LvRen.old_root
#print axioms TermWeaken.instDecl_subst
#print axioms TermWeaken.flat_subst
#print axioms TermWeaken.flatWith_subst
#print axioms TermWeaken.fkey_map_subst
#print axioms TermWeaken.fieldPath_root
#print axioms TermWeaken.fieldPath_rename
#print axioms TermWeaken.rename_lift_inj_here
#print axioms TermWeaken.claims_rename
#print axioms TermWeaken.clRen_cons_tree
#print axioms TermWeaken.node_subst_ren
#print axioms TermWeaken.clRen_node
#print axioms TermWeaken.nodup_node
#print axioms TermWeaken.get_rename
#print axioms TermWeaken.get_decls

-- probe1/CoPDotProbe/Conversion.lean
#print axioms CoPDotProbe.Conv.refl_of
#print axioms CoPDotProbe.Conv.refl_dec
#print axioms CoPDotProbe.Conv.refl
#print axioms CoPDotProbe.Conv.refl_lift
#print axioms CoPDotProbe.Conv.symm_aux
#print axioms CoPDotProbe.Conv.symm
#print axioms CoPDotProbe.Conv.trans_aux
#print axioms CoPDotProbe.Conv.trans
#print axioms CoPDotProbe.Conv.mono_aux
#print axioms CoPDotProbe.Conv.mono
#print axioms CoPDotProbe.Conv.eq_of_sub_eq_aux
#print axioms CoPDotProbe.Conv.eq_iff
#print axioms CoPDotProbe.Conv.subst_aux
#print axioms CoPDotProbe.Conv.subst
#print axioms CoPDotProbe.Conv.rename
#print axioms CoPDotProbe.Conv.weaken
#print axioms CoPDotProbe.Conv.subst₂_aux
#print axioms CoPDotProbe.Conv.subst₂
#print axioms CoPDotProbe.Conv.«open»
#print axioms CoPDotProbe.Conv.head_eq
#print axioms CoPDotProbe.Conv.top_left
#print axioms CoPDotProbe.Conv.top_right
#print axioms CoPDotProbe.Conv.bot_left
#print axioms CoPDotProbe.Conv.bot_right
#print axioms CoPDotProbe.Conv.typ_left
#print axioms CoPDotProbe.Conv.typ_right
#print axioms CoPDotProbe.Conv.trm_left
#print axioms CoPDotProbe.Conv.trm_right
#print axioms CoPDotProbe.Conv.and_left
#print axioms CoPDotProbe.Conv.and_right
#print axioms CoPDotProbe.Conv.sel_left
#print axioms CoPDotProbe.Conv.sel_right
#print axioms CoPDotProbe.Conv.mu_left
#print axioms CoPDotProbe.Conv.mu_right
#print axioms CoPDotProbe.Conv.all_left
#print axioms CoPDotProbe.Conv.all_right
#print axioms CoPDotProbe.Conv.sngl_left
#print axioms CoPDotProbe.Conv.sngl_right
#print axioms CoPDotProbe.Conv.all_inv
#print axioms CoPDotProbe.Conv.mu_inv
#print axioms CoPDotProbe.Conv.sel_inv
#print axioms CoPDotProbe.Conv.sngl_inv

-- probe1/CoPDotProbe/Relation.lean
#print axioms CoPDotProbe.PRel.lift_inv
#print axioms CoPDotProbe.PRel.weaken_inj
#print axioms CoPDotProbe.PRel.lift_weaken_iff
#print axioms CoPDotProbe.PRel.Admissible.lift
#print axioms CoPDotProbe.PRel.lift_mono
#print axioms CoPDotProbe.PRel.lift_subst
#print axioms CoPDotProbe.PRel.lift_rename
#print axioms CoPDotProbe.PRel.pointwise_path
#print axioms CoPDotProbe.PRel.pointwise_lift
#print axioms CoPDotProbe.PRel.eq_admissible
#print axioms CoPDotProbe.PRel.lift_sub_eq
#print axioms CoPDotProbe.PRel.lift_eq
#print axioms CoPDotProbe.PRel.closure_admissible
#print axioms CoPDotProbe.PRel.closure_subst

-- probe2/CoPDotAnn/Annotation.lean
#print axioms CoPDotAnn.DTy.new_of_opened
#print axioms CoPDotAnn.Annot.mkPath
#print axioms CoPDotAnn.Annot.mkVal
#print axioms CoPDotAnn.Annot.mkApp
#print axioms CoPDotAnn.Annot.mkLett
#print axioms CoPDotAnn.Annot.path
#print axioms CoPDotAnn.Annot.val
#print axioms CoPDotAnn.Annot.tm
#print axioms CoPDotAnn.Annot.sub
#print axioms CoPDotAnn.annot
#print axioms CoPDotAnn.annot_sub
#print axioms CoPDotAnn.annot_def
#print axioms CoPDotAnn.annot_defs
#print axioms CoPDotAnn.annotation
#print axioms CoPDotAnn.annotation_static
#print axioms CoPDotAnn.annotation_path
#print axioms CoPDotAnn.annotation_val
#print axioms CoPDotAnn.annotation_sub
#print axioms CoPDotAnn.annotation_defs
#print axioms CoPDotAnn.annotation_new

-- probe2/CoPDotAnn/Evidence.lean
#print axioms CoPDotAnn.PEv.path_rename
#print axioms CoPDotAnn.ESub.ext
#print axioms CoPDotAnn.ESub.lift_paths
#print axioms CoPDotAnn.ESub.id_paths
#print axioms CoPDotAnn.ESub.one_paths
#print axioms CoPDotAnn.ESub.lift_id
#print axioms CoPDotAnn.ESub.ecomp_paths
#print axioms CoPDotAnn.ESub.ecomp_lift
#print axioms CoPDotAnn.ESub.compRename_paths
#print axioms CoPDotAnn.PEv.path_esubst
#print axioms CoPDotAnn.ESub.comp_paths
#print axioms CoPDotAnn.Ty.rename_subst
#print axioms CoPDotAnn.Ty.subst_rename
#print axioms CoPDotAnn.Ty.subst_id
#print axioms CoPDotAnn.Path.subst_id
#print axioms CoPDotAnn.PathSubst.lift_id
#print axioms CoPDotAnn.PEv.rename_rename
#print axioms CoPDotAnn.Co.rename_rename
#print axioms CoPDotAnn.PEv.rename_esubst
#print axioms CoPDotAnn.Co.rename_esubst
#print axioms CoPDotAnn.ESub.compRename_lift
#print axioms CoPDotAnn.PEv.esubst_rename
#print axioms CoPDotAnn.Co.esubst_rename
#print axioms CoPDotAnn.PEv.weaken_esubst_lift
#print axioms CoPDotAnn.ESub.comp_lift
#print axioms CoPDotAnn.PEv.esubst_esubst
#print axioms CoPDotAnn.Co.esubst_esubst
#print axioms CoPDotAnn.PEv.esubst_id
#print axioms CoPDotAnn.Co.esubst_id
#print axioms CoPDotAnn.ESub.succ_ecomp_one
#print axioms CoPDotAnn.ESub.ecomp_lift_id
#print axioms CoPDotAnn.PEv.weaken_inst
#print axioms CoPDotAnn.ESub.one_comp

-- probe2/CoPDotAnn/Occurs.lean
#print axioms CoPDotAnn.avoids_fldI_path
#print axioms CoPDotAnn.avoids_fold_annotation
#print axioms CoPDotAnn.avoids_rp_hole
#print axioms CoPDotAnn.avoids_all_codomain
#print axioms CoPDotAnn.avoids_mu_body
#print axioms CoPDotAnn.lift_ne
#print axioms CoPDotAnn.lift_fresh
#print axioms CoPDotAnn.PEv.avoids_rename
#print axioms CoPDotAnn.Co.avoids_rename
#print axioms CoPDotAnn.PEv.avoids_fresh
#print axioms CoPDotAnn.Co.avoids_fresh
#print axioms CoPDotAnn.PEv.weaken_avoids
#print axioms CoPDotAnn.Co.weaken_avoids
#print axioms CoPDotAnn.noSelf_rename_lift
#print axioms CoPDotAnn.lift_avoids
#print axioms CoPDotAnn.PEv.avoids_esubst
#print axioms CoPDotAnn.Co.avoids_esubst
#print axioms CoPDotAnn.noSelf_esubst_lift
#print axioms CoPDotAnn.lift_agree
#print axioms CoPDotAnn.PEv.esubst_congr
#print axioms CoPDotAnn.Co.esubst_congr
#print axioms CoPDotAnn.ofPath_path
#print axioms CoPDotAnn.one_ofPath_paths
#print axioms CoPDotAnn.Co.inst_eq
#print axioms CoPDotAnn.PEv.inst_eq
#print axioms CoPDotAnn.PEv.inst_path
#print axioms CoPDotAnn.Co.inst_esubst

-- probe2/CoPDotAnn/Reskel.lean
#print axioms CoPDotAnn.ATm.reskel_laws
#print axioms CoPDotAnn.AVal.reskel_laws
#print axioms CoPDotAnn.ADef.reskel_laws
#print axioms CoPDotAnn.ADefs.reskel_laws
#print axioms CoPDotAnn.ADefs.reskel_inst

-- probe2/CoPDotAnn/Terms.lean
#print axioms CoPDotAnn.ASeal.rename_esubst
#print axioms CoPDotAnn.ASeal.esubst_esubst
#print axioms CoPDotAnn.ASeal.esubst_id
#print axioms CoPDotAnn.ASeal.map_rename_esubst
#print axioms CoPDotAnn.ASeal.map_esubst_esubst
#print axioms CoPDotAnn.ASeal.map_esubst_id
#print axioms NestedStore.Meta.rename_esubst
#print axioms NestedStore.Metas.rename_esubst
#print axioms NestedStore.Meta.esubst_esubst
#print axioms NestedStore.Metas.esubst_esubst
#print axioms NestedStore.Meta.esubst_id
#print axioms NestedStore.Metas.esubst_id
#print axioms CoPDotAnn.ATm.erase_rename
#print axioms CoPDotAnn.AVal.erase_rename
#print axioms CoPDotAnn.ADef.erase_rename
#print axioms CoPDotAnn.ADefs.erase_rename
#print axioms CoPDotAnn.ATm.erase_esubst
#print axioms CoPDotAnn.AVal.erase_esubst
#print axioms CoPDotAnn.ADef.erase_esubst
#print axioms CoPDotAnn.ADefs.erase_esubst
#print axioms CoPDotAnn.ATm.rename_esubst
#print axioms CoPDotAnn.AVal.rename_esubst
#print axioms CoPDotAnn.ADef.rename_esubst
#print axioms CoPDotAnn.ADefs.rename_esubst
#print axioms CoPDotAnn.ATm.esubst_esubst
#print axioms CoPDotAnn.AVal.esubst_esubst
#print axioms CoPDotAnn.ADef.esubst_esubst
#print axioms CoPDotAnn.ADefs.esubst_esubst
#print axioms CoPDotAnn.ATm.esubst_id
#print axioms CoPDotAnn.AVal.esubst_id
#print axioms CoPDotAnn.ADef.esubst_id
#print axioms CoPDotAnn.ADefs.esubst_id
#print axioms CoPDotAnn.ADefs.rename_esubst_retract
#print axioms CoPDotAnn.ATm.rename_esubst_retract
#print axioms CoPDotAnn.ADefs.weaken_inst
#print axioms CoPDotAnn.ATm.weaken_inst
#print axioms CoPDotAnn.ADefs.esubst_one_esubst
#print axioms CoPDotAnn.ATm.esubst_one_esubst
#print axioms CoPDotAnn.ADefs.erase_inst
#print axioms CoPDotAnn.ATm.erase_inst
#print axioms CoPDotAnn.ATm.valSc_erase

-- probe2/CoPDotAnn/Typing.lean

-- probe3/CoPDotEval/Backed.lean
#print axioms CoPDotEval.View.Backed.repath
#print axioms CoPDotEval.compile_backed
#print axioms CoPDotEval.lift_inv
#print axioms CoPDotEval.lift_of
#print axioms CoPDotEval.SealRen.lift
#print axioms CoPDotEval.SealRen.succ
#print axioms CoPDotEval.backed_rename_ev
#print axioms CoPDotEval.backed_rename_co
#print axioms CoPDotEval.SealSub.lift
#print axioms CoPDotEval.backed_esubst_ev
#print axioms CoPDotEval.backed_esubst_co
#print axioms CoPDotEval.ofPath_backed
#print axioms CoPDotEval.SealSub.one_lift
#print axioms CoPDotEval.backed_inst
#print axioms CoPDotEval.Step.backed

-- probe3/CoPDotEval/Canon.lean
#print axioms CoPDotEval.head_ne_elim
#print axioms CoPDotEval.VwTy.no_bot
#print axioms CoPDotEval.VwTy.canon_sngl
#print axioms CoPDotEval.VwTy.canon_fld
#print axioms CoPDotEval.VwTy.canon_typ
#print axioms CoPDotEval.VwTy.canon_and
#print axioms CoPDotEval.VwTy.canon_all
#print axioms CoPDotEval.VwTy.fun_loc

-- probe3/CoPDotEval/CoInv.lean
#print axioms CoPDotEval.CTy.peel
#print axioms CoPDotEval.inv_id
#print axioms CoPDotEval.inv_top
#print axioms CoPDotEval.inv_bot
#print axioms CoPDotEval.inv_seq
#print axioms CoPDotEval.inv_p1
#print axioms CoPDotEval.inv_p2
#print axioms CoPDotEval.inv_pair
#print axioms CoPDotEval.inv_fld
#print axioms CoPDotEval.inv_typ
#print axioms CoPDotEval.inv_all
#print axioms CoPDotEval.inv_dn
#print axioms CoPDotEval.inv_up
#print axioms CoPDotEval.inv_rp
#print axioms CoPDotEval.inv_rq
#print axioms CoPDotEval.inv_mu
#print axioms CoPDotEval.inv_dnS

-- probe3/CoPDotEval/Eval.lean
#print axioms CoPDotEval.compile_path
#print axioms CoPDotEval.evSize_rename
#print axioms CoPDotEval.coSize_rename
#print axioms CoPDotEval.lift_small
#print axioms CoPDotEval.evSize_esubst
#print axioms CoPDotEval.coSize_esubst
#print axioms CoPDotEval.coSize_inst
#print axioms CoPDotEval.evSize_inst
#print axioms CoPDotEval.View.weight_repath
#print axioms CoPDotEval.compile_m
#print axioms CoPDotEval.EvTy.conv
#print axioms CoPDotEval.compile_typed_aux
#print axioms CoPDotEval.compile_typed

-- probe3/CoPDotEval/Local.lean
#print axioms CoPDotEval.liftP_mono
#print axioms CoPDotEval.rootsIn_mono
#print axioms CoPDotEval.rootsIn_mono_dec
#print axioms CoPDotEval.rootsIn_all
#print axioms CoPDotEval.rootsIn_all_dec
#print axioms CoPDotEval.Path.root_rename
#print axioms CoPDotEval.liftP_rename
#print axioms CoPDotEval.rootsIn_rename
#print axioms CoPDotEval.rootsIn_rename_dec
#print axioms CoPDotEval.liftP_subst
#print axioms CoPDotEval.rootsIn_subst
#print axioms CoPDotEval.rootsIn_subst_dec
#print axioms CoPDotEval.rootsIn_subInt
#print axioms CoPDotEval.rootsIn_open
#print axioms CoPDotEval.Ctx.lookup_roots
#print axioms CoPDotEval.Loc.roots
#print axioms CoPDotEval.local_all
#print axioms CoPDotEval.lookup_lvl

-- probe3/CoPDotEval/Lookup.lean
#print axioms CoPDotEval.Loc.locTy
#print axioms CoPDotEval.Loc.shape_at
#print axioms CoPDotEval.Loc.unique
#print axioms CoPDotEval.Loc.normal
#print axioms CoPDotEval.Loc.field
#print axioms CoPDotEval.LStep.det
#print axioms CoPDotEval.LSteps.trans
#print axioms CoPDotEval.LSteps.single
#print axioms CoPDotEval.LSteps.sel
#print axioms CoPDotEval.LSteps.confl
#print axioms CoPDotEval.Loc.steps_eq
#print axioms CoPDotEval.LSteps.sel_inv_aux
#print axioms CoPDotEval.LSteps.sel_inv
#print axioms CoPDotEval.Joinable.admissible
#print axioms CoPDotEval.Joinable.of_steps
#print axioms CoPDotEval.Reaches.unique
#print axioms CoPDotEval.Reaches.of_join
#print axioms CoPDotEval.Live.sel_inv
#print axioms CoPDotEval.FieldOK.of_join
#print axioms CoPDotEval.FieldOK.of_step
#print axioms CoPDotEval.Reaches.fieldOK
#print axioms CoPDotEval.Live.steps
#print axioms CoPDotEval.Reaches.live

-- probe3/CoPDotEval/Measure.lean
#print axioms CoPDotEval.lvl_lt
#print axioms CoPDotEval.lvl_succ
#print axioms CoPDotEval.Path.root_subst
#print axioms CoPDotEval.View.ch_repath
#print axioms CoPDotEval.compile_ch
#print axioms CoPDotEval.Step.path
#print axioms CoPDotEval.LStep.lvl
#print axioms CoPDotEval.LSteps.lvl
#print axioms CoPDotEval.VarsExcept.lift
#print axioms CoPDotEval.LvlLe.lift
#print axioms CoPDotEval.LvlLe.path
#print axioms CoPDotEval.evCh_esubst_le
#print axioms CoPDotEval.coCh_esubst_le
#print axioms CoPDotEval.coCh_inst_le
#print axioms CoPDotEval.Step.measure_lt
#print axioms CoPDotEval.step_acc

-- probe3/CoPDotEval/Normal.lean
#print axioms CoPDotEval.Steps.trans
#print axioms CoPDotEval.EvTy.eval
#print axioms CoPDotEval.eval_evidence
#print axioms CoPDotEval.evidence_live
#print axioms CoPDotEval.alias_sound
#print axioms CoPDotEval.evidence_fun_loc
#print axioms CoPDotEval.evidence_not_bot
#print axioms CoPDotEval.no_top_le_bot
#print axioms CoPDotEval.Live.step
#print axioms CoPDotEval.Live.steps_live
#print axioms CoPDotEval.lookup_safe
#print axioms CoPDotEval.evidence_lookup_safe

-- probe3/CoPDotEval/Resolution.lean
#print axioms CoPDotEval.Res.conv_det
#print axioms CoPDotEval.ResStar.conv_left
#print axioms CoPDotEval.ResStar.conv_right
#print axioms CoPDotEval.ResStar.rfl'
#print axioms CoPDotEval.ResStar.cons
#print axioms CoPDotEval.ResStar.inv
#print axioms CoPDotEval.Res.source_head
#print axioms CoPDotEval.ResStar.normal
#print axioms CoPDotEval.ResStar.join

-- probe3/CoPDotEval/Safety.lean
#print axioms CoPDotEval.Step.preservation
#print axioms CoPDotEval.EvTy.progress

-- probe3/CoPDotEval/Seals.lean
#print axioms CoPDotEval.strengthen_weaken
#print axioms CoPDotEval.strengthen_some
#print axioms CoPDotEval.strengthen_none

-- probe3/CoPDotEval/Shape.lean
#print axioms CoPDotEval.decLabel_subst
#print axioms CoPDotEval.recLabels_subst
#print axioms CoPDotEval.LocTy.head
#print axioms CoPDotEval.SubInt.subst
#print axioms CoPDotEval.SubInt.trans
#print axioms CoPDotEval.SubInt.and_left
#print axioms CoPDotEval.SubInt.and_right
#print axioms CoPDotEval.SubInt.shape
#print axioms CoPDotEval.SubInt.label_mem
#print axioms CoPDotEval.Comp.label_mem
#print axioms CoPDotEval.Comp.dshape
#print axioms CoPDotEval.Comp.unique_aux
#print axioms CoPDotEval.Comp.unique
#print axioms CoPDotEval.Shape.subst
#print axioms CoPDotEval.DShape.subst
#print axioms CoPDotEval.Shape.of_subst_tight
#print axioms CoPDotEval.DShape.of_subst_tight
#print axioms CoPDotEval.erase_label_typ
#print axioms CoPDotEval.DTy.shape
#print axioms CoPDotEval.DsTy.shape
#print axioms CoPDotEval.VTy.locTy

-- probe3/CoPDotEval/Views.lean
#print axioms CoPDotEval.View.repath_path
#print axioms CoPDotEval.View.Ok.repath
#print axioms CoPDotEval.LocTy.head_cases
#print axioms CoPDotEval.Shape.head_cases
#print axioms CoPDotEval.Wrap.head_cases
#print axioms CoPDotEval.Shape.normal
#print axioms CoPDotEval.Wrap.target_normal
#print axioms CoPDotEval.Res.not_conv_normal
#print axioms CoPDotEval.ResStar.trans
#print axioms CoPDotEval.VwTy.ok
#print axioms CoPDotEval.VwTy.live
#print axioms CoPDotEval.VwTy.pre
#print axioms CoPDotEval.VwTy.conv
#print axioms CoPDotEval.VwTy.back
#print axioms CoPDotEval.VwTy.fwd'
#print axioms CoPDotEval.VwTy.fwd_mu
#print axioms CoPDotEval.VwTy.inj_inv
#print axioms CoPDotEval.VwTy.repath

-- probe4/CoPDotStore/Binding.lean
#print axioms CoPDotStore.Ty.weaken_rename_lift
#print axioms CoPDotStore.Ty.weaken_subst_lift
#print axioms CoPDotStore.Ty.substPath_rename
#print axioms CoPDotStore.tight_mu_subst
#print axioms CoPDotStore.tight_mu_rename
#print axioms CoPDotStore.Def.label_subst
#print axioms CoPDotStore.Defs.get_subst
#print axioms CoPDotStore.Defs.hasnt_subst
#print axioms CoPDotStore.Defs.hasnt_rename
#print axioms CoPDotStore.Def.label_rename
#print axioms CoPDotStore.ADef.erase_label
#print axioms CoPDotStore.ADef.label_esubst
#print axioms CoPDotStore.ADef.label_rename
#print axioms CoPDotStore.ADefs.erase_get
#print axioms CoPDotStore.ADefs.get?_esubst
#print axioms CoPDotStore.ADefs.get?_rename
#print axioms CoPDotStore.ASeal.esubst_rename
#print axioms CoPDotStore.ASeal.map_esubst_rename
#print axioms NestedStore.Meta.esubst_rename
#print axioms NestedStore.Metas.esubst_rename
#print axioms CoPDotStore.ATm.esubst_rename
#print axioms CoPDotStore.AVal.esubst_rename
#print axioms CoPDotStore.ADef.esubst_rename
#print axioms CoPDotStore.ADefs.esubst_rename
#print axioms CoPDotStore.ESub.one_compRename
#print axioms CoPDotStore.ADefs.esubst_one_rename

-- probe4/CoPDotStore/Corollaries.lean
#print axioms CoPDotStore.Dec.subst_id
#print axioms CoPDotAnn.PTy.of_id
#print axioms CoPDotAnn.CTy.of_id
#print axioms CoPDotAnn.TTy.of_id
#print axioms CoPDotAnn.VTy.of_id
#print axioms CoPDotAnn.DTy.of_id
#print axioms CoPDotAnn.DsTy.of_id
#print axioms CoPDotStore.SubTyped.id_mono
#print axioms CoPDotAnn.PTy.mono
#print axioms CoPDotAnn.CTy.mono
#print axioms CoPDotAnn.TTy.mono
#print axioms CoPDotAnn.VTy.mono
#print axioms CoPDotAnn.DTy.mono
#print axioms CoPDotAnn.DsTy.mono
#print axioms CoPDotStore.CtxConv.refl
#print axioms CoPDotStore.CtxConv.cons
#print axioms CoPDotStore.CtxConv.consSelf
#print axioms CoPDotStore.SubTyped.id_conv
#print axioms CoPDotAnn.PTy.conv_ctx
#print axioms CoPDotAnn.CTy.conv_ctx
#print axioms CoPDotAnn.TTy.conv_ctx
#print axioms CoPDotAnn.VTy.conv_ctx
#print axioms CoPDotAnn.DsTy.conv_ctx
#print axioms CoPDotAnn.CTy.conv_entry
#print axioms CoPDotAnn.TTy.conv_entry
#print axioms CoPDotAnn.TTy.conv_entry_under
#print axioms CoPDotAnn.CTy.conv_entry_under
#print axioms CoPDotStore.one_rel
#print axioms CoPDotStore.SubTyped.one
#print axioms CoPDotStore.SubTyped.oneSelf
#print axioms CoPDotAnn.PTy.subst_arg
#print axioms CoPDotAnn.CTy.subst_arg
#print axioms CoPDotAnn.TTy.subst_arg
#print axioms CoPDotAnn.DsTy.open_self
#print axioms CoPDotStore.ESub.narrow_paths
#print axioms CoPDotStore.SubTyped.narrow
#print axioms CoPDotAnn.TTy.narrow
#print axioms CoPDotStore.ESub.repl_paths
#print axioms CoPDotStore.ESub.narrow_eq_repl
#print axioms CoPDotStore.SubTyped.repl
#print axioms CoPDotAnn.TTy.repl
#print axioms CoPDotAnn.PTy.repl
#print axioms CoPDotAnn.TTy.valSc
#print axioms CoPDotStore.ESub.openRoot_paths
#print axioms CoPDotStore.Ty.open_weaken_self
#print axioms CoPDotStore.SubTyped.openRoot
#print axioms CoPDotAnn.DsTy.open_root
#print axioms CoPDotAnn.CTy.inv_all_gen
#print axioms CoPDotAnn.CTy.inv_all_full

-- probe4/CoPDotStore/CtxRename.lean
#print axioms CoPDotStore.RenCtx.succ
#print axioms CoPDotEval.SubInt.rename
#print axioms CoPDotEval.LocHead.rename
#print axioms CoPDotEval.LocTy.subst
#print axioms CoPDotEval.LocTy.weaken
#print axioms CoPDotStore.comp_rename
#print axioms CoPDotEval.Loc.rename
#print axioms CoPDotEval.LStep.rename
#print axioms CoPDotEval.LSteps.rename
#print axioms CoPDotStore.Joinable.rename
#print axioms CoPDotEval.Loc.weaken
#print axioms CoPDotEval.LStep.weaken
#print axioms CoPDotEval.LSteps.weaken
#print axioms CoPDotStore.Joinable.weaken
#print axioms CoPDotStore.Joinable.lift_le
#print axioms CoPDotStore.Joinable.lift_lift_le

-- probe4/CoPDotStore/Instantiate.lean
#print axioms CoPDotStore.SubTypedExcept.lift
#print axioms CoPDotStore.SubTypedExcept.liftSelf
#print axioms CoPDotStore.PTy.esubstExcept
#print axioms CoPDotStore.CTy.esubstExcept
#print axioms CoPDotStore.SubTypedExcept.one
#print axioms CoPDotStore.CTy.inst
#print axioms CoPDotStore.PTy.inst

-- probe4/CoPDotStore/Open.lean
#print axioms CoPDotStore.opened_nested
#print axioms CoPDotStore.opened_erase
#print axioms CoPDotStore.LitAt.unique
#print axioms CoPDotStore.LamAt.unique
#print axioms CoPDotAnn.DTy.label
#print axioms CoPDotAnn.DsTy.of_get
#print axioms CoPDotAnn.DsTy.get_of_comp
#print axioms CoPDotAnn.DTy.new_inv
#print axioms CoPDotAnn.DTy.lam_inv
#print axioms CoPDotAnn.DTy.path_inv
#print axioms CoPDotAnn.DTy.typ_inv
#print axioms CoPDotAnn.DTy.mu_inv
#print axioms CoPDotAnn.DTy.all_inv
#print axioms CoPDotAnn.DTy.sngl_inv
#print axioms CoPDotStore.LitAt.typed
#print axioms CoPDotStore.LitAt.evidence
#print axioms CoPDotStore.LitAt.path_field
#print axioms CoPDotStore.LitAt.typ_field
#print axioms CoPDotStore.LamAt.typed
#print axioms CoPDotStore.LamAt.body_typed
#print axioms CoPDotStore.Loc.lit_aux
#print axioms CoPDotEval.Loc.lit
#print axioms CoPDotStore.Loc.lam_aux
#print axioms CoPDotEval.Loc.lam
#print axioms CoPDotEval.Loc.valAt
#print axioms CoPDotStore.ValAt.loc
#print axioms CoPDotStore.opened_weaken
#print axioms CoPDotStore.LitAt.weaken
#print axioms CoPDotStore.LamAt.weaken
#print axioms CoPDotStore.ValAt.weaken

-- probe4/CoPDotStore/Renaming.lean
#print axioms CoPDotStore.RenTyped.lift
#print axioms CoPDotStore.RenTyped.liftSelf
#print axioms CoPDotStore.RenTyped.succ
#print axioms CoPDotAnn.PTy.rename
#print axioms CoPDotAnn.CTy.rename
#print axioms NestedStore.MetaTy.rename
#print axioms NestedStore.MetasTy.rename
#print axioms CoPDotAnn.TTy.rename
#print axioms CoPDotAnn.VTy.rename
#print axioms CoPDotAnn.DTy.rename
#print axioms CoPDotAnn.DsTy.rename
#print axioms CoPDotAnn.PTy.weaken
#print axioms CoPDotAnn.CTy.weaken
#print axioms CoPDotAnn.VTy.weaken

-- probe4/CoPDotStore/SourceLookup.lean
#print axioms CoPDotStore.src_field
#print axioms CoPDotStore.opened_erase_at
#print axioms CoPDotStore.opened_erase_get
#print axioms CoPDotStore.LitAt.src
#print axioms CoPDotStore.LamAt.src
#print axioms CoPDotStore.ValAt.src
#print axioms CoPDotEval.LStep.src
#print axioms CoPDotEval.LSteps.src
#print axioms CoPDotStore.ValAt.root
#print axioms CoPDotStore.src_step_inv
#print axioms CoPDotEval.LStep.of_src
#print axioms CoPDotStore.lstep_iff_src
#print axioms CoPDotStore.src_val_inv
#print axioms CoPDotStore.loc_iff_src
#print axioms CoPDotStore.lookups_inv
#print axioms CoPDotStore.lsteps_iff_src
#print axioms CoPDotStore.lookups_val_iff

-- probe4/CoPDotStore/Store.lean
#print axioms CoPDotStore.AStore.erase_get
#print axioms CoPDotStore.AStore.get_there
#print axioms CoPDotStore.AStore.get_here
#print axioms CoPDotStore.StoreTy.wf
#print axioms CoPDotStore.StoreTy.get_typed
#print axioms CoPDotStore.StoreTy.alloc
#print axioms CoPDotStore.StoreTy.alloc_new
#print axioms CoPDotStore.opened_root
#print axioms CoPDotAnn.VTy.mu_inv
#print axioms CoPDotAnn.VTy.all_inv
#print axioms CoPDotAnn.VTy.new_inv
#print axioms CoPDotAnn.VTy.lam_inv

-- probe4/CoPDotStore/Substitution.lean
#print axioms CoPDotStore.RenTyped.succSelf
#print axioms CoPDotStore.SubTyped.lift
#print axioms CoPDotStore.SubTyped.liftSelf
#print axioms CoPDotAnn.PTy.esubst
#print axioms CoPDotAnn.CTy.esubst
#print axioms NestedStore.MetaTy.esubst
#print axioms NestedStore.MetasTy.esubst
#print axioms CoPDotAnn.TTy.esubst
#print axioms CoPDotAnn.VTy.esubst
#print axioms CoPDotAnn.DTy.esubst
#print axioms CoPDotAnn.DsTy.esubst

-- probe5/CoPDotMach/Admin.lean
#print axioms CoPDotMach.AStep.store
#print axioms CoPDotMach.peel_weight_lt
#print axioms CoPDotMach.AStep.measure
#print axioms CoPDotMach.AStep.measure'
#print axioms CoPDotMach.admin_acc_aux
#print axioms CoPDotMach.admin_acc
#print axioms CoPDotMach.Ok.admin_acc
#print axioms CoPDotMach.no_infinite_of_acc
#print axioms CoPDotMach.admin_no_infinite
#print axioms CoPDotMach.Ok.admin_no_infinite
#print axioms CoPDotMach.admin_progress
#print axioms CoPDotMach.Cfg.Below.trans
#print axioms CoPDotMach.ASteps.measure_below
#print axioms CoPDotMach.ASteps.weight_lt

-- probe5/CoPDotMach/Erase.lean
#print axioms CoPDotMach.eraseK_weakenK
#print axioms CoPDotMach.map_rename_id
#print axioms CoPDotMach.plug_red
#print axioms CoPDotMach.red_tm
#print axioms CoPDotMach.erase_one
#print axioms CoPDotMach.erase_narrow
#print axioms CoPDotMach.AStep.erase
#print axioms CoPDotMach.RStep.erase_letVal
#print axioms CoPDotMach.RStep.erase_letValS
#print axioms CoPDotMach.RStep.erase_letS
#print axioms CoPDotMach.RStep.erase
#print axioms CoPDotMach.MStep.erase

-- probe5/CoPDotMach/Machine.lean
#print axioms CoPDotMach.unsealed_bound
#print axioms CoPDotMach.mstep_iff
#print axioms CoPDotMach.KTy.conv
#print axioms CoPDotMach.KTy.weaken
#print axioms CoPDotMach.KBacked.weaken
#print axioms CoPDotMach.sealSub_narrow_lift
#print axioms CoPDotMach.beta_ok
#print axioms CoPDotMach.AStep.preservation
#print axioms CoPDotMach.RStep.preservation
#print axioms CoPDotMach.MStep.preservation
#print axioms CoPDotMach.MSteps.preservation
#print axioms CoPDotMach.Ok.progress
#print axioms CoPDotMach.Ok.init
#print axioms CoPDotMach.safety
#print axioms CoPDotMach.reach_ok

-- probe5/CoPDotMach/Raw.lean
#print axioms CoPDotMach.VwTyR.base
#print axioms CoPDotMach.RawBase.ok
#print axioms CoPDotMach.RawBase.live
#print axioms CoPDotMach.RawBase.repath
#print axioms CoPDotMach.EvTyR.shape
#print axioms CoPDotMach.VwTyR.pre
#print axioms CoPDotMach.VwTyR.conv
#print axioms CoPDotMach.VwTyR.back
#print axioms CoPDotMach.VwTyR.fwd'
#print axioms CoPDotMach.VwTyR.fwd_mu
#print axioms CoPDotMach.VwTyR.inj_inv
#print axioms CoPDotMach.VwTyR.no_bot
#print axioms CoPDotMach.VwTyR.canon_and
#print axioms CoPDotMach.VwTyR.canon_all
#print axioms CoPDotMach.EvTyR.conv
#print axioms CoPDotMach.Step.preservation_raw
#print axioms CoPDotMach.EvTyR.progress
#print axioms CoPDotMach.VwTyR.repath

-- probe5/CoPDotMach/Runtime.lean
#print axioms CoPDotEval.Lk.ofStore_eq
#print axioms CoPDotMach.SStep.iff_step
#print axioms CoPDotMach.SStep.force
#print axioms CoPDotMach.SStep.skip

-- probe5/CoPDotMach/Tools.lean
#print axioms CoPDotMach.ASteps.preservation
#print axioms CoPDotMach.ASteps.trans
#print axioms CoPDotMach.SSteps.trans
#print axioms CoPDotMach.SSteps.map
#print axioms CoPDotMach.SSteps.cast
#print axioms CoPDotMach.SSteps.seq
#print axioms CoPDotMach.SSteps.unfold
#print axioms CoPDotMach.SSteps.sel
#print axioms CoPDotMach.SSteps.p1
#print axioms CoPDotMach.SSteps.p2
#print axioms CoPDotMach.SSteps.id
#print axioms CoPDotMach.SSteps.sngl
#print axioms CoPDotMach.SSteps.rq
#print axioms CoPDotMach.SSteps.inj_force
#print axioms CoPDotMach.ASteps.ev
#print axioms CoPDotMach.ASteps.evR
#print axioms CoPDotMach.Reach.refl
#print axioms CoPDotMach.Reach.trans
#print axioms CoPDotMach.Reach.adm
#print axioms CoPDotMach.Reach.real
#print axioms CoPDotMach.Reach.asteps
#print axioms CoPDotMach.MSteps.erase
#print axioms CoPDotMach.Reach.erase
#print axioms CoPDotMach.Reach.ok
#print axioms CoPDotMach.init_erase
#print axioms CoPDotMach.run_erase
#print axioms CoPDotMach.run_safe

-- probe6/CoPDotBridge/Lift.lean
#print axioms CoPDotMach.MSteps.of_asteps
#print axioms CoPDotMach.MSteps.single
#print axioms CoPDotMach.MSteps.trans
#print axioms CoPDotMach.ASteps.erase
#print axioms CoPDotBridge.erase_parts
#print axioms CoPDotBridge.red_of_erase_eq
#print axioms CoPDotMach.Final.normForm
#print axioms CoPDotBridge.normForm_of_asteps
#print axioms CoPDotMach.Ok.erase_progress
#print axioms CoPDotBridge.lift_step
#print axioms CoPDotBridge.lift_reds_aux
#print axioms CoPDotBridge.lift_reds
#print axioms CoPDotBridge.reach_annotated
#print axioms CoPDotMach.Ok.path_safe
#print axioms CoPDotBridge.admissible_erasure_safety
#print axioms CoPDotMach.Ok.backed
#print axioms CoPDotMach.Ok.consistent
#print axioms CoPDotBridge.erasure_consistent

-- CallLookup/Lookup.lean
#print axioms CallLookup.fnTy_baseAt
#print axioms CallLookup.decl_slot_iff
#print axioms CallLookup.decl_slot
#print axioms CallLookup.lookup_cons_here
#print axioms CallLookup.lookup_cons_there
#print axioms CallLookup.fnTy_sb
#print axioms CallLookup.fnTy_sb_all
#print axioms CallLookup.sbAt_parts
#print axioms CallLookup.sbAt_fnTy
#print axioms CallLookup.lookup_sb
#print axioms CallLookup.lookup_sbAt
#print axioms CallLookup.one_var_there
#print axioms CallLookup.one_var_here
#print axioms CallLookup.lookup_one_there
#print axioms CallLookup.lookup_one_here
#print axioms CallLookup.fnTy_gsubst
#print axioms CallLookup.lookup_gsubst_there
#print axioms CallLookup.lookup_gsubst_there_all
#print axioms CallLookup.fnTy_gsubst_here
#print axioms CallLookup.lookup_gsubst_here_iff
#print axioms CallLookup.lookup_gsubst_here
#print axioms CallLookup.lookup_gsubst_here_at
#print axioms CallLookup.gsubst_here_fn
#print axioms CallLookup.id_var
#print axioms CallLookup.fnTy_gnarrowCore
#print axioms CallLookup.lookup_narrow_there
#print axioms CallLookup.lookup_gnarrowCore_there_iff
#print axioms CallLookup.lookup_gnarrowCore_there
#print axioms CallLookup.lookup_gnarrowCore_here_iff
#print axioms CallLookup.lookup_gnarrowCore_here
#print axioms CallLookup.lookup_gnarrowCore_here_eq
#print axioms CallLookup.gnarrow_here_fn
#print axioms CallLookup.fnTy_gnarrow
#print axioms CallLookup.lookup_gnarrow_there
#print axioms CallLookup.lookup_gnarrow_here_iff
#print axioms CallLookup.lookup_gnarrow_here
#print axioms CallLookup.lookup_gnarrow_here_eq
#print axioms CallLookup.lookup_gsubst_gnarrow_there

-- CallLookup/Checks.lean
#print axioms CallLookup.kInit_lookup
#print axioms CallLookup.kB_lookup
#print axioms CallLookup.kB_base
#print axioms CallLookup.kB_slot
#print axioms CallLookup.rdyKB_eq
#print axioms CallLookup.kInitW_lookup
#print axioms CallLookup.kD_lookup
#print axioms CallLookup.kC_lookup
#print axioms CallLookup.kD_slot
#print axioms CallLookup.kC_slot
#print axioms CallLookup.nextKD_eq
#print axioms CallLookup.nextKC_eq
#print axioms CallLookup.kDC_kept
#print axioms CallLookup.mInit_lookup
#print axioms CallLookup.mDecl_eq
#print axioms CallLookup.mN_lookup
#print axioms CallLookup.mN_weak
#print axioms CallLookup.mN_slot
#print axioms CallLookup.nextM_eq
#print axioms CallLookup.mN_fn_kept
#print axioms CallLookup.zCallF_lookup
#print axioms CallLookup.zF_lookup
#print axioms CallLookup.zCallT_lookup
#print axioms CallLookup.zT_out
#print axioms CallLookup.zT_fnTy
#print axioms CallLookup.zT_no_lookup
#print axioms CallLookup.zT_cases

-- Part 2: definitions, abbreviations, structures and inductive types

-- AllocDecomp/Checks.lean
#print axioms AllocDecomp.wA
#print axioms AllocDecomp.next1'
#print axioms AllocDecomp.wSelI
#print axioms AllocDecomp.mLam
#print axioms AllocDecomp.wvM
#print axioms AllocDecomp.mApp
#print axioms AllocDecomp.gB
#print axioms AllocDecomp.mTm
#print axioms AllocDecomp.mInit
#print axioms AllocDecomp.mBody1
#print axioms AllocDecomp.mBody2
#print axioms AllocDecomp.mFs
#print axioms AllocDecomp.mCont
#print axioms AllocDecomp.wM
#print axioms AllocDecomp.mIn
#print axioms AllocDecomp.mOut
#print axioms AllocDecomp.hsM
#print axioms AllocDecomp.mBody1N
#print axioms AllocDecomp.mBody2N
#print axioms AllocDecomp.rdyM
#print axioms AllocDecomp.outM
#print axioms AllocDecomp.mNext
#print axioms AllocDecomp.fM
#print axioms AllocDecomp.nextM

-- AllocDecomp/Next.lean
#print axioms AllocDecomp.readyRecord
#print axioms AllocDecomp.readyRecordPlug
#print axioms AllocDecomp.readyAllocBase
#print axioms AllocDecomp.nextAllocFollow
#print axioms AllocDecomp.nextAllocBody
#print axioms AllocDecomp.nextAllocPath

-- AllocDecomp/Record.lean
#print axioms AllocDecomp.allocHs
#print axioms AllocDecomp.allocSplit

-- AllocSubst/Instances.lean
#print axioms AllocSubst.body_G
#print axioms AllocSubst.arg_G
#print axioms AllocSubst.red_gsubst_raw
#print axioms AllocSubst.red_by_gsubst
#print axioms AllocSubst.TAA
#print axioms AllocSubst.TLq
#print axioms AllocSubst.dLq
#print axioms AllocSubst.MLq
#print axioms AllocSubst.eLq
#print axioms AllocSubst.treeL
#print axioms AllocSubst.eLx_G
#print axioms AllocSubst.eLo_by_gsubst
#print axioms AllocSubst.gRootTree
#print axioms AllocSubst.gtyClaims
#print axioms AllocSubst.gsubClaims
#print axioms AllocSubst.gdefClaims
#print axioms AllocSubst.gdefsClaims

-- AllocSubst/Paths.lean
#print axioms AllocSubst.toF
#print axioms AllocSubst.toFsub
#print axioms AllocSubst.toFpath
#print axioms AllocSubst.gretype
#print axioms AllocSubst.gtm_cast
#print axioms AllocSubst.gdef_repath
#print axioms AllocSubst.gdefs_repath
#print axioms AllocSubst.GCtxSub
#print axioms AllocSubst.GCtxSub.toF
#print axioms AllocSubst.GCtxSub.ofF
#print axioms AllocSubst.GCtxSub.toS
#print axioms AllocSubst.GCtxSub.ofS
#print axioms AllocSubst.GCtxSub.consN
#print axioms AllocSubst.GCtxSub.consSelfN
#print axioms AllocSubst.GCtxSub.cons
#print axioms AllocSubst.GCtxSub.consSelf
#print axioms AllocSubst.GCtxSub.toN
#print axioms AllocSubst.GCtxSub.one_cons
#print axioms AllocSubst.GCtxSub.one_self

-- AllocSubst/Subst.lean
#print axioms AllocSubst.sb_gty
#print axioms AllocSubst.sb_gsub
#print axioms AllocSubst.sb_gdef
#print axioms AllocSubst.sb_gdefs
#print axioms AllocSubst.gsubst_tm
#print axioms AllocSubst.gsubst_sub
#print axioms AllocSubst.gsubst_def
#print axioms AllocSubst.gsubst_defs
#print axioms AllocSubst.gsubst_tm_claims
#print axioms AllocSubst.gsubst_defs_claims
#print axioms AllocSubst.gsubst_self_tm
#print axioms AllocSubst.gsubst_self_sub
#print axioms AllocSubst.gsubst_self_def
#print axioms AllocSubst.gsubst_self_defs
#print axioms AllocSubst.gopen_defs

-- CallDecomp/Checks.lean
#print axioms CallDecomp.γK
#print axioms CallDecomp.GK
#print axioms CallDecomp.ΔK
#print axioms CallDecomp.stK
#print axioms CallDecomp.kTmW
#print axioms CallDecomp.kStored
#print axioms CallDecomp.kInitW
#print axioms CallDecomp.kBodyW
#print axioms CallDecomp.gK
#print axioms CallDecomp.fK
#print axioms CallDecomp.kArg
#print axioms CallDecomp.wK
#print axioms CallDecomp.kCallD
#print axioms CallDecomp.kOutD
#print axioms CallDecomp.kBodyD
#print axioms CallDecomp.kCallC
#print axioms CallDecomp.kOutC
#print axioms CallDecomp.hsK
#print axioms CallDecomp.kBodyN
#print axioms CallDecomp.kBodyC
#print axioms CallDecomp.outerLen
#print axioms CallDecomp.rdyKD
#print axioms CallDecomp.outKD
#print axioms CallDecomp.kNextD
#print axioms CallDecomp.rdyKC
#print axioms CallDecomp.outKC
#print axioms CallDecomp.kNextC
#print axioms CallDecomp.hK
#print axioms CallDecomp.nextKD
#print axioms CallDecomp.nextKC

-- CallDecomp/Narrow.lean
#print axioms LetDecomp.Split.reterm
#print axioms LetDecomp.Split.narrow

-- CallDecomp/Next.lean
#print axioms CallDecomp.readyAtBase
#print axioms CallDecomp.readyDeclBody
#print axioms CallDecomp.readyCmpBody
#print axioms CallDecomp.nextDeclFollow
#print axioms CallDecomp.nextDeclBody
#print axioms CallDecomp.nextCmpFollow
#print axioms CallDecomp.nextCmpBody

-- CallDecomp/Output.lean
#print axioms CallDecomp.declSplit
#print axioms CallDecomp.cmpSplit

-- CallParts/Checks.lean
#print axioms CallParts.rootSubs
#print axioms CallParts.ovW
#print axioms CallParts.hsO

-- CallParts/Instances.lean
#print axioms SubCall.AppParts.narrow

-- CallParts/Parts.lean
#print axioms SubCall.Wraps.restart
#print axioms SubCall.AppParts.retype
#print axioms SubCall.AppParts.cast
#print axioms SubCall.AppParts.sb

-- ClassSubst/Boundary.lean
#print axioms ClassSubst.xRead
#print axioms ClassSubst.cMu
#print axioms ClassSubst.oVar
#print axioms ClassSubst.oRefl
#print axioms ClassSubst.cTyp
#print axioms ClassSubst.oTrans
#print axioms ClassSubst.bF
#print axioms ClassSubst.Gw
#print axioms ClassSubst.wb
#print axioms ClassSubst.cFld
#print axioms ClassSubst.cFld_out

-- ClassSubst/Image.lean
#print axioms ClassSubst.Need
#print axioms ClassSubst.need
#print axioms ClassSubst.imgAt
#print axioms ClassSubst.imgOK
#print axioms ClassSubst.ImgOK

-- ClassSubst/Lifted.lean
#print axioms ClassSubst.renG
#print axioms ClassSubst.renGsub

-- ClassSubst/Param.lean
#print axioms ClassSubst.yxBody

-- ConditionalStep/Checks.lean
#print axioms ConditionalStep.rdy1
#print axioms ConditionalStep.out1
#print axioms ConditionalStep.rdy2
#print axioms ConditionalStep.out2
#print axioms ConditionalStep.rdy3
#print axioms ConditionalStep.out3
#print axioms ConditionalStep.rdy4
#print axioms ConditionalStep.out4
#print axioms ConditionalStep.rdy5
#print axioms ConditionalStep.rdyFF
#print axioms ConditionalStep.outFF
#print axioms ConditionalStep.rdyOvD
#print axioms ConditionalStep.rdyOvC
#print axioms ConditionalStep.outOvD
#print axioms ConditionalStep.outOvC
#print axioms ConditionalStep.rdyO
#print axioms ConditionalStep.outO

-- ConditionalStep/Ready.lean
#print axioms ConditionalStep.Ready

-- ConditionalStep/Step.lean
#print axioms ConditionalStep.StepOut
#print axioms ConditionalStep.StepOut.cast
#print axioms ConditionalStep.idOut
#print axioms ConditionalStep.succOut
#print axioms ConditionalStep.stepOut

-- DeclCall/Boundary.lean
#print axioms DeclCall.f2
#print axioms DeclCall.ffFun
#print axioms DeclCall.ffArg
#print axioms DeclCall.ffCall

-- DeclCall/Call.lean
#print axioms DeclCall.declCall
#print axioms DeclCall.declOut
#print axioms DeclCall.declRed

-- DeclCall/Chain.lean
#print axioms DeclCall.foFunR
#print axioms DeclCall.oTop
#print axioms DeclCall.oOut
#print axioms DeclCall.oOutP
#print axioms DeclCall.oTopC
#print axioms DeclCall.oOutC
#print axioms DeclCall.claimArg

-- DeclSub/Bounds.lean
#print axioms DeclSub.dclTy
#print axioms DeclSub.dclSub
#print axioms DeclSub.declOK
#print axioms DeclSub.typOK
#print axioms DeclSub.dclApp

-- DeclSub/Param.lean
#print axioms DeclSub.TI
#print axioms DeclSub.xA
#print axioms DeclSub.yx
#print axioms DeclSub.innerLam
#print axioms DeclSub.hLam
#print axioms DeclSub.Th3
#print axioms DeclSub.hBody
#print axioms DeclSub.γP2
#print axioms DeclSub.GP2
#print axioms DeclSub.ΔP2
#print axioms DeclSub.stP2
#print axioms DeclSub.γP3
#print axioms DeclSub.GP3
#print axioms DeclSub.ΔP3
#print axioms DeclSub.stP3
#print axioms DeclSub.o3
#print axioms DeclSub.f3
#print axioms DeclSub.h3
#print axioms DeclSub.oDecl3
#print axioms DeclSub.dArgP
#print axioms DeclSub.dArgC
#print axioms DeclSub.kLam
#print axioms DeclSub.hoP
#print axioms DeclSub.hoC
#print axioms DeclSub.kTyP
#print axioms DeclSub.kTyC
#print axioms DeclSub.kBodyP
#print axioms DeclSub.kBodyC
#print axioms DeclSub.γP4
#print axioms DeclSub.GP4
#print axioms DeclSub.ΔP4
#print axioms DeclSub.stP4
#print axioms DeclSub.stC4
#print axioms DeclSub.o4
#print axioms DeclSub.f4'
#print axioms DeclSub.k4
#print axioms DeclSub.oDecl4
#print axioms DeclSub.fArg
#print axioms DeclSub.fArgC
#print axioms DeclSub.contP
#print axioms DeclSub.contC
#print axioms DeclSub.kBody4
#print axioms DeclSub.kBodyC4
#print axioms DeclSub.foP
#print axioms DeclSub.foC
#print axioms DeclSub.dArg4
#print axioms DeclSub.dArgC4
#print axioms DeclSub.foFun
#print axioms DeclSub.foFunC
#print axioms DeclSub.foExpected
#print axioms DeclSub.foCExpected
#print axioms DeclSub.FO
#print axioms DeclSub.dChain4
#print axioms DeclSub.chainFun4
#print axioms DeclSub.chainCall4
#print axioms DeclSub.prog
#print axioms DeclSub.prog_ty
#print axioms DeclSub.lvO
#print axioms DeclSub.lvF
#print axioms DeclSub.lvH

-- FnAlloc/Chain.lean
#print axioms FnAlloc.restO
#print axioms FnAlloc.hSpine
#print axioms FnAlloc.hoOutR
#print axioms FnAlloc.kLetR
#print axioms FnAlloc.lvK
#print axioms FnAlloc.kSpine
#print axioms FnAlloc.fArgR
#print axioms FnAlloc.kfRefl
#print axioms FnAlloc.foR
#print axioms FnAlloc.threeSubs
#print axioms FnAlloc.spineApp

-- FnAlloc/Spine.lean
#print axioms FnAlloc.isRefl
#print axioms FnAlloc.reflVar
#print axioms FnAlloc.spineOut
#print axioms FnAlloc.spineRed

-- FnCompare/Boundary.lean
#print axioms FnCompare.gCmpFun
#print axioms FnCompare.gCmp
#print axioms FnCompare.gNarrow
#print axioms FnCompare.gBody
#print axioms FnCompare.gOutC
#print axioms FnCompare.gOutD
#print axioms FnCompare.o2
#print axioms FnCompare.oDecl2
#print axioms FnCompare.cDom
#print axioms FnCompare.domFun
#print axioms FnCompare.domArg
#print axioms FnCompare.domCall
#print axioms FnCompare.domOut
#print axioms FnCompare.oI
#print axioms FnCompare.oI'
#print axioms FnCompare.oDeclI
#print axioms FnCompare.oDeclI'
#print axioms FnCompare.cResI
#print axioms FnCompare.resFun
#print axioms FnCompare.resCall
#print axioms FnCompare.resBody
#print axioms FnCompare.resOut
#print axioms FnCompare.resAlt
#print axioms FnCompare.argFun
#print axioms FnCompare.oRefl2
#print axioms FnCompare.argCall
#print axioms FnCompare.argOut

-- FnCompare/Call.lean
#print axioms FnCompare.cmpCall
#print axioms FnCompare.cmpBody
#print axioms FnCompare.cmpOut
#print axioms FnCompare.cmpRed

-- FnCompare/Instances.lean
#print axioms FnCompare.outerRefl
#print axioms FnCompare.ffBody
#print axioms FnCompare.ffOut
#print axioms FnCompare.fVar4
#print axioms FnCompare.detFun
#print axioms FnCompare.detCall
#print axioms FnCompare.detOut
#print axioms FnCompare.idFLam
#print axioms FnCompare.TidF
#print axioms FnCompare.γI
#print axioms FnCompare.GI
#print axioms FnCompare.ΔI
#print axioms FnCompare.stI
#print axioms FnCompare.iI
#print axioms FnCompare.fI
#print axioms FnCompare.iFun
#print axioms FnCompare.iArg
#print axioms FnCompare.iCall
#print axioms FnCompare.iOut
#print axioms FnCompare.wLam
#print axioms FnCompare.Tw
#print axioms FnCompare.γW
#print axioms FnCompare.GW
#print axioms FnCompare.ΔW
#print axioms FnCompare.wBody
#print axioms FnCompare.stW
#print axioms FnCompare.wW
#print axioms FnCompare.fW
#print axioms FnCompare.oW
#print axioms FnCompare.oW'
#print axioms FnCompare.oDeclW
#print axioms FnCompare.oDeclW'
#print axioms FnCompare.cRes
#print axioms FnCompare.wFun
#print axioms FnCompare.wArg
#print axioms FnCompare.wCall
#print axioms FnCompare.wOut
#print axioms FnCompare.rrFun
#print axioms FnCompare.rrArg
#print axioms FnCompare.rrCall
#print axioms FnCompare.rrOutD
#print axioms FnCompare.rrOutC

-- FnStore/Apply.lean
#print axioms FnStore.appOut
#print axioms FnStore.redOut

-- FnStore/Entry.lean
#print axioms FnStore.fnOK
#print axioms FnStore.isAll
#print axioms FnStore.FnEntry
#print axioms FnStore.FnEntry.weaken
#print axioms FnStore.entry
#print axioms FnStore.FnBody
#print axioms FnStore.bodyCast
#print axioms FnStore.FnEntry.at
#print axioms FnStore.fnBody

-- FnStore/Instances.lean
#print axioms FnStore.isBare
#print axioms FnStore.hoRefl
#print axioms FnStore.contRefl
#print axioms FnStore.hoOut
#print axioms FnStore.hoOutC
#print axioms FnStore.kfOut
#print axioms FnStore.kfOutC
#print axioms FnStore.gOut
#print axioms FnStore.badOut
#print axioms FnStore.h4
#print axioms FnStore.hoP4
#print axioms FnStore.hoOut4
#print axioms FnStore.γL
#print axioms FnStore.GL
#print axioms FnStore.ΔL
#print axioms FnStore.treeL
#print axioms FnStore.stL
#print axioms FnStore.dArgL
#print axioms FnStore.callL
#print axioms FnStore.outL

-- InitCompare/Checks.lean
#print axioms InitCompare.rOut
#print axioms InitCompare.rIn
#print axioms InitCompare.rfOut
#print axioms InitCompare.selTm
#print axioms InitCompare.selInit
#print axioms InitCompare.selLet
#print axioms InitCompare.selOut
#print axioms InitCompare.selAlt
#print axioms InitCompare.ctlCont
#print axioms InitCompare.ctlLet
#print axioms InitCompare.ctlOut

-- InitCompare/Record.lean
#print axioms InitCompare.compose
#print axioms InitCompare.recOf
#print axioms InitCompare.initAlloc

-- LetAlloc/Alloc.lean
#print axioms LetAlloc.weakCont
#print axioms LetAlloc.letAllocOut

-- LetAlloc/Boundary.lean
#print axioms LetAlloc.progI
#print axioms LetAlloc.progI4
#print axioms LetAlloc.bCont
#print axioms LetAlloc.badIn
#print axioms LetAlloc.bCont4
#print axioms LetAlloc.badOut
#print axioms LetAlloc.badAlt
#print axioms LetAlloc.outIn
#print axioms LetAlloc.outOut
#print axioms LetAlloc.zCont4

-- LetAlloc/Chain.lean
#print axioms LetAlloc.hfA
#print axioms LetAlloc.innerA
#print axioms LetAlloc.progA
#print axioms LetAlloc.aInit
#print axioms LetAlloc.aCont0
#print axioms LetAlloc.aInner
#print axioms LetAlloc.aIn
#print axioms LetAlloc.aRec
#print axioms LetAlloc.γA3
#print axioms LetAlloc.GA3
#print axioms LetAlloc.ΔA3
#print axioms LetAlloc.hA
#print axioms LetAlloc.fA
#print axioms LetAlloc.stA3
#print axioms LetAlloc.aCont
#print axioms LetAlloc.zc3
#print axioms LetAlloc.aOut
#print axioms LetAlloc.aPath
#print axioms LetAlloc.aOut2
#print axioms LetAlloc.aOut3

-- LetDecomp/Boundary.lean
#print axioms LetDecomp.innerI
#print axioms LetDecomp.sbOut2
#print axioms LetDecomp.sbAlt2
#print axioms LetDecomp.soOut2
#print axioms LetDecomp.soOut3
#print axioms LetDecomp.soAlt3

-- LetDecomp/Chain.lean
#print axioms LetDecomp.sOut1
#print axioms LetDecomp.sOut2
#print axioms LetDecomp.sOut3
#print axioms LetDecomp.sOut4

-- LetDecomp/Families.lean
#print axioms LetDecomp.Split.baseAt

-- LetDecomp/Policy.lean
#print axioms LetDecomp.Follow
#print axioms LetDecomp.Stopped
#print axioms LetDecomp.focus
#print axioms LetDecomp.conts
#print axioms LetDecomp.depth
#print axioms LetDecomp.plugTm
#print axioms LetFrames.Frames.conts

-- LetDecomp/Split.lean
#print axioms LetDecomp.Split
#print axioms LetDecomp.Split.plug
#print axioms LetDecomp.Split.stop
#print axioms LetDecomp.Split.frame
#print axioms LetDecomp.subFrames
#print axioms LetDecomp.Split.sub
#print axioms LetDecomp.Split.letAt
#print axioms LetDecomp.Split.subAt
#print axioms LetDecomp.split

-- LetFrames/Boundary.lean
#print axioms LetFrames.pFramesOut
#print axioms LetFrames.pFramesAlt
#print axioms LetFrames.progI2
#print axioms LetFrames.progI42
#print axioms LetFrames.wSel
#print axioms LetFrames.wSel4
#print axioms LetFrames.bFs
#print axioms LetFrames.bIn2
#print axioms LetFrames.bOut2
#print axioms LetFrames.bAlt2
#print axioms LetFrames.oFs
#print axioms LetFrames.oIn2
#print axioms LetFrames.oOut2
#print axioms LetFrames.oFs1
#print axioms LetFrames.oOut3
#print axioms LetFrames.oAlt3

-- LetFrames/Chain.lean
#print axioms LetFrames.wR2
#print axioms LetFrames.fs2
#print axioms LetFrames.progC
#print axioms LetFrames.cIn
#print axioms LetFrames.wR3
#print axioms LetFrames.fs3
#print axioms LetFrames.zT
#print axioms LetFrames.prog1
#print axioms LetFrames.prog2
#print axioms LetFrames.prog3
#print axioms LetFrames.cOut1
#print axioms LetFrames.cOut2
#print axioms LetFrames.fs1
#print axioms LetFrames.cOut3
#print axioms LetFrames.cOut4

-- LetFrames/Families.lean
#print axioms LetFrames.allocPlug

-- LetFrames/Frames.lean
#print axioms LetFrames.Frames
#print axioms LetFrames.Frames.tm
#print axioms LetFrames.Frames.plug
#print axioms LetFrames.Frames.depth
#print axioms LetFrames.Frames.ok
#print axioms LetFrames.Frames.tmRen
#print axioms LetFrames.weakFrames

-- LetInit/Boundary.lean
#print axioms LetInit.iLet
#print axioms LetInit.iLetWrapped
#print axioms LetInit.iLetOut
#print axioms LetInit.iPath
#print axioms LetInit.iLetOut2

-- LetInit/Chain.lean
#print axioms LetInit.nestLam
#print axioms LetInit.γN
#print axioms LetInit.GN
#print axioms LetInit.ΔN
#print axioms LetInit.nestBody
#print axioms LetInit.stN
#print axioms LetInit.nP
#print axioms LetInit.fN
#print axioms LetInit.nFun
#print axioms LetInit.nArg
#print axioms LetInit.nCall
#print axioms LetInit.zTm
#print axioms LetInit.letFF
#print axioms LetInit.letF
#print axioms LetInit.nOut
#print axioms LetInit.nInner
#print axioms LetInit.nCont
#print axioms LetInit.nPath
#print axioms LetInit.nOut2
#print axioms LetInit.nOut3
#print axioms LetInit.nestVal
#print axioms LetInit.zc2
#print axioms LetInit.ffLet
#print axioms LetInit.ffLetOut
#print axioms LetInit.pinCont
#print axioms LetInit.pinInner
#print axioms LetInit.pinLet
#print axioms LetInit.pinOut

-- LetInit/Outer.lean
#print axioms LetInit.letInitOut
#print axioms LetInit.letDeclOut
#print axioms LetInit.letPartsOut
#print axioms LetInit.letCmpOut
#print axioms LetInit.letPathInOut

-- ListIface/Bool.lean
#print axioms ListIface.empty_fits
#print axioms ListIface.ift_true_src
#print axioms ListIface.ift_false_src
#print axioms ListIface.bool_defs
#print axioms ListIface.bool_alloc
#print axioms ListIface.bool_src
#print axioms ListIface.bool_open
#print axioms ListIface.bool_true
#print axioms ListIface.bool_false
#print axioms ListIface.bool_upper
#print axioms ListIface.bool_app
#print axioms ListIface.loop_src
#print axioms ListIface.diverge_src

-- ListIface/Client.lean
#print axioms ListIface.mod_open
#print axioms ListIface.mod_cons
#print axioms ListIface.mod_nil
#print axioms ListIface.mod_nil_at
#print axioms ListIface.mod_upper
#print axioms ListIface.cons_app1
#print axioms ListIface.cons_app2
#print axioms ListIface.cons_app3
#print axioms ListIface.list_body
#print axioms ListIface.list_elem
#print axioms ListIface.list_head
#print axioms ListIface.list_tail
#print axioms ListIface.list_isEmpty
#print axioms ListIface.Elt
#print axioms ListIface.eltVal
#print axioms ListIface.TArgC
#print axioms ListIface.targVal
#print axioms ListIface.rest5
#print axioms ListIface.rest4
#print axioms ListIface.rest3
#print axioms ListIface.rest2
#print axioms ListIface.rest1
#print axioms ListIface.client
#print axioms ListIface.targ_eq
#print axioms ListIface.targ_param
#print axioms ListIface.H0
#print axioms ListIface.H1
#print axioms ListIface.H2
#print axioms ListIface.H3
#print axioms ListIface.H4
#print axioms ListIface.H5
#print axioms ListIface.targ_src
#print axioms ListIface.elt_src
#print axioms ListIface.c1_src
#print axioms ListIface.c2_src
#print axioms ListIface.xs_src
#print axioms ListIface.head_src
#print axioms ListIface.client_src
#print axioms ListIface.prog
#print axioms ListIface.prog_src

-- ListIface/Module.lean
#print axioms ListIface.and4_first
#print axioms ListIface.listOf_cov
#print axioms ListIface.listG_mu_sub
#print axioms ListIface.b0
#print axioms ListIface.G1
#print axioms ListIface.b4
#print axioms ListIface.l4
#print axioms ListIface.u4
#print axioms ListIface.hd4
#print axioms ListIface.tl4
#print axioms ListIface.E4
#print axioms ListIface.G4
#print axioms ListIface.CellC
#print axioms ListIface.NilC
#print axioms ListIface.nil_defs
#print axioms ListIface.cell_defs
#print axioms ListIface.G5
#print axioms ListIface.cell_alloc
#print axioms ListIface.cell_pub
#print axioms ListIface.cell_mu_route
#print axioms ListIface.cons_src
#print axioms ListIface.mod_defs
#print axioms ListIface.Gx
#print axioms ListIface.xn
#print axioms ListIface.mod_alloc
#print axioms ListIface.list_src
#print axioms ListIface.list_precise

-- ListIface/Run.lean
#print axioms ListIface.K1
#print axioms ListIface.K2
#print axioms ListIface.K3
#print axioms ListIface.K4
#print axioms ListIface.K5
#print axioms ListIface.K6
#print axioms ListIface.K7
#print axioms ListIface.b_4
#print axioms ListIface.l_4
#print axioms ListIface.u_4
#print axioms ListIface.b_5
#print axioms ListIface.l_5
#print axioms ListIface.u_5
#print axioms ListIface.e_5
#print axioms ListIface.b_6
#print axioms ListIface.l_6
#print axioms ListIface.u_6
#print axioms ListIface.e_6
#print axioms ListIface.b_7
#print axioms ListIface.l_7
#print axioms ListIface.u_7
#print axioms ListIface.e_7
#print axioms ListIface.xs_7
#print axioms ListIface.γ1
#print axioms ListIface.γ2
#print axioms ListIface.γ3
#print axioms ListIface.γ4
#print axioms ListIface.γ5
#print axioms ListIface.γ6
#print axioms ListIface.γ7
#print axioms ListIface.c0
#print axioms ListIface.c1
#print axioms ListIface.c2
#print axioms ListIface.c3
#print axioms ListIface.c4
#print axioms ListIface.c5
#print axioms ListIface.c6
#print axioms ListIface.c7
#print axioms ListIface.c8
#print axioms ListIface.c9
#print axioms ListIface.c10
#print axioms ListIface.c11
#print axioms ListIface.loopConf

-- ListIface/Syntax.lean
#print axioms ListIface.LA
#print axioms ListIface.LList
#print axioms ListIface.LBool
#print axioms ListIface.LT
#print axioms ListIface.lIsEmpty
#print axioms ListIface.lHead
#print axioms ListIface.lTail
#print axioms ListIface.lNil
#print axioms ListIface.lCons
#print axioms ListIface.lTrue
#print axioms ListIface.lFalse
#print axioms ListIface.lLoop
#print axioms ListIface.up
#print axioms ListIface.IFT
#print axioms ListIface.iftTrue
#print axioms ListIface.iftFalse
#print axioms ListIface.BoolImplC
#print axioms ListIface.boolDefs
#print axioms ListIface.boolVal
#print axioms ListIface.BoolC
#print axioms ListIface.BoolT
#print axioms ListIface.LoopC
#print axioms ListIface.loopVal
#print axioms ListIface.diverge
#print axioms ListIface.ListAt
#print axioms ListIface.ListC
#print axioms ListIface.ListG
#print axioms ListIface.Body
#print axioms ListIface.ListOf
#print axioms ListIface.TParam
#print axioms ListIface.Cons1T
#print axioms ListIface.Cons2T
#print axioms ListIface.ConsPub
#print axioms ListIface.ModAt
#print axioms ListIface.ModC
#print axioms ListIface.Module
#print axioms ListIface.ImplAt
#print axioms ListIface.ImplC
#print axioms ListIface.nilDefs
#print axioms ListIface.nilVal
#print axioms ListIface.cellDefs
#print axioms ListIface.cellVal
#print axioms ListIface.cons2
#print axioms ListIface.cons1
#print axioms ListIface.consVal
#print axioms ListIface.modDefs
#print axioms ListIface.listVal

-- LocSeals/Finite.lean
#print axioms LocSeals.Entry
#print axioms LocSeals.listTab
#print axioms LocSeals.sealCost
#print axioms LocSeals.idN
#print axioms LocSeals.unbounded

-- LocSeals/Witness.lean
#print axioms LocSeals.Witness.S1
#print axioms LocSeals.Witness.S2
#print axioms LocSeals.Witness.LA
#print axioms LocSeals.Witness.lm
#print axioms LocSeals.Witness.ln
#print axioms LocSeals.Witness.C1
#print axioms LocSeals.Witness.To
#print axioms LocSeals.Witness.Γ₀
#print axioms LocSeals.Witness.o
#print axioms LocSeals.Witness.on
#print axioms LocSeals.Witness.Con
#print axioms LocSeals.Witness.sealN
#print axioms LocSeals.Witness.E₀
#print axioms LocSeals.Witness.Ξ₀
#print axioms LocSeals.Witness.Po
#print axioms LocSeals.Witness.Pon
#print axioms LocSeals.Witness.Qn
#print axioms LocSeals.Witness.Pn
#print axioms LocSeals.Witness.bon
#print axioms LocSeals.Witness.In
#print axioms LocSeals.Witness.claimN
#print axioms LocSeals.Witness.Pproj
#print axioms LocSeals.Witness.Rn
#print axioms LocSeals.Witness.Pprec
#print axioms LocSeals.Witness.sealSelf
#print axioms LocSeals.Witness.Nself
#print axioms LocSeals.Witness.Ξself
#print axioms LocSeals.Witness.Qmu
#print axioms LocSeals.Witness.cSelf

-- NestedMachine/Candidate.lean
#print axioms NestedMachine.Candidate.lit₀
#print axioms NestedMachine.Candidate.onm
#print axioms NestedMachine.Candidate.Pm
#print axioms NestedMachine.Candidate.call₀
#print axioms NestedMachine.Candidate.prog₀
#print axioms NestedMachine.Candidate.Pm'
#print axioms NestedMachine.Candidate.Pn'
#print axioms NestedMachine.Candidate.tbody
#print axioms NestedMachine.Candidate.c0
#print axioms NestedMachine.Candidate.c1
#print axioms NestedMachine.Candidate.c2
#print axioms NestedMachine.Candidate.c3
#print axioms NestedMachine.Candidate.c4
#print axioms NestedMachine.Candidate.c5
#print axioms NestedMachine.Candidate.c6
#print axioms NestedMachine.Candidate.c7

-- NestedRel/Factory.lean
#print axioms NestedRel.Factory.S3
#print axioms NestedRel.Factory.S4
#print axioms NestedRel.Factory.nA
#print axioms NestedRel.Factory.Ru
#print axioms NestedRel.Factory.body
#print axioms NestedRel.Factory.makeVal
#print axioms NestedRel.Factory.make
#print axioms NestedRel.Factory.Res
#print axioms NestedRel.Factory.MakeTy
#print axioms NestedRel.Factory.make_src
#print axioms NestedRel.Factory.make_any
#print axioms NestedRel.Factory.make_top_src
#print axioms NestedRel.Factory.nestedBound
#print axioms NestedRel.Factory.anchorOf
#print axioms NestedRel.Factory.mk3
#print axioms NestedRel.Factory.o13
#print axioms NestedRel.Factory.o1n4
#print axioms NestedRel.Factory.o2n4
#print axioms NestedRel.Factory.client
#print axioms NestedRel.Factory.rest3
#print axioms NestedRel.Factory.rest2
#print axioms NestedRel.Factory.fac_prog
#print axioms NestedRel.Factory.Γ1
#print axioms NestedRel.Factory.Γ2
#print axioms NestedRel.Factory.Γ3
#print axioms NestedRel.Factory.Δ2
#print axioms NestedRel.Factory.Δ3
#print axioms NestedRel.Factory.O1A
#print axioms NestedRel.Factory.call_make
#print axioms NestedRel.Factory.arg_src
#print axioms NestedRel.Factory.fac_client
#print axioms NestedRel.Factory.fac_src
#print axioms NestedRel.Factory.O1A4
#print axioms NestedRel.Factory.γ1
#print axioms NestedRel.Factory.γ2
#print axioms NestedRel.Factory.γ3
#print axioms NestedRel.Factory.γ4
#print axioms NestedRel.Factory.c0
#print axioms NestedRel.Factory.c1
#print axioms NestedRel.Factory.c2
#print axioms NestedRel.Factory.c3
#print axioms NestedRel.Factory.c4
#print axioms NestedRel.Factory.c5
#print axioms NestedRel.Factory.c6
#print axioms NestedRel.Factory.c7

-- NestedRel/Nested.lean
#print axioms NestedRel.node_fits
#print axioms NestedRel.retype
#print axioms NestedRel.zn
#print axioms NestedRel.NTy
#print axioms NestedRel.innerVal
#print axioms NestedRel.ndefs
#print axioms NestedRel.wrapVal
#print axioms NestedRel.wrap
#print axioms NestedRel.wtree
#print axioms NestedRel.wtree_fits
#print axioms NestedRel.ndefs_typed
#print axioms NestedRel.ndefs_actual
#print axioms NestedRel.PubNBody
#print axioms NestedRel.PubN
#print axioms NestedRel.kAt
#print axioms NestedRel.alloc_n
#print axioms NestedRel.alloc_nk
#print axioms NestedRel.alloc_n_pub
#print axioms NestedRel.wrap_pub
#print axioms NestedRel.wrap_tree_src
#print axioms NestedRel.pubn_open
#print axioms NestedRel.pubn_body
#print axioms NestedRel.pubn_k
#print axioms NestedRel.pubn_lower
#print axioms NestedRel.client_n

-- NestedStore/Candidate.lean
#print axioms NestedStore.Candidate.innerA
#print axioms NestedStore.Candidate.Wn
#print axioms NestedStore.Candidate.outerA
#print axioms NestedStore.Candidate.v₀
#print axioms NestedStore.Candidate.sealW
#print axioms NestedStore.Candidate.Mn
#print axioms NestedStore.Candidate.M₀
#print axioms NestedStore.Candidate.σ₀
#print axioms NestedStore.Candidate.sealBadW
#print axioms NestedStore.Candidate.Mbad

-- NestedStore/Collect.lean
#print axioms NestedStore.entryOf
#print axioms NestedStore.entries
#print axioms NestedStore.flatTab
#print axioms NestedStore.MetaBacked
#print axioms NestedStore.MetasBacked
#print axioms NestedStore.SealBacked

-- NestedStore/Exact.lean
#print axioms SealStore.Examples.LA
#print axioms SealMachine.Traces.lm
#print axioms SealMachine.Traces.T1
#print axioms SealSource.Examples.zA
#print axioms NestedBoundary.S1
#print axioms NestedBoundary.ln
#print axioms NestedBoundary.C1
#print axioms NestedBoundary.cycDefs
#print axioms NestedBoundary.innerDefs
#print axioms NestedBoundary.To
#print axioms NestedBoundary.outerDefs
#print axioms NestedBoundary.outerLit
#print axioms NestedBoundary.o
#print axioms NestedBoundary.on
#print axioms NestedBoundary.onm
#print axioms NestedBoundary.nested_prog
#print axioms NestedBoundary.γ₀
#print axioms NestedBoundary.Γ₀

-- NestedStore/Meta.lean
#print axioms NestedStore.instSeal
#print axioms NestedStore.selPath
#print axioms NestedStore.Meta.flat
#print axioms NestedStore.Metas.flatWith
#print axioms NestedStore.OnlyRoot
#print axioms NestedStore.KeyCoh
#print axioms NestedStore.MetaOk
#print axioms NestedStore.MetasOk
#print axioms NestedStore.FlatOk
#print axioms NestedStore.SealTyped

-- NestedStore/Store.lean
#print axioms NestedStore.NStore
#print axioms NestedStore.NStore.plain
#print axioms NestedStore.NStore.seals
#print axioms NestedStore.EntryOk
#print axioms NestedStore.NStoreTy

-- NestedStore/Subst.lean
#print axioms NestedStore.LevelMap

-- NestedValues/NoClaim.lean
#print axioms SealSource.NoClaims

-- OpenedAlloc/Caller.lean
#print axioms OpenedAlloc.vO_gdefs
#print axioms OpenedAlloc.lam_G
#print axioms OpenedAlloc.call_G
#print axioms OpenedAlloc.P_G
#print axioms OpenedAlloc.red_G

-- OpenedAlloc/Old.lean
#print axioms OpenedAlloc.tyNP
#print axioms OpenedAlloc.subNP
#print axioms OpenedAlloc.defNP
#print axioms OpenedAlloc.defsNP
#print axioms OpenedAlloc.sinc
#print axioms OpenedAlloc.sincSub
#print axioms OpenedAlloc.sincDef
#print axioms OpenedAlloc.sincDefs

-- OpenedAlloc/Rules.lean
#print axioms OpenedAlloc.GTy
#print axioms OpenedAlloc.GDef
#print axioms OpenedAlloc.GDefs
#print axioms OpenedAlloc.GSub
#print axioms OpenedAlloc.ginc
#print axioms OpenedAlloc.gincSub
#print axioms OpenedAlloc.gincDef
#print axioms OpenedAlloc.gincDefs
#print axioms OpenedAlloc.gpincl
#print axioms OpenedAlloc.gpinclDefs

-- OpenedFragment/Clause.lean
#print axioms OpenedFragment.pdefTF
#print axioms OpenedFragment.plitTF

-- OpenedFragment/Elab.lean
#print axioms OpenedFragment.NAnnot

-- OpenedFragment/Source.lean
#print axioms OpenedFragment.tyTF
#print axioms OpenedFragment.subTF
#print axioms OpenedFragment.defTF
#print axioms OpenedFragment.defsTF

-- OpenedPilot/Counter.lean
#print axioms OpenedPilot.Tk
#print axioms OpenedPilot.Vs
#print axioms OpenedPilot.Vo
#print axioms OpenedPilot.dk
#print axioms OpenedPilot.dkO
#print axioms OpenedPilot.Msrc
#print axioms OpenedPilot.src_tree
#print axioms OpenedPilot.ctr_src
#print axioms OpenedPilot.ctr_pdef
#print axioms OpenedPilot.sealC
#print axioms OpenedPilot.McAt
#print axioms OpenedPilot.Mctr
#print axioms OpenedPilot.dsOA
#print axioms OpenedPilot.ctrD
#print axioms OpenedPilot.VoR
#print axioms OpenedPilot.MctrR
#print axioms OpenedPilot.ctrStored
#print axioms OpenedPilot.ctr_src_plain
#print axioms OpenedPilot.ctrD2

-- OpenedPilot/Instance.lean
#print axioms OpenedPilot.red_opened
#print axioms OpenedPilot.red_pdef
#print axioms OpenedPilot.red_plit
#print axioms OpenedPilot.DOo
#print axioms OpenedPilot.red_subst_case

-- OpenedPilot/Reskel.lean
#print axioms OpenedPilot.tmNoS
#print axioms OpenedPilot.valNoS
#print axioms OpenedPilot.defNoS
#print axioms OpenedPilot.defsNoS

-- OpenedPilot/Rule.lean
#print axioms OpenedPilot.PDef
#print axioms OpenedPilot.Clause
#print axioms OpenedPilot.ReskelBacked
#print axioms OpenedPilot.pilot_subst
#print axioms OpenedPilot.PLit

-- OpenedPilot/Sealed.lean
#print axioms OpenedPilot.MetaAgree

-- OpenedRec/Examples.lean
#print axioms OpenedRec.red_openedF
#print axioms OpenedRec.red_F
#print axioms OpenedRec.lk
#print axioms OpenedRec.o6
#print axioms OpenedRec.Twr
#print axioms OpenedRec.dwr
#print axioms OpenedRec.wrapped
#print axioms OpenedRec.zk
#print axioms OpenedRec.zkg
#print axioms OpenedRec.WI
#print axioms OpenedRec.dnI
#print axioms OpenedRec.wr_inner
#print axioms OpenedRec.wr_mid
#print axioms OpenedRec.wr_F
#print axioms OpenedRec.tyDepth
#print axioms OpenedRec.subDepth
#print axioms OpenedRec.defDepth
#print axioms OpenedRec.defsDepth

-- OpenedRec/Rules.lean
#print axioms OpenedRec.FTy
#print axioms OpenedRec.FDef
#print axioms OpenedRec.FDefs
#print axioms OpenedRec.FSub
#print axioms OpenedRec.pincl
#print axioms OpenedRec.pinclSub
#print axioms OpenedRec.pinclDef
#print axioms OpenedRec.pinclDefs
#print axioms OpenedRec.incl
#print axioms OpenedRec.inclSub
#print axioms OpenedRec.inclDef
#print axioms OpenedRec.inclDefs
#print axioms OpenedRec.inclPath
#print axioms OpenedRec.inclSub'

-- OpenedSubst/Instances.lean
#print axioms OpenedSubst.ftm_cast
#print axioms OpenedSubst.body_F
#print axioms OpenedSubst.arg_F
#print axioms OpenedSubst.red_subst_raw
#print axioms OpenedSubst.red_by_subst
#print axioms OpenedSubst.call_F
#print axioms OpenedSubst.WIq
#print axioms OpenedSubst.dnIq
#print axioms OpenedSubst.x5
#print axioms OpenedSubst.wrappedX
#print axioms OpenedSubst.wrX_inner
#print axioms OpenedSubst.wrX_mid
#print axioms OpenedSubst.wrX_F
#print axioms OpenedSubst.wr_by_subst
#print axioms OpenedSubst.o7
#print axioms OpenedSubst.wrappedO
#print axioms OpenedSubst.wrO_inner
#print axioms OpenedSubst.wrO_mid
#print axioms OpenedSubst.wrO_F
#print axioms OpenedSubst.wr_by_subst_claim
#print axioms OpenedSubst.tyClaims
#print axioms OpenedSubst.subClaims
#print axioms OpenedSubst.defClaims
#print axioms OpenedSubst.defsClaims

-- OpenedSubst/Paths.lean
#print axioms OpenedSubst.toS
#print axioms OpenedSubst.toSsub
#print axioms OpenedSubst.toSpath
#print axioms OpenedSubst.fretype
#print axioms OpenedSubst.frepath
#print axioms OpenedSubst.fdef_repath
#print axioms OpenedSubst.fdefs_repath
#print axioms OpenedSubst.fdefs_cast
#print axioms OpenedSubst.FCtxSub
#print axioms OpenedSubst.FCtxSub.toS
#print axioms OpenedSubst.FCtxSub.ofS
#print axioms OpenedSubst.FCtxSub.cons
#print axioms OpenedSubst.FCtxSub.consSelf
#print axioms OpenedSubst.FCtxSub.toN
#print axioms OpenedSubst.FCtxSub.one_cons
#print axioms OpenedSubst.FCtxSub.one_self

-- OpenedSubst/Subst.lean
#print axioms OpenedSubst.sb_fty
#print axioms OpenedSubst.sb_fsub
#print axioms OpenedSubst.sb_fdef
#print axioms OpenedSubst.sb_fdefs
#print axioms OpenedSubst.fsubst_tm
#print axioms OpenedSubst.fsubst_sub
#print axioms OpenedSubst.fsubst_def
#print axioms OpenedSubst.fsubst_defs
#print axioms OpenedSubst.fsubst_tm_claims
#print axioms OpenedSubst.fsubst_defs_claims
#print axioms OpenedSubst.fsubst_self_tm
#print axioms OpenedSubst.fsubst_self_sub
#print axioms OpenedSubst.fsubst_self_def
#print axioms OpenedSubst.fsubst_self_defs
#print axioms OpenedSubst.fopen_defs
#print axioms OpenedSubst.fdef_open_of_self

-- OuterStore/Canon.lean
#print axioms OuterStore.noMu
#print axioms OuterStore.noMuDec
#print axioms OuterStore.Bridge
#print axioms OuterStore.spineTy
#print axioms OuterStore.spineSub
#print axioms OuterStore.spineApp
#print axioms OuterStore.CanonAt
#print axioms OuterStore.CanonicalForms

-- OuterStore/Defs.lean
#print axioms OuterStore.gweakenUnder
#print axioms OuterStore.DefOK
#print axioms OuterStore.DefsOK
#print axioms OuterStore.fisIntro
#print axioms OuterStore.gisIntro
#print axioms OuterStore.fplainDef
#print axioms OuterStore.fplainDefs
#print axioms OuterStore.gplainDef
#print axioms OuterStore.gplainDefs
#print axioms OuterStore.GStoreTy.plain
#print axioms OuterStore.StoreOK

-- OuterStore/Instances.lean
#print axioms OuterStore.store1
#print axioms OuterStore.bodyH
#print axioms OuterStore.store2
#print axioms OuterStore.lvO
#print axioms OuterStore.lvH
#print axioms OuterStore.mA
#print axioms OuterStore.lid
#print axioms OuterStore.lal
#print axioms OuterStore.TAb
#print axioms OuterStore.vA
#print axioms OuterStore.TopFun
#print axioms OuterStore.TMb
#print axioms OuterStore.idLam
#print axioms OuterStore.vM
#print axioms OuterStore.TWb
#print axioms OuterStore.vW
#print axioms OuterStore.γ3
#print axioms OuterStore.G3
#print axioms OuterStore.Δ3
#print axioms OuterStore.store3
#print axioms OuterStore.pa
#print axioms OuterStore.pm
#print axioms OuterStore.pw
#print axioms OuterStore.m_rcd
#print axioms OuterStore.a_arg
#print axioms OuterStore.funSub
#print axioms OuterStore.fieldCall
#print axioms OuterStore.TWb3
#print axioms OuterStore.w_al
#print axioms OuterStore.aliasCall
#print axioms OuterStore.oB
#print axioms OuterStore.γk
#print axioms OuterStore.Gk
#print axioms OuterStore.storek
#print axioms OuterStore.top_oB
#print axioms OuterStore.claimCall
#print axioms OuterStore.TFb
#print axioms OuterStore.vF
#print axioms OuterStore.γd
#print axioms OuterStore.Gd
#print axioms OuterStore.Δd
#print axioms OuterStore.stored
#print axioms OuterStore.da
#print axioms OuterStore.df
#print axioms OuterStore.a_F
#print axioms OuterStore.a_top
#print axioms OuterStore.detourCall
#print axioms OuterStore.directCall
#print axioms OuterStore.TBotb
#print axioms OuterStore.γb
#print axioms OuterStore.Gb
#print axioms OuterStore.storeb
#print axioms OuterStore.bA_bot

-- OuterStore/Lookup.lean
#print axioms OuterStore.LEq
#print axioms OuterStore.tySize
#print axioms OuterStore.decSize
#print axioms OuterStore.FunCl
#print axioms OuterStore.Sem

-- OuterStore/Store.lean
#print axioms OuterStore.GStoreTy
#print axioms OuterStore.GStoreTy.newPlain
#print axioms OuterStore.ValInv
#print axioms OuterStore.ValInv.sub
#print axioms OuterStore.valInv
#print axioms OuterStore.GStoreTy.allocLam
#print axioms OuterStore.GStoreTy.allocNew
#print axioms OuterStore.GStoreTy.allocTree
#print axioms OuterStore.LetVal
#print axioms OuterStore.LetInv
#print axioms OuterStore.LetInv.sub
#print axioms OuterStore.letOrd
#print axioms OuterStore.letInv
#print axioms OuterStore.letVal

-- OuterStore/Structure.lean
#print axioms OuterStore.wkS
#print axioms OuterStore.idS
#print axioms OuterStore.gsubCast
#print axioms OuterStore.gdefsCast
#print axioms OuterStore.gctx_wk
#print axioms OuterStore.gctx_wkSelf
#print axioms OuterStore.gweaken
#print axioms OuterStore.gweakenSub
#print axioms OuterStore.gweakenDefs
#print axioms OuterStore.gweakenSelf
#print axioms OuterStore.gweakenSubSelf
#print axioms OuterStore.gctx_narrow
#print axioms OuterStore.gnarrowCore
#print axioms OuterStore.gnarrowSubCore
#print axioms OuterStore.gnarrow
#print axioms OuterStore.gnarrowSub
#print axioms OuterStore.gctx_selfVar
#print axioms OuterStore.gselfVar
#print axioms OuterStore.gselfVarDefs

-- PathDecomp/Checks.lean
#print axioms PathDecomp.kApp
#print axioms PathDecomp.zB
#print axioms PathDecomp.kTm
#print axioms PathDecomp.kInit
#print axioms PathDecomp.kBody
#print axioms PathDecomp.kFs
#print axioms PathDecomp.kCont
#print axioms PathDecomp.kOut
#print axioms PathDecomp.kBody'
#print axioms PathDecomp.kIn
#print axioms PathDecomp.kReady
#print axioms PathDecomp.rdyKB
#print axioms PathDecomp.rdyK

-- PathDecomp/Output.lean
#print axioms LetDecomp.Split.retype
#print axioms SubCall.Wraps.retype
#print axioms SubCall.Wraps.append
#print axioms LetDecomp.Split.subs
#print axioms PathDecomp.pathSplit
#print axioms PathDecomp.readyPathLet
#print axioms PathDecomp.nextPathFollow
#print axioms PathDecomp.nextPathLet
#print axioms PathDecomp.nextPathPath
#print axioms PathDecomp.nextPathFn

-- PathDecomp/Subst.lean
#print axioms PathDecomp.sbCont
#print axioms PathDecomp.sbWraps
#print axioms PathDecomp.sbFrames
#print axioms LetDecomp.Split.sb

-- PathLet/Bind.lean
#print axioms PathLet.letPathOut
#print axioms PathLet.letPathWrapOut

-- PathLet/Boundary.lean
#print axioms PathLet.imgCont
#print axioms PathLet.imgLet
#print axioms PathLet.imgOut
#print axioms PathLet.imgLetGood
#print axioms PathLet.imgGoodOut
#print axioms PathLet.zCont
#print axioms PathLet.zLet
#print axioms PathLet.zWrapped
#print axioms PathLet.zBaseOut
#print axioms PathLet.zOut
#print axioms PathLet.lamCont
#print axioms PathLet.lamLet
#print axioms PathLet.lamWrapped
#print axioms PathLet.lamOut

-- PathLet/Chain.lean
#print axioms PathLet.binderLam
#print axioms PathLet.γB
#print axioms PathLet.GB
#print axioms PathLet.ΔB
#print axioms PathLet.binderBody
#print axioms PathLet.stB
#print axioms PathLet.bP
#print axioms PathLet.fB
#print axioms PathLet.bFun
#print axioms PathLet.bArg
#print axioms PathLet.bCall
#print axioms PathLet.zfTm
#print axioms PathLet.letB
#print axioms PathLet.bOut
#print axioms PathLet.bInit
#print axioms PathLet.bCont
#print axioms PathLet.bOut2
#print axioms PathLet.bOut3
#print axioms PathLet.binderVal

-- PreciseSel/Canon.lean
#print axioms PreciseSel.noMuSel
#print axioms PreciseSel.noMuSelDec
#print axioms PreciseSel.replOK
#print axioms PreciseSel.replDecOK
#print axioms PreciseSel.isAndProj
#print axioms PreciseSel.gisClaim
#print axioms PreciseSel.precTy
#print axioms PreciseSel.selTy
#print axioms PreciseSel.selSub
#print axioms PreciseSel.selApp
#print axioms PreciseSel.StoreFacts

-- PreciseSel/Claims.lean
#print axioms PreciseSel.Ext
#print axioms PreciseSel.ClaimOK
#print axioms PreciseSel.jIsClaim
#print axioms PreciseSel.jOK
#print axioms PreciseSel.ClaimsOK
#print axioms PreciseSel.rootTree
#print axioms PreciseSel.treeJ
#print axioms OuterStore.GStoreTy.rootTrees
#print axioms OuterStore.GStoreTy.jtrees

-- PreciseSel/Controls.lean
#print axioms PreciseSel.detourFun
#print axioms PreciseSel.store1Plain
#print axioms PreciseSel.mA4
#print axioms PreciseSel.mB4
#print axioms PreciseSel.TA4
#print axioms PreciseSel.dA4
#print axioms PreciseSel.IA4
#print axioms PreciseSel.TB4
#print axioms PreciseSel.dB4
#print axioms PreciseSel.IB4
#print axioms PreciseSel.γ4a
#print axioms PreciseSel.G4a
#print axioms PreciseSel.Δ4a
#print axioms PreciseSel.treeA4
#print axioms PreciseSel.store4a
#print axioms PreciseSel.loB4
#print axioms PreciseSel.treeB4
#print axioms PreciseSel.γ4b
#print axioms PreciseSel.G4b
#print axioms PreciseSel.Δ4b
#print axioms PreciseSel.store4b
#print axioms PreciseSel.γ4
#print axioms PreciseSel.G4
#print axioms PreciseSel.Δ4
#print axioms PreciseSel.store4
#print axioms PreciseSel.a4
#print axioms PreciseSel.b4
#print axioms PreciseSel.f4
#print axioms PreciseSel.b4_decl
#print axioms PreciseSel.chainFun
#print axioms PreciseSel.chainCall

-- PreciseSel/Meaning.lean
#print axioms PreciseSel.MemDef
#print axioms PreciseSel.Mn
#print axioms PreciseSel.PrecAt
#print axioms PreciseSel.Covers
#print axioms PreciseSel.Part
#print axioms PreciseSel.PInv

-- PublicClaim/Control.lean
#print axioms PublicClaim.Control.LB
#print axioms PublicClaim.Control.lk
#print axioms PublicClaim.Control.on1
#print axioms PublicClaim.Control.on2
#print axioms PublicClaim.Control.on3
#print axioms PublicClaim.Control.Dof
#print axioms PublicClaim.Control.Dz
#print axioms PublicClaim.Control.bDefs
#print axioms PublicClaim.Control.blit
#print axioms PublicClaim.Control.client
#print axioms PublicClaim.Control.down
#print axioms PublicClaim.Control.MB
#print axioms PublicClaim.Control.MBrel
#print axioms PublicClaim.Control.b_defs
#print axioms PublicClaim.Control.blit_src
#print axioms PublicClaim.Control.bk_src
#print axioms PublicClaim.Control.bB_src
#print axioms PublicClaim.Control.client_src
#print axioms PublicClaim.Control.down_src
#print axioms PublicClaim.Control.on_pub2
#print axioms PublicClaim.Control.fact_pub
#print axioms PublicClaim.Control.tree_with_claim
#print axioms PublicClaim.Control.down_tree_src
#print axioms PublicClaim.Control.tree_rel
#print axioms PublicClaim.Control.ρ₀
#print axioms PublicClaim.Control.ret_down
#print axioms PublicClaim.Control.direct_down
#print axioms PublicClaim.Control.ret_down_src
#print axioms PublicClaim.Control.direct_down_src

-- PublicClaim/Cyclic.lean
#print axioms PublicClaim.Cyclic.Eof
#print axioms PublicClaim.Cyclic.Ez
#print axioms PublicClaim.Cyclic.VB
#print axioms PublicClaim.Cyclic.eDefs
#print axioms PublicClaim.Cyclic.elit
#print axioms PublicClaim.Cyclic.cdown
#print axioms PublicClaim.Cyclic.ME
#print axioms PublicClaim.Cyclic.MErel
#print axioms PublicClaim.Cyclic.PubE
#print axioms PublicClaim.Cyclic.e_defs
#print axioms PublicClaim.Cyclic.ek_src
#print axioms PublicClaim.Cyclic.treeE_with_claim
#print axioms PublicClaim.Cyclic.cdown_tree_src
#print axioms PublicClaim.Cyclic.treeE_rel
#print axioms PublicClaim.Cyclic.client_rel
#print axioms PublicClaim.Cyclic.cdown_rel_src
#print axioms PublicClaim.Cyclic.elit_pub
#print axioms PublicClaim.Cyclic.client_pubE
#print axioms PublicClaim.Cyclic.ret_cdown
#print axioms PublicClaim.Cyclic.direct_cdown
#print axioms PublicClaim.Cyclic.ret_cdown_src
#print axioms PublicClaim.Cyclic.ret_cdown_pub_src
#print axioms PublicClaim.Cyclic.direct_cdown_src

-- PublicClaim/Mode.lean
#print axioms PublicClaim.Agree
#print axioms PublicClaim.jpathCtx
#print axioms PublicClaim.jsubCtx
#print axioms PublicClaim.treeCtx
#print axioms PublicClaim.kidsCtx

-- PublicClaim/Model.lean
#print axioms PublicClaim.tySize
#print axioms PublicClaim.decSize
#print axioms PublicClaim.Asg
#print axioms PublicClaim.Interp
#print axioms PublicClaim.Valid

-- PublicClaim/Run.lean
#print axioms PublicClaim.Run.S3
#print axioms PublicClaim.Run.γ1
#print axioms PublicClaim.Run.γ2
#print axioms PublicClaim.Run.γ3
#print axioms PublicClaim.Run.c0
#print axioms PublicClaim.Run.c1
#print axioms PublicClaim.Run.c2
#print axioms PublicClaim.Run.c3
#print axioms PublicClaim.Run.c4
#print axioms PublicClaim.Run.c5

-- ReachElab/Annot.lean
#print axioms ReachElab.dOA
#print axioms ReachElab.sealO
#print axioms ReachElab.MO
#print axioms ReachElab.memO
#print axioms ReachElab.Pz
#print axioms ReachElab.dnAt
#print axioms ReachElab.dsRAt
#print axioms ReachElab.litAt
#print axioms ReachElab.dOpen
#print axioms ReachElab.hP
#print axioms ReachElab.oP
#print axioms ReachElab.Qo
#print axioms ReachElab.callA
#print axioms ReachElab.Ξh
#print axioms ReachElab.bodyA
#print axioms ReachElab.rest1
#print axioms ReachElab.aP

-- ReachElab/Run.lean
#print axioms ReachElab.σ1
#print axioms ReachElab.σ2
#print axioms ReachElab.Qc
#print axioms ReachElab.Ph'
#print axioms ReachElab.callA'
#print axioms ReachElab.bodyW
#print axioms ReachElab.Eo
#print axioms ReachElab.redA
#print axioms ReachElab.c0
#print axioms ReachElab.c1
#print axioms ReachElab.c2
#print axioms ReachElab.c3
#print axioms ReachElab.c4
#print axioms ReachElab.c5
#print axioms ReachElab.c6
#print axioms ReachElab.c7
#print axioms ReachElab.ρ02

-- ReachSubst/Closed.lean
#print axioms ReachSubst.OBody
#print axioms ReachSubst.OTy
#print axioms ReachSubst.dO
#print axioms ReachSubst.vO
#print axioms ReachSubst.IO
#print axioms ReachSubst.Gs
#print axioms ReachSubst.Δs
#print axioms ReachSubst.vO_defs
#print axioms ReachSubst.vO_tree
#print axioms ReachSubst.o_TB
#print axioms ReachSubst.erevX
#print axioms ReachSubst.Th
#print axioms ReachSubst.lamV
#print axioms ReachSubst.callTm
#print axioms ReachSubst.P
#print axioms ReachSubst.Gh
#print axioms ReachSubst.Δh
#print axioms ReachSubst.o5
#print axioms ReachSubst.reduct
#print axioms ReachSubst.lam_typed
#print axioms ReachSubst.arg_typed
#print axioms ReachSubst.call_typed
#print axioms ReachSubst.P_typed

-- ReachSubst/Control.lean
#print axioms ReachSubst.vO_public
#print axioms ReachSubst.Q
#print axioms ReachSubst.Q_typed
#print axioms ReachSubst.Gp
#print axioms ReachSubst.Δp
#print axioms ReachSubst.call_typed_pub
#print axioms ReachSubst.P_typed_pub
#print axioms ReachSubst.reduct_typed_pub

-- ReachSubst/Reached.lean
#print axioms ReachSubst.ρs
#print axioms ReachSubst.σs
#print axioms ReachSubst.ρh
#print axioms ReachSubst.σh

-- ReachSubst/Trace.lean
#print axioms ReachSubst.γ1
#print axioms ReachSubst.γ2

-- RelBounds/Counter.lean
#print axioms RelBounds.Counter.T0
#print axioms RelBounds.Counter.ds0
#print axioms RelBounds.Counter.lit0
#print axioms RelBounds.Counter.qA
#print axioms RelBounds.Counter.M0L
#print axioms RelBounds.Counter.M0
#print axioms RelBounds.Counter.cex_fits
#print axioms RelBounds.Counter.ρq
#print axioms RelBounds.Counter.lit0_src
#print axioms RelBounds.Counter.cex_top_fits
#print axioms RelBounds.Counter.Pub0
#print axioms RelBounds.Counter.cex_pub

-- RelBounds/Family.lean
#print axioms RelBounds.Shape
#print axioms RelBounds.Shape.ty
#print axioms RelBounds.zB
#print axioms RelBounds.kTy
#print axioms RelBounds.Vof
#print axioms RelBounds.Eof
#print axioms RelBounds.defsOf
#print axioms RelBounds.litOf
#print axioms RelBounds.treeOf
#print axioms RelBounds.lower_fits
#print axioms RelBounds.tree_fits
#print axioms RelBounds.defs_typed
#print axioms RelBounds.lit_tree_src
#print axioms RelBounds.PubBody
#print axioms RelBounds.PubL
#print axioms RelBounds.alloc_k
#print axioms RelBounds.alloc_pub
#print axioms RelBounds.lit_pub
#print axioms RelBounds.pub_open
#print axioms RelBounds.pub_k
#print axioms RelBounds.pub_lower
#print axioms RelBounds.client_pub

-- RelBounds/Instances.lean
#print axioms RelBounds.pub_n
#print axioms RelBounds.pub_low
#print axioms RelBounds.fCyc
#print axioms RelBounds.Ron
#print axioms RelBounds.cyc_tree_fits
#print axioms RelBounds.cyc_pub
#print axioms RelBounds.cyc_client

-- RelBounds/Narrow.lean
#print axioms RelBounds.Narrow.oneClaim
#print axioms RelBounds.Narrow.narrow_fits
#print axioms RelBounds.Narrow.ρ₂

-- RelBounds/Two.lean
#print axioms RelBounds.Two.S3
#print axioms RelBounds.Two.S4
#print axioms RelBounds.Two.g2
#print axioms RelBounds.Two.o1n
#print axioms RelBounds.Two.o2n
#print axioms RelBounds.Two.R2
#print axioms RelBounds.Two.lit2
#print axioms RelBounds.Two.o1n4
#print axioms RelBounds.Two.client2
#print axioms RelBounds.Two.rest3
#print axioms RelBounds.Two.rest2
#print axioms RelBounds.Two.two_prog
#print axioms RelBounds.Two.Γ1
#print axioms RelBounds.Two.Γ2
#print axioms RelBounds.Two.Γ3
#print axioms RelBounds.Two.Δ3
#print axioms RelBounds.Two.call2_src
#print axioms RelBounds.Two.two_low
#print axioms RelBounds.Two.two_lit_pub
#print axioms RelBounds.Two.two_client
#print axioms RelBounds.Two.two_src
#print axioms RelBounds.Two.γ1
#print axioms RelBounds.Two.γ2
#print axioms RelBounds.Two.γ3
#print axioms RelBounds.Two.γ4
#print axioms RelBounds.Two.c0
#print axioms RelBounds.Two.c1
#print axioms RelBounds.Two.c2
#print axioms RelBounds.Two.c3
#print axioms RelBounds.Two.c4
#print axioms RelBounds.Two.c5
#print axioms RelBounds.Two.c6
#print axioms RelBounds.Two.c7

-- ResultCore/Candidate.lean
#print axioms ResultCore.Candidate.Cp
#print axioms ResultCore.Candidate.Tp
#print axioms ResultCore.Candidate.Public
#print axioms ResultCore.Candidate.sealG
#print axioms ResultCore.Candidate.MG
#print axioms ResultCore.Candidate.xn
#print axioms ResultCore.Candidate.Pxn
#print axioms ResultCore.Candidate.Q₀
#print axioms ResultCore.Candidate.memG
#print axioms ResultCore.Candidate.candS
#print axioms ResultCore.Candidate.RnE
#print axioms ResultCore.Candidate.RAE
#print axioms ResultCore.Candidate.PargE
#print axioms ResultCore.Candidate.PmE
#print axioms ResultCore.Candidate.client
#print axioms ResultCore.Candidate.Tg
#print axioms ResultCore.Candidate.Γp
#print axioms ResultCore.Candidate.Pg
#print axioms ResultCore.Candidate.Qg
#print axioms ResultCore.Candidate.rest
#print axioms ResultCore.Candidate.ret_a
#print axioms ResultCore.Candidate.σg
#print axioms ResultCore.Candidate.σ2
#print axioms ResultCore.Candidate.Pg'
#print axioms ResultCore.Candidate.Qg'
#print axioms ResultCore.Candidate.tbody
#print axioms ResultCore.Candidate.c0
#print axioms ResultCore.Candidate.c1
#print axioms ResultCore.Candidate.c2
#print axioms ResultCore.Candidate.c3
#print axioms ResultCore.Candidate.c4
#print axioms ResultCore.Candidate.c5
#print axioms ResultCore.Candidate.c6
#print axioms ResultCore.Candidate.c7
#print axioms ResultCore.Candidate.c8
#print axioms ResultCore.Candidate.c9
#print axioms ResultCore.Candidate.c10
#print axioms ResultCore.Candidate.c11
#print axioms ResultCore.Candidate.c12
#print axioms ResultCore.Candidate.Wn2
#print axioms ResultCore.Candidate.γc
#print axioms ResultCore.Candidate.SafeAt

-- ResultCore/OlderTarget.lean
#print axioms ResultInterface.Source.S0
#print axioms ResultInterface.Source.S1
#print axioms ResultInterface.Source.S2
#print axioms ResultInterface.Source.S3
#print axioms ResultInterface.Source.innerDefs
#print axioms ResultInterface.Source.outerDefs
#print axioms ResultInterface.Source.cand
#print axioms ResultInterface.Source.on
#print axioms ResultInterface.Source.onm
#print axioms ResultInterface.Source.p0
#print axioms ResultInterface.Source.pm
#print axioms ResultInterface.Source.g2
#print axioms ResultInterface.Source.older_prog
#print axioms ResultInterface.Source.older_nested_prog
#print axioms ResultInterface.Source.g3
#print axioms ResultInterface.Source.alias_prog

-- ResultCore/Target.lean
#print axioms NestedValues.Interface.S0
#print axioms NestedValues.Interface.S1
#print axioms NestedValues.Interface.S2
#print axioms NestedValues.Interface.o
#print axioms NestedValues.Interface.on
#print axioms NestedValues.Interface.onm
#print axioms NestedValues.Interface.candVal
#print axioms NestedValues.Interface.cand
#print axioms NestedValues.Interface.g1
#print axioms NestedValues.Interface.ret_prog

-- ResultSource/Candidate.lean
#print axioms ResultSource.Candidate.cand
#print axioms ResultSource.Candidate.cand_pub
#print axioms ResultSource.Candidate.Tg
#print axioms ResultSource.Candidate.fun_src
#print axioms ResultSource.Candidate.call_src
#print axioms ResultSource.Candidate.Γc
#print axioms ResultSource.Candidate.Δc
#print axioms ResultSource.Candidate.caller_src
#print axioms ResultSource.Candidate.ret_src

-- ResultSource/Pilot.lean
#print axioms ResultInterface.Source.declA
#print axioms ResultInterface.Source.Mc
#print axioms ResultInterface.Source.single
#print axioms ResultInterface.Source.cand_defs
#print axioms ResultInterface.Source.cand_tree
#print axioms ResultInterface.Source.yn_src
#print axioms ResultInterface.Source.pubn_var
#print axioms ResultInterface.Source.pub_var
#print axioms ResultInterface.Source.cand_cert
#print axioms ResultInterface.Source.on_pub
#print axioms ResultInterface.Source.client_pub
#print axioms ResultInterface.Source.client_nested
#print axioms ResultInterface.Source.g1
#print axioms ResultInterface.Source.hoisted_prog
#print axioms ResultInterface.Source.hoisted_fun
#print axioms ResultInterface.Source.gg_pub
#print axioms ResultInterface.Source.hoisted_src
#print axioms ResultInterface.Source.Γy
#print axioms ResultInterface.Source.Δy
#print axioms ResultInterface.Source.older_fun
#print axioms ResultInterface.Source.gg_older
#print axioms ResultInterface.Source.older_src
#print axioms ResultInterface.Source.nested_fun
#print axioms ResultInterface.Source.gg_nested
#print axioms ResultInterface.Source.older_nested_src
#print axioms ResultInterface.Source.alias_init
#print axioms ResultInterface.Source.alias_fun
#print axioms ResultInterface.Source.gg_alias
#print axioms ResultInterface.Source.alias_src

-- ReturnedDecomp/Checks.lean
#print axioms ReturnedDecomp.rdyA
#print axioms ReturnedDecomp.rdy2'
#print axioms ReturnedDecomp.next1
#print axioms ReturnedDecomp.rdy3'
#print axioms ReturnedDecomp.next2
#print axioms ReturnedDecomp.rdy4'
#print axioms ReturnedDecomp.next3
#print axioms ReturnedDecomp.rdy5'
#print axioms ReturnedDecomp.next4
#print axioms ReturnedDecomp.rFs
#print axioms ReturnedDecomp.rIn
#print axioms ReturnedDecomp.rdyR

-- ReturnedDecomp/Compose.lean
#print axioms LetFrames.Frames.append
#print axioms LetFrames.Frames.cons
#print axioms ReturnedDecomp.View
#print axioms ReturnedDecomp.View.snoc
#print axioms LetFrames.Frames.view
#print axioms ReturnedDecomp.View.frames

-- ReturnedDecomp/Next.lean
#print axioms ReturnedDecomp.Next
#print axioms ReturnedDecomp.readyTy
#print axioms ReturnedDecomp.readyAgreeId
#print axioms ReturnedDecomp.readyAgreeSucc
#print axioms ReturnedDecomp.nextDecl
#print axioms ReturnedDecomp.nextCmp
#print axioms ReturnedDecomp.nextLetPath
#print axioms ReturnedDecomp.nextLetFn
#print axioms ReturnedDecomp.partsAt
#print axioms ReturnedDecomp.readyLetPath
#print axioms ReturnedDecomp.readyLetFn
#print axioms ReturnedDecomp.readyConsPath
#print axioms ReturnedDecomp.readyConsFn
#print axioms ReturnedDecomp.readyNilPath
#print axioms ReturnedDecomp.readyNilFn
#print axioms ReturnedDecomp.pathCond
#print axioms ReturnedDecomp.fnCond
#print axioms ReturnedDecomp.readyPathView
#print axioms ReturnedDecomp.readyFnView
#print axioms ReturnedDecomp.tripleMove
#print axioms ConditionalStep.Ready.move
#print axioms ReturnedDecomp.readyUnder
#print axioms ReturnedDecomp.readyOf

-- ReturnedDecomp/Plugged.lean
#print axioms LetDecomp.Split.wrap
#print axioms LetDecomp.Split.under
#print axioms ReturnedDecomp.termSplit
#print axioms ReturnedDecomp.plugSplit

-- RuleAudit/Erasure.lean
#print axioms RuleAudit.GTy
#print axioms RuleAudit.GDec
#print axioms RuleAudit.GTy.erase
#print axioms RuleAudit.GDec.erase
#print axioms RuleAudit.GTy.rename
#print axioms RuleAudit.GDec.rename
#print axioms RuleAudit.GTy.subst
#print axioms RuleAudit.GDec.subst
#print axioms RuleAudit.GTy.weaken
#print axioms RuleAudit.GTy.substPath
#print axioms RuleAudit.GTy.laterN
#print axioms RuleAudit.GDec.typL
#print axioms RuleAudit.embed
#print axioms RuleAudit.embedDec
#print axioms RuleAudit.Strip
#print axioms RuleAudit.GCtx
#print axioms RuleAudit.GCtx.erase
#print axioms RuleAudit.CtxStrip
#print axioms RuleAudit.all_intro_strip

-- RuleAudit/Limits.lean
#print axioms RuleAudit.Head
#print axioms RuleAudit.K0
#print axioms RuleAudit.W
#print axioms RuleAudit.I1
#print axioms RuleAudit.I1D
#print axioms RuleAudit.I0
#print axioms RuleAudit.lA
#print axioms RuleAudit.lf
#print axioms RuleAudit.T1
#print axioms RuleAudit.T2
#print axioms RuleAudit.selfread_premise
#print axioms RuleAudit.selfread_at_path

-- RuleAudit/Packaging.lean
#print axioms RuleAudit.mu_elim_path
#print axioms RuleAudit.mu_intro_path
#print axioms RuleAudit.mu_sub_at_path
#print axioms RuleAudit.alloc_open
#print axioms RuleAudit.pack_any
#print axioms RuleAudit.pack_path
#print axioms RuleAudit.pack_sub
#print axioms RuleAudit.bool_body_sub
#print axioms RuleAudit.bool_via_sub
#print axioms RuleAudit.mod_alloc_body
#print axioms RuleAudit.list_via_path
#print axioms RuleAudit.nil_body_at_path
#print axioms RuleAudit.cell_via_any
#print axioms RuleAudit.targ_at_path

-- SealPaths/Alloc.lean
#print axioms SealPaths.consTab
#print axioms SealPaths.SealedR
#print axioms SealPaths.atRoot

-- SealPaths/Rank.lean
#print axioms SealPaths.evBelow
#print axioms SealPaths.coBelow
#print axioms SealPaths.SelfOnly
#print axioms SealPaths.Ranked

-- SealSource/Coverage.lean
#print axioms SealSource.PAnnot

-- SealSource/Elab.lean
#print axioms SealSource.Matches
#print axioms SealSource.decl
#print axioms SealSource.shape
#print axioms SealSource.shapes
#print axioms SealSource.BAnnot

-- SealSource/Plain.lean
#print axioms SealSource.evPlain
#print axioms SealSource.coPlain
#print axioms SealSource.tmPlain
#print axioms SealSource.valPlain
#print axioms SealSource.defPlain
#print axioms SealSource.defsPlain

-- SealSource/Rules.lean
#print axioms SealSource.SCl
#print axioms SealSource.SCl.empty
#print axioms SealSource.unweaken
#print axioms SealSource.SCl.cons
#print axioms SealSource.SCl.lift
#print axioms SealSource.level
#print axioms SealSource.SDecl
#print axioms SealSource.STree
#print axioms SealSource.STrees
#print axioms SealSource.STree.root
#print axioms SealSource.STree.empty
#print axioms SealSource.instDecl
#print axioms SealSource.fieldPath
#print axioms SealSource.STree.flat
#print axioms SealSource.STrees.flatWith
#print axioms SealSource.fkey
#print axioms SealSource.claims
#print axioms SealSource.SDecl.subst
#print axioms SealSource.STree.subst
#print axioms SealSource.STrees.subst
#print axioms SealSource.JPath
#print axioms SealSource.JSub
#print axioms SealSource.TreeTy
#print axioms SealSource.KidsTy
#print axioms SealSource.Av
#print axioms SealSource.Av.none
#print axioms SealSource.Av.lift
#print axioms SealSource.Av.self
#print axioms SealSource.NPath
#print axioms SealSource.NSub
#print axioms SealSource.STy
#print axioms SealSource.SDef
#print axioms SealSource.SDefs
#print axioms SealSource.SSub
#print axioms SealSource.STy.ty_new_tree
#print axioms SealSource.embed
#print axioms SealSource.embedSub
#print axioms SealSource.embedDef
#print axioms SealSource.embedDefs

-- SealStore/Static.lean
#print axioms SealStore.bound
#print axioms CoPDotAnn.ATm.Backed
#print axioms CoPDotAnn.AVal.Backed
#print axioms CoPDotAnn.ADef.Backed
#print axioms CoPDotAnn.ADefs.Backed
#print axioms SealStore.Adm

-- SealStore/Tables.lean
#print axioms CoPDotAnn.ASeal.mem
#print axioms SealStore.sealAt
#print axioms SealStore.sealTab
#print axioms SealStore.SealsOk

-- SelfAlloc/Checks.lean
#print axioms SelfAlloc.pack_self_path
#print axioms SelfAlloc.selfread_alloc
#print axioms SelfAlloc.bool_body_self
#print axioms SelfAlloc.bool_via_self
#print axioms SelfAlloc.lg
#print axioms SelfAlloc.lB
#print axioms SelfAlloc.F1
#print axioms SelfAlloc.F2
#print axioms SelfAlloc.fDefs
#print axioms SelfAlloc.f_defs
#print axioms SelfAlloc.fun_premise
#print axioms SelfAlloc.fun_alloc
#print axioms SelfAlloc.fun_lit
#print axioms SelfAlloc.W1
#print axioms SelfAlloc.W2
#print axioms SelfAlloc.R1
#print axioms SelfAlloc.R2
#print axioms SelfAlloc.rec_inner
#print axioms SelfAlloc.rec_premise
#print axioms SelfAlloc.rec_alloc
#print axioms SelfAlloc.rDefs
#print axioms SelfAlloc.r_defs
#print axioms SelfAlloc.rec_lit
#print axioms SelfAlloc.Δc
#print axioms SelfAlloc.T3
#print axioms SelfAlloc.claim_premise
#print axioms SelfAlloc.claim_alloc
#print axioms SelfAlloc.claim_avoiding
#print axioms SelfAlloc.claim_avoiding_alloc
#print axioms SelfAlloc.claim_self_avoided
#print axioms SelfAlloc.claim_self_avoided_alloc

-- SelfAlloc/Transport.lean
#print axioms SelfAlloc.Nar
#print axioms SelfAlloc.Look
#print axioms SelfAlloc.Look.there
#print axioms SelfAlloc.look
#print axioms SelfAlloc.nretype
#print axioms SelfAlloc.look_sty
#print axioms SelfAlloc.look_npath
#print axioms SelfAlloc.tr_npath
#print axioms SelfAlloc.tr_nsub
#print axioms SelfAlloc.IsPath
#print axioms SelfAlloc.tr_ty
#print axioms SelfAlloc.tr_sub
#print axioms SelfAlloc.tr_path
#print axioms SelfAlloc.self_to_alloc_sub
#print axioms SelfAlloc.self_to_alloc_path
#print axioms SelfAlloc.self_to_alloc_nsub
#print axioms SelfAlloc.self_to_alloc_npath
#print axioms SelfAlloc.pack_self

-- SrcSubst/Checks.lean
#print axioms SrcSubst.Fa
#print axioms SrcSubst.ya
#print axioms SrcSubst.F1c
#print axioms SrcSubst.ya_F1
#print axioms SrcSubst.fun_subst
#print axioms SrcSubst.fun_inner
#print axioms SrcSubst.fun_inner_removed
#print axioms SrcSubst.self_inner
#print axioms SrcSubst.self_inner_removed
#print axioms SrcSubst.R1c
#print axioms SrcSubst.ya_R1
#print axioms SrcSubst.rec_subst
#print axioms SrcSubst.rec_inner_removed
#print axioms SrcSubst.var_dep
#print axioms SrcSubst.field_dep
#print axioms SrcSubst.var_fun
#print axioms SrcSubst.field_fun
#print axioms SrcSubst.T1c
#print axioms SrcSubst.ya_T1
#print axioms SrcSubst.selfread_under
#print axioms SrcSubst.self_dep
#print axioms SrcSubst.field_self_dep
#print axioms SrcSubst.lb
#print axioms SrcSubst.Xb
#print axioms SrcSubst.xb_ty
#print axioms SrcSubst.sngl_under_subst
#print axioms SrcSubst.sngl_across_subst
#print axioms SrcSubst.sngl_mu_subst
#print axioms SrcSubst.T4
#print axioms SrcSubst.older_claim_premise
#print axioms SrcSubst.older_claim_subst
#print axioms SrcSubst.ya_readable
#print axioms SrcSubst.older_avoided_premise
#print axioms SrcSubst.older_avoided_subst
#print axioms SrcSubst.inner_any
#print axioms SrcSubst.avoided_mention
#print axioms SrcSubst.avoided_any
#print axioms SrcSubst.avoided_var_mention
#print axioms SrcSubst.avoided_var_any
#print axioms SrcSubst.avoided_claim_any
#print axioms SrcSubst.Ym
#print axioms SrcSubst.ya_mu
#print axioms SrcSubst.selfread_field
#print axioms SrcSubst.selfread_inserted
#print axioms SrcSubst.selfread_field_closed
#print axioms SrcSubst.mu_field_avoiding
#print axioms SrcSubst.claim_rekeyed

-- SrcSubst/Subst.lean
#print axioms SrcSubst.repath
#print axioms SrcSubst.nrepath
#print axioms SrcSubst.CtxSub
#print axioms SrcSubst.NCtxSub
#print axioms SrcSubst.ClSub
#print axioms SrcSubst.CtxSub.cons
#print axioms SrcSubst.CtxSub.consSelf
#print axioms SrcSubst.NCtxSub.cons
#print axioms SrcSubst.NCtxSub.consSelf
#print axioms SrcSubst.sb_npath
#print axioms SrcSubst.sb_nsub
#print axioms SrcSubst.perm_nsub
#print axioms SrcSubst.perm_npath
#print axioms SrcSubst.to_npath
#print axioms SrcSubst.to_nsub
#print axioms SrcSubst.path_to_npath
#print axioms SrcSubst.CtxSub.toN
#print axioms SrcSubst.sb_ty
#print axioms SrcSubst.sb_sub
#print axioms SrcSubst.sb_path
#print axioms SrcSubst.CtxSub.one_cons
#print axioms SrcSubst.CtxSub.one_self
#print axioms SrcSubst.NCtxSub.one_cons
#print axioms SrcSubst.NCtxSub.one_self
#print axioms SrcSubst.NCtxSub.one_cons_avoided
#print axioms SrcSubst.NCtxSub.one_self_avoided
#print axioms SrcSubst.subst_sub
#print axioms SrcSubst.subst_path
#print axioms SrcSubst.subst_nsub
#print axioms SrcSubst.subst_npath
#print axioms SrcSubst.subst_avoided_nsub
#print axioms SrcSubst.subst_avoided_npath
#print axioms SrcSubst.subst_self_sub
#print axioms SrcSubst.subst_self_path
#print axioms SrcSubst.subst_self_nsub
#print axioms SrcSubst.subst_self_npath
#print axioms SrcSubst.subst_self_avoided_nsub
#print axioms SrcSubst.subst_self_avoided_npath
#print axioms SrcSubst.mu_path_sub
#print axioms SrcSubst.mu_npath_sub

-- SrcWeaken/Checks.lean
#print axioms SrcWeaken.fun_weak
#print axioms SrcWeaken.fun_weak_self
#print axioms SrcWeaken.rec_weak
#print axioms SrcWeaken.rec_inner_weak
#print axioms SrcWeaken.rec_inner_weak_avoided
#print axioms SrcWeaken.rec_inner_insert
#print axioms SrcWeaken.Gs
#print axioms SrcWeaken.UA
#print axioms SrcWeaken.XA
#print axioms SrcWeaken.sngl_under
#print axioms SrcWeaken.sngl_across
#print axioms SrcWeaken.sngl_mu
#print axioms SrcWeaken.sngl_under_weak
#print axioms SrcWeaken.sngl_across_weak
#print axioms SrcWeaken.sngl_mu_weak
#print axioms SrcWeaken.Nall
#print axioms SrcWeaken.claim_weak
#print axioms SrcWeaken.claim_avoiding_weak
#print axioms SrcWeaken.claim_self_avoided_weak
#print axioms SrcWeaken.claim_avoiding_weak_self
#print axioms SrcWeaken.self_read_weak
#print axioms SrcWeaken.self_path_weak
#print axioms SrcWeaken.la
#print axioms SrcWeaken.TA
#print axioms SrcWeaken.Xa
#print axioms SrcWeaken.DepTy
#print axioms SrcWeaken.depId
#print axioms SrcWeaken.recv
#print axioms SrcWeaken.depId_ty
#print axioms SrcWeaken.recv_ty
#print axioms SrcWeaken.arg_ty
#print axioms SrcWeaken.app_field
#print axioms SrcWeaken.cyc_pub_outer
#print axioms SrcWeaken.two_lit_outer
#print axioms SrcWeaken.make_top_outer

-- SrcWeaken/Derived.lean
#print axioms SrcWeaken.app_let
#print axioms SrcWeaken.lit_premise
#print axioms SrcWeaken.lit_pub_outer
#print axioms SrcWeaken.wrap_premise
#print axioms SrcWeaken.wrap_pub_outer

-- SrcWeaken/Rename.lean
#print axioms SrcWeaken.repl_rename
#print axioms SrcWeaken.CtxRen
#print axioms SrcWeaken.ClRen
#print axioms SrcWeaken.AvRen
#print axioms SrcWeaken.rn_npath
#print axioms SrcWeaken.rn_nsub
#print axioms SrcWeaken.rn_ty
#print axioms SrcWeaken.rn_sub
#print axioms SrcWeaken.rn_path
#print axioms SrcWeaken.weaken_sub
#print axioms SrcWeaken.weaken_path
#print axioms SrcWeaken.weaken_nsub
#print axioms SrcWeaken.weaken_npath
#print axioms SrcWeaken.weaken_self_sub
#print axioms SrcWeaken.weaken_self_path
#print axioms SrcWeaken.weaken_self_nsub
#print axioms SrcWeaken.weaken_self_npath

-- StoppedBase/Boundary.lean
#print axioms StoppedBase.xbOut2
#print axioms StoppedBase.xoOut2
#print axioms StoppedBase.xoOut3
#print axioms StoppedBase.rInit
#print axioms StoppedBase.rLet

-- StoppedBase/Chain.lean
#print axioms StoppedBase.xOut1
#print axioms StoppedBase.xOut2
#print axioms StoppedBase.xOut3
#print axioms StoppedBase.xOut4

-- StoppedBase/Classify.lean
#print axioms StoppedBase.BaseForm
#print axioms StoppedBase.BaseForm.typing
#print axioms StoppedBase.BaseForm.cert
#print axioms StoppedBase.ValView.form
#print axioms StoppedBase.ValView.letForm
#print axioms StoppedBase.LetParts.form
#print axioms StoppedBase.classify
#print axioms StoppedBase.splitForm
#print axioms StoppedBase.ovCall

-- StoppedBase/Extract.lean
#print axioms StoppedBase.LetView
#print axioms StoppedBase.LetView.typing
#print axioms StoppedBase.LetView.sub
#print axioms StoppedBase.LetViewAt
#print axioms StoppedBase.letViewAt
#print axioms StoppedBase.letView
#print axioms StoppedBase.LetParts
#print axioms StoppedBase.LetParts.typing
#print axioms StoppedBase.LetView.parts
#print axioms StoppedBase.letParts
#print axioms StoppedBase.ValView
#print axioms StoppedBase.ValView.typing
#print axioms StoppedBase.ValView.sub
#print axioms StoppedBase.ValViewAt
#print axioms StoppedBase.valViewAt
#print axioms StoppedBase.valView
#print axioms StoppedBase.LamParts
#print axioms StoppedBase.LamParts.typing
#print axioms StoppedBase.ValView.lam
#print axioms StoppedBase.lamParts
#print axioms StoppedBase.noWraps

-- StoppedBase/Families.lean
#print axioms StoppedBase.splitLet
#print axioms StoppedBase.pathOut

-- SubAlloc/Alloc.lean
#print axioms SubAlloc.weakWraps
#print axioms SubAlloc.wrapAlloc

-- SubAlloc/Boundary.lean
#print axioms SubAlloc.γI4
#print axioms SubAlloc.GI4
#print axioms SubAlloc.ΔI4
#print axioms SubAlloc.fI4
#print axioms SubAlloc.pInit
#print axioms SubAlloc.pCont
#print axioms SubAlloc.pLet
#print axioms SubAlloc.pWrapped
#print axioms SubAlloc.stI4
#print axioms SubAlloc.pBaseCont
#print axioms SubAlloc.pOut
#print axioms SubAlloc.resAlt4
#print axioms SubAlloc.qCont
#print axioms SubAlloc.qLet
#print axioms SubAlloc.qWrapped
#print axioms SubAlloc.qOut

-- SubAlloc/Chain.lean
#print axioms SubAlloc.makerLam
#print axioms SubAlloc.γK
#print axioms SubAlloc.GK
#print axioms SubAlloc.ΔK
#print axioms SubAlloc.makerBody
#print axioms SubAlloc.stK
#print axioms SubAlloc.mkrP
#print axioms SubAlloc.fM
#print axioms SubAlloc.mkFun
#print axioms SubAlloc.mkArg
#print axioms SubAlloc.mkCall
#print axioms SubAlloc.hfTm
#print axioms SubAlloc.letTm
#print axioms SubAlloc.mkOut
#print axioms SubAlloc.mkInit
#print axioms SubAlloc.mkCont
#print axioms SubAlloc.mkAlloc
#print axioms SubAlloc.γK4
#print axioms SubAlloc.GK4
#print axioms SubAlloc.ΔK4
#print axioms SubAlloc.hM4
#print axioms SubAlloc.fM4
#print axioms SubAlloc.stK4
#print axioms SubAlloc.allocCont
#print axioms SubAlloc.finalOut

-- SubCall/Boundary.lean
#print axioms SubCall.iDecl
#print axioms SubCall.cOutI
#print axioms SubCall.iWrapped
#print axioms SubCall.iBaseOut
#print axioms SubCall.iWrapOut
#print axioms SubCall.wDecl
#print axioms SubCall.cOutW
#print axioms SubCall.wWrapped
#print axioms SubCall.wWrapOut

-- SubCall/Calls.lean
#print axioms SubCall.declWrapOut
#print axioms SubCall.declWrapRed
#print axioms SubCall.cmpWrapOut
#print axioms SubCall.cmpWrapRed
#print axioms SubCall.declPartsOut

-- SubCall/Chain.lean
#print axioms SubCall.relayLam
#print axioms SubCall.γR
#print axioms SubCall.GR
#print axioms SubCall.ΔR
#print axioms SubCall.relayBody
#print axioms SubCall.stR
#print axioms SubCall.rR
#print axioms SubCall.fR
#print axioms SubCall.relFun
#print axioms SubCall.relArg
#print axioms SubCall.relCall
#print axioms SubCall.relOut
#print axioms SubCall.relInner
#print axioms SubCall.relOut2
#print axioms SubCall.relayVal
#print axioms SubCall.ffWraps
#print axioms SubCall.ffWrapped
#print axioms SubCall.ffWrapOut

-- SubCall/Wraps.lean
#print axioms SubCall.Wraps
#print axioms SubCall.Wraps.app
#print axioms SubCall.Wraps.dcl
#print axioms SubCall.Wraps.length
#print axioms SubCall.AppParts
#print axioms SubCall.AppParts.base
#print axioms SubCall.AppParts.typing
#print axioms SubCall.PartsAt
#print axioms SubCall.partsAt
#print axioms SubCall.appParts

-- SubstBoundary/Checks.lean
#print axioms SubstBoundary.rev_lit_pdot
#print axioms SubstBoundary.rev_child_fits
#print axioms SubstBoundary.rev_root_fits

-- SubstBoundary/Instance.lean
#print axioms SubstBoundary.WrAt
#print axioms SubstBoundary.dnr
#print axioms SubstBoundary.TrrAt
#print axioms SubstBoundary.drrAt
#print axioms SubstBoundary.dnO
#print axioms SubstBoundary.WoAt
#print axioms SubstBoundary.rev_opened
#print axioms SubstBoundary.rev_lit
#print axioms SubstBoundary.Wr
#print axioms SubstBoundary.Tr
#print axioms SubstBoundary.dsr

-- SubstBoundary/JSound.lean
#print axioms SubstBoundary.JValid
#print axioms SubstBoundary.Upper

-- SubstBoundary/Model.lean
#print axioms SubstBoundary.Model
#print axioms SubstBoundary.Env
#print axioms SubstBoundary.econs
#print axioms SubstBoundary.eval
#print axioms SubstBoundary.den
#print axioms SubstBoundary.denD

-- SubstBoundary/Sound.lean
#print axioms SubstBoundary.Sat
#print axioms SubstBoundary.SatCl

-- SubstBoundary/Values.lean
#print axioms SubstBoundary.Vl
#print axioms SubstBoundary.fldV
#print axioms SubstBoundary.appV
#print axioms SubstBoundary.M1
#print axioms SubstBoundary.M2
#print axioms SubstBoundary.e0
#print axioms SubstBoundary.ρ1
#print axioms SubstBoundary.ρ2
#print axioms SubstBoundary.ρt
#print axioms SubstBoundary.ρ3
#print axioms SubstBoundary.Full
#print axioms SubstBoundary.σ1
#print axioms SubstBoundary.σ2

-- TermClass/Boundary.lean
#print axioms TermClass.muInner
#print axioms TermClass.muBody
#print axioms TermClass.gLam
#print axioms TermClass.Tg
#print axioms TermClass.γM
#print axioms TermClass.GM
#print axioms TermClass.ΔM
#print axioms TermClass.stM
#print axioms TermClass.oVarM
#print axioms TermClass.oReflM
#print axioms TermClass.callGood
#print axioms TermClass.callBad
#print axioms TermClass.o5
#print axioms TermClass.oReflW

-- TermClass/Class.lean
#print axioms TermClass.tmOK

-- TermClass/Suffix.lean
#print axioms TermClass.suffix
#print axioms TermClass.suffix_ty

-- TermSubst/Candidate.lean
#print axioms TermSubst.Candidate.Go
#print axioms TermSubst.Candidate.To
#print axioms TermSubst.Candidate.dso
#print axioms TermSubst.candChild
#print axioms TermSubst.candRoot
#print axioms TermSubst.candClaims
#print axioms TermSubst.cand_child_fits
#print axioms TermSubst.cand_root_fits
#print axioms TermSubst.cand_self_path
#print axioms TermSubst.cand_fresh_defs
#print axioms TermSubst.cand_at_claim
#print axioms TermSubst.cand_subst_typed

-- TermSubst/Checks.lean
#print axioms TermSubst.idA
#print axioms TermSubst.idA_subst
#print axioms TermSubst.letA
#print axioms TermSubst.letA_subst
#print axioms TermSubst.idA_inner
#print axioms TermSubst.idA_inner_subst
#print axioms TermSubst.nest_lit_subst
#print axioms TermSubst.nest_let_subst
#print axioms TermSubst.nest_lit_field
#print axioms TermSubst.nest_child_subst
#print axioms TermSubst.cyc_pub_subst
#print axioms TermSubst.claim_lam
#print axioms TermSubst.claim_lam_subst
#print axioms TermSubst.TB
#print axioms TermSubst.TnAt
#print axioms TermSubst.dnf
#print axioms TermSubst.TrAt
#print axioms TermSubst.drAt
#print axioms TermSubst.x4
#print axioms TermSubst.zg
#print axioms TermSubst.xopened_defs
#print axioms TermSubst.xopened_def
#print axioms TermSubst.xfresh_def
#print axioms TermSubst.xopened_lit
#print axioms TermSubst.xfresh_lit
#print axioms TermSubst.ya4
#print axioms TermSubst.ya_pdot
#print axioms TermSubst.xopened_lit_subst
#print axioms TermSubst.xopened_def_subst
#print axioms TermSubst.o4
#print axioms TermSubst.xfresh_lit_claim
#print axioms TermSubst.lC
#print axioms TermSubst.TcAt
#print axioms TermSubst.dcn
#print axioms TermSubst.TcrAt
#print axioms TermSubst.dcrAt
#print axioms TermSubst.cand_lit
#print axioms TermSubst.cand_lit_subst
#print axioms TermSubst.Wm
#print axioms TermSubst.dm
#print axioms TermSubst.self_defs
#print axioms TermSubst.opened_at_field
#print axioms TermSubst.self_defs_pdot
#print axioms TermSubst.opened_from_self

-- TermSubst/PDot.lean
#print axioms TermSubst.PCtxSub
#print axioms TermSubst.PCtxSub.cons
#print axioms TermSubst.PCtxSub.consSelf
#print axioms TermSubst.PCtxSub.toS
#print axioms TermSubst.psb_ty
#print axioms TermSubst.psb_def
#print axioms TermSubst.psb_defs
#print axioms TermSubst.psb_sub
#print axioms TermSubst.PCtxSub.one_cons
#print axioms TermSubst.PCtxSub.one_self
#print axioms TermSubst.popen_defs

-- TermSubst/Sep.lean
#print axioms TermSubst.Triv
#print axioms TermSubst.TrivCtx

-- TermSubst/Terms.lean
#print axioms TermSubst.tmOpened
#print axioms TermSubst.defOpened
#print axioms TermSubst.defsOpened
#print axioms TermSubst.noPdot
#print axioms TermSubst.ctxSub_cons
#print axioms TermSubst.ctxSub_consSelf
#print axioms TermSubst.sb_tm
#print axioms TermSubst.sb_def
#print axioms TermSubst.sb_defs
#print axioms TermSubst.sb_tm_pdot
#print axioms TermSubst.sb_def_pdot
#print axioms TermSubst.sb_defs_pdot
#print axioms TermSubst.sb_tm_frag
#print axioms TermSubst.sb_def_frag
#print axioms TermSubst.sb_defs_frag
#print axioms TermSubst.sdef_repath
#print axioms TermSubst.sdefs_repath
#print axioms TermSubst.subst_tm
#print axioms TermSubst.subst_def
#print axioms TermSubst.subst_defs
#print axioms TermSubst.subst_tm_pdot
#print axioms TermSubst.subst_def_pdot
#print axioms TermSubst.subst_defs_pdot
#print axioms TermSubst.subst_self_tm
#print axioms TermSubst.subst_self_def
#print axioms TermSubst.subst_self_defs
#print axioms TermSubst.subst_self_tm_pdot
#print axioms TermSubst.subst_self_def_pdot
#print axioms TermSubst.subst_self_defs_pdot
#print axioms TermSubst.open_defs
#print axioms TermSubst.open_defs_pdot
#print axioms TermSubst.def_new_of_self

-- TermSubst/Trees.lean
#print axioms TermSubst.LvSub
#print axioms TermSubst.jpath_cast
#print axioms TermSubst.sb_jpath
#print axioms TermSubst.sb_jsub
#print axioms TermSubst.sb_tree
#print axioms TermSubst.sb_kids

-- TermWeaken/Checks.lean
#print axioms TermWeaken.hoisted_fun_weak
#print axioms TermWeaken.make_weak
#print axioms TermWeaken.hoisted_body
#print axioms TermWeaken.hoisted_body_insert
#print axioms TermWeaken.hoisted_weak
#print axioms TermWeaken.older_weak
#print axioms TermWeaken.alias_weak
#print axioms TermWeaken.ret_weak
#print axioms TermWeaken.two_weak
#print axioms TermWeaken.fac_weak
#print axioms TermWeaken.list_weak
#print axioms TermWeaken.cand_pub_weak
#print axioms TermWeaken.cyc_pub_weak
#print axioms TermWeaken.XT
#print axioms TermWeaken.o3
#print axioms TermWeaken.WnAt
#print axioms TermWeaken.wnAt
#print axioms TermWeaken.ZnAt
#print axioms TermWeaken.znAt
#print axioms TermWeaken.MwAt
#print axioms TermWeaken.MnAt
#print axioms TermWeaken.Wn
#print axioms TermWeaken.wn
#print axioms TermWeaken.Zn
#print axioms TermWeaken.zn
#print axioms TermWeaken.Mw
#print axioms TermWeaken.Mn
#print axioms TermWeaken.nlit
#print axioms TermWeaken.o4
#print axioms TermWeaken.nest_upper
#print axioms TermWeaken.nest_child_fits
#print axioms TermWeaken.nest_tree_fits
#print axioms TermWeaken.nest_defs
#print axioms TermWeaken.nest_lit
#print axioms TermWeaken.nest_let
#print axioms TermWeaken.Δo
#print axioms TermWeaken.nest_tree_weak
#print axioms TermWeaken.nest_child_weak
#print axioms TermWeaken.nest_upper_weak
#print axioms TermWeaken.nest_upper_above
#print axioms TermWeaken.nest_lit_weak
#print axioms TermWeaken.nest_let_weak
#print axioms TermWeaken.claim_fun
#print axioms TermWeaken.claim_fun_weak
#print axioms TermWeaken.Tin
#print axioms TermWeaken.dsin
#print axioms TermWeaken.Tout
#print axioms TermWeaken.dsout
#print axioms TermWeaken.zg
#print axioms TermWeaken.zg_A
#print axioms TermWeaken.opened_defs
#print axioms TermWeaken.opened_def
#print axioms TermWeaken.fresh_def
#print axioms TermWeaken.opened_lit
#print axioms TermWeaken.fresh_lit
#print axioms TermWeaken.opened_defs_weak
#print axioms TermWeaken.opened_def_weak
#print axioms TermWeaken.fresh_def_weak
#print axioms TermWeaken.opened_lit_weak
#print axioms TermWeaken.fresh_lit_weak
#print axioms TermWeaken.opened_lit_weak_self
#print axioms TermWeaken.idf
#print axioms TermWeaken.idf_ty
#print axioms TermWeaken.app_lit_lit
#print axioms TermWeaken.app_let_cand

-- TermWeaken/Derived.lean
#print axioms TermWeaken.app2_let

-- TermWeaken/PDot.lean
#print axioms TermWeaken.pretype
#print axioms TermWeaken.pdefs_cast
#print axioms TermWeaken.prn_ty
#print axioms TermWeaken.prn_def
#print axioms TermWeaken.prn_defs
#print axioms TermWeaken.prn_sub

-- TermWeaken/Terms.lean
#print axioms TermWeaken.rn_tm
#print axioms TermWeaken.rn_def
#print axioms TermWeaken.rn_defs
#print axioms TermWeaken.weaken_tm
#print axioms TermWeaken.weaken_def
#print axioms TermWeaken.weaken_defs
#print axioms TermWeaken.weaken_self_tm
#print axioms TermWeaken.weaken_self_def
#print axioms TermWeaken.weaken_self_defs

-- TermWeaken/Trees.lean
#print axioms TermWeaken.LvRen
#print axioms TermWeaken.jretype
#print axioms TermWeaken.jsub_cast
#print axioms TermWeaken.rn_jpath
#print axioms TermWeaken.rn_jsub
#print axioms TermWeaken.declEq
#print axioms TermWeaken.mapMem
#print axioms TermWeaken.tree_cast
#print axioms TermWeaken.rn_tree
#print axioms TermWeaken.rn_kids

-- probe1/CoPDotProbe/Conversion.lean
#print axioms CoPDotProbe.Conv
#print axioms CoPDotProbe.Head
#print axioms CoPDotProbe.head

-- probe1/CoPDotProbe/Relation.lean
#print axioms CoPDotProbe.PRel
#print axioms CoPDotProbe.PRel.Admissible
#print axioms CoPDotProbe.PRel.lift
#print axioms CoPDotProbe.PRel.closure

-- probe2/CoPDotAnn/Annotation.lean
#print axioms CoPDotAnn.Annot

-- probe2/CoPDotAnn/Evidence.lean
#print axioms CoPDotAnn.PEv
#print axioms CoPDotAnn.Co
#print axioms CoPDotAnn.PEv.path
#print axioms CoPDotAnn.PEv.rename
#print axioms CoPDotAnn.Co.rename
#print axioms CoPDotAnn.PEv.weaken
#print axioms CoPDotAnn.Co.weaken
#print axioms CoPDotAnn.ESub
#print axioms CoPDotAnn.ESub.paths
#print axioms CoPDotAnn.ESub.lift
#print axioms CoPDotAnn.ESub.id
#print axioms CoPDotAnn.ESub.one
#print axioms Paths.FCdot.Rename.ecomp
#print axioms CoPDotAnn.ESub.compRename
#print axioms CoPDotAnn.PEv.esubst
#print axioms CoPDotAnn.Co.esubst
#print axioms CoPDotAnn.ESub.comp

-- probe2/CoPDotAnn/Occurs.lean
#print axioms CoPDotAnn.PEv.Avoids
#print axioms CoPDotAnn.Co.Avoids
#print axioms CoPDotAnn.NoSelf
#print axioms CoPDotAnn.ofPath
#print axioms CoPDotAnn.Co.inst
#print axioms CoPDotAnn.PEv.inst
#print axioms CoPDotAnn.PEv.decAvoids
#print axioms CoPDotAnn.Co.decAvoids

-- probe2/CoPDotAnn/Reskel.lean
#print axioms CoPDotAnn.ATm.reskel
#print axioms CoPDotAnn.AVal.reskel
#print axioms CoPDotAnn.ADef.reskel
#print axioms CoPDotAnn.ADefs.reskel
#print axioms CoPDotAnn.ADefs.reskelSelf

-- probe2/CoPDotAnn/Terms.lean
#print axioms CoPDotAnn.ASeal
#print axioms CoPDotAnn.ASeal.rename
#print axioms CoPDotAnn.ASeal.esubst
#print axioms NestedStore.Meta
#print axioms NestedStore.Metas
#print axioms NestedStore.Meta.empty
#print axioms NestedStore.Meta.root
#print axioms NestedStore.Meta.rename
#print axioms NestedStore.Metas.rename
#print axioms NestedStore.Meta.esubst
#print axioms NestedStore.Metas.esubst
#print axioms CoPDotAnn.ATm
#print axioms CoPDotAnn.AVal
#print axioms CoPDotAnn.ADef
#print axioms CoPDotAnn.ADefs
#print axioms CoPDotAnn.ATm.erase
#print axioms CoPDotAnn.AVal.erase
#print axioms CoPDotAnn.ADef.erase
#print axioms CoPDotAnn.ADefs.erase
#print axioms CoPDotAnn.ATm.rename
#print axioms CoPDotAnn.AVal.rename
#print axioms CoPDotAnn.ADef.rename
#print axioms CoPDotAnn.ADefs.rename
#print axioms CoPDotAnn.ATm.esubst
#print axioms CoPDotAnn.AVal.esubst
#print axioms CoPDotAnn.ADef.esubst
#print axioms CoPDotAnn.ADefs.esubst
#print axioms CoPDotAnn.ATm.valSc
#print axioms CoPDotStore.ADef.label
#print axioms CoPDotStore.ADefs.get?

-- probe2/CoPDotAnn/Typing.lean
#print axioms CoPDotAnn.PTy
#print axioms CoPDotAnn.CTy
#print axioms NestedStore.MetaTy
#print axioms NestedStore.MetasTy
#print axioms CoPDotAnn.TTy
#print axioms CoPDotAnn.VTy
#print axioms CoPDotAnn.DTy
#print axioms CoPDotAnn.DsTy

-- probe3/CoPDotEval/Backed.lean
#print axioms CoPDotEval.View.Backed
#print axioms CoPDotEval.St.Backed
#print axioms CoPDotEval.SealInv
#print axioms CoPDotEval.SealRen
#print axioms CoPDotEval.SealSub

-- probe3/CoPDotEval/CoInv.lean
#print axioms CoPDotEval.CTyH

-- probe3/CoPDotEval/Eval.lean
#print axioms CoPDotEval.St
#print axioms CoPDotEval.St.path
#print axioms CoPDotEval.compile
#print axioms CoPDotEval.evSize
#print axioms CoPDotEval.coSize
#print axioms CoPDotEval.Wrap.weight
#print axioms CoPDotEval.View.weight
#print axioms CoPDotEval.St.m
#print axioms CoPDotEval.Lk
#print axioms CoPDotEval.Lk.ofCtx
#print axioms CoPDotEval.StepK
#print axioms CoPDotEval.Step
#print axioms CoPDotEval.Steps
#print axioms CoPDotEval.EvTy

-- probe3/CoPDotEval/Local.lean
#print axioms CoPDotEval.liftP
#print axioms CoPDotEval.Ty.RootsIn
#print axioms CoPDotEval.Dec.RootsIn

-- probe3/CoPDotEval/Lookup.lean
#print axioms CoPDotEval.Loc
#print axioms CoPDotEval.LStep
#print axioms CoPDotEval.LSteps
#print axioms CoPDotEval.Joinable
#print axioms CoPDotEval.Reaches
#print axioms CoPDotEval.FieldOK
#print axioms CoPDotEval.Live

-- probe3/CoPDotEval/Measure.lean
#print axioms CoPDotEval.lvl
#print axioms CoPDotEval.evCh
#print axioms CoPDotEval.coCh
#print axioms CoPDotEval.View.ch
#print axioms CoPDotEval.St.ch
#print axioms CoPDotEval.Local
#print axioms CoPDotEval.Potential
#print axioms CoPDotEval.VarsExcept
#print axioms CoPDotEval.LvlLe

-- probe3/CoPDotEval/Normal.lean
#print axioms CoPDotEval.Sealed
#print axioms CoPDotEval.TargetsTyped

-- probe3/CoPDotEval/Resolution.lean
#print axioms CoPDotEval.Res
#print axioms CoPDotEval.ResStar

-- probe3/CoPDotEval/Seals.lean
#print axioms CoPDotEval.MemSeal
#print axioms CoPDotEval.MemSeal.rename
#print axioms CoPDotEval.SealTab
#print axioms CoPDotEval.SealTab.empty
#print axioms CoPDotEval.strengthen
#print axioms CoPDotEval.SealTab.lift
#print axioms CoPDotAnn.PEv.Backed
#print axioms CoPDotAnn.Co.Backed

-- probe3/CoPDotEval/Shape.lean
#print axioms CoPDotEval.decLabel
#print axioms CoPDotEval.recLabels
#print axioms CoPDotEval.Shape
#print axioms CoPDotEval.DShape
#print axioms CoPDotEval.LocHead
#print axioms CoPDotEval.LocTy
#print axioms CoPDotEval.WF
#print axioms CoPDotEval.SubInt
#print axioms CoPDotEval.Comp

-- probe3/CoPDotEval/Views.lean
#print axioms CoPDotEval.Wrap
#print axioms CoPDotEval.Wrap.co
#print axioms CoPDotEval.View
#print axioms CoPDotEval.View.path
#print axioms CoPDotEval.View.repath
#print axioms CoPDotEval.View.Ok
#print axioms CoPDotEval.VwTy
#print axioms CoPDotEval.NormalHead

-- probe4/CoPDotStore/Corollaries.lean
#print axioms CoPDotStore.CtxConv
#print axioms CoPDotStore.ESub.narrow
#print axioms CoPDotStore.ESub.repl
#print axioms CoPDotStore.ESub.openRoot

-- probe4/CoPDotStore/CtxRename.lean
#print axioms CoPDotStore.RenCtx

-- probe4/CoPDotStore/Instantiate.lean
#print axioms CoPDotStore.SubTypedExcept

-- probe4/CoPDotStore/Open.lean
#print axioms CoPDotStore.LitAt
#print axioms CoPDotStore.LamAt
#print axioms CoPDotStore.ValAt
#print axioms CoPDotStore.SelfTy
#print axioms CoPDotStore.FieldCo

-- probe4/CoPDotStore/Renaming.lean
#print axioms CoPDotStore.RenTyped

-- probe4/CoPDotStore/Store.lean
#print axioms CoPDotStore.AStore
#print axioms CoPDotStore.AStore.get
#print axioms CoPDotStore.AStore.erase
#print axioms CoPDotStore.StoreTy

-- probe4/CoPDotStore/Substitution.lean
#print axioms CoPDotStore.SubTyped

-- probe5/CoPDotMach/Admin.lean
#print axioms CoPDotMach.adm
#print axioms CoPDotMach.casts
#print axioms CoPDotMach.Cfg.phase
#print axioms CoPDotMach.Cfg.weight
#print axioms CoPDotMach.Cfg.Below

-- probe5/CoPDotMach/Erase.lean
#print axioms CoPDotMach.Run.erase
#print axioms CoPDotMach.eraseK
#print axioms CoPDotMach.plug
#print axioms CoPDotMach.Cfg.erase

-- probe5/CoPDotMach/Machine.lean
#print axioms CoPDotMach.Frame
#print axioms CoPDotMach.Frame.rename
#print axioms CoPDotMach.weakenK
#print axioms CoPDotMach.Run
#print axioms CoPDotMach.Cfg
#print axioms CoPDotMach.Unsealed
#print axioms CoPDotMach.AStep
#print axioms CoPDotMach.RStep
#print axioms CoPDotMach.MStep
#print axioms CoPDotMach.Final
#print axioms CoPDotMach.MSteps
#print axioms CoPDotMach.KTy
#print axioms CoPDotMach.KBacked
#print axioms CoPDotMach.RunTy
#print axioms CoPDotMach.RunBacked
#print axioms CoPDotMach.Ok
#print axioms CoPDotMach.Cfg.init

-- probe5/CoPDotMach/Raw.lean
#print axioms CoPDotMach.RawBase
#print axioms CoPDotMach.VwTyR
#print axioms CoPDotMach.EvTyR
#print axioms CoPDotMach.RawSt

-- probe5/CoPDotMach/Runtime.lean
#print axioms CoPDotEval.Lk.ofStore
#print axioms CoPDotMach.SStep

-- probe5/CoPDotMach/Tools.lean
#print axioms CoPDotMach.ASteps
#print axioms CoPDotMach.SSteps
#print axioms CoPDotMach.Reach

-- CallLookup/Lookup.lean
#print axioms SubCall.AppParts.fnTy
#print axioms CallLookup.sbAt

-- CallLookup/Checks.lean
#print axioms CallLookup.rdyKB'
#print axioms CallLookup.nextKD'
#print axioms CallLookup.nextKC'
#print axioms CallLookup.nextM'
#print axioms CallLookup.fZ
#print axioms CallLookup.zCallF
#print axioms CallLookup.iVar
#print axioms CallLookup.zCallT

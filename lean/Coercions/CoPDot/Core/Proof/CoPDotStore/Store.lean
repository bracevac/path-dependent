import Coercions.CoPDot.Core.Rules
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Relation
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Conversion
import Coercions.CoPDot.PDot.ReplU
import Coercions.CoPDot.PDot.TypingU
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Evidence
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Terms
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Reskel
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Occurs
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Typing
import Coercions.CoPDot.Core.Proof.CoPDotEval.Shape
import Coercions.CoPDot.Core.Proof.CoPDotEval.Lookup
import Coercions.CoPDot.Core.Proof.CoPDotEval.Resolution
import Coercions.CoPDot.Core.Proof.CoPDotEval.CoInv
import Coercions.CoPDot.Core.Proof.CoPDotEval.Seals
import Coercions.CoPDot.Core.Proof.CoPDotEval.Views
import Coercions.CoPDot.Core.Proof.CoPDotEval.Canon
import Coercions.CoPDot.Core.Proof.CoPDotEval.Eval
import Coercions.CoPDot.Core.Proof.CoPDotStore.Binding
import Coercions.CoPDot.Core.Proof.CoPDotStore.Renaming
import Coercions.CoPDot.Core.Proof.CoPDotStore.Substitution
import Coercions.CoPDot.Core.Proof.CoPDotStore.Instantiate
import Coercions.CoPDot.Core.Proof.CoPDotEval.Backed
import Coercions.CoPDot.Core.Proof.CoPDotEval.Safety
import Coercions.CoPDot.Core.Proof.CoPDotEval.Measure
import Coercions.CoPDot.Core.Proof.CoPDotEval.Local
import Coercions.CoPDot.Core.Proof.CoPDotEval.Normal
import Coercions.CoPDot.Core.Proof.CoPDotStore.Corollaries
import Coercions.CoPDot.Core.Proof.CoPDotStore.CtxRename

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotStore/Store.lean` of the frozen GDOT-80 package (sha256 `c4b3b15d65ade7f48cb81470c505b6c644f4dda6d083644eb912b82c731e5c07`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotStore.Store` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe4/CoPDotStore/Store.lean` (sha256 `173a6b07ae50737a2b289b65ec884896309c39a0d9ec8e7ed07e333b07320817`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs Store)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW (Shape DShape LocHead LocTy WF SubInt Comp Loc LStep LSteps Joinable)

/-- Reading a root variable commutes with erasure. -/
theorem AStore.erase_get : ∀ (σ : AStore s) (y : BVar s .var), σ.erase.get y = (σ.get y).erase
  | .cons σ v, .here => by
      simp only [AStore.erase, Store.get, AStore.get, Val.weaken, AVal.erase_rename]
  | .cons σ v, .there y => by
      simp only [AStore.erase, Store.get, AStore.get, Val.weaken, AVal.erase_rename,
        AStore.erase_get σ y]


/-- `σ : Γ`.  Each value is typed exactly in the context of the store before it. -/
inductive StoreTy : {s : Sig} → AStore s → Ctx s → Prop where
  | nil : StoreTy .nil .nil
  | cons {s : Sig} {σ : AStore s} {Γ : Ctx s} {v : AVal s} {V : Ty s} :
      StoreTy σ Γ → VTy (Joinable Γ) Γ v V → StoreTy (σ.cons v) (Γ.cons V)

-- GDOT-5: the sections "The context reading under a renaming" and "Store extension" of the
-- accepted file (its lines 74 to 186) are in `CtxRename.lean`, imported above.


/-- `WF` is a consequence of store typing. -/
theorem StoreTy.wf {s : Sig} {σ : AStore s} {Γ : Ctx s} (h : StoreTy σ Γ) : WF Γ := by
  induction h with
  | nil => exact fun y => nomatch y
  | cons _ hv ih =>
      intro y
      cases y with
      | here => exact (CoPDotEvalW.VTy.locTy hv).weaken
      | there y => exact (ih y).weaken


/-- The value of each root variable is typed exactly, at the variable's type, in the whole
context. -/
theorem StoreTy.get_typed {s : Sig} {σ : AStore s} {Γ : Ctx s} (h : StoreTy σ Γ) :
    ∀ y : BVar s .var, VTy (Joinable Γ) Γ (σ.get y) (Γ.lookup y) := by
  induction h with
  | nil => exact fun y => nomatch y
  | cons _ hv ih =>
      intro y
      cases y with
      | here => exact hv.weaken (Joinable.lift_le _ _) _
      | there y => exact (ih y).weaken (Joinable.lift_le _ _) _


/-- The root opening is the reading's opening: the stored definitions of a new root, weakened
into the extended scope and opened with `unfold (var x)`. -/
theorem opened_root {s : Sig} (ds : ADefs (s,x)) :
    (ds.rename (Rename.succ (k := .var)).lift).esubst (ESub.one (.unfold (.var .here)))
      = ds.esubst ESub.openRoot := by
  rw [ADefs.rename_esubst]
  congr 1
  exact ESub.ext (fun y => by cases y <;> rfl)


theorem _root_.CoPDotAnnW.VTy.mu_inv {s : Sig} {J : PRel s} {Γ : Ctx s} {v : AVal s}
    {T : Ty (s,x)} (h : VTy J Γ v (.mu T)) :
    ∃ ds, v = .new T ds ∧ DsTy J.lift (Γ.consSelf T) (.var .here) ds T := by
  cases h with
  | new hds => exact ⟨_, rfl, hds⟩


theorem _root_.CoPDotAnnW.VTy.all_inv {s : Sig} {J : PRel s} {Γ : Ctx s} {v : AVal s} {S : Ty s}
    {T : Ty (s,x)} (h : VTy J Γ v (.all S T)) :
    ∃ t, v = .lam S t ∧ TTy J.lift (Γ.cons S) t T := by
  cases h with
  | lam ht => exact ⟨_, rfl, ht⟩


theorem _root_.CoPDotAnnW.VTy.new_inv {s : Sig} {J : PRel s} {Γ : Ctx s} {T : Ty (s,x)}
    {ds : ADefs (s,x)} {V : Ty s} (h : VTy J Γ (.new T ds) V) :
    V = .mu T ∧ DsTy J.lift (Γ.consSelf T) (.var .here) ds T := by
  cases h with
  | new hds => exact ⟨rfl, hds⟩


theorem _root_.CoPDotAnnW.VTy.lam_inv {s : Sig} {J : PRel s} {Γ : Ctx s} {S : Ty s}
    {t : ATm (s,x)} {V : Ty s} (h : VTy J Γ (.lam S t) V) :
    ∃ T, V = .all S T ∧ TTy J.lift (Γ.cons S) t T := by
  cases h with
  | lam ht => exact ⟨_, rfl, ht⟩


end CoPDotStoreW

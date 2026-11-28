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
import Coercions.CoPDot.Core.Proof.SealPaths.Rank
import Coercions.CoPDot.Core.Proof.SealPaths.Alloc
import Coercions.CoPDot.Core.Proof.CoPDotStore.Store
import Coercions.CoPDot.Core.Proof.SealStore.Tables
import Coercions.CoPDot.Core.Proof.LocSeals.Finite
import Coercions.CoPDot.Core.Proof.LocSeals.Opening
import Coercions.CoPDot.Core.Proof.NestedStore.Meta
import Coercions.CoPDot.Core.Proof.NestedStore.Collect
import Coercions.CoPDot.Core.Proof.NestedStore.Subst
import Coercions.CoPDot.Core.Proof.SealStore.Static

/-! *Ported for GDOT-80-R2* from `OptProof/SealSource/Fresh.lean` of the frozen GDOT-80 package (sha256 `afba932053c378cbc5b467f584bf0935a26e347b771bfe41f0d35b8c71bbadf7`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `SealSource.Fresh` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/SealSource/Fresh.lean` (sha256 `8903a90ce4af36089d82d8414318332d214896a837449efbe453e9f9c1e6bdf1`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace SealSourceW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm)

open CoPDotProbeW (PRel)

open CoPDotAnnW CoPDotStoreW CoPDotEvalW SealPathsW SealStoreW


/-- A stored nested body must unfold its own witness before using the precise self. -/
theorem openRoot_one {s : Sig} (P : PEv s) :
    (ESub.openRoot : ESub (s,x) (s,x)).comp (ESub.one P) = ESub.one (.unfold P) := by
  apply ESub.ext
  intro y
  cases y <;> rfl


theorem defs_openRoot_one {s : Sig} (ds : ADefs (s,x)) (P : PEv s) :
    (ds.esubst ESub.openRoot).esubst (ESub.one P) = ds.esubst (ESub.one (.unfold P)) := by
  rw [ADefs.esubst_esubst, openRoot_one]


/-- The opening substitution is typed from the empty alias relation: no reflexivity of `J`. -/
theorem sub_empty_self {s : Sig} {J : PRel s} {G : Ctx s} {T : Ty (s,x)} {P : PEv s}
    (hP : PTy J G P (.mu T)) :
    SubTyped (ESub.one (.unfold P)) (fun _ _ => False) (G.consSelf T) J G where
  var := by
    intro y
    cases y with
    | here =>
        show PTy J G (.unfold P) (T.subst (ESub.one (.unfold P)).paths)
        rw [ESub.one_paths]
        exact PTy.unfold hP
    | there y =>
        show PTy J G (.var y) ((G.lookup y).weaken.subst (ESub.one (.unfold P)).paths)
        rw [ESub.one_paths]
        change PTy J G (.var y) ((G.lookup y).weaken.substPath P.path)
        rw [Ty.weaken_substPath]
        exact .var
  rel := fun _ _ h => False.elim h


/-- **`D-New` from a body typed under a fresh self.**  The stored body is the fresh-self body
adjusted by `openRoot`. -/
theorem new_fresh {s : Sig} {J : PRel s} {G : Ctx s} {r : Path s} {b : Label}
    {T : Ty (s,x)} {ds : ADefs (s,x)} {P : PEv s}
    (ht : (Ty.mu T).tight = true) (hP : PTy J G P (.mu T)) (hp : P.path = r.sel b)
    (hds : DsTy (fun _ _ => False) (G.consSelf T) (.var .here) ds T) :
    DTy J G r (.new b T (ds.esubst ESub.openRoot) P) (.trm b (.mu T)) := by
  apply DTy.new ht hP hp
  rw [defs_openRoot_one]
  have h := hds.esubst (sub_empty_self hP)
  rw [ESub.one_paths] at h
  change DsTy J G P.path (ds.esubst (ESub.one (.unfold P))) (T.substPath P.path) at h
  rw [hp] at h
  exact h


/-- The adjustment keeps backing by the same table. -/
theorem stored_body_backed {s : Sig} {ds : ADefs (s,x)} {Ξ : SealTab (s,x)}
    (h : ds.Backed Ξ) : (ds.esubst ESub.openRoot).Backed Ξ :=
  defsBacked_esubst ds (sealSub_openRoot Ξ) h


/-- The adjustment keeps the erasure. -/
theorem stored_body_erase {s : Sig} (ds : ADefs (s,x)) :
    (ds.esubst ESub.openRoot).erase = ds.erase := by
  rw [ADefs.erase_esubst, ESub.openRoot_paths, PDotU.Defs.subst_ofRename,
    PDotU.Defs.rename_id]


end SealSourceW

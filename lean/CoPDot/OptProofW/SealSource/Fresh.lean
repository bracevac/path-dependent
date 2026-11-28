import OptW
import OptProofW.CoPDotProbe.Relation
import OptProofW.CoPDotProbe.Conversion
import OptProof.Coercions.PDot.Source.Repl
import OptProof.Coercions.PDot.Source.Typing
import OptProofW.CoPDotAnn.Evidence
import OptProofW.CoPDotAnn.Terms
import OptProofW.CoPDotAnn.Reskel
import OptProofW.CoPDotAnn.Occurs
import OptProofW.CoPDotAnn.Typing
import OptProofW.CoPDotEval.Shape
import OptProofW.CoPDotEval.Lookup
import OptProofW.CoPDotEval.Resolution
import OptProofW.CoPDotEval.CoInv
import OptProofW.CoPDotEval.Seals
import OptProofW.CoPDotEval.Views
import OptProofW.CoPDotEval.Canon
import OptProofW.CoPDotEval.Eval
import OptProofW.CoPDotStore.Binding
import OptProofW.CoPDotStore.Renaming
import OptProofW.CoPDotStore.Substitution
import OptProofW.CoPDotStore.Instantiate
import OptProofW.CoPDotEval.Backed
import OptProofW.CoPDotEval.Safety
import OptProofW.CoPDotEval.Measure
import OptProofW.CoPDotEval.Local
import OptProofW.CoPDotEval.Normal
import OptProofW.CoPDotStore.Corollaries
import OptProofW.CoPDotStore.CtxRename
import OptProofW.SealPaths.Rank
import OptProofW.SealPaths.Alloc
import OptProofW.CoPDotStore.Store
import OptProofW.SealStore.Tables
import OptProofW.LocSeals.Finite
import OptProofW.LocSeals.Opening
import OptProofW.NestedStore.Meta
import OptProofW.NestedStore.Collect
import OptProofW.NestedStore.Subst
import OptProofW.SealStore.Static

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

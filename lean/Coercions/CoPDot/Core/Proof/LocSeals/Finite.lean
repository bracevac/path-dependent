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

/-! *Ported for GDOT-80-R2* from `OptProof/LocSeals/Finite.lean` of the frozen GDOT-80 package (sha256 `7f8ce8db266ca49ef521ab0432ff8a4409c36c00f847a23017074f0cde28ead7`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `LocSeals.Finite` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/LocSeals/Finite.lean` (sha256 `e2cdd91d24feec71dc24467e83e6a1f3892a9cd7ffb83116032b14ca509bd5f4`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace LocSealsW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW (PEv Co PTy CTy ESub)

open CoPDotEvalW

open SealPathsW


/-- An entry of the table of a list is an entry of the list. -/
theorem listTab_mem : ∀ {es : List (Entry s)} {l : Path s} {A : Label} {m : MemSeal s},
    listTab es l A = some m → ∃ e, e ∈ es ∧ e.l = l ∧ e.A = A ∧ e.m = m
  | [], _, _, _, h => nomatch h
  | e :: es, l, A, m, h => by
      by_cases hk : e.l = l ∧ e.A = A
      · have h' : (if e.l = l ∧ e.A = A then some e.m else listTab es l A) = some m := h
        rw [if_pos hk] at h'
        exact ⟨e, List.mem_cons_self, hk.1, hk.2, Option.some.inj h'⟩
      · have h' : (if e.l = l ∧ e.A = A then some e.m else listTab es l A) = some m := h
        rw [if_neg hk] at h'
        obtain ⟨e', he', h₁, h₂, h₃⟩ := listTab_mem h'
        exact ⟨e', List.mem_cons_of_mem _ he', h₁, h₂, h₃⟩


/-- The weight of a seal under a potential: what `Potential.pays` asks the potential to pay. -/
def sealCost (φ : Nat → Nat) (m : MemSeal s) : Nat :=
  coSize m.c + coSize m.d + coCh φ m.c + coCh φ m.d + 2


/-- **A finite list has a bound**: one number above the weight of every one of its entries. -/
theorem list_bound (φ : Nat → Nat) : ∀ es : List (Entry s),
    ∃ K, ∀ e, e ∈ es → sealCost φ e.m ≤ K
  | [] => ⟨0, fun _ h => nomatch h⟩
  | e :: es => by
      obtain ⟨K, hK⟩ := list_bound φ es
      refine ⟨sealCost φ e.m + K, ?_⟩
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | h
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (hK e' h) (Nat.le_add_left _ _)


/-- **The table of a finite list has a bound**, over all its anchors and labels. -/
theorem listTab_bound (es : List (Entry s)) (φ : Nat → Nat) :
    ∃ K, ∀ l A m, listTab es l A = some m →
      coSize m.c + coSize m.d + coCh φ m.c + coCh φ m.d + 2 ≤ K := by
  obtain ⟨K, hK⟩ := list_bound φ es
  refine ⟨K, ?_⟩
  intro l A m h
  obtain ⟨e, he, _, _, em⟩ := listTab_mem h
  subst em
  exact hK e he


/-- **Allocation of a root with finitely many seals at its literal locations.**  `SealedR.cons`
with the bound supplied by the list. -/
theorem _root_.SealPathsW.SealedR.consList {Γ : Ctx s} {Ξ : SealTab s} (hS : SealedR Γ Ξ) {S : Ty s}
    (hSloc : LocTy S) (es : List (Entry (s,x)))
    (hty : ∀ l A m, l.root = .here → listTab es l A = some m →
        ∃ (R : Ty ((s,x),x)) (V : Ty (s,x)), Loc (Γ.cons S) l (.mu R) ∧
        Comp (.typ A V V) (R.substPath l) ∧
        CTy (Joinable (Γ.cons S)) (Γ.cons S) m.c m.L V ∧
        CTy (Joinable (Γ.cons S)) (Γ.cons S) m.d V m.U)
    (hbk : ∀ l A m, l.root = .here → listTab es l A = some m →
        m.c.Backed (consTab Ξ (listTab es)) ∧ m.d.Backed (consTab Ξ (listTab es)))
    (hrk : ∀ l A m, l.root = .here → listTab es l A = some m →
        coBelow s.length m.c ∧ coBelow s.length m.d) :
    SealedR (Γ.cons S) (consTab Ξ (listTab es)) :=
  hS.cons hSloc hty hbk hrk (fun φ => by
    obtain ⟨K, hK⟩ := listTab_bound es φ
    exact ⟨K, fun l A m _ h => hK l A m h⟩)


end LocSealsW

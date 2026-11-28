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
import Coercions.CoPDot.Core.Proof.LocSeals.Finite

/-! *Ported for GDOT-80-R2* from `OptProof/LocSeals/Opening.lean` of the frozen GDOT-80 package (sha256 `6deabdcc976be390c95b4572130b802c72acb90c02f20a4dd3710d44ae5a4d57`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `LocSeals.Opening` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/LocSeals/Opening.lean` (sha256 `8e20b464203a96ec046ff25b52c886a9c3060c63f04c21b0c957e9d64de87ebb`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace LocSealsW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW (PEv Co PTy CTy ESub)

open CoPDotEvalW

open SealPathsW

open CoPDotStoreW (SubTyped.oneSelf)

/-- **The opening of a sealed self is an anchor-preserving seal substitution.** -/
theorem sealSub_one_open (Ξ : SealTab s) {N : Path (s,x) → Label → Option (MemSeal (s,x))}
    {Q : PEv s} (hQ : Q.Backed Ξ)
    (hN : ∀ l A m, l.root = .here → N l A = some m →
      ∃ m', Ξ (l.subst (ESub.one Q).paths) A = some m' ∧
        m'.L = m.L.subst (ESub.one Q).paths ∧ m'.U = m.U.subst (ESub.one Q).paths) :
    SealSub (ESub.one Q) (consTab Ξ N) Ξ where
  anchor := by
    intro l A m hm
    rcases consTab_cases hm with ⟨hr, hN'⟩ | ⟨l₀, m₀, el, h₀, e⟩
    · exact hN l A m hr hN'
    · subst el; subst e
      refine ⟨m₀, ?_, ?_, ?_⟩
      · rw [ESub.one_paths, Paths.FCdot.Path.subst_one]
        have e := Paths.FCdot.Path.weaken_substPath l₀ Q.path
        rw [show (l₀.rename Rename.succ).substPath Q.path = l₀ from e]
        exact h₀
      · show m₀.L = (m₀.L.rename Rename.succ).subst (ESub.one Q).paths
        rw [ESub.one_paths]
        exact (PDotU.Ty.weaken_substPath m₀.L Q.path).symm
      · show m₀.U = (m₀.U.rename Rename.succ).subst (ESub.one Q).paths
        rw [ESub.one_paths]
        exact (PDotU.Ty.weaken_substPath m₀.U Q.path).symm
  img := by
    intro y
    cases y with
    | here => exact hQ
    | there y => exact trivial


/-- **Backing of a seal opened at a path.** -/
theorem backed_open_at (Ξ : SealTab s) {N : Path (s,x) → Label → Option (MemSeal (s,x))}
    {Q : PEv s} (hQ : Q.Backed Ξ)
    (hN : ∀ l A m, l.root = .here → N l A = some m →
      ∃ m', Ξ (l.subst (ESub.one Q).paths) A = some m' ∧
        m'.L = m.L.subst (ESub.one Q).paths ∧ m'.U = m.U.subst (ESub.one Q).paths)
    {c : Co (s,x)} (h : c.Backed (consTab Ξ N)) : (c.esubst (ESub.one Q)).Backed Ξ :=
  backed_esubst_co c (sealSub_one_open Ξ hQ hN) h


/-- **Rank of a seal opened at a path.**  The bound is not above the level of the self, and the
image of the self is below the bound.  Both are hypotheses. -/
theorem below_open_at {n : Nat} (hn : n ≤ s.length) {Q : PEv s} (hQ : evBelow n Q)
    {c : Co (s,x)} (h : coBelow n c) : coBelow n (c.esubst (ESub.one Q)) := by
  refine coBelow_esubst_occ c (ESub.one Q) ?_ ?_ h
  · intro y
    cases y with
    | here => exact .inr hQ
    | there y => exact .inr trivial
  · intro p hp
    rw [ESub.one_paths, Paths.FCdot.Path.subst_one]
    rcases Paths.FCdot.Path.root_here_or_weaken p with hr | ⟨p₀, rfl⟩
    · rw [hr] at hp
      exact absurd hp (Nat.not_lt.mpr hn)
    · rw [Paths.FCdot.Path.weaken_substPath]
      have e : lvl (p₀.weaken (k := .var)).root = lvl p₀.root := lvl_root_weaken p₀
      rw [e] at hp
      exact hp


end LocSealsW

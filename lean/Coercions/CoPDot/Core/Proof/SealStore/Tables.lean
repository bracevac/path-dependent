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

/-! *Ported for GDOT-80-R2* from `OptProof/SealStore/Tables.lean` of the frozen GDOT-80 package (sha256 `564e4981eb96c5ff24698909db2352195f5e649eb538e17ded02ba2a20a37a9b`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `SealStore.Tables` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/SealStore/Tables.lean` (sha256 `b8ca6b156612fcde116a7c5e3aa50bf9f3dc37a1b896b43e739793ed884a09aa`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotAnnW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotEvalW (SealTab MemSeal)

open CoPDotStoreW (ESub.openRoot)

end CoPDotAnnW


namespace SealStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW

open CoPDotStoreW (ESub.openRoot ESub.narrow ESub.narrow_paths)

open SealPathsW


/-- The table extended by no seal is the lifted table. -/
theorem consTab_none (Ξ : SealTab s) : consTab Ξ (atRoot (fun _ => none)) = Ξ.lift := by
  funext l A
  cases hl : strengthen l with
  | none =>
      have h₁ : consTab Ξ (atRoot (fun _ => none)) l A = atRoot (fun _ => none) l A :=
        consTab_new Ξ _ (strengthen_none.mp hl) A
      have h₂ : Ξ.lift l A = none := by
        show (strengthen l).bind _ = none
        rw [hl]
        rfl
      rw [h₁, h₂]
      cases l with
      | var y => cases y <;> rfl
      | sel p a => rfl
  | some l₀ =>
      have e := strengthen_some hl
      subst e
      unfold consTab SealTab.lift
      rw [strengthen_weaken]
      rfl


/-- The table extended by no entry at any path is the lifted table (GDOT-15). -/
theorem consTab_empty (Ξ : SealTab s) : consTab Ξ (fun _ _ => none) = Ξ.lift := by
  have e : (atRoot (fun _ => none) : Path (s,x) → Label → Option (MemSeal (s,x)))
      = (fun _ _ => none) := by
    funext l A
    cases l with
    | var y => cases y <;> rfl
    | sel p a => rfl
  rw [← e, consTab_none]


/-- **Renaming, extended at the new variable.**  The older table is transported by `h`; the new
entries, at the paths rooted at the new variable, correspond, with renamed bounds (GDOT-14: at
any such path, not only at the variable). -/
theorem SealRen.cons {ρ : Rename s₁ s₂} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    (h : SealRen ρ Ξ₁ Ξ₂) {N₁ : Path (s₁,x) → Label → Option (MemSeal (s₁,x))}
    {N₂ : Path (s₂,x) → Label → Option (MemSeal (s₂,x))}
    (hN : ∀ l A m, l.root = .here → N₁ l A = some m →
      ∃ m', N₂ (l.rename (ρ.lift (k := .var))) A = some m' ∧
        m'.L = m.L.rename (ρ.lift (k := .var)) ∧ m'.U = m.U.rename (ρ.lift (k := .var))) :
    SealRen (ρ.lift (k := .var)) (consTab Ξ₁ N₁) (consTab Ξ₂ N₂) := by
  intro l A m hm
  rcases consTab_cases hm with ⟨hr, hN'⟩ | ⟨l₀, m₀, el, h₀, e⟩
  · obtain ⟨m', hm', eL, eU⟩ := hN l A m hr hN'
    refine ⟨m', ?_, eL, eU⟩
    have hr' : (l.rename (ρ.lift (k := .var))).root = .here := by
      rw [CoPDotEvalW.Path.root_rename, hr]
      rfl
    rw [consTab_new Ξ₂ N₂ hr' A]
    exact hm'
  · subst el; subst e
    obtain ⟨m', hm', eL, eU⟩ := h l₀ A m₀ h₀
    refine ⟨m'.rename Rename.succ, ?_, ?_, ?_⟩
    · have e := Paths.FCdot.Path.weaken_rename (k := .var) l₀ ρ
      rw [show (l₀.rename Rename.succ).rename ρ.lift = (l₀.rename ρ).rename Rename.succ from e]
      exact consTab_of N₂ hm'
    · show m'.L.rename Rename.succ = (m₀.L.rename Rename.succ).rename ρ.lift
      rw [eL]
      exact (CoPDotStoreW.Ty.weaken_rename_lift m₀.L ρ).symm
    · show m'.U.rename Rename.succ = (m₀.U.rename Rename.succ).rename ρ.lift
      rw [eU]
      exact (CoPDotStoreW.Ty.weaken_rename_lift m₀.U ρ).symm


/-- **Substitution, extended at the new variable.**  The new variable goes to itself, and the
entries at the paths rooted at it are kept, with substituted bounds; the older table is
transported by `h`, weakened.  The images of the older variables are weakened and stay backed in
the extended table. -/
theorem SealSub.cons {θ : ESub s₁ s₂} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    (h : SealSub θ Ξ₁ Ξ₂) {N₁ : Path (s₁,x) → Label → Option (MemSeal (s₁,x))}
    {N₂ : Path (s₂,x) → Label → Option (MemSeal (s₂,x))}
    (hN : ∀ l A m, l.root = .here → N₁ l A = some m →
      ∃ m', N₂ (l.subst θ.lift.paths) A = some m' ∧
        m'.L = m.L.subst θ.lift.paths ∧ m'.U = m.U.subst θ.lift.paths) :
    SealSub θ.lift (consTab Ξ₁ N₁) (consTab Ξ₂ N₂) where
  anchor := by
    intro l A m hm
    rcases consTab_cases hm with ⟨hr, hN'⟩ | ⟨l₀, m₀, el, h₀, e⟩
    · obtain ⟨m', hm', eL, eU⟩ := hN l A m hr hN'
      refine ⟨m', ?_, eL, eU⟩
      have hr' : (l.subst θ.lift.paths).root = .here := by
        rw [CoPDotEvalW.Path.root_subst, hr]
        rfl
      rw [consTab_new Ξ₂ N₂ hr' A]
      exact hm'
    · subst el; subst e
      obtain ⟨m', hm', eL, eU⟩ := h.anchor l₀ A m₀ h₀
      refine ⟨m'.rename Rename.succ, ?_, ?_, ?_⟩
      · rw [ESub.lift_paths]
        have e := Paths.FCdot.Path.weaken_subst_lift l₀ θ.paths
        rw [show (l₀.rename Rename.succ).subst θ.paths.lift
          = (l₀.subst θ.paths).rename Rename.succ from e]
        exact consTab_of N₂ hm'
      · show m'.L.rename Rename.succ = (m₀.L.rename Rename.succ).subst θ.lift.paths
        rw [eL, ESub.lift_paths]
        exact (CoPDotStoreW.Ty.weaken_subst_lift m₀.L θ.paths).symm
      · show m'.U.rename Rename.succ = (m₀.U.rename Rename.succ).subst θ.lift.paths
        rw [eU, ESub.lift_paths]
        exact (CoPDotStoreW.Ty.weaken_subst_lift m₀.U θ.paths).symm
  img := by
    intro y
    cases y with
    | here => exact trivial
    | there y => exact backed_rename_ev _ (sealRen_succ_cons Ξ₂ N₂) (h.img y)


end SealStoreW

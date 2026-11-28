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

/-! *Ported for GDOT-80-R2* from `OptProof/SealPaths/Alloc.lean` of the frozen GDOT-80 package (sha256 `20659dca5907b161fe1c9e6d8abf1784ca72105a3d281d6d5ab1d6191dabd869`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `SealPaths.Alloc` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/SealPaths/Alloc.lean` (sha256 `cfdbd09294994c3c550d6a229ff8a440523b77f0deb81fd78abfdb127ae70e30`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace SealPathsW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW (PEv Co PTy CTy ESub)

open CoPDotEvalW

open CoPDotStoreW (ESub.openRoot ESub.openRoot_paths SubTyped.openRoot)

/-- An entry of the extended table is a new one, at a location of the new root, or an old one,
weakened. -/
theorem consTab_cases {Ξ : SealTab s} {N : Path (s,x) → Label → Option (MemSeal (s,x))}
    {l : Path (s,x)} {A : Label} {m : MemSeal (s,x)} (h : consTab Ξ N l A = some m) :
    (l.root = .here ∧ N l A = some m) ∨
      ∃ l₀ m₀, l = l₀.rename Rename.succ ∧ Ξ l₀ A = some m₀ ∧ m = m₀.rename Rename.succ := by
  unfold consTab at h
  cases hl : strengthen l with
  | none =>
      rw [hl] at h
      exact .inl ⟨strengthen_none.mp hl, h⟩
  | some l₀ =>
      rw [hl] at h
      have h' : (Ξ l₀ A).map (fun m => m.rename Rename.succ) = some m := h
      cases h₀ : Ξ l₀ A with
      | none => rw [h₀] at h'; cases h'
      | some m₀ =>
          rw [h₀] at h'
          exact .inr ⟨l₀, m₀, strengthen_some hl, h₀, (Option.some.inj h').symm⟩


theorem consTab_of {Ξ : SealTab s} (N : Path (s,x) → Label → Option (MemSeal (s,x)))
    {l : Path s} {A : Label} {m₀ : MemSeal s} (h : Ξ l A = some m₀) :
    consTab Ξ N (l.rename Rename.succ) A = some (m₀.rename Rename.succ) := by
  unfold consTab
  rw [strengthen_weaken]
  show (Ξ l A).map (fun m => m.rename Rename.succ) = _
  rw [h]
  rfl


/-- At a path rooted at the new variable the extended table is `N`. -/
theorem consTab_new (Ξ : SealTab s) (N : Path (s,x) → Label → Option (MemSeal (s,x)))
    {l : Path (s,x)} (hl : l.root = .here) (A : Label) : consTab Ξ N l A = N l A := by
  unfold consTab
  rw [strengthen_none.mpr hl]


theorem sealRen_succ_cons (Ξ : SealTab s) (N : Path (s,x) → Label → Option (MemSeal (s,x))) :
    SealRen (Rename.succ (k := .var)) Ξ (consTab Ξ N) :=
  fun _ _ m hm => ⟨m.rename Rename.succ, consTab_of N hm, rfl, rfl⟩


/-- **The store invariant, with the rank.** -/
structure SealedR {s : Sig} (Γ : Ctx s) (Ξ : SealTab s) : Prop where
  wf : WF Γ
  inv : SealInv Γ Ξ
  ranked : Ranked Ξ
  pot : ∃ φ : Nat → Nat, Potential Ξ φ


theorem SealedR.sealed {Γ : Ctx s} {Ξ : SealTab s} (h : SealedR Γ Ξ) : Sealed Γ Ξ :=
  ⟨h.wf, h.inv, h.pot⟩


/-- The empty store. -/
theorem SealedR.nil : SealedR Ctx.nil (SealTab.empty (s := [])) where
  wf := fun y => nomatch y
  inv := ⟨(fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
  ranked := fun _ _ _ h => nomatch h
  pot := ⟨fun _ => 0, ⟨fun _ => Nat.le_refl _, (fun _ _ _ h => nomatch h)⟩⟩


/-- **Allocation of a root with seals at its literal locations** (GDOT-13).  The premises are
about the new entries, the ones at paths rooted at the new variable.  `hfin` bounds the weight of
**all** of them, at every location and label of the new root, not of one chosen seal. -/
theorem SealedR.cons {Γ : Ctx s} {Ξ : SealTab s} (hS : SealedR Γ Ξ) {S : Ty s} (hSloc : LocTy S)
    {N : Path (s,x) → Label → Option (MemSeal (s,x))}
    (hty : ∀ l A m, l.root = .here → N l A = some m →
        ∃ (R : Ty ((s,x),x)) (V : Ty (s,x)), Loc (Γ.cons S) l (.mu R) ∧
        Comp (.typ A V V) (R.substPath l) ∧
        CTy (Joinable (Γ.cons S)) (Γ.cons S) m.c m.L V ∧
        CTy (Joinable (Γ.cons S)) (Γ.cons S) m.d V m.U)
    (hbk : ∀ l A m, l.root = .here → N l A = some m →
        m.c.Backed (consTab Ξ N) ∧ m.d.Backed (consTab Ξ N))
    (hrk : ∀ l A m, l.root = .here → N l A = some m →
        coBelow s.length m.c ∧ coBelow s.length m.d)
    (hfin : ∀ φ : Nat → Nat, ∃ K, ∀ l A m, l.root = .here → N l A = some m →
        coSize m.c + coSize m.d + coCh φ m.c + coCh φ m.d + 2 ≤ K) :
    SealedR (Γ.cons S) (consTab Ξ N) where
  wf := by
    intro y
    cases y with
    | here => exact hSloc.weaken
    | there y => exact (hS.wf y).weaken
  inv := by
    refine ⟨?_, ?_⟩
    · intro l A m hm
      rcases consTab_cases hm with ⟨hr, hN⟩ | ⟨l₀, m₀, el, h₀, e⟩
      · exact hty l A m hr hN
      · subst el; subst e
        obtain ⟨R, V, hloc, hcomp, hcL, hcU⟩ := hS.inv.typed l₀ A m₀ h₀
        refine ⟨R.rename (Rename.succ (k := .var)).lift, V.weaken, hloc.weaken S, ?_, ?_, ?_⟩
        · have h := CoPDotEvalW.SubInt.rename (Rename.succ (k := .var)) hcomp
          rw [CoPDotStoreW.Ty.substPath_rename] at h
          exact h
        · exact hcL.weaken (CoPDotStoreW.Joinable.lift_le Γ S) S
        · exact hcU.weaken (CoPDotStoreW.Joinable.lift_le Γ S) S
    · intro l A m hm
      rcases consTab_cases hm with ⟨hr, hN⟩ | ⟨l₀, m₀, el, h₀, e⟩
      · exact hbk l A m hr hN
      · subst el; subst e
        obtain ⟨hc, hd⟩ := hS.inv.backed l₀ A m₀ h₀
        exact ⟨backed_rename_co m₀.c (sealRen_succ_cons Ξ N) hc,
          backed_rename_co m₀.d (sealRen_succ_cons Ξ N) hd⟩
  ranked := by
    intro l A m hm
    rcases consTab_cases hm with ⟨hr, hN⟩ | ⟨l₀, m₀, el, h₀, e⟩
    · rw [hr]
      exact hrk l A m hr hN
    · subst el; subst e
      obtain ⟨hc, hd⟩ := hS.ranked l₀ A m₀ h₀
      rw [lvl_root_weaken]
      exact ⟨coBelow_rename_succ m₀.c hc, coBelow_rename_succ m₀.d hd⟩
  pot := by
    obtain ⟨φ, hφ⟩ := hS.pot
    obtain ⟨K, hK⟩ := hfin φ
    -- the old potential below the new level, the old one plus the bound from it on
    let φ' : Nat → Nat := fun n => if n < s.length then φ n else φ n + K
    have hlow : ∀ k, k < s.length → φ' k = φ k := fun k hk => by
      show (if k < s.length then φ k else φ k + K) = φ k
      rw [if_pos hk]
    refine ⟨φ', ?_, ?_⟩
    · intro a b hab
      show (if a < s.length then φ a else φ a + K) ≤ (if b < s.length then φ b else φ b + K)
      by_cases ha : a < s.length
      · by_cases hb : b < s.length
        · rw [if_pos ha, if_pos hb]; exact hφ.mono hab
        · rw [if_pos ha, if_neg hb]; exact Nat.le_trans (hφ.mono hab) (Nat.le_add_right _ _)
      · have hb : ¬ b < s.length := fun hb => ha (Nat.lt_of_le_of_lt hab hb)
        rw [if_neg ha, if_neg hb]
        exact Nat.add_le_add_right (hφ.mono hab) K
    · intro l A m hm
      rcases consTab_cases hm with ⟨hr, hN⟩ | ⟨l₀, m₀, el, h₀, e⟩
      · -- a new entry, at some location of the new root: the bound `K` pays for it
        obtain ⟨hc, hd⟩ := hrk l A m hr hN
        have h := hK l A m hr hN
        rw [coCh_congr hlow m.c hc, coCh_congr hlow m.d hd, hr]
        show _ ≤ (if s.length < s.length then φ s.length else φ s.length + K)
        rw [if_neg (Nat.lt_irrefl _)]
        exact Nat.le_trans h (Nat.le_add_left _ _)
      · subst el; subst e
        obtain ⟨hc, hd⟩ := hS.ranked l₀ A m₀ h₀
        have hy : lvl l₀.root < s.length := lvl_lt l₀.root
        have hlow' : ∀ k, k < lvl l₀.root → φ' k = φ k :=
          fun k hk => hlow k (Nat.lt_trans hk hy)
        have h := hφ.pays l₀ A m₀ h₀
        show coSize (m₀.c.rename Rename.succ) + coSize (m₀.d.rename Rename.succ)
          + coCh φ' (m₀.c.rename Rename.succ) + coCh φ' (m₀.d.rename Rename.succ) + 2
            ≤ φ' (lvl (l₀.rename Rename.succ).root)
        rw [coSize_rename, coSize_rename, coCh_rename_succ m₀.c hc, coCh_rename_succ m₀.d hd,
          coCh_congr hlow' m₀.c hc, coCh_congr hlow' m₀.d hd, lvl_root_weaken, hlow _ hy]
        exact h


/-- Seals at the new root variable only. -/
def atRoot (N : Label → Option (MemSeal (s,x))) : Path (s,x) → Label → Option (MemSeal (s,x))
  | .var .here, A => N A
  | _, _ => none


/-- **Typing of an opened seal.**  A coercion typed under the self binder of the literal is typed
over the store, after the root opening.  The types are the same. -/
theorem seal_open {Γ : Ctx s} {T : Ty (s,x)} {c : Co (s,x)} {L V : Ty (s,x)}
    (h : CTy (Joinable Γ).lift (Γ.consSelf T) c L V) :
    CTy (Joinable (Γ.cons (.mu T))) (Γ.cons (.mu T)) (c.esubst ESub.openRoot) L V := by
  have h' := h.esubst (SubTyped.openRoot (CoPDotStoreW.Joinable.lift_le Γ (.mu T)) Γ T)
  rw [ESub.openRoot_paths, CoPDotAnnW.Ty.subst_id, CoPDotAnnW.Ty.subst_id] at h'
  exact h'


/-- The root opening is a seal substitution from a table to itself: its path part is the identity,
so every anchor is its own image. -/
theorem sealSub_openRoot (Ξ : SealTab (s,x)) : SealSub ESub.openRoot Ξ Ξ where
  anchor := by
    intro l A m hm
    refine ⟨m, ?_, ?_, ?_⟩
    · rw [ESub.openRoot_paths, CoPDotAnnW.Path.subst_id]
      exact hm
    · rw [ESub.openRoot_paths, CoPDotAnnW.Ty.subst_id]
    · rw [ESub.openRoot_paths, CoPDotAnnW.Ty.subst_id]
  img := by
    intro y
    cases y <;> exact trivial


/-- **Backing of an opened seal.** -/
theorem backed_open {Ξ : SealTab (s,x)} {c : Co (s,x)} (h : c.Backed Ξ) :
    (c.esubst ESub.openRoot).Backed Ξ :=
  backed_esubst_co c (sealSub_openRoot Ξ) h


/-- **Rank of an opened seal.** -/
theorem below_open {n : Nat} {c : Co (s,x)} (h : coBelow n c) :
    coBelow n (c.esubst ESub.openRoot) := by
  refine coBelow_esubst c ESub.openRoot ?_ ?_ h
  · intro y
    cases y <;> exact trivial
  · intro p
    rw [ESub.openRoot_paths, CoPDotAnnW.Path.subst_id]


end SealPathsW

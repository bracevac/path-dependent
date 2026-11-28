import SealPaths.Rank

/-!
# Allocation of a root with seals at its literal locations, and the opening of a seal (GDOT-4;
changed for GDOT-13)

`SealedR Γ Ξ`, the store invariant with the rank: the accepted shape condition, `SealInv`,
`Ranked`, and a potential.  It implies `Sealed Γ Ξ`, the hypotheses of evaluation.

*Changed for GDOT-13.*  The new seals of an allocation were given per label, at the new root
variable.  They are now given per path and label, `N : Path (s,x) → Label → Option …`, and read
at the paths rooted at the new variable: the root itself and the literal locations under it.
`consTab_cases` replaces the accepted `consTab_there`.

* `SealedR.nil`: the empty store.
* **`SealedR.cons`, allocation.**  The store grows by one root, declared at `S`, with seals `N`
  for type members of the locations of that root.  Premises, all about the new entries:
  - `S` is a location type;
  - each anchor is a literal location of the extended context, and each seal is typed against
    the member's definition there, **over the extended context and at its lookup relation**;
  - each seal is backed by the **extended** table, so it may claim its own member by `dnS`;
  - each seal is below the level of the new root, the length of the old scope, whatever location
    of the new root it is at;
  - the seals of the new root are finitely many, in the form of **one** bound on the weight of
    all of them, at every location and label.
  Conclusion: the extended store satisfies `SealedR`.  The old seals are weakened: their anchor
  by `Loc.weaken`, their typing by `CTy.weaken` and `Joinable.lift_le`, their backing by
  `backed_rename_co`, their rank by `coBelow_rename_succ`, and their weight is unchanged
  (`coSize_rename`, `coCh_rename_succ`, `coCh_congr`), so the old potential still pays for them.
  The new potential is the old one below the new level and the old one plus the bound from it
  on.  The premises are about entries that are **already** typed, backed and ranked over the
  extended context and table, and the bound `hfin` is a premise.  This is not a theorem about
  running a literal, and it does not build a potential from `Ranked` alone
  (`LocSeals/Finite.lean` gets the bound from a finite list, and has a ranked table with no
  potential).
* **The root-only special case.**  `atRoot N`: seals at the new root variable only.
  `SealedR.consRoot`: the accepted statement of the allocation, as a corollary.
* `SealedR.consistent`: over a ranked store no typed and backed coercion has the type `⊤ <: ⊥`,
  **in every scope, the empty one included**.  `no_top_le_bot` asks a variable; here the store
  is extended by one root without seals and the coercion is weakened.
* **Opening at a root.**  A seal checked under the self binder of a root literal, at
  `(Γ, z :ˢ T)`, becomes a seal of the store at `(Γ, x : μ(z.T))` by the root opening
  `[z := unfold x]`:
  - `seal_open`: its typing, by the accepted substitution theorem at `SubTyped.openRoot`.  The
    types do not change, because the path part of the opening is the identity;
  - `backed_open`: its backing.  The path part of the opening is the identity, so every anchor
    is its own image (`sealSub_openRoot`);
  - `below_open`: its rank.  The image of the self has no projection and no fetch.
  The opening of a nested literal, where the self goes to a field path, is in
  `LocSeals/Opening.lean`.
-/

namespace SealPaths

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv)
open CoPDotAnn (PEv Co PTy CTy ESub)
open CoPDotEval
open CoPDotStore (ESub.openRoot ESub.openRoot_paths SubTyped.openRoot)

/-- The table of the extended store (GDOT-13: anchors at paths).  At a path rooted at the new
variable, the seals `N`; at a weakened path, the old seal, weakened.  `N` is read only at paths
rooted at the new variable. -/
def consTab (Ξ : SealTab s) (N : Path (s,x) → Label → Option (MemSeal (s,x))) : SealTab (s,x) :=
  fun l A =>
    match strengthen l with
    | none => N l A
    | some l₀ => (Ξ l₀ A).map fun m => m.rename Rename.succ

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
        · have h := CoPDotEval.SubInt.rename (Rename.succ (k := .var)) hcomp
          rw [CoPDotStore.Ty.substPath_rename] at h
          exact h
        · exact hcL.weaken (CoPDotStore.Joinable.lift_le Γ S) S
        · exact hcU.weaken (CoPDotStore.Joinable.lift_le Γ S) S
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

/-! ## The root-only special case

The accepted allocation had seals at the new root variable only, given by a function of the
label.  It is the instance of `consTab` and `SealedR.cons` at `atRoot N`. -/

/-- Seals at the new root variable only. -/
def atRoot (N : Label → Option (MemSeal (s,x))) : Path (s,x) → Label → Option (MemSeal (s,x))
  | .var .here, A => N A
  | _, _ => none

theorem atRoot_inv {N : Label → Option (MemSeal (s,x))} {l : Path (s,x)} {A : Label}
    {m : MemSeal (s,x)} (h : atRoot N l A = some m) : l = .var .here ∧ N A = some m := by
  cases l with
  | var y =>
      cases y with
      | here => exact ⟨rfl, h⟩
      | there y => cases h
  | sel p a => cases h

/-- **Allocation of a root with seals at the root variable**: the accepted statement, as a
corollary. -/
theorem SealedR.consRoot {Γ : Ctx s} {Ξ : SealTab s} (hS : SealedR Γ Ξ) {S : Ty s}
    (hSloc : LocTy S) {N : Label → Option (MemSeal (s,x))}
    (hty : ∀ A m, N A = some m → ∃ (R : Ty ((s,x),x)) (V : Ty (s,x)), S.weaken = .mu R ∧
        Comp (.typ A V V) (R.substPath (.var .here)) ∧
        CTy (Joinable (Γ.cons S)) (Γ.cons S) m.c m.L V ∧
        CTy (Joinable (Γ.cons S)) (Γ.cons S) m.d V m.U)
    (hbk : ∀ A m, N A = some m →
        m.c.Backed (consTab Ξ (atRoot N)) ∧ m.d.Backed (consTab Ξ (atRoot N)))
    (hrk : ∀ A m, N A = some m → coBelow s.length m.c ∧ coBelow s.length m.d)
    (hfin : ∀ φ : Nat → Nat, ∃ K, ∀ A m, N A = some m →
        coSize m.c + coSize m.d + coCh φ m.c + coCh φ m.d + 2 ≤ K) :
    SealedR (Γ.cons S) (consTab Ξ (atRoot N)) := by
  refine hS.cons hSloc ?_ ?_ ?_ ?_
  · intro l A m _ h
    obtain ⟨el, hN⟩ := atRoot_inv h
    subst el
    obtain ⟨R, V, hlook, hcomp, hcL, hcU⟩ := hty A m hN
    exact ⟨R, V, hlook ▸ Loc.var .here, hcomp, hcL, hcU⟩
  · intro l A m _ h
    exact hbk A m (atRoot_inv h).2
  · intro l A m _ h
    exact hrk A m (atRoot_inv h).2
  · intro φ
    obtain ⟨K, hK⟩ := hfin φ
    exact ⟨K, fun l A m _ h => hK A m (atRoot_inv h).2⟩

/-- **Consistency of a ranked store, in every scope.**  No variable is asked: the store is
extended by one root without seals, declared at a function type, and the coercion is weakened. -/
theorem SealedR.consistent {Γ : Ctx s} {Ξ : SealTab s} (hS : SealedR Γ Ξ) {c : Co s}
    (hb : c.Backed Ξ) : ¬ CTy (Joinable Γ) Γ c .top .bot := by
  intro hc
  have hS' : SealedR (Γ.cons (.all .top .top)) (consTab Ξ (fun _ _ => none)) :=
    hS.cons (S := .all .top .top) .all (N := fun _ _ => none) (fun _ _ _ _ h => by cases h)
      (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
      (fun _ => ⟨0, fun _ _ _ _ h => by cases h⟩)
  have hc' : CTy (Joinable (Γ.cons (.all .top .top))) (Γ.cons (.all .top .top)) c.weaken .top .bot :=
    hc.weaken (CoPDotStore.Joinable.lift_le Γ (.all .top .top)) (.all .top .top)
  exact no_top_le_bot hS'.sealed .here
    (backed_rename_co c (sealRen_succ_cons Ξ (fun _ _ => none)) hb) hc'

/-- The empty store is consistent. -/
theorem consistent_nil {c : Co ([] : Sig)} (hb : c.Backed SealTab.empty) :
    ¬ CTy (Joinable Ctx.nil) Ctx.nil c .top .bot :=
  SealedR.nil.consistent hb

/-! ## Opening a seal at its new root -/

/-- **Typing of an opened seal.**  A coercion typed under the self binder of the literal is typed
over the store, after the root opening.  The types are the same. -/
theorem seal_open {Γ : Ctx s} {T : Ty (s,x)} {c : Co (s,x)} {L V : Ty (s,x)}
    (h : CTy (Joinable Γ).lift (Γ.consSelf T) c L V) :
    CTy (Joinable (Γ.cons (.mu T))) (Γ.cons (.mu T)) (c.esubst ESub.openRoot) L V := by
  have h' := h.esubst (SubTyped.openRoot (CoPDotStore.Joinable.lift_le Γ (.mu T)) Γ T)
  rw [ESub.openRoot_paths, CoPDotAnn.Ty.subst_id, CoPDotAnn.Ty.subst_id] at h'
  exact h'

/-- The root opening is a seal substitution from a table to itself: its path part is the identity,
so every anchor is its own image. -/
theorem sealSub_openRoot (Ξ : SealTab (s,x)) : SealSub ESub.openRoot Ξ Ξ where
  anchor := by
    intro l A m hm
    refine ⟨m, ?_, ?_, ?_⟩
    · rw [ESub.openRoot_paths, CoPDotAnn.Path.subst_id]
      exact hm
    · rw [ESub.openRoot_paths, CoPDotAnn.Ty.subst_id]
    · rw [ESub.openRoot_paths, CoPDotAnn.Ty.subst_id]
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
    rw [ESub.openRoot_paths, CoPDotAnn.Path.subst_id]

end SealPaths

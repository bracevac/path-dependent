import SealPaths.Alloc
import CoPDotStore.Store

/-!
# Seal tables of a literal: entries, extension lemmas, the root conditions (GDOT-5; path-keyed
since GDOT-14; a file of its own since GDOT-15)

*Changed for GDOT-15.*  This is the first part of the accepted `SealStore/Static.lean`, with its
declarations unchanged: the table entry of a seal, the entries of a list of seals by label, the
conditions `SealsOk` on the seals of a root literal, the rank and the restriction on evidence
under a renaming, and **the table-extension lemmas** `SealRen.cons`, `SealSub.cons` at full paths
with their root instances `atRoot_ren`, `atRoot_sub`.  It is split off because the collection of
seal metadata (`NestedStore/Meta.lean`, `Collect.lean`, `Subst.lean`) uses these and backing of
terms (`SealStore/Static.lean`) now uses the collection: a sealed literal term carries the
metadata of its tree.  One lemma is new: `consTab_empty`.

* `e.mem`: the table entry of a seal `e`: its bounds, and its two coercions opened at the root
  (`[z := unfold x]`).  Backing reads the bounds only.
* `sealAt ss A`: the seal of the label `A` in a list; `sealTab ss`: the entries of a list, by
  label.
* `SealsOk ds ss`: the context-free conditions on the seals of a root literal (defined, coherent,
  the self the only evidence variable, ranked).  It is the root-only case of `NestedStore.MetaOk`.
* `SealRen.cons`, `SealSub.cons`: a renaming or substitution of the outer scope, lifted, relates
  the tables extended at the new variable, when the new entries correspond with renamed or
  substituted bounds.
* `sealTab_rename`, `sealTab_esubst`, `SealsOk.rename`, `SealsOk.esubst`: the root case under the
  operations.
-/

namespace CoPDotAnn

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotEval (SealTab MemSeal)
open CoPDotStore (ESub.openRoot)

/-- The table entry of a seal: its bounds, and its two coercions opened at the root. -/
def ASeal.mem (e : ASeal (s,x)) : MemSeal (s,x) :=
  ⟨e.L, e.U, e.c.esubst ESub.openRoot, e.d.esubst ESub.openRoot⟩

end CoPDotAnn

namespace SealStore

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval
open CoPDotStore (ESub.openRoot ESub.narrow ESub.narrow_paths)
open SealPaths

/-! ## Tables -/

/-- The seal of a label in a list: the first with that label. -/
def sealAt : List (ASeal s) → Label → Option (ASeal s)
  | [], _ => none
  | e :: ss, A => if e.A = A then some e else sealAt ss A

theorem sealAt_mem : ∀ {ss : List (ASeal s)} {A : Label} {e : ASeal s},
    sealAt ss A = some e → e ∈ ss ∧ e.A = A
  | [], _, _, h => nomatch h
  | e' :: ss, A, e, h => by
      by_cases hA : e'.A = A
      · have h' : (if e'.A = A then some e' else sealAt ss A) = some e := h
        rw [if_pos hA] at h'
        cases h'
        exact ⟨List.mem_cons_self, hA⟩
      · have h' : (if e'.A = A then some e' else sealAt ss A) = some e := h
        rw [if_neg hA] at h'
        obtain ⟨hm, hl⟩ := sealAt_mem h'
        exact ⟨List.mem_cons_of_mem _ hm, hl⟩

/-- Reading commutes with a map that keeps labels. -/
theorem sealAt_map {f : ASeal s₁ → ASeal s₂} (hf : ∀ e, (f e).A = e.A) :
    ∀ (ss : List (ASeal s₁)) (A : Label), sealAt (ss.map f) A = (sealAt ss A).map f
  | [], _ => rfl
  | e :: ss, A => by
      show (if (f e).A = A then some (f e) else sealAt (ss.map f) A)
        = (if e.A = A then some e else sealAt ss A).map f
      rw [hf e, sealAt_map hf ss A]
      by_cases hA : e.A = A
      · rw [if_pos hA, if_pos hA]; rfl
      · rw [if_neg hA, if_neg hA]

/-- The entries of a list of seals, by label. -/
def sealTab (ss : List (ASeal (s,x))) : Label → Option (MemSeal (s,x)) :=
  fun A => (sealAt ss A).map ASeal.mem

theorem sealTab_some {ss : List (ASeal (s,x))} {A : Label} {m : MemSeal (s,x)}
    (h : sealTab ss A = some m) : ∃ e, sealAt ss A = some e ∧ m = e.mem := by
  have h' : (sealAt ss A).map ASeal.mem = some m := h
  cases h₀ : sealAt ss A with
  | none => rw [h₀] at h'; cases h'
  | some e =>
      rw [h₀] at h'
      exact ⟨e, rfl, (Option.some.inj h').symm⟩

theorem sealTab_of {ss : List (ASeal (s,x))} {A : Label} {e : ASeal (s,x)}
    (h : sealAt ss A = some e) : sealTab ss A = some e.mem := by
  show (sealAt ss A).map ASeal.mem = _
  rw [h]
  rfl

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

/-! ## The conditions on the seals of a literal -/

/-- The context-free conditions on the seals `ss` of a literal with definitions `ds`. -/
structure SealsOk {s : Sig} (ds : ADefs (s,x)) (ss : List (ASeal (s,x))) : Prop where
  /-- each seal names a type member defined in `ds`, with the definition it records -/
  defined : ∀ e, e ∈ ss → CoPDotStore.ADefs.get? ds e.A = some (.typ e.A e.V)
  /-- lookup coherence: each entry is the one found at its label.  It does not say that the
  labels are distinct: an entry may be repeated -/
  coherent : ∀ e, e ∈ ss → sealAt ss e.A = some e
  /-- the self is the only variable that occurs as evidence -/
  selfOnly : ∀ e, e ∈ ss → SelfOnly e.c ∧ SelfOnly e.d
  /-- the two coercions are below the level of the self -/
  ranked : ∀ e, e ∈ ss → coBelow s.length e.c ∧ coBelow s.length e.d

/-- **Entries at the same label are equal.**  This is what the proofs use of `coherent`. -/
theorem SealsOk.same_label {s : Sig} {ds : ADefs (s,x)} {ss : List (ASeal (s,x))}
    (h : SealsOk ds ss) {e₁ e₂ : ASeal (s,x)} (h₁ : e₁ ∈ ss) (h₂ : e₂ ∈ ss) (hA : e₁.A = e₂.A) :
    e₁ = e₂ := by
  have a₁ := h.coherent e₁ h₁
  have a₂ := h.coherent e₂ h₂
  rw [hA] at a₁
  exact Option.some.inj (a₁.symm.trans a₂)

/-- The table extended by no entry at any path is the lifted table (GDOT-15). -/
theorem consTab_empty (Ξ : SealTab s) : consTab Ξ (fun _ _ => none) = Ξ.lift := by
  have e : (atRoot (fun _ => none) : Path (s,x) → Label → Option (MemSeal (s,x)))
      = (fun _ _ => none) := by
    funext l A
    cases l with
    | var y => cases y <;> rfl
    | sel p a => rfl
  rw [← e, consTab_none]

/-! ## The rank and the restriction on evidence variables, under a renaming -/

mutual
theorem evBelow_rename {n m : Nat} : ∀ {s₁ s₂ : Sig} (P : PEv s₁) (ρ : Rename s₁ s₂),
    (∀ y : BVar s₁ .var, lvl y < n → lvl (ρ.var y) < m) → evBelow n P → evBelow m (P.rename ρ)
  | _, _, .var _, _, _, _ => trivial
  | _, _, .sel P _, ρ, hρ, h => evBelow_rename P ρ hρ h
  | _, _, .fldI _ _ Q, ρ, hρ, h => evBelow_rename Q ρ hρ h
  | _, _, .sngl P Q, ρ, hρ, h => ⟨evBelow_rename P ρ hρ h.1, evBelow_rename Q ρ hρ h.2⟩
  | _, _, .selS P _ Q, ρ, hρ, h => ⟨evBelow_rename P ρ hρ h.1, evBelow_rename Q ρ hρ h.2⟩
  | _, _, .fold _ P, ρ, hρ, h => evBelow_rename P ρ hρ h
  | _, _, .unfold P, ρ, hρ, h => evBelow_rename P ρ hρ h
  | _, _, .both P Q, ρ, hρ, h => ⟨evBelow_rename P ρ hρ h.1, evBelow_rename Q ρ hρ h.2⟩
  | _, _, .cast P c, ρ, hρ, h => ⟨evBelow_rename P ρ hρ h.1, coBelow_rename c ρ hρ h.2⟩
  | _, _, .sld p _ _ _, ρ, hρ, h => by
      show lvl (p.rename ρ).root < m
      rw [CoPDotEval.Path.root_rename]
      exact hρ _ h
theorem coBelow_rename {n m : Nat} : ∀ {s₁ s₂ : Sig} (c : Co s₁) (ρ : Rename s₁ s₂),
    (∀ y : BVar s₁ .var, lvl y < n → lvl (ρ.var y) < m) → coBelow n c → coBelow m (c.rename ρ)
  | _, _, .id, _, _, _ => trivial
  | _, _, .top, _, _, _ => trivial
  | _, _, .bot, _, _, _ => trivial
  | _, _, .seq c d, ρ, hρ, h => ⟨coBelow_rename c ρ hρ h.1, coBelow_rename d ρ hρ h.2⟩
  | _, _, .p1, _, _, _ => trivial
  | _, _, .p2, _, _, _ => trivial
  | _, _, .pair c d, ρ, hρ, h => ⟨coBelow_rename c ρ hρ h.1, coBelow_rename d ρ hρ h.2⟩
  | _, _, .fld _ c, ρ, hρ, h => coBelow_rename c ρ hρ h
  | _, _, .typ _ c d, ρ, hρ, h => ⟨coBelow_rename c ρ hρ h.1, coBelow_rename d ρ hρ h.2⟩
  | _, _, .all _ _, _, _, h => h.elim
  | _, _, .dn R _, ρ, hρ, h => evBelow_rename R ρ hρ h
  | _, _, .up R _, ρ, hρ, h => by
      refine ⟨?_, evBelow_rename R ρ hρ h.2⟩
      show lvl (R.rename ρ).path.root < m
      rw [PEv.path_rename, CoPDotEval.Path.root_rename]
      exact hρ _ h.1
  | _, _, .rp P Q _, ρ, hρ, h => ⟨evBelow_rename P ρ hρ h.1, evBelow_rename Q ρ hρ h.2⟩
  | _, _, .rq P Q _, ρ, hρ, h => ⟨evBelow_rename P ρ hρ h.1, evBelow_rename Q ρ hρ h.2⟩
  | _, _, .mu _, _, _, h => h.elim
  | _, _, .dnS _ _ _, _, _, _ => trivial
end

/-- The rank at the level of the self is kept by every renaming of the outer variables. -/
theorem coBelow_rename_lift {s₁ s₂ : Sig} (ρ : Rename s₁ s₂) {c : Co (s₁,x)}
    (h : coBelow s₁.length c) : coBelow s₂.length (c.rename (ρ.lift (k := .var))) := by
  refine coBelow_rename c ρ.lift ?_ h
  intro y hy
  cases y with
  | here => exact absurd hy (Nat.lt_irrefl _)
  | there u =>
      have h' := lvl_lt (ρ.var u)
      exact h'

mutual
theorem evAvoids_rename_occ : ∀ {s₁ s₂ : Sig} (P : PEv s₁) (ρ : Rename s₁ s₂)
    (z' : BVar s₂ .var), (∀ y, P.Avoids y ∨ ρ.var y ≠ z') → (P.rename ρ).Avoids z'
  | _, _, .var y, _, _, hi => (hi y).elim (fun h => (h rfl).elim) id
  | _, _, .sel P _, ρ, z', hi => evAvoids_rename_occ P ρ z' hi
  | _, _, .fldI _ _ Q, ρ, z', hi => evAvoids_rename_occ Q ρ z' hi
  | _, _, .sngl P Q, ρ, z', hi =>
      ⟨evAvoids_rename_occ P ρ z' (fun y => (hi y).imp_left (·.1)),
        evAvoids_rename_occ Q ρ z' (fun y => (hi y).imp_left (·.2))⟩
  | _, _, .selS P _ Q, ρ, z', hi =>
      ⟨evAvoids_rename_occ P ρ z' (fun y => (hi y).imp_left (·.1)),
        evAvoids_rename_occ Q ρ z' (fun y => (hi y).imp_left (·.2))⟩
  | _, _, .fold _ P, ρ, z', hi => evAvoids_rename_occ P ρ z' hi
  | _, _, .unfold P, ρ, z', hi => evAvoids_rename_occ P ρ z' hi
  | _, _, .both P Q, ρ, z', hi =>
      ⟨evAvoids_rename_occ P ρ z' (fun y => (hi y).imp_left (·.1)),
        evAvoids_rename_occ Q ρ z' (fun y => (hi y).imp_left (·.2))⟩
  | _, _, .cast P c, ρ, z', hi =>
      ⟨evAvoids_rename_occ P ρ z' (fun y => (hi y).imp_left (·.1)),
        coAvoids_rename_occ c ρ z' (fun y => (hi y).imp_left (·.2))⟩
  | _, _, .sld _ _ _ _, _, _, _ => trivial
theorem coAvoids_rename_occ : ∀ {s₁ s₂ : Sig} (c : Co s₁) (ρ : Rename s₁ s₂)
    (z' : BVar s₂ .var), (∀ y, c.Avoids y ∨ ρ.var y ≠ z') → (c.rename ρ).Avoids z'
  | _, _, .id, _, _, _ => trivial
  | _, _, .top, _, _, _ => trivial
  | _, _, .bot, _, _, _ => trivial
  | _, _, .seq c d, ρ, z', hi =>
      ⟨coAvoids_rename_occ c ρ z' (fun y => (hi y).imp_left (·.1)),
        coAvoids_rename_occ d ρ z' (fun y => (hi y).imp_left (·.2))⟩
  | _, _, .p1, _, _, _ => trivial
  | _, _, .p2, _, _, _ => trivial
  | _, _, .pair c d, ρ, z', hi =>
      ⟨coAvoids_rename_occ c ρ z' (fun y => (hi y).imp_left (·.1)),
        coAvoids_rename_occ d ρ z' (fun y => (hi y).imp_left (·.2))⟩
  | _, _, .fld _ c, ρ, z', hi => coAvoids_rename_occ c ρ z' hi
  | _, _, .typ _ c d, ρ, z', hi =>
      ⟨coAvoids_rename_occ c ρ z' (fun y => (hi y).imp_left (·.1)),
        coAvoids_rename_occ d ρ z' (fun y => (hi y).imp_left (·.2))⟩
  | _, _, .all c d, ρ, z', hi =>
      ⟨coAvoids_rename_occ c ρ z' (fun y => (hi y).imp_left (·.1)),
        coAvoids_rename_occ d ρ.lift (.there z') (fun y => by
          cases y with
          | here => exact .inr (fun e => nomatch e)
          | there y => exact (hi y).imp (fun h => h.2) (fun h e => h (by injection e)))⟩
  | _, _, .dn R _, ρ, z', hi => evAvoids_rename_occ R ρ z' hi
  | _, _, .up R _, ρ, z', hi => evAvoids_rename_occ R ρ z' hi
  | _, _, .rp P Q _, ρ, z', hi =>
      ⟨evAvoids_rename_occ P ρ z' (fun y => (hi y).imp_left (·.1)),
        evAvoids_rename_occ Q ρ z' (fun y => (hi y).imp_left (·.2))⟩
  | _, _, .rq P Q _, ρ, z', hi =>
      ⟨evAvoids_rename_occ P ρ z' (fun y => (hi y).imp_left (·.1)),
        evAvoids_rename_occ Q ρ z' (fun y => (hi y).imp_left (·.2))⟩
  | _, _, .mu c, ρ, z', hi =>
      coAvoids_rename_occ c ρ.lift (.there z') (fun y => by
        cases y with
        | here => exact .inr (fun e => nomatch e)
        | there y => exact (hi y).imp (fun h => h) (fun h e => h (by injection e)))
  | _, _, .dnS _ _ _, _, _, _ => trivial
end

/-- Being self-only is kept by every renaming of the outer variables. -/
theorem selfOnly_rename_lift {s₁ s₂ : Sig} (ρ : Rename s₁ s₂) {c : Co (s₁,x)} (h : SelfOnly c) :
    SelfOnly (c.rename (ρ.lift (k := .var))) := by
  intro v
  refine coAvoids_rename_occ c ρ.lift (.there v) ?_
  intro y
  cases y with
  | here => exact .inr (fun e => nomatch e)
  | there u => exact .inl (h u)

/-! ## The table-extension lemmas -/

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
      rw [CoPDotEval.Path.root_rename, hr]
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
      exact (CoPDotStore.Ty.weaken_rename_lift m₀.L ρ).symm
    · show m'.U.rename Rename.succ = (m₀.U.rename Rename.succ).rename ρ.lift
      rw [eU]
      exact (CoPDotStore.Ty.weaken_rename_lift m₀.U ρ).symm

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
        rw [CoPDotEval.Path.root_subst, hr]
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
        exact (CoPDotStore.Ty.weaken_subst_lift m₀.L θ.paths).symm
      · show m'.U.rename Rename.succ = (m₀.U.rename Rename.succ).subst θ.lift.paths
        rw [eU, ESub.lift_paths]
        exact (CoPDotStore.Ty.weaken_subst_lift m₀.U θ.paths).symm
  img := by
    intro y
    cases y with
    | here => exact trivial
    | there y => exact backed_rename_ev _ (sealRen_succ_cons Ξ₂ N₂) (h.img y)

/-- The correspondence of root entries under a renaming, as a correspondence of the tables at the
root variable (GDOT-14). -/
theorem atRoot_ren {ρ : Rename s₁ s₂} {N₁ : Label → Option (MemSeal (s₁,x))}
    {N₂ : Label → Option (MemSeal (s₂,x))}
    (hN : ∀ A m, N₁ A = some m → ∃ m', N₂ A = some m' ∧
      m'.L = m.L.rename (ρ.lift (k := .var)) ∧ m'.U = m.U.rename (ρ.lift (k := .var))) :
    ∀ l A m, l.root = .here → atRoot N₁ l A = some m →
      ∃ m', atRoot N₂ (l.rename (ρ.lift (k := .var))) A = some m' ∧
        m'.L = m.L.rename (ρ.lift (k := .var)) ∧ m'.U = m.U.rename (ρ.lift (k := .var)) := by
  intro l A m _ h
  obtain ⟨rfl, h'⟩ := atRoot_inv h
  exact hN A m h'

/-- The same under a substitution. -/
theorem atRoot_sub {θ : ESub s₁ s₂} {N₁ : Label → Option (MemSeal (s₁,x))}
    {N₂ : Label → Option (MemSeal (s₂,x))}
    (hN : ∀ A m, N₁ A = some m → ∃ m', N₂ A = some m' ∧
      m'.L = m.L.subst θ.lift.paths ∧ m'.U = m.U.subst θ.lift.paths) :
    ∀ l A m, l.root = .here → atRoot N₁ l A = some m →
      ∃ m', atRoot N₂ (l.subst θ.lift.paths) A = some m' ∧
        m'.L = m.L.subst θ.lift.paths ∧ m'.U = m.U.subst θ.lift.paths := by
  intro l A m _ h
  obtain ⟨rfl, h'⟩ := atRoot_inv h
  exact hN A m h'

/-! ## The entries of renamed and substituted seals -/

theorem sealTab_rename (ρ : Rename s₁ s₂) (ss : List (ASeal (s₁,x))) :
    ∀ A m, sealTab ss A = some m →
      ∃ m', sealTab (ss.map (·.rename (ρ.lift (k := .var)))) A = some m' ∧
        m'.L = m.L.rename (ρ.lift (k := .var)) ∧ m'.U = m.U.rename (ρ.lift (k := .var)) := by
  intro A m h
  obtain ⟨e, he, rfl⟩ := sealTab_some h
  refine ⟨(e.rename ρ.lift).mem, sealTab_of ?_, rfl, rfl⟩
  rw [sealAt_map (f := (·.rename (ρ.lift (k := .var)))) (fun _ => rfl), he]
  rfl

theorem sealTab_esubst (θ : ESub s₁ s₂) (ss : List (ASeal (s₁,x))) :
    ∀ A m, sealTab ss A = some m →
      ∃ m', sealTab (ss.map (·.esubst θ.lift)) A = some m' ∧
        m'.L = m.L.subst θ.lift.paths ∧ m'.U = m.U.subst θ.lift.paths := by
  intro A m h
  obtain ⟨e, he, rfl⟩ := sealTab_some h
  refine ⟨(e.esubst θ.lift).mem, sealTab_of ?_, rfl, rfl⟩
  rw [sealAt_map (f := (·.esubst θ.lift)) (fun _ => rfl), he]
  rfl

/-! ## The conditions on seals are kept -/

/-- By every renaming of the outer variables. -/
theorem SealsOk.rename {ds : ADefs (s₁,x)} {ss : List (ASeal (s₁,x))} (h : SealsOk ds ss)
    (ρ : Rename s₁ s₂) :
    SealsOk (ds.rename ρ.lift) (ss.map (·.rename (ρ.lift (k := .var)))) where
  defined := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    show CoPDotStore.ADefs.get? (ds.rename ρ.lift) e.A = _
    rw [CoPDotStore.ADefs.get?_rename, h.defined e he]
    rfl
  coherent := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    show sealAt (ss.map (·.rename ρ.lift)) e.A = _
    rw [sealAt_map (f := (·.rename (ρ.lift (k := .var)))) (fun _ => rfl), h.coherent e he]
    rfl
  selfOnly := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    exact ⟨selfOnly_rename_lift ρ (h.selfOnly e he).1, selfOnly_rename_lift ρ (h.selfOnly e he).2⟩
  ranked := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    exact ⟨coBelow_rename_lift ρ (h.ranked e he).1, coBelow_rename_lift ρ (h.ranked e he).2⟩

/-- **By every substitution of the outer variables**, with no hypothesis on it.  The rank and the
restriction on evidence variables are the accepted `coBelow_esubst_lift` and
`selfOnly_esubst_lift`. -/
theorem SealsOk.esubst {ds : ADefs (s₁,x)} {ss : List (ASeal (s₁,x))} (h : SealsOk ds ss)
    (θ : ESub s₁ s₂) : SealsOk (ds.esubst θ.lift) (ss.map (·.esubst θ.lift)) where
  defined := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    show CoPDotStore.ADefs.get? (ds.esubst θ.lift) e.A = _
    rw [CoPDotStore.ADefs.get?_esubst, h.defined e he]
    rfl
  coherent := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    show sealAt (ss.map (·.esubst θ.lift)) e.A = _
    rw [sealAt_map (f := (·.esubst θ.lift)) (fun _ => rfl), h.coherent e he]
    rfl
  selfOnly := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    exact ⟨selfOnly_esubst_lift θ (h.selfOnly e he).1, selfOnly_esubst_lift θ (h.selfOnly e he).2⟩
  ranked := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    exact ⟨coBelow_esubst_lift θ (h.selfOnly e he).1 (h.ranked e he).1,
      coBelow_esubst_lift θ (h.selfOnly e he).2 (h.ranked e he).2⟩

end SealStore

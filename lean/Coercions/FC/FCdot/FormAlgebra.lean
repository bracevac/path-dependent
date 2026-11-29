import Coercions.FC.FCdot.FormTyping
import Coercions.FC.FCdot.Preservation

/-!
# The algebra of typed forms: composition, application, fuel

Three facts about forms that the canonical-forms theorem consumes.

* *Composition.*  `Form.combine` of two typed forms is a typed form
  (`Form.combine_typed`); composing object forms substitutes the first
  form's templates into the second (`EntriesTyped.through`).  The chain
  of casts composes the same way (`ChainTyped.combine`), and plain typedness
  lifts to the opened shapes at any root (`FormTyped.atRoot`).
* *Application.*  Applying a typed form to the typed view of an atom gives
  the typed view of the target (`viewThrough_typed`, `entriesAt_typed`).
* *Fuel.*  Every function of the normalizer is monotone in its fuel, so a
  result found with fuel `n` is found with every larger fuel, and two
  successful runs agree (`hnf_le`, `view_le`, ..., `hnf_det`).

Composition is proved by induction on form size. The canonical-forms
proof uses this algebra to normalize evidence over a typed store.
-/

namespace FCdot

/-! ## A self-cast substitution between opaque binders

`Form.combine` on two function forms retypes the first codomain evidence
under the *second* source's domain binder, by casting the binder through the
composite domain evidence.  `Subst.Typed.selfCast` (`Preservation.lean`)
does this for a transparent target binder; the version needed here has an
opaque one. -/

theorem Subst.Typed.selfCastOpaque {s : Sig} {Γ : Ctx s} {S₀ T : Ty s} {E : LeCo s}
    (hE : Γ ⊢ E : S₀ ≤ T) :
    Subst.Typed (Γ.cons (.opaque T)) (Subst.selfCast E↑) (Γ.cons (.opaque S₀)) where
  var := by
    intro y
    cases y with
    | here =>
        show Atom.HasType (Γ.cons (.opaque S₀)) (.cast (.var .here) E↑)
          (((Γ.cons (.opaque T)).lookupTy .here).rename (Subst.selfCast E↑).root)
        have hE' : (Γ.cons (.opaque S₀)) ⊢ E↑ : S₀↑ ≤ T↑ :=
          hE.weaken _
        have hvar : (Γ.cons (.opaque S₀)) ⊢ₐ .var .here : S₀↑ := by
          simpa [Binding.ty] using
            Atom.HasType.var (Γ := Γ.cons (.opaque S₀)) (x := .here)
        simpa [Binding.ty] using Atom.HasType.cast hvar hE'
    | there z =>
        show Atom.HasType (Γ.cons (.opaque S₀)) (.var (.there z))
          (((Γ.cons (.opaque T)).lookupTy (.there z)).rename (Subst.selfCast E↑).root)
        simpa using Atom.HasType.var (Γ := Γ.cons (.opaque S₀)) (x := .there z)
  ty := by
    intro y ht
    cases y with
    | here => simp at ht
    | there z => simp
  transparent := by
    intro y ht
    cases y with
    | here => simp at ht
    | there z => simpa using (Ctx.isTransparent_there Γ _ z).mp ht
  def_ := by
    intro y l W hW
    cases y with
    | here => simp at hW
    | there z =>
        rw [Ctx.lookupDef_there] at hW
        simpa using hW
  fields := by
    intro y Fs hFs
    cases y with
    | here => simp at hFs
    | there z =>
        rw [Ctx.lookupFields_there] at hFs
        simpa using hFs

section
variable {σ : Store s} {Γ : Ctx s}

/-! ## Typedness depends on an endpoint only through its shape -/

mutual

theorem FormTyped.srcRes {s : Sig} {Γ : Ctx s} {ρ : Option (BVar s .var)} {F : Form s}
    {S S' T : Ty s} (h : Γ.resolveAt? ρ S = Γ.resolveAt? ρ S') (hF : FormTyped Γ ρ F S' T) :
    FormTyped Γ ρ F S T := by
  match hF with
  | .bot hS => exact .bot (h.trans hS)
  | .top hT => exact .top hT
  | .id hres => exact .id (h.trans hres)
  | .pi hS hT hd hc => exact .pi (h.trans hS) hT hd hc
  | .obj hS hT hEs => exact .obj (h.trans hS) hT hEs
  | .bnd hS hAt hF' => exact .bnd (h.trans hS) hAt hF'
  | .into hT hB => exact .into hT (BndsTyped.srcRes h hB)

theorem BndsTyped.srcRes {s : Sig} {Γ : Ctx s} {ρ : Option (BVar s .var)} {S S' : Ty s}
    {Es : FreeEntries s} {Tel : Telescope (s,x)}
    (h : Γ.resolveAt? ρ S = Γ.resolveAt? ρ S') (hB : BndsTyped Γ ρ S' Es Tel) :
    BndsTyped Γ ρ S Es Tel := by
  match hB with
  | .nil => exact .nil
  | .cons hB' hF => exact .cons (BndsTyped.srcRes h hB') (FormTyped.srcRes h hF)
  | .thru hB' hH hM hE => exact .thru (BndsTyped.srcRes h hB') (FormTyped.srcRes h hH) hM hE

end

theorem FormTyped.tgtRes {s : Sig} {Γ : Ctx s} {ρ : Option (BVar s .var)} {F : Form s}
    {S T T' : Ty s} (h : Γ.resolveAt? ρ T' = Γ.resolveAt? ρ T) (hF : FormTyped Γ ρ F S T') :
    FormTyped Γ ρ F S T := by
  match hF with
  | .bot hS => exact .bot hS
  | .top hT => exact .top (h.symm.trans hT)
  | .id hres => exact .id (hres.trans h)
  | .pi hS hT hd hc => exact .pi hS (h.symm.trans hT) hd hc
  | .obj hS hT hEs => exact .obj hS (h.symm.trans hT) hEs
  | .bnd hS hAt hF' => exact .bnd hS hAt (FormTyped.tgtRes h hF')
  | .into hT hB => exact .into (h.symm.trans hT) hB

theorem ChainTyped.srcRes {r : BVar s .var} {F : Form s} {S S' T : Ty s}
    (h : Γ.resolveAt r S = Γ.resolveAt r S') (hF : Γ ⊨[r] F : S' ≤ T) : Γ ⊨[r] F : S ≤ T :=
  FormTyped.srcRes (by simpa using h) hF

theorem ChainTyped.tgtRes {r : BVar s .var} {F : Form s} {S T T' : Ty s}
    (h : Γ.resolveAt r T' = Γ.resolveAt r T) (hF : Γ ⊨[r] F : S ≤ T') : Γ ⊨[r] F : S ≤ T :=
  FormTyped.tgtRes (by simpa using h) hF

/-! ## Opening a telescope at a root

Typedness of entries is stable under opening both telescopes at a root: a
closed side stays closed, and holes follow the renaming. -/

theorem Ty.weaken_inj {A B : Ty s} (h : (A.weaken (k := .var)) = B.weaken) : A = B :=
  Ty.rename_inj _ _ _ Rename.succ_injective h

theorem SideTyped.open (r : BVar s .var) {F : Form s} {S X : Ty (s,x)}
    (h : SideTyped Γ F S X) : SideTyped Γ F ((S⟦r⟧)↑) ((X⟦r⟧)↑) := by
  cases h with
  | id => exact .id
  | closed hF => rw [Ty.weaken_substVar, Ty.weaken_substVar]; exact .closed hF

theorem Telescope.HoleAt.open (r : BVar s .var) {Tel : Telescope (s,x)} {h : Hole}
    {X Y : Ty (s,x)} (hh : Tel.HoleAt h X Y) :
    ((Tel⟦r⟧)↑).HoleAt h ((X⟦r⟧)↑) ((Y⟦r⟧)↑) := by
  cases hh with
  | le hAt => exact .le ((hAt.rename _).rename _)
  | eq hAt => exact .eq ((hAt.rename _).rename _)
  | eqSym hAt => exact .eqSym ((hAt.rename _).rename _)

/-! ## Plain typedness gives typedness at the shapes opened at any root

The opened shape of an endpoint is a non-name type determined by the plain
shape, and resolution is the identity on it. -/

mutual

theorem FormTyped.atRoot {s : Sig} {Γ : Ctx s} {F : Form s} {S T : Ty s} (r : BVar s .var)
    (h : Γ ⊨ F : S ≤ T) : Γ ⊨[r] F : S ≤ T := by
  match h with
  | .bot hS => exact .bot (Ctx.resolveAt_of_resolve r hS)
  | .top hT => exact .top (Ctx.resolveAt_of_resolve r hT)
  | .id hres => exact .id (Ctx.resolveAt_of_resolve r hres)
  | .pi hS hT hd hc =>
      exact .pi (Ctx.resolveAt_of_resolve r hS) (Ctx.resolveAt_of_resolve r hT) hd hc
  | .obj hS hT hEs =>
      exact .obj (Ctx.resolveAt_of_resolve r hS) (Ctx.resolveAt_of_resolve r hT)
        (EntriesTyped.atRoot r hEs)
  | .bnd (T := T') (Tel := Tel) (i := i) hS hAt hF' =>
      refine .bnd (Ctx.resolveAt_of_resolve r hS) ?_ (FormTyped.atRoot r hF')
      have h1 : Telescope.At (Tel⟦r⟧) i ((⊑ T'↑ : Proposition (s,x))⟦r⟧) :=
        hAt.rename (Rename.subst r)
      rw [show ((⊑ T'↑ : Proposition (s,x))⟦r⟧) = ⊑ T' from by
        simp [Proposition.substVar_bnd]] at h1
      exact h1.weaken
  | .into hT hB =>
      exact .into (Ctx.resolveAt_of_resolve r hT) (BndsTyped.atRoot r hB)

theorem EntriesTyped.atRoot {s : Sig} {Γ : Ctx s} (r : BVar s .var)
    {Tel₁ Tel₂ : Telescope (s,x)} {Es : Entries s} (h : Γ ⊨ Es : Tel₁ ⇒ Tel₂) :
    EntriesTyped Γ (some r) ((Tel₁⟦r⟧)↑) Es ((Tel₂⟦r⟧)↑) := by
  match h with
  | .nil => exact .nil
  | .le h' hh hpre hpost =>
      simp only [Telescope.substVar_cons, Telescope.weaken_cons, Proposition.substVar_le,
        Proposition.weaken_le]
      exact .le (EntriesTyped.atRoot r h') (hh.open r) (hpre.open r) (hpost.open r)
  | .trans h' hpre hl hr hpost =>
      simp only [Telescope.substVar_cons, Telescope.weaken_cons, Proposition.substVar_le,
        Proposition.weaken_le]
      exact .trans (EntriesTyped.atRoot r h') (hpre.open r)
        (EntryTyped.atRoot r hl) (EntryTyped.atRoot r hr) (hpost.open r)
  | .eq h' hAt =>
      simp only [Telescope.substVar_cons, Telescope.weaken_cons, Proposition.substVar_eq,
        Proposition.weaken_eq]
      exact .eq (EntriesTyped.atRoot r h') ((hAt.rename _).rename _)
  | .eqSym h' hAt =>
      simp only [Telescope.substVar_cons, Telescope.weaken_cons, Proposition.substVar_eq,
        Proposition.weaken_eq]
      exact .eqSym (EntriesTyped.atRoot r h') ((hAt.rename _).rename _)
  | .has h' hAt =>
      simp only [Telescope.substVar_cons, Telescope.weaken_cons, Proposition.substVar_has,
        Proposition.weaken_has]
      exact .has (EntriesTyped.atRoot r h') ((hAt.rename _).rename _)
  | .bnd (Tel₁ := Tel₁) h' hG =>
      simp only [Telescope.substVar_cons, Telescope.weaken_cons, Proposition.substVar_bnd,
        Proposition.weaken_bnd, Ty.weaken_substVar]
      refine .bnd (EntriesTyped.atRoot r h') ?_
      refine FormTyped.srcRes ?_ (FormTyped.atRoot r hG)
      simp
  | .bndId (X := X) (Tel₁ := Tel₁) (j := j) h' hAt =>
      simp only [Telescope.substVar_cons, Telescope.weaken_cons, Proposition.substVar_bnd,
        Proposition.weaken_bnd]
      refine .bndId (EntriesTyped.atRoot r h') ?_
      have h1 : Telescope.At (Tel₁⟦r⟧) j ((⊑ X : Proposition (s,x))⟦r⟧) :=
        hAt.rename (Rename.subst r)
      exact h1.weaken

theorem BndsTyped.atRoot {s : Sig} {Γ : Ctx s} (r : BVar s .var) {S : Ty s} {Es : FreeEntries s}
    {Tel : Telescope (s,x)} (h : BndsTyped Γ none S Es Tel) :
    BndsTyped Γ (some r) S Es ((Tel⟦r⟧)↑) := by
  match h with
  | .nil => exact .nil
  | .cons h' hF =>
      simp only [Telescope.substVar_cons, Telescope.weaken_cons, Proposition.substVar_bnd,
        Proposition.weaken_bnd, Ty.weaken_substVar]
      exact .cons (BndsTyped.atRoot r h') (FormTyped.atRoot r hF)
  | .thru (M := M) (TelM := TelM) h' hH hM hE =>
      simp only [Telescope.substVar_cons, Telescope.weaken_cons]
      exact .thru (BndsTyped.atRoot r h') (FormTyped.atRoot r hH)
        (Ctx.resolveAt_of_resolve r hM) (EntryTyped.atRoot r hE)

theorem EntryTyped.atRoot {s : Sig} {Γ : Ctx s} (r : BVar s .var) {Tel₁ : Telescope (s,x)}
    {E : LocalEntry s} {P : Proposition (s,x)} (h : EntryTyped Γ none Tel₁ E P) :
    EntryTyped Γ (some r) ((Tel₁⟦r⟧)↑) E ((P⟦r⟧)↑) := by
  match h with
  | .le hh hpre hpost =>
      simp only [Proposition.substVar_le, Proposition.weaken_le]
      exact .le (hh.open r) (hpre.open r) (hpost.open r)
  | .trans hpre hl hr hpost =>
      simp only [Proposition.substVar_le, Proposition.weaken_le]
      exact .trans (hpre.open r) (EntryTyped.atRoot r hl) (EntryTyped.atRoot r hr)
        (hpost.open r)
  | .eq hAt =>
      simp only [Proposition.substVar_eq, Proposition.weaken_eq]
      exact .eq ((hAt.rename _).rename _)
  | .eqSym hAt =>
      simp only [Proposition.substVar_eq, Proposition.weaken_eq]
      exact .eqSym ((hAt.rename _).rename _)
  | .has hAt =>
      simp only [Proposition.substVar_has, Proposition.weaken_has]
      exact .has ((hAt.rename _).rename _)
  | .bnd (Tel₁ := Tel₁) hG =>
      simp only [Proposition.substVar_bnd, Proposition.weaken_bnd, Ty.weaken_substVar]
      match hG with
      | .bnd (T := U) (Tel := Tel) (i := j) hS hAt hId =>
          cases hId with
          | id hres =>
              refine .bnd (.bnd (Tel := (Tel⟦r⟧)↑) ?_ ?_
                (.id (Ctx.resolveAt_of_resolve r hres)))
              · simpa [Ctx.resolveAt] using Ctx.resolveAt_of_resolve r hS
              · have h1 : Telescope.At (Tel⟦r⟧) j ((⊑ U↑ : Proposition (s,x))⟦r⟧) :=
                  hAt.rename (Rename.subst r)
                simpa [Proposition.substVar_bnd] using h1.weaken
  | .bndId (X := X) (j := j) hAt =>
      simp only [Proposition.substVar_bnd, Proposition.weaken_bnd]
      refine .bndId ?_
      have h1 : Telescope.At (Tel₁⟦r⟧) j ((⊑ X : Proposition (s,x))⟦r⟧) :=
        hAt.rename (Rename.subst r)
      exact h1.weaken

end

/-- Entries typed plainly are typed at the opened telescopes. -/
theorem EntriesTyped.open (r : BVar s .var) {Tel₁ Tel₂ : Telescope (s,x)} {Es : Entries s}
    (h : Γ ⊨ Es : Tel₁ ⇒ Tel₂) : EntriesTyped Γ (some r) ((Tel₁⟦r⟧)↑) Es ((Tel₂⟦r⟧)↑) :=
  EntriesTyped.atRoot r h

/-! ## Entries by position -/

theorem EntriesTyped.length {ρ : Option (BVar s .var)} {Tel₁ Tel₂ : Telescope (s,x)}
    {Es : Entries s} (h : EntriesTyped Γ ρ Tel₁ Es Tel₂) : Es.length = Tel₂.length := by
  match h with
  | .nil => rfl
  | .le h' _ _ _ => simp [Entries.length, Telescope.length, h'.length]
  | .trans h' _ _ _ _ => simp [Entries.length, Telescope.length, h'.length]
  | .eq h' _ => simp [Entries.length, Telescope.length, h'.length]
  | .eqSym h' _ => simp [Entries.length, Telescope.length, h'.length]
  | .has h' _ => simp [Entries.length, Telescope.length, h'.length]
  | .bnd h' _ => simp [Entries.length, Telescope.length, h'.length]
  | .bndId h' _ => simp [Entries.length, Telescope.length, h'.length]

/-- An inclusion position contains a finite, typed local template. -/
theorem EntriesTyped.At_le {ρ : Option (BVar s .var)} {Tel₁ Tel₂ : Telescope (s,x)}
    {Es : Entries s} (h : EntriesTyped Γ ρ Tel₁ Es Tel₂) {j : Nat} {S T : Ty (s,x)}
    (hAt : Tel₂ ∋ (j ↦ S ⊑ T)) :
    ∃ E : LocalEntry s, Es ∋ (j ↦ E.toEntry) ∧ EntryTyped Γ ρ Tel₁ E (S ⊑ T) := by
  match h with
  | .nil => cases hAt
  | .le hEs hh hpre hpost =>
      cases hAt with
      | here => exact ⟨_, by rw [← hEs.length]; exact .here, .le hh hpre hpost⟩
      | there hAt' =>
          obtain ⟨E, hE, ht⟩ := hEs.At_le hAt'; exact ⟨E, .there hE, ht⟩
  | .trans hEs hpre hl hr hpost =>
      cases hAt with
      | here => exact ⟨_, by rw [← hEs.length]; exact .here, .trans hpre hl hr hpost⟩
      | there hAt' =>
          obtain ⟨E, hE, ht⟩ := hEs.At_le hAt'; exact ⟨E, .there hE, ht⟩
  | .eq hEs _ | .eqSym hEs _ | .has hEs _ | .bnd hEs _ | .bndId hEs _ =>
      cases hAt with
      | there hAt' =>
          obtain ⟨E, hE, ht⟩ := hEs.At_le hAt'; exact ⟨E, .there hE, ht⟩

/-- A local inclusion can be appended to a typed entry telescope. -/
theorem EntriesTyped.cons_le {ρ : Option (BVar s .var)} {Tel₁ Tel₂ : Telescope (s,x)}
    {Es : Entries s} {E : LocalEntry s} {S T : Ty (s,x)}
    (hEs : EntriesTyped Γ ρ Tel₁ Es Tel₂) (hE : EntryTyped Γ ρ Tel₁ E (S ⊑ T)) :
    EntriesTyped Γ ρ Tel₁ (Es ▹ E.toEntry) (Tel₂ ▹ S ⊑ T) := by
  cases hE with
  | le hh hp hq => exact .le hEs hh hp hq
  | trans hp hl hr hq => exact .trans hEs hp hl hr hq

@[simp] theorem LocalEntry.sizeOf_toEntry (E : LocalEntry s) : sizeOf E.toEntry = sizeOf E := by
  cases E <;> simp [LocalEntry.toEntry]

/-- The entry at an equality of the target reads a source equality, possibly
flipped. -/
theorem EntriesTyped.At_eq {ρ : Option (BVar s .var)} {Tel₁ Tel₂ : Telescope (s,x)}
    {Es : Entries s} (h : EntriesTyped Γ ρ Tel₁ Es Tel₂) {j : Nat} {X Y : Ty (s,x)}
    (hAt : Tel₂ ∋ (j ↦ X ≐ Y)) :
    ∃ k b, Es ∋ (j ↦ .eq k b) ∧
      (b = false ∧ Tel₁ ∋ (k ↦ X ≐ Y) ∨ b = true ∧ Tel₁ ∋ (k ↦ Y ≐ X)) := by
  match h with
  | .nil => cases hAt
  | .le hEs _ _ _ =>
      cases hAt with
      | there hAt' =>
          obtain ⟨k, b, hE, hk⟩ := hEs.At_eq hAt'; exact ⟨k, b, .there hE, hk⟩
  | .trans hEs _ _ _ _ =>
      cases hAt with
      | there hAt' =>
          obtain ⟨k, b, hE, hk⟩ := hEs.At_eq hAt'; exact ⟨k, b, .there hE, hk⟩
  | .eq hEs hAt₁ =>
      cases hAt with
      | here => exact ⟨_, false, by rw [← hEs.length]; exact .here, Or.inl ⟨rfl, hAt₁⟩⟩
      | there hAt' =>
          obtain ⟨k, b, hE, hk⟩ := hEs.At_eq hAt'; exact ⟨k, b, .there hE, hk⟩
  | .eqSym hEs hAt₁ =>
      cases hAt with
      | here => exact ⟨_, true, by rw [← hEs.length]; exact .here, Or.inr ⟨rfl, hAt₁⟩⟩
      | there hAt' =>
          obtain ⟨k, b, hE, hk⟩ := hEs.At_eq hAt'; exact ⟨k, b, .there hE, hk⟩
  | .has hEs _ =>
      cases hAt with
      | there hAt' =>
          obtain ⟨k, b, hE, hk⟩ := hEs.At_eq hAt'; exact ⟨k, b, .there hE, hk⟩
  | .bnd hEs _ =>
      cases hAt with
      | there hAt' =>
          obtain ⟨k, b, hE, hk⟩ := hEs.At_eq hAt'; exact ⟨k, b, .there hE, hk⟩
  | .bndId hEs _ =>
      cases hAt with
      | there hAt' =>
          obtain ⟨k, b, hE, hk⟩ := hEs.At_eq hAt'; exact ⟨k, b, .there hE, hk⟩

/-- The entry at a presence proposition of the target is a presence entry
pointing at a presence proposition of the source. -/
theorem EntriesTyped.At_has {ρ : Option (BVar s .var)} {Tel₁ Tel₂ : Telescope (s,x)}
    {Es : Entries s} (h : EntriesTyped Γ ρ Tel₁ Es Tel₂) {j : Nat} {ℓ : Label}
    (hAt : Tel₂ ∋ (j ↦ ∋ ℓ)) :
    ∃ j', Es ∋ (j ↦ .has j') ∧ Tel₁ ∋ (j' ↦ ∋ ℓ) := by
  match h with
  | .nil => cases hAt
  | .le hEs _ _ _ =>
      cases hAt with
      | there hAt' => obtain ⟨j', hj', hT⟩ := hEs.At_has hAt'; exact ⟨j', .there hj', hT⟩
  | .trans hEs _ _ _ _ =>
      cases hAt with
      | there hAt' => obtain ⟨j', hj', hT⟩ := hEs.At_has hAt'; exact ⟨j', .there hj', hT⟩
  | .eq hEs _ =>
      cases hAt with
      | there hAt' => obtain ⟨j', hj', hT⟩ := hEs.At_has hAt'; exact ⟨j', .there hj', hT⟩
  | .eqSym hEs _ =>
      cases hAt with
      | there hAt' => obtain ⟨j', hj', hT⟩ := hEs.At_has hAt'; exact ⟨j', .there hj', hT⟩
  | .has hEs hT =>
      cases hAt with
      | here => exact ⟨_, by rw [← hEs.length]; exact .here, hT⟩
      | there hAt' => obtain ⟨j', hj', hT'⟩ := hEs.At_has hAt'; exact ⟨j', .there hj', hT'⟩
  | .bnd hEs _ =>
      cases hAt with
      | there hAt' => obtain ⟨j', hj', hT⟩ := hEs.At_has hAt'; exact ⟨j', .there hj', hT⟩
  | .bndId hEs _ =>
      cases hAt with
      | there hAt' => obtain ⟨j', hj', hT⟩ := hEs.At_has hAt'; exact ⟨j', .there hj', hT⟩

/-- A target bound is supplied by a closed coercion out of the source
object type or copied from a source bound. -/
theorem EntriesTyped.At_bnd {ρ : Option (BVar s .var)} {Tel₁ Tel₂ : Telescope (s,x)}
    {Es : Entries s} (h : EntriesTyped Γ ρ Tel₁ Es Tel₂) {j : Nat} {X : Ty (s,x)}
    (hAt : Tel₂ ∋ (j ↦ ⊑ X)) :
    (∃ (G : Form s) (T : Ty s), Es ∋ (j ↦ .bnd G) ∧ X = T↑ ∧
      FormTyped Γ ρ G (μ Tel₁) T) ∨
    (∃ k, Es ∋ (j ↦ .copyBound k) ∧ Tel₁ ∋ (k ↦ ⊑ X)) := by
  match h with
  | .nil => cases hAt
  | .le hEs _ _ _ =>
      cases hAt with
      | there hAt' =>
          rcases hEs.At_bnd hAt' with ⟨G, T, hG, hX, hGt⟩ | ⟨k, hk, hKt⟩
          · exact Or.inl ⟨G, T, .there hG, hX, hGt⟩
          · exact Or.inr ⟨k, .there hk, hKt⟩
  | .trans hEs _ _ _ _ =>
      cases hAt with
      | there hAt' =>
          rcases hEs.At_bnd hAt' with ⟨G, T, hG, hX, hGt⟩ | ⟨k, hk, hKt⟩
          · exact Or.inl ⟨G, T, .there hG, hX, hGt⟩
          · exact Or.inr ⟨k, .there hk, hKt⟩
  | .eq hEs _ =>
      cases hAt with
      | there hAt' =>
          rcases hEs.At_bnd hAt' with ⟨G, T, hG, hX, hGt⟩ | ⟨k, hk, hKt⟩
          · exact Or.inl ⟨G, T, .there hG, hX, hGt⟩
          · exact Or.inr ⟨k, .there hk, hKt⟩
  | .eqSym hEs _ =>
      cases hAt with
      | there hAt' =>
          rcases hEs.At_bnd hAt' with ⟨G, T, hG, hX, hGt⟩ | ⟨k, hk, hKt⟩
          · exact Or.inl ⟨G, T, .there hG, hX, hGt⟩
          · exact Or.inr ⟨k, .there hk, hKt⟩
  | .has hEs _ =>
      cases hAt with
      | there hAt' =>
          rcases hEs.At_bnd hAt' with ⟨G, T, hG, hX, hGt⟩ | ⟨k, hk, hKt⟩
          · exact Or.inl ⟨G, T, .there hG, hX, hGt⟩
          · exact Or.inr ⟨k, .there hk, hKt⟩
  | .bnd hEs hG =>
      cases hAt with
      | here => exact Or.inl ⟨_, _, by rw [← hEs.length]; exact .here, rfl, hG⟩
      | there hAt' =>
          rcases hEs.At_bnd hAt' with ⟨G, T, hG, hX, hGt⟩ | ⟨k, hk, hKt⟩
          · exact Or.inl ⟨G, T, .there hG, hX, hGt⟩
          · exact Or.inr ⟨k, .there hk, hKt⟩
  | .bndId hEs hT =>
      cases hAt with
      | here => exact Or.inr ⟨_, by rw [← hEs.length]; exact .here, hT⟩
      | there hAt' =>
          rcases hEs.At_bnd hAt' with ⟨G, T, hG, hX, hGt⟩ | ⟨k, hk, hKt⟩
          · exact Or.inl ⟨G, T, .there hG, hX, hGt⟩
          · exact Or.inr ⟨k, .there hk, hKt⟩

/-- The entries of a coercion into a bounds-only object type, by position. -/
theorem BndsTyped.length {ρ : Option (BVar s .var)} {S : Ty s} {Es : FreeEntries s}
    {Tel : Telescope (s,x)} (h : BndsTyped Γ ρ S Es Tel) : Es.length = Tel.length := by
  match h with
  | .nil => rfl
  | .cons h' _ => simp [FreeEntries.length, Telescope.length, h'.length]
  | .thru h' _ _ _ => simp [FreeEntries.length, Telescope.length, h'.length]

/-- Composing past the identity template on a source bound. -/
theorem FormTyped.bnd_id_inv {ρ : Option (BVar s .var)} {M T : Ty s} {k : Nat}
    (h : FormTyped Γ ρ (.bnd k .id) M T) {F : Form s} {U : Ty s}
    (hF : FormTyped Γ ρ F T U) : FormTyped Γ ρ (.bnd k F) M U := by
  cases h with
  | bnd hM hAt hid =>
      cases hid with
      | id hres => exact .bnd hM hAt (hF.srcRes hres)

/-- A target bound in view-free entries comes from a closed coercion or
copies a bound of the object type reached by a route. -/
theorem BndsTyped.At_bnd {ρ : Option (BVar s .var)} {S : Ty s} {Es : FreeEntries s}
    {Tel : Telescope (s,x)} (h : BndsTyped Γ ρ S Es Tel) {j : Nat} {X : Ty (s,x)}
    (hAt : Tel ∋ (j ↦ ⊑ X)) {T : Ty s} (hX : X = T↑) :
    (∃ G : Form s, Es ∋ (j ↦ .bnd G) ∧ FormTyped Γ ρ G S T) ∨
    (∃ (H : Form s) (M : Ty s) (k : Nat), Es ∋ (j ↦ .thru H (.copyBound k)) ∧
      FormTyped Γ ρ H S M ∧
      ∀ (F : Form s) (U : Ty s), FormTyped Γ ρ F T U → FormTyped Γ ρ (.bnd k F) M U) := by
  match h with
  | .nil => cases hAt
  | .cons h' hF =>
      cases hAt with
      | here =>
          obtain rfl := Ty.weaken_inj hX.symm
          exact Or.inl ⟨_, by rw [← h'.length]; exact .here, hF⟩
      | there hAt' =>
          rcases h'.At_bnd hAt' hX with ⟨G, hG, hT⟩ | ⟨H, M, k, hG, hH, hk⟩
          · exact Or.inl ⟨G, .there hG, hT⟩
          · exact Or.inr ⟨H, M, k, .there hG, hH, hk⟩
  | .thru (M := M) (TelM := TelM) h' hH hM hE =>
      cases hAt with
      | here =>
          cases hE with
          | bnd hG =>
              obtain rfl := Ty.weaken_inj hX
              exact Or.inr ⟨_, M, _, by rw [← h'.length]; exact .here, hH,
                fun F U hF =>
                  (hG.srcRes (hM.trans (Ctx.resolveAt?_obj_self hM).symm)).bnd_id_inv hF⟩
          | bndId hAt' =>
              subst hX
              exact Or.inr ⟨_, M, _, by rw [← h'.length]; exact .here, hH,
                fun F U hF => FormTyped.bnd_id_inv (.bnd hM hAt' (.id rfl)) hF⟩
      | there hAt' =>
          rcases h'.At_bnd hAt' hX with ⟨G, hG, hT⟩ | ⟨H', M', k, hG, hH', hk⟩
          · exact Or.inl ⟨G, .there hG, hT⟩
          · exact Or.inr ⟨H', M', k, .there hG, hH', hk⟩

/-- An entry found by position is a subterm. -/
theorem Entries.At.sizeOf_lt {Es : Entries s} {j : Nat} {E : Entry s}
    (h : Es ∋ (j ↦ E)) : sizeOf E < sizeOf Es := by
  induction h with
  | here => simp; omega
  | there _ ih => simp; omega

theorem FreeEntries.At.sizeOf_lt {Es : FreeEntries s} {j : Nat} {E : FreeEntry s}
    (h : Es ∋ (j ↦ E)) : sizeOf E < sizeOf Es := by
  induction h with
  | here => simp; omega
  | there _ ih => simp; omega

/-! ## Composition of typed forms

Composition substitutes the second coercion's templates into the first's.
The sides of a template are closed forms that compose by `Form.combine`
again, so composition and prefixing are proven together by induction on
the size of their inputs, as the definitions recurse. -/

/-- A form combined with the identity on either side is unchanged. -/
theorem Form.combine_id_left (G : Form s) : Form.combine .id G = some G := by
  cases G <;> simp [Form.combine]

theorem Form.combine_id_right (F : Form s) : Form.combine F .id = some F := by
  cases F <;> simp [Form.combine]

/-- Composition on the far side of a bound cast, when the second form is not
one of the three absorbed by an earlier clause. -/
theorem Form.combine_bnd (i : Nat) {F G H : Form s} (h1 : G ≠ .id) (h2 : G ≠ .top)
    (h3 : ∀ Es, G ≠ .into Es) (h : F.combine G = some H) :
    (Form.bnd i F).combine G = some (.bnd i H) := by
  cases G <;> simp_all [Form.combine]

theorem combine_typed_aux {ρ : Option (BVar s .var)} : ∀ n : Nat,
    (∀ (F G : Form s) (S M T : Ty s), sizeOf F + sizeOf G ≤ n →
      FormTyped Γ ρ F S M → FormTyped Γ ρ G M T →
      ∃ H, F.combine G = some H ∧ FormTyped Γ ρ H S T) ∧
    (∀ (Es₁ Es₂ : Entries s) (Tel₁ TelM Tel₂ : Telescope (s,x)), sizeOf Es₁ + sizeOf Es₂ ≤ n →
      Γ.resolveAt? ρ (μ Tel₁) = μ Tel₁ → Γ.resolveAt? ρ (μ TelM) = μ TelM →
      EntriesTyped Γ ρ Tel₁ Es₁ TelM → EntriesTyped Γ ρ TelM Es₂ Tel₂ →
      ∃ Es, Entries.through Es₁ Es₂ = some Es ∧ EntriesTyped Γ ρ Tel₁ Es Tel₂) ∧
    (∀ (F : Form s) (Es : FreeEntries s) (S M : Ty s) (Tel : Telescope (s,x)),
      sizeOf F + sizeOf Es ≤ n →
      FormTyped Γ ρ F S M → BndsTyped Γ ρ M Es Tel →
      ∃ Es', FreeEntries.mapPrefix F Es = some Es' ∧ BndsTyped Γ ρ S Es' Tel) ∧
    (∀ (F : Form s) (Es : Entries s) (S M : Ty s) (TelM Tel : Telescope (s,x)),
      sizeOf F + sizeOf Es ≤ n →
      FormTyped Γ ρ F S M → Γ.resolveAt? ρ M = μ TelM → EntriesTyped Γ ρ TelM Es Tel →
      ∃ Es', Entries.mapPrefix F Es = some Es' ∧ BndsTyped Γ ρ S Es' Tel) ∧
    (∀ (Es : Entries s) (E : LocalEntry s) (Tel₁ TelM : Telescope (s,x)) (S T : Ty (s,x)),
      sizeOf Es + sizeOf E ≤ n →
      EntriesTyped Γ ρ Tel₁ Es TelM → EntryTyped Γ ρ TelM E (S ⊑ T) →
      ∃ E', LocalEntry.through Es E = some E' ∧ EntryTyped Γ ρ Tel₁ E' (S ⊑ T))
  | 0 => by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro F G _ _ _ hn; cases F <;> simp at hn
      · intro Es₁ Es₂ _ _ _ hn; cases Es₁ <;> simp at hn
      · intro F Es _ _ _ hn; cases F <;> simp at hn
      · intro F Es _ _ _ _ hn; cases F <;> simp at hn
      · intro Es E _ _ _ _ hn; cases Es <;> simp at hn
  | n + 1 => by
      obtain ⟨ihF, ihE, ihB, ihP, ihL⟩ := combine_typed_aux (ρ := ρ) n
      -- sides compose, at smaller size
      have side : ∀ (F G : Form s) (S X Y : Ty (s,x)), sizeOf F + sizeOf G ≤ n →
          SideTyped Γ F S X → SideTyped Γ G X Y →
          ∃ H, F.combine G = some H ∧ SideTyped Γ H S Y := by
        intro F G S X Y hn h₁ h₂
        cases h₁ with
        | id =>
            refine ⟨G, Form.combine_id_left G, ?_⟩
            cases h₂ with
            | id => exact .id
            | closed hG => exact .closed hG
        | closed hF =>
            rename_i A B
            generalize hX : (B.weaken : Ty (s,x)) = X at h₂
            cases h₂ with
            | id => rw [← hX]; exact ⟨F, Form.combine_id_right F, .closed hF⟩
            | closed hG =>
                obtain rfl := Ty.weaken_inj hX
                obtain ⟨H, hH, hHt⟩ :=
                  (combine_typed_aux (ρ := none) n).1 F G _ _ _ hn hF hG
                exact ⟨H, hH, .closed hHt⟩
      have surround : ∀ (pre : Form s) (E : LocalEntry s) (post : Form s)
          (Tel : Telescope (s,x)) (S X Y T : Ty (s,x)),
          sizeOf pre + sizeOf E + sizeOf post ≤ n →
          SideTyped Γ pre S X → EntryTyped Γ ρ Tel E (X ⊑ Y) → SideTyped Γ post Y T →
          ∃ E', LocalEntry.surround pre E post = some E' ∧ EntryTyped Γ ρ Tel E' (S ⊑ T) := by
        intro pre E post Tel S X Y T hsz hp hE hq
        match hE with
        | .le (pre := p) (post := q) hh hp' hq' =>
            obtain ⟨p', hpc, hpt⟩ := side pre p _ _ _ (by simp at hsz; omega) hp hp'
            obtain ⟨q', hqc, hqt⟩ := side q post _ _ _ (by simp at hsz; omega) hq' hq
            exact ⟨_, by simp [LocalEntry.surround, hpc, hqc], .le hh hpt hqt⟩
        | .trans (pre := p) (post := q) hp' hl hr hq' =>
            obtain ⟨p', hpc, hpt⟩ := side pre p _ _ _ (by simp at hsz; omega) hp hp'
            obtain ⟨q', hqc, hqt⟩ := side q post _ _ _ (by simp at hsz; omega) hq' hq
            exact ⟨_, by simp [LocalEntry.surround, hpc, hqc], .trans hpt hl hr hqt⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro F G S M T hn hF hG
        cases hF with
        | bot hS =>
            refine ⟨.bot, ?_, .bot hS⟩
            cases G <;> simp [Form.combine]
        | id hres => exact ⟨G, Form.combine_id_left G, hG.srcRes hres⟩
        | top hM =>
            cases hG with
            | bot hb => rw [hM] at hb; exact absurd hb (by simp)
            | top hT => exact ⟨.top, by simp [Form.combine], .top hT⟩
            | id hres => exact ⟨.top, by simp [Form.combine], .top (hres ▸ hM)⟩
            | pi hp _ _ _ => rw [hM] at hp; exact absurd hp (by simp)
            | obj ho hT hEs =>
                rw [hM] at ho
                obtain rfl := Ty.obj.inj ho
                obtain ⟨Es', hEs', hT'⟩ :=
                  ihP .top _ S M _ _ (by simp at hn ⊢; omega) (.top hM) hM hEs
                exact ⟨.into Es', by simp [Form.combine, hEs'], .into hT hT'⟩
            | bnd ho hAt _ =>
                rw [hM] at ho
                obtain rfl := Ty.obj.inj ho
                cases hAt
            | into hT hBs =>
                obtain ⟨Es', hEs', hT'⟩ :=
                  ihB .top _ S M _ (by simp at hn ⊢; omega) (.top hM) hBs
                exact ⟨.into Es', by simp [Form.combine, hEs'], .into hT hT'⟩
        | pi hS hM hd hc =>
            cases hG with
            | bot hb => rw [hM] at hb; exact absurd hb (by simp)
            | top hT => exact ⟨.top, by simp [Form.combine], .top hT⟩
            | id hres => refine ⟨_, ?_, .pi hS (hres ▸ hM) hd hc⟩; simp [Form.combine]
            | pi hp hT hd₂ hc₂ =>
                rw [hM] at hp
                obtain ⟨rfl, rfl⟩ := Ty.pi.inj hp
                refine ⟨_, ?_, .pi hS hT (.trans hd₂ hd) (.trans
                  (by simpa using LeCo.HasType.subst (Subst.Typed.selfCastOpaque hd₂) hc) hc₂)⟩
                simp [Form.combine]
            | obj ho _ _ => rw [hM] at ho; exact absurd ho (by simp)
            | bnd ho _ _ => rw [hM] at ho; exact absurd ho (by simp)
            | into hT hBs =>
                obtain ⟨Es', hEs', hT'⟩ :=
                  ihB _ _ S M _ (by simp at hn ⊢; omega) (.pi hS hM hd hc) hBs
                exact ⟨.into Es', by simp [Form.combine, hEs'], .into hT hT'⟩
        | obj hS hM hEs =>
            cases hG with
            | bot hb => rw [hM] at hb; exact absurd hb (by simp)
            | top hT => exact ⟨.top, by simp [Form.combine], .top hT⟩
            | id hres => refine ⟨_, ?_, .obj hS (hres.symm.trans hM) hEs⟩; simp [Form.combine]
            | pi hp _ _ _ => rw [hM] at hp; exact absurd hp (by simp)
            | obj hM' hT hEs₂ =>
                rw [hM] at hM'
                obtain rfl := Ty.obj.inj hM'
                obtain ⟨Es, hEs', hT'⟩ := ihE _ _ _ _ _ (by simp at hn; omega)
                  (Ctx.resolveAt?_obj_self hS) (Ctx.resolveAt?_obj_self hM) hEs hEs₂
                exact ⟨.obj Es, by simp [Form.combine, hEs'], .obj hS hT hT'⟩
            | bnd ho hAt hF' =>
                rw [hM] at ho
                obtain rfl := Ty.obj.inj ho
                rcases hEs.At_bnd hAt with ⟨G, T₀, hGat, hX, hGt⟩ | ⟨k, hkat, hkt⟩
                · obtain rfl := Ty.weaken_inj hX
                  have hsz := hGat.sizeOf_lt
                  have hGt' := hGt.srcRes (hS.trans (Ctx.resolveAt?_obj_self hS).symm)
                  obtain ⟨H, hH, hHt⟩ := ihF G _ S _ T (by simp at hn hsz ⊢; omega) hGt' hF'
                  refine ⟨H, ?_, hHt⟩
                  obtain ⟨_, hA⟩ := Entries.get?Attach_eq_some hGat.get?
                  simp [Form.combine, hA, hH]
                · refine ⟨.bnd k _, ?_, .bnd hS hkt hF'⟩
                  obtain ⟨_, hA⟩ := Entries.get?Attach_eq_some hkat.get?
                  simp [Form.combine, hA]
            | into hT hBs =>
                obtain ⟨Es', hEs', hT'⟩ :=
                  ihB _ _ S M _ (by simp at hn ⊢; omega) (.obj hS hM hEs) hBs
                exact ⟨.into Es', by simp [Form.combine, hEs'], .into hT hT'⟩
        | bnd hS hAt hF' =>
            cases hG with
            | id hres =>
                exact ⟨_, Form.combine_id_right _, .bnd hS hAt (hF'.tgtRes hres)⟩
            | top hT => exact ⟨.top, by simp [Form.combine], .top hT⟩
            | into hT hBs =>
                obtain ⟨Es', hEs', hT'⟩ :=
                  ihB _ _ S M _ (by simp at hn ⊢; omega) (.bnd hS hAt hF') hBs
                exact ⟨.into Es', by simp [Form.combine, hEs'], .into hT hT'⟩
            | bot hb =>
                obtain ⟨H, hH, hHt⟩ :=
                  ihF _ .bot _ M T (by simp at hn ⊢; omega) hF' (.bot hb)
                exact ⟨_, Form.combine_bnd _ (by simp) (by simp) (by simp) hH, .bnd hS hAt hHt⟩
            | pi hp hT hd hc =>
                obtain ⟨H, hH, hHt⟩ :=
                  ihF _ _ _ M T (by simp at hn ⊢; omega) hF' (.pi hp hT hd hc)
                exact ⟨_, Form.combine_bnd _ (by simp) (by simp) (by simp) hH, .bnd hS hAt hHt⟩
            | obj ho hT hEs =>
                obtain ⟨H, hH, hHt⟩ :=
                  ihF _ _ _ M T (by simp at hn ⊢; omega) hF' (.obj ho hT hEs)
                exact ⟨_, Form.combine_bnd _ (by simp) (by simp) (by simp) hH, .bnd hS hAt hHt⟩
            | bnd ho hAt' hF'' =>
                obtain ⟨H, hH, hHt⟩ :=
                  ihF _ _ _ M T (by simp at hn ⊢; omega) hF' (.bnd ho hAt' hF'')
                exact ⟨_, Form.combine_bnd _ (by simp) (by simp) (by simp) hH, .bnd hS hAt hHt⟩
        | into hM hBs =>
            cases hG with
            | bot hb => rw [hM] at hb; exact absurd hb (by simp)
            | top hT => exact ⟨.top, by simp [Form.combine], .top hT⟩
            | id hres => exact ⟨_, Form.combine_id_right _, .into (hres.symm.trans hM) hBs⟩
            | pi hp _ _ _ => rw [hM] at hp; exact absurd hp (by simp)
            | obj ho hT hEs₂ =>
                rw [hM] at ho
                obtain rfl := Ty.obj.inj ho
                obtain ⟨Es', hEs', hT'⟩ :=
                  ihP _ _ S M _ _ (by simp at hn ⊢; omega) (.into hM hBs) hM hEs₂
                exact ⟨.into Es', by simp [Form.combine, hEs'], .into hT hT'⟩
            | bnd ho hAt hF' =>
                rw [hM] at ho
                obtain rfl := Ty.obj.inj ho
                rcases hBs.At_bnd hAt rfl with ⟨G, hGat, hGt⟩ | ⟨H₀, M₀, k, hGat, hH₀, hk⟩
                · have hsz := hGat.sizeOf_lt
                  obtain ⟨H, hH, hHt⟩ := ihF G _ S _ T (by simp at hn hsz ⊢; omega) hGt hF'
                  refine ⟨H, ?_, hHt⟩
                  obtain ⟨_, hA⟩ := FreeEntries.get?Attach_eq_some hGat.get?
                  simp [Form.combine, hA, hH]
                · have hsz := hGat.sizeOf_lt
                  obtain ⟨H, hH, hHt⟩ :=
                    ihF H₀ _ S M₀ T (by simp at hn hsz ⊢; omega) hH₀ (hk _ _ hF')
                  refine ⟨H, ?_, hHt⟩
                  obtain ⟨_, hA⟩ := FreeEntries.get?Attach_eq_some hGat.get?
                  simp [Form.combine, hA, hH]
            | into hT hBs₂ =>
                obtain ⟨Es', hEs', hT'⟩ :=
                  ihB _ _ S M _ (by simp at hn ⊢; omega) (.into hM hBs) hBs₂
                exact ⟨.into Es', by simp [Form.combine, hEs'], .into hT hT'⟩
      · intro Es₁ Es₂ Tel₁ TelM Tel₂ hn hop₁ hopM h₁ h₂
        match h₂ with
        | .nil => exact ⟨.nil, by simp [Entries.through], .nil⟩
        | .le (pre := pre) (h := h) (post := post) h₂' hh hpre hpost =>
            obtain ⟨Es, hEs, hT⟩ := ihE _ _ _ _ _ (by simp at hn; omega) hop₁ hopM h₁ h₂'
            obtain ⟨E, hE, hEt⟩ := ihL Es₁ (.le pre h post) _ _ _ _
              (by simp at hn ⊢; omega) h₁ (.le hh hpre hpost)
            exact ⟨Es ▹ E.toEntry, by simp [Entries.through, hEs, Entry.through, hE],
              hT.cons_le hEt⟩
        | .trans (pre := pre) (E₁ := left) (E₂ := right) (post := post) h₂' hp hl hr hq =>
            obtain ⟨Es, hEs, hT⟩ := ihE _ _ _ _ _ (by simp at hn; omega) hop₁ hopM h₁ h₂'
            obtain ⟨E, hE, hEt⟩ := ihL Es₁ (.trans pre left right post) _ _ _ _
              (by simp at hn ⊢; omega) h₁ (.trans hp hl hr hq)
            exact ⟨Es ▹ E.toEntry, by simp [Entries.through, hEs, Entry.through, hE],
              hT.cons_le hEt⟩
        | .eq h₂' hAt =>
            obtain ⟨Es, hEs, hT⟩ := ihE _ _ _ _ _ (by simp at hn; omega) hop₁ hopM h₁ h₂'
            obtain ⟨k, b, hE, hk⟩ := h₁.At_eq hAt
            refine ⟨Es ▹ .eq k b, ?_, ?_⟩
            · simp [Entries.through, hEs, Entry.through, hE.get?]
            · rcases hk with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
              · exact .eq hT hk
              · exact .eqSym hT hk
        | .eqSym h₂' hAt =>
            obtain ⟨Es, hEs, hT⟩ := ihE _ _ _ _ _ (by simp at hn; omega) hop₁ hopM h₁ h₂'
            obtain ⟨k, b, hE, hk⟩ := h₁.At_eq hAt
            refine ⟨Es ▹ .eq k (!b), ?_, ?_⟩
            · simp [Entries.through, hEs, Entry.through, hE.get?]
            · rcases hk with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
              · exact .eqSym hT hk
              · exact .eq hT hk
        | .has h₂' hAt =>
            obtain ⟨Es, hEs, hT⟩ := ihE _ _ _ _ _ (by simp at hn; omega) hop₁ hopM h₁ h₂'
            obtain ⟨j', hj', hT'⟩ := h₁.At_has hAt
            exact ⟨Es ▹ .has j', by simp [Entries.through, hEs, Entry.through, hj'.get?], .has hT hT'⟩
        | .bnd (G := G) h₂' hG =>
            obtain ⟨Es, hEs, hT⟩ := ihE _ _ _ _ _ (by simp at hn; omega) hop₁ hopM h₁ h₂'
            obtain ⟨H, hH, hHt⟩ := ihF (.obj Es₁) G (μ Tel₁) (μ TelM) _
              (by simp at hn ⊢; omega) (.obj hop₁ hopM h₁) hG
            refine ⟨Es ▹ .bnd H, ?_, .bnd hT hHt⟩
            simp [Entries.through, hEs, Entry.through, hH]
        | .bndId (j := k) h₂' hAt =>
            obtain ⟨Es, hEs, hT⟩ := ihE _ _ _ _ _ (by simp at hn; omega) hop₁ hopM h₁ h₂'
            rcases h₁.At_bnd hAt with ⟨G, T₀, hGat, rfl, hGt⟩ | ⟨k', hkat, hkt⟩
            · exact ⟨Es ▹ .bnd G, by simp [Entries.through, hEs, Entry.through, hGat.get?], .bnd hT hGt⟩
            · exact ⟨Es ▹ .copyBound k', by simp [Entries.through, hEs, Entry.through, hkat.get?], .bndId hT hkt⟩
      · intro F Es S M Tel hn hF hB
        match hB with
        | .nil => exact ⟨.nil, by simp [FreeEntries.mapPrefix], .nil⟩
        | .cons (F := G) hB' hG =>
            obtain ⟨Es', hEs', hT'⟩ := ihB F _ S M _ (by simp at hn ⊢; omega) hF hB'
            obtain ⟨H, hH, hHt⟩ := ihF F G S M _ (by simp at hn ⊢; omega) hF hG
            exact ⟨Es' ▹ .bnd H, by simp [FreeEntries.mapPrefix, hEs', FreeEntry.prefix, hH], .cons hT' hHt⟩
        | .thru (H := H₀) (E := E₀) hB' hH₀ hM₀ hE₀ =>
            obtain ⟨Es', hEs', hT'⟩ := ihB F _ S M _ (by simp at hn ⊢; omega) hF hB'
            obtain ⟨K, hK, hKt⟩ := ihF F H₀ S M _ (by simp at hn ⊢; omega) hF hH₀
            exact ⟨Es' ▹ .thru K E₀, by simp [FreeEntries.mapPrefix, hEs', FreeEntry.prefix, hK],
              .thru hT' hKt hM₀ hE₀⟩
      · intro F Es S M TelM Tel hn hF hM hEs
        match hEs with
        | .nil => exact ⟨.nil, by simp [Entries.mapPrefix], .nil⟩
        | .le (pre := pre) (h := h) (post := post) hEs' hh hpre hpost =>
            obtain ⟨Es', hEs'', hT'⟩ := ihP F _ S M _ _ (by simp at hn ⊢; omega) hF hM hEs'
            exact ⟨Es' ▹ .thru F (.le pre h post),
              by simp [Entries.mapPrefix, hEs'', Entry.prefix],
              .thru hT' hF hM (.le hh hpre hpost)⟩
        | .trans (pre := pre) (E₁ := left) (E₂ := right) (post := post) hEs' hp hl hr hq =>
            obtain ⟨Es', hEs'', hT'⟩ := ihP F _ S M _ _ (by simp at hn ⊢; omega) hF hM hEs'
            exact ⟨Es' ▹ .thru F (.trans pre left right post),
              by simp [Entries.mapPrefix, hEs'', Entry.prefix],
              .thru hT' hF hM (.trans hp hl hr hq)⟩
        | .eq (j := j) hEs' hAt =>
            obtain ⟨Es', hEs'', hT'⟩ := ihP F _ S M _ _ (by simp at hn ⊢; omega) hF hM hEs'
            exact ⟨Es' ▹ .thru F (.eq j false),
              by simp [Entries.mapPrefix, hEs'', Entry.prefix], .thru hT' hF hM (.eq hAt)⟩
        | .eqSym (j := j) hEs' hAt =>
            obtain ⟨Es', hEs'', hT'⟩ := ihP F _ S M _ _ (by simp at hn ⊢; omega) hF hM hEs'
            exact ⟨Es' ▹ .thru F (.eq j true),
              by simp [Entries.mapPrefix, hEs'', Entry.prefix], .thru hT' hF hM (.eqSym hAt)⟩
        | .has (j := j) hEs' hAt =>
            obtain ⟨Es', hEs'', hT'⟩ := ihP F _ S M _ _ (by simp at hn ⊢; omega) hF hM hEs'
            exact ⟨Es' ▹ .thru F (.has j),
              by simp [Entries.mapPrefix, hEs'', Entry.prefix], .thru hT' hF hM (.has hAt)⟩
        | .bnd (G := G) hEs' hG =>
            obtain ⟨Es', hEs'', hT'⟩ := ihP F _ S M _ _ (by simp at hn ⊢; omega) hF hM hEs'
            have hG' : FormTyped Γ ρ G M _ :=
                hG.srcRes (hM.trans (Ctx.resolveAt?_obj_self hM).symm)
            obtain ⟨H, hH, hHt⟩ := ihF F G S M _ (by simp at hn ⊢; omega) hF hG'
            exact ⟨Es' ▹ .bnd H, by simp [Entries.mapPrefix, hEs'', Entry.prefix, hH], .cons hT' hHt⟩
        | .bndId (j := k) hEs' hAt =>
            obtain ⟨Es', hEs'', hT'⟩ := ihP F _ S M _ _ (by simp at hn ⊢; omega) hF hM hEs'
            exact ⟨Es' ▹ .thru F (.copyBound k),
              by simp [Entries.mapPrefix, hEs'', Entry.prefix], .thru hT' hF hM (.bndId hAt)⟩

      · intro Es E Tel₁ TelM S T hn hEs hE
        match hE with
        | .le (pre := pre) (post := post) hh hp hq =>
            cases hh with
            | le hAt =>
                obtain ⟨E₀, hAt₀, ht₀⟩ := hEs.At_le hAt
                have hsz := hAt₀.sizeOf_lt
                obtain ⟨E', hE', ht'⟩ := surround pre E₀ post _ _ _ _ _
                  (by simp at hn hsz ⊢; omega) hp ht₀ hq
                obtain ⟨_, hA⟩ := Entries.get?Attach_eq_some hAt₀.get?
                exact ⟨E', by
                  rw [LocalEntry.through.eq_def]
                  simp only [Hole.index, hA]
                  rw [LocalEntry.toLocal?_toEntry]
                  exact hE', ht'⟩
            | eq hAt =>
                obtain ⟨k, b, hAt₀, ht₀⟩ := hEs.At_eq hAt
                refine ⟨.le pre (if b then .eqSym k else .eq k) post, ?_, ?_⟩
                · obtain ⟨_, hA⟩ := Entries.get?Attach_eq_some hAt₀.get?
                  rw [LocalEntry.through.eq_def]
                  simp [Hole.index, hA]
                · rcases ht₀ with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
                  · exact .le (.eq hk) hp hq
                  · exact .le (.eqSym hk) hp hq
            | eqSym hAt =>
                obtain ⟨k, b, hAt₀, ht₀⟩ := hEs.At_eq hAt
                refine ⟨.le pre (if b then .eq k else .eqSym k) post, ?_, ?_⟩
                · obtain ⟨_, hA⟩ := Entries.get?Attach_eq_some hAt₀.get?
                  rw [LocalEntry.through.eq_def]
                  simp [Hole.index, hA]
                · rcases ht₀ with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
                  · exact .le (.eqSym hk) hp hq
                  · exact .le (.eq hk) hp hq
        | .trans (pre := pre) (E₁ := left) (E₂ := right) (post := post) hp hl hr hq =>
            obtain ⟨left', hleft', htleft⟩ := ihL Es left _ _ _ _ (by simp at hn; omega) hEs hl
            obtain ⟨right', hright', htright⟩ := ihL Es right _ _ _ _ (by simp at hn; omega) hEs hr
            exact ⟨.trans pre left' right' post,
              by simp [LocalEntry.through, hleft', hright'], .trans hp htleft htright hq⟩

theorem Form.combine_typed {ρ : Option (BVar s .var)} {F G : Form s} {S M T : Ty s}
    (hF : FormTyped Γ ρ F S M) (hG : FormTyped Γ ρ G M T) :
    ∃ H, F.combine G = some H ∧ FormTyped Γ ρ H S T :=
  (combine_typed_aux _).1 F G S M T (Nat.le_refl _) hF hG

theorem EntriesTyped.through {ρ : Option (BVar s .var)} {Tel₁ TelM Tel₂ : Telescope (s,x)}
    {Es₁ Es₂ : Entries s}
    (hop₁ : Γ.resolveAt? ρ (μ Tel₁) = μ Tel₁) (hopM : Γ.resolveAt? ρ (μ TelM) = μ TelM)
    (h₁ : EntriesTyped Γ ρ Tel₁ Es₁ TelM) (h₂ : EntriesTyped Γ ρ TelM Es₂ Tel₂) :
    ∃ Es, Entries.through Es₁ Es₂ = some Es ∧ EntriesTyped Γ ρ Tel₁ Es Tel₂ :=
  (combine_typed_aux _).2.1 Es₁ Es₂ Tel₁ TelM Tel₂ (Nat.le_refl _) hop₁ hopM h₁ h₂

/-- Substitution of finite inclusion templates preserves their endpoints. -/
theorem EntryTyped.through {ρ : Option (BVar s .var)} {Tel₁ TelM : Telescope (s,x)}
    {Es : Entries s} {E : LocalEntry s} {S T : Ty (s,x)}
    (hEs : EntriesTyped Γ ρ Tel₁ Es TelM) (hE : EntryTyped Γ ρ TelM E (S ⊑ T)) :
    ∃ E', LocalEntry.through Es E = some E' ∧ EntryTyped Γ ρ Tel₁ E' (S ⊑ T) :=
  (combine_typed_aux _).2.2.2.2 Es E Tel₁ TelM S T (Nat.le_refl _) hEs hE

theorem BndsTyped.mapPrefix {ρ : Option (BVar s .var)} {F : Form s} {Es : FreeEntries s}
    {S M : Ty s} {Tel : Telescope (s,x)}
    (hF : FormTyped Γ ρ F S M) (hB : BndsTyped Γ ρ M Es Tel) :
    ∃ Es', FreeEntries.mapPrefix F Es = some Es' ∧ BndsTyped Γ ρ S Es' Tel :=
  (combine_typed_aux _).2.2.1 F Es S M Tel (Nat.le_refl _) hF hB

theorem EntriesTyped.mapPrefix {ρ : Option (BVar s .var)} {F : Form s} {Es : Entries s}
    {S M : Ty s} {TelM Tel : Telescope (s,x)}
    (hF : FormTyped Γ ρ F S M) (hM : Γ.resolveAt? ρ M = μ TelM)
    (hEs : EntriesTyped Γ ρ TelM Es Tel) :
    ∃ Es', Entries.mapPrefix F Es = some Es' ∧ BndsTyped Γ ρ S Es' Tel :=
  (combine_typed_aux _).2.2.2.1 F Es S M TelM Tel (Nat.le_refl _) hF hM hEs

theorem SideTyped.combine {F G : Form s} {S X Y : Ty (s,x)}
    (h₁ : SideTyped Γ F S X) (h₂ : SideTyped Γ G X Y) :
    ∃ H, F.combine G = some H ∧ SideTyped Γ H S Y := by
  cases h₁ with
  | id =>
      refine ⟨G, Form.combine_id_left G, ?_⟩
      cases h₂ with
      | id => exact .id
      | closed hG => exact .closed hG
  | closed hF =>
      rename_i A B
      generalize hX : (B.weaken : Ty (s,x)) = X at h₂
      cases h₂ with
      | id => rw [← hX]; exact ⟨F, Form.combine_id_right F, .closed hF⟩
      | closed hG =>
          obtain rfl := Ty.weaken_inj hX
          obtain ⟨H, hH, hHt⟩ := Form.combine_typed hF hG
          exact ⟨H, hH, .closed hHt⟩

/-- The chain of casts composes: a corollary of `Form.combine_typed` at the
opened shapes. -/
theorem ChainTyped.combine {r : BVar s .var} {F G : Form s} {S M T : Ty s}
    (hF : Γ ⊨[r] F : S ≤ M) (hG : Γ ⊨[r] G : M ≤ T) :
    ∃ H, F.combine G = some H ∧ Γ ⊨[r] H : S ≤ T :=
  Form.combine_typed hF hG

/-! ## Pairing -/

/-- Identity entries are typed from any telescope agreeing with the target at
its positions. -/
theorem Telescope.identityEntries_typed {ρ : Option (BVar s .var)} :
    ∀ (Tel Tel' : Telescope (s,x)),
      (∀ i P, Tel ∋ (i ↦ P) → Tel' ∋ (i ↦ P)) → EntriesTyped Γ ρ Tel' Tel.identityEntries Tel
  | .nil, _, _ => by rw [Telescope.identityEntries]; exact .nil
  | .cons Tel (.le S T), Tel', h => by
      rw [Telescope.identityEntries]
      exact .le (Telescope.identityEntries_typed Tel Tel' fun i P hP => h i P (.there hP))
        (.le (h _ _ .here)) .id .id
  | .cons Tel (.eq S T), Tel', h => by
      rw [Telescope.identityEntries]
      exact .eq (Telescope.identityEntries_typed Tel Tel' fun i P hP => h i P (.there hP))
        (h _ _ .here)
  | .cons Tel (.has ℓ), Tel', h => by
      rw [Telescope.identityEntries]
      exact .has (Telescope.identityEntries_typed Tel Tel' fun i P hP => h i P (.there hP))
        (h _ _ .here)
  | .cons Tel (.bnd X), Tel', h => by
      rw [Telescope.identityEntries]
      exact .bndId (Telescope.identityEntries_typed Tel Tel' fun i P hP => h i P (.there hP))
        (h _ _ .here)

theorem Telescope.identityEntries_self {ρ : Option (BVar s .var)} (Tel : Telescope (s,x)) :
    EntriesTyped Γ ρ Tel Tel.identityEntries Tel :=
  Telescope.identityEntries_typed Tel Tel fun _ _ h => h

/-- Identity entries depend only on the kinds of the propositions. -/
theorem Telescope.identityEntries_rename : ∀ (Tel : Telescope (s,x)) (ρ : Rename (s,x) (s,x)),
    (Tel.rename ρ).identityEntries = Tel.identityEntries
  | .nil, _ => rfl
  | .cons Tel (.le _ _), ρ => by
      simp [Telescope.rename, Proposition.rename, Telescope.identityEntries,
        Telescope.identityEntries_rename Tel ρ, Telescope.length_rename]
  | .cons Tel (.eq _ _), ρ => by
      simp [Telescope.rename, Proposition.rename, Telescope.identityEntries,
        Telescope.identityEntries_rename Tel ρ, Telescope.length_rename]
  | .cons Tel (.has _), ρ => by
      simp [Telescope.rename, Proposition.rename, Telescope.identityEntries,
        Telescope.identityEntries_rename Tel ρ, Telescope.length_rename]
  | .cons Tel (.bnd _), ρ => by
      simp [Telescope.rename, Proposition.rename, Telescope.identityEntries,
        Telescope.identityEntries_rename Tel ρ, Telescope.length_rename]

/-- Positions of the first telescope of a concatenation. -/
theorem Telescope.At.append_left {Tel : Telescope s'} {i : Nat} {P : Proposition s'}
    (h : Tel ∋ (i ↦ P)) : ∀ Tel' : Telescope s', (Tel ++ Tel') ∋ (i ↦ P)
  | .nil => h
  | .cons Tel' _ => .there (Telescope.At.append_left h Tel')

theorem EntriesTyped.append {ρ : Option (BVar s .var)} {Tel Tel₁ Tel₂ : Telescope (s,x)}
    {Es₁ Es₂ : Entries s}
    (h₁ : EntriesTyped Γ ρ Tel Es₁ Tel₁) (h₂ : EntriesTyped Γ ρ Tel Es₂ Tel₂) :
    EntriesTyped Γ ρ Tel (Es₁ ++ Es₂) (Tel₁ ++ Tel₂) := by
  match h₂ with
  | .nil => exact h₁
  | .le h₂' hh hpre hpost => exact .le (h₁.append h₂') hh hpre hpost
  | .trans h₂' hpre hl hr hpost => exact .trans (h₁.append h₂') hpre hl hr hpost
  | .eq h₂' hAt => exact .eq (h₁.append h₂') hAt
  | .eqSym h₂' hAt => exact .eqSym (h₁.append h₂') hAt
  | .has h₂' hAt => exact .has (h₁.append h₂') hAt
  | .bnd h₂' hG => exact .bnd (h₁.append h₂') hG
  | .bndId h₂' hAt => exact .bndId (h₁.append h₂') hAt

theorem BndsTyped.append {ρ : Option (BVar s .var)} {S : Ty s} {Tel₁ Tel₂ : Telescope (s,x)}
    {Es₁ Es₂ : FreeEntries s}
    (h₁ : BndsTyped Γ ρ S Es₁ Tel₁) (h₂ : BndsTyped Γ ρ S Es₂ Tel₂) :
    BndsTyped Γ ρ S (Es₁ ++ Es₂) (Tel₁ ++ Tel₂) := by
  match h₂ with
  | .nil => exact h₁
  | .cons h₂' hF => exact .cons (h₁.append h₂') hF
  | .thru h₂' hH hM hE => exact .thru (h₁.append h₂') hH hM hE

/-- Opening distributes over concatenation. -/
theorem Telescope.openAt?_append (ρ : Option (BVar s .var)) (Tel₁ Tel₂ : Telescope (s,x)) :
    Telescope.openAt? ρ (Tel₁ ++ Tel₂) =
      Telescope.openAt? ρ Tel₁ ++ Telescope.openAt? ρ Tel₂ := by
  cases ρ with
  | none => rfl
  | some r => simp [Telescope.openAt?, Telescope.substVar, Telescope.weaken]

/-- An absorbing form is typed evidence for every inclusion out of its
source. -/
theorem Form.absorbs_typed {ρ : Option (BVar s .var)} : ∀ (F : Form s) (S M U : Ty s),
    F.absorbs = true → FormTyped Γ ρ F S M → FormTyped Γ ρ F S U
  | .bot, _, _, _, _, h => by cases h with | bot hS => exact .bot hS
  | .bnd _ F, _, _, _, hab, h => by
      cases h with
      | bnd hS hAt hF =>
          exact .bnd hS hAt (Form.absorbs_typed F _ _ _ (by simpa [Form.absorbs] using hab) hF)
  | .top, _, _, _, hab, _ => by simp [Form.absorbs] at hab
  | .id, _, _, _, hab, _ => by simp [Form.absorbs] at hab
  | .pi _ _, _, _, _, hab, _ => by simp [Form.absorbs] at hab
  | .obj _, _, _, _, hab, _ => by simp [Form.absorbs] at hab
  | .into _, _, _, _, hab, _ => by simp [Form.absorbs] at hab

/-- The view-free entries read off a non-absorbing form into an object
type. -/
theorem Form.freeEntries_typed {ρ : Option (BVar s .var)} : ∀ (F : Form s) {S : Ty s}
    {Tel Tel' : Telescope (s,x)}, FormTyped Γ ρ F S (μ Tel') →
    Γ.resolveAt? ρ (μ Tel') = μ Tel' → Tel.identityEntries = Tel'.identityEntries →
    F.absorbs = false →
    ∃ Es, F.freeEntries Tel = some Es ∧ BndsTyped Γ ρ S Es Tel'
  | .bot, _, _, _, _, _, _, hab => by simp [Form.absorbs] at hab
  | .top, S, Tel, Tel', h, hop, hI, _ => by
      cases h with
      | top hT =>
          rw [hop] at hT
          obtain rfl := Ty.obj.inj hT
          rw [Telescope.identityEntries] at hI
          refine ⟨.nil, ?_, .nil⟩
          simp [Form.freeEntries, Form.toEntries, hI, Entries.mapPrefix]
  | .id, S, Tel, Tel', h, hop, hI, _ => by
      cases h with
      | id hres =>
          rw [hop] at hres
          obtain ⟨Es, hEs, hT⟩ :=
            EntriesTyped.mapPrefix (Γ := Γ) (F := .id) (.id rfl) hres
              (Telescope.identityEntries_self Tel')
          exact ⟨Es, by simp [Form.freeEntries, Form.toEntries, hI, hEs], hT⟩
  | .pi d c, S, Tel, Tel', h, hop, _, _ => by
      cases h with
      | pi _ hT _ _ => rw [hop] at hT; exact absurd hT (by simp)
  | .obj Es₀, S, Tel, Tel', h, hop, _, _ => by
      cases h with
      | obj hS hT hEs =>
          rw [hop] at hT
          obtain rfl := Ty.obj.inj hT
          obtain ⟨Es, hEs', hT'⟩ :=
            EntriesTyped.mapPrefix (Γ := Γ) (F := .id) (.id rfl) hS hEs
          exact ⟨Es, by simp [Form.freeEntries, Form.toEntries, hEs'], hT'⟩
  | .into Es₀, S, Tel, Tel', h, hop, _, _ => by
      cases h with
      | into hT hB =>
          rw [hop] at hT
          obtain rfl := Ty.obj.inj hT
          exact ⟨Es₀, by simp [Form.freeEntries], hB⟩
  | .bnd i F, S, Tel, Tel', h, hop, hI, hab => by
      cases h with
      | bnd hS hAt hF =>
          obtain ⟨Es, hEs, hT⟩ :=
            Form.freeEntries_typed F hF hop hI (by simpa [Form.absorbs] using hab)
          obtain ⟨Es', hEs', hT'⟩ := BndsTyped.mapPrefix (.bnd hS hAt (.id rfl)) hT
          exact ⟨Es', by simp [Form.freeEntries, hEs, hEs'], hT'⟩

/-- Pairing typed forms.  The annotated telescopes only supply the kinds of
the propositions (for identity entries); the typing telescopes may differ
from them by a renaming. -/
theorem Form.pair_typed {ρ : Option (BVar s .var)} {F G : Form s} {S : Ty s}
    {Tel₁ Tel₂ Tel₁' Tel₂' : Telescope (s,x)}
    (hF : FormTyped Γ ρ F S (μ Tel₁')) (hG : FormTyped Γ ρ G S (μ Tel₂'))
    (hop₁ : Γ.resolveAt? ρ (μ Tel₁') = μ Tel₁') (hop₂ : Γ.resolveAt? ρ (μ Tel₂') = μ Tel₂')
    (hI₁ : Tel₁.identityEntries = Tel₁'.identityEntries)
    (hI₂ : Tel₂.identityEntries = Tel₂'.identityEntries) :
    ∃ H, Form.pair Tel₁ Tel₂ F G = some H ∧ FormTyped Γ ρ H S (μ (Tel₁' ++ Tel₂')) := by
  have hopA : Γ.resolveAt? ρ (μ (Tel₁' ++ Tel₂')) = μ (Tel₁' ++ Tel₂') := by
    rw [Ctx.resolveAt?_obj, Telescope.openAt?_append,
      Ctx.resolveAt?_opened hop₁, Ctx.resolveAt?_opened hop₂]
  by_cases hF0' : F.isBot = true
  · obtain rfl := Form.isBot_eq_true.mp hF0'
    cases hF with
    | bot hS => exact ⟨.bot, by simp [Form.pair], .bot hS⟩
  have hF0 : F ≠ .bot := fun h => hF0' (Form.isBot_eq_true.mpr h)
  by_cases hG0' : G.isBot = true
  · obtain rfl := Form.isBot_eq_true.mp hG0'
    cases hG with
    | bot hS => exact ⟨.bot, by cases F <;> simp [Form.pair], .bot hS⟩
  have hG0 : G ≠ .bot := fun h => hG0' (Form.isBot_eq_true.mpr h)
  by_cases hTT' : F.isTop = true ∧ G.isTop = true
  · obtain ⟨rfl, rfl⟩ :=
      (⟨Form.isTop_eq_true.mp hTT'.1, Form.isTop_eq_true.mp hTT'.2⟩ : F = .top ∧ G = .top)
    refine ⟨.top, by simp [Form.pair], .top ?_⟩
    cases hF with
    | top hT₁ =>
      cases hG with
      | top hT₂ =>
        rw [hop₁] at hT₁; rw [hop₂] at hT₂
        obtain rfl := Ty.obj.inj hT₁
        obtain rfl := Ty.obj.inj hT₂
        exact hopA
  have hpair : Form.pair Tel₁ Tel₂ F G =
      (if F.absorbs then some F
       else if G.absorbs then some G
       else do
        let Es₁ ← F.freeEntries Tel₁
        let Es₂ ← G.freeEntries Tel₂
        pure (.into (Es₁ ++ Es₂))) := by
    have hTT : ¬ (F = .top ∧ G = .top) := fun h =>
      hTT' ⟨Form.isTop_eq_true.mpr h.1, Form.isTop_eq_true.mpr h.2⟩
    cases F <;> cases G <;> simp_all [Form.pair]
  by_cases hab1 : F.absorbs = true
  · exact ⟨F, by rw [hpair, if_pos hab1], Form.absorbs_typed F _ _ _ hab1 hF⟩
  by_cases hab2 : G.absorbs = true
  · exact ⟨G, by rw [hpair, if_neg hab1, if_pos hab2], Form.absorbs_typed G _ _ _ hab2 hG⟩
  obtain ⟨Es₁, hEs₁, hT₁⟩ :=
    Form.freeEntries_typed F hF hop₁ hI₁ (by simpa using hab1)
  obtain ⟨Es₂, hEs₂, hT₂⟩ :=
    Form.freeEntries_typed G hG hop₂ hI₂ (by simpa using hab2)
  refine ⟨.into (Es₁ ++ Es₂), ?_, .into hopA (hT₁.append hT₂)⟩
  rw [hpair, if_neg hab1, if_neg hab2]
  simp [hEs₁, hEs₂]

/-! ## Applying a typed object form to a typed view -/

/-- Concatenation of typed views. -/
theorem ViewTyped.append {r : BVar s .var} {V₁ V₂ : View s} {Tel₁ Tel₂ : Telescope (s,x)}
    (h₁ : Γ ⊨[r, σ] V₁ : Tel₁) (h₂ : Γ ⊨[r, σ] V₂ : Tel₂) :
    Γ ⊨[r, σ] V₁ ++ V₂ : Tel₁ ++ Tel₂ := by
  induction h₂ with
  | nil => exact h₁
  | le _ hF ih => exact .le ih hF
  | eq _ hE ih => exact .eq ih hE
  | has _ hH ih => exact .has ih hH
  | bnd _ hG ih => exact .bnd ih hG

/-- A closed side instantiated at a root is a typed coercion form. -/
theorem SideTyped.inst (r : BVar s .var) {F : Form s} {S X : Ty (s,x)}
    (h : SideTyped Γ F S X) : Γ ⊨ F : S⟦r⟧ ≤ X⟦r⟧ := by
  cases h with
  | id => exact .id rfl
  | closed hF => rw [Ty.weaken_substVar, Ty.weaken_substVar]; exact hF

end

/-! ## Fuel monotonicity and determinism -/

section
variable (σ : Store s)

theorem entryAt_succ (n : Nat) (a : Atom s) (C : Form s) (V : View s)
    (E : Entry s) (P : PropForm s) (h : Entry.at σ n a C V E = some P) :
    Entry.at σ (n + 1) a C V E = some P := by
  cases n with
  | zero => simp [Entry.at] at h
  | succ n => cases E <;> exact h

theorem entriesAt_succ : ∀ (n : Nat) (a : Atom s) (C : Form s) (V : View s)
    (Es : Entries s) (V' : View s), entriesAt σ n a C V Es = some V' →
      entriesAt σ (n + 1) a C V Es = some V'
  | 0, _, _, _, _, _, h => by simp [entriesAt] at h
  | n + 1, a, C, V, Es, V', h => by
      cases Es with
      | nil => exact h
      | cons Es E =>
          cases he : entriesAt σ n a C V Es with
          | none => simp [entriesAt, he] at h
          | some V₀ =>
              cases hE : Entry.at σ n a C V E with
              | none => simp [entriesAt, he, hE] at h
              | some P =>
                  simpa [entriesAt, he, hE, entriesAt_succ n a C V Es V₀ he,
                    entryAt_succ σ n a C V E P hE] using h

theorem entriesAt_le {σ : Store s} {n n' : Nat} {a : Atom s} {C : Form s} {V : View s} {Es : Entries s}
    {V' : View s} (h : n ≤ n') (hV : entriesAt σ n a C V Es = some V') :
    entriesAt σ n' a C V Es = some V' := by
  induction h with
  | refl => exact hV
  | step _ ih => exact entriesAt_succ σ _ a C V Es V' ih

theorem normalizer_succ : ∀ n : Nat,
    (∀ (e : LeCo s) (F : Form s), σ ⊢ e ⇓[n] F → σ ⊢ e ⇓[(n + 1)] F) ∧
    (∀ (p : Side s) (F : Form s), sideForm σ n p = some F → sideForm σ (n + 1) p = some F) ∧
    (∀ (m : Morphism s) (Es : Entries s), σ ⊢ m ⇓ₘ[n] Es → σ ⊢ m ⇓ₘ[(n + 1)] Es) ∧
    (∀ (a : Atom s) (V : View s), σ ⊢ a ⇓ᵥ[n] V → σ ⊢ a ⇓ᵥ[(n + 1)] V) ∧
    (∀ (F : Form s) (a : Atom s) (V : View s),
      viewThrough σ n F a = some V → viewThrough σ (n + 1) F a = some V) ∧
    (∀ (x : BVar s .var) (h : Has s) (p : BVar s .var × Label),
      σ ⊢ x ; h ⇓ₕ[n] p → σ ⊢ x ; h ⇓ₕ[(n + 1)] p) ∧
    (∀ (a : Atom s) (p : Form s), σ ⊢ a ⇓ᶜ[n] p → σ ⊢ a ⇓ᶜ[(n + 1)] p) ∧
    (∀ (a : Atom s) (C : Form s) (E : FreeEntry s) (P : PropForm s),
      FreeEntry.at σ n a C E = some P → FreeEntry.at σ (n + 1) a C E = some P) ∧
    (∀ (a : Atom s) (C : Form s) (Es : FreeEntries s) (V' : View s),
      freeEntriesAt σ n a C Es = some V' → freeEntriesAt σ (n + 1) a C Es = some V')
  | 0 => by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e F h; rw [hnf] at h; cases h
      · intro p F h; rw [sideForm] at h; cases h
      · intro m Es h; rw [entries] at h; cases h
      · intro a V h; rw [view] at h; cases h
      · intro F a V h; rw [viewThrough] at h; cases h
      · intro x hh p h; rw [hasView] at h; cases h
      · intro a p h; rw [closedAtomForm] at h; cases h
      · intro a C E P h; rw [FreeEntry.at] at h; cases h
      · intro a C Es V' h; rw [freeEntriesAt] at h; cases h
  | n + 1 => by
      obtain ⟨ih1, ih0, ih2, ih3, ih4, ih5, ih6, ih7, ih8⟩ := normalizer_succ n
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e F h
        cases e with
        | refl T => rw [hnf] at h; rw [hnf]; exact h
        | top T => rw [hnf] at h; rw [hnf]; exact h
        | bot T => rw [hnf] at h; rw [hnf]; exact h
        | eqToLe φ => rw [hnf] at h; rw [hnf]; exact h
        | pi d c => rw [hnf] at h; rw [hnf]; exact h
        | bound Tel i => rw [hnf] at h; rw [hnf]; exact h
        | intoBnd e =>
            cases he : hnf σ n e with
            | none => simp [hnf, he] at h
            | some F₁ => simpa [hnf, he, ih1 e F₁ he] using h
        | obj Tel m =>
            cases hm : entries σ n m with
            | none => simp [hnf, hm] at h
            | some Es => simpa [hnf, hm, ih2 m Es hm] using h
        | pair Tel₁ Tel₂ e f =>
            cases he : hnf σ n e with
            | none => simp [hnf, he] at h
            | some F₁ =>
                cases hf : hnf σ n f with
                | none => simp [hnf, he, hf] at h
                | some G => simpa [hnf, he, hf, ih1 e F₁ he, ih1 f G hf] using h
        | trans e f =>
            cases he : hnf σ n e with
            | none => simp [hnf, he] at h
            | some F₁ =>
                cases hf : hnf σ n f with
                | none => simp [hnf, he, hf] at h
                | some G => simpa [hnf, he, hf, ih1 e F₁ he, ih1 f G hf] using h
        | member a e i =>
            cases he : hnf σ n e with
            | none => simp [hnf, he] at h
            | some F₁ =>
                cases hv : viewThrough σ n F₁ a with
                | none => simp [hnf, he, hv] at h
                | some V => simpa [hnf, he, hv, ih1 e F₁ he, ih4 F₁ a V hv] using h
      · intro p F h
        cases p with
        | none => rw [sideForm] at h; rw [sideForm]; exact h
        | some e =>
            rw [sideForm] at h; rw [sideForm]
            exact ih1 e F h
      · intro m Es h
        cases m with
        | nil => rw [entries] at h; rw [entries]; exact h
        | le m pre hh post =>
            cases hm : entries σ n m with
            | none => simp [entries, hm] at h
            | some Es₀ =>
                cases hpre : sideForm σ n pre with
                | none => simp [entries, hm, hpre] at h
                | some F =>
                    cases hpost : sideForm σ n post with
                    | none => simp [entries, hm, hpre, hpost] at h
                    | some G =>
                        simpa [entries, hm, hpre, hpost, ih2 m Es₀ hm, ih0 pre F hpre,
                          ih0 post G hpost] using h
        | leTrans m p q =>
            cases hm : entries σ n m with
            | none => simp [entries, hm] at h
            | some Es₀ =>
                cases hp : entries σ n p with
                | none => simp [entries, hm, hp] at h
                | some Es₁ =>
                    cases hq : entries σ n q with
                    | none =>
                        cases Es₁ with
                        | nil => simp [entries, hm, hp] at h
                        | cons Es₁ E₁ => cases Es₁ <;> simp [entries, hm, hp, hq] at h
                    | some Es₂ =>
                        simpa [entries, hm, hp, hq, ih2 m Es₀ hm, ih2 p Es₁ hp,
                          ih2 q Es₂ hq] using h
        | eq m j b =>
            cases hm : entries σ n m with
            | none => simp [entries, hm] at h
            | some Es₀ => simpa [entries, hm, ih2 m Es₀ hm] using h
        | has m j =>
            cases hm : entries σ n m with
            | none => simp [entries, hm] at h
            | some Es₀ => simpa [entries, hm, ih2 m Es₀ hm] using h
        | bnd m e =>
            cases hm : entries σ n m with
            | none => simp [entries, hm] at h
            | some Es₀ =>
                cases he : hnf σ n e with
                | none => simp [entries, hm, he] at h
                | some F => simpa [entries, hm, he, ih2 m Es₀ hm, ih1 e F he] using h
      · intro a V h
        cases a with
        | var x => rw [view] at h; rw [view]; exact h
        | cast a e =>
            cases he : hnf σ n e with
            | none => simp [view, he] at h
            | some F => simp [view, ih1 e F he, ih4 F a V (by simpa [view, he] using h)]
        | foldSelf Tel a => simp only [view] at h ⊢; exact ih3 a V h
        | unfoldSelf a => simp only [view] at h ⊢; exact ih3 a V h
        | both Tel₁ Tel₂ a b =>
            cases ha : view σ n a with
            | none => simp [view, ha] at h
            | some V₁ =>
                cases hb : view σ n b with
                | none => simp [view, ha, hb] at h
                | some V₂ => simpa [view, ha, hb, ih3 a V₁ ha, ih3 b V₂ hb] using h
      · intro F a V h
        cases F with
        | id => simp only [viewThrough] at h ⊢; exact ih3 a V h
        | obj Es =>
            cases hv : view σ n a with
            | none => simp [viewThrough, hv] at h
            | some V₀ =>
                cases hc : closedAtomForm σ n a with
                | none => simp [viewThrough, hv, hc] at h
                | some C₀ =>
                    have h' : entriesAt σ n a C₀ V₀ Es = some V := by
                      simpa [viewThrough, hv, hc] using h
                    simpa [viewThrough, ih3 a V₀ hv, ih6 a _ hc] using entriesAt_succ σ n a C₀ V₀ Es V h'
        | into Es =>
            cases hc : closedAtomForm σ n a with
            | none => simp [viewThrough, hc] at h
            | some C₀ =>
                have h' : freeEntriesAt σ n a C₀ Es = some V := by
                  simpa [viewThrough, hc] using h
                simpa [viewThrough, ih6 a C₀ hc] using ih8 a C₀ Es V h'
        | bnd i F =>
            cases hv : view σ n a with
            | none => simp [viewThrough, hv] at h
            | some V₀ =>
                cases hg : V₀.get? i with
                | none => simp [viewThrough, hv, hg] at h
                | some P =>
                    cases hb : P.bndForm? with
                    | none => simp [viewThrough, hv, hg, hb] at h
                    | some G =>
                        cases hcm : G.combine F with
                        | none => simp [viewThrough, hv, hg, hb, hcm] at h
                        | some H =>
                            have h' : viewThrough σ n H (.var a.root) = some V := by
                              simpa [viewThrough, hv, hg, hb, hcm] using h
                            simpa [viewThrough, ih3 a V₀ hv, hg, hb, hcm] using
                              ih4 H (.var a.root) V h'
        | pi d c => rw [viewThrough] at h; rw [viewThrough]; exact h
        | top => rw [viewThrough] at h; rw [viewThrough]; exact h
        | bot => rw [viewThrough] at h; rw [viewThrough]; exact h
      · intro x hh p hp
        cases hh with
        | field ℓ => rw [hasView] at hp; rw [hasView]; exact hp
        | member a e i =>
            cases he : hnf σ n e with
            | none => simp [hasView, he] at hp
            | some F =>
                cases hv : viewThrough σ n F a with
                | none => simp [hasView, he, hv] at hp
                | some V => simpa [hasView, he, hv, ih1 e F he, ih4 F a V hv] using hp
      · intro a p h
        cases a with
        | var x => rw [closedAtomForm] at h; rw [closedAtomForm]; exact h
        | cast a e =>
            cases hc : closedAtomForm σ n a with
            | none => simp [closedAtomForm, hc] at h
            | some q =>
                cases he : hnf σ n e with
                | none => simp [closedAtomForm, hc, he] at h
                | some G =>
                    simpa [closedAtomForm, hc, he, ih6 a q hc, ih1 e G he] using h
        | foldSelf Tel a =>
            cases hc : closedAtomForm σ n a with
            | none => simp [closedAtomForm, hc] at h
            | some q => simpa [closedAtomForm, hc, ih6 a q hc] using h
        | unfoldSelf a =>
            cases hc : closedAtomForm σ n a with
            | none => simp [closedAtomForm, hc] at h
            | some q => simpa [closedAtomForm, hc, ih6 a q hc] using h
        | both Tel₁ Tel₂ a b =>
            cases hc : closedAtomForm σ n a with
            | none => simp [closedAtomForm, hc] at h
            | some q =>
                cases hd : closedAtomForm σ n b with
                | none => simp [closedAtomForm, hc, hd] at h
                | some q' =>
                    simpa [closedAtomForm, hc, hd, ih6 a q hc, ih6 b q' hd] using h
      · intro a C E P h
        cases E with
        | bnd G => simp only [FreeEntry.at] at h ⊢; exact h
        | thru H E =>
            cases hv : viewThrough σ n H a with
            | none => simp [FreeEntry.at, hv] at h
            | some V₁ => simpa [FreeEntry.at, hv, ih4 H a V₁ hv] using h
      · intro a C Es V' h
        cases Es with
        | nil => simp only [freeEntriesAt] at h ⊢; exact h
        | cons Es₀ E =>
            cases he : freeEntriesAt σ n a C Es₀ with
            | none => simp [freeEntriesAt, he] at h
            | some V₀ =>
                cases hE : FreeEntry.at σ n a C E with
                | none => simp [freeEntriesAt, he, hE] at h
                | some P =>
                    simpa [freeEntriesAt, he, hE, ih8 a C Es₀ V₀ he,
                      ih7 a C E P hE] using h

variable {σ}

theorem hnf_le {n n' : Nat} {e : LeCo s} {F : Form s} (h : n ≤ n') (hF : σ ⊢ e ⇓[n] F) :
    σ ⊢ e ⇓[n'] F := by
  induction h with
  | refl => exact hF
  | step _ ih => exact (normalizer_succ σ _).1 e F ih

theorem sideForm_le {n n' : Nat} {p : Side s} {F : Form s} (h : n ≤ n')
    (hF : sideForm σ n p = some F) : sideForm σ n' p = some F := by
  induction h with
  | refl => exact hF
  | step _ ih => exact (normalizer_succ σ _).2.1 p F ih

theorem entries_le {n n' : Nat} {m : Morphism s} {Es : Entries s} (h : n ≤ n')
    (hE : σ ⊢ m ⇓ₘ[n] Es) : σ ⊢ m ⇓ₘ[n'] Es := by
  induction h with
  | refl => exact hE
  | step _ ih => exact (normalizer_succ σ _).2.2.1 m Es ih

theorem view_le {n n' : Nat} {a : Atom s} {V : View s} (h : n ≤ n') (hV : σ ⊢ a ⇓ᵥ[n] V) :
    σ ⊢ a ⇓ᵥ[n'] V := by
  induction h with
  | refl => exact hV
  | step _ ih => exact (normalizer_succ σ _).2.2.2.1 a V ih

theorem viewThrough_le {n n' : Nat} {F : Form s} {a : Atom s} {V : View s} (h : n ≤ n')
    (hV : viewThrough σ n F a = some V) : viewThrough σ n' F a = some V := by
  induction h with
  | refl => exact hV
  | step _ ih => exact (normalizer_succ σ _).2.2.2.2.1 F a V ih

theorem hasView_le {n n' : Nat} {x : BVar s .var} {hh : Has s} {p : BVar s .var × Label}
    (h : n ≤ n') (hp : σ ⊢ x ; hh ⇓ₕ[n] p) : σ ⊢ x ; hh ⇓ₕ[n'] p := by
  induction h with
  | refl => exact hp
  | step _ ih => exact (normalizer_succ σ _).2.2.2.2.2.1 x hh p ih

theorem closedAtomForm_succ (n : Nat) (a : Atom s) (r : Form s)
    (h : σ ⊢ a ⇓ᶜ[n] r) : σ ⊢ a ⇓ᶜ[(n + 1)] r :=
  (normalizer_succ σ n).2.2.2.2.2.2.1 a r h

theorem freeEntriesAt_le {n n' : Nat} {a : Atom s} {C : Form s} {Es : FreeEntries s}
    {V' : View s} (h : n ≤ n') (hV : freeEntriesAt σ n a C Es = some V') :
    freeEntriesAt σ n' a C Es = some V' := by
  induction h with
  | refl => exact hV
  | step _ ih => exact (normalizer_succ σ _).2.2.2.2.2.2.2.2 a C Es V' ih

theorem closedAtomForm_le {n n' : Nat} {a : Atom s} {r : Form s} (h : n ≤ n')
    (hr : σ ⊢ a ⇓ᶜ[n] r) : σ ⊢ a ⇓ᶜ[n'] r := by
  induction h with
  | refl => exact hr
  | step _ ih => exact closedAtomForm_succ _ a r ih

/-! ## Determinism -/

theorem hnf_det {n₁ n₂ : Nat} {e : LeCo s} {F₁ F₂ : Form s}
    (h₁ : σ ⊢ e ⇓[n₁] F₁) (h₂ : σ ⊢ e ⇓[n₂] F₂) : F₁ = F₂ :=
  Option.some.inj ((hnf_le (Nat.le_max_left n₁ n₂) h₁).symm.trans (hnf_le (Nat.le_max_right n₁ n₂) h₂))

theorem view_det {n₁ n₂ : Nat} {a : Atom s} {V₁ V₂ : View s}
    (h₁ : σ ⊢ a ⇓ᵥ[n₁] V₁) (h₂ : σ ⊢ a ⇓ᵥ[n₂] V₂) : V₁ = V₂ :=
  Option.some.inj ((view_le (Nat.le_max_left n₁ n₂) h₁).symm.trans (view_le (Nat.le_max_right n₁ n₂) h₂))

theorem closedAtomForm_det {n₁ n₂ : Nat} {a : Atom s} {r₁ r₂ : Form s}
    (h₁ : σ ⊢ a ⇓ᶜ[n₁] r₁) (h₂ : σ ⊢ a ⇓ᶜ[n₂] r₂) : r₁ = r₂ :=
  Option.some.inj ((closedAtomForm_le (Nat.le_max_left n₁ n₂) h₁).symm.trans
    (closedAtomForm_le (Nat.le_max_right n₁ n₂) h₂))

end

section
variable {σ : Store s} {Γ : Ctx s} {r : BVar s .var}

/-! ## The view of an atom through a typed form -/

/-- The view of the literal at a root is typed at the root's type. -/
def RootViewTyped (Γ : Ctx s) (σ : Store s) (r : BVar s .var) : Prop :=
  (∀ Tel : Telescope (s,x), Γ.resolve (Γ.lookupTy r) = μ Tel →
      Γ ⊨[r, σ] ((σ.lookup r).precView r) : Tel) ∧
    Γ.resolve (Γ.lookupTy r) ≠ ⊥

theorem Ty.unfoldAt_eq_bot {r : BVar s .var} {X : Ty s} (h : X.unfoldAt r = ⊥) : X = ⊥ := by
  cases X <;> simp [Ty.unfoldAt] at h ⊢

theorem Ty.unfoldAt_eq_obj {r : BVar s .var} {X : Ty s} {Tel : Telescope (s,x)}
    (h : X.unfoldAt r = μ Tel) : ∃ Tel₀, X = μ Tel₀ ∧ (Tel₀⟦r⟧)↑ = Tel := by
  cases X with
  | obj Tel₀ => exact ⟨Tel₀, rfl, Ty.obj.inj h⟩
  | bot => simp [Ty.unfoldAt] at h
  | sel _ _ => simp [Ty.unfoldAt] at h
  | pi _ _ => simp [Ty.unfoldAt] at h

/-- The view of the root variable, at the shapes opened at the root. -/
theorem RootViewTyped.opened (hroot : RootViewTyped Γ σ r) :
    (∀ Tel : Telescope (s,x), Γ.resolveAt? (some r) (Γ.lookupTy r) = μ Tel →
        Γ ⊨[r, σ] ((σ.lookup r).precView r) : Tel) ∧
      Γ.resolveAt? (some r) (Γ.lookupTy r) ≠ ⊥ := by
  refine ⟨fun Tel h => ?_, fun h => hroot.2 (Ty.unfoldAt_eq_bot h)⟩
  obtain ⟨Tel₀, h₀, rfl⟩ := Ty.unfoldAt_eq_obj h
  exact ViewTyped_unfold (hroot.1 Tel₀ h₀)

/-! ## Applying typed entries to the view of an atom -/

/-- Instantiating one typed entry at the typed view of the object type the
entry reads. -/
theorem EntryTyped.at_typed {r : BVar s .var} {M : Ty s} {TelM : Telescope (s,x)}
    {E : LocalEntry s} {P : Proposition (s,x)} {V : View s}
    (hM : Γ.resolveAt? (some r) M = μ TelM)
    (hV : Γ ⊨[r, σ] V : TelM) (hE : EntryTyped Γ (some r) TelM E P) :
    ∃ Q, LocalEntry.at V E = some Q ∧
      ∀ {V₀ : View s} {Tel₀ : Telescope (s,x)},
        Γ ⊨[r, σ] V₀ : Tel₀ → Γ ⊨[r, σ] V₀ ▹ Q : Tel₀ ▹ P := by
  have hop : Γ.resolveAt? (some r) (μ TelM) = μ TelM := Ctx.resolveAt?_obj_self hM
  match hE with
  | .le (pre := pre) (post := post) hh hpre hpost =>
      have hpre' := hpre.inst r
      have hpost' := hpost.inst r
      cases hh with
      | le hAt =>
          obtain ⟨G, hG, hGt⟩ := hV.le_entry hAt
          obtain ⟨H₁, hH₁, hH₁t⟩ := Form.combine_typed hpre' hGt
          obtain ⟨H₂, hH₂, hH₂t⟩ := Form.combine_typed hH₁t hpost'
          exact ⟨.le H₂, by simp [LocalEntry.at, Hole.index, hG.get?, hH₁, hH₂],
            fun hV₀ => .le hV₀ hH₂t⟩
      | eq hAt =>
          obtain ⟨hq, hE'⟩ := hV.eq_entry hAt
          obtain ⟨H₁, hH₁, hH₁t⟩ := Form.combine_typed hpre' (FormTyped.id hE')
          obtain ⟨H₂, hH₂, hH₂t⟩ := Form.combine_typed hH₁t hpost'
          exact ⟨.le H₂, by simp [LocalEntry.at, Hole.index, hq.get?, hH₁, hH₂],
            fun hV₀ => .le hV₀ hH₂t⟩
      | eqSym hAt =>
          obtain ⟨hq, hE'⟩ := hV.eq_entry hAt
          obtain ⟨H₁, hH₁, hH₁t⟩ := Form.combine_typed hpre' (FormTyped.id hE'.symm)
          obtain ⟨H₂, hH₂, hH₂t⟩ := Form.combine_typed hH₁t hpost'
          exact ⟨.le H₂, by simp [LocalEntry.at, Hole.index, hq.get?, hH₁, hH₂],
            fun hV₀ => .le hV₀ hH₂t⟩
  | .trans hpre hl hr hpost =>
      obtain ⟨Q₁, hQ₁, ht₁⟩ := EntryTyped.at_typed hM hV hl
      obtain ⟨Q₂, hQ₂, ht₂⟩ := EntryTyped.at_typed hM hV hr
      cases ht₁ (ViewTyped.nil (Γ := Γ) (r := r) (σ := σ)) with
      | le _ hF₁ =>
          cases ht₂ (ViewTyped.nil (Γ := Γ) (r := r) (σ := σ)) with
          | le _ hF₂ =>
              obtain ⟨F, hF, htF⟩ := Form.combine_typed (hpre.inst r) hF₁
              obtain ⟨G, hG, htG⟩ := Form.combine_typed htF hF₂
              obtain ⟨H, hH, htH⟩ := Form.combine_typed htG (hpost.inst r)
              exact ⟨.le H, by simp [LocalEntry.at, hQ₁, hQ₂, hF, hG, hH],
                fun hV₀ => .le hV₀ htH⟩
  | .eq hAt =>
      obtain ⟨hq, hE'⟩ := hV.eq_entry hAt
      exact ⟨.eq, by simp [LocalEntry.at, hq.get?], fun hV₀ => .eq hV₀ hE'⟩
  | .eqSym hAt =>
      obtain ⟨hq, hE'⟩ := hV.eq_entry hAt
      exact ⟨.eq, by simp [LocalEntry.at, hq.get?], fun hV₀ => .eq hV₀ hE'.symm⟩
  | .has (ℓ := ℓ) hAt =>
      obtain ⟨hq, hHF⟩ := hV.has_entry hAt
      exact ⟨.has r ℓ, by simp [LocalEntry.at, hq.get?], fun hV₀ => .has hV₀ hHF⟩
  | .bnd (j := k) hG =>
      cases hG with
      | bnd hM' hAt hid =>
          rw [hop] at hM'
          obtain rfl := Ty.obj.inj hM'
          cases hid with
          | id hres =>
              obtain ⟨G, hG, hGt⟩ := hV.bnd_entry hAt
              rw [Ty.weaken_substVar] at hGt
              exact ⟨.bnd G, by simp [LocalEntry.at, hG.get?],
                fun hV₀ => .bnd hV₀ (by simpa using hGt.tgtRes hres)⟩
  | .bndId hAt =>
      obtain ⟨G, hG, hGt⟩ := hV.bnd_entry hAt
      exact ⟨.bnd G, by simp [LocalEntry.at, hG.get?], fun hV₀ => .bnd hV₀ hGt⟩

/-- Applying typed view-free entries at a root: the view of the source is
consulted only through the routes of the entries, which are sub-forms. -/
theorem entriesAtBnds_typed {r : BVar s .var} {S : Ty s} {C : Form s} {a : Atom s}
    (hC : Γ ⊨[r] C : Γ.lookupTy r ≤ S) :
    ∀ {Es : FreeEntries s} {Tel : Telescope (s,x)},
      (∀ (H : Form s) (M : Ty s) (TelM : Telescope (s,x)), sizeOf H < sizeOf Es →
        Γ ⊨[r] H : S ≤ M → Γ.resolveAt? (some r) M = μ TelM →
        ∃ m V'', viewThrough σ m H a = some V'' ∧ Γ ⊨[r, σ] V'' : TelM) →
      BndsTyped Γ (some r) S Es Tel →
      ∃ m V', freeEntriesAt σ m a C Es = some V' ∧ Γ ⊨[r, σ] V' : Tel
  | _, _, _, .nil => ⟨1, .nil, rfl, .nil⟩
  | _, _, hIH, .cons hB' hG => by
      obtain ⟨m, V', hV', hT⟩ :=
        entriesAtBnds_typed hC (fun H M TelM hlt => hIH H M TelM (by simp; omega)) hB'
      obtain ⟨H, hH, hHt⟩ := Form.combine_typed hC hG
      refine ⟨m + 2, V' ▹ .bnd H, ?_, .bnd hT (by rwa [Ty.weaken_substVar])⟩
      simp [freeEntriesAt, freeEntriesAt_le (Nat.le_succ m) hV', FreeEntry.at, hH]
  | _, _, hIH, .thru hB' hH hM hE => by
      obtain ⟨m₁, V₁, hV₁, hT₁⟩ :=
        entriesAtBnds_typed hC (fun H' M' TelM' hlt => hIH H' M' TelM' (by simp; omega)) hB'
      obtain ⟨m₂, V₂, hV₂, hT₂⟩ := hIH _ _ _ (by simp; omega) hH hM
      obtain ⟨Q, hQ, hQt⟩ := EntryTyped.at_typed hM hT₂ hE
      refine ⟨max m₁ m₂ + 2, V₁ ▹ Q, ?_, hQt hT₁⟩
      have h₁ := freeEntriesAt_le (σ := σ) (a := a) (C := C)
        (Nat.le_trans (Nat.le_max_left m₁ m₂) (Nat.le_succ _)) hV₁
      have h₂ := viewThrough_le (σ := σ) (Nat.le_max_right m₁ m₂) hV₂
      simp [freeEntriesAt, h₁, FreeEntry.at, h₂, hQ]

/-- Applying typed entries to a typed view at a root. -/
theorem entriesAt_typed {r : BVar s .var} {Tel₁ : Telescope (s,x)}
    {V : View s} {C : Form s} {S : Ty s} (a : Atom s)
    (hC : Γ ⊨[r] C : Γ.lookupTy r ≤ S) (hS : Γ.resolveAt r S = μ Tel₁)
    (hV : Γ ⊨[r, σ] V : Tel₁) :
    ∀ {Es : Entries s} {Tel₂ : Telescope (s,x)}, EntriesTyped Γ (some r) Tel₁ Es Tel₂ →
      ∃ m V', entriesAt σ m a C V Es = some V' ∧ Γ ⊨[r, σ] V' : Tel₂
  | _, _, .nil => ⟨1, .nil, rfl, .nil⟩
  | _, _, .le hEs' hh hpre hpost => by
      obtain ⟨m, V', hV', hT⟩ := entriesAt_typed a hC hS hV hEs'
      obtain ⟨Q, hQ, hQt⟩ := EntryTyped.at_typed hS hV (.le hh hpre hpost)
      refine ⟨m + 2, V' ▹ Q, ?_, hQt hT⟩
      have h₁ := entriesAt_le (Nat.le_succ m) hV'
      simp [entriesAt, h₁, Entry.at, hQ]
  | _, _, .trans hEs' hp hl hr hq => by
      obtain ⟨m, V', hV', hT⟩ := entriesAt_typed a hC hS hV hEs'
      obtain ⟨Q, hQ, hQt⟩ := EntryTyped.at_typed hS hV (.trans hp hl hr hq)
      refine ⟨m + 2, V' ▹ Q, ?_, hQt hT⟩
      have h₁ := entriesAt_le (Nat.le_succ m) hV'
      simp [entriesAt, h₁, Entry.at, hQ]
  | _, _, .eq hEs' hAt => by
      obtain ⟨m, V', hV', hT⟩ := entriesAt_typed a hC hS hV hEs'
      obtain ⟨Q, hQ, hQt⟩ := EntryTyped.at_typed hS hV (.eq hAt)
      refine ⟨m + 2, V' ▹ Q, ?_, hQt hT⟩
      have h₁ := entriesAt_le (Nat.le_succ m) hV'
      simp [entriesAt, h₁, Entry.at, hQ]
  | _, _, .eqSym hEs' hAt => by
      obtain ⟨m, V', hV', hT⟩ := entriesAt_typed a hC hS hV hEs'
      obtain ⟨Q, hQ, hQt⟩ := EntryTyped.at_typed hS hV (.eqSym hAt)
      refine ⟨m + 2, V' ▹ Q, ?_, hQt hT⟩
      have h₁ := entriesAt_le (Nat.le_succ m) hV'
      simp [entriesAt, h₁, Entry.at, hQ]
  | _, _, .has hEs' hAt => by
      obtain ⟨m, V', hV', hT⟩ := entriesAt_typed a hC hS hV hEs'
      obtain ⟨Q, hQ, hQt⟩ := EntryTyped.at_typed hS hV (.has hAt)
      refine ⟨m + 2, V' ▹ Q, ?_, hQt hT⟩
      have h₁ := entriesAt_le (Nat.le_succ m) hV'
      simp [entriesAt, h₁, Entry.at, hQ]
  | _, _, .bnd hEs' hG => by
      have hSA : Γ.resolveAt? (some r) S = μ Tel₁ := hS
      have hop : Γ.resolveAt? (some r) (μ Tel₁) = μ Tel₁ := Ctx.resolveAt?_obj_self hSA
      have hCT : Γ ⊨[r] C : Γ.lookupTy r ≤ μ Tel₁ := hC.tgtRes (hSA.trans hop.symm)
      obtain ⟨m, V', hV', hT⟩ := entriesAt_typed a hC hS hV hEs'
      obtain ⟨H, hH, hHt⟩ := Form.combine_typed hCT hG
      refine ⟨m + 2, V' ▹ .bnd H, ?_, .bnd hT (by rwa [Ty.weaken_substVar])⟩
      simp [entriesAt, entriesAt_le (Nat.le_succ m) hV', Entry.at, hH]
  | _, _, .bndId (X := X) (j := j) hEs' hAt => by
      have hSA : Γ.resolveAt? (some r) S = μ Tel₁ := hS
      obtain ⟨m, V', hV', hT⟩ := entriesAt_typed a hC hS hV hEs'
      obtain ⟨Q, hQ, hQt⟩ := EntryTyped.at_typed hS hV (.bndId hAt)
      refine ⟨m + 2, V' ▹ Q, ?_, hQt hT⟩
      have h₁ := entriesAt_le (Nat.le_succ m) hV'
      simp [entriesAt, h₁, Entry.at, hQ]

/-- The view of the root variable through a typed form. -/
theorem viewThroughVar_typed {r : BVar s .var} (hroot : RootViewTyped Γ σ r) :
    ∀ (k : Nat) (F : Form s) (T : Ty s), sizeOf F ≤ k → Γ ⊨[r] F : Γ.lookupTy r ≤ T →
      ∃ m V', viewThrough σ m F (.var r) = some V' ∧
        (∀ Tel : Telescope (s,x), Γ.resolveAt? (some r) T = μ Tel → Γ ⊨[r, σ] V' : Tel) ∧
        Γ.resolveAt? (some r) T ≠ ⊥
  | 0, F, _, hk, _ => by cases F <;> simp at hk
  | k + 1, F, T, hk, hF => by
    obtain ⟨hrv, hrb⟩ := hroot.opened
    have hview : ∀ n : Nat, view σ (n + 1) (.var r) = some ((σ.lookup r).precView r) := fun _ => rfl
    have hchain : ∀ n : Nat, closedAtomForm σ (n + 1) (.var r) = some .id := fun _ => rfl
    have hCid : Γ ⊨[r] (Form.id) : Γ.lookupTy r ≤ Γ.lookupTy r := .id rfl
    match hF with
    | .bot hS => exact absurd hS hrb
    | .top hT =>
        refine ⟨1, .nil, rfl, fun Tel h => ?_, ?_⟩
        · rw [hT] at h
          obtain rfl := Ty.obj.inj (by simpa using h : (μ .nil : Ty s) = μ Tel)
          exact .nil
        · rw [hT]; simp
    | .id hres =>
        exact ⟨2, _, by simp [viewThrough, hview],
          fun Tel h => hrv Tel (hres.trans h), by rw [← hres]; exact hrb⟩
    | .pi _ hT _ _ =>
        refine ⟨1, .nil, rfl, fun Tel h => ?_, ?_⟩
        · rw [hT] at h; exact absurd h (by simp)
        · rw [hT]; simp
    | .obj hS hT hEs =>
        obtain ⟨m, V', hV', hT'⟩ := entriesAt_typed (.var r) hCid hS (hrv _ hS) hEs
        refine ⟨m + 2, V', ?_, fun Tel h => ?_, ?_⟩
        · simp [viewThrough, hview, hchain, entriesAt_le (Nat.le_succ m) hV']
        · rw [hT] at h; obtain rfl := Ty.obj.inj h; exact hT'
        · rw [hT]; simp
    | .into (Es := Es) hT hB =>
        have hIH : ∀ (H : Form s) (M : Ty s) (TelM : Telescope (s,x)), sizeOf H < sizeOf Es →
            Γ ⊨[r] H : Γ.lookupTy r ≤ M → Γ.resolveAt? (some r) M = μ TelM →
            ∃ m V'', viewThrough σ m H (.var r) = some V'' ∧ Γ ⊨[r, σ] V'' : TelM := by
          intro H M TelM hlt hH hM
          have hsz : sizeOf H ≤ k := by simp at hk; omega
          obtain ⟨m, V'', hV'', hVt'', _⟩ := viewThroughVar_typed hroot k H M hsz hH
          exact ⟨m, V'', hV'', hVt'' _ hM⟩
        obtain ⟨m, V', hV', hT'⟩ :=
          entriesAtBnds_typed hCid hIH hB
        refine ⟨m + 2, V', ?_, fun Tel h => ?_, ?_⟩
        · simp [viewThrough, hchain, freeEntriesAt_le (Nat.le_succ m) hV']
        · rw [hT] at h; obtain rfl := Ty.obj.inj h; exact hT'
        · rw [hT]; simp
    | .bnd hS hAt _ =>
        obtain ⟨G, hG, _⟩ := (hrv _ hS).bnd_entry hAt
        exact absurd hG (Value.precView_noBnd r _ _ _)

/-- Applying a typed form to the typed view of an atom yields the typed view
of the target. -/
theorem viewThrough_typed_aux {a : Atom s} {V : View s} {C : Form s}
    {n : Nat} (hroot : RootViewTyped Γ σ a.root)
    (hV : σ ⊢ a ⇓ᵥ[n] V)
    (hC : σ ⊢ a ⇓ᶜ[n] C) :
    ∀ (k : Nat) (F : Form s) (S T : Ty s), sizeOf F ≤ k →
      Γ ⊨[a.root] F : S ≤ T →
      Γ ⊨[a.root] C : Γ.lookupTy a.root ≤ S →
      (∀ Tel : Telescope (s,x), Γ.resolveAt? (some a.root) S = μ Tel → Γ ⊨[a.root, σ] V : Tel) →
      Γ.resolveAt? (some a.root) S ≠ ⊥ →
      ∃ m V', viewThrough σ m F a = some V' ∧
        (∀ Tel : Telescope (s,x), Γ.resolveAt? (some a.root) T = μ Tel → Γ ⊨[a.root, σ] V' : Tel) ∧
        Γ.resolveAt? (some a.root) T ≠ ⊥
  | 0, F, _, _, hk, _, _, _, _ => by cases F <;> simp at hk
  | k + 1, F, S, T, hk, hF, hCt, hVt, hnb => by
    match hF with
    | .bot hS => exact absurd hS hnb
    | .top hT =>
        refine ⟨1, .nil, rfl, fun Tel h => ?_, ?_⟩
        · rw [hT] at h
          obtain rfl := Ty.obj.inj (by simpa using h : (μ .nil : Ty s) = μ Tel)
          exact .nil
        · rw [hT]; simp
    | .id hres =>
        exact ⟨n + 1, V, by simp [viewThrough, hV], fun Tel h => hVt Tel (hres.trans h),
          by rw [← hres]; exact hnb⟩
    | .pi _ hT _ _ =>
        refine ⟨1, .nil, rfl, fun Tel h => ?_, ?_⟩
        · rw [hT] at h; exact absurd h (by simp)
        · rw [hT]; simp
    | .obj hS hT hEs =>
        obtain ⟨m, V', hV', hT'⟩ := entriesAt_typed a hCt hS (hVt _ hS) hEs
        refine ⟨max n m + 1, V', ?_, fun Tel h => ?_, ?_⟩
        · simp [viewThrough, view_le (Nat.le_max_left n m) hV,
            closedAtomForm_le (Nat.le_max_left n m) hC,
            entriesAt_le (Nat.le_max_right n m) hV']
        · rw [hT] at h; obtain rfl := Ty.obj.inj h; exact hT'
        · rw [hT]; simp
    | .into (Es := Es) hT hB =>
        have hIH : ∀ (H : Form s) (M : Ty s) (TelM : Telescope (s,x)), sizeOf H < sizeOf Es →
            Γ ⊨[a.root] H : S ≤ M → Γ.resolveAt? (some a.root) M = μ TelM →
            ∃ m V'', viewThrough σ m H a = some V'' ∧ Γ ⊨[a.root, σ] V'' : TelM := by
          intro H M TelM hlt hH hM
          have hsz : sizeOf H ≤ k := by simp at hk; omega
          obtain ⟨m, V'', hV'', hVt'', _⟩ :=
            viewThrough_typed_aux hroot hV hC k H S M hsz hH hCt hVt hnb
          exact ⟨m, V'', hV'', hVt'' _ hM⟩
        obtain ⟨m, V', hV', hT'⟩ := entriesAtBnds_typed hCt hIH hB
        refine ⟨max n m + 1, V', ?_, fun Tel h => ?_, ?_⟩
        · simp [viewThrough, closedAtomForm_le (Nat.le_max_left n m) hC,
            freeEntriesAt_le (Nat.le_max_right n m) hV']
        · rw [hT] at h; obtain rfl := Ty.obj.inj h; exact hT'
        · rw [hT]; simp
    | .bnd hS hAt hF' =>
        obtain ⟨G, hG, hGt⟩ := (hVt _ hS).bnd_entry hAt
        rw [Ty.weaken_substVar] at hGt
        obtain ⟨H, hH, hHt⟩ := Form.combine_typed hGt hF'
        obtain ⟨m, V', hV', hVt', hnb'⟩ := viewThroughVar_typed hroot _ H _ (Nat.le_refl _) hHt
        refine ⟨max n m + 1, V', ?_, hVt', hnb'⟩
        simpa [viewThrough, view_le (Nat.le_max_left n m) hV, hG.get?, PropForm.bndForm?, hH]
          using viewThrough_le (Nat.le_max_right n m) hV'

theorem viewThrough_typed {F : Form s} {S T : Ty s} {a : Atom s} {V : View s} {C : Form s}
    {n : Nat} (hroot : RootViewTyped Γ σ a.root)
    (hF : Γ ⊨[a.root] F : S ≤ T)
    (hV : σ ⊢ a ⇓ᵥ[n] V)
    (hC : σ ⊢ a ⇓ᶜ[n] C)
    (hCt : Γ ⊨[a.root] C : Γ.lookupTy a.root ≤ S)
    (hVt : ∀ Tel : Telescope (s,x), Γ.resolveAt? (some a.root) S = μ Tel → Γ ⊨[a.root, σ] V : Tel)
    (hnb : Γ.resolveAt? (some a.root) S ≠ ⊥) :
    ∃ m V', viewThrough σ m F a = some V' ∧
      (∀ Tel : Telescope (s,x), Γ.resolveAt? (some a.root) T = μ Tel → Γ ⊨[a.root, σ] V' : Tel) ∧
      Γ.resolveAt? (some a.root) T ≠ ⊥ :=
  viewThrough_typed_aux hroot hV hC (sizeOf F) F S T (Nat.le_refl _) hF hCt hVt hnb

end

end FCdot

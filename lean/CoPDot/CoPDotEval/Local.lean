import CoPDotEval.Measure

/-!
# Locality of every context (GDOT-4, new)

`Local Γ` (`Measure.lean`) says that an alias step from a location leads to a path whose root is
not newer.  It is what bounds the root a projection can force at by the root its evidence is
written at.  Here it is **proved for every context**: it is a consequence of the scoping of
contexts, not a hypothesis on a store.

* `Ty.RootsIn P T`: every path of the type `T` that is not rooted at a variable bound inside `T`
  has its root in `P`.  Under a binder the bound variable is exempt (`liftP`).
* `rootsIn_mono`, `rootsIn_rename`, `rootsIn_subst`, `rootsIn_subInt`: the predicate under
  enlargement, renaming, path substitution and passage to a component.
* `Ctx.lookup_roots`: the type a context gives a variable mentions only roots that are not newer
  than the variable.  For a variable declared by `cons` the type comes from the older scope; for
  one declared by `consSelf` it may also mention the variable itself.  By induction on the
  context, the empty context included (it has no variable).
* `Loc.roots`: the declared type of a location mentions only roots not newer than the root of the
  location.  By induction on `Loc`: a variable, and a field of a location.
* **`local_all`**: every context is local.
* `lookup_lvl`: so a lookup from a path never ends at a root newer than the root of the path.
-/

namespace CoPDotEval

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)

/-- Under a binder: the bound variable is exempt. -/
def liftP (P : BVar s .var → Prop) : BVar (s,x) .var → Prop := fun
  | .here => True
  | .there y => P y

mutual
def Ty.RootsIn : {s : Sig} → (BVar s .var → Prop) → Ty s → Prop
  | _, _, .top => True
  | _, _, .bot => True
  | _, P, .rcd D => Dec.RootsIn P D
  | _, P, .and T U => Ty.RootsIn P T ∧ Ty.RootsIn P U
  | _, P, .sel p _ => P p.root
  | _, P, .mu T => Ty.RootsIn (liftP P) T
  | _, P, .all S T => Ty.RootsIn P S ∧ Ty.RootsIn (liftP P) T
  | _, P, .sngl p => P p.root
def Dec.RootsIn : {s : Sig} → (BVar s .var → Prop) → Dec s → Prop
  | _, P, .typ _ S U => Ty.RootsIn P S ∧ Ty.RootsIn P U
  | _, P, .trm _ T => Ty.RootsIn P T
end

theorem liftP_mono {P Q : BVar s .var → Prop} (h : ∀ y, P y → Q y) :
    ∀ y, liftP P y → liftP Q y
  | .here, _ => trivial
  | .there y, hy => h y hy

mutual
theorem rootsIn_mono : ∀ {s : Sig} {P Q : BVar s .var → Prop} (T : Ty s),
    (∀ y, P y → Q y) → Ty.RootsIn P T → Ty.RootsIn Q T
  | _, _, _, .top, _, _ => trivial
  | _, _, _, .bot, _, _ => trivial
  | _, _, _, .rcd D, h, hT => rootsIn_mono_dec D h hT
  | _, _, _, .and T U, h, hT => ⟨rootsIn_mono T h hT.1, rootsIn_mono U h hT.2⟩
  | _, _, _, .sel _ _, h, hT => h _ hT
  | _, _, _, .mu T, h, hT => rootsIn_mono T (liftP_mono h) hT
  | _, _, _, .all S T, h, hT => ⟨rootsIn_mono S h hT.1, rootsIn_mono T (liftP_mono h) hT.2⟩
  | _, _, _, .sngl _, h, hT => h _ hT
theorem rootsIn_mono_dec : ∀ {s : Sig} {P Q : BVar s .var → Prop} (D : Dec s),
    (∀ y, P y → Q y) → Dec.RootsIn P D → Dec.RootsIn Q D
  | _, _, _, .typ _ S U, h, hD => ⟨rootsIn_mono S h hD.1, rootsIn_mono U h hD.2⟩
  | _, _, _, .trm _ T, h, hD => rootsIn_mono T h hD
end

mutual
/-- Every type has its roots in the predicate that holds of every variable. -/
theorem rootsIn_all : ∀ {s : Sig} {P : BVar s .var → Prop} (T : Ty s),
    (∀ y, P y) → Ty.RootsIn P T
  | _, _, .top, _ => trivial
  | _, _, .bot, _ => trivial
  | _, _, .rcd D, h => rootsIn_all_dec D h
  | _, _, .and T U, h => ⟨rootsIn_all T h, rootsIn_all U h⟩
  | _, _, .sel p _, h => h _
  | _, _, .mu T, h => rootsIn_all T (fun y => by cases y with | here => trivial | there y => exact h y)
  | _, _, .all S T, h =>
      ⟨rootsIn_all S h,
        rootsIn_all T (fun y => by cases y with | here => trivial | there y => exact h y)⟩
  | _, _, .sngl p, h => h _
theorem rootsIn_all_dec : ∀ {s : Sig} {P : BVar s .var → Prop} (D : Dec s),
    (∀ y, P y) → Dec.RootsIn P D
  | _, _, .typ _ S U, h => ⟨rootsIn_all S h, rootsIn_all U h⟩
  | _, _, .trm _ T, h => rootsIn_all T h
end

theorem Path.root_rename : ∀ (p : Path s₁) (ρ : Rename s₁ s₂), (p.rename ρ).root = ρ.var p.root
  | .var _, _ => rfl
  | .sel p _, ρ => Path.root_rename p ρ

theorem liftP_rename {P : BVar s₁ .var → Prop} {Q : BVar s₂ .var → Prop} {ρ : Rename s₁ s₂}
    (h : ∀ y, P y → Q (ρ.var y)) : ∀ y, liftP P y → liftP Q ((ρ.lift (k := .var)).var y)
  | .here, _ => trivial
  | .there y, hy => h y hy

mutual
theorem rootsIn_rename : ∀ {s₁ s₂ : Sig} {P : BVar s₁ .var → Prop} {Q : BVar s₂ .var → Prop}
    (T : Ty s₁) (ρ : Rename s₁ s₂), (∀ y, P y → Q (ρ.var y)) → Ty.RootsIn P T →
      Ty.RootsIn Q (T.rename ρ)
  | _, _, _, _, .top, _, _, _ => trivial
  | _, _, _, _, .bot, _, _, _ => trivial
  | _, _, _, _, .rcd D, ρ, h, hT => rootsIn_rename_dec D ρ h hT
  | _, _, _, _, .and T U, ρ, h, hT => ⟨rootsIn_rename T ρ h hT.1, rootsIn_rename U ρ h hT.2⟩
  | _, _, _, _, .sel p _, ρ, h, hT => by
      have h' := h _ hT
      rw [← Path.root_rename] at h'
      exact h'
  | _, _, _, _, .mu T, ρ, h, hT => rootsIn_rename T ρ.lift (liftP_rename h) hT
  | _, _, _, _, .all S T, ρ, h, hT =>
      ⟨rootsIn_rename S ρ h hT.1, rootsIn_rename T ρ.lift (liftP_rename h) hT.2⟩
  | _, _, _, _, .sngl p, ρ, h, hT => by
      have h' := h _ hT
      rw [← Path.root_rename] at h'
      exact h'
theorem rootsIn_rename_dec : ∀ {s₁ s₂ : Sig} {P : BVar s₁ .var → Prop}
    {Q : BVar s₂ .var → Prop} (D : Dec s₁) (ρ : Rename s₁ s₂), (∀ y, P y → Q (ρ.var y)) →
      Dec.RootsIn P D → Dec.RootsIn Q (D.rename ρ)
  | _, _, _, _, .typ _ S U, ρ, h, hD => ⟨rootsIn_rename S ρ h hD.1, rootsIn_rename U ρ h hD.2⟩
  | _, _, _, _, .trm _ T, ρ, h, hD => rootsIn_rename T ρ h hD
end

theorem liftP_subst {P : BVar s₁ .var → Prop} {Q : BVar s₂ .var → Prop} {σ : PathSubst s₁ s₂}
    (h : ∀ y, P y → Q (σ.var y).root) : ∀ y, liftP P y → liftP Q (σ.lift.var y).root
  | .here, _ => trivial
  | .there y, hy => by
      show liftP Q ((σ.var y).rename Rename.succ).root
      rw [Path.root_rename]
      exact h y hy

mutual
theorem rootsIn_subst : ∀ {s₁ s₂ : Sig} {P : BVar s₁ .var → Prop} {Q : BVar s₂ .var → Prop}
    (T : Ty s₁) (σ : PathSubst s₁ s₂), (∀ y, P y → Q (σ.var y).root) → Ty.RootsIn P T →
      Ty.RootsIn Q (T.subst σ)
  | _, _, _, _, .top, _, _, _ => trivial
  | _, _, _, _, .bot, _, _, _ => trivial
  | _, _, _, _, .rcd D, σ, h, hT => rootsIn_subst_dec D σ h hT
  | _, _, _, _, .and T U, σ, h, hT => ⟨rootsIn_subst T σ h hT.1, rootsIn_subst U σ h hT.2⟩
  | _, _, _, _, .sel p _, σ, h, hT => by
      have h' := h _ hT
      rw [← Path.root_subst] at h'
      exact h'
  | _, _, _, _, .mu T, σ, h, hT => rootsIn_subst T σ.lift (liftP_subst h) hT
  | _, _, _, _, .all S T, σ, h, hT =>
      ⟨rootsIn_subst S σ h hT.1, rootsIn_subst T σ.lift (liftP_subst h) hT.2⟩
  | _, _, _, _, .sngl p, σ, h, hT => by
      have h' := h _ hT
      rw [← Path.root_subst] at h'
      exact h'
theorem rootsIn_subst_dec : ∀ {s₁ s₂ : Sig} {P : BVar s₁ .var → Prop}
    {Q : BVar s₂ .var → Prop} (D : Dec s₁) (σ : PathSubst s₁ s₂), (∀ y, P y → Q (σ.var y).root) →
      Dec.RootsIn P D → Dec.RootsIn Q (D.subst σ)
  | _, _, _, _, .typ _ S U, σ, h, hD => ⟨rootsIn_subst S σ h hD.1, rootsIn_subst U σ h hD.2⟩
  | _, _, _, _, .trm _ T, σ, h, hD => rootsIn_subst T σ h hD
end

theorem rootsIn_subInt {P : BVar s .var → Prop} {C T : Ty s} (h : SubInt C T) :
    Ty.RootsIn P T → Ty.RootsIn P C := by
  induction h with
  | refl => exact id
  | left _ ih => exact fun hT => ih hT.1
  | right _ ih => exact fun hT => ih hT.2

/-- The roots of an opened body are roots of the body or the root of the path. -/
theorem rootsIn_open {n : Nat} {T : Ty (s,x)} {l : Path s}
    (hT : Ty.RootsIn (liftP (fun v => lvl v ≤ n)) T) (hl : lvl l.root ≤ n) :
    Ty.RootsIn (fun v => lvl v ≤ n) (T.substPath l) :=
  rootsIn_subst T (PathSubst.one l)
    (fun y hy => by
      cases y with
      | here => exact hl
      | there y => exact hy) hT

/-- **The type of a variable mentions only roots that are not newer than the variable.** -/
theorem Ctx.lookup_roots : ∀ {s : Sig} (Γ : Ctx s) (y : BVar s .var),
    Ty.RootsIn (fun v => lvl v ≤ lvl y) (Γ.lookup y)
  | _, .cons _ T, .here =>
      -- the type comes from the older scope
      rootsIn_rename T Rename.succ (Q := fun v => lvl v ≤ lvl (BVar.here (k := .var)))
        (fun y _ => Nat.le_of_lt (lvl_lt y)) (rootsIn_all (P := fun _ => True) T (fun _ => trivial))
  | _, .consSelf _ T, .here =>
      -- the type may mention the variable itself, and nothing newer exists
      rootsIn_all T (fun v => Nat.le_of_lt_succ (lvl_lt v))
  | _, .cons G _, .there y =>
      rootsIn_rename (G.lookup y) Rename.succ (fun _ hv => hv) (Ctx.lookup_roots G y)
  | _, .consSelf G _, .there y =>
      rootsIn_rename (G.lookup y) Rename.succ (fun _ hv => hv) (Ctx.lookup_roots G y)

/-- The declared type of a location mentions only roots not newer than the root of the
location. -/
theorem Loc.roots {Γ : Ctx s} {l : Path s} {D : Ty s} (h : Loc Γ l D) :
    Ty.RootsIn (fun v => lvl v ≤ lvl l.root) D := by
  induction h with
  | var y => exact Ctx.lookup_roots Γ y
  | fld _ hc _ ih =>
      have h := rootsIn_subInt (C := .rcd (.trm _ _)) hc (rootsIn_open ih (Nat.le_refl _))
      exact h

/-- **Every context is local.** -/
theorem local_all (Γ : Ctx s) : Local Γ := by
  intro l T a q hl hc
  have h := rootsIn_subInt (C := .rcd (.trm a (.sngl q))) hc
    (rootsIn_open hl.roots (Nat.le_refl _))
  exact h

/-- **A lookup never ends at a root newer than the root it starts from.** -/
theorem lookup_lvl {Γ : Ctx s} {p q : Path s} (h : LSteps Γ p q) : lvl q.root ≤ lvl p.root :=
  h.lvl (local_all Γ)

end CoPDotEval

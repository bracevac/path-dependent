import Coercions.CoPDot.Separation.PinnedPDot.Bridge.Lift

/-!
# Views of the self

A literal's definitions are checked by `VTy.new` under a self declared at the literal's own
annotation `T`.  This file shows that they may instead be checked under a self declared at another
type `I`, a *view*, when path evidence `E` with the self's path types `E : I` under the self at
`T`.  Nothing is added to any judgment: the statement is an instance of probe 4's substitution
theorem.

* `ESub.self E`: the evidence substitution that sends the self to `E` and every older variable to
  itself.  `ESub.self_paths`: when `E.path` is the self, its path substitution is the identity.
* `SubTyped.self`: its contract, from `Γ.consSelf I` to `Γ.consSelf T`, at any one relation over
  the scope.  (S1) at the self is the hypothesis `E : I`; at an older variable the two contexts
  have the same lookup.  (S2) is the identity.  No coercion between recursive types occurs, and no
  hypothesis on a store.
* `PTy.view` … `DsTy.view`: the six judgments, with the same types and the same index path.
* `ATm.erase_view` … `ADefs.erase_view`: the substitution does not change the erasure.
* `view_comp`: a view justified under a view is a view (two stages; iterate for more), and
  `DTy.view_two`: the lemma applied twice.  A finite stack of views is handled by iteration;
  there is no premise in which a view is justified under itself or under a later one.
* `DsView`, `DsView.dsTy`, `VTy.new_view`: the derived literal rule, one justified view per
  definition, assembled into the left-nested list type that `DsTy` builds and closed by `VTy.new`.

The judgments' relation is a parameter `J'` over the scope with the self; `VTy.new_view`
instantiates it with `J.lift`, as `VTy.new` does.
-/

namespace CoPDotViews

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs)
open CoPDotProbe (PRel Conv)
open PinnedPDot.Ann
open PinnedPDot.Store (SubTyped)

/-! ## The substitution -/

/-- The self goes to `E`; every older variable to itself. -/
def ESub.self {s : Sig} (E : PEv (s,x)) : ESub (s,x) (s,x) where
  var := fun
    | .here => E
    | .there y => .var (.there y)

/-- When `E` has the self's path, the path substitution is the identity. -/
theorem ESub.self_paths {s : Sig} {E : PEv (s,x)} (hp : E.path = .var .here) :
    (ESub.self E).paths = PathSubst.ofRename Rename.id := by
  apply PathSubst.funext'
  intro y
  cases y with
  | here => exact hp
  | there y => rfl

/-- The contract: from the self at the view `I` to the self at `T`. -/
theorem SubTyped.self {s : Sig} {J' : PRel (s,x)} {Γ : Ctx s} {T I : Ty (s,x)} {E : PEv (s,x)}
    (hE : PTy J' (Γ.consSelf T) E I) (hp : E.path = .var .here) :
    SubTyped (ESub.self E) J' (Γ.consSelf I) J' (Γ.consSelf T) where
  var := by
    intro y
    cases y with
    | here =>
        show PTy J' (Γ.consSelf T) E (I.subst (ESub.self E).paths)
        rw [ESub.self_paths hp, PinnedPDot.Ann.Ty.subst_id]
        exact hE
    | there y =>
        show PTy J' (Γ.consSelf T) (.var (.there y))
          ((Γ.lookup y).weaken.subst (ESub.self E).paths)
        rw [ESub.self_paths hp, PinnedPDot.Ann.Ty.subst_id]
        exact .var
  rel := by
    rw [ESub.self_paths hp]
    intro p q h
    rw [PinnedPDot.Ann.Path.subst_id, PinnedPDot.Ann.Path.subst_id]
    exact h

/-! ## The six judgments -/

section

variable {s : Sig} {J' : PRel (s,x)} {Γ : Ctx s} {T I : Ty (s,x)} {E : PEv (s,x)}
  (hE : PTy J' (Γ.consSelf T) E I) (hp : E.path = .var .here)
include hE hp

theorem _root_.PinnedPDot.Ann.PTy.view {P : PEv (s,x)} {U : Ty (s,x)}
    (h : PTy J' (Γ.consSelf I) P U) : PTy J' (Γ.consSelf T) (P.esubst (ESub.self E)) U := by
  have h' := h.esubst (SubTyped.self hE hp)
  rw [ESub.self_paths hp, PinnedPDot.Ann.Ty.subst_id] at h'
  exact h'

theorem _root_.PinnedPDot.Ann.CTy.view {c : Co (s,x)} {U₁ U₂ : Ty (s,x)}
    (h : CTy J' (Γ.consSelf I) c U₁ U₂) :
    CTy J' (Γ.consSelf T) (c.esubst (ESub.self E)) U₁ U₂ := by
  have h' := h.esubst (SubTyped.self hE hp)
  rw [ESub.self_paths hp, PinnedPDot.Ann.Ty.subst_id, PinnedPDot.Ann.Ty.subst_id] at h'
  exact h'

theorem _root_.PinnedPDot.Ann.TTy.view {t : ATm (s,x)} {U : Ty (s,x)}
    (h : TTy J' (Γ.consSelf I) t U) : TTy J' (Γ.consSelf T) (t.esubst (ESub.self E)) U := by
  have h' := h.esubst (SubTyped.self hE hp)
  rw [ESub.self_paths hp, PinnedPDot.Ann.Ty.subst_id] at h'
  exact h'

theorem _root_.PinnedPDot.Ann.VTy.view {v : AVal (s,x)} {U : Ty (s,x)}
    (h : VTy J' (Γ.consSelf I) v U) : VTy J' (Γ.consSelf T) (v.esubst (ESub.self E)) U := by
  have h' := h.esubst (SubTyped.self hE hp)
  rw [ESub.self_paths hp, PinnedPDot.Ann.Ty.subst_id] at h'
  exact h'

/-- A definition checked under the view is typed under the implementation self, at the same
declaration and the same index path. -/
theorem _root_.PinnedPDot.Ann.DTy.view {r : Path (s,x)} {d : ADef (s,x)} {D : Dec (s,x)}
    (h : DTy J' (Γ.consSelf I) r d D) :
    DTy J' (Γ.consSelf T) r (d.esubst (ESub.self E)) D := by
  have h' := h.esubst (SubTyped.self hE hp)
  rw [ESub.self_paths hp, PinnedPDot.Ann.Path.subst_id, PinnedPDot.Store.Dec.subst_id] at h'
  exact h'

theorem _root_.PinnedPDot.Ann.DsTy.view {r : Path (s,x)} {ds : ADefs (s,x)} {U : Ty (s,x)}
    (h : DsTy J' (Γ.consSelf I) r ds U) :
    DsTy J' (Γ.consSelf T) r (ds.esubst (ESub.self E)) U := by
  have h' := h.esubst (SubTyped.self hE hp)
  rw [ESub.self_paths hp, PinnedPDot.Ann.Path.subst_id, PinnedPDot.Ann.Ty.subst_id] at h'
  exact h'

/-- A view justified under a view is a view: the composed evidence is typed under the
implementation self and has the self's path. -/
theorem view_comp {I₂ : Ty (s,x)} {E₂ : PEv (s,x)} (hE₂ : PTy J' (Γ.consSelf I) E₂ I₂)
    (hp₂ : E₂.path = .var .here) :
    PTy J' (Γ.consSelf T) (E₂.esubst (ESub.self E)) I₂ ∧
      (E₂.esubst (ESub.self E)).path = .var .here := by
  refine ⟨PinnedPDot.Ann.PTy.view hE hp hE₂, ?_⟩
  rw [PEv.path_esubst, ESub.self_paths hp, PinnedPDot.Ann.Path.subst_id, hp₂]

/-- Two stages, by the lemma twice: a definition checked under `I₂`, with `I₂` justified under
`I` and `I` under `T`.  By `view_comp` and `ADef.esubst_esubst` the result is also the single
substitution of the composed view. -/
theorem _root_.PinnedPDot.Ann.DTy.view_two {I₂ : Ty (s,x)} {E₂ : PEv (s,x)}
    (hE₂ : PTy J' (Γ.consSelf I) E₂ I₂) (hp₂ : E₂.path = .var .here) {r : Path (s,x)}
    {d : ADef (s,x)} {D : Dec (s,x)} (h : DTy J' (Γ.consSelf I₂) r d D) :
    DTy J' (Γ.consSelf T) r ((d.esubst (ESub.self E₂)).esubst (ESub.self E)) D :=
  PinnedPDot.Ann.DTy.view hE hp (PinnedPDot.Ann.DTy.view hE₂ hp₂ h)

end

/-! ## Erasure -/

section

variable {s : Sig} {E : PEv (s,x)} (hp : E.path = .var .here)
include hp

theorem ATm.erase_view (t : ATm (s,x)) : (t.esubst (ESub.self E)).erase = t.erase := by
  rw [ATm.erase_esubst, ESub.self_paths hp, PDot.Source.Tm.subst_ofRename,
    PDot.Source.Tm.rename_id]

theorem AVal.erase_view (v : AVal (s,x)) : (v.esubst (ESub.self E)).erase = v.erase := by
  rw [AVal.erase_esubst, ESub.self_paths hp, PDot.Source.Val.subst_ofRename,
    PDot.Source.Val.rename_id]

theorem ADef.erase_view (d : ADef (s,x)) : (d.esubst (ESub.self E)).erase = d.erase := by
  rw [ADef.erase_esubst, ESub.self_paths hp, PDot.Source.Def.subst_ofRename,
    PDot.Source.Def.rename_id]

theorem ADefs.erase_view (ds : ADefs (s,x)) : (ds.esubst (ESub.self E)).erase = ds.erase := by
  rw [ADefs.erase_esubst, ESub.self_paths hp, PDot.Source.Defs.subst_ofRename,
    PDot.Source.Defs.rename_id]

end

/-! ## The derived literal rule -/

/-- A definition list in which each definition was checked under its own view of the self, each
view justified under the self at `T`.  The list and its type are built as `DsTy` builds them:
left-nested, newest definition last. -/
inductive DsView {s : Sig} (J' : PRel (s,x)) (Γ : Ctx s) (T : Ty (s,x)) :
    ADefs (s,x) → Ty (s,x) → Prop where
  | one {I : Ty (s,x)} {E : PEv (s,x)} {d : ADef (s,x)} {D : Dec (s,x)} :
      PTy J' (Γ.consSelf T) E I → E.path = .var .here →
      DTy J' (Γ.consSelf I) (.var .here) d D →
      DsView J' Γ T (.cons .nil (d.esubst (ESub.self E))) (.rcd D)
  | cons {I : Ty (s,x)} {E : PEv (s,x)} {ds : ADefs (s,x)} {d : ADef (s,x)} {T₀ : Ty (s,x)}
      {D : Dec (s,x)} :
      DsView J' Γ T ds T₀ → PTy J' (Γ.consSelf T) E I → E.path = .var .here →
      DTy J' (Γ.consSelf I) (.var .here) d D → ds.erase.hasnt d.erase.label →
      DsView J' Γ T (.cons ds (d.esubst (ESub.self E))) (.and T₀ (.rcd D))

/-- Such a list is typed by the accepted rules under the self at `T`. -/
theorem DsView.dsTy {s : Sig} {J' : PRel (s,x)} {Γ : Ctx s} {T : Ty (s,x)} {ds : ADefs (s,x)}
    {U : Ty (s,x)} (h : DsView J' Γ T ds U) : DsTy J' (Γ.consSelf T) (.var .here) ds U := by
  induction h with
  | one hE hp hd => exact .one (hd.view hE hp)
  | cons _ hE hp hd hn ih =>
      refine .cons ih (hd.view hE hp) ?_
      rw [ADef.erase_view hp]
      exact hn

/-- The derived rule: a literal whose definitions were each checked under a justified view is a
typed value, at its implementation type, by `VTy.new`. -/
theorem _root_.PinnedPDot.Ann.VTy.new_view {s : Sig} {J : PRel s} {Γ : Ctx s} {T : Ty (s,x)}
    {ds : ADefs (s,x)} (h : DsView J.lift Γ T ds T) : VTy J Γ (.new T ds) (.mu T) :=
  .new h.dsTy

end CoPDotViews

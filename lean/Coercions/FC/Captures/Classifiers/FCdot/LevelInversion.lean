import Coercions.FC.Captures.Classifiers.FCdot.Resolution

namespace Classifiers

/-!
# Member-free capture evidence never lowers a level

`level_inversion` says that member-free capture evidence never lowers a
level.  Over a typed store the context is root free and every atom is at
the outermost level, so a level statement has content only in a context that
opens a scope root.  This inversion holds in every context, and it is true
exactly because `member` and `eqToLe` are excluded.  Bad capture bounds enter capture evidence only through those two
rules (example `C3` of `FCdot/Examples.lean`), so member-free evidence is
the largest fragment on which the statement holds.

The file sits after `Resolution.lean` because the statement is about
`Ctx.caps`, which is defined there; `MemberFree` itself is in
`FCdot/Typing.lean`, where the two families it ranges over are declared.
-/

namespace FCdot

/-- A root resolves to itself, so it is a member of its own resolution. -/
theorem Ctx.mem_caps_root (Γ : Ctx s) (n : Nat) {r : CapAtom s} (hr : Γ.IsRoot r) :
    r ∈ Γ.caps n [r] := by
  cases r with
  | top =>
      rw [Ctx.caps_cons]
      rw [Ctx.capsAtom_top]
      simp
  | cvar κ =>
      have hb : (Γ.lookupCap κ).isRoot = true := hr
      rw [Ctx.caps_cons, Ctx.capsAtom_cvar]
      cases hbb : Γ.lookupCap κ with
      | root => simp [Ctx.capsBound]
      | star => rw [hbb] at hb; simp [CapBound.isRoot] at hb
      | upper C => rw [hbb] at hb; simp [CapBound.isRoot] at hb
      | inst C => rw [hbb] at hb; simp [CapBound.isRoot] at hb
      | cls c => rw [hbb] at hb; simp [CapBound.isRoot] at hb
  | var x => simp [Ctx.IsRoot, Ctx.isRootB] at hr
  | name x l => simp [Ctx.IsRoot, Ctx.isRootB] at hr
  | proj a φ => simp [Ctx.IsRoot, Ctx.isRootB] at hr


/-! ### Member-freeness is closed under renaming

Renaming rewrites the arguments of each former and changes no former, so the
two families are carried along one for one.  The one case with content is
`Atom.MemberFree.cast`, whose coercion is matched at `.capt e f`:
`LeCo.rename` at `.capt` reduces (`FCdot/Syntax.lean:597`), so the induction
hypothesis on the capture half applies.

These lemmas live here because `Ctx.varAtom` of the translation weakens at
every `.there` binder, and a weakening is a renaming. -/

mutual

theorem CapCo.MemberFree.rename {s1 s2 : Sig} :
    ∀ {f : CapCo s1} (_ : f.MemberFree) (ρ : Rename s1 s2), (f.rename ρ).MemberFree
  | _, .refl C, ρ => .refl (C.rename ρ)
  | _, .trans hf hg, ρ => .trans (hf.rename ρ) (hg.rename ρ)
  | _, .elem C D, ρ => .elem (C.rename ρ) (D.rename ρ)
  | _, .union hf hg, ρ => .union (hf.rename ρ) (hg.rename ρ)
  | _, .capvar ha, ρ => .capvar (ha.rename ρ)
  | _, .level e r, ρ => .level (e.rename ρ) (r.rename ρ)
  | _, .unprojC C φ, ρ => .unprojC (C.rename ρ) φ
  | _, .projC C φ hg, ρ => .projC (C.rename ρ) φ (hg.rename ρ)
  | _, .projMono ψ hf, ρ => .projMono ψ (hf.rename ρ)

theorem KindCo.MemberFree.rename {s1 s2 : Sig} :
    ∀ {g : KindCo s1} (_ : g.MemberFree) (ρ : Rename s1 s2), (g.rename ρ).MemberFree
  | _, .nil, _ => .nil
  | _, .cons hg hh, ρ => .cons (hg.rename ρ) (hh.rename ρ)
  | _, .kproj a, ρ => .kproj (a.rename ρ)
  | _, .kcls a, ρ => .kcls (a.rename ρ)
  | _, .kvar hb hg, ρ => .kvar (hb.rename ρ) (hg.rename ρ)
  | _, .kcvar a hg, ρ => .kcvar (a.rename ρ) (hg.rename ρ)
  | _, .kprojS C ψ hg, ρ => .kprojS (C.rename ρ) ψ (hg.rename ρ)
  | _, .ksub φ hg, ρ => .ksub φ (hg.rename ρ)
  | _, .kle hf hg, ρ => .kle (hf.rename ρ) (hg.rename ρ)

theorem Atom.MemberFree.rename {s1 s2 : Sig} :
    ∀ {a : Atom s1} (_ : a.MemberFree) (ρ : Rename s1 s2), (a.rename ρ).MemberFree
  | _, .var x, ρ => .var (ρ.var x)
  | .cast _ (.capt _ _), .cast ha hf, ρ => .cast (ha.rename ρ) (hf.rename ρ)
  | _, .recap ha hf, ρ => .recap (ha.rename ρ) (hf.rename ρ)
  | _, .foldSelf Tel ha, ρ => .foldSelf (Tel.rename ρ.lift) (ha.rename ρ)
  | _, .unfoldSelf ha, ρ => .unfoldSelf (ha.rename ρ)
  | _, .both Tel₁ Tel₂ ha hb, ρ =>
      .both (Tel₁.rename ρ.lift) (Tel₂.rename ρ.lift) (ha.rename ρ) (hb.rename ρ)

end

/-- The weakening instance, which is what a context lookup produces. -/
theorem CapCo.MemberFree.weaken {s : Sig} {f : CapCo s} (h : f.MemberFree) :
    (CapCo.weaken (k := k) f).MemberFree := h.rename _

/-- The weakening instance on atoms. -/
theorem Atom.MemberFree.weaken {s : Sig} {a : Atom s} (h : a.MemberFree) :
    (Atom.weaken (k := k) a).MemberFree := h.rename _

/-! ### Resolution under a projection, up to the base

A projection carries no level of its own: `Ctx.lvlAtom` reads through it
(`FCdot/Context.lean:207`).  Resolution of a projected set is therefore the
resolution of the set, atom for atom, once every projection is stripped by
`CapAtom.base`.  That is all the capture rules that mention projection need,
and it is what keeps `level_inversion` true on them. -/

/-- The smart constructor resolves to the same atoms as the atom it projects,
up to the base.  The nested case intersects the two kinds, and the base does
not read a kind. -/
theorem Ctx.capsAtom_projBy_base (Γ : Ctx s) (n : Nat) (φ : Cls.Kind) :
    ∀ a : CapAtom s,
      (Γ.capsAtom n (CapAtom.projBy φ a)).map CapAtom.base
        = (Γ.capsAtom n a).map CapAtom.base
  | .top => by simp [CapAtom.projBy, CapAtom.base]
  | .var _ => by simp [CapAtom.projBy, CapAtom.base]
  | .cvar _ => by simp [CapAtom.projBy, CapAtom.base]
  | .name _ _ => by simp [CapAtom.projBy, CapAtom.base]
  | .proj _ _ => by simp [CapAtom.projBy, CapAtom.base]

/-- The same, set-wise. -/
theorem Ctx.caps_proj_base (Γ : Ctx s) (n : Nat) (φ : Cls.Kind) :
    ∀ C : CaptureSet s,
      (Γ.caps n (C.proj φ)).map CapAtom.base = (Γ.caps n C).map CapAtom.base
  | [] => rfl
  | a :: C => by
      have h1 : CaptureSet.proj (a :: C) φ = CapAtom.projBy φ a :: CaptureSet.proj C φ := rfl
      rw [h1, Ctx.caps_cons, Ctx.caps_cons, List.map_append, List.map_append,
        Ctx.capsAtom_projBy_base Γ n φ a, Ctx.caps_proj_base Γ n φ C]

/-- Two sets with the same atoms up to the base are confined to the same
roots, because confinement reads `Ctx.lvlAtom` alone, which reads through
every projection (`Ctx.lvlLe_base_left`, `FCdot/Levels.lean:395`). -/
theorem Ctx.confined_of_map_base {Γ : Ctx s} {L L' : CaptureSet s} {r : CapAtom s}
    (h : L.map CapAtom.base = L'.map CapAtom.base) (hc : Γ.Confined L' r) :
    Γ.Confined L r := by
  intro a ha
  have hm : a.base ∈ L'.map CapAtom.base := by
    rw [← h]; exact List.mem_map.mpr ⟨a, ha, rfl⟩
  obtain ⟨b, hb, hbe⟩ := List.mem_map.mp hm
  rw [Ctx.lvlLe_base_left, ← hbe, ← Ctx.lvlLe_base_left]
  exact hc b hb

/-! ### The two halves of the inversion, one for capture evidence and one for
the atoms it reaches -/

mutual

theorem level_inversion {s : Sig} {Γ : Ctx s} {f : CapCo s} {C D : CaptureSet s}
    {r : CapAtom s} (h : Γ ⊢ᶜ f : C ⊑ D) (hf : f.MemberFree)
    (hD : ∀ m, Γ.Confined (Γ.caps m D) r) : ∀ n, Γ.Confined (Γ.caps n C) r := by
  match h, hf with
  | .refl, _ => exact hD
  | .trans hg hk, .trans hgf hkf =>
      exact level_inversion hg hgf (level_inversion hk hkf hD)
  | .elem hs, _ =>
      intro n a ha
      exact hD n a (Ctx.caps_subset hs a ha)
  | .union hg hk, .union hgf hkf =>
      intro n a ha
      rw [CaptureSet.union_def, Ctx.caps_append] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact level_inversion hg hgf hD n a ha
      · exact level_inversion hk hkf hD n a ha
  | .capvar ha, .capvar haf =>
      exact atom_level_inversion ha haf hD
  | .level h₁ h₂, _ =>
      intro n a ha
      have hconf : Γ.Confined (Γ.caps n [_]) _ :=
        Ctx.caps_confined Γ n _ _ (by
          intro b hb
          rcases List.mem_singleton.mp hb with rfl
          exact h₂)
      have hrr : Γ.LvlLe _ r := hD 0 _ (Ctx.mem_caps_root Γ 0 h₁)
      exact Ctx.LvlLe.trans h₁ (hconf a ha) hrr
  | .unprojC, .unprojC C₀ φ =>
      intro n
      exact Ctx.confined_of_map_base (Γ.caps_proj_base n φ C₀) (hD n)
  | .projC _, .projC _ _ _ =>
      intro n
      exact Ctx.confined_of_map_base (Γ.caps_proj_base n _ _).symm (hD n)
  | .projMono hg, .projMono ψ hgf =>
      intro n
      refine Ctx.confined_of_map_base (Γ.caps_proj_base n ψ _)
        (level_inversion hg hgf ?_ n)
      intro m
      exact Ctx.confined_of_map_base (Γ.caps_proj_base m ψ _).symm (hD m)

theorem atom_level_inversion {s : Sig} {Γ : Ctx s} {a : Atom s} {T : Ty s}
    {r : CapAtom s} (h : Γ ⊢ₐ a : T) (ha : a.MemberFree)
    (hT : ∀ m, Γ.Confined (Γ.caps m T.captureSet) r) :
    ∀ n, Γ.Confined (Γ.caps n [CapAtom.var a.root]) r := by
  match h, ha with
  | @Atom.HasType.var _ _ x, _ =>
      intro n b hb
      rw [Ctx.caps_cons, Ctx.capsAtom_var, Ctx.caps_nil, List.append_nil] at hb
      exact hT n b hb
  | .cast hb (.capt _ hg), .cast hbf hgf =>
      have h1 := level_inversion hg hgf hT
      have h2 := atom_level_inversion hb hbf h1
      exact h2
  | .recap hb hg, .recap _ hgf =>
      have h1 := level_inversion hg hgf hT
      exact h1
  | .unfoldSelf hb, .unfoldSelf hbf =>
      have h1 := atom_level_inversion hb hbf hT
      exact h1
  | .foldSelf hb, .foldSelf _ hbf =>
      have h1 := atom_level_inversion hb hbf hT
      exact h1
  | .both hb hc hrt, .both _ _ hbf _ =>
      have h1 := atom_level_inversion hb hbf hT
      exact h1

end

end FCdot

end Classifiers

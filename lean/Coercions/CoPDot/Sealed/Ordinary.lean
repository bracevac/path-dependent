import Coercions.CoPDot.ClaimScope.Model
import Coercions.CoPDot.Core.Review.Absorbed

/-!
# M2: a model of ordinary path typing and subtyping

A tool for proving that a path judgment of the absorbed judgment has **no derivation**.  No rule is
changed.

**The model.**  Fix a base scope `s₀` and an assignment `ρ` of the selections of `s₀`.  A type of
`s₀` is a set of paths of `s₀`:

```text
⟦⊤⟧ = all   ⟦⊥⟧ = ∅   ⟦T ∧ U⟧ = ∩   ⟦T ∨ U⟧ = ∪   ⟦p.A⟧ = ρ p A   ⟦q.type⟧ = {q}
⟦{a : T}⟧    = { p | p.a ∈ ⟦T⟧ }          ⟦∀(x : S) T⟧ = all
⟦{A : S..U}⟧ = { p | ⟦S⟧ ⊆ ρ p A ⊆ ⟦U⟧ }   ⟦μ(z. T)⟧   = { p | p ∈ ⟦T[z := p]⟧ }
```

A judgment of a scope `s` is read through a path substitution `σ : s → s₀`.  `VO ρ σ G Δ`: every
variable's image is in its declared type, and every claim is respected, both bounds, at every
anchor.

* `npath_sound`, `nsub_sound`: soundness of avoiding mode (`NPath`, `NSub`).
* `path_sound`, `sub_sound`: soundness of the path typing and the subtyping of `STyA`.  A path
  derivation reads only path derivations and subtyping.  A function type is everything, so the
  premises of `subtyp_all` are not read.  `subtyp_mu` reads its body comparison at the
  substitution extended by the path (`VO.self`).
* `repl_subst`: a replacement between two paths with the same image keeps the image of the type.

Ordinary mode reads every claim's upper bound at every anchor, so the model asks both bounds of
every claim.  It is not a semantics of terms: lambdas, `let`s and literals are not interpreted.
-/

namespace CoPDot.Sealed.Ordinary

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs Repl ReplDec)
open SealSourceW
open CoPDot.CoreReview (STyA SDefsA SSubA)
open CoPDot.ClaimScope (Asg tySize decSize tySize_substPath)

/-! ## The interpretation -/

def Int0 {s₀ : Sig} (ρ : Asg s₀) : Ty s₀ → Path s₀ → Prop
  | .top, _ => True
  | .bot, _ => False
  | .and T U, p => Int0 ρ T p ∧ Int0 ρ U p
  | .or T U, p => Int0 ρ T p ∨ Int0 ρ U p
  | .rcd (.trm a T), p => Int0 ρ T (p.sel a)
  | .rcd (.typ A S U), p => (∀ q, Int0 ρ S q → ρ p A q) ∧ (∀ q, ρ p A q → Int0 ρ U q)
  | .sel q A, p => ρ q A p
  | .sngl q, p => p = q
  | .all _ _, _ => True
  | .mu T, p => Int0 ρ (T.substPath p) p
termination_by T _ => tySize T
decreasing_by
  all_goals simp_wf
  all_goals first
    | (rw [tySize_substPath]; simp only [tySize]; omega)
    | (simp only [tySize, decSize]; omega)

section
variable {s₀ : Sig} {ρ : Asg s₀}

theorem int_top {p : Path s₀} : Int0 ρ .top p := by rw [Int0]; trivial
theorem int_bot {p : Path s₀} : ¬ Int0 ρ .bot p := by rw [Int0]; exact id
theorem int_and {T U : Ty s₀} {p : Path s₀} : Int0 ρ (.and T U) p ↔ Int0 ρ T p ∧ Int0 ρ U p := by
  rw [Int0]
theorem int_or {T U : Ty s₀} {p : Path s₀} : Int0 ρ (.or T U) p ↔ Int0 ρ T p ∨ Int0 ρ U p := by
  rw [Int0]
theorem int_trm {a : Label} {T : Ty s₀} {p : Path s₀} :
    Int0 ρ (.rcd (.trm a T)) p ↔ Int0 ρ T (p.sel a) := by rw [Int0]
theorem int_typ {A : Label} {S U : Ty s₀} {p : Path s₀} :
    Int0 ρ (.rcd (.typ A S U)) p ↔ (∀ q, Int0 ρ S q → ρ p A q) ∧ (∀ q, ρ p A q → Int0 ρ U q) := by
  rw [Int0]
theorem int_sel {q p : Path s₀} {A : Label} : Int0 ρ (.sel q A) p ↔ ρ q A p := by rw [Int0]
theorem int_sngl {q p : Path s₀} : Int0 ρ (.sngl q) p ↔ p = q := by rw [Int0]
theorem int_all {S : Ty s₀} {T : Ty (s₀,x)} {p : Path s₀} : Int0 ρ (.all S T) p := by
  rw [Int0]; trivial
theorem int_mu {T : Ty (s₀,x)} {p : Path s₀} : Int0 ρ (.mu T) p ↔ Int0 ρ (T.substPath p) p := by
  rw [Int0]

end

/-! ## Substitution facts -/

/-- The substitution extended by a path for the new variable. -/
def ext {s s₀ : Sig} (σ : PathSubst s s₀) (r : Path s₀) : PathSubst (s,x) s₀ :=
  σ.lift.comp (PathSubst.one r)

theorem ext_ty {s s₀ : Sig} (σ : PathSubst s s₀) (r : Path s₀) (T : Ty (s,x)) :
    T.subst (ext σ r) = (T.subst σ.lift).substPath r := by
  rw [ext, Ty.substPath, PDotU.Ty.subst_subst]

theorem ext_path_weaken {s s₀ : Sig} (σ : PathSubst s s₀) (r : Path s₀) (l : Path s) :
    (l.weaken (k := .var)).subst (ext σ r) = l.subst σ := by
  rw [ext, ← Path.subst_subst, Path.weaken_subst_lift, Path.subst_one, Path.weaken_substPath]

theorem ty_weaken_subst_lift {s s₂ : Sig} (T : Ty s) (σ : PathSubst s s₂) :
    T.weaken.subst σ.lift = (T.subst σ).weaken := by
  rw [Ty.weaken, ← PDotU.Ty.subst_ofRename, PDotU.Ty.subst_subst, Ty.weaken,
    ← PDotU.Ty.subst_ofRename, PDotU.Ty.subst_subst]
  congr 1
  apply PathSubst.funext'
  intro y
  show (σ.var y).weaken = (σ.var y).subst (PathSubst.ofRename Rename.succ)
  rw [Path.subst_ofRename]
  rfl

theorem ext_ty_weaken {s s₀ : Sig} (σ : PathSubst s s₀) (r : Path s₀) (U : Ty s) :
    U.weaken.subst (ext σ r) = U.subst σ := by
  rw [ext_ty, ty_weaken_subst_lift, PDotU.Ty.weaken_substPath]

theorem unweaken_some {s : Sig} : ∀ {l : Path (s,x)} {l₀ : Path s}, unweaken l = some l₀ →
    l = l₀.weaken (k := .var)
  | .var .here, _, h => nomatch h
  | .var (.there y), l₀, h => by
      simp only [unweaken, Option.some.injEq] at h
      subst h; rfl
  | .sel p a, l₀, h => by
      simp only [unweaken, Option.map_eq_some_iff] at h
      obtain ⟨p₀, hp, rfl⟩ := h
      rw [unweaken_some hp]; rfl

/-! ## Validity -/

/-- **The axioms of ordinary mode hold in the model, through `σ`.** -/
structure VO {s s₀ : Sig} (ρ : Asg s₀) (σ : PathSubst s s₀) (G : Ctx s) (Δ : SCl s) : Prop where
  var : ∀ y : BVar s .var, Int0 ρ ((G.lookup y).subst σ) (σ.var y)
  claim : ∀ (l : Path s) (A : Label) (L U : Ty s), Δ l A = some (L, U) →
    (∀ q, Int0 ρ (L.subst σ) q → ρ (l.subst σ) A q) ∧
      (∀ q, ρ (l.subst σ) A q → Int0 ρ (U.subst σ) q)

/-- **Under a self**, at a path in the body's interpretation. -/
theorem VO.self {s s₀ : Sig} {ρ : Asg s₀} {σ : PathSubst s s₀} {G : Ctx s} {Δ : SCl s}
    (h : VO ρ σ G Δ) {T : Ty (s,x)} {r : Path s₀} (hr : Int0 ρ ((T.subst σ.lift).substPath r) r) :
    VO ρ (ext σ r) (G.consSelf T) Δ.lift where
  var := by
    intro y
    cases y with
    | here => rw [ext_ty]; exact hr
    | there y =>
        show Int0 ρ ((G.lookup y).weaken.subst (ext σ r)) ((Path.var (.there y)).subst (ext σ r))
        rw [ext_ty_weaken, show Path.var (BVar.there y) = (Path.var y).weaken (k := .var) from rfl,
          ext_path_weaken]
        exact h.var y
  claim := by
    intro l A L U hl
    unfold SCl.lift SCl.cons at hl
    cases hu : unweaken l with
    | none => rw [hu] at hl; cases hl
    | some l₀ =>
        simp only [hu] at hl
        cases h₀ : Δ l₀ A with
        | none => simp [h₀] at hl
        | some b =>
            simp only [h₀, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hl
            obtain ⟨rfl, rfl⟩ := hl
            rw [unweaken_some hu, ext_path_weaken, ext_ty_weaken, ext_ty_weaken]
            exact h.claim l₀ A b.1 b.2 h₀

/-- **Under an ordinary binder** with no claim, at a path in its type. -/
theorem VO.cons {s s₀ : Sig} {ρ : Asg s₀} {σ : PathSubst s s₀} {G : Ctx s} {Δ : SCl s}
    (h : VO ρ σ G Δ) {U : Ty s} {r : Path s₀} (hr : Int0 ρ (U.subst σ) r)
    {N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))} (hN : ∀ l A, N l A = none) :
    VO ρ (ext σ r) (G.cons U) (Δ.cons N) where
  var := by
    intro y
    cases y with
    | here => show Int0 ρ (U.weaken.subst (ext σ r)) r; rw [ext_ty_weaken]; exact hr
    | there y =>
        show Int0 ρ ((G.lookup y).weaken.subst (ext σ r)) ((Path.var (.there y)).subst (ext σ r))
        rw [ext_ty_weaken, show Path.var (BVar.there y) = (Path.var y).weaken (k := .var) from rfl,
          ext_path_weaken]
        exact h.var y
  claim := by
    intro l A L U' hl
    unfold SCl.cons at hl
    cases hu : unweaken l with
    | none => simp [hu, hN] at hl
    | some l₀ =>
        simp only [hu] at hl
        cases h₀ : Δ l₀ A with
        | none => simp [h₀] at hl
        | some b =>
            simp only [h₀, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hl
            obtain ⟨rfl, rfl⟩ := hl
            rw [unweaken_some hu, ext_path_weaken, ext_ty_weaken, ext_ty_weaken]
            exact h.claim l₀ A b.1 b.2 h₀

/-! ## Replacement -/

mutual
theorem repl_subst {s₁ s₂ : Sig} {p q : Path s₁} {T T' : Ty s₁} :
    Repl p q T T' → ∀ (σ : PathSubst s₁ s₂), p.subst σ = q.subst σ → T.subst σ = T'.subst σ
  | .rrcd r, σ, h => by simp only [Ty.subst, replDec_subst r σ h]
  | .rand1 r, σ, h => by simp only [Ty.subst, repl_subst r σ h]
  | .rand2 r, σ, h => by simp only [Ty.subst, repl_subst r σ h]
  | .ror1 r, σ, h => by simp only [Ty.subst, repl_subst r σ h]
  | .ror2 r, σ, h => by simp only [Ty.subst, repl_subst r σ h]
  | .rpath, σ, h => by simp only [Ty.subst, PDotU.Path.ext_subst, h]
  | .rbnd r, σ, h => by
      simp only [Ty.subst, repl_subst r σ.lift (by rw [Path.weaken_subst_lift,
        Path.weaken_subst_lift, h])]
  | .rall1 r, σ, h => by simp only [Ty.subst, repl_subst r σ h]
  | .rall2 r, σ, h => by
      simp only [Ty.subst, repl_subst r σ.lift (by rw [Path.weaken_subst_lift,
        Path.weaken_subst_lift, h])]
  | .rsngl, σ, h => by simp only [Ty.subst, PDotU.Path.ext_subst, h]
theorem replDec_subst {s₁ s₂ : Sig} {p q : Path s₁} {D D' : Dec s₁} :
    ReplDec p q D D' → ∀ (σ : PathSubst s₁ s₂), p.subst σ = q.subst σ → D.subst σ = D'.subst σ
  | .rdtyp1 r, σ, h => by simp only [Dec.subst, repl_subst r σ h]
  | .rdtyp2 r, σ, h => by simp only [Dec.subst, repl_subst r σ h]
  | .rdtrm r, σ, h => by simp only [Dec.subst, repl_subst r σ h]
end

/-! ## Soundness of avoiding mode -/

mutual
theorem npath_sound {s s₀ : Sig} {ρ : Asg s₀} {G : Ctx s} {Δ : SCl s} {a : Av s} {p : Path s}
    {T : Ty s} (d : NPath G Δ a p T) :
    ∀ (σ : PathSubst s s₀), VO ρ σ G Δ → Int0 ρ (T.subst σ) (p.subst σ) := by
  intro σ hV
  match d with
  | .var _ h => subst h; exact hV.var _
  | .claim h => exact int_typ.mpr (hV.claim _ _ _ _ h)
  | .new_elim d₁ => exact int_trm.mp (npath_sound d₁ σ hV)
  | .rcd_intro d₁ => exact int_trm.mpr (npath_sound d₁ σ hV)
  | .sngl d₁ d₂ =>
      have e := int_sngl.mp (npath_sound d₁ σ hV)
      rw [e]; exact npath_sound d₂ σ hV
  | .path_elim d₁ d₂ =>
      have e := int_sngl.mp (npath_sound d₁ σ hV)
      exact int_sngl.mpr (by show (Path.subst _ σ).sel _ = (Path.subst _ σ).sel _; rw [e])
  | .rec_intro d₁ =>
      have h := npath_sound d₁ σ hV
      rw [PDotU.Ty.substPath_subst] at h
      exact int_mu.mpr h
  | .rec_elim d₁ =>
      have h := int_mu.mp (npath_sound d₁ σ hV)
      rw [PDotU.Ty.substPath_subst]
      exact h
  | .and_intro d₁ d₂ => exact int_and.mpr ⟨npath_sound d₁ σ hV, npath_sound d₂ σ hV⟩
  | .sngl_refl _ => exact int_sngl.mpr rfl
  | .sub d₁ c => exact nsub_sound c σ hV _ (npath_sound d₁ σ hV)
theorem nsub_sound {s s₀ : Sig} {ρ : Asg s₀} {G : Ctx s} {Δ : SCl s} {a : Av s} {S T : Ty s}
    (d : NSub G Δ a S T) :
    ∀ (σ : PathSubst s s₀), VO ρ σ G Δ → ∀ r, Int0 ρ (S.subst σ) r → Int0 ρ (T.subst σ) r := by
  intro σ hV
  match d with
  | .top => exact fun _ _ => int_top
  | .bot => exact fun _ h => (int_bot h).elim
  | .refl => exact fun _ h => h
  | .trans c₁ c₂ => exact fun r h => nsub_sound c₂ σ hV r (nsub_sound c₁ σ hV r h)
  | .and11 => exact fun _ h => (int_and.mp h).1
  | .and12 => exact fun _ h => (int_and.mp h).2
  | .and2 c₁ c₂ => exact fun r h => int_and.mpr ⟨nsub_sound c₁ σ hV r h, nsub_sound c₂ σ hV r h⟩
  | .or1 => exact fun _ h => int_or.mpr (.inl h)
  | .or2 => exact fun _ h => int_or.mpr (.inr h)
  | .or_elim c₁ c₂ =>
      intro r h
      rcases int_or.mp h with h | h
      · exact nsub_sound c₁ σ hV r h
      · exact nsub_sound c₂ σ hV r h
  | .sngl_self d₁ =>
      intro r h
      rw [int_sngl.mp h]
      exact npath_sound d₁ σ hV
  | .fld c => exact fun r h => int_trm.mpr (nsub_sound c σ hV _ (int_trm.mp h))
  | .typ c₁ c₂ =>
      intro r h
      obtain ⟨hlo, hup⟩ := int_typ.mp h
      exact int_typ.mpr ⟨fun q hq => hlo q (nsub_sound c₁ σ hV q hq),
        fun q hq => nsub_sound c₂ σ hV q (hup q hq)⟩
  | .sngl_pq dp _ hr =>
      have e := int_sngl.mp (npath_sound dp σ hV)
      rw [repl_subst hr σ e]
      exact fun _ h => h
  | .sngl_qp dp _ hr =>
      have e := int_sngl.mp (npath_sound dp σ hV)
      rw [repl_subst hr σ e.symm]
      exact fun _ h => h
  | .sel2 d₁ => exact fun q h => int_sel.mpr ((int_typ.mp (npath_sound d₁ σ hV)).1 q h)
  | .sel1 d₁ => exact fun q h => (int_typ.mp (npath_sound d₁ σ hV)).2 q (int_sel.mp h)
  | .all _ _ => exact fun _ _ => int_all
  | .mu (T := T₁) (U := U₁) c =>
      intro r h
      have hr := int_mu.mp h
      have hc := nsub_sound c (ext σ r) (hV.self hr) r (by rw [ext_ty]; exact hr)
      rw [ext_ty] at hc
      exact int_mu.mpr hc
  | .mu_elim (T := T₁) =>
      intro r h
      have h' := int_mu.mp h
      rw [ty_weaken_subst_lift, PDotU.Ty.weaken_substPath] at h'
      exact h'
end

/-! ## Soundness of ordinary path typing and subtyping -/

mutual
theorem path_sound {s s₀ : Sig} {ρ : Asg s₀} {G : Ctx s} {Δ : SCl s} {p : Path s} {T : Ty s}
    (d : STyA G Δ (.path p) T) :
    ∀ (σ : PathSubst s s₀), VO ρ σ G Δ → Int0 ρ (T.subst σ) (p.subst σ) := by
  intro σ hV
  match d with
  | .ty_var h => subst h; exact hV.var _
  | .ty_new_elim d₁ => exact int_trm.mp (path_sound d₁ σ hV)
  | .ty_rcd_intro d₁ => exact int_trm.mpr (path_sound d₁ σ hV)
  | .ty_sngl d₁ d₂ =>
      have e := int_sngl.mp (path_sound d₁ σ hV)
      rw [e]; exact path_sound d₂ σ hV
  | .ty_path_elim d₁ d₂ =>
      have e := int_sngl.mp (path_sound d₁ σ hV)
      exact int_sngl.mpr (by show (Path.subst _ σ).sel _ = (Path.subst _ σ).sel _; rw [e])
  | .ty_rec_intro d₁ =>
      have h := path_sound d₁ σ hV
      rw [PDotU.Ty.substPath_subst] at h
      exact int_mu.mpr h
  | .ty_rec_elim d₁ =>
      have h := int_mu.mp (path_sound d₁ σ hV)
      rw [PDotU.Ty.substPath_subst]
      exact h
  | .ty_and_intro d₁ d₂ => exact int_and.mpr ⟨path_sound d₁ σ hV, path_sound d₂ σ hV⟩
  | .ty_sngl_refl _ => exact int_sngl.mpr rfl
  | .ty_sub d₁ c => exact sub_sound c σ hV _ (path_sound d₁ σ hV)
  | .ty_claim h => exact int_typ.mpr (hV.claim _ _ _ _ h)
theorem sub_sound {s s₀ : Sig} {ρ : Asg s₀} {G : Ctx s} {Δ : SCl s} {S T : Ty s}
    (d : SSubA G Δ S T) :
    ∀ (σ : PathSubst s s₀), VO ρ σ G Δ → ∀ r, Int0 ρ (S.subst σ) r → Int0 ρ (T.subst σ) r := by
  intro σ hV
  match d with
  | .subtyp_top => exact fun _ _ => int_top
  | .subtyp_bot => exact fun _ h => (int_bot h).elim
  | .subtyp_refl => exact fun _ h => h
  | .subtyp_trans c₁ c₂ => exact fun r h => sub_sound c₂ σ hV r (sub_sound c₁ σ hV r h)
  | .subtyp_and11 => exact fun _ h => (int_and.mp h).1
  | .subtyp_and12 => exact fun _ h => (int_and.mp h).2
  | .subtyp_and2 c₁ c₂ =>
      exact fun r h => int_and.mpr ⟨sub_sound c₁ σ hV r h, sub_sound c₂ σ hV r h⟩
  | .subtyp_or1 => exact fun _ h => int_or.mpr (.inl h)
  | .subtyp_or2 => exact fun _ h => int_or.mpr (.inr h)
  | .subtyp_or_elim c₁ c₂ =>
      intro r h
      rcases int_or.mp h with h | h
      · exact sub_sound c₁ σ hV r h
      · exact sub_sound c₂ σ hV r h
  | .subtyp_sngl_self d₁ =>
      intro r h
      rw [int_sngl.mp h]
      exact path_sound d₁ σ hV
  | .subtyp_fld c => exact fun r h => int_trm.mpr (sub_sound c σ hV _ (int_trm.mp h))
  | .subtyp_typ c₁ c₂ =>
      intro r h
      obtain ⟨hlo, hup⟩ := int_typ.mp h
      exact int_typ.mpr ⟨fun q hq => hlo q (sub_sound c₁ σ hV q hq),
        fun q hq => sub_sound c₂ σ hV q (hup q hq)⟩
  | .subtyp_sngl_pq dp _ hr =>
      have e := int_sngl.mp (path_sound dp σ hV)
      rw [repl_subst hr σ e]
      exact fun _ h => h
  | .subtyp_sngl_qp dp _ hr =>
      have e := int_sngl.mp (path_sound dp σ hV)
      rw [repl_subst hr σ e.symm]
      exact fun _ h => h
  | .subtyp_sel2 d₁ => exact fun q h => int_sel.mpr ((int_typ.mp (path_sound d₁ σ hV)).1 q h)
  | .subtyp_sel1 d₁ => exact fun q h => (int_typ.mp (path_sound d₁ σ hV)).2 q (int_sel.mp h)
  | .subtyp_all _ _ => exact fun _ _ => int_all
  | .subtyp_mu c =>
      intro r h
      have hr := int_mu.mp h
      have hc := nsub_sound c (ext σ r) (hV.self hr) r (by rw [ext_ty]; exact hr)
      rw [ext_ty] at hc
      exact int_mu.mpr hc
  | .subtyp_mu_elim =>
      intro r h
      have h' := int_mu.mp h
      rw [ty_weaken_subst_lift, PDotU.Ty.weaken_substPath] at h'
      exact h'
end

end CoPDot.Sealed.Ordinary

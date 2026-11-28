import Coercions.CoPDot.Separation.PinnedPDot.Ann.Evidence

/-!
# Annotated terms, values and definitions; erasure and binding

The term syntax of `design.md` section 2.  A term carries its source paths beside the evidence
(`path p P`, `app p P q Q`, `{a = path q Q}`), a term may be cast (`cast t c`, which erases to the
erasure of `t`), a lambda field carries its cast, and a nested literal carries the witness for its
own path (`{a = ν(w : T) ds @ P}`).  Both binder forms occur: `λ`, `let` and the nested `ν` bind
an ordinary variable or a self in the scope extended by one.

Erasure reads the source-visible parts and drops the evidence; its result is a term of the pDOT
source.  An evidence substitution `θ` acts on evidence by `PEv.esubst`, and on source paths and
types by the source's own `subst` along `θ.paths`.  Nothing here is typed: the laws hold for
stored nested bodies, whose source paths and evidence paths differ.

Results (required result 1 of probe 2):

* `erase_rename`, `erase_esubst`: erasure commutes with renaming and with substitution, the
  source side being `Source.Tm.rename` and `Source.Tm.subst` (and their four companions);
* `rename_esubst`, `esubst_esubst`, `esubst_id`: composition;
* `rename_esubst_retract`, `weaken_inst`: weakening, then instantiating, is the identity;
* `esubst_one_esubst`: the composition law of nested opening,
  `(X[w := P]) θ = (X θ↑)[w := P θ]`;
* `erase_inst`: `|X[w := P]| = |X|⟨P.path⟩`.
-/

set_option linter.unusedSimpArgs false

namespace PinnedPDot.Ann

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)

mutual
/-- Annotated terms. -/
inductive ATm : Sig → Type where
  | path : Path s → PEv s → ATm s
  | val : AVal s → Co s → ATm s
  | app : Path s → PEv s → Path s → PEv s → ATm s
  | lett : ATm s → ATm (s,x) → ATm s
  | cast : ATm s → Co s → ATm s
/-- Annotated values. -/
inductive AVal : Sig → Type where
  | new : Ty (s,x) → ADefs (s,x) → AVal s
  | lam : Ty s → ATm (s,x) → AVal s
/-- Annotated definitions: a type member, a path field with evidence for its target, a lambda field
with its cast, a nested literal with the witness for its own path. -/
inductive ADef : Sig → Type where
  | typ : Label → Ty s → ADef s
  | path : Label → Path s → PEv s → ADef s
  | lam : Label → Ty s → ATm (s,x) → Co s → ADef s
  | new : Label → Ty (s,x) → ADefs (s,x) → PEv s → ADef s
inductive ADefs : Sig → Type where
  | nil : ADefs s
  | cons : ADefs s → ADef s → ADefs s
end

/-! ## Erasure -/

mutual
def ATm.erase : ATm s → Tm s
  | .path p _ => .path p
  | .val v _ => .val v.erase
  | .app p _ q _ => .app p q
  | .lett t u => .lett t.erase u.erase
  | .cast t _ => t.erase                         -- a cast is evidence only
def AVal.erase : AVal s → Val s
  | .new T ds => .new T ds.erase
  | .lam S t => .lam S t.erase
def ADef.erase : ADef s → Def s
  | .typ A U => .typ A U
  | .path a q _ => .trm a (.defp q)
  | .lam a S t _ => .trm a (.defv (.lam S t.erase))
  | .new a T ds _ => .trm a (.defv (.new T ds.erase))
def ADefs.erase : ADefs s → Defs s
  | .nil => .nil
  | .cons ds d => .cons ds.erase d.erase
end

/-! ## Renaming and substitution -/

mutual
def ATm.rename : ATm s₁ → Rename s₁ s₂ → ATm s₂
  | .path p P, ρ => .path (p.rename ρ) (P.rename ρ)
  | .val v c, ρ => .val (v.rename ρ) (c.rename ρ)
  | .app p P q Q, ρ => .app (p.rename ρ) (P.rename ρ) (q.rename ρ) (Q.rename ρ)
  | .lett t u, ρ => .lett (t.rename ρ) (u.rename ρ.lift)
  | .cast t c, ρ => .cast (t.rename ρ) (c.rename ρ)
def AVal.rename : AVal s₁ → Rename s₁ s₂ → AVal s₂
  | .new T ds, ρ => .new (T.rename ρ.lift) (ds.rename ρ.lift)
  | .lam S t, ρ => .lam (S.rename ρ) (t.rename ρ.lift)
def ADef.rename : ADef s₁ → Rename s₁ s₂ → ADef s₂
  | .typ A U, ρ => .typ A (U.rename ρ)
  | .path a q Q, ρ => .path a (q.rename ρ) (Q.rename ρ)
  | .lam a S t c, ρ => .lam a (S.rename ρ) (t.rename ρ.lift) (c.rename ρ)
  | .new a T ds P, ρ => .new a (T.rename ρ.lift) (ds.rename ρ.lift) (P.rename ρ)
def ADefs.rename : ADefs s₁ → Rename s₁ s₂ → ADefs s₂
  | .nil, _ => .nil
  | .cons ds d, ρ => .cons (ds.rename ρ) (d.rename ρ)
end

mutual
def ATm.esubst : ATm s₁ → ESub s₁ s₂ → ATm s₂
  | .path p P, θ => .path (p.subst θ.paths) (P.esubst θ)
  | .val v c, θ => .val (v.esubst θ) (c.esubst θ)
  | .app p P q Q, θ => .app (p.subst θ.paths) (P.esubst θ) (q.subst θ.paths) (Q.esubst θ)
  | .lett t u, θ => .lett (t.esubst θ) (u.esubst θ.lift)
  | .cast t c, θ => .cast (t.esubst θ) (c.esubst θ)
def AVal.esubst : AVal s₁ → ESub s₁ s₂ → AVal s₂
  | .new T ds, θ => .new (T.subst θ.paths.lift) (ds.esubst θ.lift)
  | .lam S t, θ => .lam (S.subst θ.paths) (t.esubst θ.lift)
def ADef.esubst : ADef s₁ → ESub s₁ s₂ → ADef s₂
  | .typ A U, θ => .typ A (U.subst θ.paths)
  | .path a q Q, θ => .path a (q.subst θ.paths) (Q.esubst θ)
  | .lam a S t c, θ => .lam a (S.subst θ.paths) (t.esubst θ.lift) (c.esubst θ)
  | .new a T ds P, θ => .new a (T.subst θ.paths.lift) (ds.esubst θ.lift) (P.esubst θ)
def ADefs.esubst : ADefs s₁ → ESub s₁ s₂ → ADefs s₂
  | .nil, _ => .nil
  | .cons ds d, θ => .cons (ds.esubst θ) (d.esubst θ)
end

/-! ## Erasure commutes with renaming and with substitution -/

mutual
theorem ATm.erase_rename : ∀ (t : ATm s₁) (ρ : Rename s₁ s₂),
    (t.rename ρ).erase = t.erase.rename ρ
  | .path _ _, _ => rfl
  | .val v _, ρ => by simp only [ATm.rename, ATm.erase, Tm.rename, AVal.erase_rename v ρ]
  | .app _ _ _ _, _ => rfl
  | .lett t u, ρ => by
      simp only [ATm.rename, ATm.erase, Tm.rename, ATm.erase_rename t ρ,
        ATm.erase_rename u ρ.lift]
  | .cast t _, ρ => by simp only [ATm.rename, ATm.erase, ATm.erase_rename t ρ]
theorem AVal.erase_rename : ∀ (v : AVal s₁) (ρ : Rename s₁ s₂),
    (v.rename ρ).erase = v.erase.rename ρ
  | .new _ ds, ρ => by
      simp only [AVal.rename, AVal.erase, Val.rename, ADefs.erase_rename ds ρ.lift]
  | .lam _ t, ρ => by
      simp only [AVal.rename, AVal.erase, Val.rename, ATm.erase_rename t ρ.lift]
theorem ADef.erase_rename : ∀ (d : ADef s₁) (ρ : Rename s₁ s₂),
    (d.rename ρ).erase = d.erase.rename ρ
  | .typ _ _, _ => rfl
  | .path _ _ _, _ => rfl
  | .lam _ _ t _, ρ => by
      simp only [ADef.rename, ADef.erase, Def.rename, Rhs.rename, Val.rename,
        ATm.erase_rename t ρ.lift]
  | .new _ _ ds _, ρ => by
      simp only [ADef.rename, ADef.erase, Def.rename, Rhs.rename, Val.rename,
        ADefs.erase_rename ds ρ.lift]
theorem ADefs.erase_rename : ∀ (ds : ADefs s₁) (ρ : Rename s₁ s₂),
    (ds.rename ρ).erase = ds.erase.rename ρ
  | .nil, _ => rfl
  | .cons ds d, ρ => by
      simp only [ADefs.rename, ADefs.erase, Defs.rename, ADefs.erase_rename ds ρ,
        ADef.erase_rename d ρ]
end

mutual
/-- `|t θ| = |t|.subst θ.paths`, with the source's substitution. -/
theorem ATm.erase_esubst : ∀ (t : ATm s₁) (θ : ESub s₁ s₂),
    (t.esubst θ).erase = t.erase.subst θ.paths
  | .path _ _, _ => rfl
  | .val v _, θ => by simp only [ATm.esubst, ATm.erase, Tm.subst, AVal.erase_esubst v θ]
  | .app _ _ _ _, _ => rfl
  | .lett t u, θ => by
      simp only [ATm.esubst, ATm.erase, Tm.subst, ATm.erase_esubst t θ,
        ATm.erase_esubst u θ.lift, ESub.lift_paths]
  | .cast t _, θ => by simp only [ATm.esubst, ATm.erase, ATm.erase_esubst t θ]
theorem AVal.erase_esubst : ∀ (v : AVal s₁) (θ : ESub s₁ s₂),
    (v.esubst θ).erase = v.erase.subst θ.paths
  | .new _ ds, θ => by
      simp only [AVal.esubst, AVal.erase, Val.subst, ADefs.erase_esubst ds θ.lift,
        ESub.lift_paths]
  | .lam _ t, θ => by
      simp only [AVal.esubst, AVal.erase, Val.subst, ATm.erase_esubst t θ.lift, ESub.lift_paths]
theorem ADef.erase_esubst : ∀ (d : ADef s₁) (θ : ESub s₁ s₂),
    (d.esubst θ).erase = d.erase.subst θ.paths
  | .typ _ _, _ => rfl
  | .path _ _ _, _ => rfl
  | .lam _ _ t _, θ => by
      simp only [ADef.esubst, ADef.erase, Def.subst, Rhs.subst, Val.subst,
        ATm.erase_esubst t θ.lift, ESub.lift_paths]
  | .new _ _ ds _, θ => by
      simp only [ADef.esubst, ADef.erase, Def.subst, Rhs.subst, Val.subst,
        ADefs.erase_esubst ds θ.lift, ESub.lift_paths]
theorem ADefs.erase_esubst : ∀ (ds : ADefs s₁) (θ : ESub s₁ s₂),
    (ds.esubst θ).erase = ds.erase.subst θ.paths
  | .nil, _ => rfl
  | .cons ds d, θ => by
      simp only [ADefs.esubst, ADefs.erase, Defs.subst, ADefs.erase_esubst ds θ,
        ADef.erase_esubst d θ]
end

/-! ## Composition -/

mutual
theorem ATm.rename_esubst : ∀ (t : ATm s₁) (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃),
    (t.rename ρ).esubst θ = t.esubst (ρ.pinnedEcomp θ)
  | .path _ P, ρ, θ => by
      simp only [ATm.rename, ATm.esubst, PEv.rename_esubst, Path.rename_subst, ESub.ecomp_paths]
  | .val v c, ρ, θ => by
      simp only [ATm.rename, ATm.esubst, AVal.rename_esubst v ρ θ, Co.rename_esubst]
  | .app _ _ _ _, ρ, θ => by
      simp only [ATm.rename, ATm.esubst, PEv.rename_esubst, Path.rename_subst, ESub.ecomp_paths]
  | .lett t u, ρ, θ => by
      simp only [ATm.rename, ATm.esubst, ATm.rename_esubst t ρ θ,
        ATm.rename_esubst u ρ.lift θ.lift, ESub.ecomp_lift]
  | .cast t c, ρ, θ => by
      simp only [ATm.rename, ATm.esubst, ATm.rename_esubst t ρ θ, Co.rename_esubst]
theorem AVal.rename_esubst : ∀ (v : AVal s₁) (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃),
    (v.rename ρ).esubst θ = v.esubst (ρ.pinnedEcomp θ)
  | .new _ ds, ρ, θ => by
      simp only [AVal.rename, AVal.esubst, ADefs.rename_esubst ds ρ.lift θ.lift,
        ESub.ecomp_lift, Ty.rename_subst, ESub.ecomp_paths, Rename.lift_pathComp]
  | .lam _ t, ρ, θ => by
      simp only [AVal.rename, AVal.esubst, ATm.rename_esubst t ρ.lift θ.lift,
        ESub.ecomp_lift, Ty.rename_subst, ESub.ecomp_paths]
theorem ADef.rename_esubst : ∀ (d : ADef s₁) (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃),
    (d.rename ρ).esubst θ = d.esubst (ρ.pinnedEcomp θ)
  | .typ _ _, ρ, θ => by
      simp only [ADef.rename, ADef.esubst, Ty.rename_subst, ESub.ecomp_paths]
  | .path _ _ _, ρ, θ => by
      simp only [ADef.rename, ADef.esubst, PEv.rename_esubst, Path.rename_subst,
        ESub.ecomp_paths]
  | .lam _ _ t _, ρ, θ => by
      simp only [ADef.rename, ADef.esubst, ATm.rename_esubst t ρ.lift θ.lift, ESub.ecomp_lift,
        Co.rename_esubst, Ty.rename_subst, ESub.ecomp_paths]
  | .new _ _ ds _, ρ, θ => by
      simp only [ADef.rename, ADef.esubst, ADefs.rename_esubst ds ρ.lift θ.lift,
        ESub.ecomp_lift, PEv.rename_esubst, Ty.rename_subst, ESub.ecomp_paths,
        Rename.lift_pathComp]
theorem ADefs.rename_esubst : ∀ (ds : ADefs s₁) (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃),
    (ds.rename ρ).esubst θ = ds.esubst (ρ.pinnedEcomp θ)
  | .nil, _, _ => rfl
  | .cons ds d, ρ, θ => by
      simp only [ADefs.rename, ADefs.esubst, ADefs.rename_esubst ds ρ θ,
        ADef.rename_esubst d ρ θ]
end

mutual
theorem ATm.esubst_esubst : ∀ (t : ATm s₁) (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃),
    (t.esubst θ₁).esubst θ₂ = t.esubst (θ₁.comp θ₂)
  | .path _ _, θ₁, θ₂ => by
      simp only [ATm.esubst, PEv.esubst_esubst, Path.subst_subst, ESub.comp_paths]
  | .val v _, θ₁, θ₂ => by
      simp only [ATm.esubst, AVal.esubst_esubst v θ₁ θ₂, Co.esubst_esubst]
  | .app _ _ _ _, θ₁, θ₂ => by
      simp only [ATm.esubst, PEv.esubst_esubst, Path.subst_subst, ESub.comp_paths]
  | .lett t u, θ₁, θ₂ => by
      simp only [ATm.esubst, ATm.esubst_esubst t θ₁ θ₂, ATm.esubst_esubst u θ₁.lift θ₂.lift,
        ESub.comp_lift]
  | .cast t _, θ₁, θ₂ => by
      simp only [ATm.esubst, ATm.esubst_esubst t θ₁ θ₂, Co.esubst_esubst]
theorem AVal.esubst_esubst : ∀ (v : AVal s₁) (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃),
    (v.esubst θ₁).esubst θ₂ = v.esubst (θ₁.comp θ₂)
  | .new _ ds, θ₁, θ₂ => by
      simp only [AVal.esubst, ADefs.esubst_esubst ds θ₁.lift θ₂.lift, ESub.comp_lift,
        Ty.subst_subst, ESub.comp_paths, PathSubst.comp_lift]
  | .lam _ t, θ₁, θ₂ => by
      simp only [AVal.esubst, ATm.esubst_esubst t θ₁.lift θ₂.lift, ESub.comp_lift,
        Ty.subst_subst, ESub.comp_paths]
theorem ADef.esubst_esubst : ∀ (d : ADef s₁) (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃),
    (d.esubst θ₁).esubst θ₂ = d.esubst (θ₁.comp θ₂)
  | .typ _ _, θ₁, θ₂ => by simp only [ADef.esubst, Ty.subst_subst, ESub.comp_paths]
  | .path _ _ _, θ₁, θ₂ => by
      simp only [ADef.esubst, PEv.esubst_esubst, Path.subst_subst, ESub.comp_paths]
  | .lam _ _ t _, θ₁, θ₂ => by
      simp only [ADef.esubst, ATm.esubst_esubst t θ₁.lift θ₂.lift, ESub.comp_lift,
        Co.esubst_esubst, Ty.subst_subst, ESub.comp_paths]
  | .new _ _ ds _, θ₁, θ₂ => by
      simp only [ADef.esubst, ADefs.esubst_esubst ds θ₁.lift θ₂.lift, ESub.comp_lift,
        PEv.esubst_esubst, Ty.subst_subst, ESub.comp_paths, PathSubst.comp_lift]
theorem ADefs.esubst_esubst : ∀ (ds : ADefs s₁) (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃),
    (ds.esubst θ₁).esubst θ₂ = ds.esubst (θ₁.comp θ₂)
  | .nil, _, _ => rfl
  | .cons ds d, θ₁, θ₂ => by
      simp only [ADefs.esubst, ADefs.esubst_esubst ds θ₁ θ₂, ADef.esubst_esubst d θ₁ θ₂]
end

mutual
theorem ATm.esubst_id : ∀ (t : ATm s), t.esubst ESub.id = t
  | .path _ _ => by simp only [ATm.esubst, PEv.esubst_id, ESub.id_paths, Path.subst_id]
  | .val v _ => by simp only [ATm.esubst, AVal.esubst_id v, Co.esubst_id]
  | .app _ _ _ _ => by simp only [ATm.esubst, PEv.esubst_id, ESub.id_paths, Path.subst_id]
  | .lett t u => by simp only [ATm.esubst, ESub.lift_id, ATm.esubst_id t, ATm.esubst_id u]
  | .cast t _ => by simp only [ATm.esubst, ATm.esubst_id t, Co.esubst_id]
theorem AVal.esubst_id : ∀ (v : AVal s), v.esubst ESub.id = v
  | .new _ ds => by
      simp only [AVal.esubst, ESub.lift_id, ADefs.esubst_id ds, ESub.id_paths,
        PathSubst.lift_id, Ty.subst_id]
  | .lam _ t => by
      simp only [AVal.esubst, ESub.lift_id, ATm.esubst_id t, ESub.id_paths, Ty.subst_id]
theorem ADef.esubst_id : ∀ (d : ADef s), d.esubst ESub.id = d
  | .typ _ _ => by simp only [ADef.esubst, ESub.id_paths, Ty.subst_id]
  | .path _ _ _ => by simp only [ADef.esubst, PEv.esubst_id, ESub.id_paths, Path.subst_id]
  | .lam _ _ t _ => by
      simp only [ADef.esubst, ESub.lift_id, ATm.esubst_id t, Co.esubst_id, ESub.id_paths,
        Ty.subst_id]
  | .new _ _ ds _ => by
      simp only [ADef.esubst, ESub.lift_id, ADefs.esubst_id ds, PEv.esubst_id, ESub.id_paths,
        PathSubst.lift_id, Ty.subst_id]
theorem ADefs.esubst_id : ∀ (ds : ADefs s), ds.esubst ESub.id = ds
  | .nil => rfl
  | .cons ds d => by simp only [ADefs.esubst, ADefs.esubst_id ds, ADef.esubst_id d]
end

/-! ## Weakening against instantiation, and the composition law of nested opening -/

theorem ADefs.rename_esubst_retract (ds : ADefs s₂) {ρ : Rename s₂ s₁} {θ : ESub s₁ s₂}
    (h : ρ.pinnedEcomp θ = ESub.id) : (ds.rename ρ).esubst θ = ds := by
  rw [ADefs.rename_esubst, h, ADefs.esubst_id]

theorem ATm.rename_esubst_retract (t : ATm s₂) {ρ : Rename s₂ s₁} {θ : ESub s₁ s₂}
    (h : ρ.pinnedEcomp θ = ESub.id) : (t.rename ρ).esubst θ = t := by
  rw [ATm.rename_esubst, h, ATm.esubst_id]

/-- Weakening, then instantiating the new variable by any evidence, is the identity. -/
theorem ADefs.weaken_inst (ds : ADefs s) (P : PEv s) :
    (ds.rename Rename.succ).esubst (ESub.one P) = ds :=
  ds.rename_esubst_retract (ESub.succ_ecomp_one P)

theorem ATm.weaken_inst (t : ATm s) (P : PEv s) :
    (t.rename Rename.succ).esubst (ESub.one P) = t :=
  t.rename_esubst_retract (ESub.succ_ecomp_one P)

/-- The composition law of nested opening (`design.md` 4.1): `(X[w := P]) θ = (X θ↑)[w := P θ]`.
`X` is a stored body; nothing is assumed about its typing. -/
theorem ADefs.esubst_one_esubst (ds : ADefs (s₁,x)) (P : PEv s₁) (θ : ESub s₁ s₂) :
    (ds.esubst (ESub.one P)).esubst θ = (ds.esubst θ.lift).esubst (ESub.one (P.esubst θ)) := by
  rw [ADefs.esubst_esubst, ADefs.esubst_esubst, ESub.one_comp]

theorem ATm.esubst_one_esubst (t : ATm (s₁,x)) (P : PEv s₁) (θ : ESub s₁ s₂) :
    (t.esubst (ESub.one P)).esubst θ = (t.esubst θ.lift).esubst (ESub.one (P.esubst θ)) := by
  rw [ATm.esubst_esubst, ATm.esubst_esubst, ESub.one_comp]

/-- The erasure of an instantiated body is the erased body opened at the path of the evidence, by
the source's `substPath`. -/
theorem ADefs.erase_inst (ds : ADefs (s,x)) (P : PEv s) :
    (ds.esubst (ESub.one P)).erase = ds.erase.substPath P.path := by
  rw [ADefs.erase_esubst, ESub.one_paths]
  rfl

theorem ATm.erase_inst (t : ATm (s,x)) (P : PEv s) :
    (t.esubst (ESub.one P)).erase = t.erase.substPath P.path := by
  rw [ATm.erase_esubst, ESub.one_paths]
  rfl

end PinnedPDot.Ann

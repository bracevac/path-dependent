import CoPDotAnn.Evidence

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

namespace CoPDotAnn

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)

/-! ## Member seals (GDOT-5) -/

/-- A member seal of a root literal, in the scope under the literal's self: the type member `A`,
its definition `V`, the claimed bounds `L..U`, and the two coercions that justify them,
`c : L <: V` and `d : V <: U`.  Nothing here is typed. -/
structure ASeal (s : Sig) where
  A : Label
  V : Ty s
  L : Ty s
  U : Ty s
  c : Co s
  d : Co s

def ASeal.rename (e : ASeal s₁) (ρ : Rename s₁ s₂) : ASeal s₂ :=
  ⟨e.A, e.V.rename ρ, e.L.rename ρ, e.U.rename ρ, e.c.rename ρ, e.d.rename ρ⟩

def ASeal.esubst (e : ASeal s₁) (θ : ESub s₁ s₂) : ASeal s₂ :=
  ⟨e.A, e.V.subst θ.paths, e.L.subst θ.paths, e.U.subst θ.paths, e.c.esubst θ, e.d.esubst θ⟩

theorem ASeal.rename_esubst (e : ASeal s₁) (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃) :
    (e.rename ρ).esubst θ = e.esubst (ρ.ecomp θ) := by
  simp only [ASeal.rename, ASeal.esubst, Co.rename_esubst, Ty.rename_subst, ESub.ecomp_paths]

theorem ASeal.esubst_esubst (e : ASeal s₁) (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃) :
    (e.esubst θ₁).esubst θ₂ = e.esubst (θ₁.comp θ₂) := by
  simp only [ASeal.esubst, Co.esubst_esubst, Ty.subst_subst, ESub.comp_paths]

theorem ASeal.esubst_id (e : ASeal s) : e.esubst ESub.id = e := by
  cases e
  simp only [ASeal.esubst, Co.esubst_id, ESub.id_paths, Ty.subst_id]

theorem ASeal.map_rename_esubst (ss : List (ASeal s₁)) (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃) :
    (ss.map (·.rename ρ)).map (·.esubst θ) = ss.map (·.esubst (ρ.ecomp θ)) := by
  induction ss with
  | nil => rfl
  | cons e ss ih => simp only [List.map_cons, ih, ASeal.rename_esubst]

theorem ASeal.map_esubst_esubst (ss : List (ASeal s₁)) (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃) :
    (ss.map (·.esubst θ₁)).map (·.esubst θ₂) = ss.map (·.esubst (θ₁.comp θ₂)) := by
  induction ss with
  | nil => rfl
  | cons e ss ih => simp only [List.map_cons, ih, ASeal.esubst_esubst]

theorem ASeal.map_esubst_id (ss : List (ASeal s)) : ss.map (·.esubst ESub.id) = ss := by
  induction ss with
  | nil => rfl
  | cons e ss ih =>
      show e.esubst ESub.id :: ss.map (·.esubst ESub.id) = e :: ss
      rw [ASeal.esubst_id, ih]

end CoPDotAnn

/-! ## Seal metadata of a literal tree (GDOT-14; moved here for GDOT-15)

The pure representation of the metadata and its renaming and substitution, below the term syntax,
so that a sealed literal term can carry the metadata of its whole tree.  The declarations keep
their names of GDOT-14 (`NestedStore.Meta`, `Metas`, `Meta.empty`, `Meta.root`, `Meta.esubst`,
`Metas.esubst`).  `Meta.rename` is new as a structural operation: in GDOT-14 it was the
substitution by variables. -/

namespace NestedStore

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open CoPDotAnn (ASeal ESub)

mutual
/-- The seal metadata of a literal whose outer scope is `s`: the seals of the literal, in the
scope of its self, and the metadata of its nested literals. -/
inductive Meta : Sig → Type where
  | node : List (ASeal (s,x)) → Metas (s,x) → Meta s
/-- The metadata of the nested literals of a literal, by field label, newest last. -/
inductive Metas : Sig → Type where
  | nil : Metas s
  | cons : Metas s → Label → Meta s → Metas s
end

/-- No seal anywhere. -/
def Meta.empty : Meta s := .node [] .nil

/-- Seals at the literal itself only: the accepted metadata of a root literal. -/
def Meta.root (ss : List (ASeal (s,x))) : Meta s := .node ss .nil

mutual
/-- A renaming of the outer scope, in metadata (GDOT-15: structural). -/
def Meta.rename (ρ : Rename s₁ s₂) : Meta s₁ → Meta s₂
  | .node ss kids => .node (ss.map (·.rename ρ.lift)) (Metas.rename ρ.lift kids)
def Metas.rename (ρ : Rename t₁ t₂) : Metas t₁ → Metas t₂
  | .nil => .nil
  | .cons ks b M => .cons (Metas.rename ρ ks) b (Meta.rename ρ M)
end

mutual
/-- The substitution of the outer scope, in metadata. -/
def Meta.esubst (θ : ESub s₁ s₂) : Meta s₁ → Meta s₂
  | .node ss kids => .node (ss.map (·.esubst θ.lift)) (Metas.esubst θ.lift kids)
def Metas.esubst (θ : ESub t₁ t₂) : Metas t₁ → Metas t₂
  | .nil => .nil
  | .cons ks b M => .cons (Metas.esubst θ ks) b (Meta.esubst θ M)
end

mutual
theorem Meta.rename_esubst : ∀ {s₁ s₂ s₃ : Sig} (M : Meta s₁) (ρ : Rename s₁ s₂)
    (θ : ESub s₂ s₃), Meta.esubst θ (Meta.rename ρ M) = Meta.esubst (ρ.ecomp θ) M
  | _, _, _, .node ss kids, ρ, θ => by
      simp only [Meta.rename, Meta.esubst, CoPDotAnn.ASeal.map_rename_esubst,
        Metas.rename_esubst kids ρ.lift θ.lift, CoPDotAnn.ESub.ecomp_lift]
theorem Metas.rename_esubst : ∀ {t₁ t₂ t₃ : Sig} (ks : Metas t₁) (ρ : Rename t₁ t₂)
    (θ : ESub t₂ t₃), Metas.esubst θ (Metas.rename ρ ks) = Metas.esubst (ρ.ecomp θ) ks
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons ks b M, ρ, θ => by
      simp only [Metas.rename, Metas.esubst, Metas.rename_esubst ks ρ θ,
        Meta.rename_esubst M ρ θ]
end

mutual
theorem Meta.esubst_esubst : ∀ {s₁ s₂ s₃ : Sig} (M : Meta s₁) (θ₁ : ESub s₁ s₂)
    (θ₂ : ESub s₂ s₃), Meta.esubst θ₂ (Meta.esubst θ₁ M) = Meta.esubst (θ₁.comp θ₂) M
  | _, _, _, .node ss kids, θ₁, θ₂ => by
      simp only [Meta.esubst, CoPDotAnn.ASeal.map_esubst_esubst,
        Metas.esubst_esubst kids θ₁.lift θ₂.lift, CoPDotAnn.ESub.comp_lift]
theorem Metas.esubst_esubst : ∀ {t₁ t₂ t₃ : Sig} (ks : Metas t₁) (θ₁ : ESub t₁ t₂)
    (θ₂ : ESub t₂ t₃), Metas.esubst θ₂ (Metas.esubst θ₁ ks) = Metas.esubst (θ₁.comp θ₂) ks
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons ks b M, θ₁, θ₂ => by
      simp only [Metas.esubst, Metas.esubst_esubst ks θ₁ θ₂, Meta.esubst_esubst M θ₁ θ₂]
end

mutual
theorem Meta.esubst_id : ∀ {s : Sig} (M : Meta s), Meta.esubst ESub.id M = M
  | _, .node ss kids => by
      simp only [Meta.esubst, CoPDotAnn.ESub.lift_id, CoPDotAnn.ASeal.map_esubst_id,
        Metas.esubst_id kids]
theorem Metas.esubst_id : ∀ {t : Sig} (ks : Metas t), Metas.esubst ESub.id ks = ks
  | _, .nil => rfl
  | _, .cons ks b M => by simp only [Metas.esubst, Metas.esubst_id ks, Meta.esubst_id M]
end

end NestedStore

namespace CoPDotAnn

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
  /-- GDOT-5: a **sealed literal** under a coercion, `ν(z : T) ds sealed M`.  It erases to the
  literal without the seals.  *Changed for GDOT-15:* the term carries the seal metadata `M` of
  its whole literal tree (`NestedStore.Meta`), the nested literals included; it carried a list of
  seals of the root literal.  The root-only case is `Meta.root ss`, and no seal is `Meta.empty`.
  Values, and with them stored values, carry no seal: the metadata of a stored literal are beside
  it in the store.

  *Changed for GDOT-20:* the last component is **a certificate**: path evidence `Q` for the
  variable the literal will be allocated at, in the scope with that variable.  It was a coercion
  `c` out of the precise recursive type of the literal; that form is the derived constructor
  `ATm.valSc`, with `Q = cast (var here) c.weaken`. -/
  | valS : Ty (s,x) → ADefs (s,x) → NestedStore.Meta s → PEv (s,x) → ATm s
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
  | .valS T ds _ _ => .val (.new T ds.erase)     -- the seals are evidence only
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
  | .valS T ds M Q, ρ =>
      .valS (T.rename ρ.lift) (ds.rename ρ.lift) (NestedStore.Meta.rename ρ M) (Q.rename ρ.lift)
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
  | .valS T ds M Q, θ =>
      .valS (T.subst θ.paths.lift) (ds.esubst θ.lift) (NestedStore.Meta.esubst θ M)
        (Q.esubst θ.lift)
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
  | .valS _ ds _ _, ρ => by
      simp only [ATm.rename, ATm.erase, Tm.rename, Val.rename, ADefs.erase_rename ds ρ.lift]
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
  | .valS _ ds _ _, θ => by
      simp only [ATm.esubst, ATm.erase, Tm.subst, Val.subst, ADefs.erase_esubst ds θ.lift,
        ESub.lift_paths]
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
    (t.rename ρ).esubst θ = t.esubst (ρ.ecomp θ)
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
  | .valS _ ds _ _, ρ, θ => by
      simp only [ATm.rename, ATm.esubst, ADefs.rename_esubst ds ρ.lift θ.lift, ESub.ecomp_lift,
        Ty.rename_subst, ESub.ecomp_paths, Rename.lift_pathComp, PEv.rename_esubst,
        NestedStore.Meta.rename_esubst]
theorem AVal.rename_esubst : ∀ (v : AVal s₁) (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃),
    (v.rename ρ).esubst θ = v.esubst (ρ.ecomp θ)
  | .new _ ds, ρ, θ => by
      simp only [AVal.rename, AVal.esubst, ADefs.rename_esubst ds ρ.lift θ.lift,
        ESub.ecomp_lift, Ty.rename_subst, ESub.ecomp_paths, Rename.lift_pathComp]
  | .lam _ t, ρ, θ => by
      simp only [AVal.rename, AVal.esubst, ATm.rename_esubst t ρ.lift θ.lift,
        ESub.ecomp_lift, Ty.rename_subst, ESub.ecomp_paths]
theorem ADef.rename_esubst : ∀ (d : ADef s₁) (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃),
    (d.rename ρ).esubst θ = d.esubst (ρ.ecomp θ)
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
    (ds.rename ρ).esubst θ = ds.esubst (ρ.ecomp θ)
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
  | .valS _ ds _ _, θ₁, θ₂ => by
      simp only [ATm.esubst, ADefs.esubst_esubst ds θ₁.lift θ₂.lift, ESub.comp_lift,
        Ty.subst_subst, ESub.comp_paths, PathSubst.comp_lift, PEv.esubst_esubst,
        NestedStore.Meta.esubst_esubst]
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
  | .valS _ ds _ _ => by
      simp only [ATm.esubst, ESub.lift_id, ADefs.esubst_id ds, ESub.id_paths, PathSubst.lift_id,
        Ty.subst_id, PEv.esubst_id, NestedStore.Meta.esubst_id]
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
    (h : ρ.ecomp θ = ESub.id) : (ds.rename ρ).esubst θ = ds := by
  rw [ADefs.rename_esubst, h, ADefs.esubst_id]

theorem ATm.rename_esubst_retract (t : ATm s₂) {ρ : Rename s₂ s₁} {θ : ESub s₁ s₂}
    (h : ρ.ecomp θ = ESub.id) : (t.rename ρ).esubst θ = t := by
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

/-! ## The sealed literal under a coercion, as a derived form (GDOT-20) -/

/-- **The form of a sealed literal before GDOT-20**: under a coercion `c` out of its precise
recursive type.  It is the sealed literal whose certificate is the allocation variable under the
weakened coercion. -/
abbrev ATm.valSc (T : Ty (s,x)) (ds : ADefs (s,x)) (M : NestedStore.Meta s) (c : Co s) : ATm s :=
  .valS T ds M (.cast (.var .here) c.weaken)

/-- It erases to the literal. -/
theorem ATm.valSc_erase (T : Ty (s,x)) (ds : ADefs (s,x)) (M : NestedStore.Meta s) (c : Co s) :
    (ATm.valSc T ds M c).erase = .val (.new T ds.erase) := rfl

end CoPDotAnn

/-! ## Reading a definition at a label (moved here for GDOT-15)

`ADef.label` and `ADefs.get?` were defined in `CoPDotStore/Binding.lean`.  The typing of seal
metadata (`NestedStore.MetaTy`, `CoPDotAnn/Typing.lean`) reads a nested literal definition at its
label, so the two definitions are needed below the typing judgment.  Their names are unchanged;
the lemmas about them stay in `Binding.lean`. -/

namespace CoPDotStore

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open CoPDotAnn (ADef ADefs)

/-- The label of an annotated definition. -/
def ADef.label : ADef s → Label
  | .typ A _ => A
  | .path a _ _ => a
  | .lam a _ _ _ => a
  | .new a _ _ _ => a

/-- The newest definition at a label, as the source's `Defs.get`. -/
def ADefs.get? : ADefs s → Label → Option (ADef s)
  | .nil, _ => none
  | .cons ds d, l => if ADef.label d = l then some d else ADefs.get? ds l

end CoPDotStore

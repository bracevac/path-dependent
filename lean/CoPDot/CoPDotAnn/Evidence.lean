import CoPDotProbe.Conversion
import Coercions.PDot.Source.Derived

/-!
# Evidence: the full syntax of `design.md` section 2, with its binding algebra

Probe 1 had the fragment `var sel unfold cast` and `id ; fld all up dn`.  Annotation of the source
rules needs one former per rule, so this file has all of them: path evidence
`var sel fldI sngl selS fold unfold both cast` and coercions
`id top bot ; π₁ π₂ ⟨,⟩ fld typ all dn up rp rq`.  The declarations are new (probe 1's `PEv` and `Co`
are not imported); probe 1's `Relation` and `Conversion` are imported unchanged.

Evidence carries source-visible data: the path of `fldI`, the body type of `fold`, the hole type of
`rp` and `rq`.  A renaming renames them and an evidence substitution `θ` substitutes them by
`θ.paths`.

Results, all syntactic: `PEv.path_rename`, `PEv.path_esubst`, the four composition laws
(`rename_rename`, `rename_esubst`, `esubst_rename`, `esubst_esubst`) and `esubst_id`, for both
families, with the lift laws of the substitutions they need.
-/

set_option linter.unusedSimpArgs false

namespace CoPDotAnn

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)

mutual
/-- Path evidence, one former per path rule of `Source.HasTy`. -/
inductive PEv : Sig → Type where
  | var : BVar s .var → PEv s
  | sel : PEv s → Label → PEv s
  | fldI : Path s → Label → PEv s → PEv s
  | sngl : PEv s → PEv s → PEv s
  | selS : PEv s → Label → PEv s → PEv s
  | fold : Ty (s,x) → PEv s → PEv s
  | unfold : PEv s → PEv s
  | both : PEv s → PEv s → PEv s
  | cast : PEv s → Co s → PEv s
  /-- A sealed type member, as evidence (GDOT-4): the object at the path has the member `A` with
  the two claimed bounds.  The claim is carried in the syntax.  It is backed by a seal table and
  not by a typing premise. -/
  | sld : Path s → Label → Ty s → Ty s → PEv s
/-- Coercions, one former per rule of `Source.Sub`.  `all c d` binds the argument in `d`; `rp` and
`rq` carry the hole type, which binds the hole variable. -/
inductive Co : Sig → Type where
  | id : Co s
  | top : Co s
  | bot : Co s
  | seq : Co s → Co s → Co s
  | p1 : Co s
  | p2 : Co s
  | pair : Co s → Co s → Co s
  | fld : Label → Co s → Co s
  | typ : Label → Co s → Co s → Co s
  | all : Co s → Co (s,x) → Co s
  | dn : PEv s → Label → Co s
  | up : PEv s → Label → Co s
  | rp : PEv s → PEv s → Ty (s,x) → Co s
  | rq : PEv s → PEv s → Ty (s,x) → Co s
  /-- A coercion between two recursive types, from a coercion between their bodies.  The body
  lives under the self binder of the two types. -/
  | mu : Co (s,x) → Co s
  /-- The injection into a sealed type member (GDOT-4), with its claimed lower bound.  It is
  suspended when it runs. -/
  | dnS : Path s → Label → Ty s → Co s
end

/-- The path that evidence types. -/
def PEv.path : PEv s → Path s
  | .var y => .var y
  | .sel P a => .sel P.path a
  | .fldI p _ _ => p
  | .sngl P _ => P.path
  | .selS P a _ => .sel P.path a
  | .fold _ P => P.path
  | .unfold P => P.path
  | .both P _ => P.path
  | .cast P _ => P.path
  | .sld p _ _ _ => p

/-! ## Renaming -/

mutual
def PEv.rename : PEv s₁ → Rename s₁ s₂ → PEv s₂
  | .var y, ρ => .var (ρ.var y)
  | .sel P a, ρ => .sel (P.rename ρ) a
  | .fldI p a Q, ρ => .fldI (p.rename ρ) a (Q.rename ρ)
  | .sngl P Q, ρ => .sngl (P.rename ρ) (Q.rename ρ)
  | .selS P a Q, ρ => .selS (P.rename ρ) a (Q.rename ρ)
  | .fold T P, ρ => .fold (T.rename ρ.lift) (P.rename ρ)
  | .unfold P, ρ => .unfold (P.rename ρ)
  | .both P Q, ρ => .both (P.rename ρ) (Q.rename ρ)
  | .cast P c, ρ => .cast (P.rename ρ) (c.rename ρ)
  | .sld p A L U, ρ => .sld (p.rename ρ) A (L.rename ρ) (U.rename ρ)
def Co.rename : Co s₁ → Rename s₁ s₂ → Co s₂
  | .id, _ => .id
  | .top, _ => .top
  | .bot, _ => .bot
  | .seq c d, ρ => .seq (c.rename ρ) (d.rename ρ)
  | .p1, _ => .p1
  | .p2, _ => .p2
  | .pair c d, ρ => .pair (c.rename ρ) (d.rename ρ)
  | .fld a c, ρ => .fld a (c.rename ρ)
  | .typ A c d, ρ => .typ A (c.rename ρ) (d.rename ρ)
  | .all c d, ρ => .all (c.rename ρ) (d.rename ρ.lift)
  | .dn R A, ρ => .dn (R.rename ρ) A
  | .up R A, ρ => .up (R.rename ρ) A
  | .rp P Q H, ρ => .rp (P.rename ρ) (Q.rename ρ) (H.rename ρ.lift)
  | .rq P Q H, ρ => .rq (P.rename ρ) (Q.rename ρ) (H.rename ρ.lift)
  | .mu c, ρ => .mu (c.rename ρ.lift)
  | .dnS p A L, ρ => .dnS (p.rename ρ) A (L.rename ρ)
end

def PEv.weaken (P : PEv s) : PEv (s,x) := P.rename Rename.succ
def Co.weaken (c : Co s) : Co (s,x) := c.rename Rename.succ

theorem PEv.path_rename : ∀ (P : PEv s₁) (ρ : Rename s₁ s₂), (P.rename ρ).path = P.path.rename ρ
  | .var _, _ => rfl
  | .sel P a, ρ => by simp only [PEv.rename, PEv.path, PEv.path_rename P ρ, Path.rename_sel]
  | .fldI _ _ _, _ => rfl
  | .sngl P _, ρ => by simp only [PEv.rename, PEv.path, PEv.path_rename P ρ]
  | .selS P a _, ρ => by simp only [PEv.rename, PEv.path, PEv.path_rename P ρ, Path.rename_sel]
  | .fold _ P, ρ => by simp only [PEv.rename, PEv.path, PEv.path_rename P ρ]
  | .unfold P, ρ => by simp only [PEv.rename, PEv.path, PEv.path_rename P ρ]
  | .both P _, ρ => by simp only [PEv.rename, PEv.path, PEv.path_rename P ρ]
  | .cast P _, ρ => by simp only [PEv.rename, PEv.path, PEv.path_rename P ρ]
  | .sld _ _ _ _, _ => rfl

/-! ## Evidence substitutions -/

/-- An evidence substitution: path evidence for each variable. -/
structure ESub (s₁ s₂ : Sig) where
  var : BVar s₁ .var → PEv s₂

namespace ESub

theorem ext {θ θ' : ESub s₁ s₂} (h : ∀ y, θ.var y = θ'.var y) : θ = θ' := by
  cases θ; cases θ'
  simp only [ESub.mk.injEq]
  funext y
  exact h y

/-- The path substitution an evidence substitution induces.  It acts on types and source paths. -/
def paths (θ : ESub s₁ s₂) : PathSubst s₁ s₂ := ⟨fun y => (θ.var y).path⟩

/-- Under one binder: the new variable goes to itself, the others are weakened. -/
def lift (θ : ESub s₁ s₂) : ESub (s₁,x) (s₂,x) where
  var := fun
    | .here => .var .here
    | .there y => (θ.var y).weaken

/-- The identity. -/
def id : ESub s s := ⟨PEv.var⟩

/-- Substitute the innermost variable by evidence `Q`, and nothing else. -/
def one (Q : PEv s) : ESub (s,x) s where
  var := fun
    | .here => Q
    | .there y => .var y

/-- A renaming followed by an evidence substitution. -/
def _root_.Paths.FCdot.Rename.ecomp (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃) : ESub s₁ s₃ :=
  ⟨fun y => θ.var (ρ.var y)⟩

/-- An evidence substitution followed by a renaming. -/
def compRename (θ : ESub s₁ s₂) (ρ : Rename s₂ s₃) : ESub s₁ s₃ :=
  ⟨fun y => (θ.var y).rename ρ⟩

theorem lift_paths (θ : ESub s₁ s₂) : θ.lift.paths = θ.paths.lift := by
  apply PathSubst.funext'
  intro y
  cases y with
  | here => rfl
  | there y => exact PEv.path_rename (θ.var y) Rename.succ

theorem id_paths : (id : ESub s s).paths = PathSubst.ofRename Rename.id :=
  PathSubst.funext' (fun _ => rfl)

theorem one_paths (Q : PEv s) : (one Q).paths = PathSubst.one Q.path := by
  apply PathSubst.funext'
  intro y
  cases y <;> rfl

theorem lift_id : (id : ESub s s).lift = id := by
  apply ext
  intro y
  cases y <;> rfl

theorem ecomp_paths (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃) :
    (ρ.ecomp θ).paths = ρ.pathComp θ.paths :=
  PathSubst.funext' (fun _ => rfl)

theorem ecomp_lift (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃) :
    (ρ.ecomp θ).lift = ρ.lift.ecomp θ.lift := by
  apply ext
  intro y
  cases y <;> rfl

theorem compRename_paths (θ : ESub s₁ s₂) (ρ : Rename s₂ s₃) :
    (θ.compRename ρ).paths = θ.paths.compRename ρ :=
  PathSubst.funext' (fun y => PEv.path_rename (θ.var y) ρ)

end ESub

mutual
def PEv.esubst : PEv s₁ → ESub s₁ s₂ → PEv s₂
  | .var y, θ => θ.var y
  | .sel P a, θ => .sel (P.esubst θ) a
  | .fldI p a Q, θ => .fldI (p.subst θ.paths) a (Q.esubst θ)
  | .sngl P Q, θ => .sngl (P.esubst θ) (Q.esubst θ)
  | .selS P a Q, θ => .selS (P.esubst θ) a (Q.esubst θ)
  | .fold T P, θ => .fold (T.subst θ.paths.lift) (P.esubst θ)
  | .unfold P, θ => .unfold (P.esubst θ)
  | .both P Q, θ => .both (P.esubst θ) (Q.esubst θ)
  | .cast P c, θ => .cast (P.esubst θ) (c.esubst θ)
  | .sld p A L U, θ => .sld (p.subst θ.paths) A (L.subst θ.paths) (U.subst θ.paths)
def Co.esubst : Co s₁ → ESub s₁ s₂ → Co s₂
  | .id, _ => .id
  | .top, _ => .top
  | .bot, _ => .bot
  | .seq c d, θ => .seq (c.esubst θ) (d.esubst θ)
  | .p1, _ => .p1
  | .p2, _ => .p2
  | .pair c d, θ => .pair (c.esubst θ) (d.esubst θ)
  | .fld a c, θ => .fld a (c.esubst θ)
  | .typ A c d, θ => .typ A (c.esubst θ) (d.esubst θ)
  | .all c d, θ => .all (c.esubst θ) (d.esubst θ.lift)
  | .dn R A, θ => .dn (R.esubst θ) A
  | .up R A, θ => .up (R.esubst θ) A
  | .rp P Q H, θ => .rp (P.esubst θ) (Q.esubst θ) (H.subst θ.paths.lift)
  | .rq P Q H, θ => .rq (P.esubst θ) (Q.esubst θ) (H.subst θ.paths.lift)
  | .mu c, θ => .mu (c.esubst θ.lift)
  | .dnS p A L, θ => .dnS (p.subst θ.paths) A (L.subst θ.paths)
end

/-- The path of substituted evidence is the substituted path. -/
theorem PEv.path_esubst : ∀ (P : PEv s₁) (θ : ESub s₁ s₂),
    (P.esubst θ).path = P.path.subst θ.paths
  | .var _, _ => rfl
  | .sel P a, θ => by simp only [PEv.esubst, PEv.path, PEv.path_esubst P θ, Path.subst_sel]
  | .fldI _ _ _, _ => rfl
  | .sngl P _, θ => by simp only [PEv.esubst, PEv.path, PEv.path_esubst P θ]
  | .selS P a _, θ => by simp only [PEv.esubst, PEv.path, PEv.path_esubst P θ, Path.subst_sel]
  | .fold _ P, θ => by simp only [PEv.esubst, PEv.path, PEv.path_esubst P θ]
  | .unfold P, θ => by simp only [PEv.esubst, PEv.path, PEv.path_esubst P θ]
  | .both P _, θ => by simp only [PEv.esubst, PEv.path, PEv.path_esubst P θ]
  | .cast P _, θ => by simp only [PEv.esubst, PEv.path, PEv.path_esubst P θ]
  | .sld _ _ _ _, _ => rfl

/-- Evidence substitutions compose. -/
def ESub.comp (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃) : ESub s₁ s₃ :=
  ⟨fun y => (θ₁.var y).esubst θ₂⟩

theorem ESub.comp_paths (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃) :
    (θ₁.comp θ₂).paths = θ₁.paths.comp θ₂.paths :=
  PathSubst.funext' (fun y => PEv.path_esubst (θ₁.var y) θ₂)

/-! ## Laws of the source's type operations that `Binding` does not state -/

theorem Ty.rename_subst (T : Ty s₁) (ρ : Rename s₁ s₂) (σ : PathSubst s₂ s₃) :
    (T.rename ρ).subst σ = T.subst (ρ.pathComp σ) := by
  have h : (PathSubst.ofRename ρ).comp σ = ρ.pathComp σ := PathSubst.funext' (fun _ => rfl)
  rw [← Ty.subst_ofRename, Ty.subst_subst, h]

theorem Ty.subst_rename (T : Ty s₁) (σ : PathSubst s₁ s₂) (ρ : Rename s₂ s₃) :
    (T.subst σ).rename ρ = T.subst (σ.compRename ρ) := by
  have h : σ.comp (PathSubst.ofRename ρ) = σ.compRename ρ :=
    PathSubst.funext' (fun y => Path.subst_ofRename (σ.var y) ρ)
  rw [← Ty.subst_ofRename, Ty.subst_subst, h]

theorem Ty.subst_id (T : Ty s) : T.subst (PathSubst.ofRename Rename.id) = T := by
  rw [Ty.subst_ofRename, Ty.rename_id]

theorem Path.subst_id (p : Path s) : p.subst (PathSubst.ofRename Rename.id) = p := by
  rw [Path.subst_ofRename, Path.rename_id]

theorem PathSubst.lift_id :
    (PathSubst.ofRename (Rename.id : Rename s s)).lift = PathSubst.ofRename Rename.id := by
  rw [PathSubst.lift_ofRename, Rename.lift_id]

/-! ## The composition laws -/

mutual
theorem PEv.rename_rename : ∀ (P : PEv s₁) (ρ : Rename s₁ s₂) (ρ' : Rename s₂ s₃),
    (P.rename ρ).rename ρ' = P.rename (ρ.comp ρ')
  | .var _, _, _ => rfl
  | .sel P _, ρ, ρ' => by simp only [PEv.rename, PEv.rename_rename P ρ ρ']
  | .fldI _ _ Q, ρ, ρ' => by simp only [PEv.rename, PEv.rename_rename Q ρ ρ', Path.rename_comp]
  | .sngl P Q, ρ, ρ' => by
      simp only [PEv.rename, PEv.rename_rename P ρ ρ', PEv.rename_rename Q ρ ρ']
  | .selS P _ Q, ρ, ρ' => by
      simp only [PEv.rename, PEv.rename_rename P ρ ρ', PEv.rename_rename Q ρ ρ']
  | .fold _ P, ρ, ρ' => by
      simp only [PEv.rename, PEv.rename_rename P ρ ρ', Ty.rename_rename, Rename.lift_comp]
  | .unfold P, ρ, ρ' => by simp only [PEv.rename, PEv.rename_rename P ρ ρ']
  | .both P Q, ρ, ρ' => by
      simp only [PEv.rename, PEv.rename_rename P ρ ρ', PEv.rename_rename Q ρ ρ']
  | .cast P c, ρ, ρ' => by
      simp only [PEv.rename, PEv.rename_rename P ρ ρ', Co.rename_rename c ρ ρ']
  | .sld _ _ _ _, ρ, ρ' => by simp only [PEv.rename, Path.rename_comp, Ty.rename_rename]
theorem Co.rename_rename : ∀ (c : Co s₁) (ρ : Rename s₁ s₂) (ρ' : Rename s₂ s₃),
    (c.rename ρ).rename ρ' = c.rename (ρ.comp ρ')
  | .id, _, _ => rfl
  | .top, _, _ => rfl
  | .bot, _, _ => rfl
  | .seq c d, ρ, ρ' => by
      simp only [Co.rename, Co.rename_rename c ρ ρ', Co.rename_rename d ρ ρ']
  | .p1, _, _ => rfl
  | .p2, _, _ => rfl
  | .pair c d, ρ, ρ' => by
      simp only [Co.rename, Co.rename_rename c ρ ρ', Co.rename_rename d ρ ρ']
  | .fld _ c, ρ, ρ' => by simp only [Co.rename, Co.rename_rename c ρ ρ']
  | .typ _ c d, ρ, ρ' => by
      simp only [Co.rename, Co.rename_rename c ρ ρ', Co.rename_rename d ρ ρ']
  | .all c d, ρ, ρ' => by
      simp only [Co.rename, Co.rename_rename c ρ ρ', Co.rename_rename d ρ.lift ρ'.lift,
        Rename.lift_comp]
  | .dn R _, ρ, ρ' => by simp only [Co.rename, PEv.rename_rename R ρ ρ']
  | .up R _, ρ, ρ' => by simp only [Co.rename, PEv.rename_rename R ρ ρ']
  | .rp P Q _, ρ, ρ' => by
      simp only [Co.rename, PEv.rename_rename P ρ ρ', PEv.rename_rename Q ρ ρ',
        Ty.rename_rename, Rename.lift_comp]
  | .rq P Q _, ρ, ρ' => by
      simp only [Co.rename, PEv.rename_rename P ρ ρ', PEv.rename_rename Q ρ ρ',
        Ty.rename_rename, Rename.lift_comp]
  | .mu c, ρ, ρ' => by
      simp only [Co.rename, Co.rename_rename c ρ.lift ρ'.lift, Rename.lift_comp]
  | .dnS _ _ _, ρ, ρ' => by simp only [Co.rename, Path.rename_comp, Ty.rename_rename]
end

mutual
theorem PEv.rename_esubst : ∀ (P : PEv s₁) (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃),
    (P.rename ρ).esubst θ = P.esubst (ρ.ecomp θ)
  | .var _, _, _ => rfl
  | .sel P _, ρ, θ => by simp only [PEv.rename, PEv.esubst, PEv.rename_esubst P ρ θ]
  | .fldI _ _ Q, ρ, θ => by
      simp only [PEv.rename, PEv.esubst, PEv.rename_esubst Q ρ θ, Path.rename_subst,
        ESub.ecomp_paths]
  | .sngl P Q, ρ, θ => by
      simp only [PEv.rename, PEv.esubst, PEv.rename_esubst P ρ θ, PEv.rename_esubst Q ρ θ]
  | .selS P _ Q, ρ, θ => by
      simp only [PEv.rename, PEv.esubst, PEv.rename_esubst P ρ θ, PEv.rename_esubst Q ρ θ]
  | .fold _ P, ρ, θ => by
      simp only [PEv.rename, PEv.esubst, PEv.rename_esubst P ρ θ, Ty.rename_subst,
        ESub.ecomp_paths, Rename.lift_pathComp]
  | .unfold P, ρ, θ => by simp only [PEv.rename, PEv.esubst, PEv.rename_esubst P ρ θ]
  | .both P Q, ρ, θ => by
      simp only [PEv.rename, PEv.esubst, PEv.rename_esubst P ρ θ, PEv.rename_esubst Q ρ θ]
  | .cast P c, ρ, θ => by
      simp only [PEv.rename, PEv.esubst, PEv.rename_esubst P ρ θ, Co.rename_esubst c ρ θ]
  | .sld _ _ _ _, ρ, θ => by
      simp only [PEv.rename, PEv.esubst, Path.rename_subst, Ty.rename_subst, ESub.ecomp_paths]
theorem Co.rename_esubst : ∀ (c : Co s₁) (ρ : Rename s₁ s₂) (θ : ESub s₂ s₃),
    (c.rename ρ).esubst θ = c.esubst (ρ.ecomp θ)
  | .id, _, _ => rfl
  | .top, _, _ => rfl
  | .bot, _, _ => rfl
  | .seq c d, ρ, θ => by
      simp only [Co.rename, Co.esubst, Co.rename_esubst c ρ θ, Co.rename_esubst d ρ θ]
  | .p1, _, _ => rfl
  | .p2, _, _ => rfl
  | .pair c d, ρ, θ => by
      simp only [Co.rename, Co.esubst, Co.rename_esubst c ρ θ, Co.rename_esubst d ρ θ]
  | .fld _ c, ρ, θ => by simp only [Co.rename, Co.esubst, Co.rename_esubst c ρ θ]
  | .typ _ c d, ρ, θ => by
      simp only [Co.rename, Co.esubst, Co.rename_esubst c ρ θ, Co.rename_esubst d ρ θ]
  | .all c d, ρ, θ => by
      simp only [Co.rename, Co.esubst, Co.rename_esubst c ρ θ,
        Co.rename_esubst d ρ.lift θ.lift, ESub.ecomp_lift]
  | .dn R _, ρ, θ => by simp only [Co.rename, Co.esubst, PEv.rename_esubst R ρ θ]
  | .up R _, ρ, θ => by simp only [Co.rename, Co.esubst, PEv.rename_esubst R ρ θ]
  | .rp P Q _, ρ, θ => by
      simp only [Co.rename, Co.esubst, PEv.rename_esubst P ρ θ, PEv.rename_esubst Q ρ θ,
        Ty.rename_subst, ESub.ecomp_paths, Rename.lift_pathComp]
  | .rq P Q _, ρ, θ => by
      simp only [Co.rename, Co.esubst, PEv.rename_esubst P ρ θ, PEv.rename_esubst Q ρ θ,
        Ty.rename_subst, ESub.ecomp_paths, Rename.lift_pathComp]
  | .mu c, ρ, θ => by
      simp only [Co.rename, Co.esubst, Co.rename_esubst c ρ.lift θ.lift, ESub.ecomp_lift]
  | .dnS _ _ _, ρ, θ => by
      simp only [Co.rename, Co.esubst, Path.rename_subst, Ty.rename_subst, ESub.ecomp_paths]
end

theorem ESub.compRename_lift (θ : ESub s₁ s₂) (ρ : Rename s₂ s₃) :
    (θ.compRename ρ).lift = θ.lift.compRename ρ.lift := by
  apply ESub.ext
  intro y
  cases y with
  | here => rfl
  | there y =>
      show ((θ.var y).rename ρ).rename Rename.succ = ((θ.var y).rename Rename.succ).rename ρ.lift
      rw [PEv.rename_rename, PEv.rename_rename, Rename.succ_lift]

mutual
theorem PEv.esubst_rename : ∀ (P : PEv s₁) (θ : ESub s₁ s₂) (ρ : Rename s₂ s₃),
    (P.esubst θ).rename ρ = P.esubst (θ.compRename ρ)
  | .var _, _, _ => rfl
  | .sel P _, θ, ρ => by simp only [PEv.rename, PEv.esubst, PEv.esubst_rename P θ ρ]
  | .fldI _ _ Q, θ, ρ => by
      simp only [PEv.rename, PEv.esubst, PEv.esubst_rename Q θ ρ, Path.subst_rename,
        ESub.compRename_paths]
  | .sngl P Q, θ, ρ => by
      simp only [PEv.rename, PEv.esubst, PEv.esubst_rename P θ ρ, PEv.esubst_rename Q θ ρ]
  | .selS P _ Q, θ, ρ => by
      simp only [PEv.rename, PEv.esubst, PEv.esubst_rename P θ ρ, PEv.esubst_rename Q θ ρ]
  | .fold _ P, θ, ρ => by
      simp only [PEv.rename, PEv.esubst, PEv.esubst_rename P θ ρ, Ty.subst_rename,
        ESub.compRename_paths, PathSubst.lift_compRename]
  | .unfold P, θ, ρ => by simp only [PEv.rename, PEv.esubst, PEv.esubst_rename P θ ρ]
  | .both P Q, θ, ρ => by
      simp only [PEv.rename, PEv.esubst, PEv.esubst_rename P θ ρ, PEv.esubst_rename Q θ ρ]
  | .cast P c, θ, ρ => by
      simp only [PEv.rename, PEv.esubst, PEv.esubst_rename P θ ρ, Co.esubst_rename c θ ρ]
  | .sld _ _ _ _, θ, ρ => by
      simp only [PEv.rename, PEv.esubst, Path.subst_rename, Ty.subst_rename,
        ESub.compRename_paths]
theorem Co.esubst_rename : ∀ (c : Co s₁) (θ : ESub s₁ s₂) (ρ : Rename s₂ s₃),
    (c.esubst θ).rename ρ = c.esubst (θ.compRename ρ)
  | .id, _, _ => rfl
  | .top, _, _ => rfl
  | .bot, _, _ => rfl
  | .seq c d, θ, ρ => by
      simp only [Co.rename, Co.esubst, Co.esubst_rename c θ ρ, Co.esubst_rename d θ ρ]
  | .p1, _, _ => rfl
  | .p2, _, _ => rfl
  | .pair c d, θ, ρ => by
      simp only [Co.rename, Co.esubst, Co.esubst_rename c θ ρ, Co.esubst_rename d θ ρ]
  | .fld _ c, θ, ρ => by simp only [Co.rename, Co.esubst, Co.esubst_rename c θ ρ]
  | .typ _ c d, θ, ρ => by
      simp only [Co.rename, Co.esubst, Co.esubst_rename c θ ρ, Co.esubst_rename d θ ρ]
  | .all c d, θ, ρ => by
      simp only [Co.rename, Co.esubst, Co.esubst_rename c θ ρ,
        Co.esubst_rename d θ.lift ρ.lift, ESub.compRename_lift]
  | .dn R _, θ, ρ => by simp only [Co.rename, Co.esubst, PEv.esubst_rename R θ ρ]
  | .up R _, θ, ρ => by simp only [Co.rename, Co.esubst, PEv.esubst_rename R θ ρ]
  | .rp P Q _, θ, ρ => by
      simp only [Co.rename, Co.esubst, PEv.esubst_rename P θ ρ, PEv.esubst_rename Q θ ρ,
        Ty.subst_rename, ESub.compRename_paths, PathSubst.lift_compRename]
  | .rq P Q _, θ, ρ => by
      simp only [Co.rename, Co.esubst, PEv.esubst_rename P θ ρ, PEv.esubst_rename Q θ ρ,
        Ty.subst_rename, ESub.compRename_paths, PathSubst.lift_compRename]
  | .mu c, θ, ρ => by
      simp only [Co.rename, Co.esubst, Co.esubst_rename c θ.lift ρ.lift, ESub.compRename_lift]
  | .dnS _ _ _, θ, ρ => by
      simp only [Co.rename, Co.esubst, Path.subst_rename, Ty.subst_rename,
        ESub.compRename_paths]
end

/-- Weakening commutes with a substitution and its lift. -/
theorem PEv.weaken_esubst_lift (P : PEv s₁) (θ : ESub s₁ s₂) :
    P.weaken.esubst θ.lift = (P.esubst θ).weaken := by
  have h : (Rename.succ (k := .var)).ecomp θ.lift = θ.compRename Rename.succ :=
    ESub.ext (fun _ => rfl)
  rw [PEv.weaken, PEv.rename_esubst, h, PEv.weaken, PEv.esubst_rename]

theorem ESub.comp_lift (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃) :
    (θ₁.comp θ₂).lift = θ₁.lift.comp θ₂.lift := by
  apply ESub.ext
  intro y
  cases y with
  | here => rfl
  | there y => exact (PEv.weaken_esubst_lift (θ₁.var y) θ₂).symm

mutual
theorem PEv.esubst_esubst : ∀ (P : PEv s₁) (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃),
    (P.esubst θ₁).esubst θ₂ = P.esubst (θ₁.comp θ₂)
  | .var _, _, _ => rfl
  | .sel P _, θ₁, θ₂ => by simp only [PEv.esubst, PEv.esubst_esubst P θ₁ θ₂]
  | .fldI _ _ Q, θ₁, θ₂ => by
      simp only [PEv.esubst, PEv.esubst_esubst Q θ₁ θ₂, Path.subst_subst, ESub.comp_paths]
  | .sngl P Q, θ₁, θ₂ => by
      simp only [PEv.esubst, PEv.esubst_esubst P θ₁ θ₂, PEv.esubst_esubst Q θ₁ θ₂]
  | .selS P _ Q, θ₁, θ₂ => by
      simp only [PEv.esubst, PEv.esubst_esubst P θ₁ θ₂, PEv.esubst_esubst Q θ₁ θ₂]
  | .fold _ P, θ₁, θ₂ => by
      simp only [PEv.esubst, PEv.esubst_esubst P θ₁ θ₂, Ty.subst_subst, ESub.comp_paths,
        PathSubst.comp_lift]
  | .unfold P, θ₁, θ₂ => by simp only [PEv.esubst, PEv.esubst_esubst P θ₁ θ₂]
  | .both P Q, θ₁, θ₂ => by
      simp only [PEv.esubst, PEv.esubst_esubst P θ₁ θ₂, PEv.esubst_esubst Q θ₁ θ₂]
  | .cast P c, θ₁, θ₂ => by
      simp only [PEv.esubst, PEv.esubst_esubst P θ₁ θ₂, Co.esubst_esubst c θ₁ θ₂]
  | .sld _ _ _ _, θ₁, θ₂ => by
      simp only [PEv.esubst, Path.subst_subst, Ty.subst_subst, ESub.comp_paths]
theorem Co.esubst_esubst : ∀ (c : Co s₁) (θ₁ : ESub s₁ s₂) (θ₂ : ESub s₂ s₃),
    (c.esubst θ₁).esubst θ₂ = c.esubst (θ₁.comp θ₂)
  | .id, _, _ => rfl
  | .top, _, _ => rfl
  | .bot, _, _ => rfl
  | .seq c d, θ₁, θ₂ => by
      simp only [Co.esubst, Co.esubst_esubst c θ₁ θ₂, Co.esubst_esubst d θ₁ θ₂]
  | .p1, _, _ => rfl
  | .p2, _, _ => rfl
  | .pair c d, θ₁, θ₂ => by
      simp only [Co.esubst, Co.esubst_esubst c θ₁ θ₂, Co.esubst_esubst d θ₁ θ₂]
  | .fld _ c, θ₁, θ₂ => by simp only [Co.esubst, Co.esubst_esubst c θ₁ θ₂]
  | .typ _ c d, θ₁, θ₂ => by
      simp only [Co.esubst, Co.esubst_esubst c θ₁ θ₂, Co.esubst_esubst d θ₁ θ₂]
  | .all c d, θ₁, θ₂ => by
      simp only [Co.esubst, Co.esubst_esubst c θ₁ θ₂, Co.esubst_esubst d θ₁.lift θ₂.lift,
        ESub.comp_lift]
  | .dn R _, θ₁, θ₂ => by simp only [Co.esubst, PEv.esubst_esubst R θ₁ θ₂]
  | .up R _, θ₁, θ₂ => by simp only [Co.esubst, PEv.esubst_esubst R θ₁ θ₂]
  | .rp P Q _, θ₁, θ₂ => by
      simp only [Co.esubst, PEv.esubst_esubst P θ₁ θ₂, PEv.esubst_esubst Q θ₁ θ₂,
        Ty.subst_subst, ESub.comp_paths, PathSubst.comp_lift]
  | .rq P Q _, θ₁, θ₂ => by
      simp only [Co.esubst, PEv.esubst_esubst P θ₁ θ₂, PEv.esubst_esubst Q θ₁ θ₂,
        Ty.subst_subst, ESub.comp_paths, PathSubst.comp_lift]
  | .mu c, θ₁, θ₂ => by
      simp only [Co.esubst, Co.esubst_esubst c θ₁.lift θ₂.lift, ESub.comp_lift]
  | .dnS _ _ _, θ₁, θ₂ => by
      simp only [Co.esubst, Path.subst_subst, Ty.subst_subst, ESub.comp_paths]
end

mutual
theorem PEv.esubst_id : ∀ (P : PEv s), P.esubst ESub.id = P
  | .var _ => rfl
  | .sel P _ => by simp only [PEv.esubst, PEv.esubst_id P]
  | .fldI _ _ Q => by simp only [PEv.esubst, PEv.esubst_id Q, ESub.id_paths, Path.subst_id]
  | .sngl P Q => by simp only [PEv.esubst, PEv.esubst_id P, PEv.esubst_id Q]
  | .selS P _ Q => by simp only [PEv.esubst, PEv.esubst_id P, PEv.esubst_id Q]
  | .fold _ P => by
      simp only [PEv.esubst, PEv.esubst_id P, ESub.id_paths, PathSubst.lift_id, Ty.subst_id]
  | .unfold P => by simp only [PEv.esubst, PEv.esubst_id P]
  | .both P Q => by simp only [PEv.esubst, PEv.esubst_id P, PEv.esubst_id Q]
  | .cast P c => by simp only [PEv.esubst, PEv.esubst_id P, Co.esubst_id c]
  | .sld _ _ _ _ => by simp only [PEv.esubst, ESub.id_paths, Path.subst_id, Ty.subst_id]
theorem Co.esubst_id : ∀ (c : Co s), c.esubst ESub.id = c
  | .id => rfl
  | .top => rfl
  | .bot => rfl
  | .seq c d => by simp only [Co.esubst, Co.esubst_id c, Co.esubst_id d]
  | .p1 => rfl
  | .p2 => rfl
  | .pair c d => by simp only [Co.esubst, Co.esubst_id c, Co.esubst_id d]
  | .fld _ c => by simp only [Co.esubst, Co.esubst_id c]
  | .typ _ c d => by simp only [Co.esubst, Co.esubst_id c, Co.esubst_id d]
  | .all c d => by simp only [Co.esubst, ESub.lift_id, Co.esubst_id c, Co.esubst_id d]
  | .dn R _ => by simp only [Co.esubst, PEv.esubst_id R]
  | .up R _ => by simp only [Co.esubst, PEv.esubst_id R]
  | .rp P Q _ => by
      simp only [Co.esubst, PEv.esubst_id P, PEv.esubst_id Q, ESub.id_paths, PathSubst.lift_id,
        Ty.subst_id]
  | .rq P Q _ => by
      simp only [Co.esubst, PEv.esubst_id P, PEv.esubst_id Q, ESub.id_paths, PathSubst.lift_id,
        Ty.subst_id]
  | .mu c => by simp only [Co.esubst, ESub.lift_id, Co.esubst_id c]
  | .dnS _ _ _ => by simp only [Co.esubst, ESub.id_paths, Path.subst_id, Ty.subst_id]
end

/-! ## Instantiating the newest variable -/

/-- Weakening, then instantiating the new variable, is the identity substitution. -/
theorem ESub.succ_ecomp_one (Q : PEv s) : (Rename.succ (k := .var)).ecomp (ESub.one Q) = ESub.id :=
  ESub.ext (fun _ => rfl)

/-- A retraction lifts: if `θ` undoes `ρ`, then `θ↑` undoes `ρ↑`. -/
theorem ESub.ecomp_lift_id {ρ : Rename s₂ s₁} {θ : ESub s₁ s₂} (h : ρ.ecomp θ = ESub.id) :
    (ρ.lift (k := .var)).ecomp θ.lift = ESub.id := by
  rw [← ESub.ecomp_lift, h, ESub.lift_id]

theorem PEv.weaken_inst (P Q : PEv s) : P.weaken.esubst (ESub.one Q) = P := by
  rw [PEv.weaken, PEv.rename_esubst, ESub.succ_ecomp_one, PEv.esubst_id]

/-- The composition law of nested opening, on substitutions:
`[w := P] ; θ = θ↑ ; [w := P θ]`. -/
theorem ESub.one_comp (P : PEv s₁) (θ : ESub s₁ s₂) :
    (ESub.one P).comp θ = θ.lift.comp (ESub.one (P.esubst θ)) := by
  apply ESub.ext
  intro y
  cases y with
  | here => rfl
  | there y => exact (PEv.weaken_inst (θ.var y) (P.esubst θ)).symm

end CoPDotAnn

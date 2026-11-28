import TermWeaken.Trees
import SrcSubst.Subst
import CoPDotEval.Measure

/-!
# Substitution of paths in justification mode and in interface trees (GDOT-31, new)

The tree premise of `ty_let_tree` and `ty_new_pub`, and the justification-mode derivations in it,
along a path substitution.  No rule is added.

**What is different from a renaming.**  The image of a variable is a path.  Justification mode
reads one variable, the allocation root, by `JPath.root`; a typing of an image in the ordinary
judgment would not be a derivation of that mode.  So the condition says that **the root goes to
a variable**, the new root, declared at the substituted declaration.  For the other variables
only the **root of the image** matters, and only its level.

```text
LvSub n n' σ G₁ G₂
  root   level y = n  ⟹  σ y is the variable y' := (σ y).root,  level y' = n',
                          G₂.lookup y' = (G₁.lookup y)[σ]
  old    level y < n  ⟹  level (σ y).root < n'
```

It is proved in two cases.

* `LvSub.outer`: **for every substitution `σ` of the outer scope**, the lifted substitution
  under a root self satisfies it from the length of the old scope to the length of the new one,
  between the contexts extended by the self at a body and at the substituted body.  The self is
  its own image.  The image of an outer variable is a weakened path of the new outer scope: its
  root is below the new length.  No hypothesis on `σ`: the images may be any paths.
* `LvSub.lift`: it is kept under a further self, when the boundary is below the top of the
  source scope.  The step from a node of a tree to its children: one boundary on each side.

**The mode.**  `sb_jpath`, `sb_jsub`: with `LvSub` and the claim condition `ClSub` of GDOT-29.
`JPath.root`: at the new root.  `JPath.claim`, `JSub.sel1`: the strict premise at the root of
the substituted path, which is the root of the image of the root (`Path.root_subst`, accepted).
`JSub.inj`: the claim condition alone.  The mode has no rule that reads another variable, so no
typing of the images is used.

**Claims of a tree under a lifted substitution.**  The substituted tree is the existing
`STree.subst`.

* `fieldPath_subst`: a lifted substitution sends the path of a key, which is rooted at the self,
  to the path of the same key.
* `root_subst_lift_there`: **the separation**: a path rooted at an older variable goes to a path
  rooted at an older variable, whatever the image is and even if two images are the same path.
  `root_here_of_subst_lift`: so only a path rooted at the self goes to a path rooted at the
  self.  `subst_lift_inj_here`: and on those paths the lifted substitution is injective.
* `claims_subst`: the first declaration at the key of the substituted path, in the substituted
  list, is the substituted first declaration at the key of the path.
* `clSub_cons_tree`: the claim condition between `Δ₁.cons (claims M.flat)` and
  `Δ₂.cons (claims (M.subst σ).flat)` under the lifted substitution.  At an older path it is the
  accepted `ClSub.lift`.
* `get_subst`, `get_decls_subst`, `nodup_node_subst`: the definitions that the declarations
  name, and the distinct keys.

**Trees.**  `sb_tree`, `sb_kids`: `TreeTy` and `KidsTy` along a substitution, from the boundary
`n` to the boundary `n'`, the same two numbers at every node.  The bounds of a node are
transported by `sb_jsub` and collected by the accepted `mapMem`.

**Scope.**  Justification mode and tree checking.  At the tree rules of the source judgment the
level condition is `LvSub.outer`, for every substitution.
-/

namespace TermSubst

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Repl)
open SealSource
open SrcWeaken (cons_at_new cons_at_old)
open SrcSubst (weaken_subst unweaken_subst_lift ClSub)
open PublicClaim (level_lt)
open TermWeaken (jsub_cast flat_subst fkey_map_subst fieldPath_root declEq mapMem)

/-! ## Levels and the root -/

/-- **Levels along a substitution, with the root.**  The variable at the boundary goes to a
variable, at the new boundary, declared at the substituted declaration.  A variable below the
boundary goes to a path whose root is below the new boundary. -/
structure LvSub {s t : Sig} (n n' : Nat) (σ : PathSubst s t) (G₁ : Ctx s) (G₂ : Ctx t) :
    Prop where
  root : ∀ y : BVar s .var, level y = n →
    σ.var y = .var (σ.var y).root ∧ level (σ.var y).root = n' ∧
      G₂.lookup (σ.var y).root = (G₁.lookup y).subst σ
  old : ∀ y : BVar s .var, level y < n → level (σ.var y).root < n'

/-- **Every substitution of the outer scope, lifted under the root self, keeps the root and the
levels**, from the length of the old scope to the length of the new one. -/
theorem LvSub.outer {s t : Sig} (σ : PathSubst s t) (G₁ : Ctx s) (G₂ : Ctx t) (T : Ty (s,x)) :
    LvSub s.length t.length σ.lift (G₁.consSelf T) (G₂.consSelf (T.subst σ.lift)) where
  root := by
    intro y hy
    cases y with
    | here => exact ⟨rfl, rfl, rfl⟩
    | there u => exact absurd hy (Nat.ne_of_lt (level_lt u))
  old := by
    intro y hy
    cases y with
    | here => exact absurd hy (Nat.lt_irrefl _)
    | there u =>
        show level ((σ.var u).rename Rename.succ).root < t.length
        rw [Path.root_rename]
        exact level_lt (σ.var u).root

/-- **Under a further self**, when the boundary is below the top of the source scope: the same
two boundaries, and the root is still a variable at its substituted declaration. -/
theorem LvSub.lift {s t : Sig} {n n' : Nat} {σ : PathSubst s t} {G₁ : Ctx s} {G₂ : Ctx t}
    (h : LvSub n n' σ G₁ G₂) (hn : n < s.length) (W : Ty (s,x)) :
    LvSub n n' σ.lift (G₁.consSelf W) (G₂.consSelf (W.subst σ.lift)) where
  root := by
    intro y hy
    cases y with
    | here => exact absurd hy (Nat.ne_of_gt hn)
    | there u =>
        obtain ⟨e, hl, hk⟩ := h.root u hy
        have e' : σ.lift.var (.there u) = .var (.there (σ.var u).root) := by
          show (σ.var u).rename Rename.succ = _
          conv => lhs; rw [e]
          rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [e']
          rfl
        · rw [e']
          exact hl
        · rw [e']
          show (G₂.lookup (σ.var u).root).weaken = ((G₁.lookup u).weaken).subst σ.lift
          rw [hk, weaken_subst]
  old := by
    intro y hy
    cases y with
    | here => exact absurd hy (Nat.lt_asymm hn)
    | there u =>
        show level ((σ.var u).rename Rename.succ).root < n'
        rw [Path.root_rename]
        exact h.old u hy

/-- The root of a substituted path, below the new boundary. -/
theorem LvSub.old_root {s t : Sig} {n n' : Nat} {σ : PathSubst s t} {G₁ : Ctx s} {G₂ : Ctx t}
    (h : LvSub n n' σ G₁ G₂) {l : Path s} (hl : level l.root < n) :
    level (l.subst σ).root < n' := by
  rw [CoPDotEval.Path.root_subst]
  exact h.old _ hl

/-! ## Justification mode -/

/-- A derivation in justification mode for an equal path and an equal type. -/
def jpath_cast {t : Sig} {n : Nat} {G : Ctx t} {Δ : SCl t} {p q : Path t} {T U : Ty t}
    (e₁ : p = q) (e₂ : T = U) (h : JPath n G Δ p T) : JPath n G Δ q U := e₁ ▸ e₂ ▸ h

mutual
/-- **Path typing in justification mode along a substitution.**  The root is read at the new
root; a claim is fetched at a substituted path whose root is below the new boundary. -/
def sb_jpath {n n' : Nat} : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {p : Path s} → {U : Ty s} →
    JPath n G₁ Δ₁ p U → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} →
    LvSub n n' σ G₁ G₂ → ClSub σ Δ₁ Δ₂ → JPath n' G₂ Δ₂ (p.subst σ) (U.subst σ)
  | _, _, _, _, _, .root hl h, _, σ, _, _, hL, _ =>
      jpath_cast (hL.root _ hl).1.symm
        ((hL.root _ hl).2.2.trans (congrArg (fun T => T.subst σ) h))
        (.root (hL.root _ hl).2.1 rfl)
  | _, _, _, _, _, .claim h hl, _, _, _, _, hL, hΔ => .claim (hΔ _ _ _ _ h) (hL.old_root hl)
  | _, _, _, _, _, .new_elim d, _, σ, _, _, hL, hΔ => .new_elim (sb_jpath d σ hL hΔ)
  | _, _, _, _, _, .rcd_intro d, _, σ, _, _, hL, hΔ => .rcd_intro (sb_jpath d σ hL hΔ)
  | _, _, _, _, _, .sngl d₁ d₂, _, σ, _, _, hL, hΔ =>
      .sngl (sb_jpath d₁ σ hL hΔ) (sb_jpath d₂ σ hL hΔ)
  | _, _, _, _, _, .path_elim d₁ d₂, _, σ, _, _, hL, hΔ =>
      .path_elim (sb_jpath d₁ σ hL hΔ) (sb_jpath d₂ σ hL hΔ)
  | _, _, _, _, _, .rec_intro (p := p) (T := T) d, _, σ, _, _, hL, hΔ =>
      .rec_intro (jpath_cast rfl (Ty.substPath_subst T p σ) (sb_jpath d σ hL hΔ))
  | _, _, _, _, _, .rec_elim (p := p) (T := T) d, _, σ, _, _, hL, hΔ =>
      jpath_cast rfl (Ty.substPath_subst T p σ).symm
        (.rec_elim (T := T.subst σ.lift) (sb_jpath d σ hL hΔ))
  | _, _, _, _, _, .and_intro d₁ d₂, _, σ, _, _, hL, hΔ =>
      .and_intro (sb_jpath d₁ σ hL hΔ) (sb_jpath d₂ σ hL hΔ)
  | _, _, _, _, _, .sub d₁ d₂, _, σ, _, _, hL, hΔ =>
      .sub (sb_jpath d₁ σ hL hΔ) (sb_jsub d₂ σ hL hΔ)
/-- **Subtyping in justification mode along a substitution.**  An upper bound is projected at a
substituted path whose root is below the new boundary; the injection of a claimed lower bound
has no condition on levels, before or after. -/
def sb_jsub {n n' : Nat} : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {S U : Ty s} →
    JSub n G₁ Δ₁ S U → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} →
    LvSub n n' σ G₁ G₂ → ClSub σ Δ₁ Δ₂ → JSub n' G₂ Δ₂ (S.subst σ) (U.subst σ)
  | _, _, _, _, _, .top, _, _, _, _, _, _ => .top
  | _, _, _, _, _, .bot, _, _, _, _, _, _ => .bot
  | _, _, _, _, _, .refl, _, _, _, _, _, _ => .refl
  | _, _, _, _, _, .trans d₁ d₂, _, σ, _, _, hL, hΔ =>
      .trans (sb_jsub d₁ σ hL hΔ) (sb_jsub d₂ σ hL hΔ)
  | _, _, _, _, _, .and11, _, _, _, _, _, _ => .and11
  | _, _, _, _, _, .and12, _, _, _, _, _, _ => .and12
  | _, _, _, _, _, .and2 d₁ d₂, _, σ, _, _, hL, hΔ =>
      .and2 (sb_jsub d₁ σ hL hΔ) (sb_jsub d₂ σ hL hΔ)
  | _, _, _, _, _, .fld d, _, σ, _, _, hL, hΔ => .fld (sb_jsub d σ hL hΔ)
  | _, _, _, _, _, .typ d₁ d₂, _, σ, _, _, hL, hΔ =>
      .typ (sb_jsub d₁ σ hL hΔ) (sb_jsub d₂ σ hL hΔ)
  | _, _, _, _, _, .sngl_pq dp dq r, _, σ, _, _, hL, hΔ =>
      .sngl_pq (sb_jpath dp σ hL hΔ) (sb_jpath dq σ hL hΔ) (r.subst σ)
  | _, _, _, _, _, .sngl_qp dp dq r, _, σ, _, _, hL, hΔ =>
      .sngl_qp (sb_jpath dp σ hL hΔ) (sb_jpath dq σ hL hΔ) (r.subst σ)
  | _, _, _, _, _, .sel2 d, _, σ, _, _, hL, hΔ => .sel2 (sb_jpath d σ hL hΔ)
  | _, _, _, _, _, .sel1 d hl, _, σ, _, _, hL, hΔ =>
      .sel1 (sb_jpath d σ hL hΔ) (hL.old_root hl)
  | _, _, _, _, _, .inj h, _, _, _, _, _, hΔ => .inj (hΔ _ _ _ _ h)
end

/-! ## Claims of a flattened list under a lifted substitution -/

/-- A substituted path followed by fields. -/
theorem fieldPath_subst {s t : Sig} (σ : PathSubst s t) : ∀ (fs : List Label) (p : Path s),
    (fieldPath p fs).subst σ = fieldPath (p.subst σ) fs
  | [], _ => rfl
  | b :: fs, p => fieldPath_subst σ fs (p.sel b)

/-- **The separation.**  A path rooted at an older variable goes, under a lifted substitution,
to a path rooted at an older variable: the root of the weakened image. -/
theorem root_subst_lift_there {s t : Sig} (σ : PathSubst s t) (l : Path (s,x))
    (u : BVar s .var) (h : l.root = .there u) :
    (l.subst σ.lift).root = .there (σ.var u).root := by
  rw [CoPDotEval.Path.root_subst, h]
  show ((σ.var u).rename Rename.succ).root = _
  rw [Path.root_rename]
  rfl

/-- **Only a path rooted at the self goes to a path rooted at the self.** -/
theorem root_here_of_subst_lift {s t : Sig} (σ : PathSubst s t) (l : Path (s,x))
    (h : (l.subst σ.lift).root = .here) : l.root = .here := by
  cases hr : l.root with
  | here => rfl
  | there u =>
      rw [root_subst_lift_there σ l u hr] at h
      cases h

/-- **On the paths rooted at the self a lifted substitution is injective.** -/
theorem subst_lift_inj_here {s t : Sig} (σ : PathSubst s t) : ∀ (l₁ l₂ : Path (s,x)),
    l₁.root = .here → l₂.root = .here → l₁.subst σ.lift = l₂.subst σ.lift → l₁ = l₂
  | .var .here, .var .here, _, _, _ => rfl
  | .var .here, .var (.there _), _, h₂, _ => nomatch h₂
  | .var .here, .sel _ _, _, _, h => nomatch h
  | .var (.there _), _, h₁, _, _ => nomatch h₁
  | .sel _ _, .var .here, _, _, h => nomatch h
  | .sel _ _, .var (.there _), _, h₂, _ => nomatch h₂
  | .sel l₁ a, .sel l₂ b, h₁, h₂, h => by
      have h' : (l₁.subst σ.lift).sel a = (l₂.subst σ.lift).sel b := h
      injection h' with e₁ e₂
      rw [subst_lift_inj_here σ l₁ l₂ h₁ h₂ e₁, e₂]

/-- **The claims of a flattened list under a lifted substitution**: the first declaration at the
key of the substituted path, in the substituted list, is the substituted first declaration at
the key of the path. -/
theorem claims_subst {s t : Sig} (σ : PathSubst s t) :
    ∀ (L : List (List Label × SDecl (s,x))) (l : Path (s,x)) (A : Label) (Lo Up : Ty (s,x)),
      claims L l A = some (Lo, Up) →
      claims (L.map (fun f => (f.1, f.2.subst σ.lift))) (l.subst σ.lift) A
        = some (Lo.subst σ.lift, Up.subst σ.lift)
  | [], _, _, _, _, h => nomatch h
  | f :: L, l, A, Lo, Up, h => by
      have h' : (if fieldPath (.var .here) f.1 = l ∧ f.2.A = A then some (f.2.L, f.2.U)
          else claims L l A) = some (Lo, Up) := h
      show (if fieldPath (.var .here) f.1 = l.subst σ.lift ∧ f.2.A = A
          then some (f.2.L.subst σ.lift, f.2.U.subst σ.lift)
          else claims (L.map (fun f => (f.1, f.2.subst σ.lift))) (l.subst σ.lift) A)
        = some (Lo.subst σ.lift, Up.subst σ.lift)
      have hf : (fieldPath (Path.var (BVar.here (s := s) (k := .var))) f.1).subst σ.lift
          = fieldPath (.var .here) f.1 := fieldPath_subst σ.lift f.1 (.var .here)
      by_cases hk : fieldPath (.var .here) f.1 = l ∧ f.2.A = A
      · rw [if_pos hk] at h'
        have hk' : fieldPath (.var .here) f.1 = l.subst σ.lift ∧ f.2.A = A :=
          ⟨by rw [← hk.1, hf], hk.2⟩
        rw [if_pos hk']
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
        rfl
      · rw [if_neg hk] at h'
        have hk' : ¬ (fieldPath (.var .here) f.1 = l.subst σ.lift ∧ f.2.A = A) := by
          intro ⟨h₁, h₂⟩
          have hr : l.root = .here :=
            root_here_of_subst_lift σ l (by rw [← h₁]; exact fieldPath_root f.1 _)
          rw [← hf] at h₁
          exact hk ⟨subst_lift_inj_here σ _ l (fieldPath_root f.1 _) hr h₁, h₂⟩
        rw [if_neg hk']
        exact claims_subst σ L l A Lo Up h'

/-- **The claims of a tree, under the lifted substitution**: between the environment with the
claims of the tree and the one with the claims of the substituted tree. -/
theorem clSub_cons_tree {s t : Sig} {σ : PathSubst s t} {Δ₁ : SCl s} {Δ₂ : SCl t}
    (h : ClSub σ Δ₁ Δ₂) (M : STree s) :
    ClSub σ.lift (Δ₁.cons (claims M.flat)) (Δ₂.cons (claims (M.subst σ).flat)) := by
  intro p A L U hp
  cases hu : unweaken p with
  | none =>
      have e : (Δ₁.cons (claims M.flat)) p A = claims M.flat p A := cons_at_new Δ₁ _ A hu
      rw [e] at hp
      have hu' : unweaken (p.subst σ.lift) = none := by
        rw [unweaken_subst_lift, hu]
        rfl
      rw [cons_at_new Δ₂ _ A hu', flat_subst]
      exact claims_subst σ M.flat p A L U hp
  | some p₀ =>
      have e : (Δ₁.cons (claims M.flat)) p A = Δ₁.lift p A :=
        (cons_at_old Δ₁ _ A hu).trans (cons_at_old Δ₁ (fun _ _ => none) A hu).symm
      rw [e] at hp
      have hu' : unweaken (p.subst σ.lift) = some (p₀.subst σ) := by
        rw [unweaken_subst_lift, hu]
        rfl
      have e' : (Δ₂.cons (claims (M.subst σ).flat)) (p.subst σ.lift) A
          = Δ₂.lift (p.subst σ.lift) A :=
        (cons_at_old Δ₂ _ A hu').trans (cons_at_old Δ₂ (fun _ _ => none) A hu').symm
      rw [e']
      exact h.lift p A L U hp

/-! ## The parts of a node -/

/-- The definition at a label, in the substituted list. -/
theorem get_subst {s t : Sig} {ds : Defs s} {l : Label} {d : Def s} (h : ds.get l = some d)
    (σ : PathSubst s t) : (ds.subst σ).get l = some (d.subst σ) := by
  rw [CoPDotStore.Defs.get_subst, h]
  rfl

/-- **Each substituted declaration names the substituted definition.** -/
theorem get_decls_subst {s t : Sig} {I : List (SDecl s)} {ds : Defs s}
    (hget : ∀ e, e ∈ I → ds.get e.A = some (.typ e.A e.V)) (σ : PathSubst s t) :
    ∀ e', e' ∈ I.map (·.subst σ) → (ds.subst σ).get e'.A = some (.typ e'.A e'.V) := by
  intro e' he'
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
  exact get_subst (hget e he) σ

/-- **The keys of the substituted node are distinct.** -/
theorem nodup_node_subst {s t : Sig} {I : List (SDecl (s,x))} {kids : STrees (s,x)}
    (h : ((STree.flat (.node I kids)).map fkey).Nodup) (σ : PathSubst s t) :
    ((STree.flat (.node (I.map (·.subst σ.lift)) (STrees.subst σ.lift kids))).map fkey).Nodup := by
  have e : STree.node (I.map (·.subst σ.lift)) (STrees.subst σ.lift kids)
      = (STree.node I kids).subst σ := rfl
  rw [e, flat_subst, fkey_map_subst]
  exact h

/-! ## Tree checking -/

mutual
/-- **`TreeTy` along a substitution**, from the boundary `n` to the boundary `n'`.  The level
condition is for the lifted substitution, between the contexts under the self of this node. -/
def sb_tree {n n' : Nat} : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {T : Ty (s,x)} →
    {ds : Defs (s,x)} → {M : STree s} → TreeTy n G₁ Δ₁ T ds M → {t : Sig} →
    (σ : PathSubst s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} → ClSub σ Δ₁ Δ₂ →
    LvSub n n' σ.lift (G₁.consSelf T) (G₂.consSelf (T.subst σ.lift)) → n ≤ s.length →
    TreeTy n' G₂ Δ₂ (T.subst σ.lift) (ds.subst σ.lift) (M.subst σ)
  | _, _, _, _, _, _, .node (I := I) (kids := kids) hget hnd hlo hhi hk, _, σ, _, _, hΔ, hL,
      hn =>
      .node (get_decls_subst hget σ.lift) (nodup_node_subst hnd σ)
        (mapMem (fun e => e.subst σ.lift)
          (P := fun e => JSub n _ _ e.L e.V) (Q := fun e' => JSub n' _ _ e'.L e'.V)
          (fun _ d => sb_jsub d σ.lift hL (clSub_cons_tree hΔ (.node I kids))) I hlo)
        (mapMem (fun e => e.subst σ.lift)
          (P := fun e => JSub n _ _ e.V e.U) (Q := fun e' => JSub n' _ _ e'.V e'.U)
          (fun _ d => sb_jsub d σ.lift hL (clSub_cons_tree hΔ (.node I kids))) I hhi)
        (sb_kids hk σ.lift (clSub_cons_tree hΔ (.node I kids)) hL (Nat.lt_succ_of_le hn))
/-- **`KidsTy` along a substitution**: each child at the field of the substituted literal, at
the same two boundaries.  The level condition is extended under the self of each child. -/
def sb_kids {n n' : Nat} : {t₁ : Sig} → {G₁ : Ctx t₁} → {Δ₁ : SCl t₁} → {ds : Defs t₁} →
    {ks : STrees t₁} → KidsTy n G₁ Δ₁ ds ks → {t₂ : Sig} → (σ : PathSubst t₁ t₂) →
    {G₂ : Ctx t₂} → {Δ₂ : SCl t₂} → ClSub σ Δ₁ Δ₂ → LvSub n n' σ G₁ G₂ → n < t₁.length →
    KidsTy n' G₂ Δ₂ (ds.subst σ) (STrees.subst σ ks)
  | _, _, _, _, _, .nil, _, _, _, _, _, _, _ => .nil
  | _, _, _, _, _, .cons (T' := T') hks hget htree, _, σ, _, _, hΔ, hL, hn =>
      .cons (sb_kids hks σ hΔ hL hn) (get_subst hget σ)
        (sb_tree htree σ hΔ (hL.lift hn T') (Nat.le_of_lt hn))
end

end TermSubst

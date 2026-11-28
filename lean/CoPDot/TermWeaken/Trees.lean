import SrcWeaken.Rename
import CoPDotStore.Binding
import PublicClaim.Model

/-!
# Renaming of justification mode and of interface trees (GDOT-30, new)

The tree rules of the source judgment, `ty_let_tree` and `ty_new_pub`, have a premise
`TreeTy n G Δ T ds M`: the interface tree `M` fits the literal, with the two bounds of every
declaration derived in justification mode `JPath n`, `JSub n` at the level `n` of the allocation
root.  This module transports those judgments along a renaming.  No rule is added.

**The level condition.**  Justification mode distinguishes variables by their level: the root is
read where the level **equals** `n` (`JPath.root`); a claim is fetched and an upper bound is
projected at a path whose root is **strictly below** `n` (`JPath.claim`, `JSub.sel1`);
`JSub.inj` has no condition on levels.  `LvRen n n' ρ` says that `ρ` keeps both:

```text
level y = n  ⟹  level (ρ y) = n'          level y < n  ⟹  level (ρ y) < n'
```

It is proved in three cases.

* `LvRen.outer`: **for every renaming `ρ` of the outer scope**, the lifted renaming `ρ.lift`
  satisfies it from the length of the old scope to the length of the new one.  The root self is
  the newest variable on both sides; every other variable is of the outer scope, and its image
  is of the new outer scope.  No hypothesis on `ρ`.
* `LvRen.lift`: it is kept under a further self, when the boundary is below the top of the
  scope.  This is the step from a node of a tree to its children: **the boundary stays the one
  of the root**.
* `LvRen.succ`: a binder inserted above every variable keeps every level: the boundary is
  unchanged.

**The mode.**  `rn_jpath`, `rn_jsub`: justification mode along a renaming with the context and
claim conditions of GDOT-28 and the level condition.  The mode has no rule for function or
recursive types, so the renaming is not lifted inside a derivation.

**Trees.**  The renamed tree is the existing `STree.subst` at `PathSubst.ofRename ρ`.

* `flat_subst`, `flatWith_subst`: flattening commutes with a substitution of the outer scope,
  for every path substitution.  From the vendored `Ty.substPath_subst` (`instDecl_subst`).
* `claims_rename`: **the claims of a flattened list under a lifted renaming**.  The list is
  searched for the first declaration at a key.  A lifted renaming sends the path of a key,
  which is rooted at the self, to the path of the same key (`fieldPath_rename`), and sends no
  other path there (`rename_lift_inj_here`): so the first match of the renamed path in the
  renamed list is the first match of the path in the list.  No hypothesis on the renaming.
* `clRen_cons_tree`: the claim condition between `Δ₁.cons (claims M.flat)` and
  `Δ₂.cons (claims M'.flat)` under the lifted renaming, `M'` the renamed tree.  At an older
  path it is the accepted `ClRen.lift`.
* `get_rename`, `get_decls`: the definition that a declaration names, in the renamed list.
  `nodup_node`: the keys of the flattened node, fields and label, are unchanged, so they stay
  distinct.
* `declEq`, `mapMem`: the two bounds of a node are given for every declaration **that is a
  member of a list**; the bounds of the renamed node are built by a search of the list with the
  decidable equality of declarations.
* `rn_tree`, `rn_kids`: **`TreeTy` and `KidsTy` along a renaming**, from the level `n` to the
  level `n'`, with `LvRen n n' ρ.lift` at the root and at every node below it.

**Scope.**  Justification mode and tree checking.  The statement for trees is for every renaming
that satisfies the context and claim conditions; at the tree rules the level condition holds for
every renaming, by `LvRen.outer`.
-/

namespace TermWeaken

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Repl)
open SealSource
open SrcWeaken
open PublicClaim (level_lt)

/-! ## Levels -/

/-- **Levels along a renaming**: the variable at the boundary goes to the variable at the new
boundary; a variable below the boundary goes below the new one. -/
structure LvRen {s t : Sig} (n n' : Nat) (ρ : Rename s t) : Prop where
  root : ∀ y : BVar s .var, level y = n → level (ρ.var y) = n'
  old : ∀ y : BVar s .var, level y < n → level (ρ.var y) < n'

/-- **Every renaming of the outer scope, lifted under the root self, keeps the levels**, from
the length of the old scope to the length of the new one. -/
theorem LvRen.outer {s t : Sig} (ρ : Rename s t) :
    LvRen s.length t.length (ρ.lift (k := .var)) where
  root := by
    intro y hy
    cases y with
    | here => rfl
    | there u => exact absurd hy (Nat.ne_of_lt (level_lt u))
  old := by
    intro y hy
    cases y with
    | here => exact absurd hy (Nat.lt_irrefl _)
    | there u => exact level_lt (ρ.var u)

/-- **Under a further self the boundary is the same**, when it is below the top of the scope. -/
theorem LvRen.lift {s t : Sig} {n n' : Nat} {ρ : Rename s t} (h : LvRen n n' ρ)
    (hn : n < s.length) : LvRen n n' (ρ.lift (k := .var)) where
  root := by
    intro y hy
    cases y with
    | here => exact absurd hy (Nat.ne_of_gt hn)
    | there u => exact h.root u hy
  old := by
    intro y hy
    cases y with
    | here => exact absurd hy (Nat.lt_asymm hn)
    | there u => exact h.old u hy

/-- **A binder inserted above every variable keeps every level.** -/
theorem LvRen.succ {s : Sig} (n : Nat) : LvRen n n (Rename.succ (s := s) (k := .var)) where
  root := fun _ hy => hy
  old := fun _ hy => hy

/-- The root of a renamed path, below the new boundary. -/
theorem LvRen.old_root {s t : Sig} {n n' : Nat} {ρ : Rename s t} (h : LvRen n n' ρ) {l : Path s}
    (hl : level l.root < n) : level (l.rename ρ).root < n' := by
  rw [Path.root_rename]
  exact h.old _ hl

/-! ## Justification mode -/

/-- A derivation in justification mode at an equal type. -/
def jretype {t : Sig} {n : Nat} {G : Ctx t} {Δ : SCl t} {p : Path t} {T U : Ty t} (e : T = U)
    (h : JPath n G Δ p T) : JPath n G Δ p U := e ▸ h

/-- A subtyping derivation in justification mode at equal types. -/
def jsub_cast {t : Sig} {n : Nat} {G : Ctx t} {Δ : SCl t} {S S' U U' : Ty t} (e₁ : S = S')
    (e₂ : U = U') (h : JSub n G Δ S U) : JSub n G Δ S' U' := e₁ ▸ e₂ ▸ h

mutual
/-- **Path typing in justification mode along a renaming.**  The root is read at the new
boundary; a claim is fetched at a renamed path whose root is below it. -/
def rn_jpath {n n' : Nat} : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {p : Path s} → {U : Ty s} →
    JPath n G₁ Δ₁ p U → {t : Sig} → (ρ : Rename s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} →
    CtxRen ρ G₁ G₂ → ClRen ρ Δ₁ Δ₂ → LvRen n n' ρ → JPath n' G₂ Δ₂ (p.rename ρ) (U.rename ρ)
  | _, _, _, _, _, .root hl h, _, ρ, _, _, hG, _, hL =>
      .root (hL.root _ hl) ((hG _).trans (congrArg (fun T => T.rename ρ) h))
  | _, _, _, _, _, .claim h hl, _, _, _, _, _, hΔ, hL => .claim (hΔ _ _ _ _ h) (hL.old_root hl)
  | _, _, _, _, _, .new_elim d, _, ρ, _, _, hG, hΔ, hL => .new_elim (rn_jpath d ρ hG hΔ hL)
  | _, _, _, _, _, .rcd_intro d, _, ρ, _, _, hG, hΔ, hL => .rcd_intro (rn_jpath d ρ hG hΔ hL)
  | _, _, _, _, _, .sngl d₁ d₂, _, ρ, _, _, hG, hΔ, hL =>
      .sngl (rn_jpath d₁ ρ hG hΔ hL) (rn_jpath d₂ ρ hG hΔ hL)
  | _, _, _, _, _, .path_elim d₁ d₂, _, ρ, _, _, hG, hΔ, hL =>
      .path_elim (rn_jpath d₁ ρ hG hΔ hL) (rn_jpath d₂ ρ hG hΔ hL)
  | _, _, _, _, _, .rec_intro (p := p) (T := T) d, _, ρ, _, _, hG, hΔ, hL =>
      .rec_intro (jretype (open_rename T p ρ) (rn_jpath d ρ hG hΔ hL))
  | _, _, _, _, _, .rec_elim (p := p) (T := T) d, _, ρ, _, _, hG, hΔ, hL =>
      jretype (open_rename T p ρ).symm (.rec_elim (T := T.rename ρ.lift) (rn_jpath d ρ hG hΔ hL))
  | _, _, _, _, _, .and_intro d₁ d₂, _, ρ, _, _, hG, hΔ, hL =>
      .and_intro (rn_jpath d₁ ρ hG hΔ hL) (rn_jpath d₂ ρ hG hΔ hL)
  | _, _, _, _, _, .sub d₁ d₂, _, ρ, _, _, hG, hΔ, hL =>
      .sub (rn_jpath d₁ ρ hG hΔ hL) (rn_jsub d₂ ρ hG hΔ hL)
/-- **Subtyping in justification mode along a renaming.**  An upper bound is projected at a
renamed path whose root is below the new boundary; the injection of a claimed lower bound has no
condition on levels, before or after. -/
def rn_jsub {n n' : Nat} : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {S U : Ty s} →
    JSub n G₁ Δ₁ S U → {t : Sig} → (ρ : Rename s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} →
    CtxRen ρ G₁ G₂ → ClRen ρ Δ₁ Δ₂ → LvRen n n' ρ → JSub n' G₂ Δ₂ (S.rename ρ) (U.rename ρ)
  | _, _, _, _, _, .top, _, _, _, _, _, _, _ => .top
  | _, _, _, _, _, .bot, _, _, _, _, _, _, _ => .bot
  | _, _, _, _, _, .refl, _, _, _, _, _, _, _ => .refl
  | _, _, _, _, _, .trans d₁ d₂, _, ρ, _, _, hG, hΔ, hL =>
      .trans (rn_jsub d₁ ρ hG hΔ hL) (rn_jsub d₂ ρ hG hΔ hL)
  | _, _, _, _, _, .and11, _, _, _, _, _, _, _ => .and11
  | _, _, _, _, _, .and12, _, _, _, _, _, _, _ => .and12
  | _, _, _, _, _, .and2 d₁ d₂, _, ρ, _, _, hG, hΔ, hL =>
      .and2 (rn_jsub d₁ ρ hG hΔ hL) (rn_jsub d₂ ρ hG hΔ hL)
  | _, _, _, _, _, .fld d, _, ρ, _, _, hG, hΔ, hL => .fld (rn_jsub d ρ hG hΔ hL)
  | _, _, _, _, _, .typ d₁ d₂, _, ρ, _, _, hG, hΔ, hL =>
      .typ (rn_jsub d₁ ρ hG hΔ hL) (rn_jsub d₂ ρ hG hΔ hL)
  | _, _, _, _, _, .sngl_pq dp dq r, _, ρ, _, _, hG, hΔ, hL =>
      .sngl_pq (rn_jpath dp ρ hG hΔ hL) (rn_jpath dq ρ hG hΔ hL) (repl_rename r ρ)
  | _, _, _, _, _, .sngl_qp dp dq r, _, ρ, _, _, hG, hΔ, hL =>
      .sngl_qp (rn_jpath dp ρ hG hΔ hL) (rn_jpath dq ρ hG hΔ hL) (repl_rename r ρ)
  | _, _, _, _, _, .sel2 d, _, ρ, _, _, hG, hΔ, hL => .sel2 (rn_jpath d ρ hG hΔ hL)
  | _, _, _, _, _, .sel1 d hl, _, ρ, _, _, hG, hΔ, hL =>
      .sel1 (rn_jpath d ρ hG hΔ hL) (hL.old_root hl)
  | _, _, _, _, _, .inj h, _, _, _, _, _, hΔ, _ => .inj (hΔ _ _ _ _ h)
end

/-! ## Flattening commutes with a substitution of the outer scope -/

/-- Instantiating a declaration at a path commutes with a substitution. -/
theorem instDecl_subst {s t : Sig} (e : SDecl (s,x)) (q : Path s) (σ : PathSubst s t) :
    (instDecl e q).subst σ = instDecl (e.subst σ.lift) (q.subst σ) := by
  show (⟨e.A, (e.V.substPath q).subst σ, (e.L.substPath q).subst σ,
      (e.U.substPath q).subst σ⟩ : SDecl t)
    = ⟨e.A, (e.V.subst σ.lift).substPath (q.subst σ), (e.L.subst σ.lift).substPath (q.subst σ),
      (e.U.subst σ.lift).substPath (q.subst σ)⟩
  rw [Ty.substPath_subst, Ty.substPath_subst, Ty.substPath_subst]

mutual
/-- **The flattened list of the substituted tree is the substituted flattened list.** -/
theorem flat_subst : ∀ {s₁ s₂ : Sig} (M : STree s₁) (σ : PathSubst s₁ s₂),
    (M.subst σ).flat = M.flat.map (fun f => (f.1, f.2.subst σ.lift))
  | s₁, _, .node I kids, σ => by
      show (I.map (·.subst σ.lift)).map (fun e => (([] : List Label), e))
          ++ STrees.flatWith (.var .here) (STrees.subst σ.lift kids)
        = (I.map (fun e => (([] : List Label), e)) ++ STrees.flatWith (.var .here) kids).map
          (fun f => (f.1, f.2.subst σ.lift))
      rw [List.map_append, List.map_map, List.map_map]
      have hk := flatWith_subst kids (.var .here) σ.lift
      have hp : (Path.var (BVar.here (s := s₁) (k := .var))).subst σ.lift = .var .here := rfl
      rw [hp] at hk
      rw [hk]
      rfl
theorem flatWith_subst : ∀ {t₁ t₂ : Sig} (ks : STrees t₁) (p : Path t₁) (σ : PathSubst t₁ t₂),
    STrees.flatWith (p.subst σ) (STrees.subst σ ks)
      = (STrees.flatWith p ks).map (fun f => (f.1, f.2.subst σ))
  | _, _, .nil, _, _ => rfl
  | _, _, .cons ks b M, p, σ => by
      show STrees.flatWith (p.subst σ) (STrees.subst σ ks)
          ++ (STree.flat (M.subst σ)).map
            (fun f => (b :: f.1, instDecl f.2 ((p.subst σ).sel b)))
        = (STrees.flatWith p ks
          ++ (STree.flat M).map (fun f => (b :: f.1, instDecl f.2 (p.sel b)))).map
            (fun f => (f.1, f.2.subst σ))
      rw [List.map_append, flatWith_subst ks p σ, flat_subst M σ, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro f _
      show (b :: f.1, instDecl (f.2.subst σ.lift) ((p.subst σ).sel b))
        = (b :: f.1, (instDecl f.2 (p.sel b)).subst σ)
      rw [instDecl_subst]
      rfl
end

/-- The keys of a flattened list, fields and label, are unchanged by a substitution. -/
theorem fkey_map_subst {s t : Sig} (L : List (List Label × SDecl s)) (σ : PathSubst s t) :
    (L.map (fun f => (f.1, f.2.subst σ))).map fkey = L.map fkey := by
  rw [List.map_map]
  apply List.map_congr_left
  intro f _
  rfl

/-! ## Claims of a flattened list under a lifted renaming -/

/-- The root of a path followed by fields. -/
theorem fieldPath_root {s : Sig} : ∀ (fs : List Label) (p : Path s),
    (fieldPath p fs).root = p.root
  | [], _ => rfl
  | b :: fs, p => fieldPath_root fs (p.sel b)

/-- A renamed path followed by fields. -/
theorem fieldPath_rename {s t : Sig} (ρ : Rename s t) : ∀ (fs : List Label) (p : Path s),
    (fieldPath p fs).rename ρ = fieldPath (p.rename ρ) fs
  | [], _ => rfl
  | b :: fs, p => fieldPath_rename ρ fs (p.sel b)

/-- **A lifted renaming is injective at a path rooted at the new variable**: no other path has
the same image.  No hypothesis on the renaming. -/
theorem rename_lift_inj_here {s t : Sig} (ρ : Rename s t) : ∀ (l₁ l₂ : Path (s,x)),
    l₁.root = .here → l₁.rename ρ.lift = l₂.rename ρ.lift → l₁ = l₂
  | .var .here, .var .here, _, _ => rfl
  | .var .here, .var (.there _), _, h => nomatch h
  | .var .here, .sel _ _, _, h => nomatch h
  | .var (.there _), _, hr, _ => nomatch hr
  | .sel _ _, .var _, _, h => nomatch h
  | .sel l₁ a, .sel l₂ b, hr, h => by
      have h' : (l₁.rename ρ.lift).sel a = (l₂.rename ρ.lift).sel b := h
      injection h' with h₁ h₂
      rw [rename_lift_inj_here ρ l₁ l₂ hr h₁, h₂]

/-- **The claims of a flattened list under a lifted renaming**: the first declaration at the key
of the renamed path, in the renamed list, is the renamed first declaration at the key of the
path. -/
theorem claims_rename {s t : Sig} (ρ : Rename s t) :
    ∀ (L : List (List Label × SDecl (s,x))) (l : Path (s,x)) (A : Label) (Lo Up : Ty (s,x)),
      claims L l A = some (Lo, Up) →
      claims (L.map (fun f => (f.1, f.2.subst (PathSubst.ofRename ρ.lift)))) (l.rename ρ.lift) A
        = some (Lo.rename ρ.lift, Up.rename ρ.lift)
  | [], _, _, _, _, h => nomatch h
  | f :: L, l, A, Lo, Up, h => by
      have h' : (if fieldPath (.var .here) f.1 = l ∧ f.2.A = A then some (f.2.L, f.2.U)
          else claims L l A) = some (Lo, Up) := h
      show (if fieldPath (.var .here) f.1 = l.rename ρ.lift ∧ f.2.A = A
          then some (f.2.L.subst (PathSubst.ofRename ρ.lift),
            f.2.U.subst (PathSubst.ofRename ρ.lift))
          else claims (L.map (fun f => (f.1, f.2.subst (PathSubst.ofRename ρ.lift))))
            (l.rename ρ.lift) A) = some (Lo.rename ρ.lift, Up.rename ρ.lift)
      have hf : (fieldPath (Path.var (BVar.here (s := s) (k := .var))) f.1).rename ρ.lift
          = fieldPath (.var .here) f.1 := fieldPath_rename ρ.lift f.1 (.var .here)
      by_cases hk : fieldPath (.var .here) f.1 = l ∧ f.2.A = A
      · rw [if_pos hk] at h'
        have hk' : fieldPath (.var .here) f.1 = l.rename ρ.lift ∧ f.2.A = A :=
          ⟨by rw [← hk.1, hf], hk.2⟩
        rw [if_pos hk']
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
        rw [Ty.subst_ofRename, Ty.subst_ofRename]
      · rw [if_neg hk] at h'
        have hk' : ¬ (fieldPath (.var .here) f.1 = l.rename ρ.lift ∧ f.2.A = A) := by
          intro ⟨h₁, h₂⟩
          rw [← hf] at h₁
          exact hk ⟨rename_lift_inj_here ρ _ l (fieldPath_root f.1 _) h₁, h₂⟩
        rw [if_neg hk']
        exact claims_rename ρ L l A Lo Up h'

/-- **The claims of a tree, under the lifted renaming**: between the environment with the claims
of the tree and the one with the claims of the renamed tree.  At a path rooted at the self it is
`claims_rename`; at an older path it is the accepted `ClRen.lift`. -/
theorem clRen_cons_tree {s t : Sig} {ρ : Rename s t} {Δ₁ : SCl s} {Δ₂ : SCl t}
    (h : ClRen ρ Δ₁ Δ₂) (M : STree s) :
    ClRen ρ.lift (Δ₁.cons (claims M.flat))
      (Δ₂.cons (claims (M.subst (PathSubst.ofRename ρ)).flat)) := by
  intro p A L U hp
  cases hu : unweaken p with
  | none =>
      have e : (Δ₁.cons (claims M.flat)) p A = claims M.flat p A := cons_at_new Δ₁ _ A hu
      rw [e] at hp
      have hu' : unweaken (p.rename ρ.lift) = none := by
        rw [unweaken_lift, hu]
        rfl
      rw [cons_at_new Δ₂ _ A hu', flat_subst, PathSubst.lift_ofRename]
      exact claims_rename ρ M.flat p A L U hp
  | some p₀ =>
      have e : (Δ₁.cons (claims M.flat)) p A = Δ₁.lift p A :=
        (cons_at_old Δ₁ _ A hu).trans (cons_at_old Δ₁ (fun _ _ => none) A hu).symm
      rw [e] at hp
      have hu' : unweaken (p.rename ρ.lift) = some (p₀.rename ρ) := by
        rw [unweaken_lift, hu]
        rfl
      have e' : (Δ₂.cons (claims (M.subst (PathSubst.ofRename ρ)).flat)) (p.rename ρ.lift) A
          = Δ₂.lift (p.rename ρ.lift) A :=
        (cons_at_old Δ₂ _ A hu').trans (cons_at_old Δ₂ (fun _ _ => none) A hu').symm
      rw [e']
      exact h.lift p A L U hp

/-! ## The parts of a node -/

/-- The renamed tree of a node, with the lifted renaming written as a renaming. -/
theorem node_subst_ren {s t : Sig} (I : List (SDecl (s,x))) (kids : STrees (s,x))
    (ρ : Rename s t) :
    (STree.node I kids).subst (PathSubst.ofRename ρ)
      = .node (I.map (·.subst (PathSubst.ofRename ρ.lift)))
        (STrees.subst (PathSubst.ofRename ρ.lift) kids) := by
  show STree.node (I.map (·.subst (PathSubst.ofRename ρ).lift))
      (STrees.subst (PathSubst.ofRename ρ).lift kids) = _
  rw [PathSubst.lift_ofRename]

/-- The claim condition at a node. -/
theorem clRen_node {s t : Sig} {ρ : Rename s t} {Δ₁ : SCl s} {Δ₂ : SCl t} (h : ClRen ρ Δ₁ Δ₂)
    (I : List (SDecl (s,x))) (kids : STrees (s,x)) :
    ClRen ρ.lift (Δ₁.cons (claims (STree.flat (.node I kids))))
      (Δ₂.cons (claims (STree.flat (.node (I.map (·.subst (PathSubst.ofRename ρ.lift)))
        (STrees.subst (PathSubst.ofRename ρ.lift) kids))))) := by
  rw [← node_subst_ren]
  exact clRen_cons_tree h (.node I kids)

/-- **The keys of the renamed node are distinct.** -/
theorem nodup_node {s t : Sig} {I : List (SDecl (s,x))} {kids : STrees (s,x)}
    (h : ((STree.flat (.node I kids)).map fkey).Nodup) (ρ : Rename s t) :
    ((STree.flat (.node (I.map (·.subst (PathSubst.ofRename ρ.lift)))
      (STrees.subst (PathSubst.ofRename ρ.lift) kids))).map fkey).Nodup := by
  rw [← node_subst_ren, flat_subst, fkey_map_subst]
  exact h

/-- The definition at a label, in the renamed list. -/
theorem get_rename {s t : Sig} {ds : Defs s} {l : Label} {d : Def s} (h : ds.get l = some d)
    (ρ : Rename s t) : (ds.rename ρ).get l = some (d.rename ρ) := by
  rw [← Defs.subst_ofRename, CoPDotStore.Defs.get_subst, h]
  show some (d.subst (PathSubst.ofRename ρ)) = some (d.rename ρ)
  rw [Def.subst_ofRename]

/-- **Each renamed declaration names the renamed definition.** -/
theorem get_decls {s t : Sig} {I : List (SDecl s)} {ds : Defs s}
    (hget : ∀ e, e ∈ I → ds.get e.A = some (.typ e.A e.V)) (ρ : Rename s t) :
    ∀ e', e' ∈ I.map (·.subst (PathSubst.ofRename ρ)) →
      (ds.rename ρ).get e'.A = some (.typ e'.A e'.V) := by
  intro e' he'
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
  have h := get_rename (hget e he) ρ
  show (ds.rename ρ).get e.A = some (.typ e.A (e.V.subst (PathSubst.ofRename ρ)))
  rw [Ty.subst_ofRename]
  exact h

/-- Equality of declarations is decidable. -/
def declEq {t : Sig} (a b : SDecl t) : Decidable (a = b) :=
  match a, b with
  | ⟨A₁, V₁, L₁, U₁⟩, ⟨A₂, V₂, L₂, U₂⟩ =>
      if h : A₁ = A₂ ∧ V₁ = V₂ ∧ L₁ = L₂ ∧ U₁ = U₂ then
        isTrue (by obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl)
      else isFalse (fun e => h (by cases e; exact ⟨rfl, rfl, rfl, rfl⟩))

/-- **A family of derivations over the members of a list, along a map of the list.**  The member
of the mapped list is found by a search with `declEq`. -/
def mapMem {s t : Sig} (f : SDecl s → SDecl t) {P : SDecl s → Type} {Q : SDecl t → Type}
    (h : ∀ e, P e → Q (f e)) : (I : List (SDecl s)) → (∀ e, e ∈ I → P e) →
    ∀ e', e' ∈ I.map f → Q e'
  | [], _, _, he' => nomatch he'
  | a :: I, hI, e', he' =>
      match declEq e' (f a) with
      | isTrue heq => heq ▸ h a (hI a (List.Mem.head _))
      | isFalse hne =>
          mapMem f h I (fun e he => hI e (List.Mem.tail _ he)) e'
            ((List.mem_cons.mp he').resolve_left hne)

/-! ## Tree checking -/

/-- A tree derivation for an equal tree. -/
def tree_cast {n : Nat} {s : Sig} {G : Ctx s} {Δ : SCl s} {T : Ty (s,x)} {ds : Defs (s,x)}
    {M M' : STree s} (e : M = M') (h : TreeTy n G Δ T ds M) : TreeTy n G Δ T ds M' := e ▸ h

mutual
/-- **`TreeTy` along a renaming**, from the boundary `n` to the boundary `n'`.  The node of the
renamed tree: its declarations name the renamed definitions; its keys are distinct; its bounds
are the renamed bounds, in justification mode at `n'` under the lifted renaming, in the
environment with the claims of the renamed node; its children are checked **at the same two
boundaries**. -/
def rn_tree {n n' : Nat} : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {T : Ty (s,x)} →
    {ds : Defs (s,x)} → {M : STree s} → TreeTy n G₁ Δ₁ T ds M → {t : Sig} → (ρ : Rename s t) →
    {G₂ : Ctx t} → {Δ₂ : SCl t} → CtxRen ρ G₁ G₂ → ClRen ρ Δ₁ Δ₂ →
    LvRen n n' (ρ.lift (k := .var)) → n ≤ s.length →
    TreeTy n' G₂ Δ₂ (T.rename ρ.lift) (ds.rename ρ.lift) (M.subst (PathSubst.ofRename ρ))
  | _, _, _, _, _, _, .node (T := T) (I := I) (kids := kids) hget hnd hlo hhi hk, _, ρ, _, _,
      hG, hΔ, hL, hn =>
      tree_cast (node_subst_ren I kids ρ).symm
        (.node (get_decls hget ρ.lift) (nodup_node hnd ρ)
          (mapMem (fun e => e.subst (PathSubst.ofRename ρ.lift))
            (P := fun e => JSub n _ _ e.L e.V) (Q := fun e' => JSub n' _ _ e'.L e'.V)
            (fun e d =>
              jsub_cast (Ty.subst_ofRename e.L ρ.lift).symm (Ty.subst_ofRename e.V ρ.lift).symm
                (rn_jsub d ρ.lift (hG.consSelf T) (clRen_node hΔ I kids) hL))
            I hlo)
          (mapMem (fun e => e.subst (PathSubst.ofRename ρ.lift))
            (P := fun e => JSub n _ _ e.V e.U) (Q := fun e' => JSub n' _ _ e'.V e'.U)
            (fun e d =>
              jsub_cast (Ty.subst_ofRename e.V ρ.lift).symm (Ty.subst_ofRename e.U ρ.lift).symm
                (rn_jsub d ρ.lift (hG.consSelf T) (clRen_node hΔ I kids) hL))
            I hhi)
          (rn_kids hk ρ.lift (hG.consSelf T) (clRen_node hΔ I kids)
            (hL.lift (Nat.lt_succ_of_le hn)) (Nat.le_succ_of_le hn)))
/-- **`KidsTy` along a renaming**: each child at the field of the renamed literal, at the same
two boundaries. -/
def rn_kids {n n' : Nat} : {t₁ : Sig} → {G₁ : Ctx t₁} → {Δ₁ : SCl t₁} → {ds : Defs t₁} →
    {ks : STrees t₁} → KidsTy n G₁ Δ₁ ds ks → {t₂ : Sig} → (ρ : Rename t₁ t₂) →
    {G₂ : Ctx t₂} → {Δ₂ : SCl t₂} → CtxRen ρ G₁ G₂ → ClRen ρ Δ₁ Δ₂ →
    LvRen n n' (ρ.lift (k := .var)) → n ≤ t₁.length →
    KidsTy n' G₂ Δ₂ (ds.rename ρ) (STrees.subst (PathSubst.ofRename ρ) ks)
  | _, _, _, _, _, .nil, _, _, _, _, _, _, _, _ => .nil
  | _, _, _, _, _, .cons hks hget htree, _, ρ, _, _, hG, hΔ, hL, hn =>
      .cons (rn_kids hks ρ hG hΔ hL hn) (get_rename hget ρ) (rn_tree htree ρ hG hΔ hL hn)
end

end TermWeaken

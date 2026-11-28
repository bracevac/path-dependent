import SelfAlloc.Transport
import RelBounds.Counter

/-!
# Renaming and weakening of source path typing and subtyping (GDOT-28, new)

A theorem about the accepted source judgment.  No rule is added.

**The statement.**  A renaming `ρ : Rename s t` carries a derivation of ordinary path typing,
ordinary subtyping, avoiding-mode path typing or avoiding-mode subtyping over `G₁; Δ₁` (and an
avoidance set `a₁`) to a derivation of the renamed sequent over `G₂; Δ₂` (and `a₂`), when three
conditions hold:

```text
CtxRen ρ G₁ G₂     G₂.lookup (ρ y) = (G₁.lookup y).rename ρ                              for every y
ClRen  ρ Δ₁ Δ₂     Δ₁ p A = some (L, U)  ⟹  Δ₂ (p.rename ρ) A = some (L.rename ρ, U.rename ρ)
AvRen  ρ a₁ a₂     a₁ y = false  ⟹  a₂ (ρ y) = false                                     for every y
```

**Scope of the general statement.**  It is for the renamings that satisfy these conditions, not
for every renaming.  The conditions are proved here for **the insertion of one variable**, as a
variable binder or as a self binder, with any claims at the new variable and with the new
variable avoided or not; and they are **closed under the two binders**: the same renaming lifted
under a variable binder, with the lifted claims and the lifted set, and under a self binder, with
the lifted claims and the set extended by the self.  So the insertion is covered at any depth.
Nothing is claimed for a renaming that identifies two variables or changes a declaration.

**Binding facts.**

* `weaken_rename`: weakening commutes with a renaming and its lift.
* `open_rename`: **renaming an opened type**: the body is renamed by the lifted renaming, the
  argument path by the renaming itself.  From the vendored `Ty.substPath_subst`.
* `repl_rename`: the replacement relation is stable under renaming: the vendored `Repl.subst` at
  the substitution of a renaming.
* `unweaken_lift`: the outer path of a renamed path, under a lifted renaming.
* `cons_at_old`, `cons_at_new`, `old_claims`: a claim environment under a new variable, at a
  path of the outer scope and at a path rooted at the new variable.

**The three conditions under binders and at an insertion.**  `CtxRen.cons`, `CtxRen.consSelf`,
`CtxRen.succ_cons`, `CtxRen.succ_consSelf`; `ClRen.lift`, `ClRen.succ_cons` (the accepted
`claim_weaken`: the claims of the new variable, whatever they are, are not consulted at a
weakened path); `AvRen.none`, `AvRen.lift`, `AvRen.self`, `AvRen.succ_lift`, `AvRen.succ_self`.

**The transport.**  `rn_npath`, `rn_nsub`, `rn_ty` (for a term with the hypothesis that it is a
path, as in GDOT-27), `rn_sub`.  By recursion on the derivation.  A variable is read at its
renamed declaration; in avoiding mode its permission is carried by `AvRen`.  A claim is fetched
at the renamed path.  Opening and unfolding of a recursive type use `open_rename`.  The singleton
rules use `repl_rename`.  The function rule lifts the renaming under the parameter; the rule for
recursive types lifts it under the self, with `Av.none.self` on both sides in ordinary mode and
`a.self` in avoiding mode.

**Weakening.**  The instances at `Rename.succ`:

* under a new variable `G.cons V`, with **any** claims `N` at the new variable:
  `weaken_sub`, `weaken_path`, `weaken_nsub`, `weaken_npath`;
* under a new self `G.consSelf W`, `W` free to mention its self: `weaken_self_sub`,
  `weaken_self_path`, `weaken_self_nsub`, `weaken_self_npath`.

The avoiding-mode statements are for any set `a'` of the extended scope that keeps the
permissions of the older variables (`AvRen Rename.succ a a'`): `a.lift`, the new variable
readable, and `a.self`, the new variable avoided, are the two instances.

**Scope.**  Path typing, ordinary subtyping and the two avoiding-mode judgments.  Not: typing of
other terms, definitions, justification mode, tree checking, machine states.  No substitution of
a path for a variable.
-/

namespace SrcWeaken

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Repl)
open SealSource
open NestedRel (retype)
open SelfAlloc (nretype IsPath)
open RelBounds.Counter (unweaken_succ claim_weaken)

/-! ## Binding facts -/

/-- Weakening commutes with a renaming and its lift. -/
theorem weaken_rename {s t : Sig} (T : Ty s) (ρ : Rename s t) :
    T.weaken.rename ρ.lift = (T.rename ρ).weaken := by
  simp only [Ty.weaken, Ty.rename_rename, Rename.succ_lift]

/-- **Renaming an opened type**: the body by the lifted renaming, the argument path by the
renaming. -/
theorem open_rename {s t : Sig} (T : Ty (s,x)) (q : Path s) (ρ : Rename s t) :
    (T.substPath q).rename ρ = (T.rename ρ.lift).substPath (q.rename ρ) := by
  rw [← Ty.subst_ofRename, Ty.substPath_subst, PathSubst.lift_ofRename, Ty.subst_ofRename,
    Path.subst_ofRename]

/-- **Replacement is stable under renaming**: the vendored `Repl.subst` at a renaming. -/
def repl_rename {s t : Sig} {p q : Path s} {T T' : Ty s} (r : Repl p q T T') (ρ : Rename s t) :
    Repl (p.rename ρ) (q.rename ρ) (T.rename ρ) (T'.rename ρ) := by
  have h := r.subst (PathSubst.ofRename ρ)
  rw [Path.subst_ofRename, Path.subst_ofRename, Ty.subst_ofRename, Ty.subst_ofRename] at h
  exact h

/-- The outer path of a renamed path, under a lifted renaming. -/
theorem unweaken_lift {s t : Sig} (ρ : Rename s t) : ∀ p : Path (s,x),
    unweaken (p.rename ρ.lift) = (unweaken p).map (fun q => q.rename ρ)
  | .var .here => rfl
  | .var (.there _) => rfl
  | .sel p a => by
      show (unweaken (p.rename ρ.lift)).map (fun q => q.sel a)
        = ((unweaken p).map (fun q => q.sel a)).map (fun q => q.rename ρ)
      rw [unweaken_lift ρ p]
      cases unweaken p <;> rfl

/-- A claim environment under a new variable, at a path of the outer scope. -/
theorem cons_at_old {s : Sig} (Δ : SCl s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {l : Path (s,x)} {l₀ : Path s} (A : Label) (h : unweaken l = some l₀) :
    (Δ.cons N) l A = (Δ l₀ A).map (fun b => (b.1.weaken, b.2.weaken)) := by
  unfold SCl.cons
  rw [h]

/-- A claim environment under a new variable, at a path rooted at the new variable. -/
theorem cons_at_new {s : Sig} (Δ : SCl s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {l : Path (s,x)} (A : Label) (h : unweaken l = none) : (Δ.cons N) l A = N l A := by
  unfold SCl.cons
  rw [h]

/-- **Every claim of the outer scope is the claim at its weakened path**, whatever the new
variable claims: the entries of `N` at weakened paths are not consulted. -/
theorem old_claims {s : Sig} (Δ : SCl s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    (p : Path s) (A : Label) :
    (Δ.cons N) p.weaken A = (Δ p A).map (fun b => (b.1.weaken, b.2.weaken)) :=
  cons_at_old Δ N A (unweaken_succ p)

/-! ## The three conditions -/

/-- **Contexts**: the declaration of a renamed variable is the renamed declaration. -/
def CtxRen {s t : Sig} (ρ : Rename s t) (G₁ : Ctx s) (G₂ : Ctx t) : Prop :=
  ∀ y : BVar s .var, G₂.lookup (ρ.var y) = (G₁.lookup y).rename ρ

/-- **Claims**: a claim is found at the renamed path, with the renamed bounds. -/
def ClRen {s t : Sig} (ρ : Rename s t) (Δ₁ : SCl s) (Δ₂ : SCl t) : Prop :=
  ∀ (p : Path s) (A : Label) (L U : Ty s), Δ₁ p A = some (L, U) →
    Δ₂ (p.rename ρ) A = some (L.rename ρ, U.rename ρ)

/-- **Modes**: a variable that may be read may be read after renaming. -/
def AvRen {s t : Sig} (ρ : Rename s t) (a₁ : Av s) (a₂ : Av t) : Prop :=
  ∀ y : BVar s .var, a₁ y = false → a₂ (ρ.var y) = false

section
variable {s t : Sig} {ρ : Rename s t}

/-- Under the same variable binder. -/
theorem CtxRen.cons {G₁ : Ctx s} {G₂ : Ctx t} (h : CtxRen ρ G₁ G₂) (S : Ty s) :
    CtxRen ρ.lift (G₁.cons S) (G₂.cons (S.rename ρ)) := by
  intro y
  cases y with
  | here => exact (weaken_rename S ρ).symm
  | there y' =>
      show (G₂.lookup (ρ.var y')).weaken = ((G₁.lookup y').weaken).rename ρ.lift
      rw [h y', weaken_rename]

/-- Under the same self binder; its body is renamed by the lifted renaming. -/
theorem CtxRen.consSelf {G₁ : Ctx s} {G₂ : Ctx t} (h : CtxRen ρ G₁ G₂) (V : Ty (s,x)) :
    CtxRen ρ.lift (G₁.consSelf V) (G₂.consSelf (V.rename ρ.lift)) := by
  intro y
  cases y with
  | here => rfl
  | there y' =>
      show (G₂.lookup (ρ.var y')).weaken = ((G₁.lookup y').weaken).rename ρ.lift
      rw [h y', weaken_rename]

/-- Under a binder with no claim, on both sides. -/
theorem ClRen.lift {Δ₁ : SCl s} {Δ₂ : SCl t} (h : ClRen ρ Δ₁ Δ₂) :
    ClRen ρ.lift Δ₁.lift Δ₂.lift := by
  intro p A L U hp
  cases hu : unweaken p with
  | none =>
      have e : Δ₁.lift p A = none := cons_at_new Δ₁ _ A hu
      rw [e] at hp
      cases hp
  | some p₀ =>
      have e : Δ₁.lift p A = (Δ₁ p₀ A).map (fun b => (b.1.weaken, b.2.weaken)) :=
        cons_at_old Δ₁ _ A hu
      have hu' : unweaken (p.rename ρ.lift) = some (p₀.rename ρ) := by
        rw [unweaken_lift, hu]
        rfl
      have e' : Δ₂.lift (p.rename ρ.lift) A
          = (Δ₂ (p₀.rename ρ) A).map (fun b => (b.1.weaken, b.2.weaken)) :=
        cons_at_old Δ₂ _ A hu'
      rw [e] at hp
      rw [e']
      cases hc : Δ₁ p₀ A with
      | none =>
          rw [hc] at hp
          cases hp
      | some b =>
          obtain ⟨L₀, U₀⟩ := b
          rw [hc] at hp
          have hLU : (L₀.weaken, U₀.weaken) = (L, U) := Option.some.inj hp
          have hL : L₀.weaken = L := congrArg Prod.fst hLU
          have hU : U₀.weaken = U := congrArg Prod.snd hLU
          rw [h p₀ A L₀ U₀ hc, ← hL, ← hU, weaken_rename, weaken_rename]
          rfl

/-- Permissions under a variable binder that may be read. -/
theorem AvRen.lift {a₁ : Av s} {a₂ : Av t} (h : AvRen ρ a₁ a₂) : AvRen ρ.lift a₁.lift a₂.lift := by
  intro y hy
  cases y with
  | here => rfl
  | there y' => exact h y' hy

/-- Permissions under a self binder that is avoided. -/
theorem AvRen.self {a₁ : Av s} {a₂ : Av t} (h : AvRen ρ a₁ a₂) : AvRen ρ.lift a₁.self a₂.self := by
  intro y hy
  cases y with
  | here => exact Bool.noConfusion (hy : true = false)
  | there y' => exact h y' hy

end

/-- The empty sets, along any renaming. -/
theorem AvRen.none {s t : Sig} (ρ : Rename s t) : AvRen ρ Av.none Av.none := fun _ _ => rfl

section
variable {s : Sig}

/-- **Insertion of a variable binder.** -/
theorem CtxRen.succ_cons (G : Ctx s) (V : Ty s) : CtxRen Rename.succ G (G.cons V) := fun _ => rfl

/-- **Insertion of a self binder.** -/
theorem CtxRen.succ_consSelf (G : Ctx s) (W : Ty (s,x)) : CtxRen Rename.succ G (G.consSelf W) :=
  fun _ => rfl

/-- **The claims of the outer scope under a new variable with any claims of its own**: the
accepted `claim_weaken`. -/
theorem ClRen.succ_cons (Δ : SCl s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) :
    ClRen Rename.succ Δ (Δ.cons N) := fun _ _ _ _ h => claim_weaken h N

/-- The new variable may be read. -/
theorem AvRen.succ_lift (a : Av s) : AvRen Rename.succ a a.lift := fun _ h => h

/-- The new variable is avoided. -/
theorem AvRen.succ_self (a : Av s) : AvRen Rename.succ a a.self := fun _ h => h

end

/-! ## The transport, in avoiding mode -/

mutual
/-- **Avoiding-mode path typing along a renaming.** -/
def rn_npath : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {a₁ : Av s} → {p : Path s} → {U : Ty s} →
    NPath G₁ Δ₁ a₁ p U → {t : Sig} → (ρ : Rename s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} → {a₂ : Av t} →
    CtxRen ρ G₁ G₂ → ClRen ρ Δ₁ Δ₂ → AvRen ρ a₁ a₂ → NPath G₂ Δ₂ a₂ (p.rename ρ) (U.rename ρ)
  | _, _, _, _, _, _, .var ha h, _, ρ, _, _, _, hG, _, hA =>
      .var (hA _ ha) ((hG _).trans (congrArg (fun T => T.rename ρ) h))
  | _, _, _, _, _, _, .claim h, _, _, _, _, _, _, hΔ, _ => .claim (hΔ _ _ _ _ h)
  | _, _, _, _, _, _, .new_elim d, _, ρ, _, _, _, hG, hΔ, hA => .new_elim (rn_npath d ρ hG hΔ hA)
  | _, _, _, _, _, _, .rcd_intro d, _, ρ, _, _, _, hG, hΔ, hA =>
      .rcd_intro (rn_npath d ρ hG hΔ hA)
  | _, _, _, _, _, _, .sngl d₁ d₂, _, ρ, _, _, _, hG, hΔ, hA =>
      .sngl (rn_npath d₁ ρ hG hΔ hA) (rn_npath d₂ ρ hG hΔ hA)
  | _, _, _, _, _, _, .path_elim d₁ d₂, _, ρ, _, _, _, hG, hΔ, hA =>
      .path_elim (rn_npath d₁ ρ hG hΔ hA) (rn_npath d₂ ρ hG hΔ hA)
  | _, _, _, _, _, _, .rec_intro (p := p) (T := T) d, _, ρ, _, _, _, hG, hΔ, hA =>
      .rec_intro (nretype (open_rename T p ρ) (rn_npath d ρ hG hΔ hA))
  | _, _, _, _, _, _, .rec_elim (p := p) (T := T) d, _, ρ, _, _, _, hG, hΔ, hA =>
      nretype (open_rename T p ρ).symm (.rec_elim (T := T.rename ρ.lift) (rn_npath d ρ hG hΔ hA))
  | _, _, _, _, _, _, .and_intro d₁ d₂, _, ρ, _, _, _, hG, hΔ, hA =>
      .and_intro (rn_npath d₁ ρ hG hΔ hA) (rn_npath d₂ ρ hG hΔ hA)
  | _, _, _, _, _, _, .sub d₁ d₂, _, ρ, _, _, _, hG, hΔ, hA =>
      .sub (rn_npath d₁ ρ hG hΔ hA) (rn_nsub d₂ ρ hG hΔ hA)
/-- **Avoiding-mode subtyping along a renaming.**  The function rule and the rule for recursive
types lift the renaming. -/
def rn_nsub : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {a₁ : Av s} → {S U : Ty s} →
    NSub G₁ Δ₁ a₁ S U → {t : Sig} → (ρ : Rename s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} → {a₂ : Av t} →
    CtxRen ρ G₁ G₂ → ClRen ρ Δ₁ Δ₂ → AvRen ρ a₁ a₂ → NSub G₂ Δ₂ a₂ (S.rename ρ) (U.rename ρ)
  | _, _, _, _, _, _, .top, _, _, _, _, _, _, _, _ => .top
  | _, _, _, _, _, _, .bot, _, _, _, _, _, _, _, _ => .bot
  | _, _, _, _, _, _, .refl, _, _, _, _, _, _, _, _ => .refl
  | _, _, _, _, _, _, .trans d₁ d₂, _, ρ, _, _, _, hG, hΔ, hA =>
      .trans (rn_nsub d₁ ρ hG hΔ hA) (rn_nsub d₂ ρ hG hΔ hA)
  | _, _, _, _, _, _, .and11, _, _, _, _, _, _, _, _ => .and11
  | _, _, _, _, _, _, .and12, _, _, _, _, _, _, _, _ => .and12
  | _, _, _, _, _, _, .and2 d₁ d₂, _, ρ, _, _, _, hG, hΔ, hA =>
      .and2 (rn_nsub d₁ ρ hG hΔ hA) (rn_nsub d₂ ρ hG hΔ hA)
  | _, _, _, _, _, _, .fld d, _, ρ, _, _, _, hG, hΔ, hA => .fld (rn_nsub d ρ hG hΔ hA)
  | _, _, _, _, _, _, .typ d₁ d₂, _, ρ, _, _, _, hG, hΔ, hA =>
      .typ (rn_nsub d₁ ρ hG hΔ hA) (rn_nsub d₂ ρ hG hΔ hA)
  | _, _, _, _, _, _, .sngl_pq dp dq r, _, ρ, _, _, _, hG, hΔ, hA =>
      .sngl_pq (rn_npath dp ρ hG hΔ hA) (rn_npath dq ρ hG hΔ hA) (repl_rename r ρ)
  | _, _, _, _, _, _, .sngl_qp dp dq r, _, ρ, _, _, _, hG, hΔ, hA =>
      .sngl_qp (rn_npath dp ρ hG hΔ hA) (rn_npath dq ρ hG hΔ hA) (repl_rename r ρ)
  | _, _, _, _, _, _, .sel2 d, _, ρ, _, _, _, hG, hΔ, hA => .sel2 (rn_npath d ρ hG hΔ hA)
  | _, _, _, _, _, _, .sel1 d, _, ρ, _, _, _, hG, hΔ, hA => .sel1 (rn_npath d ρ hG hΔ hA)
  | _, _, _, _, _, _, .all d₁ d₂, _, ρ, _, _, _, hG, hΔ, hA =>
      .all (rn_nsub d₁ ρ hG hΔ hA) (rn_nsub d₂ ρ.lift (hG.cons _) hΔ.lift hA.lift)
  | _, _, _, _, _, _, .mu d, _, ρ, _, _, _, hG, hΔ, hA =>
      .mu (rn_nsub d ρ.lift (hG.consSelf _) hΔ.lift hA.self)
end

/-! ## The transport, in ordinary mode -/

mutual
/-- **Ordinary typing of a path along a renaming.**  The rules that conclude no path contradict
the hypothesis. -/
def rn_ty : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {e : Tm s} → {U : Ty s} →
    STy G₁ Δ₁ e U → IsPath e → {t : Sig} → (ρ : Rename s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} →
    CtxRen ρ G₁ G₂ → ClRen ρ Δ₁ Δ₂ → STy G₂ Δ₂ (e.rename ρ) (U.rename ρ)
  | _, _, _, _, _, .ty_var h, _, _, ρ, _, _, hG, _ =>
      .ty_var ((hG _).trans (congrArg (fun T => T.rename ρ) h))
  | _, _, _, _, _, .ty_all_intro _, hp, _, _, _, _, _, _ => False.elim hp
  | _, _, _, _, _, .ty_all_elim _ _, hp, _, _, _, _, _, _ => False.elim hp
  | _, _, _, _, _, .ty_new_intro _, hp, _, _, _, _, _, _ => False.elim hp
  | _, _, _, _, _, .ty_new_elim d, _, _, ρ, _, _, hG, hΔ => .ty_new_elim (rn_ty d trivial ρ hG hΔ)
  | _, _, _, _, _, .ty_rcd_intro d, _, _, ρ, _, _, hG, hΔ =>
      .ty_rcd_intro (rn_ty d trivial ρ hG hΔ)
  | _, _, _, _, _, .ty_let _ _, hp, _, _, _, _, _, _ => False.elim hp
  | _, _, _, _, _, .ty_sngl d₁ d₂, _, _, ρ, _, _, hG, hΔ =>
      .ty_sngl (rn_ty d₁ trivial ρ hG hΔ) (rn_ty d₂ trivial ρ hG hΔ)
  | _, _, _, _, _, .ty_path_elim d₁ d₂, _, _, ρ, _, _, hG, hΔ =>
      .ty_path_elim (rn_ty d₁ trivial ρ hG hΔ) (rn_ty d₂ trivial ρ hG hΔ)
  | _, _, _, _, _, .ty_rec_intro (p := p) (T := T) d, _, _, ρ, _, _, hG, hΔ =>
      .ty_rec_intro (retype (open_rename T p ρ) (rn_ty d trivial ρ hG hΔ))
  | _, _, _, _, _, .ty_rec_elim (p := p) (T := T) d, _, _, ρ, _, _, hG, hΔ =>
      retype (open_rename T p ρ).symm
        (.ty_rec_elim (T := T.rename ρ.lift) (rn_ty d trivial ρ hG hΔ))
  | _, _, _, _, _, .ty_and_intro d₁ d₂, _, _, ρ, _, _, hG, hΔ =>
      .ty_and_intro (rn_ty d₁ trivial ρ hG hΔ) (rn_ty d₂ trivial ρ hG hΔ)
  | _, _, _, _, _, .ty_sub d₁ d₂, hp, _, ρ, _, _, hG, hΔ =>
      .ty_sub (rn_ty d₁ hp ρ hG hΔ) (rn_sub d₂ ρ hG hΔ)
  | _, _, _, _, _, .ty_claim h, _, _, _, _, _, _, hΔ => .ty_claim (hΔ _ _ _ _ h)
  | _, _, _, _, _, .ty_let_tree _ _ _ _, hp, _, _, _, _, _, _ => False.elim hp
  | _, _, _, _, _, .ty_new_pub _ _ _ _, hp, _, _, _, _, _, _ => False.elim hp
/-- **Ordinary subtyping along a renaming.** -/
def rn_sub : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {S U : Ty s} →
    SSub G₁ Δ₁ S U → {t : Sig} → (ρ : Rename s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} →
    CtxRen ρ G₁ G₂ → ClRen ρ Δ₁ Δ₂ → SSub G₂ Δ₂ (S.rename ρ) (U.rename ρ)
  | _, _, _, _, _, .subtyp_top, _, _, _, _, _, _ => .subtyp_top
  | _, _, _, _, _, .subtyp_bot, _, _, _, _, _, _ => .subtyp_bot
  | _, _, _, _, _, .subtyp_refl, _, _, _, _, _, _ => .subtyp_refl
  | _, _, _, _, _, .subtyp_trans d₁ d₂, _, ρ, _, _, hG, hΔ =>
      .subtyp_trans (rn_sub d₁ ρ hG hΔ) (rn_sub d₂ ρ hG hΔ)
  | _, _, _, _, _, .subtyp_and11, _, _, _, _, _, _ => .subtyp_and11
  | _, _, _, _, _, .subtyp_and12, _, _, _, _, _, _ => .subtyp_and12
  | _, _, _, _, _, .subtyp_and2 d₁ d₂, _, ρ, _, _, hG, hΔ =>
      .subtyp_and2 (rn_sub d₁ ρ hG hΔ) (rn_sub d₂ ρ hG hΔ)
  | _, _, _, _, _, .subtyp_fld d, _, ρ, _, _, hG, hΔ => .subtyp_fld (rn_sub d ρ hG hΔ)
  | _, _, _, _, _, .subtyp_typ d₁ d₂, _, ρ, _, _, hG, hΔ =>
      .subtyp_typ (rn_sub d₁ ρ hG hΔ) (rn_sub d₂ ρ hG hΔ)
  | _, _, _, _, _, .subtyp_sngl_pq dp dq r, _, ρ, _, _, hG, hΔ =>
      .subtyp_sngl_pq (rn_ty dp trivial ρ hG hΔ) (rn_ty dq trivial ρ hG hΔ) (repl_rename r ρ)
  | _, _, _, _, _, .subtyp_sngl_qp dp dq r, _, ρ, _, _, hG, hΔ =>
      .subtyp_sngl_qp (rn_ty dp trivial ρ hG hΔ) (rn_ty dq trivial ρ hG hΔ) (repl_rename r ρ)
  | _, _, _, _, _, .subtyp_sel2 d, _, ρ, _, _, hG, hΔ => .subtyp_sel2 (rn_ty d trivial ρ hG hΔ)
  | _, _, _, _, _, .subtyp_sel1 d, _, ρ, _, _, hG, hΔ => .subtyp_sel1 (rn_ty d trivial ρ hG hΔ)
  | _, _, _, _, _, .subtyp_all d₁ d₂, _, ρ, _, _, hG, hΔ =>
      .subtyp_all (rn_sub d₁ ρ hG hΔ) (rn_sub d₂ ρ.lift (hG.cons _) hΔ.lift)
  | _, _, _, _, _, .subtyp_mu d, _, ρ, _, _, hG, hΔ =>
      .subtyp_mu (rn_nsub d ρ.lift (hG.consSelf _) hΔ.lift (AvRen.none ρ).self)
end

/-- Ordinary typing of a path, along a renaming. -/
def rn_path {s t : Sig} {G₁ : Ctx s} {Δ₁ : SCl s} {p : Path s} {U : Ty s}
    (d : STy G₁ Δ₁ (.path p) U) (ρ : Rename s t) {G₂ : Ctx t} {Δ₂ : SCl t}
    (hG : CtxRen ρ G₁ G₂) (hΔ : ClRen ρ Δ₁ Δ₂) : STy G₂ Δ₂ (.path (p.rename ρ)) (U.rename ρ) :=
  rn_ty d trivial ρ hG hΔ

/-! ## Weakening under a new variable -/

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- **Ordinary subtyping under a new variable**, declared at any `V`, with any claims `N`. -/
def weaken_sub (V : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) {S U : Ty s}
    (d : SSub G Δ S U) : SSub (G.cons V) (Δ.cons N) S.weaken U.weaken :=
  rn_sub d Rename.succ (CtxRen.succ_cons G V) (ClRen.succ_cons Δ N)

/-- **Ordinary typing of a path under a new variable.** -/
def weaken_path (V : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) {p : Path s}
    {U : Ty s} (d : STy G Δ (.path p) U) :
    STy (G.cons V) (Δ.cons N) (.path p.weaken) U.weaken :=
  rn_path d Rename.succ (CtxRen.succ_cons G V) (ClRen.succ_cons Δ N)

/-- **Avoiding-mode subtyping under a new variable**, at any set that keeps the permissions of
the older variables. -/
def weaken_nsub (V : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) {a : Av s}
    {a' : Av (s,x)} (ha : AvRen Rename.succ a a') {S U : Ty s} (d : NSub G Δ a S U) :
    NSub (G.cons V) (Δ.cons N) a' S.weaken U.weaken :=
  rn_nsub d Rename.succ (CtxRen.succ_cons G V) (ClRen.succ_cons Δ N) ha

/-- **Avoiding-mode path typing under a new variable.** -/
def weaken_npath (V : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) {a : Av s}
    {a' : Av (s,x)} (ha : AvRen Rename.succ a a') {p : Path s} {U : Ty s}
    (d : NPath G Δ a p U) : NPath (G.cons V) (Δ.cons N) a' p.weaken U.weaken :=
  rn_npath d Rename.succ (CtxRen.succ_cons G V) (ClRen.succ_cons Δ N) ha

/-! ## Weakening under a new self -/

/-- **Ordinary subtyping under a new self**, declared at any body `W`, with any claims `N`. -/
def weaken_self_sub (W : Ty (s,x)) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {S U : Ty s} (d : SSub G Δ S U) : SSub (G.consSelf W) (Δ.cons N) S.weaken U.weaken :=
  rn_sub d Rename.succ (CtxRen.succ_consSelf G W) (ClRen.succ_cons Δ N)

/-- **Ordinary typing of a path under a new self.** -/
def weaken_self_path (W : Ty (s,x)) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {p : Path s} {U : Ty s} (d : STy G Δ (.path p) U) :
    STy (G.consSelf W) (Δ.cons N) (.path p.weaken) U.weaken :=
  rn_path d Rename.succ (CtxRen.succ_consSelf G W) (ClRen.succ_cons Δ N)

/-- **Avoiding-mode subtyping under a new self.** -/
def weaken_self_nsub (W : Ty (s,x)) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {a : Av s} {a' : Av (s,x)} (ha : AvRen Rename.succ a a') {S U : Ty s} (d : NSub G Δ a S U) :
    NSub (G.consSelf W) (Δ.cons N) a' S.weaken U.weaken :=
  rn_nsub d Rename.succ (CtxRen.succ_consSelf G W) (ClRen.succ_cons Δ N) ha

/-- **Avoiding-mode path typing under a new self.** -/
def weaken_self_npath (W : Ty (s,x)) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {a : Av s} {a' : Av (s,x)} (ha : AvRen Rename.succ a a') {p : Path s} {U : Ty s}
    (d : NPath G Δ a p U) : NPath (G.consSelf W) (Δ.cons N) a' p.weaken U.weaken :=
  rn_npath d Rename.succ (CtxRen.succ_consSelf G W) (ClRen.succ_cons Δ N) ha

end

end SrcWeaken

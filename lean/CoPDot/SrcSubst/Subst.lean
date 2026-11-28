import SrcWeaken.Rename
import CoPDotStore.Binding
import RuleAudit.Packaging

/-!
# Substitution of paths in source path typing and subtyping (GDOT-29, new)

A theorem about the accepted source judgment.  No rule is added.

**The statement.**  A path substitution `σ : PathSubst s t` carries a derivation of ordinary path
typing, ordinary subtyping, avoiding-mode path typing or avoiding-mode subtyping over `G₁; Δ₁`
(and an avoidance set `a₁`) to a derivation of the substituted sequent over `G₂; Δ₂` (and `a₂`),
when two conditions hold.  The condition on contexts is a family of derivations, one for each
variable: **the image of the variable has the substituted declaration of the variable, in the
target**.

```text
CtxSub  σ G₁ G₂ Δ₂          G₂; Δ₂ ⊢ σ y : (G₁.lookup y)[σ]                        for every y
NCtxSub σ G₁ a₁ G₂ Δ₂ a₂    a₁ y = false  ⟹  G₂; Δ₂ ⊢ⁿ σ y : (G₁.lookup y)[σ]  avoiding a₂
ClSub   σ Δ₁ Δ₂             Δ₁ q A = some (L, U)  ⟹  Δ₂ (q[σ]) A = some (L[σ], U[σ])
```

The avoiding-mode condition asks for a derivation **in the target avoiding mode**, and only for
the variables that the source mode may read.  A variable that the source mode avoids needs no
derivation: no rule reads it.

**Scope of the general statement.**  It is for the substitutions that satisfy these conditions.
The conditions are proved here for **the removal of the newest variable**, declared by a variable
binder or by a self binder, where the claim environment of the removed binder is the lifted one;
and they are **closed under the two binders**.  So the removal is covered at any depth.  For a
removed binder with claims of its own (`Δ.cons N`) the claim condition is `ClSub.one_cons`, with
an explicit hypothesis on `N`; nothing is proved about `N` beyond the lifted case `ClSub.one`.

**Binding facts.**

* `weaken_subst`: weakening commutes with a substitution and its lift (the accepted
  `CoPDotStore.Ty.weaken_subst_lift`).
* Opening: the vendored `Ty.substPath_subst`.  The body is substituted by the lifted
  substitution, the argument path by the substitution itself.
* Singleton replacement: the vendored `Repl.subst`.
* `unweaken_subst_lift`: the outer path of a substituted path, under a lifted substitution.
* `unweaken_one`: a path of the outer scope, after the removal, is its outer path.

**The conditions under binders.**  `CtxSub.cons`, `CtxSub.consSelf`, `NCtxSub.cons`,
`NCtxSub.consSelf`, `ClSub.lift`.  Under a binder the new variable is its own image; the image of
an older variable is weakened, by the weakening theorems of GDOT-28.  Under a self binder in
avoiding mode the self is avoided on both sides, and nothing is asked for it.

**From ordinary mode to avoiding mode with nothing avoided.**  `to_npath`, `to_nsub`: every
ordinary derivation, for a path and for subtyping, is an avoiding-mode derivation at `Av.none`.
`perm_npath`, `perm_nsub`: a derivation that avoids a set avoids every set with at least the
same readable variables.  `CtxSub.toN`: the ordinary condition gives the avoiding one at
`Av.none`.  The ordinary rule for recursive types has an avoiding premise under a fresh avoided
self; its case uses `CtxSub.toN` and then `NCtxSub.consSelf`.

**The transport.**  `sb_npath`, `sb_nsub`, `sb_ty` (for a term with the hypothesis that it is a
path), `sb_sub`, `sb_path`.  By recursion on the derivation.  A variable is replaced by the
derivation of its image.  A claim is fetched at the substituted path.

**Removal of the newest variable.**  With `X[p]` the substitution of `p` for the newest
variable (`Ty.substPath`, `Path.substPath`):

* a variable binder `G.cons V`, with `p : V`: `subst_sub`, `subst_path`; in avoiding mode with the
  variable readable (`a.lift`) and `p : V` **in the target avoiding mode**: `subst_nsub`,
  `subst_npath`;
* a self binder `G.consSelf T`, with `p : T[p]`: `subst_self_sub`, `subst_self_path`,
  `subst_self_nsub`, `subst_self_npath`;
* **an avoided variable** (`a.self`), under either binder, **with no premise on `p`**:
  `subst_avoided_nsub`, `subst_avoided_npath`, `subst_self_avoided_nsub`,
  `subst_self_avoided_npath`.

**The derived rule at a path.**  `mu_path_sub`: from `p : μ(z. T)` and `T <: U` under the precise
self, `p : μ(z. U)`.  The opened comparison that the accepted `RuleAudit.mu_sub_at_path` asks for
is obtained from the comparison under the self by `subst_self_sub`, at `p : T[p]`.
`mu_npath_sub`: the same in avoiding mode with the self readable.

**Scope.**  Path typing, ordinary subtyping and the two avoiding-mode judgments.  Not: typing of
other terms, definitions, justification mode, tree checking, certificates, machine states.
-/

namespace SrcSubst

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Repl)
open SealSource
open NestedRel (retype)
open SelfAlloc (nretype IsPath)
open RelBounds.Counter (unweaken_succ)
open SrcWeaken
open RuleAudit (mu_sub_at_path)

/-! ## Binding facts -/

/-- Weakening commutes with a substitution and its lift. -/
theorem weaken_subst {s t : Sig} (T : Ty s) (σ : PathSubst s t) :
    T.weaken.subst σ.lift = (T.subst σ).weaken :=
  CoPDotStore.Ty.weaken_subst_lift T σ

/-- The outer path of a substituted path, under a lifted substitution. -/
theorem unweaken_subst_lift {s t : Sig} (σ : PathSubst s t) : ∀ p : Path (s,x),
    unweaken (p.subst σ.lift) = (unweaken p).map (fun q => q.subst σ)
  | .var .here => rfl
  | .var (.there y) => unweaken_succ (σ.var y)
  | .sel p a => by
      show (unweaken (p.subst σ.lift)).map (fun q => q.sel a)
        = ((unweaken p).map (fun q => q.sel a)).map (fun q => q.subst σ)
      rw [unweaken_subst_lift σ p]
      cases unweaken p <;> rfl

/-- **A path of the outer scope, after the removal of the new variable, is its outer path.** -/
theorem unweaken_one {s : Sig} (q : Path s) : ∀ (l : Path (s,x)) {l₀ : Path s},
    unweaken l = some l₀ → l.subst (PathSubst.one q) = l₀
  | .var .here, _, h => nomatch h
  | .var (.there _), _, h => Option.some.inj h
  | .sel l a, l₀, h => by
      have h' : (unweaken l).map (fun r => r.sel a) = some l₀ := h
      cases hu : unweaken l with
      | none =>
          rw [hu] at h'
          cases h'
      | some l₁ =>
          rw [hu] at h'
          have e : l₁.sel a = l₀ := Option.some.inj h'
          show (l.subst (PathSubst.one q)).sel a = l₀
          rw [unweaken_one q l hu, e]

/-- A derivation for an equal path. -/
def repath {s : Sig} {G : Ctx s} {Δ : SCl s} {p q : Path s} {T : Ty s} (e : p = q)
    (h : STy G Δ (.path p) T) : STy G Δ (.path q) T := e ▸ h

/-- A derivation in avoiding mode for an equal path. -/
def nrepath {s : Sig} {G : Ctx s} {Δ : SCl s} {a : Av s} {p q : Path s} {T : Ty s} (e : p = q)
    (h : NPath G Δ a p T) : NPath G Δ a q T := e ▸ h

/-! ## The conditions -/

/-- **Contexts, ordinary mode**: the image of every variable has the substituted declaration of
the variable, in the target context and claims.  A family of derivations. -/
def CtxSub {s t : Sig} (σ : PathSubst s t) (G₁ : Ctx s) (G₂ : Ctx t) (Δ₂ : SCl t) : Type :=
  (y : BVar s .var) → STy G₂ Δ₂ (.path (σ.var y)) ((G₁.lookup y).subst σ)

/-- **Contexts, avoiding mode**: the image of every variable **that the source mode may read**
has the substituted declaration, **in the target avoiding mode**.  Nothing is asked for a
variable that the source mode avoids. -/
def NCtxSub {s t : Sig} (σ : PathSubst s t) (G₁ : Ctx s) (a₁ : Av s) (G₂ : Ctx t) (Δ₂ : SCl t)
    (a₂ : Av t) : Type :=
  (y : BVar s .var) → a₁ y = false → NPath G₂ Δ₂ a₂ (σ.var y) ((G₁.lookup y).subst σ)

/-- **Claims**: a claim is found at the substituted path, with the substituted bounds. -/
def ClSub {s t : Sig} (σ : PathSubst s t) (Δ₁ : SCl s) (Δ₂ : SCl t) : Prop :=
  ∀ (p : Path s) (A : Label) (L U : Ty s), Δ₁ p A = some (L, U) →
    Δ₂ (p.subst σ) A = some (L.subst σ, U.subst σ)

section
variable {s t : Sig} {σ : PathSubst s t}

/-- Under the same variable binder: its declaration is substituted, the substitution is lifted,
and the images of the older variables are weakened. -/
def CtxSub.cons {G₁ : Ctx s} {G₂ : Ctx t} {Δ₂ : SCl t} (h : CtxSub σ G₁ G₂ Δ₂) (S : Ty s) :
    CtxSub σ.lift (G₁.cons S) (G₂.cons (S.subst σ)) Δ₂.lift := fun y =>
  match y with
  | .here => retype (weaken_subst S σ).symm (.ty_var rfl)
  | .there y' =>
      retype (weaken_subst (G₁.lookup y') σ).symm
        (weaken_path (S.subst σ) (fun _ _ => none) (h y'))

/-- Under the same self binder: its body is substituted by the lifted substitution. -/
def CtxSub.consSelf {G₁ : Ctx s} {G₂ : Ctx t} {Δ₂ : SCl t} (h : CtxSub σ G₁ G₂ Δ₂)
    (T : Ty (s,x)) : CtxSub σ.lift (G₁.consSelf T) (G₂.consSelf (T.subst σ.lift)) Δ₂.lift :=
  fun y =>
  match y with
  | .here => .ty_var rfl
  | .there y' =>
      retype (weaken_subst (G₁.lookup y') σ).symm
        (weaken_self_path (T.subst σ.lift) (fun _ _ => none) (h y'))

/-- Avoiding mode, under a variable binder that may be read. -/
def NCtxSub.cons {G₁ : Ctx s} {a₁ : Av s} {G₂ : Ctx t} {Δ₂ : SCl t} {a₂ : Av t}
    (h : NCtxSub σ G₁ a₁ G₂ Δ₂ a₂) (S : Ty s) :
    NCtxSub σ.lift (G₁.cons S) a₁.lift (G₂.cons (S.subst σ)) Δ₂.lift a₂.lift := fun y =>
  match y with
  | .here => fun _ => nretype (weaken_subst S σ).symm (.var rfl rfl)
  | .there y' => fun hy =>
      nretype (weaken_subst (G₁.lookup y') σ).symm
        (weaken_npath (S.subst σ) (fun _ _ => none) (AvRen.succ_lift a₂) (h y' hy))

/-- Avoiding mode, under a self binder that is avoided: **nothing is asked for the self**. -/
def NCtxSub.consSelf {G₁ : Ctx s} {a₁ : Av s} {G₂ : Ctx t} {Δ₂ : SCl t} {a₂ : Av t}
    (h : NCtxSub σ G₁ a₁ G₂ Δ₂ a₂) (T : Ty (s,x)) :
    NCtxSub σ.lift (G₁.consSelf T) a₁.self (G₂.consSelf (T.subst σ.lift)) Δ₂.lift a₂.self :=
  fun y =>
  match y with
  | .here => fun hy => Bool.noConfusion (hy : true = false)
  | .there y' => fun hy =>
      nretype (weaken_subst (G₁.lookup y') σ).symm
        (weaken_self_npath (T.subst σ.lift) (fun _ _ => none) (AvRen.succ_self a₂) (h y' hy))

/-- Under a binder with no claim, on both sides. -/
theorem ClSub.lift {Δ₁ : SCl s} {Δ₂ : SCl t} (h : ClSub σ Δ₁ Δ₂) :
    ClSub σ.lift Δ₁.lift Δ₂.lift := by
  intro p A L U hp
  cases hu : unweaken p with
  | none =>
      have e : Δ₁.lift p A = none := cons_at_new Δ₁ _ A hu
      rw [e] at hp
      cases hp
  | some p₀ =>
      have e : Δ₁.lift p A = (Δ₁ p₀ A).map (fun b => (b.1.weaken, b.2.weaken)) :=
        cons_at_old Δ₁ _ A hu
      have hu' : unweaken (p.subst σ.lift) = some (p₀.subst σ) := by
        rw [unweaken_subst_lift, hu]
        rfl
      have e' : Δ₂.lift (p.subst σ.lift) A
          = (Δ₂ (p₀.subst σ) A).map (fun b => (b.1.weaken, b.2.weaken)) :=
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
          rw [h p₀ A L₀ U₀ hc, ← hL, ← hU, weaken_subst, weaken_subst]
          rfl

end

/-! ## The transport, in avoiding mode -/

mutual
/-- **Avoiding-mode path typing along a substitution.** -/
def sb_npath : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {a₁ : Av s} → {p : Path s} → {U : Ty s} →
    NPath G₁ Δ₁ a₁ p U → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} →
    {a₂ : Av t} → NCtxSub σ G₁ a₁ G₂ Δ₂ a₂ → ClSub σ Δ₁ Δ₂ →
    NPath G₂ Δ₂ a₂ (p.subst σ) (U.subst σ)
  | _, _, _, _, _, _, .var ha h, _, σ, _, _, _, hG, _ =>
      nretype (congrArg (fun T => T.subst σ) h) (hG _ ha)
  | _, _, _, _, _, _, .claim h, _, _, _, _, _, _, hΔ => .claim (hΔ _ _ _ _ h)
  | _, _, _, _, _, _, .new_elim d, _, σ, _, _, _, hG, hΔ => .new_elim (sb_npath d σ hG hΔ)
  | _, _, _, _, _, _, .rcd_intro d, _, σ, _, _, _, hG, hΔ => .rcd_intro (sb_npath d σ hG hΔ)
  | _, _, _, _, _, _, .sngl d₁ d₂, _, σ, _, _, _, hG, hΔ =>
      .sngl (sb_npath d₁ σ hG hΔ) (sb_npath d₂ σ hG hΔ)
  | _, _, _, _, _, _, .path_elim d₁ d₂, _, σ, _, _, _, hG, hΔ =>
      .path_elim (sb_npath d₁ σ hG hΔ) (sb_npath d₂ σ hG hΔ)
  | _, _, _, _, _, _, .rec_intro (p := p) (T := T) d, _, σ, _, _, _, hG, hΔ =>
      .rec_intro (nretype (Ty.substPath_subst T p σ) (sb_npath d σ hG hΔ))
  | _, _, _, _, _, _, .rec_elim (p := p) (T := T) d, _, σ, _, _, _, hG, hΔ =>
      nretype (Ty.substPath_subst T p σ).symm
        (.rec_elim (T := T.subst σ.lift) (sb_npath d σ hG hΔ))
  | _, _, _, _, _, _, .and_intro d₁ d₂, _, σ, _, _, _, hG, hΔ =>
      .and_intro (sb_npath d₁ σ hG hΔ) (sb_npath d₂ σ hG hΔ)
  | _, _, _, _, _, _, .sub d₁ d₂, _, σ, _, _, _, hG, hΔ =>
      .sub (sb_npath d₁ σ hG hΔ) (sb_nsub d₂ σ hG hΔ)
/-- **Avoiding-mode subtyping along a substitution.**  The function rule and the rule for
recursive types lift the substitution. -/
def sb_nsub : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {a₁ : Av s} → {S U : Ty s} →
    NSub G₁ Δ₁ a₁ S U → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} →
    {a₂ : Av t} → NCtxSub σ G₁ a₁ G₂ Δ₂ a₂ → ClSub σ Δ₁ Δ₂ →
    NSub G₂ Δ₂ a₂ (S.subst σ) (U.subst σ)
  | _, _, _, _, _, _, .top, _, _, _, _, _, _, _ => .top
  | _, _, _, _, _, _, .bot, _, _, _, _, _, _, _ => .bot
  | _, _, _, _, _, _, .refl, _, _, _, _, _, _, _ => .refl
  | _, _, _, _, _, _, .trans d₁ d₂, _, σ, _, _, _, hG, hΔ =>
      .trans (sb_nsub d₁ σ hG hΔ) (sb_nsub d₂ σ hG hΔ)
  | _, _, _, _, _, _, .and11, _, _, _, _, _, _, _ => .and11
  | _, _, _, _, _, _, .and12, _, _, _, _, _, _, _ => .and12
  | _, _, _, _, _, _, .and2 d₁ d₂, _, σ, _, _, _, hG, hΔ =>
      .and2 (sb_nsub d₁ σ hG hΔ) (sb_nsub d₂ σ hG hΔ)
  | _, _, _, _, _, _, .fld d, _, σ, _, _, _, hG, hΔ => .fld (sb_nsub d σ hG hΔ)
  | _, _, _, _, _, _, .typ d₁ d₂, _, σ, _, _, _, hG, hΔ =>
      .typ (sb_nsub d₁ σ hG hΔ) (sb_nsub d₂ σ hG hΔ)
  | _, _, _, _, _, _, .sngl_pq dp dq r, _, σ, _, _, _, hG, hΔ =>
      .sngl_pq (sb_npath dp σ hG hΔ) (sb_npath dq σ hG hΔ) (r.subst σ)
  | _, _, _, _, _, _, .sngl_qp dp dq r, _, σ, _, _, _, hG, hΔ =>
      .sngl_qp (sb_npath dp σ hG hΔ) (sb_npath dq σ hG hΔ) (r.subst σ)
  | _, _, _, _, _, _, .sel2 d, _, σ, _, _, _, hG, hΔ => .sel2 (sb_npath d σ hG hΔ)
  | _, _, _, _, _, _, .sel1 d, _, σ, _, _, _, hG, hΔ => .sel1 (sb_npath d σ hG hΔ)
  | _, _, _, _, _, _, .all d₁ d₂, _, σ, _, _, _, hG, hΔ =>
      .all (sb_nsub d₁ σ hG hΔ) (sb_nsub d₂ σ.lift (hG.cons _) hΔ.lift)
  | _, _, _, _, _, _, .mu d, _, σ, _, _, _, hG, hΔ =>
      .mu (sb_nsub d σ.lift (hG.consSelf _) hΔ.lift)
end

/-! ## From ordinary mode to avoiding mode with nothing avoided -/

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- The identity renaming keeps every declaration. -/
theorem ctxRen_id (G : Ctx s) : CtxRen Rename.id G G := fun y => (Ty.rename_id (G.lookup y)).symm

/-- The identity renaming keeps every claim. -/
theorem clRen_id (Δ : SCl s) : ClRen Rename.id Δ Δ := by
  intro p A L U h
  rw [Path.rename_id, Ty.rename_id, Ty.rename_id]
  exact h

/-- **Fewer avoided variables**: a subtyping derivation that avoids a set avoids every set that
leaves at least the same variables readable.  The renaming theorem of GDOT-28 at the identity. -/
def perm_nsub {a a' : Av s} (h : ∀ y, a y = false → a' y = false) {S U : Ty s}
    (d : NSub G Δ a S U) : NSub G Δ a' S U := by
  have d' := rn_nsub d Rename.id (a₂ := a') (ctxRen_id G) (clRen_id Δ) h
  rw [Ty.rename_id, Ty.rename_id] at d'
  exact d'

/-- The same for path typing. -/
def perm_npath {a a' : Av s} (h : ∀ y, a y = false → a' y = false) {p : Path s} {U : Ty s}
    (d : NPath G Δ a p U) : NPath G Δ a' p U := by
  have d' := rn_npath d Rename.id (a₂ := a') (ctxRen_id G) (clRen_id Δ) h
  rw [Path.rename_id, Ty.rename_id] at d'
  exact d'

end

mutual
/-- **Ordinary typing of a path is avoiding-mode typing with nothing avoided.** -/
def to_npath : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    STy G Δ e U → (p : Path s) → e = .path p → NPath G Δ Av.none p U
  | _, _, _, _, _, .ty_var h, _, rfl => .var rfl h
  | _, _, _, _, _, .ty_all_intro _, _, he => nomatch he
  | _, _, _, _, _, .ty_all_elim _ _, _, he => nomatch he
  | _, _, _, _, _, .ty_new_intro _, _, he => nomatch he
  | _, _, _, _, _, .ty_new_elim d, _, rfl => .new_elim (to_npath d _ rfl)
  | _, _, _, _, _, .ty_rcd_intro d, _, rfl => .rcd_intro (to_npath d _ rfl)
  | _, _, _, _, _, .ty_let _ _, _, he => nomatch he
  | _, _, _, _, _, .ty_sngl d₁ d₂, _, rfl => .sngl (to_npath d₁ _ rfl) (to_npath d₂ _ rfl)
  | _, _, _, _, _, .ty_path_elim d₁ d₂, _, rfl =>
      .path_elim (to_npath d₁ _ rfl) (to_npath d₂ _ rfl)
  | _, _, _, _, _, .ty_rec_intro d, _, rfl => .rec_intro (to_npath d _ rfl)
  | _, _, _, _, _, .ty_rec_elim d, _, rfl => .rec_elim (to_npath d _ rfl)
  | _, _, _, _, _, .ty_and_intro d₁ d₂, _, rfl =>
      .and_intro (to_npath d₁ _ rfl) (to_npath d₂ _ rfl)
  | _, _, _, _, _, .ty_sub d₁ d₂, p, he => .sub (to_npath d₁ p he) (to_nsub d₂)
  | _, _, _, _, _, .ty_claim h, _, rfl => .claim h
  | _, _, _, _, _, .ty_let_tree _ _ _ _, _, he => nomatch he
  | _, _, _, _, _, .ty_new_pub _ _ _ _, _, he => nomatch he
/-- **Ordinary subtyping is avoiding-mode subtyping with nothing avoided.**  The premise of the
rule for recursive types is already in avoiding mode at the set of the self alone. -/
def to_nsub : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {S U : Ty s} →
    SSub G Δ S U → NSub G Δ Av.none S U
  | _, _, _, _, _, .subtyp_top => .top
  | _, _, _, _, _, .subtyp_bot => .bot
  | _, _, _, _, _, .subtyp_refl => .refl
  | _, _, _, _, _, .subtyp_trans d₁ d₂ => .trans (to_nsub d₁) (to_nsub d₂)
  | _, _, _, _, _, .subtyp_and11 => .and11
  | _, _, _, _, _, .subtyp_and12 => .and12
  | _, _, _, _, _, .subtyp_and2 d₁ d₂ => .and2 (to_nsub d₁) (to_nsub d₂)
  | _, _, _, _, _, .subtyp_fld d => .fld (to_nsub d)
  | _, _, _, _, _, .subtyp_typ d₁ d₂ => .typ (to_nsub d₁) (to_nsub d₂)
  | _, _, _, _, _, .subtyp_sngl_pq dp dq r => .sngl_pq (to_npath dp _ rfl) (to_npath dq _ rfl) r
  | _, _, _, _, _, .subtyp_sngl_qp dp dq r => .sngl_qp (to_npath dp _ rfl) (to_npath dq _ rfl) r
  | _, _, _, _, _, .subtyp_sel2 d => .sel2 (to_npath d _ rfl)
  | _, _, _, _, _, .subtyp_sel1 d => .sel1 (to_npath d _ rfl)
  | _, _, _, _, _, .subtyp_all d₁ d₂ =>
      .all (to_nsub d₁) (perm_nsub (fun y _ => by cases y <;> rfl) (to_nsub d₂))
  | _, _, _, _, _, .subtyp_mu d => .mu d
end

/-- Ordinary typing of a path, in avoiding mode with nothing avoided. -/
def path_to_npath {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s} {U : Ty s}
    (d : STy G Δ (.path p) U) : NPath G Δ Av.none p U := to_npath d p rfl

/-- **The ordinary condition gives the avoiding one with nothing avoided.** -/
def CtxSub.toN {s t : Sig} {σ : PathSubst s t} {G₁ : Ctx s} {G₂ : Ctx t} {Δ₂ : SCl t}
    (h : CtxSub σ G₁ G₂ Δ₂) : NCtxSub σ G₁ Av.none G₂ Δ₂ Av.none :=
  fun y _ => path_to_npath (h y)

/-! ## The transport, in ordinary mode -/

mutual
/-- **Ordinary typing of a path along a substitution.**  The rules that conclude no path
contradict the hypothesis. -/
def sb_ty : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {e : Tm s} → {U : Ty s} →
    STy G₁ Δ₁ e U → IsPath e → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} →
    CtxSub σ G₁ G₂ Δ₂ → ClSub σ Δ₁ Δ₂ → STy G₂ Δ₂ (e.subst σ) (U.subst σ)
  | _, _, _, _, _, .ty_var h, _, _, σ, _, _, hG, _ =>
      retype (congrArg (fun T => T.subst σ) h) (hG _)
  | _, _, _, _, _, .ty_all_intro _, hp, _, _, _, _, _, _ => False.elim hp
  | _, _, _, _, _, .ty_all_elim _ _, hp, _, _, _, _, _, _ => False.elim hp
  | _, _, _, _, _, .ty_new_intro _, hp, _, _, _, _, _, _ => False.elim hp
  | _, _, _, _, _, .ty_new_elim d, _, _, σ, _, _, hG, hΔ => .ty_new_elim (sb_ty d trivial σ hG hΔ)
  | _, _, _, _, _, .ty_rcd_intro d, _, _, σ, _, _, hG, hΔ =>
      .ty_rcd_intro (sb_ty d trivial σ hG hΔ)
  | _, _, _, _, _, .ty_let _ _, hp, _, _, _, _, _, _ => False.elim hp
  | _, _, _, _, _, .ty_sngl d₁ d₂, _, _, σ, _, _, hG, hΔ =>
      .ty_sngl (sb_ty d₁ trivial σ hG hΔ) (sb_ty d₂ trivial σ hG hΔ)
  | _, _, _, _, _, .ty_path_elim d₁ d₂, _, _, σ, _, _, hG, hΔ =>
      .ty_path_elim (sb_ty d₁ trivial σ hG hΔ) (sb_ty d₂ trivial σ hG hΔ)
  | _, _, _, _, _, .ty_rec_intro (p := p) (T := T) d, _, _, σ, _, _, hG, hΔ =>
      .ty_rec_intro (retype (Ty.substPath_subst T p σ) (sb_ty d trivial σ hG hΔ))
  | _, _, _, _, _, .ty_rec_elim (p := p) (T := T) d, _, _, σ, _, _, hG, hΔ =>
      retype (Ty.substPath_subst T p σ).symm
        (.ty_rec_elim (T := T.subst σ.lift) (sb_ty d trivial σ hG hΔ))
  | _, _, _, _, _, .ty_and_intro d₁ d₂, _, _, σ, _, _, hG, hΔ =>
      .ty_and_intro (sb_ty d₁ trivial σ hG hΔ) (sb_ty d₂ trivial σ hG hΔ)
  | _, _, _, _, _, .ty_sub d₁ d₂, hp, _, σ, _, _, hG, hΔ =>
      .ty_sub (sb_ty d₁ hp σ hG hΔ) (sb_sub d₂ σ hG hΔ)
  | _, _, _, _, _, .ty_claim h, _, _, _, _, _, _, hΔ => .ty_claim (hΔ _ _ _ _ h)
  | _, _, _, _, _, .ty_let_tree _ _ _ _, hp, _, _, _, _, _, _ => False.elim hp
  | _, _, _, _, _, .ty_new_pub _ _ _ _, hp, _, _, _, _, _, _ => False.elim hp
/-- **Ordinary subtyping along a substitution.**  The rule for recursive types has an avoiding
premise under a fresh avoided self: the images of the older variables are typed in avoiding mode
with nothing avoided (`CtxSub.toN`) and weakened under that self (`NCtxSub.consSelf`). -/
def sb_sub : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {S U : Ty s} →
    SSub G₁ Δ₁ S U → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} →
    CtxSub σ G₁ G₂ Δ₂ → ClSub σ Δ₁ Δ₂ → SSub G₂ Δ₂ (S.subst σ) (U.subst σ)
  | _, _, _, _, _, .subtyp_top, _, _, _, _, _, _ => .subtyp_top
  | _, _, _, _, _, .subtyp_bot, _, _, _, _, _, _ => .subtyp_bot
  | _, _, _, _, _, .subtyp_refl, _, _, _, _, _, _ => .subtyp_refl
  | _, _, _, _, _, .subtyp_trans d₁ d₂, _, σ, _, _, hG, hΔ =>
      .subtyp_trans (sb_sub d₁ σ hG hΔ) (sb_sub d₂ σ hG hΔ)
  | _, _, _, _, _, .subtyp_and11, _, _, _, _, _, _ => .subtyp_and11
  | _, _, _, _, _, .subtyp_and12, _, _, _, _, _, _ => .subtyp_and12
  | _, _, _, _, _, .subtyp_and2 d₁ d₂, _, σ, _, _, hG, hΔ =>
      .subtyp_and2 (sb_sub d₁ σ hG hΔ) (sb_sub d₂ σ hG hΔ)
  | _, _, _, _, _, .subtyp_fld d, _, σ, _, _, hG, hΔ => .subtyp_fld (sb_sub d σ hG hΔ)
  | _, _, _, _, _, .subtyp_typ d₁ d₂, _, σ, _, _, hG, hΔ =>
      .subtyp_typ (sb_sub d₁ σ hG hΔ) (sb_sub d₂ σ hG hΔ)
  | _, _, _, _, _, .subtyp_sngl_pq dp dq r, _, σ, _, _, hG, hΔ =>
      .subtyp_sngl_pq (sb_ty dp trivial σ hG hΔ) (sb_ty dq trivial σ hG hΔ) (r.subst σ)
  | _, _, _, _, _, .subtyp_sngl_qp dp dq r, _, σ, _, _, hG, hΔ =>
      .subtyp_sngl_qp (sb_ty dp trivial σ hG hΔ) (sb_ty dq trivial σ hG hΔ) (r.subst σ)
  | _, _, _, _, _, .subtyp_sel2 d, _, σ, _, _, hG, hΔ => .subtyp_sel2 (sb_ty d trivial σ hG hΔ)
  | _, _, _, _, _, .subtyp_sel1 d, _, σ, _, _, hG, hΔ => .subtyp_sel1 (sb_ty d trivial σ hG hΔ)
  | _, _, _, _, _, .subtyp_all d₁ d₂, _, σ, _, _, hG, hΔ =>
      .subtyp_all (sb_sub d₁ σ hG hΔ) (sb_sub d₂ σ.lift (hG.cons _) hΔ.lift)
  | _, _, _, _, _, .subtyp_mu d, _, σ, _, _, hG, hΔ =>
      .subtyp_mu (sb_nsub d σ.lift (hG.toN.consSelf _) hΔ.lift)
end

/-- Ordinary typing of a path, along a substitution. -/
def sb_path {s t : Sig} {G₁ : Ctx s} {Δ₁ : SCl s} {q : Path s} {U : Ty s}
    (d : STy G₁ Δ₁ (.path q) U) (σ : PathSubst s t) {G₂ : Ctx t} {Δ₂ : SCl t}
    (hG : CtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) :
    STy G₂ Δ₂ (.path (q.subst σ)) (U.subst σ) :=
  sb_ty d trivial σ hG hΔ

/-! ## The conditions at the removal of the newest variable -/

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- **Claims, when the removed binder has claims of its own**: an explicit hypothesis on them.
Every claim at a path rooted at the removed variable must be present in the outer environment at
the substituted path, with the substituted bounds.  The older claims need no hypothesis: each is
found at its original path with its original bounds. -/
theorem ClSub.one_cons (Δ : SCl s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    (p : Path s)
    (hN : ∀ (l : Path (s,x)) (A : Label) (L U : Ty (s,x)), unweaken l = none →
      N l A = some (L, U) →
      Δ (l.subst (PathSubst.one p)) A = some (L.substPath p, U.substPath p)) :
    ClSub (PathSubst.one p) (Δ.cons N) Δ := by
  intro l A L U hl
  cases hu : unweaken l with
  | none =>
      have e : (Δ.cons N) l A = N l A := cons_at_new Δ N A hu
      rw [e] at hl
      exact hN l A L U hu hl
  | some l₀ =>
      have e : (Δ.cons N) l A = (Δ l₀ A).map (fun b => (b.1.weaken, b.2.weaken)) :=
        cons_at_old Δ N A hu
      rw [e] at hl
      rw [unweaken_one p l hu]
      cases hc : Δ l₀ A with
      | none =>
          rw [hc] at hl
          cases hl
      | some b =>
          obtain ⟨L₀, U₀⟩ := b
          rw [hc] at hl
          have hLU : (L₀.weaken, U₀.weaken) = (L, U) := Option.some.inj hl
          have hL : L₀.weaken = L := congrArg Prod.fst hLU
          have hU : U₀.weaken = U := congrArg Prod.snd hLU
          rw [← hL, ← hU]
          show some (L₀, U₀) = some (L₀.weaken.substPath p, U₀.weaken.substPath p)
          rw [Ty.weaken_substPath, Ty.weaken_substPath]

/-- **Claims at the removed binder, lifted environment**: no claim is rooted at the removed
variable, and an older claim is found at its original path with its original bounds. -/
theorem ClSub.one (Δ : SCl s) (p : Path s) : ClSub (PathSubst.one p) Δ.lift Δ :=
  ClSub.one_cons Δ (fun _ _ => none) p (fun _ _ _ _ _ h => nomatch h)

/-- **Removal of a variable binder**: the replacement has the declared type. -/
def CtxSub.one_cons {p : Path s} {V : Ty s} (hp : STy G Δ (.path p) V) :
    CtxSub (PathSubst.one p) (G.cons V) G Δ := fun y =>
  match y with
  | .here => retype (Ty.weaken_substPath V p).symm hp
  | .there y' => retype (Ty.weaken_substPath (G.lookup y') p).symm (.ty_var rfl)

/-- **Removal of a self binder**: the replacement has the body opened at itself. -/
def CtxSub.one_self {p : Path s} {T : Ty (s,x)} (hp : STy G Δ (.path p) (T.substPath p)) :
    CtxSub (PathSubst.one p) (G.consSelf T) G Δ := fun y =>
  match y with
  | .here => hp
  | .there y' => retype (Ty.weaken_substPath (G.lookup y') p).symm (.ty_var rfl)

/-- **Removal of a readable variable, in avoiding mode**: the replacement is typed in the target
avoiding mode. -/
def NCtxSub.one_cons {a : Av s} {p : Path s} {V : Ty s} (hp : NPath G Δ a p V) :
    NCtxSub (PathSubst.one p) (G.cons V) a.lift G Δ a := fun y =>
  match y with
  | .here => fun _ => nretype (Ty.weaken_substPath V p).symm hp
  | .there y' => fun hy => nretype (Ty.weaken_substPath (G.lookup y') p).symm (.var hy rfl)

/-- **Removal of a readable self, in avoiding mode.** -/
def NCtxSub.one_self {a : Av s} {p : Path s} {T : Ty (s,x)}
    (hp : NPath G Δ a p (T.substPath p)) :
    NCtxSub (PathSubst.one p) (G.consSelf T) a.lift G Δ a := fun y =>
  match y with
  | .here => fun _ => hp
  | .there y' => fun hy => nretype (Ty.weaken_substPath (G.lookup y') p).symm (.var hy rfl)

/-- **Removal of an avoided variable: no premise on the replacement.**  The source mode reads no
rule at the removed variable. -/
def NCtxSub.one_cons_avoided (a : Av s) (p : Path s) (V : Ty s) :
    NCtxSub (PathSubst.one p) (G.cons V) a.self G Δ a := fun y =>
  match y with
  | .here => fun hy => Bool.noConfusion (hy : true = false)
  | .there y' => fun hy => nretype (Ty.weaken_substPath (G.lookup y') p).symm (.var hy rfl)

/-- **Removal of an avoided self: no premise on the replacement.** -/
def NCtxSub.one_self_avoided (a : Av s) (p : Path s) (T : Ty (s,x)) :
    NCtxSub (PathSubst.one p) (G.consSelf T) a.self G Δ a := fun y =>
  match y with
  | .here => fun hy => Bool.noConfusion (hy : true = false)
  | .there y' => fun hy => nretype (Ty.weaken_substPath (G.lookup y') p).symm (.var hy rfl)

/-! ## Substitution for a variable -/

/-- **Ordinary subtyping, a path for a variable.** -/
def subst_sub {p : Path s} {V : Ty s} {S U : Ty (s,x)} (hp : STy G Δ (.path p) V)
    (d : SSub (G.cons V) Δ.lift S U) : SSub G Δ (S.substPath p) (U.substPath p) :=
  sb_sub d (PathSubst.one p) (CtxSub.one_cons hp) (ClSub.one Δ p)

/-- **Ordinary typing of a path, a path for a variable.** -/
def subst_path {p : Path s} {V : Ty s} {q : Path (s,x)} {U : Ty (s,x)}
    (hp : STy G Δ (.path p) V) (d : STy (G.cons V) Δ.lift (.path q) U) :
    STy G Δ (.path (q.substPath p)) (U.substPath p) :=
  repath (Path.subst_one q p) (sb_path d (PathSubst.one p) (CtxSub.one_cons hp) (ClSub.one Δ p))

/-- **Avoiding-mode subtyping, a path for a readable variable**: the replacement is typed in the
target avoiding mode. -/
def subst_nsub {a : Av s} {p : Path s} {V : Ty s} {S U : Ty (s,x)} (hp : NPath G Δ a p V)
    (d : NSub (G.cons V) Δ.lift a.lift S U) : NSub G Δ a (S.substPath p) (U.substPath p) :=
  sb_nsub d (PathSubst.one p) (NCtxSub.one_cons hp) (ClSub.one Δ p)

/-- **Avoiding-mode path typing, a path for a readable variable.** -/
def subst_npath {a : Av s} {p : Path s} {V : Ty s} {q : Path (s,x)} {U : Ty (s,x)}
    (hp : NPath G Δ a p V) (d : NPath (G.cons V) Δ.lift a.lift q U) :
    NPath G Δ a (q.substPath p) (U.substPath p) :=
  nrepath (Path.subst_one q p)
    (sb_npath d (PathSubst.one p) (NCtxSub.one_cons hp) (ClSub.one Δ p))

/-- **Avoiding-mode subtyping, a path for an avoided variable: no premise on the path.** -/
def subst_avoided_nsub {a : Av s} (p : Path s) {V : Ty s} {S U : Ty (s,x)}
    (d : NSub (G.cons V) Δ.lift a.self S U) : NSub G Δ a (S.substPath p) (U.substPath p) :=
  sb_nsub d (PathSubst.one p) (NCtxSub.one_cons_avoided a p V) (ClSub.one Δ p)

/-- **Avoiding-mode path typing, a path for an avoided variable: no premise on the path.** -/
def subst_avoided_npath {a : Av s} (p : Path s) {V : Ty s} {q : Path (s,x)} {U : Ty (s,x)}
    (d : NPath (G.cons V) Δ.lift a.self q U) :
    NPath G Δ a (q.substPath p) (U.substPath p) :=
  nrepath (Path.subst_one q p)
    (sb_npath d (PathSubst.one p) (NCtxSub.one_cons_avoided a p V) (ClSub.one Δ p))

/-! ## Substitution for a precise self -/

/-- **Ordinary subtyping, a path for a precise self**: the path has the body opened at itself. -/
def subst_self_sub {p : Path s} {T : Ty (s,x)} {S U : Ty (s,x)}
    (hp : STy G Δ (.path p) (T.substPath p)) (d : SSub (G.consSelf T) Δ.lift S U) :
    SSub G Δ (S.substPath p) (U.substPath p) :=
  sb_sub d (PathSubst.one p) (CtxSub.one_self hp) (ClSub.one Δ p)

/-- **Ordinary typing of a path, a path for a precise self.** -/
def subst_self_path {p : Path s} {T : Ty (s,x)} {q : Path (s,x)} {U : Ty (s,x)}
    (hp : STy G Δ (.path p) (T.substPath p)) (d : STy (G.consSelf T) Δ.lift (.path q) U) :
    STy G Δ (.path (q.substPath p)) (U.substPath p) :=
  repath (Path.subst_one q p) (sb_path d (PathSubst.one p) (CtxSub.one_self hp) (ClSub.one Δ p))

/-- **Avoiding-mode subtyping, a path for a readable precise self.** -/
def subst_self_nsub {a : Av s} {p : Path s} {T : Ty (s,x)} {S U : Ty (s,x)}
    (hp : NPath G Δ a p (T.substPath p)) (d : NSub (G.consSelf T) Δ.lift a.lift S U) :
    NSub G Δ a (S.substPath p) (U.substPath p) :=
  sb_nsub d (PathSubst.one p) (NCtxSub.one_self hp) (ClSub.one Δ p)

/-- **Avoiding-mode path typing, a path for a readable precise self.** -/
def subst_self_npath {a : Av s} {p : Path s} {T : Ty (s,x)} {q : Path (s,x)} {U : Ty (s,x)}
    (hp : NPath G Δ a p (T.substPath p)) (d : NPath (G.consSelf T) Δ.lift a.lift q U) :
    NPath G Δ a (q.substPath p) (U.substPath p) :=
  nrepath (Path.subst_one q p)
    (sb_npath d (PathSubst.one p) (NCtxSub.one_self hp) (ClSub.one Δ p))

/-- **Avoiding-mode subtyping, a path for an avoided self: no premise on the path.** -/
def subst_self_avoided_nsub {a : Av s} (p : Path s) {T : Ty (s,x)} {S U : Ty (s,x)}
    (d : NSub (G.consSelf T) Δ.lift a.self S U) : NSub G Δ a (S.substPath p) (U.substPath p) :=
  sb_nsub d (PathSubst.one p) (NCtxSub.one_self_avoided a p T) (ClSub.one Δ p)

/-- **Avoiding-mode path typing, a path for an avoided self: no premise on the path.** -/
def subst_self_avoided_npath {a : Av s} (p : Path s) {T : Ty (s,x)} {q : Path (s,x)}
    {U : Ty (s,x)} (d : NPath (G.consSelf T) Δ.lift a.self q U) :
    NPath G Δ a (q.substPath p) (U.substPath p) :=
  nrepath (Path.subst_one q p)
    (sb_npath d (PathSubst.one p) (NCtxSub.one_self_avoided a p T) (ClSub.one Δ p))

/-! ## The derived rule at a path -/

/-- **A path at `μ(z. T)` is at `μ(z. U)`, from `T <: U` under the precise self.**  The path is
unfolded to `p : T[p]`, the comparison is opened at `p` by `subst_self_sub`, and the accepted
`mu_sub_at_path` concludes.  A statement about typing at a path: it gives no derivation of
`μ(z. T) <: μ(z. U)`. -/
def mu_path_sub {p : Path s} {T U : Ty (s,x)} (h : STy G Δ (.path p) (.mu T))
    (hs : SSub (G.consSelf T) Δ.lift T U) : STy G Δ (.path p) (.mu U) :=
  mu_sub_at_path h (subst_self_sub (.ty_rec_elim h) hs)

/-- The same in avoiding mode, with the self readable in the comparison. -/
def mu_npath_sub {a : Av s} {p : Path s} {T U : Ty (s,x)} (h : NPath G Δ a p (.mu T))
    (hs : NSub (G.consSelf T) Δ.lift a.lift T U) : NPath G Δ a p (.mu U) :=
  .rec_intro (.sub (.rec_elim h) (subst_self_nsub (.rec_elim h) hs))

end

end SrcSubst

import PublicClaim.Control

/-!
# What justification mode reads of the context (GDOT-22, new)

Justification mode has one rule that looks at the context: `J-Root`, for the variable whose level
is the level `n` of the allocation root.  Everything else it knows about the scope comes from the
claim environment.  This file states that as theorems about every derivation.

* `Agree n G G'`: two contexts of one scope declare the same type for every variable of level at
  least `n`.
* `jpathCtx`, `jsubCtx`: **a derivation of justification mode at the level `n` is a derivation in
  any context that agrees from `n` on.**  By recursion on the derivation; only the case of
  `J-Root` uses the hypothesis.
* `treeCtx`, `kidsCtx`: the same for the tree judgment.
* `tree_ctx_irrelevant`: **at the allocation root of a scope, `TreeTy` does not depend on the
  context of that scope**: `TreeTy s.length G Δ T ds M` gives `TreeTy s.length G' Δ T ds M` for
  every context `G'` of `s`.  Every variable of `s` is below the level `s.length`.

So whether a tree fits a literal is decided by the literal, the tree and **the claim
environment**.  The declared type of an older variable, precise or public, does not enter.  In
particular (`control_tree_any_ctx`, `control_tree_no_ctx`): for the downstream literal of the
control, the tree `B : ⊤..⊤` fits in an environment with the claim `o.n.A : ⊤..⊤` whatever the
context says about `o`, and fits in no context when the environment is claim-free.

This is a statement about `JPath`, `JSub` and `TreeTy`.  The ordinary judgment `STy` reads every
variable; the definitions of a literal, the continuation of a `let` and the third premise of
`ty_new_pub` are typed in it.
-/

namespace PublicClaim

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Repl)
open SealSource

/-- The two contexts declare the same type for every variable of level at least `n`. -/
def Agree {s : Sig} (n : Nat) (G G' : Ctx s) : Prop :=
  ∀ y : BVar s .var, n ≤ level y → G.lookup y = G'.lookup y

/-- Under a self at the same body. -/
theorem Agree.consSelf {s : Sig} {n : Nat} {G G' : Ctx s} (h : Agree n G G') (T : Ty (s,x)) :
    Agree n (G.consSelf T) (G'.consSelf T) := by
  intro y hy
  cases y with
  | here => rfl
  | there y' =>
      show (G.lookup y').weaken = (G'.lookup y').weaken
      rw [h y' hy]

/-- Two contexts of a scope agree from the length of the scope on: no variable is that high. -/
theorem Agree.top {s : Sig} (G G' : Ctx s) : Agree s.length G G' :=
  fun y hy => absurd (level_lt y) (Nat.not_lt.mpr hy)

mutual
/-- **A path typing of justification mode, in a context that agrees from `n` on.** -/
def jpathCtx {s : Sig} {n : Nat} {G G' : Ctx s} {Δ : SCl s} (hG : Agree n G G') {p : Path s}
    {T : Ty s} : JPath n G Δ p T → JPath n G' Δ p T
  | .root hy h => .root hy ((hG _ (Nat.le_of_eq hy.symm)).symm.trans h)
  | .claim h hlt => .claim h hlt
  | .new_elim d => .new_elim (jpathCtx hG d)
  | .rcd_intro d => .rcd_intro (jpathCtx hG d)
  | .sngl d₁ d₂ => .sngl (jpathCtx hG d₁) (jpathCtx hG d₂)
  | .path_elim d₁ d₂ => .path_elim (jpathCtx hG d₁) (jpathCtx hG d₂)
  | .rec_intro d => .rec_intro (jpathCtx hG d)
  | .rec_elim d => .rec_elim (jpathCtx hG d)
  | .and_intro d₁ d₂ => .and_intro (jpathCtx hG d₁) (jpathCtx hG d₂)
  | .sub d e => .sub (jpathCtx hG d) (jsubCtx hG e)
/-- **A subtyping of justification mode, in a context that agrees from `n` on.** -/
def jsubCtx {s : Sig} {n : Nat} {G G' : Ctx s} {Δ : SCl s} (hG : Agree n G G') {S T : Ty s} :
    JSub n G Δ S T → JSub n G' Δ S T
  | .top => .top
  | .bot => .bot
  | .refl => .refl
  | .trans d₁ d₂ => .trans (jsubCtx hG d₁) (jsubCtx hG d₂)
  | .and11 => .and11
  | .and12 => .and12
  | .and2 d₁ d₂ => .and2 (jsubCtx hG d₁) (jsubCtx hG d₂)
  | .fld d => .fld (jsubCtx hG d)
  | .typ d₁ d₂ => .typ (jsubCtx hG d₁) (jsubCtx hG d₂)
  | .sngl_pq dp dq r => .sngl_pq (jpathCtx hG dp) (jpathCtx hG dq) r
  | .sngl_qp dp dq r => .sngl_qp (jpathCtx hG dp) (jpathCtx hG dq) r
  | .sel2 d => .sel2 (jpathCtx hG d)
  | .sel1 d hlt => .sel1 (jpathCtx hG d) hlt
  | .inj h => .inj h
end

mutual
/-- **The tree judgment, in a context that agrees from `n` on.** -/
def treeCtx {n : Nat} : {s : Sig} → {G G' : Ctx s} → {Δ : SCl s} → {T : Ty (s,x)} →
    {ds : Defs (s,x)} → {M : STree s} → Agree n G G' → TreeTy n G Δ T ds M → TreeTy n G' Δ T ds M
  | _, _, _, _, _, _, _, hG, .node hdef hnd hlo hup hk =>
      .node hdef hnd (fun e he => jsubCtx (hG.consSelf _) (hlo e he))
        (fun e he => jsubCtx (hG.consSelf _) (hup e he)) (kidsCtx (hG.consSelf _) hk)
def kidsCtx {n : Nat} : {t : Sig} → {G G' : Ctx t} → {Δ : SCl t} → {ds : Defs t} →
    {ks : STrees t} → Agree n G G' → KidsTy n G Δ ds ks → KidsTy n G' Δ ds ks
  | _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, hG, .cons dk hget dM => .cons (kidsCtx hG dk) hget (treeCtx hG dM)
end

/-- **At the allocation root of a scope the tree judgment does not depend on the context.** -/
theorem tree_ctx_irrelevant {s : Sig} {G : Ctx s} (G' : Ctx s) {Δ : SCl s} {T : Ty (s,x)}
    {ds : Defs (s,x)} {M : STree s} (d : TreeTy s.length G Δ T ds M) :
    Nonempty (TreeTy s.length G' Δ T ds M) :=
  ⟨treeCtx (Agree.top G G') d⟩

/-- The lower obligation of a root declaration, likewise. -/
theorem jsub_ctx_irrelevant {s : Sig} {G : Ctx s} (G' : Ctx s) {Δ : SCl (s,x)} {T : Ty (s,x)}
    {S U : Ty (s,x)} (d : JSub s.length (G.consSelf T) Δ S U) :
    Nonempty (JSub s.length (G'.consSelf T) Δ S U) :=
  ⟨jsubCtx ((Agree.top G G').consSelf T) d⟩

namespace Control

open LocSeals.Witness (LA lm ln C1 To)

/-- **With the claim, the proposed tree of the control fits in every context**: whatever type
`o` is declared at. -/
theorem control_tree_any_ctx {s : Sig} (G : Ctx (s,x)) {Δ : SCl (s,x)}
    (h : Δ on1 LA = some (.top, .top)) :
    Nonempty (TreeTy (s,x).length G Δ Dz bDefs MB) := ⟨tree_with_claim G h⟩

/-- **Claim-free, it fits in no context**: no type declared for `o`, public or precise, helps. -/
theorem control_tree_no_ctx {s : Sig} (G : Ctx (s,x)) {Δ : SCl (s,x)} (hΔ : NoClaims Δ) :
    ¬ Nonempty (TreeTy (s,x).length G Δ Dz bDefs MB) :=
  fun ⟨d⟩ => tree_rejected_claim_free hΔ d

end Control

end PublicClaim

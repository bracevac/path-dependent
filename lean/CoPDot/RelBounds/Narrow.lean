import RelBounds.Counter

/-!
# A weaker claim does not keep the trees of a continuation (GDOT-23, new)

A check on the third candidate statement of `relative-seal-bounds.md`: replacing a claim by one
with a bound that is only *ordinarily* entailed does not preserve a continuation as it stands,
when the continuation allocates another sealed literal.

`p` is an older path with a claim at the member `B₁`; `r.C` is an older selection.  Two
environments that differ in the lower bound of that one claim:

```text
intended:   p.B₁ : ⊤..⊤
relative:   p.B₁ : r.C..⊤
```

The continuation allocates the literal of `RelBounds/Counter.lean` with the tree
`B : ⊥..p.B₁ as ⊤`, whose upper obligation is `⊤ <: p.B₁`.

* `narrow_fits`: with the intended claim the tree fits (`cex_fits`).
* `narrow_rejected`: **with the relative claim it fits no derivation of `TreeTy`**, in every
  outer context.  By the model, with both `p.B₁` and `r.C` interpreted as the empty set
  (`ρ₂`, `valid_two`).

The outer context is arbitrary, so it may declare `r` at a public type for which `⊤ <: r.C` is
derivable in ordinary mode.  The relative claim then entails the intended one **in ordinary
mode**, and the tree premise of the continuation is lost all the same: it is a premise of
justification mode, which does not read the context.

So a theorem that replaces claims by ordinarily entailed ones under arbitrary continuations
has to rebuild the trees of the continuation, or exclude continuations with trees.  This project
states no such theorem.  This file does not say that the continuation is untypable with the
relative claim: its literal is an ordinary literal, and other trees fit.
-/

namespace RelBounds.Narrow

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open PublicClaim
open PublicClaim.Control (LB)
open RelBounds.Counter (T0 ds0 M0 qA cex_fits unweaken_succ)

variable {s : Sig}

/-- The environment with one claim: `p.B₁ : L..U`. -/
def oneClaim (p : Path s) (B₁ : Label) (b : Ty s × Ty s) : SCl s :=
  fun l A => if l = p ∧ A = B₁ then some b else none

theorem oneClaim_at (p : Path s) (B₁ : Label) (b : Ty s × Ty s) :
    oneClaim p B₁ b p B₁ = some b := if_pos ⟨rfl, rfl⟩

/-- **With the intended claim `p.B₁ : ⊤..⊤` the tree of the continuation fits.** -/
def narrow_fits (G : Ctx s) (p : Path s) (B₁ : Label) :
    TreeTy s.length G (oneClaim p B₁ (.top, .top)) T0 ds0 (M0 p B₁) :=
  cex_fits G (oneClaim_at p B₁ (.top, .top))

/-- **The assignment**: `p.B₁` and `r.C` are the empty set; every other selection is all
paths. -/
def ρ₂ (p : Path s) (B₁ : Label) (r : Path s) (C : Label) : Asg (s,x) :=
  fun l A _ => ¬ ((l = p.rename Rename.succ ∧ A = B₁) ∨ (l = r.rename Rename.succ ∧ A = C))

/-- The axioms of justification mode hold in that model, for the environment whose one claim is
`p.B₁ : r.C..⊤`. -/
theorem valid_two {G : Ctx s} (p : Path s) {B₁ : Label} (r : Path s) {C : Label}
    (hB : B₁ ≠ LB) (hC : C ≠ LB) :
    Valid s.length (G.consSelf T0)
      ((oneClaim p B₁ (.sel r C, .top)).cons (claims (M0 p B₁).flat)) (ρ₂ p B₁ r C) where
  root := by
    intro y hy
    cases level_here_only hy
    refine interp_typ.mpr ⟨fun _ _ hc => ?_, fun hlt => absurd hlt (Nat.lt_irrefl _)⟩
    rcases hc with hc | hc
    · exact hB hc.2.symm
    · exact hC hc.2.symm
  claim := by
    intro l A' L' U' h
    have h' := h
    unfold SCl.cons at h'
    cases hu : unweaken l with
    | some l₀ =>
        rw [hu] at h'
        have h'' : (oneClaim p B₁ (.sel r C, .top) l₀ A').map
            (fun b => (b.1.weaken, b.2.weaken)) = some (L', U') := h'
        unfold oneClaim at h''
        by_cases hk : l₀ = p ∧ A' = B₁
        · rw [if_pos hk] at h''
          cases h''
          -- the claim `p.B₁ : r.C..⊤`, weakened: its lower bound is empty in the model
          refine ⟨fun q hq => ?_, fun _ _ _ => interp_top⟩
          exact ((interp_sel.mp hq) (Or.inr ⟨rfl, rfl⟩)).elim
        · rw [if_neg hk] at h''
          cases h''
    | none =>
        rw [hu] at h'
        have h'' : (if (Path.var .here : Path (s,x)) = l ∧ LB = A' then
            some ((Ty.bot : Ty (s,x)), qA p B₁) else none) = some (L', U') := h'
        by_cases hk : (Path.var .here : Path (s,x)) = l ∧ LB = A'
        · rw [if_pos hk] at h''
          cases h''
          obtain ⟨rfl, rfl⟩ := hk
          exact ⟨fun _ hq => (interp_bot hq).elim, fun hlt => absurd hlt (Nat.lt_irrefl _)⟩
        · rw [if_neg hk] at h''
          cases h''

/-- **With the relative claim `p.B₁ : r.C..⊤` the tree fits no derivation of `TreeTy`**, in any
outer context. -/
theorem narrow_rejected {G : Ctx s} (p : Path s) {B₁ : Label} (r : Path s) {C : Label}
    (hB : B₁ ≠ LB) (hC : C ≠ LB) :
    ¬ Nonempty (TreeTy s.length G (oneClaim p B₁ (.sel r C, .top)) T0 ds0 (M0 p B₁)) := by
  rintro ⟨d⟩
  cases d with
  | node _ _ _ hup _ =>
      exact no_jsub (valid_two (G := G) p r hB hC) (q := .var .here) interp_top
        (fun h => (interp_sel.mp h) (Or.inl ⟨rfl, rfl⟩))
        ⟨hup _ (List.mem_singleton.mpr rfl)⟩

end RelBounds.Narrow

import LocSeals.Finite

/-!
# Opening a sealed self at a path (GDOT-13, new)

A seal of a literal is checked under the self binder of the literal.  When the literal is at a
path `Q.path` of the store, the self is replaced by evidence `Q` for that path: the substitution
`[w := Q]`, `ESub.one Q`.  For a root literal `Q` is `unfold (var x)` and the path is a variable.
For a nested literal the path is a field path.

Four statements, with separate hypotheses.

* `sealSub_one_open`, **the anchor-preserving contract**.  `[w := Q]` is a seal substitution from
  the table `consTab Ξ N` (the seals `N` at paths rooted at the self, the seals of `Ξ` weakened)
  into `Ξ`, when `Q` is backed and every entry of `N` has its image in `Ξ`: at the image of its
  anchor, with the substituted bounds.  The image of the self variable is `Q.path`, which need
  not be a variable.
* `backed_open_at`: so a coercion backed under the self is backed after the opening.
* `seal_open_at`: its typing, by the accepted substitution theorem at `SubTyped.oneSelf`.  The
  hypothesis is the typing of `Q` at the opened annotation.
* `below_open_at`, **the rank**.  Two conditions, neither of which follows from typing or
  backing: the bound `n` is not above the level of the self, so the coercion does not fetch or
  project at a path rooted at its own self; and the image `Q` is itself below `n`.
  `Witness.lean` has typed and backed evidence for the nested path that breaks the second
  condition and loses the rank (`open_image_matters`).

Not here: a static rule that checks a nested seal under its self and the selves that enclose it.
The opening of an enclosing self sends that self to the same allocation root, so a comparison of
levels between the two binders is not kept; `below_open_at` is about one opening and one bound.
-/

namespace LocSeals

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv)
open CoPDotAnn (PEv Co PTy CTy ESub)
open CoPDotEval
open SealPaths
open CoPDotStore (SubTyped.oneSelf)

/-- **The opening of a sealed self is an anchor-preserving seal substitution.** -/
theorem sealSub_one_open (Ξ : SealTab s) {N : Path (s,x) → Label → Option (MemSeal (s,x))}
    {Q : PEv s} (hQ : Q.Backed Ξ)
    (hN : ∀ l A m, l.root = .here → N l A = some m →
      ∃ m', Ξ (l.subst (ESub.one Q).paths) A = some m' ∧
        m'.L = m.L.subst (ESub.one Q).paths ∧ m'.U = m.U.subst (ESub.one Q).paths) :
    SealSub (ESub.one Q) (consTab Ξ N) Ξ where
  anchor := by
    intro l A m hm
    rcases consTab_cases hm with ⟨hr, hN'⟩ | ⟨l₀, m₀, el, h₀, e⟩
    · exact hN l A m hr hN'
    · subst el; subst e
      refine ⟨m₀, ?_, ?_, ?_⟩
      · rw [ESub.one_paths, Paths.FCdot.Path.subst_one]
        have e := Paths.FCdot.Path.weaken_substPath l₀ Q.path
        rw [show (l₀.rename Rename.succ).substPath Q.path = l₀ from e]
        exact h₀
      · show m₀.L = (m₀.L.rename Rename.succ).subst (ESub.one Q).paths
        rw [ESub.one_paths]
        exact (PDot.Source.Ty.weaken_substPath m₀.L Q.path).symm
      · show m₀.U = (m₀.U.rename Rename.succ).subst (ESub.one Q).paths
        rw [ESub.one_paths]
        exact (PDot.Source.Ty.weaken_substPath m₀.U Q.path).symm
  img := by
    intro y
    cases y with
    | here => exact hQ
    | there y => exact trivial

/-- **Backing of a seal opened at a path.** -/
theorem backed_open_at (Ξ : SealTab s) {N : Path (s,x) → Label → Option (MemSeal (s,x))}
    {Q : PEv s} (hQ : Q.Backed Ξ)
    (hN : ∀ l A m, l.root = .here → N l A = some m →
      ∃ m', Ξ (l.subst (ESub.one Q).paths) A = some m' ∧
        m'.L = m.L.subst (ESub.one Q).paths ∧ m'.U = m.U.subst (ESub.one Q).paths)
    {c : Co (s,x)} (h : c.Backed (consTab Ξ N)) : (c.esubst (ESub.one Q)).Backed Ξ :=
  backed_esubst_co c (sealSub_one_open Ξ hQ hN) h

/-- **Typing of a seal opened at a path.**  A coercion typed under the self binder of a literal
annotated `T` is typed over the context, at the types opened at the path of `Q`, when `Q` is
evidence for that path at the opened annotation. -/
theorem seal_open_at {Γ : Ctx s} {T : Ty (s,x)} {Q : PEv s}
    (hQ : PTy (Joinable Γ) Γ Q (T.substPath Q.path)) {c : Co (s,x)} {L V : Ty (s,x)}
    (h : CTy (Joinable Γ).lift (Γ.consSelf T) c L V) :
    CTy (Joinable Γ) Γ (c.esubst (ESub.one Q)) (L.substPath Q.path) (V.substPath Q.path) := by
  have h' := h.esubst (SubTyped.oneSelf (fun p => ⟨p, .refl _, .refl _⟩) hQ)
  rw [ESub.one_paths] at h'
  exact h'

/-- **Rank of a seal opened at a path.**  The bound is not above the level of the self, and the
image of the self is below the bound.  Both are hypotheses. -/
theorem below_open_at {n : Nat} (hn : n ≤ s.length) {Q : PEv s} (hQ : evBelow n Q)
    {c : Co (s,x)} (h : coBelow n c) : coBelow n (c.esubst (ESub.one Q)) := by
  refine coBelow_esubst_occ c (ESub.one Q) ?_ ?_ h
  · intro y
    cases y with
    | here => exact .inr hQ
    | there y => exact .inr trivial
  · intro p hp
    rw [ESub.one_paths, Paths.FCdot.Path.subst_one]
    rcases Paths.FCdot.Path.root_here_or_weaken p with hr | ⟨p₀, rfl⟩
    · rw [hr] at hp
      exact absurd hp (Nat.not_lt.mpr hn)
    · rw [Paths.FCdot.Path.weaken_substPath]
      have e : lvl (p₀.weaken (k := .var)).root = lvl p₀.root := lvl_root_weaken p₀
      rw [e] at hp
      exact hp

end LocSeals

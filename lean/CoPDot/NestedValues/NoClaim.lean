import SealSource.Elab

/-!
# Claim environments without a claim (GDOT-18, new)

`NoClaims Δ`: the environment has no entry, at any path.  The empty environment has none, and
`SCl.lift` keeps that: the environment of the continuation of ordinary `let`s, of function
bodies and of the bodies of unsealed literals, below no claim, has no claim.

`NoClaims.matches`: every seal table matches such an environment.  So the annotation of a
derivation in it is backed by every table.
-/

namespace SealSource

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Ctx)
open CoPDotEval (SealTab)

/-- The environment has no claim. -/
def NoClaims {s : Sig} (Δ : SCl s) : Prop := ∀ l A, Δ l A = none

theorem NoClaims.empty {s : Sig} : NoClaims (SCl.empty : SCl s) := fun _ _ => rfl

/-- **Lifting adds no claim.** -/
theorem NoClaims.lift {s : Sig} {Δ : SCl s} (h : NoClaims Δ) : NoClaims Δ.lift := by
  intro l A
  show (match unweaken l with
    | none => none
    | some l₀ => (Δ l₀ A).map (fun b => (b.1.weaken, b.2.weaken))) = none
  cases unweaken l with
  | none => rfl
  | some l₀ =>
      show (Δ l₀ A).map (fun b => (b.1.weaken, b.2.weaken)) = none
      rw [h l₀ A]
      rfl

/-- **Every table matches an environment without a claim.** -/
theorem NoClaims.matches {s : Sig} {Δ : SCl s} (h : NoClaims Δ) (Ξ : SealTab s) : Matches Δ Ξ := by
  intro l A L U e
  rw [h l A] at e
  cases e

end SealSource

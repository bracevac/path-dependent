import OpenedFragment.Clause

/-!
# The two motivating instances, from the source side (GDOT-36, new)

**The reduct of the closed caller** (`OpenedPilot/Instance.lean`, accepted).

* `red_opened_tf`: the accepted derivation `red_opened` of the opened definitions of the reduct
  has no tree introduction.  It uses the claim for `o.B` (`ty_claim`); the tree that supplies
  that claim was introduced outside, at the `let` of `o`.
* `red_clause_src`: **its `Clause`, by the general theorem.**  No annotation is supplied: the
  hand-written `DOo` and `DOo_noS` of GDOT-35 are not used.
* `red_plit_tf`, `red_lit_src`: the enclosing literal, the exact `reduct` in `Gh; Δh`, has an
  annotation typed at its precise recursive type, erasing exactly, backed by every table that
  matches `Δh`.  The annotation is the one the general theorem gives; it is not identified with
  `redA`.
* `red_gain`: **what the fragment has that the pDOT premise has not.**  The derivation is in the
  fragment; the pinned pDOT judgment has no derivation of the same opened sequent; the reduct
  has no typing in the accepted source judgment.

**The two derivations of one sequent** (`OpenedPilot/Counter.lean`, accepted).

* `ctr_src_plain_tf`: the derivation with an ordinary `let` has no tree introduction.
* `ctr_src_not_tf`: the derivation with `ty_let_tree` has one.
* `ctr_clause_src`: the `Clause` of that stored literal, by the general theorem from
  `ctr_src_plain`.
* `tf_is_of_the_derivation`: **the predicate is a property of the derivation and not of the
  sequent**: one sequent, two derivations, one in the fragment and one outside.
-/

namespace OpenedFragment

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs DefsTy)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval (SealTab MemSeal)
open SelfAlloc (lg)
open TermSubst (zg)
open SubstBoundary (WrAt dnr TrrAt)
open SealSource
open ReachSubst
open ReachElab
open OpenedPilot

/-! ## The reduct of the closed caller -/

/-- **The opened premise of the reduct has no tree introduction.** -/
theorem red_opened_tf : defsTF red_opened :=
  ⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩

/-- **The elaboration obligation at the reduct, by the general theorem.** -/
theorem red_clause_src :
    Clause (Gh.consSelf (TrrAt o5)) Δh.lift (.var .here)
      (.trm lg (.defv (.new (WrAt (o5 (t := ([] : Sig)))) dnr))) (.trm lg (.mu (WrAt o5))) :=
  fragment_clause rfl red_opened red_opened_tf

/-- The pilot derivation of the reduct is in the restriction. -/
theorem red_plit_tf : plitTF red_plit := red_opened_tf

/-- **The exact reduct has an annotation**, by the general theorem: typed at its precise
recursive type in `Gh`, erasing exactly, backed by every table that matches `Δh`. -/
theorem red_lit_src (J : PRel ((([] : Sig),x),x)) :
    ∃ a : ATm ((([] : Sig),x),x), TTy J Gh a (.mu (TrrAt o5)) ∧ a.erase = reduct ∧
      ∀ Ξ, Matches Δh Ξ → a.Backed Ξ :=
  plit_elab red_plit red_plit_tf J

/-- **The gain over the pDOT premise.**  The derivation of the opened premise is in the
fragment; the pinned pDOT judgment has no derivation of that sequent; the reduct has no typing
in the accepted source judgment. -/
theorem red_gain :
    defsTF red_opened ∧
      (DefsTy (Gh.consSelf (TrrAt o5)) zg (dnr.substPath zg)
        ((WrAt (o5 (t := ([] : Sig)))).substPath zg) → False) ∧
      ∀ T : Ty ((([] : Sig),x),x), ¬ Nonempty (STy Gh Δh reduct T) :=
  ⟨red_opened_tf, opened_not_pdot, reached_not_typed⟩

/-! ## Two derivations of one sequent -/

variable {t : Sig}

/-- The derivation with an ordinary `let` has no tree introduction. -/
theorem ctr_src_plain_tf (G : Ctx (t,x)) (Δ : SCl (t,x)) : defsTF (ctr_src_plain G Δ) :=
  ⟨trivial, trivial, trivial⟩

/-- The derivation with `ty_let_tree` has one. -/
theorem ctr_src_not_tf (G : Ctx (t,x)) (Δ : SCl (t,x)) : ¬ defsTF (ctr_src G Δ) :=
  fun h => h.2

/-- **The elaboration obligation of the stored literal of the counterexample, by the
general theorem**, from the derivation with an ordinary `let`. -/
theorem ctr_clause_src (G : Ctx (t,x)) (Δ : SCl (t,x)) :
    Clause G Δ (.var .here) (.trm lg (.defv (.new Tk dk))) (.trm lg (.mu Tk)) :=
  fragment_clause rfl (ctr_src_plain G Δ) (ctr_src_plain_tf G Δ)

/-- **A property of the derivation, not of the sequent**: one sequent has a derivation in the
fragment and a derivation outside it. -/
theorem tf_is_of_the_derivation (G : Ctx (t,x)) (Δ : SCl (t,x)) :
    ∃ d₁ d₂ : SDefs G Δ zg ((dk (t := t)).substPath zg) ((Tk (u := (t,x))).substPath zg),
      defsTF d₁ ∧ ¬ defsTF d₂ :=
  ⟨ctr_src_plain G Δ, ctr_src G Δ, ctr_src_plain_tf G Δ, ctr_src_not_tf G Δ⟩

end OpenedFragment

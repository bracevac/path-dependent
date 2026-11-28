import OpenedPilot.Counter

/-!
# The exact reduct of the closed caller, in the pilot (GDOT-35, new)

The reverse literal at `o` in the context and claim environment of the call of GDOT-33:
`Gh = o : O, h : …` and `Δh`, the claim `o.B : ⊤..⊤` lifted.  `dnr`, `WrAt`, both methods, the
path `zg` and every annotation are the accepted ones.

* `red_opened`: **the opened definitions in the accepted extended judgment**, under the
  enclosing self added to `Gh`, with the lifted `Δh`.  The method `a` uses the claim for `o.B`
  (`ty_claim`); `o` keeps its type `O`.  The pinned pDOT judgment has no derivation of this
  sequent (`opened_not_pdot`, accepted).
* `red_pdef`, `red_plit`: **the stored literal and the enclosing literal in the pilot.**
* `DOo`: the annotation of the opened definitions with the claim as evidence (the term of
  GDOT-34, `opened_annotated`).  `DOo_noS`: it has no sealed literal term.  `DOo_backed`: it is
  backed by every table that matches the lifted `Δh`.
* `red_clause`: **the elaboration obligation of the pilot rule holds at this instance**, by the
  lemma for annotations with no sealed literal term.
* `red_lit_elab`: the enclosing literal has an annotation typed at the precise recursive type,
  with exact erasure, backed by every table that matches `Δh`.
* `stored_is_reskel_o`, `red_built_is_redA`: **the annotation that the construction builds is
  the term `redA` of the accepted run**: its stored body is the re-skeleton of `DOo`.
  `redA_uniform`: `redA` is backed by every table that matches `Δh`.
* `red_subst_case`: **the local substitution case at this instance**: the pilot conclusion for
  the stored literal at `o`, from the opened premise at `o` as induction hypothesis, by
  `pilot_subst` along the substitution of `o` for the parameter of the function.
* `pilot_buys`: the reduct is derivable in the pilot and has a typed, exactly erasing, uniformly
  backed annotation, and it has no derivation in the accepted source judgment.

This is one instance.  The general clause for the pilot rule is not proved, and
`OpenedPilot/Counter.lean` shows that the construction used here fails for another premise.
-/

namespace OpenedPilot

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval (SealTab MemSeal SealRen backed_rename_ev)
open SealStore
open RuleAudit (lf)
open SrcWeaken (la)
open SelfAlloc (lg lB)
open TermSubst (lC TB x4 zg)
open SubstBoundary (WrAt dnr TrrAt drrAt)
open SealSource
open ReachSubst
open ReachElab

/-! ## The source side -/

/-- **The opened definitions of the reduct, in the accepted extended judgment.**  `f` is the
identity at `z.g.C`; `a` uses the claim `o.B : ⊤..⊤`. -/
def red_opened :
    SDefs (Gh.consSelf (TrrAt o5)) Δh.lift zg (dnr.substPath zg)
      ((WrAt (o5 (t := ([] : Sig)))).substPath zg) :=
  .ty_defs_cons
    (.ty_defs_cons (.ty_defs_one .ty_def_typ)
      (.ty_def_all (.ty_all_intro (.ty_var rfl))) rfl)
    (.ty_def_all
      (.ty_all_intro
        (.ty_sub (.ty_var rfl)
          (.subtyp_trans .subtyp_top
            (.subtyp_sel2 (T := .top) (.ty_claim (U := .top) rfl))))))
    rfl

/-- **The stored literal, by the pilot rule.** -/
def red_pdef :
    PDef (Gh.consSelf (TrrAt o5)) Δh.lift (.var .here)
      (.trm lg (.defv (.new (WrAt (o5 (t := ([] : Sig)))) dnr))) (.trm lg (.mu (WrAt o5))) :=
  .opened rfl red_opened

/-- **The exact reduct, in the pilot**, at its precise recursive type. -/
def red_plit : PLit Gh Δh reduct (.mu (TrrAt o5)) := .lit red_pdef

/-! ## The annotated side -/

/-- The annotation of the opened definitions, with the claim as the evidence of `a`. -/
abbrev DOo : ADefs (((([] : Sig),x),x),x) := (dnAt Eo).esubst (ESub.one Pz)

/-- It has no sealed literal term. -/
theorem DOo_noS : defsNoS DOo := ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩

/-- **It is backed by every table that matches the claim environment of the premise.** -/
theorem DOo_backed (Ξ : SealTab (((([] : Sig),x),x),x)) (hΞ : Matches Δh.lift Ξ) :
    DOo.Backed Ξ := by
  obtain ⟨m, hm, hL, hU⟩ := hΞ (.var (.there (.there .here))) lB .top .top rfl
  have hq : (PEv.sld (.var (.there (.there .here))) lB .top .top :
      PEv (((([] : Sig),x),x),x)).Backed Ξ := ⟨m, hm, hL, hU⟩
  exact ⟨⟨⟨trivial, trivial⟩, trivial, trivial⟩,
    ⟨trivial, trivial, backed_rename_ev _ (SealRen.succ Ξ) hq⟩, trivial⟩

/-- **The elaboration obligation of the pilot rule holds at this instance.** -/
theorem red_clause :
    Clause (Gh.consSelf (TrrAt o5)) Δh.lift (.var .here)
      (.trm lg (.defv (.new (WrAt (o5 (t := ([] : Sig)))) dnr))) (.trm lg (.mu (WrAt o5))) :=
  fun J _ _ _ hR hr hc hRp hcp =>
    pilot_def_noS rfl hR hr hc hRp hcp (opened_annotated J Gh) opened_erase DOo_noS DOo_backed

/-- **The enclosing literal has an annotation**: typed at the precise recursive type, erasing
exactly to the reduct, backed by every table that matches `Δh`. -/
theorem red_lit_elab (J : PRel ((([] : Sig),x),x)) :
    ∃ a : ATm ((([] : Sig),x),x), TTy J Gh a (.mu (TrrAt o5)) ∧ a.erase = reduct ∧
      ∀ Ξ, Matches Δh Ξ → a.Backed Ξ :=
  plit_of_clause J red_clause

/-- The stored body of `redA` is the re-skeleton of the opened annotation over the source
body. -/
theorem stored_is_reskel_o : dnAt Eo = ADefs.reskelSelf dnr DOo := rfl

/-- **The annotation that the construction builds is the term of the accepted run.** -/
theorem red_built_is_redA :
    ATm.val (.new (TrrAt o5)
      (.cons .nil (.new lg (WrAt (o5 (t := ([] : Sig)))) (ADefs.reskelSelf dnr DOo) Pz))) .id
      = redA := rfl

/-- **`redA` is backed by every table that matches `Δh`.** -/
theorem redA_uniform (Ξ : SealTab ((([] : Sig),x),x)) (hΞ : Matches Δh Ξ) : redA.Backed Ξ :=
  ⟨⟨trivial, reskelSelf_backed dnr DOo DOo_noS (DOo_backed _ hΞ.lift), trivial, trivial⟩,
    trivial⟩

/-! ## The local substitution case, at this instance -/

/-- **The pilot conclusion at `o` from the transported opened premise.**  The substitution is
`o` for the parameter `x` of the function, under the enclosing self; the induction hypothesis is
the opened premise at `o`, `red_opened`. -/
def red_subst_case :
    PDef (Gh.consSelf (TrrAt o5)) Δh.lift (.var .here)
      (.trm lg (.defv (.new (WrAt (o5 (t := ([] : Sig)))) dnr))) (.trm lg (.mu (WrAt o5))) :=
  pilot_subst (r := .var .here) (b := lg) (T := WrAt (x4 (t := ((([] : Sig),x),x)))) (ds := dnr)
    (PathSubst.one (Path.var (.there .here))).lift rfl red_opened

/-! ## What the pilot gives at this instance -/

/-- **In the pilot and not in the accepted source judgment.**  The reduct has a pilot
derivation; it has an annotation typed at its precise type, erasing exactly, backed by every
matching table; and it has no derivation in the accepted source judgment, at any type. -/
theorem pilot_buys :
    Nonempty (PLit Gh Δh reduct (.mu (TrrAt o5))) ∧
      (∀ J : PRel ((([] : Sig),x),x), ∃ a : ATm ((([] : Sig),x),x),
        TTy J Gh a (.mu (TrrAt o5)) ∧ a.erase = reduct ∧ ∀ Ξ, Matches Δh Ξ → a.Backed Ξ) ∧
      ∀ T : Ty ((([] : Sig),x),x), ¬ Nonempty (STy Gh Δh reduct T) :=
  ⟨⟨red_plit⟩, red_lit_elab, reached_not_typed⟩

end OpenedPilot

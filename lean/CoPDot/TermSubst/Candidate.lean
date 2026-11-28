import TermSubst.Checks

/-!
# The substituted candidate has a derivation (GDOT-31-R1, new)

`TermSubst/Checks.lean` has a literal `cand_lit` whose stored literal is typed by the opened rule,
and shows that at `x := o`, `o` typed only by a claim, its derivation is outside both
substitution theorems (`cand_outside`).  This module shows that **the substituted sequent has a
derivation**.  The construction is the one of Codex's audit of GDOT-31, adapted.

The stored literal has the type
`{C : w.C..w.C} ∧ {f : ∀(u : w.C) z.g.C} ∧ {a : ∀(u : ⊤) o.B}`.  Under a fresh self `w` the
method `f` needs the comparison `w.C <: z.g.C`, between the self of the stored literal and its
path.  The derivation gets it from **an interface tree of the enclosing literal**:

* `candChild`: the tree of the stored literal, one declaration `C : ⊤..⊤`, for the member
  defined as `w.C`.  `candRoot`: the tree of the enclosing literal: no declaration, one child at
  the field `g`.
* `cand_child_fits`, `cand_root_fits`: the tree fits, at the boundary of the root.  The lower
  bound `⊤ <: w.C` is `JSub.inj` at the child's own claim; the upper bound is `JSub.top`.
* `cand_root_claim`: the flattened tree has the claim `z.g.C : ⊤..⊤` at the root self.
* `cand_self_path`: **the comparison under the fresh self and the parameter**,
  `w.C <: ⊤ <: z.g.C`, the second step by that claim.
* `cand_fresh_defs`: the definitions of the enclosing literal, the stored literal by the rule
  under a fresh self, with the claims of the tree.  The method `a` uses the outer claim
  `o.B : ⊤..⊤`.
* `cand_at_claim`: the literal at its precise recursive type, by `ty_new_tree`.  The annotation,
  the definition `C = w.C`, both method bodies, the outer context and the outer claim environment
  are the ones of the substituted candidate.
* `cand_substPath`: **the term and the type of `cand_at_claim` are the ones of `cand_lit` after
  `substPath` at `o`.**  `cand_subst_typed`: the statement in that form.
* `cand_settled`: the three facts together: the derivation `cand_lit` at this instance uses the
  opened rule; `o` has no pDOT typing at the type of the removed variable; and the substituted
  sequent has a derivation.

**What this is.**  A derivation for one instance.  `opened_claim_only` of `TermSubst/Checks.lean`
is an instance outside both theorems whose target is derived by typing the stored literal with
the other rule, under a fresh self.  Here that alone is not enough, because of the comparison
between the self and the path; the derivation changes the rule **and** gives the enclosing literal
a nonempty interface tree.  The derivation is not obtained from `cand_lit` by a theorem.

**What this is not.**  It does not prove the substitution statement for derivations that use the
opened rule with a replacement typed only in the extended judgment, and it does not show that the
pDOT hypothesis `PCtxSub` can be dropped or that it cannot.  It uses that the member `C` has
the selection `w.C` itself as its definition, so that the claim of the child justifies its own
lower bound; nothing is shown for a member with another definition.
-/

namespace TermSubst

open Paths.FCdot (Sig BVar Kind Label Path)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs HasTy)
open SealSource
open RuleAudit (lf)
open SrcWeaken (la)
open SelfAlloc (lg lB Δc claim_present)
open ResultInterface.Source (single)

namespace Candidate

/-- The outer context `o : ⊤`. -/
abbrev Go : Ctx (([] : Sig),x) := Ctx.nil.cons (.top : Ty ([] : Sig))

/-- The body of the enclosing literal after the substitution: `{g : μ(w. …)}` with `o` for the
removed variable. -/
abbrev To : Ty ((([] : Sig),x),x) := TcrAt (o4 (t := ([] : Sig)))

/-- Its definitions after the substitution. -/
abbrev dso : Defs ((([] : Sig),x),x) := dcrAt (o4 (t := ([] : Sig)))

end Candidate

open Candidate

/-- **The tree of the stored literal**: one declaration, `C : ⊤..⊤`, for the member defined as
`w.C`. -/
abbrev candChild {s : Sig} : STree s :=
  .node [⟨lC, .sel (.var .here) lC, .top, .top⟩] .nil

/-- **The tree of the enclosing literal**: no declaration of its own, and the child at `g`. -/
abbrev candRoot {s : Sig} : STree s :=
  .node [] (.cons .nil lg candChild)

/-- The claim environment under the root self: the outer claim `o.B : ⊤..⊤`, and the claims of
the tree. -/
abbrev candClaims : SCl ((([] : Sig),x),x) :=
  (Δc (s := ([] : Sig))).cons (claims (candRoot (s := (([] : Sig),x))).flat)

/-- **The flattened tree claims `z.g.C : ⊤..⊤` at the root self.** -/
theorem cand_root_claim :
    candClaims ((Path.var .here).sel lg) lC = some (.top, .top) := rfl

/-- **The child fits**, at the boundary of the root: `⊤ <: w.C` by the child's own claim, with
no level premise; `w.C <: ⊤`. -/
def cand_child_fits :
    TreeTy (([] : Sig),x).length (Go.consSelf To) candClaims
      (TcAt (o4 (t := ([] : Sig)))) dcn candChild :=
  .node (fun e he => by cases List.mem_singleton.mp he; rfl)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
    (single (.inj rfl)) (single .top) .nil

/-- **The tree fits the enclosing literal**, at the same boundary. -/
def cand_root_fits : TreeTy (([] : Sig),x).length Go Δc To dso candRoot :=
  .node (fun _ h => nomatch h)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (.cons .nil rfl cand_child_fits)

/-- **The comparison between the self of the stored literal and its path**, under the fresh self
`w` and the parameter of the method: `w.C <: ⊤ <: z.g.C`.  The second step is the claim
`z.g.C : ⊤..⊤` of the tree, which is at a path from the root self and is kept under the two
binders. -/
def cand_self_path :
    SSub
      (((Go.consSelf To).consSelf (TcAt (o4 (t := ([] : Sig))))).cons (.sel (.var .here) lC))
      candClaims.lift.lift
      (.sel (.var (.there .here)) lC)
      (.sel ((Path.var (.there (.there .here))).sel lg) lC) :=
  .subtyp_trans .subtyp_top (.subtyp_sel2 (T := .top) (.ty_claim (U := .top) rfl))

/-- **The definitions of the enclosing literal, the stored literal under a fresh self**, with the
claims of the tree.  `f` is the identity at `w.C`, at the result type `z.g.C`, by
`cand_self_path`.  `a` uses the outer claim `o.B : ⊤..⊤`. -/
def cand_fresh_defs : SDefs (Go.consSelf To) candClaims (.var .here) dso To :=
  .ty_defs_one
    (.ty_def_new_fresh rfl
      (.ty_defs_cons
        (.ty_defs_cons (.ty_defs_one .ty_def_typ)
          (.ty_def_all (.ty_all_intro (.ty_sub (.ty_var rfl) cand_self_path)))
          rfl)
        (.ty_def_all
          (.ty_all_intro
            (.ty_sub (.ty_var rfl)
              (.subtyp_trans .subtyp_top
                (.subtyp_sel2 (T := .top) (.ty_claim (U := .top) rfl))))))
        rfl))

/-- **The candidate at `o`, typed**: for `o : ⊤` with the claim `o.B : ⊤..⊤`, at its precise
recursive type, by `ty_new_tree` with the tree `candRoot`. -/
def cand_at_claim : STy Go Δc (.val (.new To dso)) (.mu To) :=
  .ty_new_tree candRoot cand_fresh_defs cand_root_fits

/-- **The term and the type are the ones of the submitted candidate after `substPath` at `o`.** -/
theorem cand_substPath :
    (Tm.val (.new (TcrAt (x4 (t := (([] : Sig),x)))) (dcrAt x4))).substPath (.var .here)
        = .val (.new To dso) ∧
      (Ty.mu (TcrAt (x4 (t := (([] : Sig),x))))).substPath (.var .here) = .mu To :=
  ⟨rfl, rfl⟩

/-- **The substituted candidate has a derivation**: the sequent obtained from the one of
`cand_lit` by removing `x` at `o`, in the context `o : ⊤` with the claim `o.B : ⊤..⊤`. -/
def cand_subst_typed :
    STy Go Δc
      ((Tm.val (.new (TcrAt (x4 (t := (([] : Sig),x)))) (dcrAt x4))).substPath (.var .here))
      ((Ty.mu (TcrAt (x4 (t := (([] : Sig),x))))).substPath (.var .here)) :=
  cand_at_claim

/-- The derivation does not use the opened rule: the stored literal is typed under a fresh
self. -/
theorem cand_at_claim_open_free : defsOpened cand_fresh_defs = false := rfl

/-- **The instance, settled.**  At `x := o`: the derivation `cand_lit` uses the opened rule, so
the fragment theorem does not apply to it; `o` has no pDOT typing at `{B : ⊤..⊤}`, so the
complete theorem does not apply either; and the substituted sequent has a derivation.  This is
one instance; the general statement is not decided by it. -/
theorem cand_settled :
    tmOpened (cand_lit (Ctx.nil.cons (.top : Ty ([] : Sig))) Δc.lift) = true ∧
      ¬ Nonempty (HasTy Go (.path (.var .here)) TB) ∧
      Nonempty (STy Go Δc
        ((Tm.val (.new (TcrAt (x4 (t := (([] : Sig),x)))) (dcrAt x4))).substPath (.var .here))
        ((Ty.mu (TcrAt (x4 (t := (([] : Sig),x))))).substPath (.var .here))) :=
  ⟨rfl, claim_only_path.2, ⟨cand_subst_typed⟩⟩

end TermSubst

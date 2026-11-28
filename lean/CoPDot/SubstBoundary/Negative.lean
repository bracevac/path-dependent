import SubstBoundary.Trees

/-!
# The substituted reverse instance has no derivation (GDOT-32, new)

**The result.**  In the context `o : ⊤` with the claim `o.B : ⊤..⊤`, the literal

```text
ν(z : {g : μ(w. W)}) { g = ν(w : W) { C = w.C;  f = λ(u : z.g.C). u;  a = λ(u : ⊤). u } }
W = {C : w.C..w.C} ∧ {f : ∀(u : z.g.C) w.C} ∧ {a : ∀(u : ⊤) o.B}
```

**has no typing derivation, at any type** (`rev_not_typed`).  It is the term of the source
derivation `rev_lit` with `o` for the removed variable `x` (`rev_substPath`).  So the
substitution statement fails at this instance (`rev_boundary`, `natural_subst_refuted`).

**The proof**, for every derivation:

* `lit_inv`: a typing of a literal ends, under any number of subsumptions, with `ty_new_intro`
  or with `ty_new_pub` at some interface tree that fits.  Each has a derivation of the
  definitions of the literal, under its self, in a claim environment: the lifted one, or the one
  with the claims of the tree.  No other rule of `STy` concludes the typing of a literal; each
  constructor is a case.  The statement is for every context, literal and type.
* `no_root_defs`: that derivation is one definition, the stored literal, by one of the two rules
  for a nested literal.
* `no_opened`: **the opened rule.**  Its premise is a pDOT derivation of the opened definitions
  in the context `o : ⊤, z :ˢ {g : …}`.  It is a derivation of the extended judgment with no
  claim (`embedDefs`, accepted).  Its method `a = λ(u : ⊤). u` is typed at `∀(u : ⊤) o.B`.  In
  the second model the identity is not in that type: `o.B` is empty there, and the model
  satisfies the context, the enclosing self at its record type included.  Function typing and
  subsumption are handled by `lam_id_sound`, for every derivation.
* `no_fresh`: **the rule under a fresh self.**  Its premise types `f = λ(u : z.g.C). u` at
  `∀(u : z.g.C) w.C` under the fresh self `w`, in the claim environment lifted under `w`.  In
  the first model, at the environment `(o, z, w)`, the identity is not in that type: `z.g.C` is
  all values and `w.C` is empty.  The model satisfies the context.  It satisfies the claim
  environment in both cases: the outer claim alone, and the outer claim with the claims of
  **every fitting tree** (`tree_satCl`).
* `rev_comparison_refuted`: the comparison `z.g.C <: w.C` itself has no derivation under the
  fresh self, in either claim environment.  It is not used for the result: the result does not
  assume that a derivation of the method goes through that comparison.

**Scope.**  This is non-derivability of one sequent of the accepted source judgment, and with
it a refutation of the substitution statement over arbitrary contexts and claim environments.
It is not a separation from gDOT for closed programs: the context has a variable at `⊤` with a
claim, and no closed program is shown to reach it.  It is not a failure of the accepted
safety theorem, which is about admissible annotated terms.  It does not show that a new rule
is needed.  The models are tools: they are not a semantics of programs.
-/

namespace SubstBoundary

open Paths.FCdot (Sig BVar Kind Label Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub)
open SealSource
open RuleAudit (lf)
open SrcWeaken (la)
open SelfAlloc (lg lB Δc)
open TermSubst (lC TB x4 o4 zg)
open TermSubst.Candidate (Go)

/-! ## The two rules for the stored literal -/

/-- **The opened rule has no premise**: no pDOT derivation of the opened definitions. -/
theorem no_opened
    (dp : DefsTy (Go.consSelf Tr) zg (dnr.substPath zg) (Wr.substPath zg)) : False := by
  have d : SDefs (Go.consSelf Tr) SCl.empty zg dnO (WoAt (.var (.there (.there .here)))) :=
    embedDefs dp SCl.empty
  cases d with
  | ty_defs_cons _ da _ =>
    cases da with
    | ty_def_all t =>
      have h := lam_id_sound (M := M2) Vl.i app_i t _ rfl σ2 sat2' (satCl_empty σ2)
      have h' : Vl.o = Vl.g := h Vl.o Vl.o trivial ⟨rfl, rfl⟩
      cases h'

/-- **The rule under a fresh self has no premise**, in a claim environment lifted from one that
is true at `(o, z)`. -/
theorem no_fresh {Δ : SCl ((([] : Sig),x),x)} (hΔ : SatCl (M := M1) ρ2 Δ)
    (d : SDefs ((Go.consSelf Tr).consSelf Wr) Δ.lift (.var .here) dnr Wr) : False := by
  cases d with
  | ty_defs_cons d₁ _ _ =>
    cases d₁ with
    | ty_defs_cons _ df _ =>
      cases df with
      | ty_def_all t =>
        have h := lam_id_sound (M := M1) Vl.i app_i t _ rfl ρ3 sat3 (satCl_lift hΔ Vl.w)
        have h' : Vl.w ≠ Vl.w := h Vl.o Vl.o (fun e => nomatch e) ⟨rfl, rfl⟩
        exact h' rfl

/-- **The definitions of the enclosing literal have no derivation** under its self, in a claim
environment that is true at `(o, z)`. -/
theorem no_root_defs {Δ : SCl ((([] : Sig),x),x)} (hΔ : SatCl (M := M1) ρ2 Δ)
    (d : SDefs (Go.consSelf Tr) Δ (.var .here) dsr Tr) : False := by
  cases d with
  | ty_defs_one dd =>
    cases dd with
    | ty_def_new _ dp => exact no_opened dp
    | ty_def_new_fresh _ df => exact no_fresh hΔ df

/-! ## Every typing of the literal -/

/-- **Inversion of the typing of a literal**, in every context and at every type: under any
number of subsumptions, the derivation has the definitions typed under the self in the lifted
claim environment (`ty_new_intro`), or, for some interface tree that fits, in the environment
with the claims of that tree (`ty_new_pub`).  Each constructor of `STy` is a case. -/
theorem lit_inv : ∀ {s : Sig} {G : Ctx s} {Δ : SCl s} {e : Tm s} {T : Ty s}, STy G Δ e T →
    ∀ (T₀ : Ty (s,x)) (ds₀ : Defs (s,x)), e = .val (.new T₀ ds₀) →
      Nonempty (SDefs (G.consSelf T₀) Δ.lift (.var .here) ds₀ T₀) ∨
        ∃ M : STree s,
          Nonempty (SDefs (G.consSelf T₀) (Δ.cons (claims M.flat)) (.var .here) ds₀ T₀) ∧
            Nonempty (TreeTy s.length G Δ T₀ ds₀ M)
  | _, _, _, _, _, .ty_var _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_all_intro _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_all_elim _ _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_new_intro d, _, _, rfl => .inl ⟨d⟩
  | _, _, _, _, _, .ty_new_elim _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_rcd_intro _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_let _ _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_sngl _ _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_path_elim _ _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_rec_intro _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_rec_elim _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_and_intro _ _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_sub d _, T₀, ds₀, he => lit_inv d T₀ ds₀ he
  | _, _, _, _, _, .ty_claim _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_let_tree _ _ _ _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_new_pub M d dt _, _, _, rfl => .inr ⟨M, ⟨d⟩, ⟨dt⟩⟩

/-- **The substituted literal has no typing, at any type**, in the context `o : ⊤` with the
claim `o.B : ⊤..⊤`. -/
theorem rev_not_typed (T : Ty (([] : Sig),x)) :
    ¬ Nonempty (STy Go Δc (.val (.new Tr dsr)) T) := fun ⟨d⟩ => by
  rcases lit_inv d Tr dsr rfl with ⟨⟨dd⟩⟩ | ⟨M, ⟨dd⟩, ⟨dt⟩⟩
  · exact no_root_defs (satCl_lift satCl1 Vl.z) dd
  · exact no_root_defs (tree_satCl dt) dd

/-! ## The substitution instance -/

/-- **The instance.**  The source sequent has a derivation; the replacement is typed in the
extended judgment and not in pDOT; the substituted sequent has no derivation. -/
theorem rev_boundary :
    Nonempty (STy (Go.cons TB) Δc.lift
        (.val (.new (TrrAt (x4 (t := (([] : Sig),x)))) (drrAt x4))) (.mu (TrrAt x4))) ∧
      Nonempty (STy Go Δc (.path (.var .here)) TB) ∧
      ¬ Nonempty (HasTy Go (.path (.var .here)) TB) ∧
      ¬ Nonempty (STy Go Δc
        ((Tm.val (.new (TrrAt (x4 (t := (([] : Sig),x)))) (drrAt x4))).substPath (.var .here))
        ((Ty.mu (TrrAt (x4 (t := (([] : Sig),x))))).substPath (.var .here))) :=
  ⟨⟨rev_lit Go Δc.lift⟩, rev_replacement.1, rev_replacement.2, rev_not_typed _⟩

/-- **The substitution statement for source terms, with the replacement typed in the extended
judgment, does not hold** for all contexts, claim environments, paths and derivations. -/
theorem natural_subst_refuted :
    ¬ (∀ {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s} {V : Ty s} {e : Tm (s,x)}
        {U : Ty (s,x)}, STy G Δ (.path p) V → STy (G.cons V) Δ.lift e U →
        Nonempty (STy G Δ (e.substPath p) (U.substPath p))) := by
  intro h
  obtain ⟨⟨d⟩, ⟨dp⟩, _, hn⟩ := rev_boundary
  exact hn (h dp d)

/-! ## The comparison under the fresh self -/

/-- **`z.g.C <: w.C` has no derivation under the fresh self**, in a claim environment lifted
from one that is true at `(o, z)`: the lifted outer claim, or with the claims of a fitting tree.
The context is the one of the rule `ty_def_new_fresh`, with or without the parameter. -/
theorem rev_comparison_refuted {Δ : SCl ((([] : Sig),x),x)} (hΔ : SatCl (M := M1) ρ2 Δ) :
    ¬ Nonempty (SSub ((Go.consSelf Tr).consSelf Wr) Δ.lift
        (.sel ((Path.var (.there .here)).sel lg) lC) (.sel (.var .here) lC)) :=
  fun ⟨d⟩ =>
    (ssub_sound (M := M1) d ρ3 sat3 (satCl_lift hΔ Vl.w) Vl.o (fun e => nomatch e) :
      Vl.w ≠ Vl.w) rfl

end SubstBoundary

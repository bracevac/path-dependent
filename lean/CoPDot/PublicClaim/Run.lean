import PublicClaim.Cyclic

/-!
# A source execution of the downstream use (GDOT-22, new)

The returned-producer program with the cyclic downstream module,

```text
ret_cdown = let g = λ(u : ⊤). cand in let o = g(g) in let e = ν(z : E(z)) {…} in e.k(o.n)
```

runs, in the pinned source reduction, to the path `o.n`: the function is allocated; the call
returns the candidate literal; it is allocated at `o`; the downstream module is allocated at `e`;
its method `k` is looked up and applied to `o.n`, and returns it.

* `cyc_run : Reds ⟨[], nil, ret_cdown⟩ c5`, in five steps (`r1` to `r5`); `cyc_end`: the last term
  is the path `o.n`.
* `cyc_end_safe`: safety at the end, an instance of `ret_cdown_safety`.
* `cyc_lifted`: this execution is lifted from an annotation that the elaboration of the source
  derivation `ret_cdown_src` gives.

The execution is a pinned-source execution written by hand; no annotated run is written here.
-/

namespace PublicClaim.Run

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Conf Red Step Reds Lookups LStep NormForm
  PathSafe)
open CoPDotProbe (PRel Conv)
open CoPDotAnn (ATm)
open CoPDotEval (SealTab)
open CoPDotMach
open SealStore (Adm)
open SealSource
open LocSeals.Witness (LA lm ln C1 To)
open NestedValues.Interface (S0 S1 S2 g1 candVal)
open ResultCore.Candidate (SafeAt)
open ResultSource.Candidate (cand)
open PublicClaim.Control (LB lk on2 client)
open PublicClaim.Cyclic (Ez eDefs elit cdown ret_cdown ret_cdown_src ret_cdown_safety)

abbrev S3 : Sig := S2,x

/-- The stores: the function; the candidate; the downstream module. -/
abbrev γ1 : Store S1 := Store.nil.cons (.lam .top cand)
abbrev γ2 : Store S2 := γ1.cons candVal
abbrev γ3 : Store S3 := γ2.cons (.new Ez eDefs)

abbrev c0 : Conf := ⟨[], .nil, ret_cdown⟩
abbrev c1 : Conf := ⟨S1, γ1, .lett (.app g1 g1) cdown⟩
/-- The call has returned the candidate literal. -/
abbrev c2 : Conf := ⟨S1, γ1, .lett cand cdown⟩
/-- The candidate is allocated at `o`. -/
abbrev c3 : Conf := ⟨S2, γ2, cdown⟩
/-- The downstream module is allocated at `e`. -/
abbrev c4 : Conf := ⟨S3, γ3, client⟩
/-- Its method has returned its argument, `o.n`. -/
abbrev c5 : Conf := ⟨S3, γ3, .path on2⟩

theorem r1 : Step c0 c1 := ⟨_, .red_let_val⟩

theorem r2 : Step c1 c2 :=
  ⟨_, .red_let_tgt (.red_app (T := .top) (t := cand) (.step .lookup_var .refl))⟩

theorem r3 : Step c2 c3 := ⟨_, .red_let_val⟩

theorem r4 : Step c3 c4 := ⟨_, .red_let_val⟩

/-- **The method of the downstream module is looked up at `e.k` and applied to `o.n`.** -/
theorem r5 : Step c4 c5 :=
  ⟨_, .red_app (T := .sel (.var .here) LB) (t := .path (.var .here))
    (.step (.lookup_sel_v .lookup_var rfl) .refl)⟩

/-- **The execution.** -/
theorem cyc_run : Reds c0 c5 := .step r1 (.step r2 (.step r3 (.step r4 (.step r5 .refl))))

theorem cyc_end : c5.tm = .path on2 ∧ NormForm c5.tm := ⟨rfl, .nf_path⟩

/-- Safety at the end of the execution: an instance of the theorem for every reachable
configuration. -/
theorem cyc_end_safe : SafeAt c5 := ret_cdown_safety cyc_run

/-- **The execution is lifted from a source-derived annotation.** -/
theorem cyc_lifted :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = ret_cdown ∧
      ∃ (st : Cfg S3) (ρ : Rename [] S3),
        MSteps (Cfg.init a) st ρ ∧ Ok st ((Ty.top).rename ρ) ∧ st.erase = c5 :=
  ResultSource.lift_known ret_cdown_src cyc_run

end PublicClaim.Run

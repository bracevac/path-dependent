import SealSource.Elab
import NestedValues.NoClaim
import ResultSource.Pilot

/-!
# A source derivation of the returned candidate (GDOT-21, new)

```text
C(w)     = {A : w.A..w.A} ∧ {m : ∀(v : w.A) w.A}
cand     = ν(z : {n : μ(w. C(w))}) { n = ν(w : C(w)) { A = w.A; m = λ(v : w.A). v } }
Public   = μ(z. {n : μ(w. {A : ⊤..⊤} ∧ {m : ∀(v : w.A) w.A})})
ret_prog = let g = λ(u : ⊤). cand in let o = g(g) in o.n.m(o.n)
```

`ret_prog` is the program of `ResultCore/Target.lean`, extracted from GDOT-18.  **`ret_src` is a
derivation of it at `⊤` in the source judgment of this project.**  Nothing in the program is
changed.

* **The literal, by the rule `ty_new_pub`, at `Public`**, in any context and claim environment
  (`cand_pub`), so also under the function parameter.  Its three premises are the pilot's
  derivations, named there: `cand_defs` (the definitions at the precise type, with the claims of
  the tree), `cand_tree` (the tree `A : ⊤..⊤` at the field `n` fits the literal), `cand_cert`
  (the allocation variable at `Public`, by the claim at `x.n`).  `cand_pub_premises` puts them
  together.  `cand_same`: the literal of the pilot is the literal of the target, by `rfl`.
* `fun_src`: the function at `∀(u : ⊤) Public`.  `call_src`: `g(g)` at `Public`.
* **The caller** (`caller_src`): `o.n.m(o.n)` with `o : Public`, by pDOT's rules.
  `caller_no_claim`: its claim environment, two ordinary binders over the empty one, has no
  entry, at `o`, at `o.n` or anywhere.  The member bounds and the method come from `Public`.
* `ret_src`, `ret_typed`.
* `ret_adm`, `ret_safety`, `ret_lift`: **from the source derivation**, by the general theorems
  of `SealSource/Elab.lean`: an admissible annotation with erasure exactly `ret_prog`; safety of
  every reachable source configuration; lifting of every source execution from one annotation
  fixed before the executions.
* `ret_lift_known`: **the known source execution ending at `o.n`**
  (`ResultCore.Candidate.ret_source_run`, the erasure of the hand-written run of GDOT-20) **is
  lifted from a source-derived annotation**: there is an admissible annotation `a` with
  `a.erase = ret_prog`, given by the elaboration of `ret_src`, and a machine run from `a` to a
  configuration that satisfies the invariant and erases to `⟨o.n⟩` over the store of that
  execution.
* `fun_body_annot`: what the elaboration makes of the literal under the parameter: a sealed
  literal with metadata of the shape of the tree `Mc` and a certificate, typed at `Public`, with
  one collected table for its definitions and its certificate.

**What is not claimed.**  The annotation that the elaboration gives is not shown to be the
hand-written `ret_a` of GDOT-20.  `two_annotations` says that both are admissible with the
erasure `ret_prog`.  The run of `ret_lift_known` is obtained by the lifting theorem; it is not
shown to be the run `ret_run` of GDOT-20.  That `ret_src` uses the claim of the tree in its third
premise does not show that the program has no derivation without the new rule in this judgment;
the theorem that it has none is `ret_not_typed` of GDOT-18, about the judgment preserved here as
`SealSourceValues`.
-/

namespace ResultSource.Candidate

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Conf Reds NormForm PathSafe)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval (SealTab)
open CoPDotMach
open SealPaths
open SealStore
open NestedStore (Meta flatTab)
open SealSource
open LocSeals.Witness (LA lm ln C1 To)
open NestedValues.Interface (S0 S1 S2 g1 ret_prog)
open ResultCore.Candidate (Cp Tp Public SafeAt γc)
open ResultInterface.Source (Mc cand_defs cand_tree cand_cert gg_pub client_pub)

/-- The candidate literal of the target. -/
abbrev cand {s : Sig} : Tm s := NestedValues.Interface.cand

/-- **The literal of the pilot's derivations is the literal of the target.** -/
theorem cand_same {s : Sig} : (ResultInterface.Source.cand (s := s)) = cand := rfl

/-! ## The literal at the public interface -/

/-- **The candidate at `Public`, by the rule `ty_new_pub`**, in any context and claim
environment. -/
def cand_pub {s : Sig} (G : Ctx s) (Δ : SCl s) : STy G Δ cand Public :=
  .ty_new_pub Mc (cand_defs G Δ) (cand_tree G Δ) (cand_cert G Δ)

/-- The three premises of that instance of the rule: the definitions at the precise type with
the claims of the tree; the tree; the allocation variable at `Public` with those claims. -/
theorem cand_pub_premises {s : Sig} (G : Ctx s) (Δ : SCl s) :
    Nonempty (SDefs (G.consSelf To) (Δ.cons (claims (Mc (s := s)).flat)) (.var .here)
        ResultInterface.Source.outerDefs To) ∧
      Nonempty (TreeTy s.length G Δ To ResultInterface.Source.outerDefs Mc) ∧
      Nonempty (STy (G.cons (.mu To)) (Δ.cons (claims (Mc (s := s)).flat)) (.path (.var .here))
        (Public (s := s)).weaken) :=
  ⟨⟨cand_defs G Δ⟩, ⟨cand_tree G Δ⟩, ⟨cand_cert G Δ⟩⟩

/-- The one claim that the third premise uses: `{A : ⊤..⊤}` at `x.n`. -/
theorem cert_claim {s : Sig} (Δ : SCl s) :
    (Δ.cons (claims (Mc (s := s)).flat)) ((Path.var .here).sel ln) LA = some (.top, .top) := rfl

/-! ## The program -/

/-- The type of the function. -/
abbrev Tg : Ty S0 := .all .top Public

/-- **The function**, with the literal at `Public` under its parameter. -/
def fun_src : STy .nil SCl.empty (.val (.lam .top cand)) Tg := .ty_all_intro (cand_pub _ _)

/-- **The call** `g(g)` at `Public`. -/
def call_src : STy (Ctx.nil.cons Tg) SCl.empty.lift (.app g1 g1) Public := gg_pub

/-- The context and the claim environment of the caller. -/
abbrev Γc : Ctx S2 := (Ctx.nil.cons Tg).cons Public
abbrev Δc : SCl S2 := SCl.empty.lift.lift

/-- **The caller has no claim**: not at `o`, not at `o.n`, nowhere. -/
theorem caller_no_claim : NoClaims Δc := NoClaims.empty.lift.lift

/-- **The caller**: `o.n.m(o.n)` with `o : Public`, by pDOT's rules. -/
def caller_src : STy Γc Δc (.app NestedValues.Interface.onm NestedValues.Interface.on)
    (.sel NestedValues.Interface.on LA) :=
  client_pub _ _

/-- **The source derivation of the returned candidate.** -/
def ret_src : STy .nil SCl.empty ret_prog .top :=
  .ty_let fun_src (.ty_let (U := .top) call_src (.ty_sub caller_src .subtyp_top))

theorem ret_typed : Nonempty (STy .nil SCl.empty ret_prog .top) := ⟨ret_src⟩

/-! ## What follows from the derivation -/

/-- **An admissible annotation with erasure exactly `ret_prog`**, from the source derivation. -/
theorem ret_adm :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = ret_prog :=
  source_adm ret_src

/-- **Source safety**, from the source derivation. -/
theorem ret_safety {d : Conf} (hd : Reds ⟨[], .nil, ret_prog⟩ d) : SafeAt d :=
  source_safety ret_src hd

/-- **Lifting**: one annotation, fixed before the executions. -/
theorem ret_lift :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = ret_prog ∧
      ∀ {c : Conf}, Reds ⟨[], .nil, ret_prog⟩ c →
        ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
          MSteps (Cfg.init a) st ρ ∧ Ok st ((Ty.top).rename ρ) ∧ st.erase = c :=
  source_lift ret_src

/-- **The known source execution, lifted from a source-derived annotation.**  The execution is
the one of GDOT-20, ending at the path `o.n` over the store with the function and the candidate.
The annotation is the one that the elaboration of `ret_src` gives. -/
theorem ret_lift_known :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = ret_prog ∧
      ∃ (st : Cfg S2) (ρ : Rename [] S2),
        MSteps (Cfg.init a) st ρ ∧ Ok st ((Ty.top).rename ρ) ∧
          st.erase = ⟨S2, γc, .path NestedValues.Interface.on⟩ := by
  obtain ⟨a, ha, he, hl⟩ := ret_lift
  obtain ⟨st, ρ, hs, hok, hst⟩ := hl ResultCore.Candidate.ret_source_run
  exact ⟨a, ha, he, st, ρ, hs, hok, hst⟩

/-- Safety at the end of that execution. -/
theorem ret_end_safe : SafeAt ⟨S2, γc, .path NestedValues.Interface.on⟩ :=
  ret_safety ResultCore.Candidate.ret_source_run

/-- **The literal under the parameter elaborates to a sealed literal with a certificate**: its
metadata have the shape of the tree `Mc`; it is typed at `Public`; one collected table backs its
definitions and its certificate, over any table that matches the claim environment. -/
theorem fun_body_annot {s : Sig} (G : Ctx s) (Δ : SCl s) (J : PRel s) :
    ∃ (ds' : ADefs (s,x)) (M' : Meta s) (Q : PEv (s,x)), shape M' = Mc ∧
      ds'.erase = ResultInterface.Source.outerDefs ∧
      TTy J G (.valS To ds' M' Q) Public ∧ Q.path = .var .here ∧
      ∀ Ξ, Matches Δ Ξ →
        ds'.Backed (consTab Ξ (flatTab M'.flat)) ∧ Q.Backed (consTab Ξ (flatTab M'.flat)) ∧
        (ATm.valS To ds' M' Q).Backed Ξ :=
  new_pub_annot Mc (cand_defs G Δ) (cand_tree G Δ) (cand_cert G Δ) J

/-- Both the hand-written annotation of GDOT-20 and an annotation from the source derivation are
admissible with the erasure `ret_prog`.  No equality between them is claimed. -/
theorem two_annotations :
    (Adm (Eq : PRel []) .nil SealTab.empty ResultCore.Candidate.ret_a .top ∧
        ResultCore.Candidate.ret_a.erase = ret_prog) ∧
      ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = ret_prog :=
  ⟨⟨ResultCore.Candidate.ret_adm, ResultCore.Candidate.ret_erase⟩, ret_adm⟩

end ResultSource.Candidate

import ReachElab.Annot

/-!
# One connected annotated run of the closed caller, through the call (GDOT-34, new)

The machine of the accepted calculus, unchanged, from `Cfg.init aP`, the annotation of
`ReachElab/Annot.lean`, through the two allocations and the application step, to a final
configuration.  One run; every configuration is written out.

```text
c0  ⟨∅ ; [] ; let o = (vO sealed MO) in rest1⟩
      ── letS: allocation of the sealed literal, with its metadata ──▶
c1  ⟨σ1 ; [] ; let h = (λ(x : TB). bodyA) under id in callA⟩                 erases to the cut of step1
      ── lett ──▶  c2  ── letVal: allocation of the function ──▶
c3  ⟨σ2 ; [] ; (h[h ▷ id] o[sld o.B]) under top⟩                              erases to the cut of step2
      ── cast ──▶  c4  ── focus, and the head evaluated ──▶
c5  ⟨σ2 ; [co top] ; app h (ret (bare h)) o [sld o.B]⟩                        the argument evidence before the call
      ── app: the call ──▶
c6  ⟨σ2 ; [co top] ; redA⟩                                                    erases to the cut of step3
      ── coVal ──▶
c7  ⟨σ2 ; [] ; the literal of redA under (id ; top)⟩                          final
```

* `σ1`, `σ2`: the stores.  `σ1` has the outer literal **with the metadata `MO`**; `σ2` adds the
  function with empty metadata.  `seal1`, `seal2`: **the collected table of the store has the
  claim `o.B : ⊤..⊤`**, at `o` and, weakened, at `o` under `h`.  `arg_ev_run`: the argument
  evidence of the call evaluates over `σ2` by fetching that entry.
* `rest_repl`, `call_narrow`: what the two allocation steps do to the continuation.  The
  certificate of the outer literal is its variable under `id`; the continuation does not use the
  evidence variable of `o` (its argument evidence is the claim, keyed by the path), so it is
  unchanged.  The function variable becomes `h ▷ id`, the identity cast of the ordinary `let`.
* `bodyW`, `lamAt2`: **the function read from the store at `h`**: its stored body, weakened past
  `h` under the parameter.
* `Eo`, `redA`, `call_subst`: **the substitution of the application rule.**  The argument
  evidence `sld o.B` is substituted for the evidence variable of the parameter.  Under the
  enclosing self, the stored self and the parameter of `a` it is the claim at the weakened path,
  `Eo`; the method `a` of the substituted body has the coercion `top ; dn (sld o.B) B`.
* `s01` … `s67`: the steps.  `run01`, `run13`, `run35`, `run56`, `run67`, `run`: the run, with
  **the renaming of each segment**: `succ` for each allocation, `id` for the rest.
* `erase1`, `erase3`, `erase5`, `erase6`, `erase7`: **the erasures**, exactly the source
  configurations of `step1`, `step2` and `step3`.
* `ok0` … `ok7`: **the machine invariant at every cut**, by the accepted preservation theorem.
* `final7`: the last configuration is final.

**The state after the call.**

* `redA_typed`: the substituted body is typed **in the annotated calculus**, at the precise
  dependent type, in every context: its stored literal by `D-New`, whose premise is the
  annotated judgment for the body opened at the witness of `z.g`; in it `a` is typed by the
  claim evidence (`P-Sld`, no premise) and `f` is the identity at `z.g.C`.
* `redA_backed`: it is backed by the collected table of the reached store.
* `redA_erase`: it erases to `reduct`.
* `opened_annotated`, `opened_erase`, `opened_not_pdot`: **the same opened definitions**: their
  annotated form with the claim evidence is typed; its erasure is the opened source
  definitions; those have no pDOT derivation in the context of the call.
* `annotated_not_source`: the configuration after the call satisfies the invariant, its term is
  typed and backed as annotated syntax and erases to `reduct`, and `reduct` has no source typing
  at any type in the context and claim environment of the call.

**What the invariant is about.**  `Ok` is a statement about annotated syntax and its evidence
over a store with metadata.  It does not give, and is not claimed to give, a derivation of the
source judgment for the erasure.
-/

namespace ReachElab

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Conf Reds NormForm PathSafe Step DefsTy Lookups)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval
open CoPDotStore (AStore LamAt ESub.narrow ESub.repl)
open CoPDotMach
open CoPDotBridge
open SealPaths (consTab)
open SealStore
open NestedStore
open RuleAudit (lf)
open SrcWeaken (la)
open SelfAlloc (lg lB)
open TermSubst (lC TB x4 zg)
open SubstBoundary (WrAt dnr TrrAt drrAt dnO WoAt)
open ResultCore.Candidate (id_run)
open SealSource (STy)
open ReachSubst

/-! ## The stores -/

/-- **The store after the first allocation**: the outer literal with its metadata. -/
abbrev σ1 : NStore (([] : Sig),x) := NStore.nil.cons (.new OBody dOA) MO

/-- **The store after the second allocation**: the function, with empty metadata. -/
abbrev σ2 : NStore ((([] : Sig),x),x) := σ1.cons (.lam TB bodyA) Meta.empty

/-- **The collected table of the store has the claim `o.B : ⊤..⊤`.** -/
theorem seal1 : σ1.seals (.var .here) lB = some memO := rfl

/-- The same under `h`: the entry at `o`, weakened. -/
theorem seal2 : σ2.seals oP lB = some (memO.rename Rename.succ) := rfl

/-- **The argument evidence evaluates over the reached store**: the claim is fetched from the
collected table at `o`; the result is the view of `o` under the two coercions of the seal of
the outer literal. -/
theorem arg_ev_run :
    SSteps σ2 (compile Qo) (.ret (.wrap (.typ lB (.dnS oP lB .top) .top) (.bare oP))) :=
  .step (.sld seal2) .refl

/-- The stores erase to the source stores of the trace. -/
theorem store_erase : σ1.plain.erase = γ1 ∧ σ2.plain.erase = γ2 := ⟨rfl, rfl⟩

/-! ## What the allocations do to the continuation -/

/-- The certificate of the outer literal: its allocation variable under `id`. -/
abbrev Qc : PEv (([] : Sig),x) := .cast (.var .here) (Co.id.weaken)

/-- **The continuation of the outer `let` is unchanged by the allocation**: it does not use the
evidence variable of `o`. -/
theorem rest_repl : rest1.esubst (ESub.repl Qc) = rest1 := rfl

/-- The function variable under the identity cast of the ordinary `let`. -/
abbrev Ph' : PEv ((([] : Sig),x),x) := .cast (.var .here) .id

/-- The call after the allocation of the function. -/
abbrev callA' : ATm ((([] : Sig),x),x) := .cast (.app hP Ph' oP Qo) .top

/-- **The allocation of the function narrows the evidence of `h`** to `h ▷ id`. -/
theorem call_narrow : callA.esubst (ESub.narrow .id) = callA' := rfl

/-! ## The call -/

/-- The stored body of the function, read at `h`: weakened past `h`, under the parameter. -/
abbrev bodyW : ATm (((([] : Sig),x),x),x) := litAt x4 (.var (.there (.there (.there .here))))

/-- **The function is read from the store at `h`.** -/
theorem lamAt2 : LamAt σ2.plain hP TB bodyW none := .root rfl

/-- `o`, under `h`, the enclosing self, the stored self and the parameter of a method. -/
abbrev Eo : PEv (((((([] : Sig),x),x),x),x),x) := .sld o5 lB .top .top

/-- The argument evidence, weakened under the three binders, is the claim at the weakened
path. -/
theorem arg_weakened : ((Qo.weaken).weaken).weaken = Eo := rfl

/-- **The substituted annotated body**: the reverse literal at `o`, with the claim as the
evidence that the method `a` uses. -/
abbrev redA : ATm ((([] : Sig),x),x) := litAt o5 Eo

/-- **The substitution of the application rule**: the argument evidence for the evidence
variable of the parameter, in the stored body. -/
theorem call_subst : bodyW.esubst (ESub.one Qo) = redA := rfl

/-! ## The configurations -/

abbrev c0 : Cfg ([] : Sig) := Cfg.init aP
/-- The outer literal is allocated with its metadata. -/
abbrev c1 : Cfg (([] : Sig),x) := ⟨σ1, [], .tm rest1⟩
abbrev c2 : Cfg (([] : Sig),x) := ⟨σ1, [.lett callA], .tm (.val (.lam TB bodyA) .id)⟩
/-- The function is allocated. -/
abbrev c3 : Cfg ((([] : Sig),x),x) := ⟨σ2, [], .tm callA'⟩
abbrev c4 : Cfg ((([] : Sig),x),x) := ⟨σ2, [.co .top], .tm (.app hP Ph' oP Qo)⟩
/-- **Before the call**: the head is the bare view of `h`; the argument evidence is the claim. -/
abbrev c5 : Cfg ((([] : Sig),x),x) := ⟨σ2, [.co .top], .app hP (.ret (.bare hP)) oP Qo⟩
/-- **After the call**: the substituted annotated body. -/
abbrev c6 : Cfg ((([] : Sig),x),x) := ⟨σ2, [.co .top], .tm redA⟩
/-- The pending cast is composed into the coercion of the value. -/
abbrev c7 : Cfg ((([] : Sig),x),x) :=
  ⟨σ2, [], .tm (.val (.new (TrrAt o5) (dsRAt o5 Eo)) (.seq .id .top))⟩

/-! ## The steps -/

/-- **Allocation of the sealed literal by its direct `let`.** -/
theorem s01 : RStep c0 c1 Rename.succ := .letS

theorem s12 : AStep c1 c2 := .lett trivial

/-- **Allocation of the function.** -/
theorem s23 : RStep c2 c3 Rename.succ := .letVal

theorem s34 : AStep c3 c4 := .cast

/-- The head of the call is evaluated: the identity cast of `h`. -/
theorem s45 : ASteps c4 c5 := .step .focus (ASteps.ev (id_run σ2 _))

/-- **The application step.** -/
theorem s56 : RStep c5 c6 Rename.id := .app (l := hP) (S := TB) (t := bodyW) .refl lamAt2

theorem s67 : AStep c6 c7 := .coVal

/-! ## The run, with its renamings -/

theorem run01 : MSteps c0 c1 Rename.succ := .single (.real s01)

theorem run13 : MSteps c1 c3 Rename.succ := .of_asteps (.step s12 .refl) (.single (.real s23))

theorem run35 : MSteps c3 c5 Rename.id := .of_asteps (.step s34 s45) .refl

theorem run56 : MSteps c5 c6 Rename.id := .single (.real s56)

theorem run67 : MSteps c6 c7 Rename.id := .single (.adm s67)

/-- The renaming of the whole run: past `o`, then past `h`. -/
abbrev ρ02 : Rename ([] : Sig) ((([] : Sig),x),x) := Rename.succ.comp Rename.succ

/-- **The connected run** from the exhibited annotation to the configuration after the call. -/
theorem run06 : MSteps c0 c6 ρ02 := by
  have h := (run01.trans run13).trans (run35.trans run56)
  rw [Rename.comp_id, Rename.comp_id] at h
  exact h

/-- **The connected run to the final configuration.** -/
theorem run : MSteps c0 c7 ρ02 := by
  have h := run06.trans run67
  rw [Rename.comp_id] at h
  exact h

theorem final7 : Final c7 := .val

/-! ## Erasures -/

/-- After the first allocation: the source configuration of `step1`. -/
theorem erase1 : c1.erase = ⟨(([] : Sig),x), γ1, .lett (.val lamV) callTm⟩ := rfl

/-- After the second allocation: the source configuration of `step2`, the call. -/
theorem erase3 : c3.erase = ⟨((([] : Sig),x),x), γ2, callTm⟩ := rfl

/-- Before the call, with the head evaluated: still the call. -/
theorem erase5 : c5.erase = ⟨((([] : Sig),x),x), γ2, callTm⟩ := rfl

/-- **After the call: exactly the source configuration of `step3`**, the substituted body. -/
theorem erase6 : c6.erase = ⟨((([] : Sig),x),x), γ2, reduct⟩ := rfl

theorem erase7 : c7.erase = ⟨((([] : Sig),x),x), γ2, reduct⟩ := rfl

/-! ## The invariant at every cut -/

theorem ok0 : Ok c0 .top := Ok.init aP_adm

theorem ok1 : Ok c1 (Ty.top.rename Rename.succ) := run01.preservation ok0

theorem ok3 : Ok c3 ((Ty.top.rename Rename.succ).rename Rename.succ) := run13.preservation ok1

theorem ok5 : Ok c5 (((Ty.top.rename Rename.succ).rename Rename.succ).rename Rename.id) :=
  run35.preservation ok3

/-- **The invariant after the call.** -/
theorem ok6 : Ok c6 (Ty.top.rename ρ02) := run06.preservation ok0

theorem ok7 : Ok c7 (Ty.top.rename ρ02) := run.preservation ok0

/-! ## The state after the call -/

/-- **The substituted body is typed in the annotated calculus**, at the precise dependent type,
in every context and at every relation. -/
theorem redA_typed (J : PRel ((([] : Sig),x),x)) (Γ : Ctx ((([] : Sig),x),x)) :
    TTy J Γ redA (.mu (TrrAt o5)) :=
  .val (.new (.one (.new rfl (.sel (.cast .var .id)) rfl
    (.cons (.cons (.one .typ) (.lam (.lam (.path .var rfl)) .id) rfl)
      (.lam (.lam (.path (.cast .var (.seq .top (.dn .sld))) rfl)) .id) rfl)))) .id

/-- **It is backed by the collected table of the reached store.** -/
theorem redA_backed : redA.Backed σ2.seals :=
  litAt_backed _ _ _ ⟨_, rfl, rfl, rfl⟩

/-- It erases to the substituted source body. -/
theorem redA_erase : redA.erase = reduct := rfl

/-- **The opened definitions, annotated with the claim evidence, are typed**: the premise of
`D-New` for the stored literal after the call, in every context for the enclosing self. -/
theorem opened_annotated (J : PRel (((([] : Sig),x),x),x)) (Γ : Ctx ((([] : Sig),x),x)) :
    DsTy J (Γ.consSelf (TrrAt o5)) zg ((dnAt Eo).esubst (ESub.one Pz))
      ((WrAt (o5 (t := ([] : Sig)))).substPath zg) :=
  .cons (.cons (.one .typ) (.lam (.lam (.path .var rfl)) .id) rfl)
    (.lam (.lam (.path (.cast .var (.seq .top (.dn .sld))) rfl)) .id) rfl

/-- Their erasure is the opened source definitions. -/
theorem opened_erase :
    ((dnAt Eo).esubst (ESub.one (Pz (u := ((([] : Sig),x),x))))).erase = dnr.substPath zg := rfl

/-- **The opened source definitions have no pDOT derivation in the context of the call**: the
premise of the source opened rule. -/
theorem opened_not_pdot
    (dp : DefsTy (Gh.consSelf (TrrAt o5)) zg (dnr.substPath zg)
      ((WrAt (o5 (t := ([] : Sig)))).substPath zg)) : False :=
  no_opened_g sat_Gh2
    (fun _ => by
      show SubstBoundary.Vl.o ≠ SubstBoundary.Vl.g
      intro e
      cases e) dp

/-- **Annotated, not source.**  The configuration after the call satisfies the machine
invariant; its term is typed and backed as annotated syntax and erases to `reduct`; `reduct` has
no source typing, at any type, in the context and claim environment of the call. -/
theorem annotated_not_source :
    Ok c6 (Ty.top.rename ρ02) ∧
      (∀ (J : PRel ((([] : Sig),x),x)), TTy J Gh redA (.mu (TrrAt o5))) ∧
      redA.Backed σ2.seals ∧ redA.erase = reduct ∧
      ∀ T : Ty ((([] : Sig),x),x), ¬ Nonempty (STy Gh Δh reduct T) :=
  ⟨ok6, fun J => redA_typed J Gh, redA_backed, redA_erase, reached_not_typed⟩

end ReachElab

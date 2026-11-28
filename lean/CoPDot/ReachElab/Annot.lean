import ReachElab.Bridge
import ResultCore.Candidate

/-!
# An annotation of the closed caller along its first derivation (GDOT-34, new)

One explicit annotated term `aP` with erasure `P`, written by following the clauses of the
accepted elaboration (`SealSource/Elab.lean`) at the derivation `P_typed`, and proved admissible
directly.

```text
aP = let o = (ν(o : {B : o.B..o.B}) {B = o.B}  sealed MO  certified o)  in
       let h = (λ(x : TB). bodyA) under id  in
         (h[h] o[sld o.B : ⊤..⊤])  under top
```

**How it follows the clauses.**  The elaboration is an existence proof.  For each rule of
`P_typed`, the component below is the term that the proof of the clause for that rule supplies.

| rule in `P_typed` | clause | component |
|---|---|---|
| `ty_let_tree IO` | `selab`, `ty_let_tree` | `let o = valSc OBody dOA MO id in …`: the sealed literal in the old form, its certificate the allocation variable under `id` |
| `vO_defs` (`ty_def_typ`) | `selab_def`, `ty_def_typ` | `dOA`: the definition `B = o.B` |
| `vO_tree` (`JSub.inj`, `JSub.top`) | `tree_elab`, `jsub` | `MO`: one seal, with the suspended injection `dnS o B ⊤` and `top` |
| `ty_let` | `selab`, `ty_let`; `BAnnot.init` | the function as an ordinary value under `id`; the variable of the `let` gets no entry |
| `ty_all_intro` | `selab`, `ty_all_intro` | `λ(x : TB). bodyA` under `id` |
| `rev_lit` (`ty_new_intro`) | `selab`, `ty_new_intro` | `bodyA`: the literal under `id` |
| `ty_def_new` with `rev_opened` | `selab_def`, `ty_def_new`: `pannot_defs`, `DTy.new_of_opened` | the stored literal `g`: its body is **the re-skeleton of the plain annotation of the opened definitions** (`stored_is_reskel`), its witness is `sel (cast z id) g` |
| `ty_sub … subtyp_top` on the call | `BAnnot.sub`, `selab_sub` | the cast `top` around the call |
| `ty_all_elim` | `selab`, `ty_all_elim` | `app h P o Q` |
| `ty_var` for `h` | `selab`, `ty_var` | `P = var h` |
| `ty_claim` for `o` | `selab`, `ty_claim` | **`Q = sld o B ⊤ ⊤`**: the claim as evidence, with erased path `o`, at `TB` |

`aP` is built separately from the existential witness of `source_lift P_typed`.  Equal erasure
does not identify the two, and nothing here says they are equal.  The statements below are about
`aP`; the bridge is applied to `aP` (`aP_lift`, `aP_safety`).

* `sealO`, `MO`, `dOA`; `MO_shape`: **the metadata have the source shape `IO`**.  `MO_typed`,
  `MO_ok`, `MO_backed`: typed, the context-free conditions at the length of the scope, backed.
  `MO_tab`: the collected table has the entry `o.B : ⊤..⊤`, the claim after allocation.
* `Pz`, `dnAt E`, `dsRAt`, `litAt q E`: the reverse literal annotated, for evidence `E` of the
  path that the method `a` reads.  `dOpen`, `stored_is_reskel`: the stored body with the variable
  as evidence is the re-skeleton of the opened annotation.
* `litVar_typed`: **the function body, along the opened rule under `x : TB`**: `a` gets its bound
  from the variable `x`, by `dn (var x) B`; opened at the witness for `z.g`, `f` is the identity
  at `z.g.C`.  `litAt_backed`: the literal is backed when its evidence is; `litVar_backed`: with
  the variable it has no sealed claim.
* `callA`, `callA_typed`, `callA_backed`: the call; its argument evidence is typed at `TB` by
  `P-Sld`, which has no premise, and backed by the table with the entry of `MO`.
* `aP`, `aP_erase` (by `rfl`), `aP_typed`, `aP_backed`, `aP_adm`: **closed admissibility**.
* `aP_lift`, `aP_reached`, `aP_safety`: the accepted bridge, for this same annotation.
-/

namespace ReachElab

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Conf Reds NormForm PathSafe Step)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval (SealTab MemSeal)
open CoPDotStore (ADefs.get?)
open CoPDotMach
open CoPDotBridge
open SealPaths (consTab)
open SealStore
open NestedStore (Meta Metas MetaTy MetaOk MetaBacked flatTab)
open NestedStore.Candidate (keyCoh_single)
open RuleAudit (lf)
open SrcWeaken (la)
open SelfAlloc (lg lB)
open TermSubst (lC TB x4 zg)
open SubstBoundary (WrAt dnr TrrAt drrAt dnO WoAt)
open ReachSubst

/-! ## The outer literal and its metadata -/

/-- `{ B = o.B }`, annotated. -/
abbrev dOA {t : Sig} : ADefs (t,x) := .cons .nil (.typ lB (.sel (.var .here) lB))

/-- **The seal of the outer literal**: `B : ⊤..⊤ as o.B`, with the suspended injection at its own
anchor for the lower bound and `top` for the upper bound. -/
abbrev sealO {t : Sig} : ASeal (t,x) :=
  ⟨lB, .sel (.var .here) lB, .top, .top, .dnS (.var .here) lB .top, .top⟩

/-- **The metadata of the outer literal.** -/
abbrev MO {t : Sig} : Meta t := .node [sealO] .nil

/-- **The metadata have the shape of the source tree `IO`.** -/
theorem MO_shape {t : Sig} : SealSource.shape (MO (t := t)) = ReachSubst.IO := rfl

theorem vOA_typed {t : Sig} (J : PRel t) (Γ : Ctx t) : VTy J Γ (.new OBody dOA) (.mu OBody) :=
  .new (.one .typ)

theorem MO_typed {t : Sig} (J : PRel t) (Γ : Ctx t) : MetaTy J Γ OBody dOA MO :=
  .node (fun e he => by
    cases List.mem_singleton.mp he
    exact ⟨.dnS, .top⟩) .nil

theorem MO_ok {t : Sig} : MetaOk t.length (dOA (t := t)) MO := by
  refine .node ?_ ?_ ?_ (keyCoh_single _) .nil
  · intro e he
    cases List.mem_singleton.mp he
    rfl
  · intro e he
    cases List.mem_singleton.mp he
    exact ⟨trivial, trivial⟩
  · intro e he
    cases List.mem_singleton.mp he
    exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩

/-- The entry of the collected table: `o.B : ⊤..⊤`, with the two coercions of the seal. -/
abbrev memO {t : Sig} : MemSeal (t,x) := ⟨.top, .top, .dnS (.var .here) lB .top, .top⟩

/-- **The collected table of the metadata has the claim `o.B : ⊤..⊤`.** -/
theorem MO_tab {t : Sig} : flatTab (MO (t := t)).flat (.var .here) lB = some memO := rfl

theorem MO_backed {t : Sig} (Ξ : SealTab t) : MetaBacked Ξ MO :=
  .node (fun e he => by
    cases List.mem_singleton.mp he
    exact ⟨⟨_, rfl, rfl⟩, trivial⟩) .nil

/-! ## The reverse literal, annotated -/

/-- The witness of the stored literal for its own path `z.g`: from the enclosing self under
`id`, as the clause for a definition builds it. -/
abbrev Pz {u : Sig} : PEv (u,x) := .sel (.cast (.var .here) .id) lg

/-- **The stored body of the nested literal**, under the enclosing self `z` and its own self `w`,
for evidence `E`, given under the parameter, of the path whose member `B` the method `a` reads:

```text
{ C = w.C;   f = λ(u : z.g.C). u[u]  under id;   a = λ(u : ⊤). u[u ▷ top ; dn E B]  under id }
```
-/
abbrev dnAt {u : Sig} (E : PEv (((u,x),x),x)) : ADefs ((u,x),x) :=
  .cons
    (.cons (.cons .nil (.typ lC (.sel (.var .here) lC)))
      (.lam lf (.sel ((Path.var (.there .here)).sel lg) lC) (.path (.var .here) (.var .here))
        .id))
    (.lam la .top (.path (.var .here) (.cast (.var .here) (.seq .top (.dn E lB)))) .id)

/-- The definitions of the enclosing literal: the stored literal with its witness. -/
abbrev dsRAt {u : Sig} (q : Path (((u,x),x),x)) (E : PEv (((u,x),x),x)) : ADefs (u,x) :=
  .cons .nil (.new lg (WrAt q) (dnAt E) Pz)

/-- **The reverse literal at `q`, annotated with evidence `E` for `q`.** -/
abbrev litAt {u : Sig} (q : Path (((u,x),x),x)) (E : PEv (((u,x),x),x)) : ATm u :=
  .val (.new (TrrAt q) (dsRAt q E)) .id

/-- It erases to the reverse literal, whatever the evidence. -/
theorem litAt_erase {u : Sig} (q : Path (((u,x),x),x)) (E : PEv (((u,x),x),x)) :
    (litAt q E).erase = .val (.new (TrrAt q) (drrAt q)) := rfl

/-- The plain annotation of the definitions opened at `z.g`, with the variable `x` as evidence:
what the clauses of the plain annotation give for the pDOT derivation `rev_opened`. -/
abbrev dOpen {t : Sig} : ADefs ((t,x),x) :=
  .cons
    (.cons (.cons .nil (.typ lC (.sel zg lC)))
      (.lam lf (.sel zg lC) (.path (.var .here) (.var .here)) .id))
    (.lam la .top
      (.path (.var .here) (.cast (.var .here) (.seq .top (.dn (.var (.there (.there .here))) lB))))
      .id)

/-- It erases to the opened source definitions. -/
theorem dOpen_erase {t : Sig} : (dOpen (t := t)).erase = dnO := rfl

/-- **The stored body is the re-skeleton of the opened annotation over the source body**, the
construction of the clause for the opened rule (`DTy.new_of_opened`). -/
theorem stored_is_reskel {t : Sig} :
    dnAt (u := (t,x)) (.var (.there (.there (.there .here)))) = ADefs.reskelSelf dnr dOpen := rfl

/-- **The function body is typed along the opened rule**, under `x : TB`: the stored literal by
`D-New`, its body after the witness for `z.g` is substituted for its self. -/
theorem litVar_typed {t : Sig} (J : PRel (t,x)) (G : Ctx t) :
    TTy J (G.cons TB) (litAt x4 (.var (.there (.there (.there .here))))) (.mu (TrrAt x4)) :=
  .val (.new (.one (.new rfl (.sel (.cast .var .id)) rfl
    (.cons (.cons (.one .typ) (.lam (.lam (.path .var rfl)) .id) rfl)
      (.lam (.lam (.path (.cast .var (.seq .top (.dn (.var (y := .there (.there .here)))))) rfl))
        .id) rfl)))) .id

/-- **Backing of the annotated literal**: it is backed by a table when its evidence `E` is
backed by that table under the three binders.  Nothing else in it is a sealed claim. -/
theorem litAt_backed {u : Sig} (q : Path (((u,x),x),x)) (E : PEv (((u,x),x),x)) (Ξ : SealTab u)
    (hE : E.Backed Ξ.lift.lift.lift) : (litAt q E).Backed Ξ :=
  ⟨⟨trivial,
      ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ⟨⟨trivial, trivial, hE⟩, trivial⟩⟩,
      ⟨trivial, trivial⟩⟩,
    trivial⟩

/-- With the variable as evidence it has no sealed claim: it is backed by every table. -/
theorem litVar_backed {t : Sig} (Ξ : SealTab (t,x)) :
    (litAt (x4 (t := t)) (.var (.there (.there (.there .here))))).Backed Ξ :=
  litAt_backed _ _ Ξ trivial

/-! ## The call -/

/-- `h`, and `o` under `h`. -/
abbrev hP : Path ((([] : Sig),x),x) := .var .here
abbrev oP : Path ((([] : Sig),x),x) := .var (.there .here)

/-- **The argument evidence**: the claim `o.B : ⊤..⊤`, as evidence for `o`. -/
abbrev Qo : PEv ((([] : Sig),x),x) := .sld oP lB .top .top

/-- **The call**, under the cast of the final subsumption. -/
abbrev callA : ATm ((([] : Sig),x),x) := .cast (.app hP (.var .here) oP Qo) .top

/-- The argument evidence has the erased path `o` and the parameter type `TB`, in every
context: the rule `P-Sld` has no premise. -/
theorem Qo_typed (J : PRel ((([] : Sig),x),x)) (Γ : Ctx ((([] : Sig),x),x)) : PTy J Γ Qo TB :=
  .sld

theorem Qo_path : Qo.path = oP := rfl

/-- The call is typed in the context of the call, at `⊤`. -/
theorem callA_typed (J : PRel ((([] : Sig),x),x)) : TTy J Gh callA .top :=
  .cast (.app (S := TB) (T := .mu (TrrAt x4)) .var rfl .sld rfl) .top

/-- The table of the call: the entry of `MO` at `o`, and nothing at `h`. -/
abbrev Ξh : SealTab ((([] : Sig),x),x) :=
  consTab (consTab SealTab.empty (flatTab (MO (t := ([] : Sig))).flat)) (fun _ _ => none)

/-- **The argument evidence is backed** by the table with the entry of `MO`. -/
theorem Qo_backed : Qo.Backed Ξh := ⟨_, rfl, rfl, rfl⟩

theorem callA_backed : callA.Backed Ξh := ⟨⟨trivial, Qo_backed⟩, trivial⟩

/-! ## The program -/

/-- The function. -/
abbrev bodyA : ATm ((([] : Sig),x),x) := litAt x4 (.var (.there (.there (.there .here))))

/-- The continuation of the outer `let`. -/
abbrev rest1 : ATm (([] : Sig),x) := .lett (.val (.lam TB bodyA) .id) callA

/-- **The annotated closed caller.** -/
abbrev aP : ATm ([] : Sig) := .lett (ATm.valSc OBody dOA MO .id) rest1

/-- **Its erasure is exactly `P`.** -/
theorem aP_erase : aP.erase = P := rfl

/-- **It is typed at `⊤`.**  The outer literal at its precise recursive type `OTy`; the function
at its dependent type; the call under the cast `top`. -/
theorem aP_typed : TTy (Eq : PRel ([] : Sig)) Ctx.nil aP .top :=
  .lett (U := .top) (.valSc (vOA_typed _ _) (MO_typed _ _) .id)
    (.lett (U := .top) (.val (.lam (litVar_typed _ _)) .id) (callA_typed _))

/-- **It is backed by the empty table.**  The continuation of the outer `let` is backed by the
collected table of `MO`; the variable of the ordinary `let` gets no entry. -/
theorem aP_backed : aP.Backed SealTab.empty :=
  ⟨backed_valSc ⟨trivial, trivial⟩ MO_ok (MO_backed _) trivial,
    ⟨litVar_backed _, trivial⟩, callA_backed⟩

/-- **Closed admissibility.** -/
theorem aP_adm : Adm (Eq : PRel ([] : Sig)) Ctx.nil SealTab.empty aP .top := ⟨aP_typed, aP_backed⟩

/-! ## The bridge, for this annotation -/

/-- **Every source execution of `P` is lifted from `aP`.** -/
theorem aP_lift {c : Conf} (hc : Reds ⟨[], .nil, P⟩ c) :
    ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
      MSteps (Cfg.init aP) st ρ ∧ Ok st (Ty.top.rename ρ) ∧ st.erase = c :=
  reach_annotated aP_adm hc

/-- At the trace: a run from `aP` to a configuration that satisfies the invariant and erases to
the substituted body. -/
theorem aP_reached :
    ∃ (st : Cfg ((([] : Sig),x),x)) (ρ : Rename [] ((([] : Sig),x),x)),
      MSteps (Cfg.init aP) st ρ ∧ Ok st (Ty.top.rename ρ) ∧
        st.erase = ⟨((([] : Sig),x),x), γ2, reduct⟩ :=
  aP_lift trace

/-- Safety of every configuration that `P` reaches, from `aP`. -/
theorem aP_safety {c : Conf} (hc : Reds ⟨[], .nil, P⟩ c) :
    (NormForm c.tm ∨ ∃ c', Step c c') ∧ ∀ p, c.tm = .path p → PathSafe c.store p :=
  admissible_erasure_safety aP_adm hc

end ReachElab

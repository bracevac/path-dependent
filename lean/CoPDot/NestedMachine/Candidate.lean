import CoPDotMach.Tools
import NestedStore.Exact

/-!
# The exact nested candidate, as a closed admissible term run by the machine (GDOT-15, new)

The annotated term

```text
let o = ν(z : {n : μ(w. C(w))}) { n = ν(w : C(w)) { A = w.A; m = λ(v : w.A). v } }
        sealed  n ↦ [ {A : ⊤..⊤} by dnS w A ⊤, top ]
in (o.n.m o.n) as ⊤
```

* `prog₀_erase`: **its erasure is the accepted program** `NestedBoundary.nested_prog`, by `rfl`:
  the type `C1`, the method domain `w.A`, the labels and the direct nested literal are the
  accepted ones.  The metadata belong to the nested literal: nothing at the outer literal, one
  seal at the field `n` (`M₀` of `NestedStore/Candidate.lean`).  The final cast to `⊤` is
  evidence and erases to nothing.
* `prog₀_adm`: **the closed term is admissible**, at the relation "equality" and the empty table.
  The literal is typed by `T-ValS`, with its metadata typed at the relation of the term; the body
  is typed under `o` and **backed in the collected table of the literal tree**, which the direct
  `let` exposes: the argument evidence `Pn` claims the seal at the path `o.n`.
* `run₀`: the machine run.  `alloc₀`: the allocation gives **the store `σ₀` of GDOT-14**;
  `store_ctx₀`, `store_seals₀`: it is typed at `Γ₀` and at no other context, and its collected
  table is `Ξ₀`.  The head `o.n.m` is evaluated, the field is opened and its stored coercion is
  run in the raw phase, **the method is entered with the argument evidence `Pn`** (narrowed by
  the coercion of the value; it is substituted, not evaluated), and the result is the path `o.n`.
* `final₀`, `ok_final₀`: the final configuration is final and satisfies the invariant.
  `erase_run₀`: the run erases to a source run from the accepted program to the path `o.n` over
  the accepted store `γ₀`.  `result_eval₀`: the evidence of the result evaluates over the store.

This is an execution of the **annotated** term.  It is not a source typing of the accepted
program: `nested_not_typed` of GDOT-12 is a theorem about the source rules, which have no rule
that introduces these metadata.
-/

namespace NestedMachine.Candidate

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Lookups Reds)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval
open CoPDotStore (AStore StoreTy LitAt LamAt ESub.openRoot ESub.narrow)
open CoPDotMach
open SealPaths
open SealStore
open NestedStore
open LocSeals.Witness (S1 LA lm ln C1 To Γ₀ o on Ξ₀ sealN Pon Qn Pn)
open NestedStore.Candidate (innerA Wn outerA v₀ sealW Mn M₀ σ₀ get_n entry₀ typed₀ seals₀)

/-! ## The term -/

/-- The sealed literal term: the literal of GDOT-12 with the metadata of its tree. -/
abbrev lit₀ : ATm [] := .valSc To outerA M₀ .id

/-- The path `o.n.m`. -/
abbrev onm : Path S1 := on.sel lm

/-- Evidence for `o.n.m` at `∀(v : o.n.A) o.n.A`. -/
abbrev Pm : PEv S1 := .sel (.cast Qn .p2) lm

/-- The call, at `⊤`. -/
abbrev call₀ : ATm S1 := .cast (.app onm Pm on Pn) .top

/-- **The annotated candidate.** -/
abbrev prog₀ : ATm [] := .lett lit₀ call₀

/-- **Its erasure is the accepted program.** -/
theorem prog₀_erase : prog₀.erase = NestedBoundary.nested_prog := rfl

/-! ## Admissibility -/

theorem v₀_typed (J : PRel []) : VTy J Ctx.nil v₀ (.mu To) :=
  .new (.one (.new rfl (.sel .var) rfl
    (.cons (.one .typ) (.lam (.lam (.path .var rfl)) .id) rfl)))

/-- The metadata are typed at the relation of the term: the seal of the nested literal under the
two selves. -/
theorem meta₀_typed (J : PRel []) : MetaTy J Ctx.nil To outerA M₀ :=
  .node (fun _ h => nomatch h)
    (.cons .nil get_n (.node (fun e he => by
      cases List.mem_singleton.mp he
      exact ⟨.dnS, .top⟩) .nil))

theorem lit₀_typed (J : PRel []) : TTy J Ctx.nil lit₀ (.mu To) :=
  .valSc (v₀_typed J) (meta₀_typed J) .id

/-- The literal term is backed over the empty table: the three components of the accepted entry. -/
theorem lit₀_backed : lit₀.Backed SealTab.empty :=
  backed_valSc entry₀.2.2.2 entry₀.2.1 entry₀.2.2.1 trivial

theorem Pon_typed (J : PRel S1) : PTy J Γ₀ Pon (.mu C1) :=
  .sel (PTy.unfold (T := To.rename (Rename.succ (k := .var)).lift) .var)

theorem Pm_typed (J : PRel S1) :
    PTy J Γ₀ Pm (.all (.sel on LA) (.sel ((Path.var (.there .here)).sel ln) LA)) :=
  .sel (.cast (PTy.unfold (T := C1) (Pon_typed J)) .p2)

theorem Pn_typed (J : PRel S1) : PTy J Γ₀ Pn (.sel on LA) := .cast (.cast (Pon_typed J) .top) .dnS

theorem call₀_typed (J : PRel S1) : TTy J Γ₀ call₀ .top :=
  .cast (.app (Pm_typed J) rfl (Pn_typed J) rfl) .top

/-- **The table the direct `let` exposes** is the collected table of the literal tree: the table
of GDOT-13, with its entry at the path `o.n`. -/
theorem exposed₀ : consTab SealTab.empty (bound lit₀) = Ξ₀ := rfl

/-- The body is backed in the exposed table: the argument claims the seal at `o.n`. -/
theorem call₀_backed : call₀.Backed (consTab SealTab.empty (bound lit₀)) :=
  ⟨⟨⟨trivial, trivial⟩, LocSeals.Witness.Pn_backed⟩, trivial⟩

/-- **The closed term is admissible.** -/
theorem prog₀_adm : Adm (Eq : PRel []) Ctx.nil SealTab.empty prog₀ .top :=
  ⟨.lett (U := .top) (lit₀_typed _) (call₀_typed _), lit₀_backed, call₀_backed⟩

/-- Without the exposed table the body is not backed: over the lifted empty table the argument has
nothing to claim. -/
theorem call₀_needs_table : ¬ call₀.Backed (SealTab.empty (s := [])).lift := by
  rintro ⟨⟨_, _, m, hm, _⟩, _⟩
  cases hm

/-! ## The run -/

/-- The evidence after the allocation: `o` is under the coercion of its value. -/
abbrev Pm' : PEv S1 := .sel (.cast (.unfold (.sel (.unfold (.cast (.var .here) .id)) ln)) .p2) lm
abbrev Pn' : PEv S1 :=
  .cast (.cast (.sel (.unfold (.cast (.var .here) .id)) ln) .top) (.dnS on LA .top)

theorem Pm'_eq : Pm.esubst (ESub.narrow .id) = Pm' := rfl
/-- The argument evidence of the run is `Pn`, narrowed. -/
theorem Pn'_eq : Pn.esubst (ESub.narrow .id) = Pn' := rfl

/-- The body of the stored method. -/
abbrev tbody : ATm (S1,x) := .path (.var .here) (.var .here)

/-- **The method is read at the nested location `o.n.m`**, from the literal stored at `o.n`, with
its domain `o.n.A` and its stored coercion. -/
theorem lamAt₀ : LamAt σ₀.plain onm (.sel on LA) tbody (some .id) :=
  .field (.nested (.root rfl) rfl) rfl

abbrev c0 : Cfg [] := Cfg.init prog₀
/-- After the allocation by the direct `let`. -/
abbrev c1 : Cfg S1 := ⟨σ₀, [], .tm (.cast (.app onm Pm' on Pn') .top)⟩
abbrev c2 : Cfg S1 := ⟨σ₀, [.co .top], .tm (.app onm Pm' on Pn')⟩
/-- The head is the bare view of `o.n.m`. -/
abbrev c3 : Cfg S1 := ⟨σ₀, [.co .top], .app onm (.ret (.bare onm)) on Pn'⟩
/-- The raw phase, with the stored coercion of the method fetched. -/
abbrev c4 : Cfg S1 := ⟨σ₀, [.co .top], .appR onm (.app (.ret (.bare onm)) .id) on Pn'⟩
abbrev c5 : Cfg S1 := ⟨σ₀, [.co .top], .appR onm (.ret (.bare onm)) on Pn'⟩
/-- The method is entered: its body at the argument, the path `o.n` with the evidence `Pn'`. -/
abbrev c6 : Cfg S1 := ⟨σ₀, [.co .top], .tm (.path on Pn')⟩
/-- **The result**: the path `o.n`. -/
abbrev c7 : Cfg S1 := ⟨σ₀, [], .tm (.path on (.cast Pn' .top))⟩

/-- **The allocation gives the store of GDOT-14.**  (`c1.σ` is `σ₀` of
`NestedStore/Candidate.lean`: the literal with the metadata the term carried.) -/
theorem alloc₀ : Reach c0 c1 := Reach.real .letS

theorem store₀ : c1.σ = NestedStore.Candidate.σ₀ := rfl

/-- The store is typed at the context of GDOT-13, and at no other. -/
theorem store_ctx₀ {Γ : Ctx S1} : NStoreTy c1.σ Γ ↔ Γ = Γ₀ := by
  constructor
  · intro h
    cases h with
    | cons h₀ hv _ =>
        cases h₀
        cases hv
        rfl
  · rintro rfl
    exact typed₀

/-- Its collected table is the table of GDOT-13. -/
theorem store_seals₀ : c1.σ.seals = Ξ₀ := seals₀

theorem run₀_b : Reach c1 c2 := Reach.adm .cast

/-- The head is evaluated to the bare view of `o.n.m`. -/
theorem run₀_c : Reach c2 c3 :=
  (Reach.adm .focus).trans <| Reach.asteps <| ASteps.ev <|
    .step (.sel_c (.app_c (.unfold_c (.sel_c (.unfold_c .app_id))))) <|
    .step (.sel_c (.app_c (.unfold_c (.sel_c .unfold_ret)))) <|
    .step (.sel_c (.app_c (.unfold_c .sel_bare))) <|
    .step (.sel_c (.app_c .unfold_ret)) <|
    .step (.sel_c .app_p2_bare) <|
    .step .sel_bare .refl

/-- The field is opened: its stored coercion is fetched and the phase changes. -/
theorem run₀_d : Reach c3 c4 := Reach.adm (.opn .refl lamAt₀)

theorem run₀_e : Reach c4 c5 := Reach.asteps <| ASteps.evR <| .step .app_id .refl

/-- **The method is entered with the argument evidence.**  The evidence is substituted for the
parameter; the step does not evaluate or force it. -/
theorem run₀_f : Reach c5 c6 := Reach.real (.appFld .refl lamAt₀)

theorem run₀_g : Reach c6 c7 := Reach.adm .coPath

/-- **The connected run.** -/
theorem run₀ : Reach c0 c7 :=
  alloc₀.trans <| run₀_b.trans <| run₀_c.trans <| run₀_d.trans <| run₀_e.trans <|
    run₀_f.trans run₀_g

theorem final₀ : Final c7 := .path

/-- Final admissibility: the final configuration satisfies the invariant. -/
theorem ok_final₀ : ∃ A, Ok c7 A := Reach.ok (Ok.init prog₀_adm) run₀

/-- The configuration of the call satisfies the invariant, in the raw phase. -/
theorem ok_raw₀ : ∃ A, Ok c4 A :=
  Reach.ok (Ok.init prog₀_adm) (alloc₀.trans <| run₀_b.trans <| run₀_c.trans run₀_d)

/-- **The source run**: from the accepted program over the empty store to the path `o.n` over the
accepted store. -/
theorem erase_run₀ :
    Reds ⟨[], .nil, NestedBoundary.nested_prog⟩ ⟨S1, NestedBoundary.γ₀, .path NestedBoundary.on⟩ :=
  run_erase prog₀_adm run₀

/-- The argument evidence of the call is backed by the collected table of the store. -/
theorem arg_backed₀ : Pn'.Backed c1.σ.seals := ⟨⟨⟨trivial, trivial⟩, trivial⟩, sealN, rfl, rfl⟩

/-- The evidence of the result evaluates over the store, to a view at the path `o.n`. -/
theorem result_eval₀ :
    ∃ w, Steps Γ₀ c7.σ.seals (compile (.cast Pn' .top)) (.ret w) ∧ VwTy Γ₀ c7.σ.seals w .top ∧
      w.path = on :=
  typed₀.eval
    (.cast (.cast (.cast (.sel (PTy.unfold (T := To.rename (Rename.succ (k := .var)).lift)
      (.cast .var .id))) .top) .dnS) .top)
    ⟨arg_backed₀, trivial⟩

end NestedMachine.Candidate

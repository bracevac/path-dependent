import CoPDotBridge.Lift
import NestedMachine.Candidate
import ResultCore.Target

/-!
# The returned candidate at a public interface: admissible, run, and safe (GDOT-20, new)

```text
ret_prog = let g = λ(u : ⊤). cand in let o = g(g) in o.n.m(o.n)
cand     = ν(z : {n : μ(w. C(w))}) { n = ν(w : C(w)) { A = w.A; m = λ(v : w.A). v } }
C(w)     = {A : w.A..w.A} ∧ {m : ∀(v : w.A) w.A}
Public   = μ(z. {n : μ(w. Cp(w))})          Cp(w) = {A : ⊤..⊤} ∧ {m : ∀(v : w.A) w.A}
```

`ret_prog` is `NestedValues.Interface.ret_prog` of the accepted GDOT-18 project, extracted in
`ResultCore/Target.lean`.  There it has no admissible annotation.  In the calculus of this
project, where a sealed literal carries a certificate, it has one.

## The candidate, in any scope

* `MG`: the metadata of the candidate, in any scope: the seal `A : ⊤..⊤ as w.A` at the field `n`.
  `candA_typed`, `MG_typed`, `MG_ok`, `MG_backed`, `outerA_backed`: the literal and its metadata
  are typed, satisfy the context-free conditions at the length of the scope, and are backed, **in
  every context, at every relation, over every table**.
* `Q₀`: **the certificate**: the allocation variable `x` at `Public`, with one sealed claim, at
  `x.n`.  `Q₀_typed`, `Q₀_backed`: typed over `x : μ(z. {n : μ(w. C(w))})` in every context, and
  backed by the table of the candidate's own metadata at `x`, over every outer table.
* `candS`: the certified sealed literal.  `candS_typed` (at `Public`), `candS_backed`: in every
  context and over every table; in particular under the parameter of a function.

## The annotated program

* `client E`: the call `o.n.m(o.n)` for evidence `E` of `o`.  With `E = o` it is the caller:
  `client_typed` (in the context `g : ∀(u : ⊤) Public, o : Public`), `client_backed`:
  **backed by every table; it has no sealed claim.**
* `ret_a`, `ret_erase : ret_a.erase = ret_prog` (by `rfl`), `ret_adm`: **a closed admissible
  annotation with exactly that erasure.**

## The connected run

`ret_run : Reach c0 c12`.  The function is allocated (`run_b`); the call enters it and its body,
the certified literal, is the running term (`run_e`); **the literal arrives at the frame of `o`
and is allocated with its metadata, and the caller gets the certificate for `o`** (`run_f`,
`alloc_store`, `client_repl`); the head `o.n.m` is evaluated **through the certificate**
(`head_run`: its `fold`, `fldI`, `both` and the fetched seal); the method is opened and entered
(`run_i`, `run_k`); the result is the path `o.n` (`final`).

* `ret_ok_final`: the final configuration satisfies the invariant.
* `ret_source_run`: the run erases to a source execution of `ret_prog` that ends at `o.n` over
  the source store with the function and the candidate.
* `arg_run`: **the caller's evidence for the argument, after the allocation, evaluates over the
  reached store through the seal of the returned literal**: the claim of the certificate is
  fetched from the table at `o.n`, its lower coercion is applied, and the result is the
  suspension anchored at `o.n`.  `arg_typed_backed`: that evidence is typed and backed over the
  reached store.

## The bridge

`ret_safety`, `ret_lift`: instances of the general theorems `admissible_erasure_safety` and
`reach_annotated` of this project, for `ret_a`: every source configuration that `ret_prog`
reaches is a normal form or steps, with safe path lookup; every source execution is lifted from
this one annotation.  `ret_endpoint`: at the endpoint `o.n`.

Nothing here is a source typing rule: `ret_a` is written by hand.
-/

namespace ResultCore.Candidate

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Store Conf Reds NormForm PathSafe Lookups)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval
open CoPDotStore (AStore StoreTy LitAt LamAt ESub.openRoot ESub.narrow ESub.repl ADefs.get?)
open CoPDotMach
open CoPDotBridge
open SealPaths
open SealStore
open LocSeals
open LocSeals.Witness (LA lm ln C1 To)
open NestedStore
open NestedStore.Candidate (innerA Wn outerA keyCoh_single)
open NestedValues.Interface (S0 S1 S2 o on onm g1 cand ret_prog)

/-! ## The public interface -/

/-- `Cp(w) = {A : ⊤..⊤} ∧ {m : ∀(v : w.A) w.A}`, under one more binder. -/
abbrev Cp {s : Sig} : Ty ((s,x),x) :=
  .and (.rcd (.typ LA .top .top))
    (.rcd (.trm lm (.all (.sel (.var .here) LA) (.sel (.var (.there .here)) LA))))

/-- `{n : μ(w. Cp(w))}`, under the self. -/
abbrev Tp {s : Sig} : Ty (s,x) := .rcd (.trm ln (.mu Cp))

/-- **The public interface.** -/
abbrev Public {s : Sig} : Ty s := .mu Tp

/-! ## The candidate and its metadata, in any scope -/

/-- The seal of the nested literal, under the outer and the nested self: `A : ⊤..⊤ as w.A`, by
the suspended injection at its own anchor and `top`. -/
abbrev sealG {s : Sig} : ASeal ((s,x),x) :=
  ⟨LA, .sel (.var .here) LA, .top, .top, .dnS (.var .here) LA .top, .top⟩

/-- **The metadata of the candidate**: nothing at the outer literal, the seal at the field `n`. -/
abbrev MG {s : Sig} : Meta s := .node [] (.cons .nil ln (.node [sealG] .nil))

theorem candA_typed {s : Sig} (J : PRel s) (Γ : Ctx s) : VTy J Γ (.new To outerA) (.mu To) :=
  .new (.one (.new rfl (.sel .var) rfl
    (.cons (.one .typ) (.lam (.lam (.path .var rfl)) .id) rfl)))

theorem get_n {s : Sig} : ADefs.get? (outerA (s := s)) ln = some (.new ln C1 innerA Wn) := rfl

theorem MG_typed {s : Sig} (J : PRel s) (Γ : Ctx s) : MetaTy J Γ To outerA MG :=
  .node (fun _ h => nomatch h)
    (.cons .nil get_n (.node (fun e he => by
      cases List.mem_singleton.mp he
      exact ⟨.dnS, .top⟩) .nil))

theorem MG_ok {s : Sig} : MetaOk s.length (outerA (s := s)) MG := by
  refine .node (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
    (keyCoh_single _)
    (.cons .nil get_n (.node ?_ ?_ ?_ (keyCoh_single _) .nil))
  · intro e he
    cases List.mem_singleton.mp he
    rfl
  · intro e he
    cases List.mem_singleton.mp he
    exact ⟨trivial, trivial⟩
  · intro e he
    cases List.mem_singleton.mp he
    exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩

theorem MG_backed {s : Sig} (Ξ : SealTab s) : MetaBacked Ξ MG :=
  .node (fun _ h => nomatch h)
    (.cons .nil (.node (fun e he => by
      cases List.mem_singleton.mp he
      exact ⟨⟨_, rfl, rfl⟩, trivial⟩) .nil))

theorem outerA_backed {s : Sig} (Ξ : SealTab (s,x)) : (outerA (s := s)).Backed Ξ :=
  ⟨trivial, ⟨⟨trivial, trivial⟩, trivial, trivial⟩, trivial⟩

/-! ## The certificate -/

/-- `x.n`, for the newest variable `x`. -/
abbrev xn {s : Sig} : Path (s,x) := (Path.var .here).sel ln

/-- `x.n` at `μ(w. C(w))`, from the precise type of `x`. -/
abbrev Pxn {s : Sig} : PEv (s,x) := .sel (.unfold (.var .here)) ln

/-- **The certificate**: `x` at the public interface.  Its one sealed claim is at `x.n`. -/
abbrev Q₀ {s : Sig} : PEv (s,x) :=
  .fold Tp (.fldI (.var .here) ln
    (.fold Cp (.both (.sld xn LA .top .top) (.cast (.unfold Pxn) .p2))))

theorem Pxn_typed {s : Sig} (J : PRel (s,x)) (Γ : Ctx s) :
    PTy J (Γ.cons (.mu To)) Pxn (.mu C1) :=
  .sel (PTy.unfold (T := To) .var)

/-- It is typed over `x : μ(z. {n : μ(w. C(w))})`, at any relation and in any context. -/
theorem Q₀_typed {s : Sig} (J : PRel (s,x)) (Γ : Ctx s) :
    PTy J (Γ.cons (.mu To)) Q₀ (Public (s := s)).weaken :=
  .fold (.fldI (.fold (.both .sld (.cast (PTy.unfold (T := C1) (Pxn_typed J Γ)) .p2) rfl)) rfl)

theorem Q₀_path {s : Sig} : (Q₀ (s := s)).path = .var .here := rfl

/-- The entry of the collected table of the candidate's metadata, at `x.n`. -/
abbrev memG {s : Sig} : MemSeal (s,x) := ⟨.top, .top, .dnS xn LA .top, .top⟩

theorem tabG {s : Sig} : flatTab (MG (s := s)).flat xn LA = some memG := rfl

theorem tabG_cons {s : Sig} (Ξ : SealTab s) :
    consTab Ξ (flatTab (MG (s := s)).flat) xn LA = some memG := by
  rw [consTab_new Ξ _ (l := xn) rfl LA]
  exact tabG

/-- **It is backed by the table of the candidate's own metadata at `x`**, over any outer
table. -/
theorem Q₀_backed {s : Sig} (Ξ : SealTab s) :
    (Q₀ (s := s)).Backed (consTab Ξ (flatTab MG.flat)) :=
  ⟨⟨memG, tabG_cons Ξ, rfl, rfl⟩, trivial, trivial⟩

/-! ## The certified candidate -/

/-- **The candidate as a sealed literal with its certificate.** -/
abbrev candS {s : Sig} : ATm s := .valS To outerA MG Q₀

/-- **It is typed at the public interface**, in every context and at every relation. -/
theorem candS_typed {s : Sig} (J : PRel s) (Γ : Ctx s) : TTy J Γ candS Public :=
  .valS (candA_typed J Γ) (MG_typed J Γ) (Q₀_typed _ Γ) rfl

/-- **It is backed by every table.** -/
theorem candS_backed {s : Sig} (Ξ : SealTab s) : (candS (s := s)).Backed Ξ :=
  ⟨outerA_backed _, MG_ok, MG_backed Ξ, Q₀_backed Ξ⟩

/-- It erases to the candidate literal. -/
theorem candS_erase {s : Sig} : (candS (s := s)).erase = cand := rfl

/-! ## The caller -/

/-- `o.n` at `μ(w. Cp(w))`, for evidence `E` of `o` at the public interface. -/
abbrev RnE {s : Sig} (E : PEv (s,x)) : PEv (s,x) := .sel (.unfold E) ln
/-- `o.n` at `{A : ⊤..⊤}`: a member of the public interface. -/
abbrev RAE {s : Sig} (E : PEv (s,x)) : PEv (s,x) := .cast (.unfold (RnE E)) .p1
/-- **The argument**: `o.n` at `o.n.A`, through the lower bound of that member. -/
abbrev PargE {s : Sig} (E : PEv (s,x)) : PEv (s,x) := .cast (.cast (RnE E) .top) (.dn (RAE E) LA)
/-- The function: `o.n.m` at `∀(v : o.n.A) o.n.A`. -/
abbrev PmE {s : Sig} (E : PEv (s,x)) : PEv (s,x) := .sel (.cast (.unfold (RnE E)) .p2) lm

/-- **The call** `o.n.m(o.n)`, at `⊤`, for evidence `E` of `o`. -/
abbrev client (E : PEv S2) : ATm S2 := .cast (.app onm (PmE E) on (PargE E)) .top

/-- The type of the function. -/
abbrev Tg : Ty S0 := .all .top Public

/-- The context of the caller: the function and the object **at the public interface**. -/
abbrev Γp : Ctx S2 := (Ctx.nil.cons Tg).cons Public

theorem Rn_typed (J : PRel S2) : PTy J Γp (RnE (.var .here)) (.mu Cp) :=
  .sel (PTy.unfold (T := Tp) .var)

theorem Parg_typed (J : PRel S2) : PTy J Γp (PargE (.var .here)) (.sel on LA) :=
  .cast (.cast (Rn_typed J) .top) (.dn (.cast (PTy.unfold (T := Cp) (Rn_typed J)) .p1))

theorem Pm_typed (J : PRel S2) :
    PTy J Γp (PmE (.var .here)) (.all (.sel on LA) (.sel ((Path.var (.there .here)).sel ln) LA)) :=
  .sel (.cast (PTy.unfold (T := Cp) (Rn_typed J)) .p2)

/-- **The caller is typed at the public interface.** -/
theorem client_typed (J : PRel S2) : TTy J Γp (client (.var .here)) .top :=
  .cast (.app (Pm_typed J) rfl (Parg_typed J) rfl) .top

/-- **It has no sealed claim**: it is backed by every table. -/
theorem client_backed (Ξ : SealTab S2) : (client (.var .here)).Backed Ξ :=
  ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩, trivial⟩

/-! ## The annotated program -/

abbrev Pg : PEv S1 := .var .here
abbrev Qg : PEv S1 := .cast (.var .here) .top

/-- The continuation of the first `let`. -/
abbrev rest : ATm S1 := .lett (.app g1 Pg g1 Qg) (client (.var .here))

/-- **The annotated returned candidate**:
`let g = λ(u : ⊤). (cand sealed MG certified Q₀) in let o = g(g) in o.n.m(o.n)`. -/
abbrev ret_a : ATm S0 := .lett (.val (.lam .top candS) .id) rest

/-- **Its erasure is exactly the program of GDOT-18.** -/
theorem ret_erase : ret_a.erase = ret_prog := rfl

theorem gcall_typed (J : PRel S1) : TTy J (Ctx.nil.cons Tg) (.app g1 Pg g1 Qg) Public :=
  .app (S := .top) (T := Public) .var rfl (.cast .var .top) rfl

/-- **It is admissible**: typed at `⊤`, and backed by the empty table. -/
theorem ret_adm : Adm (Eq : PRel S0) Ctx.nil SealTab.empty ret_a .top :=
  ⟨.lett (U := .top) (.val (.lam (candS_typed _ _)) .id)
      (.lett (U := .top) (gcall_typed _) (client_typed _)),
    ⟨candS_backed _, trivial⟩, ⟨trivial, trivial, trivial⟩, client_backed _⟩

/-! ## The connected run -/

/-- The store with the function: its body is the certified literal. -/
abbrev σg : NStore S1 := NStore.nil.cons (.lam .top candS) Meta.empty

/-- **The store after the returned literal is allocated**: the function, and the candidate at its
precise type **with the metadata the term carried**.  The certificate is not in the store. -/
abbrev σ2 : NStore S2 := σg.cons (.new To outerA) MG

abbrev Pg' : PEv S1 := .cast (.var .here) .id
abbrev Qg' : PEv S1 := .cast (.cast (.var .here) .id) .top

/-- The body of the stored method. -/
abbrev tbody : ATm (S2,x) := .path (.var .here) (.var .here)

/-- The method is read at the nested location `o.n.m`, with its domain `o.n.A`. -/
theorem lamAt2 : LamAt σ2.plain onm (.sel on LA) tbody (some .id) :=
  .field (.nested (.root rfl) rfl) rfl

/-- **The collected table of the reached store has the seal of the returned literal at `o.n`.** -/
theorem seal2 : σ2.seals on LA = some memG := rfl

abbrev c0 : Cfg S0 := Cfg.init ret_a
abbrev c1 : Cfg S0 := ⟨.nil, [.lett rest], .tm (.val (.lam .top candS) .id)⟩
abbrev c2 : Cfg S1 := ⟨σg, [], .tm (.lett (.app g1 Pg' g1 Qg') (client (.var .here)))⟩
abbrev c3 : Cfg S1 := ⟨σg, [.lett (client (.var .here))], .tm (.app g1 Pg' g1 Qg')⟩
abbrev c4 : Cfg S1 := ⟨σg, [.lett (client (.var .here))], .app g1 (.ret (.bare g1)) g1 Qg'⟩
/-- **The function is entered**: its body, the certified literal with its metadata. -/
abbrev c5 : Cfg S1 := ⟨σg, [.lett (client (.var .here))], .tm candS⟩
/-- **The returned literal is allocated**, and the caller has the certificate for `o`. -/
abbrev c6 : Cfg S2 := ⟨σ2, [], .tm (client Q₀)⟩
abbrev c7 : Cfg S2 := ⟨σ2, [.co .top], .tm (.app onm (PmE Q₀) on (PargE Q₀))⟩
/-- The head is the bare view of `o.n.m`. -/
abbrev c8 : Cfg S2 := ⟨σ2, [.co .top], .app onm (.ret (.bare onm)) on (PargE Q₀)⟩
abbrev c9 : Cfg S2 := ⟨σ2, [.co .top], .appR onm (.app (.ret (.bare onm)) .id) on (PargE Q₀)⟩
abbrev c10 : Cfg S2 := ⟨σ2, [.co .top], .appR onm (.ret (.bare onm)) on (PargE Q₀)⟩
/-- The method is entered: its body at the argument, the path `o.n` with the caller's evidence. -/
abbrev c11 : Cfg S2 := ⟨σ2, [.co .top], .tm (.path on (PargE Q₀))⟩
/-- **The result**: the path `o.n`. -/
abbrev c12 : Cfg S2 := ⟨σ2, [], .tm (.path on (.cast (PargE Q₀) .top))⟩

/-- **The caller after the allocation is the caller with the certificate for `o`**: the
replacement that the allocation step performs. -/
theorem client_repl : (client (.var .here)).esubst (ESub.repl Q₀) = client Q₀ := rfl

/-- The identity coercion of a value. -/
theorem id_run {s : Sig} (σ : NStore s) (w : View s) : SSteps σ (.app (.ret w) .id) (.ret w) :=
  .step .app_id .refl

/-- The view of `o.n` that the certificate gives: the fetched seal over the nested location, and
the nested location itself. -/
abbrev Wn2 : View S2 := .both (.wrap (.typ LA (.dnS on LA .top) .top) (.bare on)) (.bare on)

/-- **The certificate evaluates over the reached store**: its claim is fetched from the table at
`o.n`; the result is the view of `o` through the field `n`. -/
theorem cert_run : SSteps σ2 (compile (Q₀ (s := S1))) (.ret (.fldI o ln Wn2)) :=
  .step (.fold_c (.fldI_c (.fold_c (.both_l (.sld seal2))))) <|
  .step (.fold_c (.fldI_c (.fold_c (.both_r (.app_c (.unfold_c (.sel_c .unfold_ret))))))) <|
  .step (.fold_c (.fldI_c (.fold_c (.both_r (.app_c (.unfold_c .sel_bare)))))) <|
  .step (.fold_c (.fldI_c (.fold_c (.both_r (.app_c .unfold_ret))))) <|
  .step (.fold_c (.fldI_c (.fold_c (.both_r .app_p2_bare)))) <|
  .step (.fold_c (.fldI_c (.fold_c .both_ret))) <|
  .step (.fold_c (.fldI_c .fold_ret)) <|
  .step (.fold_c .fldI_ret) <|
  .step .fold_ret .refl

/-- **The head `o.n.m` is evaluated through the certificate**, to its bare view. -/
theorem head_run : SSteps σ2 (compile (PmE (Q₀ (s := S1)))) (.ret (.bare onm)) :=
  (cert_run.map (fun e => .sel (.app (.unfold (.sel (.unfold e) ln)) .p2) lm)
    (fun _ _ h => .sel_c (.app_c (.unfold_c (.sel_c (.unfold_c h)))))).trans <|
  .step (.sel_c (.app_c (.unfold_c (.sel_c .unfold_ret)))) <|
  .step (.sel_c (.app_c (.unfold_c (.sel_fldI rfl)))) <|
  .step (.sel_c (.app_c .unfold_ret)) <|
  .step (.sel_c (.app_p2_both rfl)) <|
  .step .sel_bare .refl

theorem run_a : Reach c0 c1 := Reach.adm (.lett trivial)
/-- The function is allocated. -/
theorem run_b : Reach c1 c2 := Reach.real .letVal
theorem run_c : Reach c2 c3 := Reach.adm (.lett trivial)
theorem run_d : Reach c3 c4 :=
  (Reach.adm .focus).trans <| Reach.asteps <| ASteps.ev (id_run σg _)
/-- **The real call**: the body of the function, the certified literal, is the running term. -/
theorem run_e : Reach c4 c5 :=
  Reach.real (.app (l := g1) (S := .top) (t := candS) .refl (.root rfl))
/-- **The returned literal arrives at the frame of `o` and is allocated with its metadata; the
caller gets the certificate for `o`.** -/
theorem run_f : Reach c5 c6 := Reach.real .letValS
theorem run_g : Reach c6 c7 := Reach.adm .cast
/-- **The head is evaluated through the certificate.** -/
theorem run_h : Reach c7 c8 :=
  (Reach.adm .focus).trans <| Reach.asteps <| ASteps.ev head_run
/-- The field is opened: its stored coercion is fetched and the phase changes. -/
theorem run_i : Reach c8 c9 := Reach.adm (.opn .refl lamAt2)
theorem run_j : Reach c9 c10 := Reach.asteps <| ASteps.evR <| .step .app_id .refl
/-- The method is entered with the caller's argument evidence. -/
theorem run_k : Reach c10 c11 := Reach.real (.appFld .refl lamAt2)
theorem run_l : Reach c11 c12 := Reach.adm .coPath

/-- **The connected run**: function allocation, the call, allocation of the returned literal,
use of the certificate, and the final call returning `o.n`. -/
theorem ret_run : Reach c0 c12 :=
  run_a.trans <| run_b.trans <| run_c.trans <| run_d.trans <| run_e.trans <| run_f.trans <|
    run_g.trans <| run_h.trans <| run_i.trans <| run_j.trans <| run_k.trans run_l

theorem final : Final c12 := .path

/-- The store of the reached configurations is the store with the metadata. -/
theorem alloc_store : c6.σ = σ2 ∧ c12.σ = σ2 := ⟨rfl, rfl⟩

/-- **The final configuration satisfies the invariant.** -/
theorem ret_ok_final : ∃ A, Ok c12 A := Reach.ok (Ok.init ret_adm) ret_run

/-- The source store at the end: the function and the candidate. -/
abbrev γc : Store S2 := (Store.nil.cons (.lam .top cand)).cons NestedValues.Interface.candVal

/-- **The run erases to a source execution of the exact program**, ending at the path `o.n`. -/
theorem ret_source_run : Reds ⟨[], .nil, ret_prog⟩ ⟨S2, γc, .path on⟩ :=
  run_erase ret_adm ret_run

/-! ## The caller's argument evidence, against the metadata of the returned literal -/

/-- **After the allocation, the caller's evidence for `o.n : o.n.A` evaluates over the reached
store through the seal of the returned literal.**  The claim of the certificate is fetched from
the table at `o.n` (`cert_run`); the public member `{A : ⊤..⊤}` is the fetched seal; its lower
coercion, the suspended injection of the literal's own metadata, is applied (`dn_typ`,
`app_dnS`).  The result is the suspension anchored at `o.n`. -/
theorem arg_run : SSteps σ2 (compile (PargE (Q₀ (s := S1)))) (.ret (.inj on LA Wn2)) :=
  (cert_run.map (fun e => .app (.app (.sel (.unfold e) ln) .top) (.dn (RAE Q₀) LA))
    (fun _ _ h => .app_c (.app_c (.sel_c (.unfold_c h))))).trans <|
  .step (.app_c (.app_c (.sel_c .unfold_ret))) <|
  .step (.app_c (.app_c (.sel_fldI rfl))) <|
  .step (.app_c .app_top) <|
  .step .app_dn <|
  (cert_run.map (fun e => .dn (.ret Wn2) LA (.app (.unfold (.sel (.unfold e) ln)) .p1))
    (fun _ _ h => .dn_r (.app_c (.unfold_c (.sel_c (.unfold_c h)))))).trans <|
  .step (.dn_r (.app_c (.unfold_c (.sel_c .unfold_ret)))) <|
  .step (.dn_r (.app_c (.unfold_c (.sel_fldI rfl)))) <|
  .step (.dn_r (.app_c .unfold_ret)) <|
  .step (.dn_r .app_p1_both) <|
  .step .dn_typ <|
  .step (.dn_l .app_dnS) <|
  .step .dn_bare .refl

/-- That evidence is typed and backed over the reached store: from the invariant of the
configuration in which the method has been entered. -/
theorem arg_typed_backed :
    ∃ (Γ : Ctx S2) (T : Ty S2), NStoreTy σ2 Γ ∧ PTy (Joinable Γ) Γ (PargE (Q₀ (s := S1))) T ∧
      (PargE (Q₀ (s := S1))).Backed σ2.seals := by
  have hreach : Reach c0 c11 :=
    run_a.trans <| run_b.trans <| run_c.trans <| run_d.trans <| run_e.trans <| run_f.trans <|
      run_g.trans <| run_h.trans <| run_i.trans <| run_j.trans run_k
  obtain ⟨A, h⟩ := Reach.ok (Ok.init ret_adm) hreach
  cases h with
  | intro hσ hr hrb hK hKb =>
      cases hr with
      | tm ht =>
          cases ht with
          | path hP hp => exact ⟨_, _, hσ, hP, hrb⟩

/-- Without the entry at `o.n` the certificate is not backed: its claim has nothing to name. -/
theorem cert_needs_seal {Ξ : SealTab S2} (h : Ξ on LA = none) : ¬ (Q₀ (s := S1)).Backed Ξ := by
  rintro ⟨⟨m, hm, _⟩, _⟩
  rw [h] at hm
  cases hm

/-! ## The bridge -/

/-- The statement of safety at a source configuration. -/
abbrev SafeAt (d : Conf) : Prop :=
  (NormForm d.tm ∨ ∃ d', PDot.Source.Step d d') ∧ (∀ p, d.tm = .path p → PathSafe d.store p)

/-- **Source safety of the returned candidate**: every configuration the pinned reduction reaches
from `ret_prog` is a normal form or steps, and a path in focus has safe lookup.  An instance of
the general theorem of this project, for the annotation `ret_a`. -/
theorem ret_safety {d : Conf} (hd : Reds ⟨[], .nil, ret_prog⟩ d) : SafeAt d :=
  admissible_erasure_safety ret_adm hd

/-- **Lifting**: every source execution of `ret_prog` is the erasure of a machine run from the one
annotation `ret_a`, whose configurations satisfy the invariant. -/
theorem ret_lift {c : Conf} (hc : Reds ⟨[], .nil, ret_prog⟩ c) :
    ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
      MSteps (Cfg.init ret_a) st ρ ∧ Ok st ((Ty.top).rename ρ) ∧ st.erase = c :=
  reach_annotated ret_adm hc

/-- At the endpoint of the execution above. -/
theorem ret_endpoint : SafeAt ⟨S2, γc, .path on⟩ := ret_safety ret_source_run

theorem ret_endpoint_path : PathSafe γc on := ret_endpoint.2 _ rfl

end ResultCore.Candidate

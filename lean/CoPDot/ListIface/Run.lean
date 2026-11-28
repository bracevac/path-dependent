import ListIface.Client

/-!
# The program runs: `cons`, then `head`, returns the element (GDOT-25, new)

A pinned-source execution of `prog`, and the stored literals and lookups along it.  The
reduction is the vendored one, unchanged.

**The execution**, `prog_run : Reds c0 c11`, eleven steps.

```text
r1   let-val   the Boolean module is allocated at b
r2   let-val   the list module is allocated at lists
r3   let-val   the type argument is allocated at u
r4   let-val   the element is allocated at e
r5   app       lists.cons u: cons is looked up in the stored module (look_cons)
r6   let-val   its result, a function of the head, is allocated at c1
r7   app       c1 e
r8   let-val   its result, a function of the tail, is allocated at c2
r9   app       c2 lists.nil: the argument is the path lists.nil; the result is the cell literal
r10  let-val   the cell is allocated at xs
r11  app       xs.head e: head is looked up in the stored cell (look_head); the result is e
```

`prog_end`: the last term is the path `e`, the element that was supplied, and it is a normal
form.  `prog_end_safe`.  `prog_lifted`: the execution is lifted from an annotation given by the
elaboration of the source derivation, by the general theorem.  No annotated run is written.

**What is stored.**  `stores`: at `b` the Boolean module; at `lists` the list module; at `xs` the
cell `ν(r : …) { A = u.T; isEmpty = λ. b.false; head = λ. e; tail = λ. lists.nil }`.

**Lookups in the final store.**

* `look_nil`: `lists.nil` is the stored literal `nil`.  `look_nil_isEmpty`: its `isEmpty` is
  `λ(x : ⊤). b.true`.
* `look_isEmpty`: the cell's `isEmpty` is `λ(x : ⊤). b.false`.  `look_tail`: its `tail` is
  `λ(x : ⊤). lists.nil`.
* `look_true`, `look_false`: `b.true` and `b.false` are the two Church Booleans.

**Divergence.**  `loop_step`: with the loop object at the newest variable `d`, the term
`d.loop q` steps to itself.  `loop_diverges`: every configuration reachable from it is that
configuration, and its term is not a normal form.  `nil_head_run`: in the final store,
`lists.nil.head e` reaches such a configuration in two steps: the `head` of the stored `nil` is
looked up, its body allocates the loop object, and the loop is entered.  `nil_head_diverges`.
-/

namespace ListIface

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Conf Red Step Reds LStep Lookups NormForm)
open CoPDotProbe (PRel Conv)
open CoPDotAnn (ATm)
open CoPDotEval (SealTab)
open CoPDotMach
open SealStore (Adm)
open SealSource
open ResultCore.Candidate (SafeAt)

/-! ## Scopes and variables

The variables in the order of their allocation: `b`, `lists`, `u`, `e`, `c1`, `c2`, `xs`. -/

abbrev K1 : Sig := ([] : Sig),x
abbrev K2 : Sig := K1,x
abbrev K3 : Sig := K2,x
abbrev K4 : Sig := K3,x
abbrev K5 : Sig := K4,x
abbrev K6 : Sig := K5,x
abbrev K7 : Sig := K6,x

/-- After `e`. -/
abbrev b_4 : Path K4 := .var (.there (.there (.there .here)))
abbrev l_4 : Path K4 := .var (.there (.there .here))
abbrev u_4 : Path K4 := .var (.there .here)

/-- After `c1`. -/
abbrev b_5 : Path K5 := .var (.there (.there (.there (.there .here))))
abbrev l_5 : Path K5 := .var (.there (.there (.there .here)))
abbrev u_5 : Path K5 := .var (.there (.there .here))
abbrev e_5 : Path K5 := .var (.there .here)

/-- After `c2`. -/
abbrev b_6 : Path K6 := .var (.there (.there (.there (.there (.there .here)))))
abbrev l_6 : Path K6 := .var (.there (.there (.there (.there .here))))
abbrev u_6 : Path K6 := .var (.there (.there (.there .here)))
abbrev e_6 : Path K6 := .var (.there (.there .here))

/-- After `xs`. -/
abbrev b_7 : Path K7 := .var (.there (.there (.there (.there (.there (.there .here))))))
abbrev l_7 : Path K7 := .var (.there (.there (.there (.there (.there .here)))))
abbrev u_7 : Path K7 := .var (.there (.there (.there (.there .here))))
abbrev e_7 : Path K7 := .var (.there (.there (.there .here)))
abbrev xs_7 : Path K7 := .var .here

/-! ## Stores and configurations -/

abbrev γ1 : Store K1 := Store.nil.cons boolVal
abbrev γ2 : Store K2 := γ1.cons (listVal b0)
abbrev γ3 : Store K3 := γ2.cons targVal
abbrev γ4 : Store K4 := γ3.cons eltVal
/-- `c1`: `cons` after its type argument. -/
abbrev γ5 : Store K5 := γ4.cons (cons1 b_4 l_4 u_4)
/-- `c2`: `cons` after its type argument and its head. -/
abbrev γ6 : Store K6 := γ5.cons (cons2 b_5 l_5 u_5 e_5)
/-- `xs`: the cell, with the head `e` and the tail `lists.nil`. -/
abbrev γ7 : Store K7 := γ6.cons (cellVal b_6 l_6 (.sel u_6 LT) e_6 (l_6.sel lNil))

abbrev c0 : Conf := ⟨[], .nil, prog⟩
abbrev c1 : Conf := ⟨K1, γ1, .lett (.val (listVal b0)) client⟩
abbrev c2 : Conf := ⟨K2, γ2, client⟩
abbrev c3 : Conf := ⟨K3, γ3, rest1⟩
abbrev c4 : Conf := ⟨K4, γ4, rest2⟩
/-- `lists.cons u` has returned a function. -/
abbrev c5 : Conf := ⟨K4, γ4, .lett (.val (cons1 b_4 l_4 u_4)) rest3⟩
abbrev c6 : Conf := ⟨K5, γ5, rest3⟩
/-- `c1 e` has returned a function. -/
abbrev c7 : Conf := ⟨K5, γ5, .lett (.val (cons2 b_5 l_5 u_5 e_5)) rest4⟩
abbrev c8 : Conf := ⟨K6, γ6, rest4⟩
/-- `c2 lists.nil` has returned the cell literal. -/
abbrev c9 : Conf :=
  ⟨K6, γ6, .lett (.val (cellVal b_6 l_6 (.sel u_6 LT) e_6 (l_6.sel lNil))) rest5⟩
abbrev c10 : Conf := ⟨K7, γ7, rest5⟩
/-- `xs.head e` has returned the element. -/
abbrev c11 : Conf := ⟨K7, γ7, .path e_7⟩

/-! ## The steps -/

theorem r1 : Step c0 c1 := ⟨_, .red_let_val⟩
theorem r2 : Step c1 c2 := ⟨_, .red_let_val⟩
theorem r3 : Step c2 c3 := ⟨_, .red_let_val⟩
theorem r4 : Step c3 c4 := ⟨_, .red_let_val⟩

/-- `lists.cons` is the stored `cons`. -/
theorem look_cons : LStep γ4 (.defp (l_4.sel lCons)) (.defv (consVal b_4 l_4)) :=
  .lookup_sel_v (T := ImplC b_4) (ds := modDefs b_4)
    (r := .defv (consVal (up b_4) (.var .here))) .lookup_var rfl

/-- **`lists.cons u`.** -/
theorem r5 : Step c4 c5 :=
  ⟨_, .red_let_tgt
    (.red_app (T := TParam) (t := .val (cons1 (up b_4) (up l_4) (.var .here)))
      (.step look_cons .refl))⟩

theorem r6 : Step c5 c6 := ⟨_, .red_let_val⟩

/-- **`c1 e`.** -/
theorem r7 : Step c6 c7 :=
  ⟨_, .red_let_tgt
    (.red_app (T := .sel u_5 LT) (t := .val (cons2 (up b_5) (up l_5) (up u_5) (.var .here)))
      (.step .lookup_var .refl))⟩

theorem r8 : Step c7 c8 := ⟨_, .red_let_val⟩

/-- **`c2 lists.nil`**: the result is the cell literal, with the path `lists.nil` as its tail. -/
theorem r9 : Step c8 c9 :=
  ⟨_, .red_let_tgt
    (.red_app (T := ListOf l_6 (.sel u_6 LT))
      (t := .val (cellVal (up b_6) (up l_6) (.sel (up u_6) LT) (up e_6) (.var .here)))
      (.step .lookup_var .refl))⟩

/-- **The cell is allocated.** -/
theorem r10 : Step c9 c10 := ⟨_, .red_let_val⟩

/-- `xs.head` is the stored `head` of the cell: `λ(x : ⊤). e`. -/
theorem look_head : LStep γ7 (.defp (xs_7.sel lHead)) (.defv (.lam .top (.path (up e_7)))) :=
  .lookup_sel_v (T := ListC b_7 l_7 (.sel u_7 LT) (.sel u_7 LT))
    (ds := cellDefs b_7 (.sel u_7 LT) e_7 (l_7.sel lNil))
    (r := .defv (.lam .top (.path (up (up e_7))))) .lookup_var rfl

/-- **`xs.head e`** returns the element. -/
theorem r11 : Step c10 c11 :=
  ⟨_, .red_app (T := .top) (t := .path (up e_7)) (.step look_head .refl)⟩

/-- **The execution.** -/
theorem prog_run : Reds c0 c11 :=
  .step r1 (.step r2 (.step r3 (.step r4 (.step r5 (.step r6 (.step r7 (.step r8 (.step r9
    (.step r10 (.step r11 .refl))))))))))

/-- **The result is the element that was supplied**: the path `e`, a normal form. -/
theorem prog_end :
    c11.tm = .path e_7 ∧ NormForm c11.tm ∧ γ7.get (.there (.there (.there .here))) = eltVal :=
  ⟨rfl, .nf_path, rfl⟩

theorem prog_end_safe : SafeAt c11 := prog_safety prog_run

/-- **The execution is lifted from a source-derived annotation**, by the general theorem. -/
theorem prog_lifted :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a Elt ∧ a.erase = prog ∧
      ∃ (st : Cfg K7) (ρ : Rename [] K7),
        MSteps (Cfg.init a) st ρ ∧ Ok st ((Elt : Ty []).rename ρ) ∧ st.erase = c11 :=
  ResultSource.lift_known prog_src prog_run

/-! ## The stored literals -/

/-- **The store entries**: the Boolean module, the list module and the cell. -/
theorem stores :
    γ7.get (.there (.there (.there (.there (.there (.there .here)))))) = boolVal ∧
      γ7.get (.there (.there (.there (.there (.there .here))))) = listVal b_7 ∧
      γ7.get .here = cellVal b_7 l_7 (.sel u_7 LT) e_7 (l_7.sel lNil) :=
  ⟨rfl, rfl, rfl⟩

/-- **`lists.nil` is the stored literal `nil`.** -/
theorem look_nil : LStep γ7 (.defp (l_7.sel lNil)) (.defv (nilVal b_7 l_7)) :=
  .lookup_sel_v (T := ImplC b_7) (ds := modDefs b_7)
    (r := .defv (nilVal (up b_7) (.var .here))) .lookup_var rfl

/-- The `isEmpty` of `nil` is `λ(x : ⊤). b.true`. -/
theorem look_nil_isEmpty :
    LStep γ7 (.defp ((l_7.sel lNil).sel lIsEmpty))
      (.defv (.lam .top (.path ((up b_7).sel lTrue)))) :=
  .lookup_sel_v (r := .defv (.lam .top (.path ((up (up b_7)).sel lTrue)))) look_nil rfl

/-- The `isEmpty` of the cell is `λ(x : ⊤). b.false`. -/
theorem look_isEmpty :
    LStep γ7 (.defp (xs_7.sel lIsEmpty)) (.defv (.lam .top (.path ((up b_7).sel lFalse)))) :=
  .lookup_sel_v (T := ListC b_7 l_7 (.sel u_7 LT) (.sel u_7 LT))
    (ds := cellDefs b_7 (.sel u_7 LT) e_7 (l_7.sel lNil))
    (r := .defv (.lam .top (.path ((up (up b_7)).sel lFalse)))) .lookup_var rfl

/-- The `tail` of the cell is `λ(x : ⊤). lists.nil`. -/
theorem look_tail :
    LStep γ7 (.defp (xs_7.sel lTail)) (.defv (.lam .top (.path (up (l_7.sel lNil))))) :=
  .lookup_sel_v (T := ListC b_7 l_7 (.sel u_7 LT) (.sel u_7 LT))
    (ds := cellDefs b_7 (.sel u_7 LT) e_7 (l_7.sel lNil))
    (r := .defv (.lam .top (.path (up (up (l_7.sel lNil)))))) .lookup_var rfl

/-- `b.true` and `b.false` are the two Church Booleans. -/
theorem look_true : LStep γ7 (.defp (b_7.sel lTrue)) (.defv iftTrue) :=
  .lookup_sel_v (T := BoolImplC) (ds := boolDefs) (r := .defv iftTrue) .lookup_var rfl

theorem look_false : LStep γ7 (.defp (b_7.sel lFalse)) (.defv iftFalse) :=
  .lookup_sel_v (T := BoolImplC) (ds := boolDefs) (r := .defv iftFalse) .lookup_var rfl

/-! ## Divergence -/

/-- The configuration of the loop: the loop object at the newest variable `d`, and `d.loop q`. -/
abbrev loopConf {t : Sig} (γ : Store t) (q : Path (t,x)) : Conf :=
  ⟨(t,x), γ.cons loopVal, .app ((Path.var .here).sel lLoop) q⟩

/-- **`d.loop q` steps to itself.** -/
theorem loop_step {t : Sig} (γ : Store t) (q : Path (t,x)) :
    Step (loopConf γ q) (loopConf γ q) :=
  ⟨_, .red_app (T := .top) (t := .app ((Path.var (.there .here)).sel lLoop) (.var .here))
    (.step (.lookup_sel_v (T := LoopC)
      (ds := .cons .nil
        (.trm lLoop
          (.defv (.lam .top (.app ((Path.var (.there .here)).sel lLoop) (.var .here))))))
      (r := .defv (.lam .top (.app ((Path.var (.there .here)).sel lLoop) (.var .here))))
      .lookup_var rfl) .refl)⟩

/-- A configuration whose only step is to itself reaches only itself. -/
theorem reds_fixed {c : Conf} (hc : ∀ c', Step c c' → c' = c) {d : Conf} (h : Reds c d) :
    d = c := by
  induction h with
  | refl => rfl
  | step hs _ ih =>
      have := hc _ hs
      subst this
      exact ih hc

/-- **The loop diverges**: every configuration reachable from it is the loop configuration, and
its term is not a normal form. -/
theorem loop_diverges {t : Sig} (γ : Store t) (q : Path (t,x)) {d : Conf}
    (h : Reds (loopConf γ q) d) : d = loopConf γ q ∧ ¬ NormForm d.tm := by
  have hd : d = loopConf γ q :=
    reds_fixed (fun c' hs => by
      obtain ⟨_, h1⟩ := hs
      obtain ⟨_, h2⟩ := loop_step γ q
      exact (Red.det h1 h2).1) h
  subst hd
  exact ⟨rfl, fun hn => nomatch hn⟩

/-- **The `head` of the stored `nil` enters the loop**: `lists.nil.head e`, in the final store,
in two steps. -/
theorem nil_head_run :
    Reds ⟨K7, γ7, .app ((l_7.sel lNil).sel lHead) e_7⟩ (loopConf γ7 (up e_7)) :=
  .step
    ⟨_, .red_app (T := .top) (t := diverge)
      (.step (.lookup_sel_v (r := .defv (.lam .top diverge)) look_nil rfl) .refl)⟩
    (.step ⟨_, .red_let_val⟩ .refl)

/-- **It diverges.** -/
theorem nil_head_diverges {d : Conf}
    (h : Reds (loopConf γ7 (up e_7)) d) : d = loopConf γ7 (up e_7) ∧ ¬ NormForm d.tm :=
  loop_diverges γ7 (up e_7) h

end ListIface

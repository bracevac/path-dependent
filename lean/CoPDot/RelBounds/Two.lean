import RelBounds.Instances
import ResultSource.Lifted

/-!
# A later cyclic member over two independently returned objects (GDOT-23, new)

```text
two_prog =
  let g  = λ(u : ⊤). cand in
  let o1 = g(g) in
  let o2 = g(g) in
  let e  = ν(z : E(z)) { B = z.B ∧ (o1.n.A ∧ o2.n.A); k = λ(v : z.B). v } in
  e.k(o1.n)

E(z) = {B : (z.B ∧ (o1.n.A ∧ o2.n.A))..(z.B ∧ (o1.n.A ∧ o2.n.A))} ∧ {k : ∀(v : z.B) z.B}
```

The two calls of `g` return two objects.  Each reaches its caller at the ordinary type `Public`,
by an ordinary `let`: **no claim at `o1`, none at `o2`** (`caller_no_claim`).  The later literal
is the instance `F = self ∧ rel`, `R = o1.n.A ∧ o2.n.A` of the family: its member is defined
through itself and through both older selections.

* `two_low`: `⊤ <: o1.n.A ∧ o2.n.A`, in the environment of the allocation variable of `e`, from
  the public types of `o1` and `o2` (`pub_low`, twice).
* `two_lit_pub`: **the later literal at its intended interface**
  `μ(z. {B : ⊤..⊤} ∧ {k : ∀(v : z.B) z.B})`, by the general theorem `lit_pub`.  Its stored tree
  is the relative one, `B : (o1.n.A ∧ o2.n.A)..⊤`; that tree fits by `tree_fits`.
* `two_client`: `e.k(o1.n)`, by `client_pub`; the method parameter is `z.B`.
* **`two_src : STy nil ∅ two_prog ⊤`.**  `two_adm`, `two_safety`, `two_lift`: admissibility with
  exact erasure, safety of every reachable configuration, and lifting of every execution from
  one annotation, by the accepted theorems.
* **Two anchors.**  `anchors_distinct`: `o1.n` and `o2.n` are different paths, with different
  roots.  `two_stores`: in the store of the execution below, the variables `o1` and `o2` are two
  entries, each the candidate literal.  They are two allocations, not one object under two
  names: each call of `g` allocates its result (`r3`, `r5`).
* `two_run : Reds ⟨[], nil, two_prog⟩ c7`: a pinned-source execution in seven steps, ending at
  the path `o1.n` after the call of `e.k` (`r7`).  `two_end_safe`.  `two_lifted`: it is lifted
  from an annotation that the elaboration of `two_src` gives, by the general theorem.

No annotated run is written by hand.
-/

namespace RelBounds.Two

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
open ResultCore.Candidate (Cp Tp Public SafeAt)
open ResultSource.Candidate (cand fun_src call_src Tg)
open PublicClaim.Control (LB lk)
open RelBounds

abbrev S3 : Sig := S2,x
abbrev S4 : Sig := S3,x

/-! ## The program -/

/-- `g`, after `o1`. -/
abbrev g2 : Path S2 := .var (.there .here)

/-- **The two anchors**, in the scope of `g`, `o1`, `o2`. -/
abbrev o1n : Path S3 := (Path.var (.there .here)).sel ln
abbrev o2n : Path S3 := (Path.var .here).sel ln

/-- The outer type of the later member: `o1.n.A ∧ o2.n.A`. -/
abbrev R2 : Ty S3 := .and (.sel o1n LA) (.sel o2n LA)

/-- **The later literal**: `ν(z : E(z)) { B = z.B ∧ (o1.n.A ∧ o2.n.A); k = λ(v : z.B). v }`. -/
abbrev lit2 : Tm S3 := litOf fCyc R2

/-- `o1.n`, under `e`. -/
abbrev o1n4 : Path S4 := (Path.var (.there (.there .here))).sel ln

/-- `e.k(o1.n)`. -/
abbrev client2 : Tm S4 := .app ((Path.var .here).sel lk) o1n4

abbrev rest3 : Tm S3 := .lett lit2 client2
abbrev rest2 : Tm S2 := .lett (.app g2 g2) rest3

/-- **The program.** -/
abbrev two_prog : Tm [] := .lett (.val (.lam .top cand)) (.lett (.app g1 g1) rest2)

/-- The definition of the later member mentions both older selections. -/
theorem member_def : Vof fCyc R2 =
    .and (.sel (.var .here) LB)
      (.and (.sel ((Path.var (.there (.there .here))).sel ln) LA)
        (.sel ((Path.var (.there .here)).sel ln) LA)) := rfl

/-- **The two anchors are different paths, at different variables.** -/
theorem anchors_distinct : o1n ≠ o2n ∧ o1n.root ≠ o2n.root :=
  ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

/-! ## The source derivation -/

abbrev Γ1 : Ctx S1 := Ctx.nil.cons Tg
abbrev Γ2 : Ctx S2 := Γ1.cons Public
abbrev Γ3 : Ctx S3 := Γ2.cons Public
abbrev Δ3 : SCl S3 := SCl.empty.lift.lift.lift

/-- **The callers of the two returned objects have no claim.** -/
theorem caller_no_claim : NoClaims (SCl.empty.lift.lift : SCl S2) ∧ NoClaims Δ3 :=
  ⟨NoClaims.empty.lift.lift, NoClaims.empty.lift.lift.lift⟩

/-- The second call, `g(g)` after `o1`, at `Public`. -/
def call2_src : STy Γ2 SCl.empty.lift.lift (.app g2 g2) Public :=
  .ty_all_elim (S := .top) (T := Public) (.ty_var rfl) (.ty_sub (.ty_var rfl) .subtyp_top)

/-- **`⊤ <: o1.n.A ∧ o2.n.A`, in the environment of the allocation variable of the later
literal**: the two public lower bounds. -/
def two_low :
    SSub (Γ3.cons (.mu (Eof fCyc R2))) (Δ3.cons (claims (treeOf fCyc R2).flat))
      (Ty.top : Ty S3).weaken R2.weaken :=
  .subtyp_and2 (pub_low (y := .there (.there .here)) rfl) (pub_low (y := .there .here) rfl)

/-- **The later literal at its intended interface**, by the general construction. -/
def two_lit_pub : STy Γ3 Δ3 lit2 (PubL .top) := lit_pub fCyc R2 .top Γ3 Δ3 two_low

/-- The tree that is stored for it: `B : (o1.n.A ∧ o2.n.A)..⊤`. -/
theorem two_tree : treeOf fCyc R2 = .node [⟨LB, Vof fCyc R2, R2.weaken, .top⟩] .nil := rfl

/-- **The call `e.k(o1.n)`**, with `e` at its public type. -/
def two_client : STy (Γ3.cons (PubL .top)) Δ3.lift client2 (.sel (.var .here) LB) :=
  client_pub .top Γ3 _ (.ty_sub (pub_n (y := .there (.there .here)) rfl) .subtyp_top)

/-- **The source derivation.** -/
def two_src : STy .nil SCl.empty two_prog .top :=
  .ty_let fun_src
    (.ty_let (U := .top) call_src
      (.ty_let (U := .top) call2_src
        (.ty_let two_lit_pub (.ty_sub two_client .subtyp_top))))

theorem two_typed : Nonempty (STy .nil SCl.empty two_prog .top) := ⟨two_src⟩

theorem two_adm :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = two_prog :=
  source_adm two_src

theorem two_safety {d : Conf} (hd : Reds ⟨[], .nil, two_prog⟩ d) : SafeAt d :=
  source_safety two_src hd

theorem two_lift :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = two_prog ∧
      ∀ {c : Conf}, Reds ⟨[], .nil, two_prog⟩ c →
        ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
          MSteps (Cfg.init a) st ρ ∧ Ok st ((Ty.top).rename ρ) ∧ st.erase = c :=
  source_lift two_src

/-! ## A source execution -/

/-- The stores: the function; the first object; the second object; the later module. -/
abbrev γ1 : Store S1 := Store.nil.cons (.lam .top cand)
abbrev γ2 : Store S2 := γ1.cons candVal
abbrev γ3 : Store S3 := γ2.cons candVal
abbrev γ4 : Store S4 := γ3.cons (.new (Eof fCyc R2) (defsOf fCyc R2))

abbrev c0 : Conf := ⟨[], .nil, two_prog⟩
abbrev c1 : Conf := ⟨S1, γ1, .lett (.app g1 g1) rest2⟩
/-- The first call has returned the candidate literal. -/
abbrev c2 : Conf := ⟨S1, γ1, .lett cand rest2⟩
/-- It is allocated at `o1`. -/
abbrev c3 : Conf := ⟨S2, γ2, rest2⟩
/-- The second call has returned the candidate literal. -/
abbrev c4 : Conf := ⟨S2, γ2, .lett cand rest3⟩
/-- It is allocated at `o2`. -/
abbrev c5 : Conf := ⟨S3, γ3, rest3⟩
/-- The later module is allocated at `e`. -/
abbrev c6 : Conf := ⟨S4, γ4, client2⟩
/-- Its method has returned its argument, `o1.n`. -/
abbrev c7 : Conf := ⟨S4, γ4, .path o1n4⟩

theorem r1 : Step c0 c1 := ⟨_, .red_let_val⟩

theorem r2 : Step c1 c2 :=
  ⟨_, .red_let_tgt (.red_app (T := .top) (t := cand) (.step .lookup_var .refl))⟩

/-- **The first object is allocated.** -/
theorem r3 : Step c2 c3 := ⟨_, .red_let_val⟩

theorem r4 : Step c3 c4 :=
  ⟨_, .red_let_tgt (.red_app (T := .top) (t := cand) (.step .lookup_var .refl))⟩

/-- **The second object is allocated**, at another variable. -/
theorem r5 : Step c4 c5 := ⟨_, .red_let_val⟩

theorem r6 : Step c5 c6 := ⟨_, .red_let_val⟩

/-- **The method of the later module is looked up at `e.k` and applied to `o1.n`.** -/
theorem r7 : Step c6 c7 :=
  ⟨_, .red_app (T := .sel (.var .here) LB) (t := .path (.var .here))
    (.step (.lookup_sel_v .lookup_var rfl) .refl)⟩

/-- **The execution.** -/
theorem two_run : Reds c0 c7 :=
  .step r1 (.step r2 (.step r3 (.step r4 (.step r5 (.step r6 (.step r7 .refl))))))

theorem two_end : c7.tm = .path o1n4 ∧ NormForm c7.tm := ⟨rfl, .nf_path⟩

/-- **Two entries of the store hold the two objects**: after both allocations the variables `o1`
and `o2` are different variables, each bound to the candidate literal. -/
theorem two_stores :
    γ3.get (.there .here) = candVal ∧ γ3.get .here = candVal ∧
      (BVar.there .here : BVar S3 .var) ≠ .here :=
  ⟨rfl, rfl, fun h => nomatch h⟩

theorem two_end_safe : SafeAt c7 := two_safety two_run

/-- **The execution is lifted from a source-derived annotation**, by the general theorem. -/
theorem two_lifted :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = two_prog ∧
      ∃ (st : Cfg S4) (ρ : Rename [] S4),
        MSteps (Cfg.init a) st ρ ∧ Ok st ((Ty.top).rename ρ) ∧ st.erase = c7 :=
  ResultSource.lift_known two_src two_run

end RelBounds.Two

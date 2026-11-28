import SealSource.Elab
import ResultSource.Lifted
import ResultSource.Candidate
import NestedValues.NoClaim
import NestedRel.Nested

/-!
# A factory returns the nested module at a type that depends on its argument (GDOT-24, new)

```text
make = λ(u : Public). wrap(self ∧ rel, u.n.A)

make : ∀(u : Public) μ(z. {n : μ(w. {B : u.n.A..⊤} ∧ {k : ∀(v : w.B) w.B})})
```

`Public` is the ordinary type of the accepted returned candidate.  The nested member of the
result is `B = w.B ∧ u.n.A`, defined through itself and through a member of the argument.  The
public result type keeps the lower bound `u.n.A`: it is `PubN (u.n.A)`, not `PubN ⊤`.

* `makeVal`, `make`, in any scope: the factory mentions no variable except its parameter.
  `make_closed`: in the scope of the program it is the weakening of the closed factory.
  `make_explicit`: its term, written out.
* `make_src`: **the factory at `∀(u : Public) PubN (u.n.A)`**, in any context and claim
  environment, by the construction `NestedRel.wrap_pub` with `R = L = u.n.A`.  The hypothesis
  `L <: R` is reflexivity, in the allocation environment of the returned literal.
  `make_any`: the same for any parameter type.  `make_top_src`: with the parameter at `Public`
  the result has the type `PubN ⊤` as well, since `Public` gives `⊤ <: u.n.A`; the program uses
  the dependent type.
* `body_at`, `res_at`: **the body and the result type at an argument `p`** are
  `wrap (self ∧ rel) (p.n.A)` and `PubN (p.n.A)`, for every path `p`.  `body_injective`: two
  arguments with the same instantiated body are the same path: the body depends on the argument.

**The program.**

```text
let g    = λ(t : ⊤). cand in
let o1   = g(g) in
let make = λ(u : Public). wrap(self ∧ rel, u.n.A) in
let o2   = make(o1) in
o2.n.k(o1.n)
```

* `caller_no_claim`: the environments in which `o1`, `make` and `o2` are bound have no claim.
* `call_make`: `make(o1)` at `PubN (o1.n.A)`: **the result type of the second call has the lower
  bound `o1.n.A`** (`res_o1`).
* `fac_client`: `o2.n.k(o1.n)`, by the client lemma `NestedRel.client_n`, from
  `o1.n : ⊤ <: o1.n.A <: o2.n.B` in ordinary typing; the middle step is the public type of `o1`.
* **`fac_src : STy .nil SCl.empty fac_prog .top`**; `fac_adm`, `fac_safety`, `fac_lift` by the
  accepted elaboration, safety and lifting theorems.
* `fac_run`: **a pinned-source execution**, seven steps: the function; the first call returns the
  candidate, allocated at `o1`; the factory is allocated; the second call returns
  `wrap (self ∧ rel) (o1.n.A)`, allocated at `o2`; the method is looked up at `o2.n.k`, through
  the stored outer literal and the literal stored in its field, and applied to `o1.n`.
* `fac_stores`: the four store entries.  The entry of `make` is the factory with its parameter;
  the entry of `o2` is the literal whose nested member is `B = w.B ∧ o1.n.A` (`stored_member`),
  with the precise type `{B : V..V} ∧ {k : ∀(v : w.B) w.B}` (`stored_type`).
* `fac_lifted`: the execution is lifted from an annotation given by the elaboration of
  `fac_src`, by the general theorem.  No annotated run is written by hand.
-/

namespace NestedRel.Factory

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Conf Red Step Reds LStep Lookups NormForm)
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
open NestedRel

abbrev S3 : Sig := S2,x
abbrev S4 : Sig := S3,x

/-! ## The factory -/

/-- `p.n.A`, for a path `p`. -/
abbrev nA {t : Sig} (p : Path t) : Ty t := .sel (p.sel ln) LA

/-- `u.n.A`, with `u` the parameter. -/
abbrev Ru {s : Sig} : Ty (s,x) := nA (.var .here)

/-- **The body**: `wrap(self ∧ rel, u.n.A)`, under the parameter. -/
abbrev body {s : Sig} : Tm (s,x) := wrap fCyc Ru

/-- **The factory**, in any scope. -/
abbrev makeVal {s : Sig} : Val s := .lam Public body

abbrev make {s : Sig} : Tm s := .val makeVal

/-- **The result type**, under the parameter: `PubN (u.n.A)`. -/
abbrev Res {s : Sig} : Ty (s,x) := PubN Ru

abbrev MakeTy {s : Sig} : Ty s := .all Public Res

/-- The factory's term, written out.  Under the parameter `u`, the outer self `z` and the nested
self `w`, the parameter is the third variable: the member is `B = w.B ∧ u.n.A`, and the method
has the parameter annotation `w.B`. -/
theorem make_explicit {s : Sig} :
    (makeVal (s := s)) =
      .lam (.mu (.rcd (.trm ln (.mu
          (.and (.rcd (.typ LA .top .top))
            (.rcd (.trm lm (.all (.sel (.var .here) LA) (.sel (.var (.there .here)) LA)))))))))
        (.val (.new
          (.rcd (.trm ln (.mu
            (.and
              (.rcd (.typ LB
                (.and (.sel (.var .here) LB)
                  (.sel ((Path.var (.there (.there .here))).sel ln) LA))
                (.and (.sel (.var .here) LB)
                  (.sel ((Path.var (.there (.there .here))).sel ln) LA))))
              (.rcd (.trm lk (.all (.sel (.var .here) LB) (.sel (.var (.there .here)) LB))))))))
          (.cons .nil (.trm ln (.defv (.new
            (.and
              (.rcd (.typ LB
                (.and (.sel (.var .here) LB)
                  (.sel ((Path.var (.there (.there .here))).sel ln) LA))
                (.and (.sel (.var .here) LB)
                  (.sel ((Path.var (.there (.there .here))).sel ln) LA))))
              (.rcd (.trm lk (.all (.sel (.var .here) LB) (.sel (.var (.there .here)) LB)))))
            (.cons
              (.cons .nil (.typ LB
                (.and (.sel (.var .here) LB)
                  (.sel ((Path.var (.there (.there .here))).sel ln) LA))))
              (.trm lk (.defv (.lam (.sel (.var .here) LB) (.path (.var .here)))))))))))) := rfl

/-- The result type, written out: the lower bound of `B` is `u.n.A`, under `z` and `w`. -/
theorem res_explicit {s : Sig} :
    (Res (s := s)) =
      .mu (.rcd (.trm ln (.mu
        (.and (.rcd (.typ LB (.sel ((Path.var (.there (.there .here))).sel ln) LA) .top))
          (.rcd (.trm lk (.all (.sel (.var .here) LB) (.sel (.var (.there .here)) LB)))))))) :=
  rfl

/-- **The factory captures nothing**: it is the weakening of the factory of a smaller scope. -/
theorem make_closed {s : Sig} : (makeVal (s := s)).weaken = (makeVal : Val (s,x)) := rfl

/-- The factory of the program's scope is the closed factory, weakened under `g` and `o1`. -/
theorem make_from_closed :
    (makeVal : Val NestedValues.Interface.S2) = (makeVal : Val []).weaken.weaken := rfl

/-- **The factory at its dependent type**, in any context and claim environment. -/
def make_src {s : Sig} (G : Ctx s) (Δ : SCl s) : STy G Δ make MakeTy :=
  .ty_all_intro (wrap_pub fCyc Ru Ru (G.cons Public) Δ.lift .subtyp_refl)

/-- The same derivation for **any parameter type `P`**: it does not use the type of the
parameter.  The result type keeps the member of the parameter because the construction gives
that bound, not because `Public` is consulted. -/
def make_any {s : Sig} (P : Ty s) (G : Ctx s) (Δ : SCl s) :
    STy G Δ (.val (.lam P body)) (.all P Res) :=
  .ty_all_intro (wrap_pub fCyc Ru Ru (G.cons P) Δ.lift .subtyp_refl)

/-- With the parameter at `Public`, the result also has the type `PubN ⊤`, which does not mention
the parameter: `Public` gives `⊤ <: u.n.A`, in the allocation environment of the returned
literal.  The program below uses the dependent type `Res`, not this one. -/
def make_top_src {s : Sig} (G : Ctx s) (Δ : SCl s) :
    STy G Δ make (.all Public (PubN (Ty.top : Ty (s,x)))) :=
  .ty_all_intro
    (wrap_pub fCyc Ru .top (G.cons Public) Δ.lift (pub_low (y := .there .here) rfl))

/-- **The body at an argument**: `wrap(self ∧ rel, p.n.A)`. -/
theorem body_at {t : Sig} (p : Path t) : (body (s := t)).substPath p = wrap fCyc (nA p) := rfl

/-- **The result type at an argument**: `PubN (p.n.A)`. -/
theorem res_at {t : Sig} (p : Path t) : (Res (s := t)).substPath p = PubN (nA p) := rfl

/-- The outer type that a term of the form `wrap F R` has in its nested member, under the two
selves; none for other terms. -/
def nestedBound {t : Sig} : Tm t → Option (Ty ((t,x),x))
  | .val (.new (.rcd (.trm _ (.mu (.and (.rcd (.typ _ (.and _ R) _)) _)))) _) => some R
  | _ => none

/-- The path `p` of a type `p.a.A`; none for other types. -/
def anchorOf {t : Sig} : Ty t → Option (Path t)
  | .sel (.sel p _) _ => some p
  | _ => none

/-- **The body depends on the argument**: equal instances have equal arguments. -/
theorem body_injective {t : Sig} {p q : Path t}
    (h : (body (s := t)).substPath p = body.substPath q) : p = q := by
  rw [body_at, body_at] at h
  have h3 : (nA p).weaken.weaken = (nA q).weaken.weaken :=
    Option.some.inj (congrArg nestedBound h)
  have h4 := congrArg (fun T => (T.substPath (.var .here)).substPath p) h3
  simp only [Ty.weaken_substPath] at h4
  exact Option.some.inj (congrArg anchorOf h4)

/-! ## The program -/

/-- `make` and `o1`, after `make`. -/
abbrev mk3 : Path S3 := .var .here
abbrev o13 : Path S3 := .var (.there .here)

/-- `o1.n` and `o2.n`, after `o2`. -/
abbrev o1n4 : Path S4 := (Path.var (.there (.there .here))).sel ln
abbrev o2n4 : Path S4 := (Path.var .here).sel ln

/-- `o2.n.k(o1.n)`. -/
abbrev client : Tm S4 := .app (o2n4.sel lk) o1n4

abbrev rest3 : Tm S3 := .lett (.app mk3 o13) client
abbrev rest2 : Tm S2 := .lett make rest3

/-- **The program.** -/
abbrev fac_prog : Tm [] := .lett (.val (.lam .top cand)) (.lett (.app g1 g1) rest2)

/-! ## The source derivation -/

abbrev Γ1 : Ctx S1 := Ctx.nil.cons Tg
abbrev Γ2 : Ctx S2 := Γ1.cons Public
abbrev Γ3 : Ctx S3 := Γ2.cons MakeTy
abbrev Δ2 : SCl S2 := SCl.empty.lift.lift
abbrev Δ3 : SCl S3 := Δ2.lift

/-- **The callers have no claim**: the environments under `o1`, under `make` and under `o2`. -/
theorem caller_no_claim : NoClaims Δ2 ∧ NoClaims Δ3 ∧ NoClaims Δ3.lift :=
  ⟨NoClaims.empty.lift.lift, NoClaims.empty.lift.lift.lift, NoClaims.empty.lift.lift.lift.lift⟩

/-- `o1.n.A`, after `make`. -/
abbrev O1A : Ty S3 := nA o13

/-- **The result type of the second call**: its lower bound is `o1.n.A`. -/
theorem res_o1 : (Res (s := S3)).substPath o13 = PubN O1A := rfl

/-- The body of the factory at `o1`: what the second call reduces to. -/
theorem body_o1 : (body (s := S3)).substPath o13 = wrap fCyc O1A := rfl

/-- **The second call**, `make(o1)`, at `PubN (o1.n.A)`. -/
def call_make : STy Γ3 Δ3 (.app mk3 o13) (PubN O1A) :=
  .ty_all_elim (S := Public) (T := Res) (.ty_var rfl) (.ty_var rfl)

/-- `o1.n : o1.n.A`, under `o2`: from `⊤ <: o1.n.A`, the public lower bound of `o1`. -/
def arg_src : STy (Γ3.cons (PubN O1A)) Δ3.lift (.path o1n4) O1A.weaken :=
  .ty_sub (.ty_sub (pub_n (y := .there (.there .here)) rfl) .subtyp_top)
    (pub_low (y := .there (.there .here)) rfl)

/-- **The call `o2.n.k(o1.n)`**, with `o2` at its public type and no claim. -/
def fac_client : STy (Γ3.cons (PubN O1A)) Δ3.lift client (.sel o2n4 LB) :=
  client_n O1A Γ3 _ arg_src

/-- **The source derivation.** -/
def fac_src : STy .nil SCl.empty fac_prog .top :=
  .ty_let fun_src
    (.ty_let (U := .top) call_src
      (.ty_let (U := .top) (make_src Γ2 Δ2)
        (.ty_let (U := .top) call_make (.ty_sub fac_client .subtyp_top))))

theorem fac_typed : Nonempty (STy .nil SCl.empty fac_prog .top) := ⟨fac_src⟩

theorem fac_adm :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = fac_prog :=
  source_adm fac_src

theorem fac_safety {d : Conf} (hd : Reds ⟨[], .nil, fac_prog⟩ d) : SafeAt d :=
  source_safety fac_src hd

theorem fac_lift :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = fac_prog ∧
      ∀ {c : Conf}, Reds ⟨[], .nil, fac_prog⟩ c →
        ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
          MSteps (Cfg.init a) st ρ ∧ Ok st ((Ty.top).rename ρ) ∧ st.erase = c :=
  source_lift fac_src

/-! ## A source execution -/

/-- `o1.n.A`, after `o2`. -/
abbrev O1A4 : Ty S4 := nA (.var (.there (.there .here)))

/-- The stores: the function; the first object; the factory; the module it returns. -/
abbrev γ1 : Store S1 := Store.nil.cons (.lam .top cand)
abbrev γ2 : Store S2 := γ1.cons candVal
abbrev γ3 : Store S3 := γ2.cons makeVal
abbrev γ4 : Store S4 := γ3.cons (wrapVal fCyc O1A)

abbrev c0 : Conf := ⟨[], .nil, fac_prog⟩
abbrev c1 : Conf := ⟨S1, γ1, .lett (.app g1 g1) rest2⟩
/-- The first call has returned the candidate literal. -/
abbrev c2 : Conf := ⟨S1, γ1, .lett cand rest2⟩
/-- It is allocated at `o1`. -/
abbrev c3 : Conf := ⟨S2, γ2, rest2⟩
/-- The factory is allocated. -/
abbrev c4 : Conf := ⟨S3, γ3, rest3⟩
/-- The second call has returned the body of the factory at `o1`. -/
abbrev c5 : Conf := ⟨S3, γ3, .lett (wrap fCyc O1A) client⟩
/-- It is allocated at `o2`. -/
abbrev c6 : Conf := ⟨S4, γ4, client⟩
/-- The nested method has returned its argument, `o1.n`. -/
abbrev c7 : Conf := ⟨S4, γ4, .path o1n4⟩

theorem r1 : Step c0 c1 := ⟨_, .red_let_val⟩

theorem r2 : Step c1 c2 :=
  ⟨_, .red_let_tgt (.red_app (T := .top) (t := cand) (.step .lookup_var .refl))⟩

/-- **The first object is allocated.** -/
theorem r3 : Step c2 c3 := ⟨_, .red_let_val⟩

/-- **The factory is allocated.** -/
theorem r4 : Step c3 c4 := ⟨_, .red_let_val⟩

/-- **The second call**: the factory is looked up and its body is taken at the argument `o1`. -/
theorem r5 : Step c4 c5 :=
  ⟨_, .red_let_tgt (.red_app (T := Public) (t := body) (.step .lookup_var .refl))⟩

/-- **The returned module is allocated.** -/
theorem r6 : Step c5 c6 := ⟨_, .red_let_val⟩

/-- The lookup of `o2.n`: the literal stored in the field of the outer literal. -/
theorem look_n :
    LStep γ4 (.defp o2n4) (.defv (.new (Eof fCyc O1A4) (defsOf fCyc O1A4))) :=
  .lookup_sel_v (T := NTy fCyc O1A4) (ds := ndefs fCyc O1A4)
    (r := .defv (innerVal fCyc O1A4)) .lookup_var rfl

/-- The lookup of `o2.n.k`: the method of the nested literal. -/
theorem look_nk :
    LStep γ4 (.defp (o2n4.sel lk)) (.defv (.lam (.sel o2n4 LB) (.path (.var .here)))) :=
  .lookup_sel_v (r := .defv (.lam (.sel (.var .here) LB) (.path (.var .here)))) look_n rfl

/-- **The nested method is looked up at `o2.n.k` and applied to `o1.n`.** -/
theorem r7 : Step c6 c7 :=
  ⟨_, .red_app (T := .sel o2n4 LB) (t := .path (.var .here)) (.step look_nk .refl)⟩

/-- **The execution.** -/
theorem fac_run : Reds c0 c7 :=
  .step r1 (.step r2 (.step r3 (.step r4 (.step r5 (.step r6 (.step r7 .refl))))))

theorem fac_end : c7.tm = .path o1n4 ∧ NormForm c7.tm := ⟨rfl, .nf_path⟩

/-- **The store entries**: the candidate at `o1`; the factory, with its parameter, at `make`; the
returned module at `o2`, with the member of `o1` in it. -/
theorem fac_stores :
    γ4.get (.there (.there .here)) = candVal ∧ γ4.get (.there .here) = makeVal ∧
      γ4.get .here = wrapVal fCyc O1A4 :=
  ⟨rfl, rfl, rfl⟩

/-- **The member definition stored at `o2.n`**: `B = w.B ∧ o1.n.A`.  Under the two selves, `o1` is
the fifth variable. -/
theorem stored_member :
    (defsOf fCyc O1A4.weaken).get LB =
      some (.typ LB (.and (.sel (.var .here) LB)
        (.sel ((Path.var (.there (.there (.there (.there .here))))).sel ln) LA))) := rfl

/-- The precise type of the stored nested literal. -/
theorem stored_type :
    Eof fCyc O1A4.weaken =
      .and
        (.rcd (.typ LB
          (.and (.sel (.var .here) LB)
            (.sel ((Path.var (.there (.there (.there (.there .here))))).sel ln) LA))
          (.and (.sel (.var .here) LB)
            (.sel ((Path.var (.there (.there (.there (.there .here))))).sel ln) LA))))
        (.rcd (.trm lk (.all (.sel (.var .here) LB) (.sel (.var (.there .here)) LB)))) := rfl

/-- The stored factory and the stored module are different values: the module is not the
factory's own text, it is its body at the argument. -/
theorem stored_at_argument :
    γ4.get .here = (Val.new (NTy fCyc O1A4) (ndefs fCyc O1A4)) ∧
      (body (s := S3)).substPath o13 = .val (wrapVal fCyc O1A) :=
  ⟨rfl, rfl⟩

theorem fac_end_safe : SafeAt c7 := fac_safety fac_run

/-- **The execution is lifted from a source-derived annotation**, by the general theorem. -/
theorem fac_lifted :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = fac_prog ∧
      ∃ (st : Cfg S4) (ρ : Rename [] S4),
        MSteps (Cfg.init a) st ρ ∧ Ok st ((Ty.top).rename ρ) ∧ st.erase = c7 :=
  ResultSource.lift_known fac_src fac_run

end NestedRel.Factory

import SealSource.Elab
import ResultSource.Lifted
import ResultCore.Candidate
import ListIface.Module

/-!
# A client of the list interface, and the closed program (GDOT-25, new)

Derivations in the accepted source judgment.  No rule is added.

**The public interface is enough.**  The lemmas of the first part are about a variable `y`
declared at `Module b`, for a variable `b`, in any context and claim environment.  The precise
type of the module is not in the context.

* `mod_open`, `mod_cons`, `mod_nil`, `mod_upper`: the opened interface; `y.cons` at `ConsPub y`;
  `y.nil` at `ListOf y ⊥`; `y.List <: Body b y`, the upper bound of the abstract type.
* `mod_nil_at`: `y.nil : ListOf y T` for every `T`, by covariance.
* `cons_app1`, `cons_app2`, `cons_app3`: the three applications of `cons`: to a type argument
  `u : {T : ⊥..⊤}`, to a head at `u.T`, to a tail at `ListOf y u.T`.  The result is at
  `ListOf y u.T`.
* `list_body`: a list `q : ListOf y T` has the opened body of `Body` at its own path, by the
  upper bound of `List` and unfolding.  No coercion and no later.
* `list_head`: **`z.head a : T` for a list `z : ListOf y T`.**  The element type is kept.
  `list_tail`: `z.tail a : ListOf y T`.  `list_isEmpty`: `z.isEmpty a : b.Boolean`.

**The client.**

```text
client = let u  = ν(t : {T : Elt..Elt}) { T = Elt } in      a type argument
         let e  = λ(x : ⊤). x in                              an element, at Elt = ⊤ → ⊤
         let c1 = lists.cons u in
         let c2 = c1 e in
         let xs = c2 lists.nil in
         xs.head e
```

`client_src`: the client at `Elt`, with `lists : Module b` in the context, for any context under
it.  The three `let`s `c1`, `c2`, `xs` bind the results of applications, as the syntax requires;
`u` and `e` bind values.  `xs.head` is applied to `e` because an argument is needed; its type is
`⊤`.  The result type is `Elt`, by `xs.A <: u.T <: Elt`.

**The closed program.**  `prog = let b = boolVal in let lists = listVal b in client`.
**`prog_src : STy .nil SCl.empty prog Elt`**; `prog_adm`, `prog_safety`, `prog_lift` by the
accepted elaboration, safety and lifting theorems.
-/

namespace ListIface

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Conf Red Step Reds)
open CoPDotProbe (PRel Conv)
open CoPDotAnn (ATm)
open CoPDotEval (SealTab)
open CoPDotMach
open SealStore (Adm)
open SealSource
open ResultCore.Candidate (SafeAt)

/-! ## The interface, used at a variable -/

section
variable {t : Sig} {G : Ctx t} {Δ : SCl t} {y yb : BVar t .var}

/-- A variable declared at `Module b`, opened. -/
def mod_open (hy : G.lookup y = Module (.var yb)) :
    STy G Δ (.path (.var y)) (ModAt (.var yb) (.var y)) :=
  .ty_rec_elim (T := ModC (.var yb)) (.ty_var hy)

/-- `y.cons` at its polymorphic type. -/
def mod_cons (hy : G.lookup y = Module (.var yb)) :
    STy G Δ (.path ((Path.var y).sel lCons)) (ConsPub (.var y)) :=
  .ty_new_elim (.ty_sub (mod_open hy) .subtyp_and12)

/-- `y.nil : y.List ∧ {A : ⊥..⊥}`. -/
def mod_nil (hy : G.lookup y = Module (.var yb)) :
    STy G Δ (.path ((Path.var y).sel lNil)) (ListOf (.var y) .bot) :=
  .ty_new_elim (.ty_sub (mod_open hy) (.subtyp_trans .subtyp_and11 .subtyp_and12))

/-- **`y.nil` is a list of every element type.** -/
def mod_nil_at (hy : G.lookup y = Module (.var yb)) (T : Ty t) :
    STy G Δ (.path ((Path.var y).sel lNil)) (ListOf (.var y) T) :=
  .ty_sub (mod_nil hy) (listOf_cov _ .subtyp_bot)

/-- The upper bound of the abstract type: `y.List <: Body b y`. -/
def mod_upper (hy : G.lookup y = Module (.var yb)) :
    SSub G Δ (.sel (.var y) LList) (Body (.var yb) (.var y)) :=
  .subtyp_sel1 (.ty_sub (mod_open hy) (.subtyp_trans .subtyp_and11 .subtyp_and11))

/-- `y.cons u`, for a type argument `u : {T : ⊥..⊤}`. -/
def cons_app1 (hy : G.lookup y = Module (.var yb)) {u : BVar t .var}
    (hu : STy G Δ (.path (.var u)) TParam) :
    STy G Δ (.app ((Path.var y).sel lCons) (.var u)) (Cons1T (.var y) (.var u)) :=
  .ty_all_elim (S := TParam) (T := Cons1T (.var (.there y)) (.var .here)) (mod_cons hy) hu

/-- `c1 e`, for a head `e : u.T`. -/
def cons_app2 {u c e : BVar t .var}
    (hc : STy G Δ (.path (.var c)) (Cons1T (.var y) (.var u)))
    (he : STy G Δ (.path (.var e)) (.sel (.var u) LT)) :
    STy G Δ (.app (.var c) (.var e)) (Cons2T (.var y) (.var u)) :=
  .ty_all_elim (S := .sel (.var u) LT)
    (T := .all (ListOf (.var (.there y)) (.sel (.var (.there u)) LT))
      (ListOf (.var (.there (.there y))) (.sel (.var (.there (.there u))) LT))) hc he

/-- `c2 q`, for a tail `q : ListOf y u.T`: **a list of `u.T`**. -/
def cons_app3 {u c : BVar t .var} {q : Path t}
    (hc : STy G Δ (.path (.var c)) (Cons2T (.var y) (.var u)))
    (hq : STy G Δ (.path q) (ListOf (.var y) (.sel (.var u) LT))) :
    STy G Δ (.app (.var c) q) (ListOf (.var y) (.sel (.var u) LT)) :=
  .ty_all_elim (S := ListOf (.var y) (.sel (.var u) LT))
    (T := ListOf (.var (.there y)) (.sel (.var (.there u)) LT)) hc hq

/-- **A list has the body of `Body` at its own path**, by the upper bound of `List`. -/
def list_body (hy : G.lookup y = Module (.var yb)) {q : Path t} {T : Ty t}
    (hq : STy G Δ (.path q) (ListOf (.var y) T)) :
    STy G Δ (.path q) (ListAt (.var yb) (.var y) .bot .top q) :=
  .ty_rec_elim (T := ListC (.var yb) (.var y) .bot .top)
    (.ty_sub (.ty_sub hq .subtyp_and11) (mod_upper hy))

/-- The element type of a list of `T` is below `T`. -/
def list_elem {q : Path t} {T : Ty t} (hq : STy G Δ (.path q) (ListOf (.var y) T)) :
    SSub G Δ (.sel q LA) T :=
  .subtyp_sel1 (.ty_sub hq .subtyp_and12)

/-- **`z.head a : T`**, for a list `z : ListOf y T`. -/
def list_head (hy : G.lookup y = Module (.var yb)) {z : BVar t .var} {T : Ty t}
    (hz : STy G Δ (.path (.var z)) (ListOf (.var y) T)) {a : Path t}
    (ha : STy G Δ (.path a) .top) :
    STy G Δ (.app ((Path.var z).sel lHead) a) T :=
  .ty_sub
    (.ty_all_elim (S := .top) (T := .sel (.var (.there z)) LA)
      (.ty_new_elim
        (.ty_sub (list_body hy hz) (.subtyp_trans .subtyp_and11 .subtyp_and12))) ha)
    (list_elem hz)

/-- **`z.tail a : ListOf y T`**, for a list `z : ListOf y T`. -/
def list_tail (hy : G.lookup y = Module (.var yb)) {z : BVar t .var} {T : Ty t}
    (hz : STy G Δ (.path (.var z)) (ListOf (.var y) T)) {a : Path t}
    (ha : STy G Δ (.path a) .top) :
    STy G Δ (.app ((Path.var z).sel lTail) a) (ListOf (.var y) T) :=
  .ty_sub
    (.ty_all_elim (S := .top)
      (T := .and (.sel (.var (.there y)) LList) (.rcd (.typ LA .bot (.sel (.var (.there z)) LA))))
      (.ty_new_elim (.ty_sub (list_body hy hz) .subtyp_and12)) ha)
    (listOf_cov _ (list_elem hz))

/-- **`z.isEmpty a : b.Boolean`**, for a list `z`. -/
def list_isEmpty (hy : G.lookup y = Module (.var yb)) {z : BVar t .var} {T : Ty t}
    (hz : STy G Δ (.path (.var z)) (ListOf (.var y) T)) {a : Path t}
    (ha : STy G Δ (.path a) .top) :
    STy G Δ (.app ((Path.var z).sel lIsEmpty) a) (.sel (.var yb) LBool) :=
  .ty_all_elim (S := .top) (T := .sel (.var (.there yb)) LBool)
    (.ty_new_elim
      (.ty_sub (list_body hy hz)
        (.subtyp_trans .subtyp_and11 (.subtyp_trans .subtyp_and11 .subtyp_and12)))) ha

end

/-! ## The client -/

/-- **The element type**: `⊤ → ⊤`. -/
abbrev Elt {t : Sig} : Ty t := .all .top .top

/-- **The element**: `λ(x : ⊤). x`. -/
abbrev eltVal {t : Sig} : Val t := .lam .top (.path (.var .here))

/-- `{T : Elt..Elt}`, under the self. -/
abbrev TArgC {t : Sig} : Ty (t,x) := .rcd (.typ LT Elt Elt)

/-- **The type argument**: `ν(t : {T : Elt..Elt}) { T = Elt }`. -/
abbrev targVal {t : Sig} : Val t := .new TArgC (.cons .nil (.typ LT Elt))

/-- `xs.head e`, under `lists`, `u`, `e`, `c1`, `c2`, `xs`. -/
abbrev rest5 {t : Sig} : Tm ((((((t,x),x),x),x),x),x) :=
  .app ((Path.var .here).sel lHead) (.var (.there (.there (.there .here))))

/-- `let xs = c2 lists.nil in …`. -/
abbrev rest4 {t : Sig} : Tm (((((t,x),x),x),x),x) :=
  .lett (.app (.var .here) ((Path.var (.there (.there (.there (.there .here))))).sel lNil)) rest5

/-- `let c2 = c1 e in …`. -/
abbrev rest3 {t : Sig} : Tm ((((t,x),x),x),x) :=
  .lett (.app (.var .here) (.var (.there .here))) rest4

/-- `let c1 = lists.cons u in …`. -/
abbrev rest2 {t : Sig} : Tm (((t,x),x),x) :=
  .lett (.app ((Path.var (.there (.there .here))).sel lCons) (.var (.there .here))) rest3

/-- `let e = λ(x : ⊤). x in …`. -/
abbrev rest1 {t : Sig} : Tm ((t,x),x) := .lett (.val eltVal) rest2

/-- **The client**, under `lists`. -/
abbrev client {t : Sig} : Tm (t,x) := .lett (.val targVal) rest1

section
variable {t : Sig} {G : Ctx t} {Δ : SCl t} {u : BVar t .var}

/-- The type argument, opened: `u : {T : Elt..Elt}`. -/
def targ_eq (hu : G.lookup u = .mu TArgC) :
    STy G Δ (.path (.var u)) (.rcd (.typ LT Elt Elt)) :=
  .ty_rec_elim (T := TArgC) (.ty_var hu)

/-- It is a type argument: `u : {T : ⊥..⊤}`. -/
def targ_param (hu : G.lookup u = .mu TArgC) : STy G Δ (.path (.var u)) TParam :=
  .ty_sub (targ_eq hu) (.subtyp_typ .subtyp_bot .subtyp_top)

end

variable {s : Sig}

/-- The contexts of the client: `lists`, then `u`, `e`, `c1`, `c2`, `xs`. -/
abbrev H0 (G : Ctx (s,x)) : Ctx ((s,x),x) := G.cons (Module b0)
abbrev H1 (G : Ctx (s,x)) : Ctx (((s,x),x),x) := (H0 G).cons (.mu TArgC)
abbrev H2 (G : Ctx (s,x)) : Ctx ((((s,x),x),x),x) := (H1 G).cons Elt
abbrev H3 (G : Ctx (s,x)) : Ctx (((((s,x),x),x),x),x) :=
  (H2 G).cons (Cons1T (.var (.there (.there .here))) (.var (.there .here)))
abbrev H4 (G : Ctx (s,x)) : Ctx ((((((s,x),x),x),x),x),x) :=
  (H3 G).cons (Cons2T (.var (.there (.there (.there .here)))) (.var (.there (.there .here))))
abbrev H5 (G : Ctx (s,x)) : Ctx (((((((s,x),x),x),x),x),x),x) :=
  (H4 G).cons
    (ListOf (.var (.there (.there (.there (.there .here)))))
      (.sel (.var (.there (.there (.there .here)))) LT))

/-- The type argument at its recursive type. -/
def targ_src (G : Ctx (s,x)) (Δ : SCl ((s,x),x)) : STy (H0 G) Δ (.val targVal) (.mu TArgC) :=
  .ty_new_intro (.ty_defs_one .ty_def_typ)

/-- The element at `Elt`. -/
def elt_src (G : Ctx (s,x)) (Δ : SCl (((s,x),x),x)) : STy (H1 G) Δ (.val eltVal) Elt :=
  .ty_all_intro (.ty_var rfl)

/-- `lists.cons u`. -/
def c1_src (G : Ctx (s,x)) (Δ : SCl ((((s,x),x),x),x)) :
    STy (H2 G) Δ (.app ((Path.var (.there (.there .here))).sel lCons) (.var (.there .here)))
      (Cons1T (.var (.there (.there .here))) (.var (.there .here))) :=
  cons_app1 (y := .there (.there .here)) (yb := .there (.there (.there .here))) rfl
    (targ_param (u := .there .here) rfl)

/-- `c1 e`: the element is at `u.T` because `u` has `T : Elt..Elt`. -/
def c2_src (G : Ctx (s,x)) (Δ : SCl (((((s,x),x),x),x),x)) :
    STy (H3 G) Δ (.app (.var .here) (.var (.there .here)))
      (Cons2T (.var (.there (.there (.there .here)))) (.var (.there (.there .here)))) :=
  cons_app2 (y := .there (.there (.there .here))) (u := .there (.there .here)) (c := .here)
    (e := .there .here) (.ty_var rfl)
    (.ty_sub (.ty_var rfl) (.subtyp_sel2 (targ_eq (u := .there (.there .here)) rfl)))

/-- `c2 lists.nil`: `nil` is a list of `u.T`; the result is a list of `u.T`. -/
def xs_src (G : Ctx (s,x)) (Δ : SCl ((((((s,x),x),x),x),x),x)) :
    STy (H4 G) Δ
      (.app (.var .here) ((Path.var (.there (.there (.there (.there .here))))).sel lNil))
      (ListOf (.var (.there (.there (.there (.there .here)))))
        (.sel (.var (.there (.there (.there .here)))) LT)) :=
  cons_app3 (y := .there (.there (.there (.there .here)))) (u := .there (.there (.there .here)))
    (c := .here) (.ty_var rfl)
    (mod_nil_at (y := .there (.there (.there (.there .here))))
      (yb := .there (.there (.there (.there (.there .here))))) rfl _)

/-- **`xs.head e : Elt`**: the head at `u.T`, and `u.T <: Elt`. -/
def head_src (G : Ctx (s,x)) (Δ : SCl (((((((s,x),x),x),x),x),x),x)) :
    STy (H5 G) Δ rest5 Elt :=
  .ty_sub
    (list_head (y := .there (.there (.there (.there (.there .here)))))
      (yb := .there (.there (.there (.there (.there (.there .here)))))) rfl (z := .here)
      (.ty_var rfl) (.ty_sub (.ty_var rfl) .subtyp_top))
    (.subtyp_sel1 (targ_eq (u := .there (.there (.there (.there .here)))) rfl))

/-- **The client at `Elt`**, from the interface `Module b` alone. -/
def client_src (G : Ctx (s,x)) (Δ : SCl ((s,x),x)) : STy (H0 G) Δ client Elt :=
  .ty_let (U := Elt) (targ_src G Δ)
    (.ty_let (U := Elt) (elt_src G _)
      (.ty_let (U := Elt) (c1_src G _)
        (.ty_let (U := Elt) (c2_src G _)
          (.ty_let (U := Elt) (xs_src G _) (head_src G _)))))

/-! ## The closed program -/

/-- **The program**: `let b = boolVal in let lists = listVal b in client`. -/
abbrev prog : Tm [] := .lett (.val boolVal) (.lett (.val (listVal b0)) client)

/-- **The source derivation.** -/
def prog_src : STy .nil SCl.empty prog Elt :=
  .ty_let (U := Elt) (bool_src _ _) (.ty_let (U := Elt) (list_src .nil _) (client_src _ _))

theorem prog_typed : Nonempty (STy .nil SCl.empty prog Elt) := ⟨prog_src⟩

theorem prog_adm :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a Elt ∧ a.erase = prog :=
  source_adm prog_src

theorem prog_safety {d : Conf} (hd : Reds ⟨[], .nil, prog⟩ d) : SafeAt d :=
  source_safety prog_src hd

theorem prog_lift :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a Elt ∧ a.erase = prog ∧
      ∀ {c : Conf}, Reds ⟨[], .nil, prog⟩ c →
        ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
          MSteps (Cfg.init a) st ρ ∧ Ok st ((Elt : Ty []).rename ρ) ∧ st.erase = c :=
  source_lift prog_src

end ListIface

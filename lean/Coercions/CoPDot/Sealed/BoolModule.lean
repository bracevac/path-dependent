import Coercions.CoPDot.Core.Target
import Coercions.CoPDot.Core.Review.Absorbed

/-!
# M2: a sealed module of Church Booleans with a cyclic carrier

```text
M = ν(z : T) {
  B   = z.B ∧ R                                          R = {pick : ∀(a : ⊤) ∀(b : ⊤) ⊤}
  tt  = λ(u : ⊤). ν(t : R) { pick = λ(a : ⊤). λ(b : ⊤). a }
  ff  = λ(u : ⊤). ν(f : R) { pick = λ(a : ⊤). λ(b : ⊤). b }
  not = λ(c : z.B). ν(n : R) { pick = λ(a : ⊤). λ(b : ⊤). let g = c.pick b in g a }
}
T   = {B : z.B ∧ R..z.B ∧ R} ∧ {tt : ∀(u : ⊤) z.B} ∧ {ff : ∀(u : ⊤) z.B} ∧ {not : ∀(c : z.B) z.B}
tree        B : R..R as z.B ∧ R
interface   Pub = μ(z. {B : R..R} ∧ {tt : ∀(u : ⊤) z.B} ∧ {ff : ∀(u : ⊤) z.B} ∧ {not : ∀(c : z.B) z.B})

client  let x = M in let t = x.tt x in let e = x.ff x in let n = x.not t in
        let g = n.pick t in g e
```

The carrier `B` is defined through itself.  The constructors inject their objects into `z.B`
by the lower bound `R` of the tree's claim; `not` eliminates its argument through the upper bound
`R`.

* `defsTy`, `tree` (checked): the definitions at the precise type with the claim `z.B : R..R`;
  the tree in justification mode (lower bound by the suspended injection, upper by `∧`).
* `cert`, `modPub` (checked): **the module at the ordinary interface `Pub`, by `ty_new_pub`**, at
  the empty outer environment.
* `prog_ty : STyA .nil SCl.empty prog .top` (checked): the client through `Pub` with an ordinary
  `let`; no `ty_let_tree`.
* `run` (checked): a pinned-source execution in 13 steps from `prog` to the path `e`, the object
  that `x.ff` returned: `not tt` picks its second argument.  `run_safe`, `prog_lift`.
-/

namespace CoPDot.Sealed.BoolModule

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs Conf Reds Step Red LStep Lookups NormForm)
open SealSourceW
open CoPDot.CoreReview (STyA SDefsA SSubA)

abbrev LB : Label := .typ 430
abbrev ltt : Label := .trm 430
abbrev lff : Label := .trm 431
abbrev lnot : Label := .trm 432
abbrev lpick : Label := .trm 433

/-- `R = {pick : ∀(a : ⊤) ∀(b : ⊤) ⊤}`, closed. -/
abbrev R {s : Sig} : Ty s := .rcd (.trm lpick (.all .top (.all .top .top)))

/-- `z.B`, under the self. -/
abbrev zB {s : Sig} : Ty (s,x) := .sel (.var .here) LB
/-- `z.B`, under one more binder. -/
abbrev zB1 {s : Sig} : Ty ((s,x),x) := .sel (.var (.there .here)) LB
/-- The definition of the carrier: `z.B ∧ R`. -/
abbrev VB {s : Sig} : Ty (s,x) := .and zB R

/-- The precise type, with the type member at bounds `L..U`. -/
abbrev TWith {s : Sig} (L U : Ty (s,x)) : Ty (s,x) :=
  .and (.and (.and (.rcd (.typ LB L U)) (.rcd (.trm ltt (.all .top zB1))))
    (.rcd (.trm lff (.all .top zB1)))) (.rcd (.trm lnot (.all zB zB1)))

abbrev T {s : Sig} : Ty (s,x) := TWith VB VB
abbrev Tpub {s : Sig} : Ty (s,x) := TWith R R
/-- **The interface.** -/
abbrev Pub {s : Sig} : Ty s := .mu Tpub

/-- `pick = λ(a : ⊤). λ(b : ⊤). a` (or `b`). -/
abbrev pickDefs {t : Sig} (first : Bool) : Defs (t,x) :=
  .cons .nil (.trm lpick (.defv (.lam .top (.val (.lam .top
    (.path (.var (if first then .there .here else .here))))))))

/-- `pick = λ(a : ⊤). λ(b : ⊤). let g = c.pick b in g a`, with `c` the parameter of `not`. -/
abbrev notDefs {t : Sig} : Defs ((t,x),x) :=
  .cons .nil (.trm lpick (.defv (.lam .top (.val (.lam .top
    (.lett (.app ((Path.var (.there (.there (.there .here)))).sel lpick) (.var .here))
      (.app (.var .here) (.var (.there (.there .here))))))))))

abbrev ttV {s : Sig} : Val (s,x) := .lam .top (.val (.new R (pickDefs true)))
abbrev ffV {s : Sig} : Val (s,x) := .lam .top (.val (.new R (pickDefs false)))
abbrev notV {s : Sig} : Val (s,x) := .lam zB (.val (.new R notDefs))

abbrev ds {s : Sig} : Defs (s,x) :=
  .cons (.cons (.cons (.cons .nil (.typ LB VB)) (.trm ltt (.defv ttV))) (.trm lff (.defv ffV)))
    (.trm lnot (.defv notV))

/-- `B : R..R as z.B ∧ R`. -/
abbrev M {s : Sig} : STree s := .node [⟨LB, VB, R, R⟩] .nil

/-- The module literal. -/
abbrev modV {s : Sig} : Val s := .new T ds

/-! ## The definitions and the tree -/

section
variable {s : Sig} (G : Ctx s) (Δ : SCl s)

/-- The objects of `pick`: `λ(a : ⊤). λ(b : ⊤). a` (or `b`) at `∀(a : ⊤) ∀(b : ⊤) ⊤`. -/
def pickTy {t : Sig} (G' : Ctx t) (Δ' : SCl (t,x)) (first : Bool) :
    SDefsA (G'.consSelf R) Δ' (.var .here) (pickDefs first) R := by
  cases first
  · exact .ty_defs_one (.ty_def_all (.ty_all_intro (.ty_all_intro (.ty_var rfl))))
  · exact .ty_defs_one (.ty_def_all (.ty_all_intro (.ty_all_intro (.ty_var rfl))))

/-- A constructor: the literal at `R`, then into `z.B` by the claim's lower bound. -/
def ctorTy (first : Bool) :
    STyA ((G.consSelf T).cons .top) (Δ.cons (claims M.flat)).lift
      (.val (.new R (pickDefs first))) zB1 :=
  .ty_sub (.ty_new_intro (pickTy _ _ first))
    (.subtyp_trans (.subtyp_mu_elim (T := R)) (.subtyp_sel2 (T := R) (.ty_claim rfl)))

/-- The body of `not`'s `pick`: `c.pick b` through the claim's upper bound, then `g a`. -/
def notPickTy :
    STyA (((((G.consSelf T).cons zB).consSelf R).cons .top).cons .top)
      (Δ.cons (claims M.flat)).lift.lift.lift.lift
      (.lett (.app ((Path.var (.there (.there (.there .here)))).sel lpick) (.var .here))
        (.app (.var .here) (.var (.there (.there .here))))) .top :=
  .ty_let (T := .all .top .top)
    (.ty_all_elim (S := .top) (T := .all .top .top)
      (.ty_new_elim (.ty_sub (.ty_var rfl) (.subtyp_sel1 (S := R) (.ty_claim rfl))))
      (.ty_var rfl))
    (.ty_all_elim (S := .top) (T := .top) (.ty_var rfl) (.ty_sub (.ty_var rfl) .subtyp_top))

/-- `not`: the new object at `R`, into `z.B`. -/
def notTy :
    STyA ((G.consSelf T).cons zB) (Δ.cons (claims M.flat)).lift (.val (.new R notDefs)) zB1 :=
  .ty_sub
    (.ty_new_intro (.ty_defs_one (.ty_def_all (.ty_all_intro (.ty_all_intro (notPickTy G Δ))))))
    (.subtyp_trans (.subtyp_mu_elim (T := R)) (.subtyp_sel2 (T := R) (.ty_claim rfl)))

/-- **The definitions**, with the claim `z.B : R..R`. -/
def defsTy : SDefsA (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T :=
  .ty_defs_cons
    (.ty_defs_cons
      (.ty_defs_cons (.ty_defs_one .ty_def_typ) (.ty_def_all (.ty_all_intro (ctorTy G Δ true))) rfl)
      (.ty_def_all (.ty_all_intro (ctorTy G Δ false))) rfl)
    (.ty_def_all (.ty_all_intro (notTy G Δ))) rfl

/-- **The tree**: `R <: z.B ∧ R` by the suspended injection and reflexivity; `z.B ∧ R <: R`. -/
def tree (n : Nat) : TreeTy n G Δ T ds M :=
  .node
    (fun e he => by cases List.mem_singleton.mp he; rfl)
    (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil)
    (fun e he => by cases List.mem_singleton.mp he; exact .and2 (.inj rfl) .refl)
    (fun e he => by cases List.mem_singleton.mp he; exact .and12)
    .nil

end

/-! ## The interface -/

/-- **The certificate**: the allocation variable at `Pub`: the member from the claim, the methods
from the precise type. -/
def cert : STyA (Ctx.nil.cons (.mu T)) (SCl.empty.cons (claims M.flat)) (.path (.var .here))
    (Pub : Ty []).weaken :=
  .ty_rec_intro
    (.ty_and_intro
      (.ty_and_intro
        (.ty_and_intro (.ty_claim rfl)
          (.ty_sub (.ty_rec_elim (T := T) (.ty_var rfl))
            (.subtyp_trans .subtyp_and11 (.subtyp_trans .subtyp_and11 .subtyp_and12))))
        (.ty_sub (.ty_rec_elim (T := T) (.ty_var rfl)) (.subtyp_trans .subtyp_and11 .subtyp_and12)))
      (.ty_sub (.ty_rec_elim (T := T) (.ty_var rfl)) .subtyp_and12))

/-- **The module at its interface**, by `ty_new_pub` at the empty outer environment. -/
def modPub : STyA .nil SCl.empty (.val modV) Pub :=
  .ty_new_pub M (defsTy .nil SCl.empty) (tree .nil SCl.empty 0) cert

/-! ## The client -/

abbrev x1 {s : Sig} : Path (s,x) := .var .here

/-- `let t = x.tt x in let e = x.ff x in let n = x.not t in let g = n.pick t in g e`. -/
abbrev client : Tm ([],x) :=
  .lett (.app (x1.sel ltt) x1)
    (.lett (.app ((Path.var (.there .here)).sel lff) (.var (.there .here)))
      (.lett (.app ((Path.var (.there (.there .here))).sel lnot) (.var (.there .here)))
        (.lett (.app ((Path.var .here).sel lpick) (.var (.there (.there .here))))
          (.app (.var .here) (.var (.there (.there .here)))))))

abbrev prog : Tm [] := .lett (.val modV) client

/-- A method of `x : Pub`, by unfolding and projection. -/
def xPub {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s}
    (h : STyA G Δ (.path p) (Pub (s := s))) :
    STyA G Δ (.path p) (Tpub.substPath p) := .ty_rec_elim h

/-- **The client, through the interface.** -/
def clientTy : STyA (Ctx.nil.cons Pub) SCl.empty.lift client (Ty.top : Ty []).weaken :=
  -- t = x.tt x : x.B
  .ty_let (T := .sel x1 LB)
    (.ty_all_elim (S := .top) (T := zB1)
      (.ty_new_elim (.ty_sub (.ty_rec_elim (T := Tpub) (.ty_var rfl))
        (.subtyp_trans .subtyp_and11 (.subtyp_trans .subtyp_and11 .subtyp_and12))))
      (.ty_sub (.ty_var rfl) .subtyp_top))
  -- e = x.ff x : x.B
  (.ty_let (T := .sel (.var (.there .here)) LB)
    (.ty_all_elim (S := .top) (T := .sel (.var (.there (.there .here))) LB)
      (.ty_new_elim (.ty_sub (.ty_rec_elim (T := Tpub.rename (Rename.succ (k := .var)).lift)
          (.ty_var rfl))
        (.subtyp_trans .subtyp_and11 .subtyp_and12)))
      (.ty_sub (.ty_var rfl) .subtyp_top))
  -- n = x.not t : x.B
  (.ty_let (T := .sel (.var (.there (.there .here))) LB)
    (.ty_all_elim (S := .sel (.var (.there (.there .here))) LB)
        (T := .sel (.var (.there (.there (.there .here)))) LB)
      (.ty_new_elim (.ty_sub (.ty_rec_elim (T := (Tpub.rename (Rename.succ (k := .var)).lift).rename
            (Rename.succ (k := .var)).lift) (.ty_var rfl))
        .subtyp_and12))
      (.ty_var rfl))
  -- g = n.pick t : ∀(b : ⊤) ⊤, through the upper bound of x.B
  (.ty_let (T := .all .top .top)
    (.ty_all_elim (S := .top) (T := .all .top .top)
      (.ty_new_elim (.ty_sub (.ty_var rfl)
        (.subtyp_sel1 (S := R) (T := R)
          (.ty_sub (.ty_rec_elim (T := ((Tpub.rename (Rename.succ (k := .var)).lift).rename
              (Rename.succ (k := .var)).lift).rename (Rename.succ (k := .var)).lift) (.ty_var rfl))
            (.subtyp_trans .subtyp_and11 (.subtyp_trans .subtyp_and11 .subtyp_and11))))))
      (.ty_sub (.ty_var rfl) .subtyp_top))
  -- g e : ⊤
  (.ty_all_elim (S := .top) (T := .top) (.ty_var rfl) (.ty_sub (.ty_var rfl) .subtyp_top)))))

/-- **The program**, the module by `ty_new_pub` and an ordinary `let`. -/
def prog_ty : STyA .nil SCl.empty prog .top := .ty_let modPub clientTy

/-! ## The execution -/

/-- **The execution**: 13 steps, ending at the path `e`, whose stored value is the object that
`x.ff` returned: `ν(f : R) { pick = λ(a : ⊤). λ(b : ⊤). b }`. -/
abbrev S6 : Sig := (((((([],x),x),x),x),x),x)

/-- `e` in the final scope: under `n`, `g` and the returned function. -/
abbrev e6 : Path S6 := .var (.there (.there (.there .here)))

theorem run : ∃ γ : PDotU.Store S6, Reds ⟨[], .nil, prog⟩ ⟨S6, γ, .path e6⟩ ∧
    γ.get (.there (.there (.there .here))) = .new R (pickDefs false) :=
  ⟨_,
    -- x
    .step ⟨_, .red_let_val⟩
    -- t = x.tt x
    (.step ⟨_, .red_let_tgt (.red_app (.step (.lookup_sel_v .lookup_var rfl) .refl))⟩
    (.step ⟨_, .red_let_val⟩
    -- e = x.ff x
    (.step ⟨_, .red_let_tgt (.red_app (.step (.lookup_sel_v .lookup_var rfl) .refl))⟩
    (.step ⟨_, .red_let_val⟩
    -- n = x.not t
    (.step ⟨_, .red_let_tgt (.red_app (.step (.lookup_sel_v .lookup_var rfl) .refl))⟩
    (.step ⟨_, .red_let_val⟩
    -- g = n.pick t
    (.step ⟨_, .red_let_tgt (.red_app (.step (.lookup_sel_v .lookup_var rfl) .refl))⟩
    (.step ⟨_, .red_let_val⟩
    -- g e: the body of not's pick, at a = t, b = e
    (.step ⟨_, .red_app (.step .lookup_var .refl)⟩
    -- t.pick e, in the let
    (.step ⟨_, .red_let_tgt (.red_app (.step (.lookup_sel_v .lookup_var rfl) .refl))⟩
    (.step ⟨_, .red_let_val⟩
    -- the returned function applied to t: tt's pick returns its first argument, e
    (.step ⟨_, .red_app (.step .lookup_var .refl)⟩ .refl)))))))))))), rfl⟩

/-- **Safety**, from `CoPDot.safetyA` (checked). -/
theorem run_safe {c : Conf} (hc : Reds ⟨[], .nil, prog⟩ c) :
    (NormForm c.tm ∨ ∃ c', Step c c') ∧ (∀ p, c.tm = .path p → PDotU.PathSafe c.store p) :=
  CoPDot.safetyA prog_ty hc

/-- **Execution lifting**, from `CoPDot.liftA` (checked). -/
theorem prog_lift :
    ∃ a : CoPDotAnnW.ATm [], SealStoreW.Adm (Eq : CoPDotProbeW.PRel []) .nil
      CoPDotEvalW.SealTab.empty a .top ∧ a.erase = prog ∧
      ∀ {c : Conf}, Reds ⟨[], .nil, prog⟩ c →
        ∃ (st : CoPDotMachW.Cfg c.s) (ρ : Rename [] c.s),
          CoPDotMachW.MSteps (CoPDotMachW.Cfg.init a) st ρ ∧
            CoPDotMachW.Ok st ((Ty.top : Ty []).rename ρ) ∧ st.erase = c :=
  CoPDot.liftA prog_ty

end CoPDot.Sealed.BoolModule

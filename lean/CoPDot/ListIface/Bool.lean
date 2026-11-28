import SealSource.Rules
import RelBounds.Open
import NestedRel.Nested
import ListIface.Syntax

/-!
# Booleans and divergence at ordinary interfaces (GDOT-25, new)

Derivations in the accepted source judgment.  No rule is added.

* `empty_fits`: the tree with no declaration fits every literal, at every level.
* `ift_true_src`, `ift_false_src`: the two Church Booleans at `IFT`.
* `bool_defs`: the definitions of the Boolean module at its precise type.
* `bool_alloc`: **the allocation variable of the Boolean module at `BoolT`.**  From its precise
  type, by ordinary path typing: `x.true : IFT`, and `IFT <: x.Boolean` because the precise type
  has `Boolean : IFT..IFT`; so `x : {true : x.Boolean}`; likewise `false`; the bounds of
  `Boolean` are widened to `⊥..IFT`; the recursive type is folded at `x`.
* `bool_src`: **the Boolean module at `BoolT`**, by `ty_new_pub` with the empty tree.  `BoolT`
  has no later: `true` and `false` are at `b.Boolean`.
* `bool_true`, `bool_false`: a variable declared at `BoolT` has `true` and `false` at its
  `Boolean`, in any claim environment.
* `bool_upper`, `bool_app`: `b.Boolean <: IFT`, and a Boolean applied to a type argument is a
  function of the two branches: elimination from the interface, with no coercion.
* `loop_src`: the loop object at `μ(d. {loop : ⊤ → ⊥})`.  `diverge_src`: **`diverge` at `⊥`**,
  under a variable at `⊤`.  The type `⊥` is the result type of the method `loop`, by the
  application rule; nothing is postulated.
-/

namespace ListIface

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RelBounds (open_lift)
open NestedRel (retype)

/-- **The empty tree fits every literal.** -/
def empty_fits {s : Sig} (n : Nat) (G : Ctx s) (Δ : SCl s) (T : Ty (s,x)) (ds : Defs (s,x)) :
    TreeTy n G Δ T ds STree.empty :=
  .node (fun _ h => nomatch h) List.Pairwise.nil (fun _ h => nomatch h)
    (fun _ h => nomatch h) .nil

/-- The empty tree gives no claim. -/
theorem empty_no_claim {s : Sig} (l : Path (s,x)) (A : Label) :
    claims (STree.empty (s := s)).flat l A = none := rfl

/-! ## Booleans -/

def ift_true_src {t : Sig} (G : Ctx t) (Δ : SCl t) : STy G Δ (.val iftTrue) IFT :=
  .ty_all_intro (.ty_all_intro (.ty_all_intro (.ty_var rfl)))

def ift_false_src {t : Sig} (G : Ctx t) (Δ : SCl t) : STy G Δ (.val iftFalse) IFT :=
  .ty_all_intro (.ty_all_intro (.ty_all_intro (.ty_var rfl)))

/-- The definitions of the Boolean module, at its precise type. -/
def bool_defs {s : Sig} (G : Ctx (s,x)) (Δ : SCl (s,x)) :
    SDefs G Δ (.var .here) boolDefs BoolImplC :=
  .ty_defs_cons
    (.ty_defs_cons (.ty_defs_one .ty_def_typ) (.ty_def_all (ift_true_src G Δ)) rfl)
    (.ty_def_all (ift_false_src G Δ)) rfl

/-- **The allocation variable of the Boolean module at `BoolT`**, by ordinary path typing from
its precise type. -/
def bool_alloc {s : Sig} (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons (.mu BoolImplC)) Δ (.path (.var .here)) (BoolT (t := s)).weaken :=
  have hx : STy (G.cons (.mu BoolImplC)) Δ (.path (.var .here)) BoolImplC :=
    retype (open_lift BoolImplC)
      (.ty_rec_elim (T := BoolImplC.rename (Rename.succ (k := .var)).lift) (.ty_var rfl))
  have hB : STy (G.cons (.mu BoolImplC)) Δ (.path (.var .here)) (.rcd (.typ LBool IFT IFT)) :=
    .ty_sub hx (.subtyp_trans .subtyp_and11 .subtyp_and11)
  have hsel : SSub (G.cons (.mu BoolImplC)) Δ IFT (.sel (.var .here) LBool) :=
    .subtyp_sel2 (T := IFT) hB
  have hT : STy (G.cons (.mu BoolImplC)) Δ (.path (.var .here))
      (.rcd (.trm lTrue (.sel (.var .here) LBool))) :=
    .ty_rcd_intro
      (.ty_sub (.ty_new_elim (.ty_sub hx (.subtyp_trans .subtyp_and11 .subtyp_and12))) hsel)
  have hF : STy (G.cons (.mu BoolImplC)) Δ (.path (.var .here))
      (.rcd (.trm lFalse (.sel (.var .here) LBool))) :=
    .ty_rcd_intro (.ty_sub (.ty_new_elim (.ty_sub hx .subtyp_and12)) hsel)
  have h : STy (G.cons (.mu BoolImplC)) Δ (.path (.var .here)) BoolC :=
    .ty_and_intro (.ty_and_intro (.ty_sub hB (.subtyp_typ .subtyp_bot .subtyp_refl)) hT) hF
  .ty_rec_intro (T := BoolC.rename (Rename.succ (k := .var)).lift)
    (retype (open_lift BoolC).symm h)

/-- **The Boolean module at its interface `BoolT`**, by `ty_new_pub` with the empty tree. -/
def bool_src {s : Sig} (G : Ctx s) (Δ : SCl s) : STy G Δ (.val boolVal) BoolT :=
  .ty_new_pub STree.empty (bool_defs _ _) (empty_fits _ G Δ _ _) (bool_alloc G _)

section
variable {t : Sig} {G : Ctx t} {Δ : SCl t} {y : BVar t .var}

/-- A variable declared at `BoolT`, opened. -/
def bool_open (hy : G.lookup y = BoolT) :
    STy G Δ (.path (.var y))
      (.and
        (.and (.rcd (.typ LBool .bot IFT)) (.rcd (.trm lTrue (.sel (.var y) LBool))))
        (.rcd (.trm lFalse (.sel (.var y) LBool)))) :=
  .ty_rec_elim (T := BoolC) (.ty_var hy)

/-- **`b.true : b.Boolean`**, for a variable declared at `BoolT`. -/
def bool_true (hy : G.lookup y = BoolT) :
    STy G Δ (.path ((Path.var y).sel lTrue)) (.sel (.var y) LBool) :=
  .ty_new_elim (.ty_sub (bool_open hy) (.subtyp_trans .subtyp_and11 .subtyp_and12))

/-- **`b.false : b.Boolean`**. -/
def bool_false (hy : G.lookup y = BoolT) :
    STy G Δ (.path ((Path.var y).sel lFalse)) (.sel (.var y) LBool) :=
  .ty_new_elim (.ty_sub (bool_open hy) .subtyp_and12)

/-- The upper bound of `Boolean`: `b.Boolean <: IFT`. -/
def bool_upper (hy : G.lookup y = BoolT) : SSub G Δ (.sel (.var y) LBool) IFT :=
  .subtyp_sel1 (.ty_sub (bool_open hy) (.subtyp_trans .subtyp_and11 .subtyp_and11))

/-- **Elimination**: a Boolean `q : b.Boolean` applied to a type argument `w : {A : ⊥..⊤}` is a
function of the two branches, `∀(t : w.A) ∀(f : w.A) w.A`.  No coercion is used. -/
def bool_app (hy : G.lookup y = BoolT) {q : Path t} {w : BVar t .var}
    (hq : STy G Δ (.path q) (.sel (.var y) LBool))
    (hw : STy G Δ (.path (.var w)) (.rcd (.typ LA .bot .top))) :
    STy G Δ (.app q (.var w))
      (.all (.sel (.var w) LA)
        (.all (.sel (.var (.there w)) LA) (.sel (.var (.there (.there w))) LA))) :=
  .ty_all_elim (S := .rcd (.typ LA .bot .top))
    (T := .all (.sel (.var .here) LA)
      (.all (.sel (.var (.there .here)) LA) (.sel (.var (.there (.there .here))) LA)))
    (.ty_sub hq (bool_upper hy)) hw

end

/-! ## Divergence -/

/-- The loop object at `μ(d. {loop : ⊤ → ⊥})`. -/
def loop_src {t : Sig} (G : Ctx t) (Δ : SCl t) : STy G Δ (.val loopVal) (.mu LoopC) :=
  .ty_new_intro
    (.ty_defs_one
      (.ty_def_all
        (.ty_all_intro
          (.ty_all_elim (S := .top) (T := .bot) (.ty_new_elim (.ty_var rfl)) (.ty_var rfl)))))

/-- **`diverge : ⊥`**, under a variable at `⊤`. -/
def diverge_src {t : Sig} (G : Ctx t) (Δ : SCl (t,x)) : STy (G.cons .top) Δ diverge .bot :=
  .ty_let (U := .bot) (loop_src _ _)
    (.ty_all_elim (S := .top) (T := .bot)
      (.ty_new_elim (.ty_rec_elim (T := LoopC) (.ty_var rfl))) (.ty_var rfl))

end ListIface

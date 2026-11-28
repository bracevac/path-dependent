import OptWContracts

/-!
# Query for GDOT-80-R1: the export's subtyping step of `mkSome`, in its actual context

Not a module of a project.  Written by hand.  The module at its exported (and intermediate)
interface, through its allocation variable `y : μ(modPrecP)`, asks the member `y.mkSome`, at its
precise type `hmkSomeTSing`, below `hmkSomeT y`.  Under the two parameters `x' : {A : ⊥..⊤}`
and `c : x'.A` of `mkSome` (function subtyping compares codomains under them), that is the
sequent `mkSome_codomain`:

    y : μ(modPrecP), x' : {A : ⊥..⊤}, c : x'.A ⊢
      hsomeSingT x'.A x'.A  <:  (y.Option ∧ μ(z. {get : z.T})) ∧ {T : x'.A..x'.A}

for every claim environment.  Its three conjuncts:

* `y.Option`: by the lower bound of `y.Option`, the union, and `hsomeSingT x'.A x'.A` below
  `hsomeSingT ⊥ ⊤`; rules of the GDOT-80 candidate;
* `μ(z. {get : z.T})`: by `subtyp_mu`; the GDOT-80 candidate;
* **`{T : x'.A..x'.A}`: by `subtyp_mu` to `μ(z. {T : x'.A..x'.A}↑)` and then the new rule
  `subtyp_mu_elim`** (`mkSome_codomain_record`).

Checked here: the sequent, and with it the function subtyping `mkSome_export`:
`hmkSomeTSing <: hmkSomeT y` at `y`.  This is a local step: it is not a typing of the module at
either interface.
-/

namespace OptW

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Tm Val Def Defs Rhs Ctx)
open OptQ
open Fig2Q.Module (LA LOption)

/-- The context: the allocation variable of the module, then the two parameters of `mkSome`. -/
abbrev mkSomeG : Ctx (((([] : Sig),x),x),x) :=
  ((Ctx.nil.cons (.mu modPrecP)).cons (E (tparam LA))).cons (.sel v0 LA)

/-- **The new rule's step**: the precise codomain below its record conjunct. -/
def mkSome_codomain_record (Δ : SealSourceW.SCl _) :
    SSubw mkSomeG Δ (E (hsomeSingT (.sel v0 LA) (.sel v0 LA))).weaken
      (.rcd (.typ LT (.sel v1 LA) (.sel v1 LA))) :=
  .subtyp_trans (T := .mu (Ty.rcd (.typ LT (.sel v1 LA) (.sel v1 LA))).weaken)
    (.subtyp_mu .and11) .subtyp_mu_elim

/-- The module's `Option`, at the allocation variable, with both bounds the union. -/
def yOption (Δ : SealSourceW.SCl _) :
    STyw mkSomeG Δ (.path v2) (.rcd (.typ LOption (E hoptionTSing) (E hoptionTSing))) :=
  .ty_sub (.ty_rec_elim (.ty_var rfl)) (.subtyp_trans .subtyp_and11 .subtyp_and11)

/-- **The sequent**: the precise codomain below the export's codomain. -/
def mkSome_codomain (Δ : SealSourceW.SCl _) :
    SSubw mkSomeG Δ (E (hsomeSingT (.sel v0 LA) (.sel v0 LA))).weaken
      (E (hsomeT ((v0 : Path (([] : Sig),x)).rename Rename.succ) (.sel v0 LA) (.sel v0 LA))).weaken :=
  .subtyp_and2
    (.subtyp_and2
      -- `y.Option`: below `hsomeSingT ⊥ ⊤`, then the union, then the lower bound of `y.Option`
      (.subtyp_trans (.subtyp_mu (.and2 (.trans .and11 (.typ .bot .top)) .and12))
        (.subtyp_trans .subtyp_or2 (.subtyp_sel2 (yOption Δ))))
      -- `μ(z. {get : z.T})`
      (.subtyp_mu (.trans .and12 (.trans .and12 (.trans .and12 .and11)))))
    (mkSome_codomain_record Δ)

/-! ## Before and after: the closed limit of GDOT-80 does not hold of the variant -/

/-- In the variant, a closed self-independent recursive type is below its body: the GDOT-80
limit `OptVP.mu_not_below_rcd_v` (about `OptV.SSubv`) has no counterpart for `SSubw`. -/
def mu_elim_closed (Δ : SealSourceW.SCl ([] : Sig)) (D : Dec ([] : Sig)) :
    SSubw .nil Δ (.mu (Ty.rcd D).weaken) (.rcd D) :=
  .subtyp_mu_elim

/-- In the variant, `hsomeSingT ⊥ ⊤ <: {T : ⊥..⊤}` in the empty context: the GDOT-80 limit
`OptVP.some_not_below_typ` (about `OptV.SSubv`) has no counterpart for `SSubw`. -/
def some_below_typ_w (Δ : SealSourceW.SCl ([] : Sig)) :
    SSubw .nil Δ (E (hsomeSingT .bot .top)) (.rcd (.typ LT .bot .top)) :=
  .subtyp_trans (T := .mu (Ty.rcd (.typ LT .bot .top)).weaken) (.subtyp_mu .and11) .subtyp_mu_elim

/-- **The member's step**: `mkSome` at its precise type below its type in the export, at the
allocation variable, by function subtyping and `mkSome_codomain`. -/
def mkSome_export (Δ : SealSourceW.SCl _) :
    SSubw (Ctx.nil.cons (.mu modPrecP)) Δ (E hmkSomeTSing) (E (hmkSomeT v0)) :=
  .subtyp_all .subtyp_refl (.subtyp_all .subtyp_refl (mkSome_codomain _))

end OptW

import RelBounds.Family

/-!
# Instances of the construction: public lower bounds, and the cyclic module of GDOT-22 (GDOT-23, new)

* `pub_low`: **the public lower bound of a returned candidate, in any context**: if a variable
  `y` is declared at `Public`, then `⊤ <: y.n.A`, in every claim environment.  It is a derivation
  of the ordinary judgment that reads `y`.  Because it is stated for every context, it is
  available in the environment of an allocation variable too: this is how the hypothesis of
  `lit_pub` is produced below, without a weakening theorem for subtyping.  It is a fact about
  variables at `Public`; it is not transport of an arbitrary derivation.
* **The cyclic module of GDOT-22 is the instance** `F = self ∧ rel`, `R = o.n.A`, `L = ⊤`:
  `cyc_lit`, `cyc_type`, `cyc_tree`, `cyc_pubty`: its literal, precise type, relative tree and
  intended public type are those of `PublicClaim/Cyclic.lean`, by `rfl`.
  `cyc_tree_fits`, `cyc_pub`: the tree fits and the literal has the type `PubE`, **by the general
  theorems** `tree_fits` and `lit_pub`.  `cyc_client`: the client of GDOT-22, by `client_pub`.
-/

namespace RelBounds

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open LocSeals.Witness (LA lm ln C1 To)
open ResultCore.Candidate (Cp Tp Public)
open PublicClaim.Control (LB lk on1 on2 client)

/-! ## The public lower bound of a candidate, in any context -/

/-- `y.n` at the public type of the nested object, for a variable declared at `Public`. -/
def pub_n {t : Sig} {G : Ctx (t,x)} {Δ : SCl (t,x)} {y : BVar (t,x) .var}
    (hy : G.lookup y = Public) : STy G Δ (.path ((Path.var y).sel ln)) (.mu Cp) :=
  .ty_new_elim (.ty_rec_elim (T := Tp) (.ty_var hy))

/-- **`⊤ <: y.n.A`, for a variable declared at `Public`**, in any context and environment. -/
def pub_low {t : Sig} {G : Ctx (t,x)} {Δ : SCl (t,x)} {y : BVar (t,x) .var}
    (hy : G.lookup y = Public) : SSub G Δ .top (.sel ((Path.var y).sel ln) LA) :=
  .subtyp_sel2 (T := .top) (.ty_sub (.ty_rec_elim (T := Cp) (pub_n hy)) .subtyp_and11)

/-! ## The cyclic module of GDOT-22 -/

section
variable {s : Sig}

/-- The shape `self ∧ rel`: `B = z.B ∧ R`. -/
abbrev fCyc : Shape := .and .self .rel

/-- The older abstract type `o.n.A`, with `o` the newest variable. -/
abbrev Ron : Ty (s,x) := .sel on1 LA

/-- **The literal of GDOT-22 is the literal of the family.** -/
theorem cyc_lit : litOf fCyc (Ron (s := s)) = PublicClaim.Cyclic.elit := rfl

theorem cyc_type : Eof fCyc (Ron (s := s)) = PublicClaim.Cyclic.Ez := rfl

/-- **Its relative tree is the tree of the family.** -/
theorem cyc_tree : treeOf fCyc (Ron (s := s)) = PublicClaim.Cyclic.MErel := rfl

/-- **Its intended public type is `PubL ⊤`.** -/
theorem cyc_pubty : PubL (Ty.top : Ty (s,x)) = PublicClaim.Cyclic.PubE := rfl

/-- The relative tree fits: the general theorem. -/
def cyc_tree_fits (G : Ctx (s,x)) (Δ : SCl (s,x)) :
    TreeTy (s,x).length G Δ PublicClaim.Cyclic.Ez PublicClaim.Cyclic.eDefs
      PublicClaim.Cyclic.MErel :=
  tree_fits fCyc Ron G Δ

/-- **The literal at its intended interface: the general theorem**, with `⊤ <: o.n.A` from the
public type of `o`. -/
def cyc_pub (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons Public) Δ PublicClaim.Cyclic.elit PublicClaim.Cyclic.PubE :=
  lit_pub fCyc Ron .top (G.cons Public) Δ (pub_low (y := .there .here) rfl)

/-- The client of GDOT-22, `e.k(o.n)`, by the client lemma of the family. -/
def cyc_client (G : Ctx s) (Δ : SCl ((s,x),x)) :
    STy ((G.cons Public).cons PublicClaim.Cyclic.PubE) Δ client (.sel (.var .here) LB) :=
  client_pub .top (G.cons Public) Δ (.ty_sub (pub_n (y := .there .here) rfl) .subtyp_top)

end

end RelBounds

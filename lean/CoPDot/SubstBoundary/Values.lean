import SubstBoundary.JSound
import SubstBoundary.Instance

/-!
# Two models for the reverse instance (GDOT-32, new)

Two instances of the models of `SubstBoundary/Model.lean`, on five values, and the environments
that satisfy the contexts of the two rules for the stored literal.

**The values**: `o`, `z`, `g`, `w`, `i`.  The field of `z`, at every label, is `g`; every other
field is `o`.  The only application results are those of `i`, and `i` applied to `a` gives `a`:
`i` is an identity.  No other value has an application result, so every other value is in every
function type.

**The first model, `M1`, for the rule under a fresh self.**  The members of `w`, at every type
label, are empty; the members of every other value are all values.

* `ρ1 = (o)`, `ρ2 = (o, z)`: the outer variable and the enclosing self.  `ρt = (o, z, g)`: the
  self of the stored literal **as an interface tree sees it**, at the value of `z.g`.
  `ρ3 = (o, z, w)`: **the fresh self** of the rule `ty_def_new_fresh`, at a different value.
* `Full`, `full_eval`: an environment with no variable at `w` gives no path the value `w`, since
  no field is `w`.  So in `ρ1`, `ρ2`, `ρt` every selection `l.A` denotes all values.
* `z_ok`, `w_ok`: `z` is in the denotation of its declared type `{g : μ(w. W)}`, and the fresh
  `w` in that of `W`.  The member `C` has bounds `w.C..w.C`, true for any set.  The methods of
  `g` and of `w` are `o`, which has no application result.
* `sat1`, `sat2`, `sat3`, `satCl1`: the contexts `o : ⊤`; `o, z`; `o, z, w` and the claim
  `o.B : ⊤..⊤` are satisfied.
* What separates: `z.g.C` denotes all values and `w.C`, at the fresh self, none.

**The second model, `M2`, for the opened rule.**  The members of `g` are all values; the members
of every other value, `o` among them, are empty.  There is no claim to satisfy: the premise of
the opened rule is a pDOT derivation.

* `σ1 = (o)`, `σ2 = (o, z)`; `z_ok2`, `sat2'`.
* What separates: `o.B` denotes no value.
-/

namespace SubstBoundary

open Paths.FCdot (Sig BVar Kind Label Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open SelfAlloc (lg lB Δc)
open TermSubst (lC TB o4 zg)
open TermSubst.Candidate (Go)
open RelBounds.Narrow (oneClaim)

/-! ## The values -/

inductive Vl : Type where
  | o | z | g | w | i

/-- The field of `z` is `g`; every other field is `o`. -/
def fldV : Vl → Label → Vl
  | .z, _ => .g
  | _, _ => .o

/-- `i` applied to `a` gives `a`; nothing else has an application result. -/
def appV (f a r : Vl) : Prop := f = .i ∧ r = a

/-- **The first model**: the members of `w` are empty, all others are full. -/
abbrev M1 : Model := { V := Vl, fld := fldV, mem := fun v _ _ => v ≠ .w, app := appV }

/-- **The second model**: the members of `g` are full, all others are empty. -/
abbrev M2 : Model := { V := Vl, fld := fldV, mem := fun v _ _ => v = .g, app := appV }

theorem fld_ne_w (v : Vl) (a : Label) : fldV v a ≠ .w := by
  cases v <;> exact fun h => nomatch h

/-- A field has no application result. -/
theorem fld_no_app (v : Vl) (l : Label) (a r : Vl) : ¬ appV (fldV v l) a r := by
  cases v <;> exact fun h => nomatch h.1

/-- The identity. -/
theorem app_i (a r : Vl) (h : appV .i a r) : r = a := h.2

/-- In the first model a field has no application result. -/
theorem no_app1 (v : Vl) (l : Label) (a r : Vl) : ¬ M1.app (M1.fld v l) a r := fld_no_app v l a r

/-- In the second model a field has no application result. -/
theorem no_app2 (v : Vl) (l : Label) (a r : Vl) : ¬ M2.app (M2.fld v l) a r := fld_no_app v l a r

/-! ## The first model -/

/-- The environment of the empty scope. -/
def e0 (M : Model) : Env M ([] : Sig) := fun y => nomatch y

abbrev ρ1 : Env M1 (([] : Sig),x) := econs (e0 M1) Vl.o
abbrev ρ2 : Env M1 ((([] : Sig),x),x) := econs ρ1 Vl.z
/-- The self of the stored literal at the value of `z.g`. -/
abbrev ρt : Env M1 (((([] : Sig),x),x),x) := econs ρ2 Vl.g
/-- **The fresh self**, at another value. -/
abbrev ρ3 : Env M1 (((([] : Sig),x),x),x) := econs ρ2 Vl.w

/-- No variable has the value `w`. -/
def Full {s : Sig} (ρ : Env M1 s) : Prop := ∀ y, ρ y ≠ Vl.w

/-- **Then no path has the value `w`**: every selection denotes all values. -/
theorem full_eval {s : Sig} {ρ : Env M1 s} (h : Full ρ) : ∀ l : Path s, eval ρ l ≠ Vl.w
  | .var y => h y
  | .sel p a => fld_ne_w (eval ρ p) a

theorem full_econs {s : Sig} {ρ : Env M1 s} (h : Full ρ) {v : Vl} (hv : v ≠ .w) :
    Full (econs ρ v) := by
  intro y
  cases y with
  | here => exact hv
  | there y => exact h y

theorem full_e0 : Full (e0 M1) := fun y => nomatch y
theorem full_1 : Full ρ1 := full_econs full_e0 (v := Vl.o) (by intro h; cases h)
theorem full_2 : Full ρ2 := full_econs full_1 (v := Vl.z) (by intro h; cases h)
theorem full_t : Full ρt := full_econs full_2 (v := Vl.g) (by intro h; cases h)

/-- `z` is in the denotation of its declared type `{g : μ(w. W)}`: its field is `g`. -/
theorem z_ok : den (M := M1) Tr ρ2 Vl.z :=
  ⟨⟨⟨fun _ h => h, fun _ h => h⟩, fun a r _ happ => (no_app1 _ _ a r happ).elim⟩,
    fun a r _ happ => (no_app1 _ _ a r happ).elim⟩

/-- The fresh self `w` is in the denotation of `W`. -/
theorem w_ok : den (M := M1) Wr ρ3 Vl.w :=
  ⟨⟨⟨fun _ h => h, fun _ h => h⟩, fun a r _ happ => (no_app1 _ _ a r happ).elim⟩,
    fun a r _ happ => (no_app1 _ _ a r happ).elim⟩

theorem sat1 : Sat ρ1 Go := by
  intro y
  cases y with
  | here => exact trivial
  | there y => exact nomatch y

theorem sat2 : Sat ρ2 (Go.consSelf Tr) := sat_consSelf sat1 z_ok

theorem sat3 : Sat ρ3 ((Go.consSelf Tr).consSelf Wr) := sat_consSelf sat2 w_ok

/-- The claim `o.B : ⊤..⊤` is true: the member of `o` is all values. -/
theorem satCl1 : SatCl ρ1 (Δc (s := ([] : Sig))) := by
  intro l A L U h
  have h' : (if l = .var .here ∧ A = lB then some ((.top : Ty (([] : Sig),x)), (.top : Ty (([] : Sig),x)))
      else none) = some (L, U) := h
  split at h'
  · cases h'
    exact ⟨fun _ _ => full_eval full_1 l, fun _ _ => trivial⟩
  · cases h'

/-! ## The second model -/

abbrev σ1 : Env M2 (([] : Sig),x) := econs (e0 M2) Vl.o
abbrev σ2 : Env M2 ((([] : Sig),x),x) := econs σ1 Vl.z

theorem z_ok2 : den (M := M2) Tr σ2 Vl.z :=
  ⟨⟨⟨fun _ h => h, fun _ h => h⟩, fun a r _ happ => (no_app2 _ _ a r happ).elim⟩,
    fun a r _ happ => (no_app2 _ _ a r happ).elim⟩

theorem sat1' : Sat σ1 Go := by
  intro y
  cases y with
  | here => exact trivial
  | there y => exact nomatch y

theorem sat2' : Sat σ2 (Go.consSelf Tr) := sat_consSelf sat1' z_ok2

end SubstBoundary

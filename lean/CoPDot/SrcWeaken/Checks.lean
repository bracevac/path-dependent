import SrcWeaken.Derived
import SelfAlloc.Checks
import RelBounds.Instances
import RelBounds.Two
import NestedRel.Factory

/-!
# Weakening, exercised (GDOT-28, new)

Instances of `SrcWeaken/Rename.lean` and `SrcWeaken/Derived.lean`.  Every weakened derivation is
obtained from the general theorems; none is rebuilt by hand.  Where a statement writes the
weakened types out, the equation with the weakening is checked by the definition.

* **A self-reading selection below a function binder.**  `fun_weak`, `fun_weak_self`: the
  accepted `fun_premise`, where `⊤ <: z.A` is read from the self under a parameter, under a new
  variable and under a new self.  `fun_weak_shape`: in the weakened type the selection, under the
  parameter, skips the new variable.
* **Below a recursive binder.**  `rec_weak`: the accepted `rec_premise`, through the rule for
  recursive types, under a new variable; `rec_weak_shape`.  `rec_inner_weak`,
  `rec_inner_weak_avoided`: its avoiding-mode comparison with the new variable readable and with
  it avoided; `weak_modes`: the two sets.  `rec_inner_insert`: **the insertion one binder down**,
  between the outer self and the inner self, by the general theorem at the lifted renaming;
  `insert_shape`.
* **Singleton replacement.**  `x : X`, `u : x.type`.  `sngl_under`: the singleton rule used
  under a function binder.  `sngl_across`: the replacement itself goes through the binder.
  `sngl_mu`: in avoiding mode, through a recursive binder.  `sngl_under_weak`,
  `sngl_across_weak`, `sngl_mu_weak`: their weakenings, with the shifted paths written out.
* **An older claim with claims at the new variable.**  `Nall` claims `⊥..⊤` at every path and
  label of the extended scope.  `fresh_claim`: the new variable has that claim.
  `old_claim_kept`: the older claim at its weakened path is still `⊤..⊤`.  `claim_weak`: the
  accepted `claim_premise`, which reads the self and fetches the claim, weakened into that
  environment; `claim_weak_shape`.
* **Avoiding mode with claims.**  `claim_avoiding_weak`: the new variable avoided, the older
  self readable.  `claim_self_avoided_weak`: the older self avoided, the new variable readable.
  `claim_avoiding_weak_self`: under a new self.  `self_read_weak`, `self_path_weak`: path typing
  under a new self, avoiding and ordinary.
* **Application in `let` form.**  `app_field`: the receiver is the term
  `let g = λ(y : {A : ⊤..⊤}). y in g`, at the dependent type `∀(y : {A : ⊤..⊤}) y.A`; the
  argument is the field path `x.a`; the result type is `x.a.A`.
* **Packaging from an outer comparison**, with `⊤ <: o.n.A` read from the public type of an
  older variable.  `cyc_pub_outer`: the accepted cyclic literal of GDOT-23 at its accepted
  interface.  `two_lit_outer`: the later literal of the accepted program with two returned
  objects.  `make_top_outer`: the accepted factory of GDOT-24 at its accepted type that does not
  mention the parameter.  The accepted statements built these comparisons in the allocation
  context by hand.
-/

namespace SrcWeaken

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Repl)
open SealSource
open RuleAudit (T1 lA lf)
open SelfAlloc (F1 F2 fun_premise W1 W2 R1 R2 rec_inner rec_premise lg lB Δc claim_present T3
  claim_premise claim_avoiding claim_self_avoided)
open RelBounds.Counter (claim_weaken)
open ResultCore.Candidate (Public)
open LocSeals.Witness (LA ln)
open RelBounds (fCyc Ron pub_low PubL)
open NestedRel (PubN)

variable {s : Sig}

/-! ## A self-reading selection below a function binder -/

/-- `F1 <: F2`, read from the self under a parameter, **under a new variable**. -/
def fun_weak (G : Ctx s) (Δ : SCl (s,x)) (V : Ty (s,x))
    (N : Path ((s,x),x) → Label → Option (Ty ((s,x),x) × Ty ((s,x),x))) :
    SSub ((G.consSelf F1).cons V) (Δ.cons N) F1.weaken F2.weaken :=
  weaken_sub V N (fun_premise G Δ)

/-- The same **under a new self**. -/
def fun_weak_self (G : Ctx s) (Δ : SCl (s,x)) (W : Ty ((s,x),x))
    (N : Path ((s,x),x) → Label → Option (Ty ((s,x),x) × Ty ((s,x),x))) :
    SSub ((G.consSelf F1).consSelf W) (Δ.cons N) F1.weaken F2.weaken :=
  weaken_self_sub W N (fun_premise G Δ)

/-- Under the parameter the selection skips the new variable: the self is two binders up. -/
theorem fun_weak_shape :
    (F2 (t := s)).weaken = .rcd (.trm lf (.all .top (.sel (.var (.there (.there .here))) lA))) :=
  rfl

/-! ## Below a recursive binder -/

/-- `R1 <: R2`, through the rule for recursive types, under a new variable. -/
def rec_weak (G : Ctx s) (Δ : SCl (s,x)) (V : Ty (s,x))
    (N : Path ((s,x),x) → Label → Option (Ty ((s,x),x) × Ty ((s,x),x))) :
    SSub ((G.consSelf R1).cons V) (Δ.cons N) R1.weaken R2.weaken :=
  weaken_sub V N (rec_premise G Δ)

/-- Under the inner self and the parameter, the outer self is three binders up. -/
theorem rec_weak_shape :
    (R2 (t := s)).weaken
      = .rcd (.trm lg (.mu (.rcd (.trm lf
          (.all .top (.sel (.var (.there (.there (.there .here)))) lA)))))) :=
  rfl

/-- The avoiding-mode comparison under a new variable **that may be read**. -/
def rec_inner_weak (G : Ctx s) (Δ : SCl ((s,x),x)) (V : Ty ((s,x),x))
    (N : Path (((s,x),x),x) → Label → Option (Ty (((s,x),x),x) × Ty (((s,x),x),x))) :
    NSub (((G.consSelf R1).consSelf W1).cons V) (Δ.cons N) Av.none.self.lift W1.weaken W2.weaken :=
  weaken_nsub V N (AvRen.succ_lift _) (rec_inner G Δ)

/-- The same under a new variable **that is avoided**. -/
def rec_inner_weak_avoided (G : Ctx s) (Δ : SCl ((s,x),x)) (V : Ty ((s,x),x))
    (N : Path (((s,x),x),x) → Label → Option (Ty (((s,x),x),x) × Ty (((s,x),x),x))) :
    NSub (((G.consSelf R1).consSelf W1).cons V) (Δ.cons N) Av.none.self.self W1.weaken W2.weaken :=
  weaken_nsub V N (AvRen.succ_self _) (rec_inner G Δ)

/-- The two sets: the new variable readable or avoided; the inner self avoided; the outer self
readable. -/
theorem weak_modes :
    (Av.none (s := (s,x))).self.lift .here = false ∧
      (Av.none (s := (s,x))).self.lift (.there .here) = true ∧
      (Av.none (s := (s,x))).self.lift (.there (.there .here)) = false ∧
      (Av.none (s := (s,x))).self.self .here = true ∧
      (Av.none (s := (s,x))).self.self (.there .here) = true ∧
      (Av.none (s := (s,x))).self.self (.there (.there .here)) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The insertion one binder down**: a variable between the outer self and the inner self, by
the general theorem at the lifted renaming.  The inner self is renamed to itself and stays
avoided; the claims are the lifted ones on both sides. -/
def rec_inner_insert (G : Ctx s) (Δ : SCl (s,x)) (V : Ty (s,x))
    (N : Path ((s,x),x) → Label → Option (Ty ((s,x),x) × Ty ((s,x),x))) :
    NSub (((G.consSelf R1).cons V).consSelf (W1.rename (Rename.succ (k := .var)).lift))
      (Δ.cons N).lift Av.none.lift.self
      (W1.rename (Rename.succ (k := .var)).lift) (W2.rename (Rename.succ (k := .var)).lift) :=
  rn_nsub (rec_inner G Δ.lift) (Rename.succ (k := .var)).lift
    ((CtxRen.succ_cons (G.consSelf R1) V).consSelf W1) (ClRen.succ_cons Δ N).lift
    (AvRen.succ_lift Av.none).self

/-- After the insertion the outer self is three binders up; the inner self is where it was. -/
theorem insert_shape :
    (W2 (t := s)).rename (Rename.succ (k := .var)).lift
      = .rcd (.trm lf (.all .top (.sel (.var (.there (.there (.there .here)))) lA))) :=
  rfl

/-! ## Singleton replacement -/

/-- `x : X`, `u : x.type`. -/
abbrev Gs (G : Ctx s) (X : Ty s) : Ctx ((s,x),x) := (G.cons X).cons (.sngl (.var .here))

/-- `∀(w : ⊤) u.A`. -/
abbrev UA : Ty ((s,x),x) := .all .top (.sel (.var (.there .here)) lA)

/-- `∀(w : ⊤) x.A`. -/
abbrev XA : Ty ((s,x),x) := .all .top (.sel (.var (.there (.there .here))) lA)

/-- The singleton rule **under** the function binder. -/
def sngl_under (G : Ctx s) (X : Ty s) (Δ : SCl ((s,x),x)) : SSub (Gs G X) Δ UA XA :=
  .subtyp_all .subtyp_refl
    (.subtyp_sngl_pq (p := .var (.there .here)) (q := .var (.there (.there .here)))
      (.ty_var rfl) (.ty_var rfl) (.rpath (bs := [])))

/-- The replacement **through** the function binder. -/
def sngl_across (G : Ctx s) (X : Ty s) (Δ : SCl ((s,x),x)) : SSub (Gs G X) Δ UA XA :=
  .subtyp_sngl_pq (p := .var .here) (q := .var (.there .here)) (.ty_var rfl) (.ty_var rfl)
    (.rall2 (.rpath (bs := [])))

/-- In avoiding mode, the replacement through a recursive binder. -/
def sngl_mu (G : Ctx s) (X : Ty s) (Δ : SCl ((s,x),x)) :
    NSub (Gs G X) Δ Av.none (.mu (.sel (.var (.there .here)) lA))
      (.mu (.sel (.var (.there (.there .here))) lA)) :=
  .sngl_pq (p := .var .here) (q := .var (.there .here)) (.var rfl rfl) (.var rfl rfl)
    (.rbnd (.rpath (bs := [])))

/-- `sngl_under` under a new variable: both paths are shifted past it. -/
def sngl_under_weak (G : Ctx s) (X : Ty s) (Δ : SCl ((s,x),x)) (V : Ty ((s,x),x))
    (N : Path (((s,x),x),x) → Label → Option (Ty (((s,x),x),x) × Ty (((s,x),x),x))) :
    SSub ((Gs G X).cons V) (Δ.cons N)
      (.all .top (.sel (.var (.there (.there .here))) lA))
      (.all .top (.sel (.var (.there (.there (.there .here)))) lA)) :=
  weaken_sub V N (sngl_under G X Δ)

/-- `sngl_across` under a new variable. -/
def sngl_across_weak (G : Ctx s) (X : Ty s) (Δ : SCl ((s,x),x)) (V : Ty ((s,x),x))
    (N : Path (((s,x),x),x) → Label → Option (Ty (((s,x),x),x) × Ty (((s,x),x),x))) :
    SSub ((Gs G X).cons V) (Δ.cons N)
      (.all .top (.sel (.var (.there (.there .here))) lA))
      (.all .top (.sel (.var (.there (.there (.there .here)))) lA)) :=
  weaken_sub V N (sngl_across G X Δ)

/-- `sngl_mu` under a new variable that is avoided. -/
def sngl_mu_weak (G : Ctx s) (X : Ty s) (Δ : SCl ((s,x),x)) (V : Ty ((s,x),x))
    (N : Path (((s,x),x),x) → Label → Option (Ty (((s,x),x),x) × Ty (((s,x),x),x))) :
    NSub ((Gs G X).cons V) (Δ.cons N) Av.none.self
      (.mu (.sel (.var (.there (.there .here))) lA))
      (.mu (.sel (.var (.there (.there (.there .here)))) lA)) :=
  weaken_nsub V N (AvRen.succ_self _) (sngl_mu G X Δ)

/-! ## An older claim, with claims at the new variable -/

/-- Claims at **every** path and label of the extended scope: `⊥..⊤`. -/
abbrev Nall : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)) := fun _ _ => some (.bot, .top)

/-- The new variable has a claim. -/
theorem fresh_claim (Δ : SCl s) : (Δ.cons Nall) (.var .here) lB = some (.bot, .top) := rfl

/-- **The older claim is not displaced**: at its weakened path it is `⊤..⊤`, not the entry
`⊥..⊤` that `Nall` has there. -/
theorem old_claim_kept :
    ((Δc (s := s)).cons Nall) (.var (.there .here)) lB = some (.top, .top) :=
  claim_weaken claim_present Nall

/-- `T1 <: {f : z.A ∧ z.B}`, which reads the self and fetches the claim, weakened into the
environment with the claims `Nall`. -/
def claim_weak (G : Ctx s) (V : Ty (s,x)) :
    SSub ((G.consSelf T1).cons V) (Δc.cons Nall) T1.weaken T3.weaken :=
  weaken_sub V Nall (claim_premise G)

theorem claim_weak_shape :
    (T3 (t := s)).weaken
      = .rcd (.trm lf (.and (.sel (.var (.there .here)) lA) (.sel (.var (.there .here)) lB))) :=
  rfl

/-! ## Avoiding mode, with claims -/

/-- The new variable avoided; the older self readable. -/
def claim_avoiding_weak (G : Ctx s) (V : Ty (s,x)) :
    NSub ((G.consSelf T1).cons V) (Δc.cons Nall) Av.none.self T1.weaken T3.weaken :=
  weaken_nsub V Nall (AvRen.succ_self _) (claim_avoiding G)

/-- The older self avoided; the new variable readable. -/
def claim_self_avoided_weak (G : Ctx s) (V : Ty (s,x)) :
    NSub ((G.consSelf T1).cons V) (Δc.cons Nall) Av.none.self.lift .top
      (.sel (.var (.there .here)) lB) :=
  weaken_nsub V Nall (AvRen.succ_lift _) (claim_self_avoided G)

/-- Under a new self, which is avoided. -/
def claim_avoiding_weak_self (G : Ctx s) (W : Ty ((s,x),x)) :
    NSub ((G.consSelf T1).consSelf W) (Δc.cons Nall) Av.none.self T1.weaken T3.weaken :=
  weaken_self_nsub W Nall (AvRen.succ_self _) (claim_avoiding G)

/-- Avoiding-mode path typing under a new self: the older self is read past it. -/
def self_read_weak (G : Ctx s) (Δ : SCl (s,x)) (W : Ty ((s,x),x))
    (N : Path ((s,x),x) → Label → Option (Ty ((s,x),x) × Ty ((s,x),x))) :
    NPath ((G.consSelf T1).consSelf W) (Δ.cons N) Av.none.self (.var (.there .here))
      (.rcd (.typ lA .top .top)) :=
  weaken_self_npath W N (AvRen.succ_self _)
    (.sub (.var (a := Av.none) (x := .here) rfl rfl) .and11 :
      NPath (G.consSelf T1) Δ Av.none (.var .here) (.rcd (.typ lA .top .top)))

/-- Ordinary path typing under a new self. -/
def self_path_weak (G : Ctx s) (Δ : SCl (s,x)) (W : Ty ((s,x),x))
    (N : Path ((s,x),x) → Label → Option (Ty ((s,x),x) × Ty ((s,x),x))) :
    STy ((G.consSelf T1).consSelf W) (Δ.cons N) (.path (.var (.there .here)))
      (.rcd (.typ lA .top .top)) :=
  weaken_self_path W N
    (.ty_sub (.ty_var (x := .here) rfl) .subtyp_and11 :
      STy (G.consSelf T1) Δ (.path (.var .here)) (.rcd (.typ lA .top .top)))

/-! ## Application in `let` form -/

abbrev la : Label := .trm 2

/-- `{A : ⊤..⊤}`. -/
abbrev TA {t : Sig} : Ty t := .rcd (.typ lA .top .top)

/-- `{a : {A : ⊤..⊤}}`. -/
abbrev Xa {t : Sig} : Ty t := .rcd (.trm la TA)

/-- `∀(y : {A : ⊤..⊤}) y.A`. -/
abbrev DepTy {t : Sig} : Ty t := .all TA (.sel (.var .here) lA)

/-- `λ(y : {A : ⊤..⊤}). y`. -/
abbrev depId {t : Sig} : Tm t := .val (.lam TA (.path (.var .here)))

/-- The receiver, `let g = λ(y : {A : ⊤..⊤}). y in g`: neither a path nor a value. -/
abbrev recv {t : Sig} : Tm t := .lett depId (.path (.var .here))

def depId_ty (G : Ctx s) (Δ : SCl s) : STy G Δ depId DepTy :=
  .ty_all_intro
    (.ty_sub (.ty_var rfl) (.subtyp_trans .subtyp_top (.subtyp_sel2 (T := .top) (.ty_var rfl))))

def recv_ty (G : Ctx s) (Δ : SCl s) : STy G Δ recv DepTy :=
  .ty_let (depId_ty G Δ) (.ty_var rfl)

/-- The argument, the field path `x.a`, for `x : {a : {A : ⊤..⊤}}`. -/
def arg_ty (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons Xa) Δ (.path ((Path.var .here).sel la)) TA :=
  .ty_new_elim (.ty_var rfl)

/-- **`let f = (let g = λ(y : {A : ⊤..⊤}). y in g) in f x.a : x.a.A`.** -/
def app_field (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons Xa) Δ (.lett recv (.app (.var .here) ((Path.var (.there .here)).sel la)))
      (.sel ((Path.var .here).sel la) lA) :=
  app_let (recv_ty _ _) (arg_ty G Δ)

/-! ## Packaging from an outer comparison -/

/-- **The cyclic literal of GDOT-23 at its interface**, from `⊤ <: o.n.A` in the outer
context. -/
def cyc_pub_outer (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons Public) Δ PublicClaim.Cyclic.elit PublicClaim.Cyclic.PubE :=
  lit_pub_outer fCyc Ron .top (G.cons Public) Δ (pub_low (y := .here) rfl)

/-- **The later literal of the program with two returned objects**, from
`⊤ <: o1.n.A ∧ o2.n.A` in the outer context. -/
def two_lit_outer : STy RelBounds.Two.Γ3 RelBounds.Two.Δ3 RelBounds.Two.lit2 (PubL .top) :=
  lit_pub_outer fCyc RelBounds.Two.R2 .top RelBounds.Two.Γ3 RelBounds.Two.Δ3
    (.subtyp_and2 (pub_low (y := .there .here) rfl) (pub_low (y := .here) rfl))

/-- **The factory of GDOT-24 at the type that does not mention its parameter**, from
`⊤ <: u.n.A` in the context of the parameter. -/
def make_top_outer (G : Ctx s) (Δ : SCl s) :
    STy G Δ NestedRel.Factory.make (.all Public (PubN (Ty.top : Ty (s,x)))) :=
  .ty_all_intro
    (wrap_pub_outer fCyc NestedRel.Factory.Ru .top (G.cons Public) Δ.lift
      (pub_low (y := .here) rfl))

end SrcWeaken

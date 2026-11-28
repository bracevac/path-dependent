import ListIface.Client

/-!
# The replacements at a path and at an allocation variable, as general schemas (GDOT-26, new)

Lemmas over the accepted source judgment, for arbitrary types, contexts, claim environments and
paths.  No rule is added.  They state what the list benchmark did at `nil` and at the returned
cell as reusable facts, and they are the counterparts, after erasure, of three patterns of the
artifact's proofs.

**At a path.**

* `mu_elim_path`, `mu_intro_path`: a path at `μ(z. T↑)`, the recursive type whose body does not
  mention its self, is at `T`, and conversely.  The artifact's `iMu_Sub` and `iSub_Mu` state this
  as subtyping, for any term; here it holds for a **path**, by unfolding and folding.
* `mu_sub_at_path`: a path at `μ(z. T)` is at `μ(z. U)` when `T` opened at the path is a subtype
  of `U` opened at the path, **in ordinary mode**.  The artifact's `iMu_Sub_Mu` compares the
  bodies under the self; here they are compared at the path, and nothing restricts what the
  comparison reads.

**At the allocation variable of a literal.**

* `alloc_open`: the allocation variable of a literal, declared at the precise recursive type, at
  the precise body.
* `pack_any`: a literal has any type `V` that its allocation variable has.  This is the rule
  `ty_new_pub` with the empty tree, whose claim environment is the lifted one (`lift_empty`).
* `pack_path`: a literal has the type `μ(z. V)` when its allocation variable is at `V`.
* `pack_sub`: **a literal has the type `μ(z. V)` when its precise body `T` is a subtype of `V`
  at its allocation variable**: `SSub (G, x : μ(z. T)) Δ↑ T V`, in ordinary mode, where `x` may
  be read at its precise type.  This is the counterpart of the artifact's value subsumption
  `iT_ISub_nocoerce` through `iMu_Sub_Mu`, whose premise compares the bodies under the self at
  the precise body.

**Scope of the packaging lemmas.**  The term is a literal.  Its definitions are typed at the
precise body `T` by the definition rules of the accepted judgment.  They say nothing about a
value returned by a function, about a path, or about an application; and nothing is read in
justification mode, since the tree is empty.  No weakening theorem is used.

**What the benchmark discharges.**

* `bool_body_sub`, `bool_via_sub`: the Boolean module at `BoolT` by `pack_sub`: its body
  subtyping reads `Boolean : IFT..IFT` at the allocation variable.
* `list_via_path`: the list module at `Module b` by `pack_path`.  `nil_body_at_path`: the step for
  `nil` is `mu_sub_at_path` at the path `x.nil`.  I did not put the module through `pack_sub`:
  its field `nil` would need `μ(r. …) <: {A : ⊥..⊥}`, a recursive type below a record type, for
  which I found no derivation by subtyping.  In the empty context there is none
  (`mu_not_below_rcd`, `RuleAudit/Limits.lean`); in the context of the module that is not proved.
* `cell_via_any`: the object that `cons` returns at `ListOf l u.T` by `pack_any`; its public type
  is not a recursive type.
* `targ_at_path`: the type argument of the client, a variable at `μ(t. {T : Elt..Elt})`, at
  `{T : Elt..Elt}` by `mu_elim_path`.
-/

namespace RuleAudit

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RelBounds (open_lift)
open NestedRel (retype)
open ListIface

/-! ## At a path -/

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s}

/-- **A path at `μ(z. T↑)` is at `T`.** -/
def mu_elim_path {T : Ty s} (h : STy G Δ (.path p) (.mu T.weaken)) : STy G Δ (.path p) T :=
  retype (Ty.weaken_substPath T p) (.ty_rec_elim h)

/-- **A path at `T` is at `μ(z. T↑)`.** -/
def mu_intro_path {T : Ty s} (h : STy G Δ (.path p) T) : STy G Δ (.path p) (.mu T.weaken) :=
  .ty_rec_intro (retype (Ty.weaken_substPath T p).symm h)

/-- **Recursive types at a path**: from the comparison of the two bodies opened at the path, in
ordinary mode. -/
def mu_sub_at_path {T U : Ty (s,x)} (h : STy G Δ (.path p) (.mu T))
    (hs : SSub G Δ (T.substPath p) (U.substPath p)) : STy G Δ (.path p) (.mu U) :=
  .ty_rec_intro (.ty_sub (.ty_rec_elim h) hs)

end

/-! ## At the allocation variable of a literal -/

section
variable {s : Sig}

/-- The claim environment of `ty_new_pub` with the empty tree is the lifted environment. -/
theorem lift_empty (Δ : SCl s) : Δ.cons (claims (STree.empty (s := s)).flat) = Δ.lift := rfl

/-- **The allocation variable at its precise body.** -/
def alloc_open (G : Ctx s) (Δ : SCl (s,x)) (T : Ty (s,x)) :
    STy (G.cons (.mu T)) Δ (.path (.var .here)) T :=
  retype (open_lift T)
    (.ty_rec_elim (T := T.rename (Rename.succ (k := .var)).lift) (.ty_var rfl))

variable {G : Ctx s} {Δ : SCl s} {T : Ty (s,x)} {ds : Defs (s,x)}

/-- **A literal at a type of its allocation variable**: `ty_new_pub` with the empty tree. -/
def pack_any {V : Ty s} (hd : SDefs (G.consSelf T) Δ.lift (.var .here) ds T)
    (hp : STy (G.cons (.mu T)) Δ.lift (.path (.var .here)) V.weaken) :
    STy G Δ (.val (.new T ds)) V :=
  .ty_new_pub STree.empty hd (empty_fits _ G Δ T ds) hp

/-- **A literal at `μ(z. V)`**, from its allocation variable at `V`. -/
def pack_path {V : Ty (s,x)} (hd : SDefs (G.consSelf T) Δ.lift (.var .here) ds T)
    (hp : STy (G.cons (.mu T)) Δ.lift (.path (.var .here)) V) :
    STy G Δ (.val (.new T ds)) (.mu V) :=
  pack_any hd
    (.ty_rec_intro (T := V.rename (Rename.succ (k := .var)).lift)
      (retype (open_lift V).symm hp))

/-- **A literal at `μ(z. V)`, from the subtyping of its precise body in `V` at its allocation
variable**, in ordinary mode. -/
def pack_sub {V : Ty (s,x)} (hd : SDefs (G.consSelf T) Δ.lift (.var .here) ds T)
    (hs : SSub (G.cons (.mu T)) Δ.lift T V) : STy G Δ (.val (.new T ds)) (.mu V) :=
  pack_path hd (.ty_sub (alloc_open G _ T) hs)

end

/-! ## The benchmark as instances -/

section
variable {s : Sig}

/-- The body of the Boolean module is a subtype of the body of its interface, at the allocation
variable: `IFT <: x.Boolean` is read from the precise type of `x`. -/
def bool_body_sub (G : Ctx s) (Δ : SCl (s,x)) :
    SSub (G.cons (.mu BoolImplC)) Δ BoolImplC BoolC :=
  have hB : STy (G.cons (.mu BoolImplC)) Δ (.path (.var .here)) (.rcd (.typ LBool IFT IFT)) :=
    .ty_sub (alloc_open G Δ BoolImplC) (.subtyp_trans .subtyp_and11 .subtyp_and11)
  have hsel : SSub (G.cons (.mu BoolImplC)) Δ IFT (.sel (.var .here) LBool) := .subtyp_sel2 hB
  .subtyp_and2
    (.subtyp_and2
      (.subtyp_trans .subtyp_and11
        (.subtyp_trans .subtyp_and11 (.subtyp_typ .subtyp_bot .subtyp_refl)))
      (.subtyp_trans .subtyp_and11 (.subtyp_trans .subtyp_and12 (.subtyp_fld hsel))))
    (.subtyp_trans .subtyp_and12 (.subtyp_fld hsel))

/-- **The Boolean module at its interface, by `pack_sub`.** -/
def bool_via_sub (G : Ctx s) (Δ : SCl s) : STy G Δ (.val boolVal) BoolT :=
  pack_sub (bool_defs _ _) (bool_body_sub G _)

/-- The allocation variable of the list module at the body of its interface. -/
def mod_alloc_body (G : Ctx s) (Δ : SCl ((s,x),x)) :
    STy (Gx G) Δ (.path (.var .here)) (ModC b0) :=
  retype (open_lift (ModC b0))
    (.ty_rec_elim (T := (ModC b0).rename (Rename.succ (k := .var)).lift) (mod_alloc G Δ))

/-- **The list module at its interface, by `pack_path`.** -/
def list_via_path (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons BoolT) Δ (.val (listVal b0)) (Module b0) :=
  pack_path (mod_defs G _) (mod_alloc_body G _)

/-- **The step for `nil` is `mu_sub_at_path`**: `x.nil`, at the recursive type of its literal, is
at `Body b x`, from the comparison of the two bodies at the path `x.nil`. -/
def nil_body_at_path (G : Ctx s) (Δ : SCl ((s,x),x)) :
    STy (Gx G) Δ (.path xn) (Body (up b0) (.var .here)) :=
  have hnil : STy (Gx G) Δ (.path xn) (ListG (up b0) (.var .here) .bot .bot) :=
    .ty_new_elim
      (.ty_sub (alloc_open (G.cons BoolT) Δ (ImplC b0))
        (.subtyp_trans .subtyp_and11 .subtyp_and12))
  have hs : SSub (Gx G) Δ (ListAt (up b0) (.var .here) .bot .bot xn)
      (ListAt (up b0) (.var .here) .bot .top xn) :=
    and4_first (.subtyp_typ .subtyp_refl .subtyp_top)
  mu_sub_at_path (T := ListC (up b0) (.var .here) .bot .bot)
    (U := ListC (up b0) (.var .here) .bot .top) hnil hs

/-- **The object that `cons` returns, by `pack_any`**: its public type is not recursive. -/
def cell_via_any (G : Ctx s) (Δ : SCl (((((s,x),x),x),x),x)) :
    STy (G4 G) Δ (.val (cellVal b4 l4 E4 hd4 tl4)) (ListOf l4 E4) :=
  pack_any (cell_defs G _) (cell_alloc G _)

/-- **A type argument at a path**: a variable at `μ(t. {T : Elt..Elt})` is at `{T : Elt..Elt}`. -/
def targ_at_path {t : Sig} {G : Ctx t} {Δ : SCl t} {u : BVar t .var}
    (hu : G.lookup u = .mu TArgC) : STy G Δ (.path (.var u)) (.rcd (.typ LT Elt Elt)) :=
  mu_elim_path (T := .rcd (.typ LT Elt Elt)) (.ty_var hu)

end

end RuleAudit

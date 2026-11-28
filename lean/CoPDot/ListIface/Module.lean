import ListIface.Bool

/-!
# The list module at its interface, with no later (GDOT-25, new)

Derivations in the accepted source judgment.  No rule is added.  The Boolean module is the newest
variable `b` of the scope `(s,x)`, declared at its interface `BoolT`; the context is
`G.cons BoolT` for an arbitrary `G`.

**Result.**  `list_src : STy (G.cons BoolT) Δ (.val (listVal b)) (Module b)`: the module of
`ListIface/Syntax.lean` has the interface `Module b`, in which `nil` is at
`l.List ∧ {A : ⊥..⊥}` with no later.  **Every tree in the derivation is the empty tree**: no
member is sealed and no claim is used.

**Which rule does what.**

* *Public-literal packaging* (`ty_new_pub` with the empty tree) is used twice.
  - At the module (`list_src`).  Its third premise, `mod_alloc`, has the allocation variable `x`
    of the module at its precise recursive type and derives the interface for it.
  - At the object that `cons` returns (`cell_pub`).  The literal is the body of the innermost
    function, with no `let`.  The third premise, `cell_alloc`, has its allocation variable.
* *Ordinary path unfolding and folding* does the work inside those two premises.
  - `nil` (`mod_alloc`): `x.nil` has the recursive type of its literal; it is unfolded at
    `x.nil`; the bounds `⊥..⊥` of `A` are widened to `⊥..⊤`; the type is folded to `Body b x`;
    and `Body b x <: x.List` because **the precise type of `x` has `List : Body..Body`**.  The
    bounds `A : ⊥..⊥` are kept from the unfolded type.
  - the cell (`cell_alloc`): the same at its allocation variable, with `A : u.T..u.T` widened to
    `⊥..⊤` for `Body` and to `⊥..u.T` for the refinement, and `Body b l <: l.List` from the
    precise type of the module's self `l`, under which `cons` is typed.
* *Restricted recursive subtyping* (`subtyp_mu`) is **not used**.  `listG_mu_sub` shows what it
  gives: `μ(r. ListAt b l L U r) <: Body b l` for all bounds, so `cell_mu_route`: the precise
  type of the cell is below `l.List`.  It does not give the refinement `{A : ⊥..u.T}` of the
  result type, for which I found no derivation by subtyping alone; that is not a theorem.

**The definitions.**  `nil_defs`: the definitions of `nil` under its own self, by
`ty_def_new_fresh`, its precise type being tight (`nil_tight`); `isEmpty` returns `b.true` at
`b.Boolean`, `head` and `tail` are `diverge` at `⊥`.  `cell_defs`: the definitions of a cell;
`head` returns `hd : u.T <: r.A` and `tail` returns `tl` by covariance, both from the precise
self type of the cell.  `mod_defs`: the definitions of the module.

**Covariance.**  `listOf_cov : SSub G Δ T₁ T₂ → SSub G Δ (ListOf l T₁) (ListOf l T₂)`, for every
context, claim environment and path; premise and conclusion are in the same environment.
-/

namespace ListIface

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RelBounds (open_lift)
open NestedRel (retype)

/-! ## Two general facts -/

/-- Subtyping in the first of four conjuncts nested to the left. -/
def and4_first {t : Sig} {G : Ctx t} {Δ : SCl t} {A A' B C D : Ty t} (h : SSub G Δ A A') :
    SSub G Δ (.and (.and (.and A B) C) D) (.and (.and (.and A' B) C) D) :=
  .subtyp_and2
    (.subtyp_and2
      (.subtyp_and2
        (.subtyp_trans .subtyp_and11
          (.subtyp_trans .subtyp_and11 (.subtyp_trans .subtyp_and11 h)))
        (.subtyp_trans .subtyp_and11 (.subtyp_trans .subtyp_and11 .subtyp_and12)))
      (.subtyp_trans .subtyp_and11 .subtyp_and12))
    .subtyp_and12

/-- **Covariance of `ListOf`**: from `T₁ <: T₂`, in the same context and claim environment. -/
def listOf_cov {t : Sig} {G : Ctx t} {Δ : SCl t} (l : Path t) {T₁ T₂ : Ty t}
    (h : SSub G Δ T₁ T₂) : SSub G Δ (ListOf l T₁) (ListOf l T₂) :=
  .subtyp_and2 .subtyp_and11 (.subtyp_trans .subtyp_and12 (.subtyp_typ .subtyp_refl h))

/-- **Restricted recursive subtyping**: a list type with any element bounds is below `Body`.
The bodies are compared without reading the self. -/
def listG_mu_sub {t : Sig} {G : Ctx t} {Δ : SCl t} (b l : Path t) (L U : Ty t) :
    SSub G Δ (ListG b l L U) (Body b l) :=
  .subtyp_mu
    (.and2
      (.and2
        (.and2 (.trans .and11 (.trans .and11 (.trans .and11 (.typ .bot .top))))
          (.trans .and11 (.trans .and11 .and12)))
        (.trans .and11 .and12))
      .and12)

/-- The precise type of a list literal has tight bounds when its element bounds agree. -/
theorem list_tight {t : Sig} (b l : Path t) (E : Ty t) : (ListG b l E E).tight = true := by
  simp [Ty.tight, Dec.tight]

variable {s : Sig}

/-! ## Scopes

`b` is the newest variable of `(s,x)`.  Under the self `l` of the module, the type argument `u`,
the head `hd` and the tail `tl`, the variables are as follows. -/

/-- The Boolean module. -/
abbrev b0 : Path (s,x) := .var .here

/-- The context of the definitions of the module: its self at the precise type. -/
abbrev G1 (G : Ctx s) : Ctx ((s,x),x) := (G.cons BoolT).consSelf (ImplC b0)

abbrev b4 : Path (((((s,x),x),x),x),x) := .var (.there (.there (.there (.there .here))))
abbrev l4 : Path (((((s,x),x),x),x),x) := .var (.there (.there (.there .here)))
abbrev u4 : Path (((((s,x),x),x),x),x) := .var (.there (.there .here))
abbrev hd4 : Path (((((s,x),x),x),x),x) := .var (.there .here)
abbrev tl4 : Path (((((s,x),x),x),x),x) := .var .here

/-- `u.T`, the element type of the cell. -/
abbrev E4 : Ty (((((s,x),x),x),x),x) := .sel u4 LT

/-- The context of the body of `cons`: `l`, `u : {T : ⊥..⊤}`, `hd : u.T`, `tl : ListOf l u.T`. -/
abbrev G4 (G : Ctx s) : Ctx (((((s,x),x),x),x),x) :=
  (((G1 G).cons TParam).cons (.sel (.var .here) LT)).cons
    (ListOf (.var (.there (.there .here))) (.sel (.var (.there .here)) LT))

/-- The precise type of the cell, under its self. -/
abbrev CellC : Ty ((((((s,x),x),x),x),x),x) := ListC b4 l4 E4 E4

/-! ## `nil` -/

/-- The precise type of `nil`, under the self of the module and its own self. -/
abbrev NilC : Ty (((s,x),x),x) := ListC (up b0) (.var .here) .bot .bot

/-- **The definitions of `nil`**, under its own fresh self. -/
def nil_defs (G : Ctx s) (Δ : SCl (((s,x),x),x)) :
    SDefs ((G1 G).consSelf NilC) Δ (.var .here) (nilDefs (up b0)) NilC :=
  .ty_defs_cons
    (.ty_defs_cons
      (.ty_defs_cons (.ty_defs_one .ty_def_typ)
        (.ty_def_all (.ty_all_intro (bool_true (y := .there (.there (.there .here))) rfl))) rfl)
      (.ty_def_all (.ty_all_intro (.ty_sub (diverge_src _ _) .subtyp_bot))) rfl)
    (.ty_def_all (.ty_all_intro (.ty_sub (diverge_src _ _) .subtyp_bot))) rfl

/-! ## The object that `cons` returns -/

/-- **The definitions of the cell**, under its self. -/
def cell_defs (G : Ctx s) (Δ : SCl ((((((s,x),x),x),x),x),x)) :
    SDefs ((G4 G).consSelf CellC) Δ (.var .here) (cellDefs b4 E4 hd4 tl4) CellC :=
  have hr : STy (((G4 G).consSelf CellC).cons .top) Δ.lift (.path (.var (.there .here)))
      (.rcd (.typ LA (.sel (.var (.there (.there (.there (.there .here))))) LT)
        (.sel (.var (.there (.there (.there (.there .here))))) LT))) :=
    .ty_sub (.ty_var rfl)
      (.subtyp_trans .subtyp_and11 (.subtyp_trans .subtyp_and11 .subtyp_and11))
  have hsel : SSub (((G4 G).consSelf CellC).cons .top) Δ.lift
      (.sel (.var (.there (.there (.there (.there .here))))) LT)
      (.sel (.var (.there .here)) LA) :=
    .subtyp_sel2 hr
  .ty_defs_cons
    (.ty_defs_cons
      (.ty_defs_cons (.ty_defs_one .ty_def_typ)
        (.ty_def_all
          (.ty_all_intro
            (bool_false (y := .there (.there (.there (.there (.there (.there .here)))))) rfl)))
        rfl)
      (.ty_def_all (.ty_all_intro (.ty_sub (.ty_var rfl) hsel))) rfl)
    (.ty_def_all (.ty_all_intro (.ty_sub (.ty_var rfl) (listOf_cov _ hsel)))) rfl

/-- The context of the third premise for the cell: its allocation variable at the precise
recursive type. -/
abbrev G5 (G : Ctx s) : Ctx ((((((s,x),x),x),x),x),x) := (G4 G).cons (.mu CellC)

/-- **The allocation variable of the cell at `ListOf l u.T`**, by ordinary path typing: unfolded,
widened, folded to `Body`, and `Body <: l.List` from the precise type of the module's self. -/
def cell_alloc (G : Ctx s) (Δ : SCl ((((((s,x),x),x),x),x),x)) :
    STy (G5 G) Δ (.path (.var .here)) (ListOf l4 E4).weaken :=
  have hx : STy (G5 G) Δ (.path (.var .here)) CellC :=
    retype (open_lift CellC)
      (.ty_rec_elim (T := CellC.rename (Rename.succ (k := .var)).lift) (.ty_var rfl))
  have hA : STy (G5 G) Δ (.path (.var .here))
      (.rcd (.typ LA .bot (.sel (.var (.there (.there (.there .here)))) LT))) :=
    .ty_sub hx
      (.subtyp_trans .subtyp_and11
        (.subtyp_trans .subtyp_and11
          (.subtyp_trans .subtyp_and11 (.subtyp_typ .subtyp_bot .subtyp_refl))))
  have hBody : STy (G5 G) Δ (.path (.var .here)) (ListC b4 l4 .bot .top) :=
    .ty_sub hx (and4_first (.subtyp_typ .subtyp_bot .subtyp_top))
  have hB : STy (G5 G) Δ (.path (.var .here)) (Body (up b4) (up l4)) :=
    .ty_rec_intro (T := ListC (up b4) (up l4) .bot .top) hBody
  have hl : STy (G5 G) Δ (.path (up l4))
      (.rcd (.typ LList (Body (up b4) (up l4)) (Body (up b4) (up l4)))) :=
    .ty_sub (.ty_var rfl) (.subtyp_trans .subtyp_and11 .subtyp_and11)
  .ty_and_intro (.ty_sub hB (.subtyp_sel2 hl)) hA

/-- **The returned literal at `ListOf l u.T`**, by `ty_new_pub` with the empty tree.  The term is
the literal itself. -/
def cell_pub (G : Ctx s) (Δ : SCl (((((s,x),x),x),x),x)) :
    STy (G4 G) Δ (.val (cellVal b4 l4 E4 hd4 tl4)) (ListOf l4 E4) :=
  .ty_new_pub STree.empty (cell_defs G _) (empty_fits _ (G4 G) Δ _ _) (cell_alloc G _)

/-- The other route for one half: by restricted recursive subtyping the precise type of the cell
is below `l.List`. -/
def cell_mu_route (G : Ctx s) (Δ : SCl (((((s,x),x),x),x),x)) :
    SSub (G4 G) Δ (.mu CellC) (.sel l4 LList) :=
  have hl : STy (G4 G) Δ (.path l4) (.rcd (.typ LList (Body b4 l4) (Body b4 l4))) :=
    .ty_sub (.ty_var rfl) (.subtyp_trans .subtyp_and11 .subtyp_and11)
  .subtyp_trans (listG_mu_sub b4 l4 E4 E4) (.subtyp_sel2 hl)

/-- **`cons` at its polymorphic type**, under the self of the module. -/
def cons_src (G : Ctx s) (Δ : SCl ((s,x),x)) :
    STy (G1 G) Δ (.val (consVal (up b0) (.var .here))) (ConsPub (.var .here)) :=
  .ty_all_intro (.ty_all_intro (.ty_all_intro (cell_pub G _)))

/-! ## The module -/

/-- **The definitions of the module**, under its self at the precise type. -/
def mod_defs (G : Ctx s) (Δ : SCl ((s,x),x)) :
    SDefs (G1 G) Δ (.var .here) (modDefs b0) (ImplC b0) :=
  .ty_defs_cons
    (.ty_defs_cons (.ty_defs_one .ty_def_typ)
      (.ty_def_new_fresh (list_tight _ _ _) (nil_defs G _)) rfl)
    (.ty_def_all (cons_src G Δ)) rfl

/-- The context of the third premise for the module: its allocation variable at the precise
recursive type. -/
abbrev Gx (G : Ctx s) : Ctx ((s,x),x) := (G.cons BoolT).cons (.mu (ImplC b0))

/-- `x.nil`. -/
abbrev xn : Path ((s,x),x) := (Path.var .here).sel lNil

/-- **The allocation variable of the module at the interface**, by ordinary path typing.  `x.nil`
is unfolded at its own path, widened, folded to `Body`, and `Body <: x.List` by the precise lower
bound of `List` at `x`. -/
def mod_alloc (G : Ctx s) (Δ : SCl ((s,x),x)) :
    STy (Gx G) Δ (.path (.var .here)) (Module (b0 (s := s))).weaken :=
  have hx : STy (Gx G) Δ (.path (.var .here)) (ImplC b0) :=
    retype (open_lift (ImplC b0))
      (.ty_rec_elim (T := (ImplC b0).rename (Rename.succ (k := .var)).lift) (.ty_var rfl))
  have hLp : STy (Gx G) Δ (.path (.var .here))
      (.rcd (.typ LList (Body (up b0) (.var .here)) (Body (up b0) (.var .here)))) :=
    .ty_sub hx (.subtyp_trans .subtyp_and11 .subtyp_and11)
  have hnil0 : STy (Gx G) Δ (.path xn) (ListG (up b0) (.var .here) .bot .bot) :=
    .ty_new_elim (.ty_sub hx (.subtyp_trans .subtyp_and11 .subtyp_and12))
  have hnilC : STy (Gx G) Δ (.path xn) (ListAt (up b0) (.var .here) .bot .bot xn) :=
    .ty_rec_elim (T := ListC (up b0) (.var .here) .bot .bot) hnil0
  have hnilA : STy (Gx G) Δ (.path xn) (.rcd (.typ LA .bot .bot)) :=
    .ty_sub hnilC (.subtyp_trans .subtyp_and11 (.subtyp_trans .subtyp_and11 .subtyp_and11))
  have hnilB : STy (Gx G) Δ (.path xn) (ListAt (up b0) (.var .here) .bot .top xn) :=
    .ty_sub hnilC (and4_first (.subtyp_typ .subtyp_refl .subtyp_top))
  have hnilBody : STy (Gx G) Δ (.path xn) (Body (up b0) (.var .here)) :=
    .ty_rec_intro (T := ListC (up b0) (.var .here) .bot .top) hnilB
  have hnil : STy (Gx G) Δ (.path (.var .here)) (.rcd (.trm lNil (ListOf (.var .here) .bot))) :=
    .ty_rcd_intro (.ty_and_intro (.ty_sub hnilBody (.subtyp_sel2 hLp)) hnilA)
  have h : STy (Gx G) Δ (.path (.var .here)) (ModC b0) :=
    .ty_and_intro
      (.ty_and_intro (.ty_sub hLp (.subtyp_typ .subtyp_bot .subtyp_refl)) hnil)
      (.ty_sub hx .subtyp_and12)
  .ty_rec_intro (T := (ModC b0).rename (Rename.succ (k := .var)).lift)
    (retype (open_lift (ModC b0)).symm h)

/-- **The list module at its interface `Module b`**, with the Boolean module at `BoolT`.  By
`ty_new_pub` with the empty tree. -/
def list_src (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons BoolT) Δ (.val (listVal b0)) (Module b0) :=
  .ty_new_pub STree.empty (mod_defs G _) (empty_fits _ (G.cons BoolT) Δ _ _) (mod_alloc G _)

/-- The module at its precise recursive type, as an ordinary literal. -/
def list_precise (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons BoolT) Δ (.val (listVal b0)) (.mu (ImplC b0)) :=
  .ty_new_intro (mod_defs G _)

end ListIface

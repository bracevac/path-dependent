import SealSource.Elab
import PublicClaim.Cyclic
import RelBounds.Open

/-!
# Relative seal bounds for a family of cyclic root members (GDOT-23, new)

A construction over the accepted source rules.  No rule is added.

**The family.**  `Shape` is a metatheoretic family of existing types, not new syntax:

```text
F ::= self | rel | top | F ∧ F          F(X, R):   self ↦ X,  rel ↦ R,  top ↦ ⊤,  ∧ ↦ ∧
```

For a shape `F` and **any type `R` of the outer scope `s`**, weakened under the self `z`:

```text
V(z)    = F(z.B, R)
E(z)    = {B : V(z)..V(z)} ∧ {k : ∀(v : z.B) z.B}
literal = ν(z : E(z)) { B = V(z); k = λ(v : z.B). v }          litOf F R : Tm s
tree    = B : R..⊤ as V(z)                                      treeOf F R, one root declaration
```

`R` may mention any number of older paths.  The member `B` is defined through itself wherever
the shape has `self`.

* `lower_fits`: the lower obligation `R <: F(z.B, R)`, **in justification mode at any level, in
  any context**, from the tree's own claim at the self: the suspended injection for `self`,
  reflexivity for `rel`, `⊤` for `top`, intersection introduction for `∧`.  By recursion on the
  shape.
* `tree_fits`: **the relative tree fits the literal, for every shape, every `R`, every outer
  context and every claim environment.**  Nothing is asked of the environment at the paths that
  `R` mentions.
* `defs_typed`: the definitions are typed at `E(z)`, in any context and environment.
* `lit_tree_src`: the literal at its precise type, by the derived rule `ty_new_tree`.
* `PubL L = μ(z. {B : L..⊤} ∧ {k : ∀(v : z.B) z.B})`, for a type `L` of the outer scope.
  `lit_pub`: **the literal has the ordinary type `PubL L`, from a proof of `L <: R`.**  The
  hypothesis is an ordinary subtyping derivation

  ```text
  SSub (G, x : μ(z. E(z))) (Δ, claims of the tree at x) L↑ R↑
  ```

  **in the environment of the allocation variable `x`**: the context of the third premise of
  `ty_new_pub`.  It is not a derivation in the outer context `G; Δ`.  A theorem from
  `SSub G Δ L R` would need weakening of ordinary subtyping under a variable, which the accepted
  frontend does not have and this project does not prove.  The proof is: the claim
  `x.B : R..⊤`, widened to `L..⊤` by the hypothesis; the method from the precise type; folding.
* `pub_k`, `pub_lower`, `client_pub`: **a client of the public type**: with `e : PubL L` and an
  argument `q : L`, the call `e.k(q)` is typed, at `e.B`; the method keeps its parameter type
  `z.B`.
* `lit_pub_adm`: a closed instance is admissible, by the accepted elaboration.

**What is covered.**  Root declarations; the upper bound `⊤`; bodies built from the self
selection, one outer type and `⊤` by intersection.  **Not covered**: an upper bound other than
`⊤`; record, function or recursive type formers around the self selection; declarations at
nested literals; and nothing is said about continuations that were typed with another tree.
-/

namespace RelBounds

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open CoPDotProbe (PRel Conv)
open CoPDotAnn (ATm)
open CoPDotEval (SealTab)
open SealStore (Adm)
open SealSource
open PublicClaim.Control (LB lk)
open ResultInterface.Source (single)

/-! ## The family -/

/-- **Shapes** of the definition of the member: the self selection, the outer type, `⊤`, and
intersections. -/
inductive Shape where
  | self : Shape
  | rel : Shape
  | top : Shape
  | and : Shape → Shape → Shape

/-- The type of a shape, at the type `X` for the self selection and `R` for the outer type. -/
def Shape.ty {t : Sig} (X R : Ty t) : Shape → Ty t
  | .self => X
  | .rel => R
  | .top => .top
  | .and f g => .and (f.ty X R) (g.ty X R)

variable {s : Sig}

/-- `z.B`, under the self. -/
abbrev zB : Ty (s,x) := .sel (.var .here) LB

/-- `{k : ∀(v : z.B) z.B}`, under the self. -/
abbrev kTy : Ty (s,x) :=
  .rcd (.trm lk (.all (.sel (.var .here) LB) (.sel (.var (.there .here)) LB)))

/-- `V(z) = F(z.B, R)`. -/
abbrev Vof (f : Shape) (R : Ty s) : Ty (s,x) := f.ty zB R.weaken

/-- `E(z) = {B : V(z)..V(z)} ∧ {k : ∀(v : z.B) z.B}`. -/
abbrev Eof (f : Shape) (R : Ty s) : Ty (s,x) := .and (.rcd (.typ LB (Vof f R) (Vof f R))) kTy

/-- `{ B = V(z); k = λ(v : z.B). v }`. -/
abbrev defsOf (f : Shape) (R : Ty s) : Defs (s,x) :=
  .cons (.cons .nil (.typ LB (Vof f R)))
    (.trm lk (.defv (.lam (.sel (.var .here) LB) (.path (.var .here)))))

/-- **The literal** of the family. -/
abbrev litOf (f : Shape) (R : Ty s) : Tm s := .val (.new (Eof f R) (defsOf f R))

/-- **The relative tree**: `B : R..⊤ as V(z)`, at the root. -/
abbrev treeOf (f : Shape) (R : Ty s) : STree s := .node [⟨LB, Vof f R, R.weaken, .top⟩] .nil

/-! ## The tree fits -/

/-- **The lower obligation**, from an own claim `z.B : R..U`: by recursion on the shape. -/
def lower_fits {t : Sig} {n : Nat} {G : Ctx t} {Δ : SCl t} {l : Path t} {R U : Ty t}
    (h : Δ l LB = some (R, U)) : (f : Shape) → JSub n G Δ R (f.ty (.sel l LB) R)
  | .self => .inj h
  | .rel => .refl
  | .top => .top
  | .and f g => .and2 (lower_fits h f) (lower_fits h g)

/-- The claim that the tree gives at the self, and the continuation at the bound variable. -/
theorem own_claim (Δ : SCl s) (f : Shape) (R : Ty s) :
    (Δ.cons (claims (treeOf f R).flat)) (.var .here) LB = some (R.weaken, .top) := rfl

/-- **The relative tree fits**, for every shape, outer type, context and claim environment. -/
def tree_fits (f : Shape) (R : Ty s) (G : Ctx s) (Δ : SCl s) :
    TreeTy s.length G Δ (Eof f R) (defsOf f R) (treeOf f R) :=
  .node (fun e he => by cases List.mem_singleton.mp he; rfl)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
    (single (lower_fits (own_claim Δ f R) f))
    (single .top) .nil

/-- **The definitions are typed** at `E(z)`, in any context and environment. -/
def defs_typed (f : Shape) (R : Ty s) (G : Ctx (s,x)) (Δ : SCl (s,x)) :
    SDefs G Δ (.var .here) (defsOf f R) (Eof f R) :=
  .ty_defs_cons (.ty_defs_one .ty_def_typ) (.ty_def_all (.ty_all_intro (.ty_var rfl))) rfl

/-- The literal at its precise type, with the relative tree: the derived rule of GDOT-18. -/
def lit_tree_src (f : Shape) (R : Ty s) (G : Ctx s) (Δ : SCl s) :
    STy G Δ (litOf f R) (.mu (Eof f R)) :=
  .ty_new_tree (treeOf f R) (defs_typed f R _ _) (tree_fits f R G Δ)

/-! ## The public type -/

/-- `{B : L..⊤} ∧ {k : ∀(v : z.B) z.B}`, under the self, for `L` of the outer scope. -/
abbrev PubBody (L : Ty s) : Ty (s,x) := .and (.rcd (.typ LB L.weaken .top)) kTy

/-- **The public type**: `μ(z. {B : L..⊤} ∧ {k : ∀(v : z.B) z.B})`. -/
abbrev PubL (L : Ty s) : Ty s := .mu (PubBody L)

/-- The allocation variable at `{k : ∀(v : x.B) x.B}`, from its precise type. -/
def alloc_k (f : Shape) (R : Ty s) (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons (.mu (Eof f R))) Δ (.path (.var .here)) kTy :=
  have h : STy (G.cons (.mu (Eof f R))) Δ (.path (.var .here))
      (((Eof f R).rename (Rename.succ (k := .var)).lift).substPath (.var .here)) :=
    .ty_rec_elim (T := (Eof f R).rename (Rename.succ (k := .var)).lift) (.ty_var rfl)
  .ty_sub (open_lift (Eof f R) ▸ h) .subtyp_and12

/-- **The third premise**: the allocation variable at the public type, from `L <: R` in its
environment.  The claim `x.B : R..⊤` is widened to `L..⊤`. -/
def alloc_pub (f : Shape) (R L : Ty s) (G : Ctx s) (Δ : SCl s)
    (hLR : SSub (G.cons (.mu (Eof f R))) (Δ.cons (claims (treeOf f R).flat)) L.weaken R.weaken) :
    STy (G.cons (.mu (Eof f R))) (Δ.cons (claims (treeOf f R).flat)) (.path (.var .here))
      (PubL L).weaken :=
  have h : STy (G.cons (.mu (Eof f R))) (Δ.cons (claims (treeOf f R).flat)) (.path (.var .here))
      (PubBody L) :=
    .ty_and_intro
      (.ty_sub (.ty_claim (L := R.weaken) (U := .top) (own_claim Δ f R))
        (.subtyp_typ hLR .subtyp_refl))
      (alloc_k f R G _)
  .ty_rec_intro (T := (PubBody L).rename (Rename.succ (k := .var)).lift)
    ((open_lift (PubBody L)).symm ▸ h)

/-- **The literal at the public type `PubL L`**, by `ty_new_pub` with the relative tree, from an
ordinary proof of `L <: R` in the environment of the allocation variable. -/
def lit_pub (f : Shape) (R L : Ty s) (G : Ctx s) (Δ : SCl s)
    (hLR : SSub (G.cons (.mu (Eof f R))) (Δ.cons (claims (treeOf f R).flat)) L.weaken R.weaken) :
    STy G Δ (litOf f R) (PubL L) :=
  .ty_new_pub (treeOf f R) (defs_typed f R _ _) (tree_fits f R G Δ) (alloc_pub f R L G Δ hLR)

/-! ## A client of the public type -/

section
variable (L : Ty s) (G : Ctx s) (Δ : SCl (s,x))

/-- The opened public type of a variable declared at `PubL L`. -/
def pub_open : STy (G.cons (PubL L)) Δ (.path (.var .here)) (PubBody L) :=
  have h : STy (G.cons (PubL L)) Δ (.path (.var .here))
      (((PubBody L).rename (Rename.succ (k := .var)).lift).substPath (.var .here)) :=
    .ty_rec_elim (T := (PubBody L).rename (Rename.succ (k := .var)).lift) (.ty_var rfl)
  open_lift (PubBody L) ▸ h

/-- `e.k` at `∀(v : e.B) e.B`. -/
def pub_k : STy (G.cons (PubL L)) Δ (.path ((Path.var .here).sel lk))
    (.all (.sel (.var .here) LB) (.sel (.var (.there .here)) LB)) :=
  .ty_new_elim (.ty_sub (pub_open L G Δ) .subtyp_and12)

/-- The public lower bound: `L <: e.B`. -/
def pub_lower : SSub (G.cons (PubL L)) Δ L.weaken (.sel (.var .here) LB) :=
  .subtyp_sel2 (T := .top) (.ty_sub (pub_open L G Δ) .subtyp_and11)

/-- **A client**: `e.k(q)` for an argument `q : L`, at `e.B`.  The method parameter is `z.B`. -/
def client_pub {q : Path (s,x)} (hq : STy (G.cons (PubL L)) Δ (.path q) L.weaken) :
    STy (G.cons (PubL L)) Δ (.app ((Path.var .here).sel lk) q) (.sel (.var .here) LB) :=
  .ty_all_elim (S := .sel (.var .here) LB) (T := .sel (.var (.there .here)) LB) (pub_k L G Δ)
    (.ty_sub hq (pub_lower L G Δ))

end

/-! ## Admissibility of a closed instance -/

/-- **A closed literal of the family at its public type is admissible**, with exact erasure, by
the accepted elaboration. -/
theorem lit_pub_adm (f : Shape) (R L : Ty ([] : Sig))
    (hLR : SSub (Ctx.nil.cons (.mu (Eof f R))) (SCl.empty.cons (claims (treeOf f R).flat))
      L.weaken R.weaken) :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a (PubL L) ∧ a.erase = litOf f R :=
  source_adm (lit_pub f R L .nil SCl.empty hLR)

end RelBounds

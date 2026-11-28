import Coercions.CoPDot.ClaimScope.Model
import Coercions.CoPDot.Core.Review.Absorbed

/-!
# M1: what `ty_let_tree` gives that `ty_new_pub` with an ordinary `let` does not

`ty_let_tree` types its continuation with the claims of the tree at the bound variable.
`ty_let (ty_new_pub …)` types it at `Δ.lift`: the bound variable has an ordinary type `V` and no
claim.  In ordinary mode a claim can be published in `V` (`CoPDot/ClaimScope.lean`, the cyclic
method).  **Justification mode reads no older variable's type, only older claims**
(`JPath.root`, `JPath.claim`, `JSub.inj`).  So a downstream sealed literal whose tree justifies
a bound by a claim at the bound variable fits only under `ty_let_tree`.

```text
let x = ν(z : {A : ⊤..⊤}) { A = ⊤ }          tree  A : ⊤..⊤ as ⊤
in  ν(w : {B : ⊤..⊤}) { B = ⊤ }               tree  B : ⊥..x.A as ⊤
upper obligation of the downstream tree:   ⊤ <: x.A, at level 1
```

* `letTree_reduces` (checked): a `ty_let_tree` whose continuation is typed at `Δ.lift` is
  `ty_let` of `ty_new_pub` at the precise type.  That condition is sufficient, not necessary.
* `downstream_fits` (checked): with the claims that `ty_let_tree` gives the continuation, the
  downstream tree fits, **in every context**: `⊤ <: x.A` is `JSub.inj` at the older claim.
* `downstream_rejected` (checked): at `SCl.empty.lift`, the environment that `ty_let` gives the
  continuation, the downstream tree has **no derivation, in every context**, so whatever type
  `V` the allocation of `x` is published at.  The proof is by the model of
  `CoPDot/ClaimScope/Model.lean`, with `x.A` empty and every other selection everything.
* `prog_letTree` (checked): the program with both literals sealed, through `ty_let_tree`.
* `prog_plain` (checked): **the same program at the same type with no `ty_let_tree`**, the
  downstream literal unsealed.  This witness separates trees, not the typability of this program.
-/

namespace CoPDot.ClaimScope

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSourceW
open CoPDot.CoreReview (STyA SDefsA)

/-! ## The sufficient condition -/

/-- **A `ty_let_tree` whose continuation needs no claim at the bound variable** is `ty_let` of
`ty_new_pub`, the variable at the precise type. -/
def letTree_reduces {s : Sig} {G : Ctx s} {Δ : SCl s} {T : Ty (s,x)} {ds : Defs (s,x)}
    {u : Tm (s,x)} {U : Ty s} (M : STree s)
    (dds : SDefsA (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T)
    (dtree : TreeTy s.length G Δ T ds M)
    (du : STyA (G.cons (.mu T)) Δ.lift u U.weaken) :
    STyA G Δ (.lett (.val (.new T ds)) u) U :=
  .ty_let (.ty_new_pub M dds dtree (.ty_var rfl)) du

namespace Downstream

abbrev LA : Label := .typ 420
abbrev LB : Label := .typ 421

/-- `{A : ⊤..⊤}`. -/
abbrev Tx : Ty ([],x) := .rcd (.typ LA .top .top)
abbrev dsx : Defs ([],x) := .cons .nil (.typ LA .top)
/-- `A : ⊤..⊤ as ⊤`. -/
abbrev Mx : STree [] := .node [⟨LA, .top, .top, .top⟩] .nil

/-- `{B : ⊤..⊤}`, under `x`. -/
abbrev Tw : Ty (([],x),x) := .rcd (.typ LB .top .top)
abbrev dsw : Defs (([],x),x) := .cons .nil (.typ LB .top)
/-- `x.A`, under the self `w`. -/
abbrev xA : Ty (([],x),x) := .sel (.var (.there .here)) LA
/-- `B : ⊥..x.A as ⊤`. -/
abbrev Mw : STree ([],x) := .node [⟨LB, .top, .bot, xA⟩] .nil

/-- `let x = ν(z : {A : ⊤..⊤}) {A = ⊤} in ν(w : {B : ⊤..⊤}) {B = ⊤}`. -/
abbrev prog : Tm [] := .lett (.val (.new Tx dsx)) (.val (.new Tw dsw))

/-- The claims that `ty_let_tree` gives the continuation: `x.A : ⊤..⊤`. -/
abbrev Δx : SCl ([],x) := SCl.empty.cons (claims Mx.flat)

/-! ## The downstream tree -/

/-- **With the claim at `x`, the downstream tree fits**, in every context. -/
def downstream_fits (G : Ctx ([],x)) : TreeTy 1 G Δx Tw dsw Mw :=
  .node
    (fun e he => by cases List.mem_singleton.mp he; rfl)
    (by decide)
    (fun e he => by cases List.mem_singleton.mp he; exact .bot)
    (fun e he => by cases List.mem_singleton.mp he; exact .inj rfl)
    .nil

/-- The countermodel: `x.A` is empty, every other selection is everything. -/
def ρx : Asg (([],x),x) := fun p A _ => ¬ (p = .var (.there .here) ∧ A = LA)

/-- Its axioms hold at `SCl.empty.lift` with the claims of the downstream tree. -/
theorem valid_x (G : Ctx ([],x)) :
    Valid 1 (G.consSelf Tw) ((SCl.empty.lift : SCl ([],x)).cons (claims Mw.flat)) ρx where
  root := by
    intro y hy
    have : y = .here := level_here_only (s := ([],x)) hy
    subst this
    refine interp_typ.mpr ⟨fun q _ => ?_, fun h => absurd h (by decide)⟩
    simp [ρx]
  claim := by
    intro l A L U h
    simp only [SCl.cons] at h
    cases hl : unweaken l with
    | some l₀ =>
        rw [hl] at h
        simp only [SCl.lift, SCl.cons] at h
        cases hl₀ : unweaken l₀ with
        | some l₁ => rw [hl₀] at h; simp [SCl.empty] at h
        | none => rw [hl₀] at h; simp at h
    | none =>
        rw [hl] at h
        simp only [STree.flat, List.map_cons, List.map_nil, STrees.flatWith, List.append_nil,
          claims] at h
        split at h
        · rename_i hc
          obtain ⟨hp, -⟩ := hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨fun q hq => (interp_bot hq).elim, fun hlt => ?_⟩
          subst hp
          exact absurd hlt (by decide)
        · simp at h

/-- **At the environment of an ordinary `let`, the downstream tree has no derivation**, in
every context. -/
theorem downstream_rejected (G : Ctx ([],x)) :
    ¬ Nonempty (TreeTy 1 G (SCl.empty.lift : SCl ([],x)) Tw dsw Mw) := by
  rintro ⟨d⟩
  cases d with
  | node _ _ _ hup _ =>
      have hd := hup ⟨LB, .top, .bot, xA⟩ (List.mem_singleton_self _)
      refine no_jsub (valid_x G) (q := .var .here) interp_top ?_ ⟨hd⟩
      rw [interp_sel]
      simp [ρx]

/-! ## The program -/

def dsxTy : SDefsA (Ctx.nil.consSelf Tx) (SCl.empty.cons (claims Mx.flat)) (.var .here) dsx Tx :=
  .ty_defs_one .ty_def_typ

def treeX : TreeTy 0 Ctx.nil SCl.empty Tx dsx Mx :=
  .node
    (fun e he => by cases List.mem_singleton.mp he; rfl)
    (by decide)
    (fun e he => by cases List.mem_singleton.mp he; exact .top)
    (fun e he => by cases List.mem_singleton.mp he; exact .top)
    .nil

/-- **Both literals sealed**, the downstream tree justified by the older claim: `ty_let_tree`. -/
def prog_letTree : STyA .nil SCl.empty prog .top :=
  .ty_let_tree Mx dsxTy treeX
    (.ty_new_pub Mw (.ty_defs_one .ty_def_typ) (downstream_fits _)
      (.ty_sub (.ty_var rfl) .subtyp_top))

/-- **The same program at the same type, with no `ty_let_tree`**: `x` by `ty_new_pub` and an
ordinary `let`, the downstream literal unsealed. -/
def prog_plain : STyA .nil SCl.empty prog .top :=
  .ty_let (.ty_new_pub Mx dsxTy treeX (.ty_var rfl))
    (.ty_sub (.ty_new_intro (.ty_defs_one .ty_def_typ)) .subtyp_top)

end Downstream

end CoPDot.ClaimScope

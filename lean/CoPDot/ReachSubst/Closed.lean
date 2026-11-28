import ReachSubst.General

/-!
# A closed caller of the reverse literal: syntax and source typing (GDOT-33, new)

```text
OBody(o) = {B : o.B..o.B}      O = μ(o. OBody(o))      vO = ν(o : OBody(o)) {B = o.B}
I_O      = the root tree declaring B : ⊤..⊤ as o.B
G*       = ∅, o : O             Δ* = the claims of I_O at o

P = let o = vO in  let h = λ(x : {B : ⊤..⊤}). e_rev(x) in  h o
```

* `OBody`, `OTy`, `dO`, `vO`, `IO`: the cyclic initializer and its interface tree.  `Gs`, `Δs`:
  the context and the claim environment of the continuation of `ty_let_tree` at `vO`.
* `vO_defs`, `vO_tree`: the definitions premise and the tree premise for `vO`.  `Δs_lookup`: the
  lookup equation `Δ* o B = (⊤, ⊤)`.  `o_TB`: `G*; Δ* ⊢ o : {B : ⊤..⊤}`, by the claim.
* `erevX`, `Th`, `lamV`, `callTm`, `P`: the function, its type `∀(x : TB) μ(z. …x…)`, the call
  and the program.  `Gh`, `Δh`: the context and claims after the second allocation: `h` at its
  function type, and the claims lifted.
* `lam_typed`: the function at its dependent type, by the accepted source derivation `rev_lit`.
  `arg_typed`: the argument, by the lifted claim (`Δh_lookup`).  `call_typed`: **the call in its
  actual context, at the precise dependent result type**.  `P_typed`: the closed program at `⊤`,
  with `I_O` at the outer `let`; the last subsumption only removes the local binders from the
  type.
* `o5`, `reduct`: the reverse literal with `o` for the parameter, in the scope of `o` and `h`.
-/

namespace ReachSubst

open Paths.FCdot (Sig BVar Kind Label Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy)
open SealSource
open SelfAlloc (lB)
open TermSubst (TB x4)
open SubstBoundary (TrrAt drrAt rev_lit)
open ResultInterface.Source (single)

variable {s : Sig}

/-! ## The initializer -/

/-- `{B : o.B..o.B}`, under the self `o`. -/
abbrev OBody {t : Sig} : Ty (t,x) := .rcd (.typ lB (.sel (.var .here) lB) (.sel (.var .here) lB))

/-- `μ(o. {B : o.B..o.B})`. -/
abbrev OTy {t : Sig} : Ty t := .mu OBody

/-- `{ B = o.B }`. -/
abbrev dO {t : Sig} : Defs (t,x) := .cons .nil (.typ lB (.sel (.var .here) lB))

/-- `ν(o : {B : o.B..o.B}) { B = o.B }`. -/
abbrev vO {t : Sig} : Val t := .new OBody dO

/-- The root tree declaring `B : ⊤..⊤`, for the member defined as `o.B`. -/
abbrev IO {t : Sig} : STree t := .node [⟨lB, .sel (.var .here) lB, .top, .top⟩] .nil

/-- `G* = ∅, o : O`. -/
abbrev Gs : Ctx (([] : Sig),x) := Ctx.nil.cons OTy

/-- `Δ*`: the claims of `I_O` at `o`. -/
abbrev Δs : SCl (([] : Sig),x) := SCl.empty.cons (claims (IO (t := ([] : Sig))).flat)

/-- The definitions premise for `vO`. -/
def vO_defs (G : Ctx s) (Δ : SCl (s,x)) : SDefs (G.consSelf OBody) Δ (.var .here) dO OBody :=
  .ty_defs_one .ty_def_typ

/-- The tree premise for `vO`: `⊤ <: o.B` by the tree's own claim, `o.B <: ⊤`. -/
def vO_tree : TreeTy ([] : Sig).length Ctx.nil SCl.empty OBody dO IO :=
  .node (fun e he => by cases List.mem_singleton.mp he; rfl)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
    (single (.inj rfl)) (single .top) .nil

/-- **The lookup equation**: `Δ*` has the claim `o.B : ⊤..⊤`. -/
theorem Δs_lookup : Δs (.var .here) lB = some (.top, .top) := rfl

/-- **`G*; Δ* ⊢ o : {B : ⊤..⊤}`**, by the claim. -/
def o_TB : STy Gs Δs (.path (.var .here)) TB := .ty_claim Δs_lookup

/-! ## The caller -/

/-- `e_rev(x)`, in the scope of `o` and `x`. -/
abbrev erevX : Tm ((([] : Sig),x),x) := .val (.new (TrrAt x4) (drrAt x4))

/-- The type of `h`: `∀(x : {B : ⊤..⊤}) μ(z. {g : μ(w. W_x)})`. -/
abbrev Th : Ty (([] : Sig),x) := .all TB (.mu (TrrAt x4))

/-- `λ(x : {B : ⊤..⊤}). e_rev(x)`. -/
abbrev lamV : Val (([] : Sig),x) := .lam TB erevX

/-- `h o`. -/
abbrev callTm : Tm ((([] : Sig),x),x) := .app (.var .here) (.var (.there .here))

/-- **The closed program.** -/
abbrev P : Tm ([] : Sig) := .lett (.val vO) (.lett (.val lamV) callTm)

/-- The context of the call: `o : O, h : ∀(x : TB) …`. -/
abbrev Gh : Ctx ((([] : Sig),x),x) := Gs.cons Th

/-- The claims at the call: those of `I_O`, lifted under `h`. -/
abbrev Δh : SCl ((([] : Sig),x),x) := Δs.lift

/-- `o`, under `h`, the enclosing self, the stored self and a parameter. -/
abbrev o5 {t : Sig} : Path (((((t,x),x),x),x),x) :=
  .var (.there (.there (.there (.there .here))))

/-- The reverse literal with `o` for the parameter, in the scope of `o` and `h`. -/
abbrev reduct : Tm ((([] : Sig),x),x) := .val (.new (TrrAt o5) (drrAt o5))

/-- The function at its dependent type, by the accepted source derivation. -/
def lam_typed : STy Gs Δs (.val lamV) Th := .ty_all_intro (rev_lit Gs Δs.lift)

/-- The lifted claim at the call. -/
theorem Δh_lookup : Δh (.var (.there .here)) lB = some (.top, .top) := rfl

/-- The argument at the call: `o : {B : ⊤..⊤}`, by the lifted claim. -/
def arg_typed : STy Gh Δh (.path (.var (.there .here))) TB := .ty_claim Δh_lookup

/-- **The call, in its actual context, at the precise dependent result type.** -/
def call_typed : STy Gh Δh callTm (.mu (TrrAt o5)) :=
  .ty_all_elim (S := TB) (T := .mu (TrrAt x4)) (.ty_var rfl) arg_typed

/-- **The closed program has a source derivation at `⊤`**, with `I_O` at the outer `let`. -/
def P_typed : STy Ctx.nil SCl.empty P .top :=
  .ty_let_tree IO (vO_defs _ _) vO_tree
    (.ty_let (U := .top) lam_typed (.ty_sub call_typed .subtyp_top))

end ReachSubst

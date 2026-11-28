import Bench.Inversion
import GDOT69Contracts

/-!
# The list client: a marked derivation from two missing judgments (GDOT-69, new)

**No inhabitant of `GDOT69.ListMembership` is given here, and the contract is not refuted.**
This module has a conditional result:

```lean
listWitness : CellHyp → NilHyp → GDOT69.ListMembership
```

`CellHyp` and `NilHyp` are two judgments of the frozen class O⁺ (`Coverage.OSp`), each of a
recursive type at an intersection of two types, in a fixed context.  `Bench/ListObstruction.lean`
proves that neither has a derivation.  So this module does not show membership; it shows which
two steps a derivation of this form lacks.  No rule, image or contract is changed.

**The derivation `D_list`.**  It is in the frozen judgment `F1`, at the empty context, of the
gDOT term `progE` at the type `R0 = ▷▷(⊤ → ⊤)`, which erases to `ListIface.Elt`.  Its image is
`ListIface.prog` by `rfl` (`D_list_img`), for every pair of derivations of the two judgments:
the actual Boolean module, list module and client.

* **The markings.**  Every type member is plain; every sealing is empty; no anchor is used.
  The declared bounds of a type member with the definition `V` are `V..▷V`: `Boolean : IFT..▷IFT`
  (`gBoolC`), `List : Body..▷Body` (`gModC`), `A : ⊥..▷⊥` in `nil` (`gNilC`), `A : u.T..▷u.T` in
  the cell (`gCellC`), `T : Elt..▷Elt` in the type argument (`gTArgC`).  The types of lists
  have one more later: the tail of a list is at `l.List ∧ {A : ⊥..▷p.A}`, and the lists of `T`
  are `gListOf l T = l.List ∧ {A : ⊥..▷T}`.
* **The selves.**  In the body of a function the self of the enclosing object is read without
  its later, by the frozen strong rule for functions (`CtxStrip` with `.later`): `d.loop` in the
  loop object, `r.A` in the cell, `l.List` in the body of `cons`.
* **`nil`** is a stored object at its own recursive type, `μ(gNilC)`; the declared type of the
  field is that type.
* **`cons`** returns the cell by the rule `obj`.  Its subsumption is the first missing
  judgment.
* **The client** binds the type argument by `letobj`, the element and the three applications
  by `lett`.  The argument `lists.nil` of the last application is at the second missing
  judgment.  `xs.head` is read through the upper bound `▷Body` of `List`: the later commutes
  with the recursive type and with the intersections (`GEq.later_mu`, `GEq.later_and`), the
  term rule `skip` removes it, and the frozen `proj` projects the field.  The gDOT term has
  that one `skip`.  The result is at `xs.A <: ▷u.T <: ▷▷Elt`.

**The two missing judgments.**  With `l.List` the type of lists and `u.T` the element type:

```text
CellHyp :  μ(cell) <:⁺ l.List ∧ {A : ⊥..▷u.T}        in the body of `cons`
NilHyp  :  μ(nil)  <:⁺ lists.List ∧ {A : ⊥..▷u.T}    at the application `c2 lists.nil`
```

Each is the conjunction of two judgments that the frozen classes derive (`cellHypX`,
`cellHypY`, `nilHypX`, `nilHypY`; `hyp_types`): the first conjunct in class O, by the rule for
recursive types and the lower bound of `List`; the second in class O⁺, by the elimination of
the recursive type.  Class O⁺ has no rule for an intersection, and the rule of class O for an
intersection asks both premises in class O.  In the transcribed subtyping without marks,
`GSub`, both judgments are derivable by the artifact's rule `iStp_And` (`cellHyp_gsub`,
`nilHyp_gsub`).

**Without marks.**  `D_list_gtyp : GTyp .nil progE R0`: the gDOT term is typed by the
transcribed gDOT rules, with no hypothesis.  This is the unconditional statement behind
`listWitness`, whose two hypotheses have no derivation.  It has no image and is not a membership
result.
-/

namespace Bench.LW

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open Coverage.Instances (ctxStrip_refl)
open ListIface (LA LList LBool LT lIsEmpty lHead lTail lNil lCons lTrue lFalse lLoop up)

/-! ## The Boolean module -/

/-- `IFT`, as a gDOT type: no later. -/
abbrev gIFT {t : Sig} : GTy t :=
  .all (.rcd (.typ LA .bot .top))
    (.all (.sel (.var .here) LA)
      (.all (.sel (.var (.there .here)) LA) (.sel (.var (.there (.there .here))) LA)))

/-- `∀(t : x.A) ∀(f : x.A) x.A`, under `x`. -/
abbrev gIFT1 {t : Sig} : GTy (t,x) :=
  .all (.sel (.var .here) LA)
    (.all (.sel (.var (.there .here)) LA) (.sel (.var (.there (.there .here))) LA))

/-- The gDOT type of the Boolean module, under its self:
`{Boolean : IFT..▷IFT} ∧ ({true : IFT} ∧ ({false : IFT} ∧ ⊤))`. -/
abbrev gBoolC {t : Sig} : GTy (t,x) :=
  .and (.rcd (.typ LBool gIFT (.later gIFT)))
    (.and (.rcd (.trm lTrue gIFT)) (.and (.rcd (.trm lFalse gIFT)) .top))

abbrev eTrue {t : Sig} : GTm (t,x) := .tv (.abs (.tv (.abs (.tv (.var (.there .here))))))
abbrev eFalse {t : Sig} : GTm (t,x) := .tv (.abs (.tv (.abs (.tv (.var .here)))))

abbrev boolDms {t : Sig} : GDms (t,x) :=
  .cons LBool (.tysyn gIFT) (.cons lTrue (.fn eTrue) (.cons lFalse (.fn eFalse) .nil))

/-- **The definitions of the Boolean module**: `Boolean` plain. -/
def boolMems {t : Sig} (n : Nat) (Γ : GCtx t) (ud ub : Av (t,x)) (ΘO ΘJ : GCl (t,x)) :
    Mems n (Γ.consSelf (.later gBoolC)) ud ub ΘO ΘJ boolDms gBoolC [] .nil :=
  .plain (A := LBool) (V := gIFT) (L := gIFT) (U := .later gIFT) .addLater .refl
    (.fn (a := lTrue) (T₁ := .rcd (.typ LA .bot .top)) (T₂ := gIFT1) (ctxStrip_refl _)
      (.lam (ctxStrip_refl _)
        (.lam (ctxStrip_refl _) (.path (p := .var (.there .here)) (.var rfl rfl))))
      .refl
      (.fn (a := lFalse) (T₁ := .rcd (.typ LA .bot .top)) (T₂ := gIFT1) (ctxStrip_refl _)
        (.lam (ctxStrip_refl _)
          (.lam (ctxStrip_refl _) (.path (p := .var .here) (.var rfl rfl))))
        .refl .nil rfl)
      rfl)
    rfl

theorem bool_prec {t : Sig} (n : Nat) (Γ : GCtx t) (ud ub : Av (t,x)) (ΘO ΘJ : GCl (t,x)) :
    (boolMems n Γ ud ub ΘO ΘJ).prec = ListIface.BoolImplC := rfl

theorem bool_defs {t : Sig} (n : Nat) (Γ : GCtx t) (ud ub : Av (t,x)) (ΘO ΘJ : GCl (t,x)) :
    toDefs (boolMems n Γ ud ub ΘO ΘJ).defs = ListIface.boolDefs := rfl

/-! ## Divergence -/

/-- `{loop : ⊤ → ⊥} ∧ ⊤`, under the self. -/
abbrev gLoopC {t : Sig} : GTy (t,x) := .and (.rcd (.trm lLoop (.all .top .bot))) .top

abbrev loopDms {t : Sig} : GDms (t,x) :=
  .cons lLoop (.fn (.app (.proj (.tv (.var (.there .here))) lLoop) (.tv (.var .here)))) .nil

/-- The definitions of the loop object.  In the body of the function the self is read without
its later, by the strong rule for functions. -/
def loopMems {t : Sig} (n : Nat) (Γ : GCtx t) (ud ub : Av (t,x)) (hub : ub .here = false)
    (ΘO ΘJ : GCl (t,x)) :
    Mems n (Γ.consSelf (.later gLoopC)) ud ub ΘO ΘJ loopDms gLoopC [] .nil :=
  .fn (a := lLoop) (Γ' := Γ.consSelf gLoopC) (T₁ := .top) (T₂ := .bot)
    (.consSelf (ctxStrip_refl Γ) .later)
    (.appP (T₁ := .top) (T₂ := .bot) (p₂ := .var .here)
      (.path (p := (Path.var (.there .here)).sel lLoop)
        (.fldE (.isub (.ofO .and1) (.var hub rfl))))
      (.var rfl rfl))
    .refl .nil rfl

/-- `let d = ν(..) in d.loop x`, under a variable `x`. -/
abbrev divergeE {t : Sig} : GTm (t,x) :=
  .app (.tv (.abs (.app (.proj (.tv (.var .here)) lLoop) (.tv (.var (.there .here))))))
    (.tv (.obj loopDms))

/-- **Divergence at `⊥`**, under a readable variable at `⊤`. -/
def divergeD {t : Sig} (Γ : GCtx t) (u : Av (t,x)) (hu : u .here = false) (Θ : GCl (t,x)) :
    F1 (Γ.cons .top) u Θ divergeE .bot :=
  .letobj (T := gLoopC) (I := []) (ks := .nil) (T₂ := .bot)
    (loopMems _ _ _ _ rfl _ _) (ctxStrip_refl _)
    (.appP (T₁ := .top) (T₂ := .bot) (p₂ := .var (.there .here))
      (.path (p := (Path.var .here).sel lLoop)
        (.fldE (.isub (.ofO .and1) (.muE (T := gLoopC) (.var rfl rfl)))))
      (.var hu rfl))

theorem diverge_img {t : Sig} (Γ : GCtx t) (u : Av (t,x)) (hu : u .here = false)
    (Θ : GCl (t,x)) : (divergeD Γ u hu Θ).img = ListIface.diverge := rfl

/-! ## The types of lists -/

abbrev cIsEmpty {t : Sig} (b : Path t) : GTy t :=
  .rcd (.trm lIsEmpty (.all .top (.sel (up b) LBool)))

abbrev cHead {t : Sig} (p : Path t) : GTy t := .rcd (.trm lHead (.all .top (.sel (up p) LA)))

/-- `l.List ∧ {A : ⊥..▷p.A}`. -/
abbrev gTailT {t : Sig} (l p : Path t) : GTy t :=
  .and (.sel l LList) (.rcd (.typ LA .bot (.later (.sel p LA))))

abbrev cTail {t : Sig} (l p : Path t) : GTy t :=
  .rcd (.trm lTail (.all .top (gTailT (up l) (up p))))

/-- The body of the list type at a path, nested to the left as `ListIface.ListAt` is. -/
abbrev gListAt {t : Sig} (b l : Path t) (L U : GTy t) (p : Path t) : GTy t :=
  .and (.and (.and (.rcd (.typ LA L U)) (cIsEmpty b)) (cHead p)) (cTail l p)

/-- The same members nested to the right and closed by `⊤`, as the object rule gives them. -/
abbrev gObjAt {t : Sig} (b l : Path t) (L U : GTy t) (p : Path t) : GTy t :=
  .and (.rcd (.typ LA L U)) (.and (cIsEmpty b) (.and (cHead p) (.and (cTail l p) .top)))

abbrev gListC {t : Sig} (b l : Path t) (L U : GTy t) : GTy (t,x) :=
  gListAt (up b) (up l) L.weaken U.weaken (.var .here)

abbrev gObjC {t : Sig} (b l : Path t) (L U : GTy t) : GTy (t,x) :=
  gObjAt (up b) (up l) L.weaken U.weaken (.var .here)

/-- The definition of `List`: `μ(r. {A : ⊥..⊤} ∧ …)`. -/
abbrev gBody {t : Sig} (b l : Path t) : GTy t := .mu (gListC b l .bot .top)

theorem gBody_erase {t : Sig} (b l : Path t) : (gBody b l).erase = ListIface.Body b l := rfl

/-! ## The empty list -/

section
variable {t : Sig}

/-- The Boolean module and the list module, under the self of the list module. -/
abbrev bq : Path ((t,x),x) := .var (.there .here)
abbrev lq : Path ((t,x),x) := .var .here

/-- The gDOT type of `nil`, under its self: `{A : ⊥..▷⊥} ∧ (…)`. -/
abbrev gNilC : GTy (((t,x),x),x) := gObjC bq lq .bot (.later .bot)

abbrev nilDms : GDms (((t,x),x),x) :=
  .cons LA (.tysyn .bot)
    (.cons lIsEmpty (.fn (path2tm ((Path.var (.there (.there (.there .here)))).sel lTrue)))
      (.cons lHead (.fn divergeE) (.cons lTail (.fn divergeE) .nil)))

/-- The Boolean module at its opened type, where it is readable. -/
def b_open {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (y : BVar s .var) (hy : u y = false)
    (hT : Γ.lookup y = .mu gBoolC) : OP Γ u Θ (.var y) (gBoolC.substPath (.var y)) 0 :=
  .muE (.var hy hT)

/-- `b.true : b.Boolean`. -/
def b_true {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (y : BVar s .var) (hy : u y = false)
    (hT : Γ.lookup y = .mu gBoolC) :
    OP Γ u Θ ((Path.var y).sel lTrue) (.sel (.var y) LBool) 0 :=
  .isub (.ofO (.stpSel (.isub (.ofO .and1) (b_open Γ u Θ y hy hT))))
    (.fldE (.isub (.ofO (.trans .and2 .and1)) (b_open Γ u Θ y hy hT)))

/-- `b.false : b.Boolean`. -/
def b_false {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (y : BVar s .var) (hy : u y = false)
    (hT : Γ.lookup y = .mu gBoolC) :
    OP Γ u Θ ((Path.var y).sel lFalse) (.sel (.var y) LBool) 0 :=
  .isub (.ofO (.stpSel (.isub (.ofO .and1) (b_open Γ u Θ y hy hT))))
    (.fldE (.isub (.ofO (.trans .and2 (.trans .and2 .and1))) (b_open Γ u Θ y hy hT)))

/-- **The definitions of `nil`**, in a context `…, b : μ(Bool), l :ˢ X, r :ˢ ▷(..)`, for any
declaration `X` of the list module: `A` plain. -/
def nilMems (n : Nat) (Γ : GCtx t) (X : GTy ((t,x),x)) (ud ub : Av (((t,x),x),x))
    (hb : ub (.there (.there .here)) = false) (ΘO ΘJ : GCl (((t,x),x),x)) :
    Mems n (((Γ.cons (.mu gBoolC)).consSelf X).consSelf (.later gNilC)) ud ub ΘO ΘJ nilDms
      gNilC [] .nil :=
  .plain (A := LA) (V := .bot) (L := .bot) (U := .later .bot) .bot .refl
    (.fn (a := lIsEmpty) (T₁ := .top)
      (T₂ := .sel (.var (.there (.there (.there .here)))) LBool) (ctxStrip_refl _)
      (.path (b_true _ _ _ (.there (.there (.there .here))) hb rfl))
      .refl
      (.fn (a := lHead) (T₁ := .top) (T₂ := .sel (.var (.there .here)) LA) (ctxStrip_refl _)
        (.sub .bot (divergeD _ _ rfl _))
        .refl
        (.fn (a := lTail) (T₁ := .top)
          (T₂ := gTailT (.var (.there (.there .here))) (.var (.there .here))) (ctxStrip_refl _)
          (.sub .bot (divergeD _ _ rfl _))
          .refl .nil rfl)
        rfl)
      rfl)
    rfl

theorem nil_prec (n : Nat) (Γ : GCtx t) (X : GTy ((t,x),x)) (ud ub : Av (((t,x),x),x))
    (hb : ub (.there (.there .here)) = false) (ΘO ΘJ : GCl (((t,x),x),x)) :
    (nilMems n Γ X ud ub hb ΘO ΘJ).prec = ListIface.ListC bq lq .bot .bot := rfl

theorem nil_defs (n : Nat) (Γ : GCtx t) (X : GTy ((t,x),x)) (ud ub : Av (((t,x),x),x))
    (hb : ub (.there (.there .here)) = false) (ΘO ΘJ : GCl (((t,x),x),x)) :
    toDefs (nilMems n Γ X ud ub hb ΘO ΘJ).defs = ListIface.nilDefs bq := rfl

end

/-! ## Variables by index -/

abbrev p0 {s : Sig} : Path (s,x) := .var .here
abbrev p1 {s : Sig} : Path ((s,x),x) := .var (.there .here)
abbrev p2 {s : Sig} : Path (((s,x),x),x) := .var (.there (.there .here))
abbrev p3 {s : Sig} : Path ((((s,x),x),x),x) := .var (.there (.there (.there .here)))
abbrev p4 {s : Sig} : Path (((((s,x),x),x),x),x) := .var (.there (.there (.there (.there .here))))
abbrev p5 {s : Sig} : Path ((((((s,x),x),x),x),x),x) :=
  .var (.there (.there (.there (.there (.there .here)))))
abbrev p6 {s : Sig} : Path (((((((s,x),x),x),x),x),x),x) :=
  .var (.there (.there (.there (.there (.there (.there .here))))))

/-! ## The type of `cons` and of the list module -/

/-- `l.List ∧ {A : ⊥..▷T}`: lists of `T`.  It erases to `ListIface.ListOf`. -/
abbrev gListOf {s : Sig} (l : Path s) (T : GTy s) : GTy s :=
  .and (.sel l LList) (.rcd (.typ LA .bot (.later T)))

abbrev gTParam {s : Sig} : GTy s := .rcd (.typ LT .bot .top)

/-- `cons` after its type argument, as `ListIface.Cons1T`. -/
abbrev gCons1 {s : Sig} (l u : Path s) : GTy s :=
  .all (.sel u LT)
    (.all (gListOf (up l) (.sel (up u) LT)) (gListOf (up (up l)) (.sel (up (up u)) LT)))

/-- `cons` after its type argument and its head, as `ListIface.Cons2T`. -/
abbrev gCons2 {s : Sig} (l u : Path s) : GTy s :=
  .all (gListOf l (.sel u LT)) (gListOf (up l) (.sel (up u) LT))

/-- The type of `cons`, as `ListIface.ConsPub`. -/
abbrev gConsT {s : Sig} (l : Path s) : GTy s := .all gTParam (gCons1 (up l) (.var .here))

section
variable {t : Sig}

/-- **The gDOT type of the list module**, under its self:
`{List : Body..▷Body} ∧ ({nil : μ(..)} ∧ ({cons : …} ∧ ⊤))`. -/
abbrev gModC : GTy ((t,x),x) :=
  .and (.rcd (.typ LList (gBody bq lq) (.later (gBody bq lq))))
    (.and (.rcd (.trm lNil (.mu gNilC))) (.and (.rcd (.trm lCons (gConsT lq))) .top))

/-! ## The cell -/

/-- The context of the body of `cons`: `…, b, l :ˢ X, u, hd, tl`. -/
abbrev Γ5 (Γ : GCtx t) (X : GTy ((t,x),x)) : GCtx (((((t,x),x),x),x),x) :=
  ((((Γ.cons (.mu gBoolC)).consSelf X).cons gTParam).cons (.sel p0 LT)).cons
    (gListOf p2 (.sel p1 LT))

/-- The gDOT type of the cell, under its self: `{A : u.T..▷u.T} ∧ (…)`. -/
abbrev gCellC : GTy ((((((t,x),x),x),x),x),x) :=
  gObjC p4 p3 (.sel p2 LT) (.later (.sel p2 LT))

abbrev cellDms : GDms ((((((t,x),x),x),x),x),x) :=
  .cons LA (.tysyn (.sel p3 LT))
    (.cons lIsEmpty (.fn (path2tm (p6.sel lFalse)))
      (.cons lHead (.fn (path2tm p3)) (.cons lTail (.fn (path2tm p2)) .nil)))

/-- The self of the cell at its type member, in the body of a function of the cell. -/
def cell_rA (Γ : GCtx t) (X : GTy ((t,x),x)) (u : Av (((((((t,x),x),x),x),x),x),x))
    (hr : u (.there .here) = false) (Θ : GCl (((((((t,x),x),x),x),x),x),x)) :
    OP (((Γ5 Γ X).consSelf gCellC).cons .top) u Θ p1
      (.rcd (.typ LA (.sel p4 LT) (.later (.sel p4 LT)))) 0 :=
  .isub (.ofO .and1) (.var hr rfl)

/-- **The definitions of the cell**: `A` plain.  In the bodies of `head` and `tail` the self is
read without its later, by the strong rule for functions. -/
def cellMems (n : Nat) (Γ : GCtx t) (X : GTy ((t,x),x))
    (ud ub : Av ((((((t,x),x),x),x),x),x))
    (hb : ub (.there (.there (.there (.there (.there .here))))) = false)
    (hhd : ub (.there (.there .here)) = false) (htl : ub (.there .here) = false)
    (hr : ub .here = false) (ΘO ΘJ : GCl ((((((t,x),x),x),x),x),x)) :
    Mems n ((Γ5 Γ X).consSelf (.later gCellC)) ud ub ΘO ΘJ cellDms gCellC [] .nil :=
  .plain (A := LA) (V := .sel p3 LT) (L := .sel p3 LT) (U := .later (.sel p3 LT)) .addLater
    .refl
    (.fn (a := lIsEmpty) (T₁ := .top) (T₂ := .sel p6 LBool) (ctxStrip_refl _)
      (.path (b_false _ _ _ _ hb rfl))
      .refl
      (.fn (a := lHead) (Γ' := (Γ5 Γ X).consSelf gCellC) (T₁ := .top) (T₂ := .sel p1 LA)
        (.consSelf (ctxStrip_refl _) .later)
        (.path (p := p3) (.isub (.ofO (.stpSel (cell_rA Γ X _ hr _))) (.var hhd rfl)))
        .refl
        (.fn (a := lTail) (Γ' := (Γ5 Γ X).consSelf gCellC) (T₁ := .top) (T₂ := gTailT p5 p1)
          (.consSelf (ctxStrip_refl _) .later)
          (.sub
            (.and .and1
              (.trans .and2
                (.typ .refl
                  (.laterIdx
                    (.stpSel (.later (.isub (.ofO .addLater) (cell_rA Γ X _ hr _))))))))
            (.path (p := p2) (.var htl rfl)))
          .refl .nil rfl)
        rfl)
      rfl)
    rfl

theorem cell_prec (n : Nat) (Γ : GCtx t) (X : GTy ((t,x),x))
    (ud ub : Av ((((((t,x),x),x),x),x),x))
    (hb : ub (.there (.there (.there (.there (.there .here))))) = false)
    (hhd : ub (.there (.there .here)) = false) (htl : ub (.there .here) = false)
    (hr : ub .here = false) (ΘO ΘJ : GCl ((((((t,x),x),x),x),x),x)) :
    (cellMems n Γ X ud ub hb hhd htl hr ΘO ΘJ).prec
      = ListIface.ListC p4 p3 (.sel p2 LT) (.sel p2 LT) := rfl

theorem cell_defs (n : Nat) (Γ : GCtx t) (X : GTy ((t,x),x))
    (ud ub : Av ((((((t,x),x),x),x),x),x))
    (hb : ub (.there (.there (.there (.there (.there .here))))) = false)
    (hhd : ub (.there (.there .here)) = false) (htl : ub (.there .here) = false)
    (hr : ub .here = false) (ΘO ΘJ : GCl ((((((t,x),x),x),x),x),x)) :
    toDefs (cellMems n Γ X ud ub hb hhd htl hr ΘO ΘJ).defs
      = ListIface.cellDefs p4 (.sel p2 LT) p1 p0 := rfl

end

/-! ## The cell at the result type of `cons`: two chains, and their conjunction -/

section
variable {t : Sig}

/-- The members of a list object, nested to the right, are the members of the list type, nested
to the left, with any bounds of `A` below `⊥..⊤`.  In class N: no variable is read. -/
def objToList {s : Sig} (Γ : GCtx s) (u a : Av s) (Θ : GCl s) (b l : Path s) (L U : GTy s)
    (p : Path s) : NS Γ u a Θ 0 (gObjAt b l L U p) (gListAt b l .bot .top p) :=
  .and
    (.and (.and (.trans .and1 (.typ .bot .top)) (.trans .and2 .and1))
      (.trans .and2 (.trans .and2 .and1)))
    (.trans .and2 (.trans .and2 (.trans .and2 .and1)))

/-- The list module at its type member, in the body of `cons`. -/
def cons_lList (Γ : GCtx t) (u : Av (((((t,x),x),x),x),x))
    (hl : u (.there (.there (.there .here))) = false) (Θ : GCl (((((t,x),x),x),x),x)) :
    OP (Γ5 Γ gModC) u Θ p3 (.rcd (.typ LList (gBody p4 p3) (.later (gBody p4 p3)))) 0 :=
  .isub (.ofO .and1) (.var hl rfl)

/-- **First chain**, in class O: `μ(cell) <: l.List`, by the rule for recursive types and the
lower bound of `List`. -/
def cellX (Γ : GCtx t) (u : Av (((((t,x),x),x),x),x))
    (hl : u (.there (.there (.there .here))) = false) (Θ : GCl (((((t,x),x),x),x),x)) :
    OSp (Γ5 Γ gModC) u Θ 0 (.mu gCellC) (.sel p3 LList) :=
  .ofO (.trans (.muMu (T₂ := gListC p4 p3 .bot .top) (objToList _ _ _ _ _ _ _ _ _))
    (.stpSel (cons_lList Γ u hl Θ)))

/-- **Second chain**, in class O⁺: `μ(cell) <: {A : ⊥..▷u.T}`, by the readable rule for
recursive types and the elimination of the recursive type. -/
def cellY (Γ : GCtx t) (X : GTy ((t,x),x)) (u : Av (((((t,x),x),x),x),x))
    (Θ : GCl (((((t,x),x),x),x),x)) :
    OSp (Γ5 Γ X) u Θ 0 (.mu gCellC) (.rcd (.typ LA .bot (.later (.sel p2 LT)))) :=
  .trans
    (.muMu (T₂ := (GTy.rcd (.typ LA .bot (.later (.sel p2 LT)))).weaken)
      (.trans .and1 (.typ .bot .refl)))
    .muStp

/-- **The first missing judgment**: the cell at the intersection of the two types, in class
O⁺, in the context of the body of `cons`. -/
abbrev MissingCell (Γ : GCtx t) (u : Av (((((t,x),x),x),x),x))
    (Θ : GCl (((((t,x),x),x),x),x)) : Type :=
  OSp (Γ5 Γ gModC) u Θ 0 (.mu gCellC) (gListOf p3 (.sel p2 LT))

/-! ## `cons` and the list module -/

/-- `λ(hd). λ(tl). ν(..)`, under `u`. -/
abbrev consE : GTm (((t,x),x),x) := .tv (.abs (.tv (.abs (.tv (.obj cellDms)))))

/-- The body of `cons`, from the missing judgment. -/
def consBody (Γ : GCtx t) (u : Av (((t,x),x),x))
    (hb : u (.there (.there .here)) = false) (Θ : GCl (((t,x),x),x))
    (h : MissingCell Γ u.lift.lift Θ.lift.lift) :
    F1 (((Γ.cons (.mu gBoolC)).consSelf gModC).cons gTParam) u Θ consE (gCons1 p1 p0) :=
  .lam (ctxStrip_refl _)
    (.lam (ctxStrip_refl _)
      (.obj (T := gCellC) (I := []) (ks := .nil)
        (cellMems _ Γ gModC _ _ hb rfl rfl rfl _ _) h))

abbrev modDms : GDms ((t,x),x) :=
  .cons LList (.tysyn (gBody bq lq))
    (.cons lNil (.ob nilDms) (.cons lCons (.fn consE) .nil))

/-- The sealing of the list module: no sealed member; the stored `nil` has none. -/
abbrev modKids : GTrees ((t,x),x) := GTrees.nil.cons lNil (.node [] .nil)

/-- **The definitions of the list module**, from the missing judgment: `List` plain, `nil`
stored at its recursive type, `cons` a function. -/
def modMems (n : Nat) (Γ : GCtx t) (ud ub : Av ((t,x),x)) (hb : ub (.there .here) = false)
    (ΘO ΘJ : GCl ((t,x),x)) (h : MissingCell Γ ub.lift.lift.lift ΘO.lift.lift.lift) :
    Mems n ((Γ.cons (.mu gBoolC)).consSelf (.later gModC)) ud ub ΘO ΘJ modDms gModC []
      modKids :=
  .plain (A := LList) (V := gBody bq lq) (L := gBody bq lq) (U := .later (gBody bq lq))
    .addLater .refl
    (.stored (b := lNil) (T' := gNilC) (T'' := .mu gNilC) (I' := []) (ks' := .nil)
      (nilMems n Γ (.later gModC) _ _ ((CovProof.keep_there _ ub _).trans hb) _ _)
      (.ofO .refl)
      (.fn (a := lCons) (Γ' := (Γ.cons (.mu gBoolC)).consSelf gModC) (T₁ := gTParam)
        (T₂ := gCons1 p1 p0) (.consSelf (ctxStrip_refl _) .later)
        (consBody Γ ub.lift hb ΘO.lift h)
        .refl .nil rfl)
      rfl)
    rfl

theorem mod_prec (n : Nat) (Γ : GCtx t) (ud ub : Av ((t,x),x)) (hb : ub (.there .here) = false)
    (ΘO ΘJ : GCl ((t,x),x)) (h : MissingCell Γ ub.lift.lift.lift ΘO.lift.lift.lift) :
    (modMems n Γ ud ub hb ΘO ΘJ h).prec = ListIface.ImplC p0 := rfl

theorem mod_defs (n : Nat) (Γ : GCtx t) (ud ub : Av ((t,x),x)) (hb : ub (.there .here) = false)
    (ΘO ΘJ : GCl ((t,x),x)) (h : MissingCell Γ ub.lift.lift.lift ΘO.lift.lift.lift) :
    toDefs (modMems n Γ ud ub hb ΘO ΘJ h).defs = ListIface.modDefs p0 := rfl

end

/-! ## The client -/

/-- The body of the type of the list module at a path `l`, with the Boolean module at `b`. -/
abbrev gModAt {s : Sig} (b l : Path s) : GTy s :=
  .and (.rcd (.typ LList (gBody b l) (.later (gBody b l))))
    (.and (.rcd (.trm lNil (.mu (gObjC b l .bot (.later .bot)))))
      (.and (.rcd (.trm lCons (gConsT l))) .top))

abbrev gElt {s : Sig} : GTy s := .all .top .top

/-- The result type of the derivation: `▷▷(⊤ → ⊤)`.  It erases to `ListIface.Elt`. -/
abbrev R0 {s : Sig} : GTy s := .later (.later gElt)

/-- The gDOT type of the type argument, under its self: `{T : Elt..▷Elt} ∧ ⊤`. -/
abbrev gTArgC {s : Sig} : GTy (s,x) := .and (.rcd (.typ LT gElt (.later gElt))) .top

abbrev targDms {s : Sig} : GDms (s,x) := .cons LT (.tysyn gElt) .nil

def targMems {s : Sig} (n : Nat) (Γ : GCtx s) (ud ub : Av (s,x)) (ΘO ΘJ : GCl (s,x)) :
    Mems n (Γ.consSelf (.later gTArgC)) ud ub ΘO ΘJ targDms gTArgC [] .nil :=
  .plain (A := LT) (V := gElt) (L := gElt) (U := .later gElt) .addLater .refl .nil rfl

section
variable {t : Sig}

abbrev G2 (Γ : GCtx t) : GCtx ((t,x),x) := (Γ.cons (.mu gBoolC)).cons (.mu gModC)
abbrev G3 (Γ : GCtx t) : GCtx (((t,x),x),x) := (G2 Γ).cons (.mu gTArgC)
abbrev G4 (Γ : GCtx t) : GCtx ((((t,x),x),x),x) := (G3 Γ).cons gElt
abbrev G5 (Γ : GCtx t) : GCtx (((((t,x),x),x),x),x) := (G4 Γ).cons (gCons1 p2 p1)
abbrev G6 (Γ : GCtx t) : GCtx ((((((t,x),x),x),x),x),x) := (G5 Γ).cons (gCons2 p3 p2)
abbrev G7 (Γ : GCtx t) : GCtx (((((((t,x),x),x),x),x),x),x) :=
  (G6 Γ).cons (gListOf p4 (.sel p3 LT))

/-- `xs.head e`, with one `skip`. -/
abbrev rest5E : GTm (((((((t,x),x),x),x),x),x),x) :=
  .app (.proj (.skip (.tv (.var .here))) lHead) (.tv (.var (.there (.there (.there .here)))))
abbrev rest4E : GTm ((((((t,x),x),x),x),x),x) :=
  .app (.tv (.abs rest5E)) (.app (.tv (.var .here)) (path2tm (p4.sel lNil)))
abbrev rest3E : GTm (((((t,x),x),x),x),x) :=
  .app (.tv (.abs rest4E)) (.app (.tv (.var .here)) (.tv (.var (.there .here))))
abbrev rest2E : GTm ((((t,x),x),x),x) :=
  .app (.tv (.abs rest3E)) (.app (path2tm (p2.sel lCons)) (.tv (.var (.there .here))))
abbrev rest1E : GTm (((t,x),x),x) := .app (.tv (.abs rest2E)) (.tv (.abs (.tv (.var .here))))
abbrev clientE : GTm ((t,x),x) := .app (.tv (.abs rest1E)) (.tv (.obj targDms))

/-- The type argument at its declared member, where it is readable. -/
def u_T {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (y : BVar s .var) (hy : u y = false)
    (hT : Γ.lookup y = .mu gTArgC) :
    OP Γ u Θ (.var y) (.rcd (.typ LT gElt (.later gElt))) 0 :=
  .isub (.ofO .and1) (.muE (T := gTArgC) (.var hy hT))

/-! ### `xs.head e` -/

section
variable (Γ : GCtx t) (u : Av (((((((t,x),x),x),x),x),x),x))
  (hl : u (.there (.there (.there (.there (.there .here))))) = false)
  (hu : u (.there (.there (.there (.there .here)))) = false)
  (he : u (.there (.there (.there .here))) = false) (hx : u .here = false)
  (Θ : GCl (((((((t,x),x),x),x),x),x),x))

/-- The list module at its type member. -/
def lists7 : OP (G7 Γ) u Θ p5 (.rcd (.typ LList (gBody p6 p5) (.later (gBody p6 p5)))) 0 :=
  .isub (.ofO .and1) (.muE (T := gModAt (up p6) p0) (.var hl rfl))

/-- `xs : ▷Body`, by the upper bound of `List`. -/
def xs_later : OP (G7 Γ) u Θ p0 (.later (gBody p6 p5)) 0 :=
  .isub (.ofO (.trans .and1 (.selStp (lists7 Γ u hl Θ)))) (.var hx rfl)

/-- `xs : ▷{head : ⊤ → xs.A}`: the later commutes with the recursive type and with the
intersections. -/
def xs_head : OP (G7 Γ) u Θ p0 (.later (cHead p0)) 0 :=
  .isub (.ofO (.trans (.eq .later_and) (.trans .and1 (.trans (.eq .later_and) .and2))))
    (.muE (T := .later (gListC p6 p5 .bot .top))
      (.isub (.ofO (.eq .later_mu)) (xs_later Γ u hl hx Θ)))

/-- **`xs.head e`, at `▷▷Elt`.** -/
def d5 : F1 (G7 Γ) u Θ rest5E R0 :=
  .sub
    (.trans (.selStp (.isub (.ofO .and2) (.var hx rfl)))
      (.laterIdx (.selStp (.later (.isub (.ofO .addLater) (u_T _ u Θ _ hu rfl))))))
    (.appP (T₁ := .top) (T₂ := .sel (up p0) LA) (p₂ := p3)
      (.proj (.skip (.path (p := p0) (xs_head Γ u hl hx Θ))))
      (.isub (.ofO .top) (.var he rfl)))

end

/-! ### `c2 lists.nil`, and the second missing judgment -/

section
variable (Γ : GCtx t) (u : Av ((((((t,x),x),x),x),x),x))
  (hl : u (.there (.there (.there (.there .here)))) = false)
  (hu : u (.there (.there (.there .here))) = false)
  (he : u (.there (.there .here)) = false) (hc : u .here = false)
  (Θ : GCl ((((((t,x),x),x),x),x),x))

/-- The list module at its opened type, at the last application. -/
def lists6 : OP (G6 Γ) u Θ p4 (gModAt p5 p4) 0 :=
  .muE (T := gModAt (up p5) p0) (.var hl rfl)

/-- `lists.nil : μ(nil)`, the declared type of the field. -/
def nil_path : OP (G6 Γ) u Θ (p4.sel lNil) (.mu (gObjC p5 p4 .bot (.later .bot))) 0 :=
  .fldE (.isub (.ofO (.trans .and2 .and1)) (lists6 Γ u hl Θ))

/-- **First chain** for `lists.nil`, in class O: `μ(nil) <: lists.List`. -/
def nilX : OSp (G6 Γ) u Θ 0 (.mu (gObjC p5 p4 .bot (.later .bot))) (.sel p4 LList) :=
  .ofO (.trans (.muMu (T₂ := gListC p5 p4 .bot .top) (objToList _ _ _ _ _ _ _ _ _))
    (.stpSel (.isub (.ofO .and1) (lists6 Γ u hl Θ))))

/-- **Second chain** for `lists.nil`, in class O⁺: `μ(nil) <: {A : ⊥..▷u.T}`. -/
def nilY : OSp (G6 Γ) u Θ 0 (.mu (gObjC p5 p4 .bot (.later .bot)))
    (.rcd (.typ LA .bot (.later (.sel p3 LT)))) :=
  .trans
    (.muMu (T₂ := (GTy.rcd (.typ LA .bot (.later (.sel p3 LT)))).weaken)
      (.trans .and1 (.typ .bot (.laterIdx .bot))))
    .muStp

/-- **The second missing judgment**: `μ(nil)` at the intersection of the two types, in class
O⁺, in the context of the application `c2 lists.nil`. -/
abbrev MissingNil : Type :=
  OSp (G6 Γ) u Θ 0 (.mu (gObjC p5 p4 .bot (.later .bot))) (gListOf p4 (.sel p3 LT))

/-- `let xs = c2 lists.nil in xs.head e`, from the missing judgment. -/
def d4 (h : MissingNil Γ u Θ) : F1 (G6 Γ) u Θ rest4E R0 :=
  .lett (T₁ := gListOf p4 (.sel p3 LT)) (T₂ := R0) (ctxStrip_refl _)
    (d5 Γ u.lift hl hu he rfl Θ.lift)
    (.appP (T₁ := gListOf p4 (.sel p3 LT)) (T₂ := gListOf (up p4) (.sel (up p3) LT))
      (p₂ := p4.sel lNil) (.path (p := p0) (.var hc rfl))
      (.isub h (nil_path Γ u hl Θ)))

end

/-! ### The other bindings -/

/-- `let c2 = c1 e in …`. -/
def d3 (Γ : GCtx t) (u : Av (((((t,x),x),x),x),x))
    (hl : u (.there (.there (.there .here))) = false) (hu : u (.there (.there .here)) = false)
    (he : u (.there .here) = false) (hc : u .here = false) (Θ : GCl (((((t,x),x),x),x),x))
    (h : MissingNil Γ u.lift Θ.lift) : F1 (G5 Γ) u Θ rest3E R0 :=
  .lett (T₁ := gCons2 p3 p2) (T₂ := R0) (ctxStrip_refl _)
    (d4 Γ u.lift hl hu he rfl Θ.lift h)
    (.appP (T₁ := .sel p2 LT) (T₂ := (gCons2 p3 p2).weaken) (p₂ := p1)
      (.path (p := p0) (.var hc rfl))
      (.isub (.ofO (.stpSel (u_T _ u Θ _ hu rfl))) (.var he rfl)))

/-- `let c1 = lists.cons u in …`. -/
def d2 (Γ : GCtx t) (u : Av ((((t,x),x),x),x)) (hl : u (.there (.there .here)) = false)
    (hu : u (.there .here) = false) (he : u .here = false) (Θ : GCl ((((t,x),x),x),x))
    (h : MissingNil Γ u.lift.lift Θ.lift.lift) : F1 (G4 Γ) u Θ rest2E R0 :=
  .lett (T₁ := gCons1 p2 p1) (T₂ := R0) (ctxStrip_refl _)
    (d3 Γ u.lift hl hu he rfl Θ.lift h)
    (.appP (T₁ := gTParam) (T₂ := gCons1 (up p2) p0) (p₂ := p1)
      (.path (p := p2.sel lCons)
        (.fldE (.isub (.ofO (.trans .and2 (.trans .and2 .and1)))
          (.muE (T := gModAt (up p3) p0) (.var hl rfl)))))
      (.isub (.ofO (.typ .bot .top)) (u_T _ u Θ _ hu rfl)))

/-- `let e = λ(x : ⊤). x in …`. -/
def d1 (Γ : GCtx t) (u : Av (((t,x),x),x)) (hl : u (.there .here) = false)
    (hu : u .here = false) (Θ : GCl (((t,x),x),x))
    (h : MissingNil Γ u.lift.lift.lift Θ.lift.lift.lift) : F1 (G3 Γ) u Θ rest1E R0 :=
  .lett (T₁ := gElt) (T₂ := R0) (ctxStrip_refl _)
    (d2 Γ u.lift hl hu rfl Θ.lift h)
    (.lam (T₁ := .top) (T₂ := .top) (ctxStrip_refl _) (.path (p := p0) (.var rfl rfl)))

/-- **The client**, from the second missing judgment. -/
def d0 (Γ : GCtx t) (u : Av ((t,x),x)) (hl : u .here = false) (Θ : GCl ((t,x),x))
    (h : MissingNil Γ u.lift.lift.lift.lift
      (Θ.cons (GTree.anch (.node [] .nil))).lift.lift.lift) :
    F1 (G2 Γ) u Θ clientE R0 :=
  .letobj (T := gTArgC) (I := []) (ks := .nil) (T₂ := R0) (targMems _ _ _ _ _ _)
    (ctxStrip_refl _) (d1 Γ u.lift hl rfl _ h)

end

/-! ## The closed program -/

/-- The gDOT term: `(λ b. (λ lists. client) (ν list module)) (ν Boolean module)`. -/
abbrev progE : GTm [] :=
  .app (.tv (.abs (.app (.tv (.abs clientE)) (.tv (.obj modDms))))) (.tv (.obj boolDms))

/-- The anchors under the Boolean module: none. -/
abbrev Θb : GCl (([] : Sig),x) := GCl.empty.cons (GTree.anch (.node [] .nil))

/-- The anchors under the list module: none. -/
abbrev Θl : GCl ((([] : Sig),x),x) := Θb.cons (GTree.anch (.node [] modKids))

/-- **The first missing judgment, in the closed program**: in the body of `cons`, under `b`,
the self of the list module, `u`, `hd`, `tl`. -/
abbrev CellHyp : Type :=
  MissingCell GCtx.nil Av.none.lift.lift.lift.lift.lift Θl.lift.lift.lift

/-- **The second missing judgment, in the closed program**: at the application `c2 lists.nil`,
under `b`, `lists`, `u`, `e`, `c1`, `c2`. -/
abbrev NilHyp : Type :=
  MissingNil GCtx.nil Av.none.lift.lift.lift.lift.lift.lift
    (Θl.cons (GTree.anch (.node [] .nil))).lift.lift.lift

/-- **The marked derivation of the list client, from the two missing judgments.**  Every type
member is plain: the sealings are empty. -/
def D_list (hc : CellHyp) (hn : NilHyp) : F1top .nil progE R0 :=
  .letobj (T := gBoolC) (I := []) (ks := .nil) (T₂ := R0) (boolMems _ .nil _ _ _ _) .nil
    (.letobj (T := gModC) (I := []) (ks := modKids) (T₂ := R0)
      (modMems _ .nil _ _ rfl _ _ hc) (ctxStrip_refl _) (d0 .nil _ rfl _ hn))

/-- **Its image is the accepted list client**, whatever the two derivations of the missing
judgments are. -/
theorem D_list_img (hc : CellHyp) (hn : NilHyp) : (D_list hc hn).img = ListIface.prog := rfl

/-- Its type erases to the accepted result type. -/
theorem R0_erase : (R0 : GTy []).erase = ListIface.Elt := rfl

/-- **Conditional membership of the list client**: an inhabitant of the frozen contract from
the two missing judgments of class O⁺.  This is not a membership result: no inhabitant of
`CellHyp` or of `NilHyp` is given. -/
def listWitness (hc : CellHyp) (hn : NilHyp) : GDOT69.ListMembership :=
  ⟨progE, R0, D_list hc hn, D_list_img hc hn, R0_erase⟩

/-! ## Each missing judgment is the conjunction of two derivable ones -/

/-- The cell at `l.List`, in the context and at the parameters of `CellHyp`: class O. -/
def cellHypX :
    OSp (Γ5 GCtx.nil gModC) Av.none.lift.lift.lift.lift.lift Θl.lift.lift.lift 0 (.mu gCellC)
      (.sel p3 LList) :=
  cellX _ _ rfl _

/-- The cell at `{A : ⊥..▷u.T}`, in the context and at the parameters of `CellHyp`: class
O⁺. -/
def cellHypY :
    OSp (Γ5 GCtx.nil gModC) Av.none.lift.lift.lift.lift.lift Θl.lift.lift.lift 0 (.mu gCellC)
      (.rcd (.typ LA .bot (.later (.sel p2 LT)))) :=
  cellY _ _ _ _

/-- `μ(nil)` at `lists.List`, in the context and at the parameters of `NilHyp`: class O. -/
def nilHypX :
    OSp (G6 GCtx.nil) Av.none.lift.lift.lift.lift.lift.lift
      (Θl.cons (GTree.anch (.node [] .nil))).lift.lift.lift 0
      (.mu (gObjC p5 p4 .bot (.later .bot))) (.sel p4 LList) :=
  nilX _ _ rfl _

/-- `μ(nil)` at `{A : ⊥..▷u.T}`, in the context and at the parameters of `NilHyp`: class O⁺. -/
def nilHypY :
    OSp (G6 GCtx.nil) Av.none.lift.lift.lift.lift.lift.lift
      (Θl.cons (GTree.anch (.node [] .nil))).lift.lift.lift 0
      (.mu (gObjC p5 p4 .bot (.later .bot))) (.rcd (.typ LA .bot (.later (.sel p3 LT)))) :=
  nilY _ _ _

/-- The type of `CellHyp` is the intersection of the types of `cellHypX` and `cellHypY`; the
type of `NilHyp` that of `nilHypX` and `nilHypY`. -/
theorem hyp_types :
    (CellHyp = OSp (Γ5 GCtx.nil gModC) Av.none.lift.lift.lift.lift.lift Θl.lift.lift.lift 0
      (.mu gCellC) (.and (.sel p3 LList) (.rcd (.typ LA .bot (.later (.sel p2 LT)))))) ∧
    (NilHyp = OSp (G6 GCtx.nil) Av.none.lift.lift.lift.lift.lift.lift
      (Θl.cons (GTree.anch (.node [] .nil))).lift.lift.lift 0
      (.mu (gObjC p5 p4 .bot (.later .bot)))
      (.and (.sel p4 LList) (.rcd (.typ LA .bot (.later (.sel p3 LT)))))) :=
  ⟨rfl, rfl⟩

/-! ## The two missing judgments in the transcribed subtyping, without marks -/

/-- **The first missing judgment holds in the transcribed gDOT subtyping `GSub`**: the
artifact's rule `iStp_And` over the forgetting of the two chains.  The marks exclude it, not
the transcribed rules. -/
def cellHyp_gsub : GSub (Γ5 GCtx.nil gModC) 0 (.mu gCellC) (gListOf p3 (.sel p2 LT)) :=
  .iStp_And cellHypX.forget cellHypY.forget

/-- **The second missing judgment holds in the transcribed gDOT subtyping `GSub`.** -/
def nilHyp_gsub :
    GSub (G6 GCtx.nil) 0 (.mu (gObjC p5 p4 .bot (.later .bot))) (gListOf p4 (.sel p3 LT)) :=
  .iStp_And nilHypX.forget nilHypY.forget

/-! ## The list client in the transcribed judgment, without marks

`listWitness` has two hypotheses that have no derivation, so as a statement it says little.
What it stands for is stated here without hypotheses: **the gDOT term `progE` is typed by the
transcribed gDOT rules** (`GTyp`), at the type `R0`.  The derivation is the forgetting of the
pieces above, with the two missing judgments replaced by `cellHyp_gsub` and `nilHyp_gsub`.  It
has no marks, so it has no image and is not a membership result. -/

section
variable {t : Sig}

/-- The body of `cons`, from the judgment for the cell in the transcribed subtyping. -/
def consBodyG (Γ : GCtx t)
    (h : GSub (Γ5 Γ gModC) 0 (.mu gCellC) (gListOf p3 (.sel p2 LT))) :
    GTyp (((Γ.cons (.mu gBoolC)).consSelf gModC).cons gTParam) consE (gCons1 p1 p0) :=
  .iT_All_I_Strong (ctxStrip_refl _)
    (.iT_All_I_Strong (ctxStrip_refl _)
      (.iT_ISub h
        (.iT_Obj_I
          (cellMems 0 Γ gModC Av.none Av.none rfl rfl rfl rfl GCl.empty GCl.empty).forget)))

/-- The definitions of the list module. -/
def modG (Γ : GCtx t) (h : GSub (Γ5 Γ gModC) 0 (.mu gCellC) (gListOf p3 (.sel p2 LT))) :
    GDmsTy ((Γ.cons (.mu gBoolC)).consSelf (.later gModC)) modDms gModC :=
  .iD_Cons (.iD_Typ_Abs .iStp_Add_Later .iStp_Refl)
    (.iD_Cons
      (.iD_Val_ob
        (.iT_Obj_I
          (nilMems 0 Γ (.later gModC) Av.none Av.none rfl GCl.empty GCl.empty).forget))
      (.iD_Cons
        (.iD_Val_fn
          (.iT_All_I_Strong (Γ' := (Γ.cons (.mu gBoolC)).consSelf gModC)
            (.consSelf (ctxStrip_refl _) .later) (consBodyG Γ h)))
        .iD_Nil rfl)
      rfl)
    rfl

variable (Γ : GCtx t)
  (h : GSub (G6 Γ) 0 (.mu (gObjC p5 p4 .bot (.later .bot))) (gListOf p4 (.sel p3 LT)))

/-- `let xs = c2 lists.nil in xs.head e`, from the judgment for `lists.nil` in the transcribed
subtyping. -/
def d4G : GTyp (G6 Γ) rest4E R0 :=
  .iT_All_E (T₁ := gListOf p4 (.sel p3 LT)) (T₂ := R0)
    (.iT_All_I_Strong (ctxStrip_refl _) (d5 Γ Av.none rfl rfl rfl rfl GCl.empty).forget)
    (.iT_All_E_p (T₁ := gListOf p4 (.sel p3 LT)) (T₂ := gListOf (up p4) (.sel (up p3) LT))
      (p₂ := p4.sel lNil) (.iT_Path (p := p0) (.iP_Var rfl))
      (.iP_ISub h (nil_path Γ Av.none rfl GCl.empty).forget))

def d3G : GTyp (G5 Γ) rest3E R0 :=
  .iT_All_E (T₁ := gCons2 p3 p2) (T₂ := R0)
    (.iT_All_I_Strong (ctxStrip_refl _) (d4G Γ h))
    (F1.appP (u := Av.none) (Θ := GCl.empty) (T₁ := .sel p2 LT) (T₂ := (gCons2 p3 p2).weaken)
      (p₂ := p1) (.path (p := p0) (.var rfl rfl))
      (.isub (.ofO (.stpSel (u_T (G5 Γ) Av.none GCl.empty _ rfl rfl))) (.var rfl rfl))).forget

def d2G : GTyp (G4 Γ) rest2E R0 :=
  .iT_All_E (T₁ := gCons1 p2 p1) (T₂ := R0)
    (.iT_All_I_Strong (ctxStrip_refl _) (d3G Γ h))
    (F1.appP (u := Av.none) (Θ := GCl.empty) (T₁ := gTParam) (T₂ := gCons1 (up p2) p0)
      (p₂ := p1)
      (.path (p := p2.sel lCons)
        (.fldE (.isub (.ofO (.trans .and2 (.trans .and2 .and1)))
          (.muE (T := gModAt (up p3) p0) (.var rfl rfl)))))
      (.isub (.ofO (.typ .bot .top)) (u_T (G4 Γ) Av.none GCl.empty _ rfl rfl))).forget

def d1G : GTyp (G3 Γ) rest1E R0 :=
  .iT_All_E (T₁ := gElt) (T₂ := R0)
    (.iT_All_I_Strong (ctxStrip_refl _) (d2G Γ h))
    (.iT_All_I_Strong (T₁ := .top) (T₂ := .top) (ctxStrip_refl _)
      (.iT_Path (p := p0) (.iP_Var rfl)))

def d0G : GTyp (G2 Γ) clientE R0 :=
  .iT_All_E (T₁ := .mu gTArgC) (T₂ := R0)
    (.iT_All_I_Strong (ctxStrip_refl _) (d1G Γ h))
    (.iT_Obj_I (targMems 0 _ Av.none Av.none GCl.empty GCl.empty).forget)

end

/-- **The gDOT term of the list client is typed by the transcribed gDOT rules**, without
marks, at `▷▷(⊤ → ⊤)`.  No hypothesis. -/
def D_list_gtyp : GTyp GCtx.nil progE R0 :=
  .iT_All_E (T₁ := .mu gBoolC) (T₂ := R0)
    (.iT_All_I_Strong .nil
      (.iT_All_E (T₁ := .mu gModC) (T₂ := R0)
        (.iT_All_I_Strong (ctxStrip_refl _) (d0G .nil nilHyp_gsub))
        (.iT_Obj_I (modG .nil cellHyp_gsub))))
    (.iT_Obj_I (boolMems 0 .nil Av.none Av.none GCl.empty GCl.empty).forget)

end Bench.LW

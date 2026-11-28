import SealSource.Rules

/-!
# The covariant list module of gDOT: terms and types, with no later (GDOT-25, new)

The example of Figure 10 and section 6.1 of the gDOT paper, and of
`theories/Dot/examples/syn/list.v` of its artifact, written in the pinned pDOT source syntax.
This file has definitions only: the fixed terms, their annotations and the types.  The rules, the
elaboration and the machine are the accepted ones, unchanged.

**Types.**  They are abbreviations, not syntax.  `b` is a path to the Boolean module and `l` a
path to the list module.

```text
IFT           = ∀(x : {A : ⊥..⊤}) ∀(t : x.A) ∀(f : x.A) x.A
BoolT         = μ(b. {Boolean : ⊥..IFT} ∧ {true : b.Boolean} ∧ {false : b.Boolean})

ListAt b l L U p = {A : L..U} ∧ {isEmpty : ⊤ → b.Boolean} ∧ {head : ⊤ → p.A}
                     ∧ {tail : ⊤ → (l.List ∧ {A : ⊥..p.A})}
ListG b l L U = μ(r. ListAt b l L U r)
Body b l      = ListG b l ⊥ ⊤
ListOf l T    = l.List ∧ {A : ⊥..T}
ConsPub l     = ∀(u : {T : ⊥..⊤}) ∀(hd : u.T) ∀(tl : ListOf l u.T) ListOf l u.T
ModAt b l     = {List : ⊥..Body b l} ∧ {nil : ListOf l ⊥} ∧ {cons : ConsPub l}
Module b      = μ(l. ModAt b l)
```

`Module b` is the interface.  It has no later: `nil` is at `l.List ∧ {A : ⊥..⊥}`, and the Boolean
constants are at `b.Boolean`.  `⊤ → T` is `∀(x : ⊤) T`.  Intersections are nested to the left, as
the typing of a list of definitions gives them.

**Terms.**  Every literal has its precise type as annotation, and every function its parameter
type.

```text
boolVal   = ν(b : {Boolean : IFT..IFT} ∧ {true : IFT} ∧ {false : IFT})
              { Boolean = IFT; true = λx. λt. λf. t; false = λx. λt. λf. f }
loopVal   = ν(d : {loop : ⊤ → ⊥}) { loop = λ(w : ⊤). d.loop w }
diverge   = let d = loopVal in d.loop x                      under a variable x, its argument
nilVal    = ν(r : ListAt b l ⊥ ⊥ r) { A = ⊥; isEmpty = λ(x : ⊤). b.true;
                                       head = λ(x : ⊤). diverge; tail = λ(x : ⊤). diverge }
cellVal   = ν(r : ListAt b l E E r) { A = E; isEmpty = λ(x : ⊤). b.false;
                                       head = λ(x : ⊤). hd; tail = λ(x : ⊤). tl }
consVal   = λ(u : {T : ⊥..⊤}). λ(hd : u.T). λ(tl : ListOf l u.T). cellVal at E = u.T
listVal   = ν(l : {List : Body b l..Body b l} ∧ {nil : ListG b l ⊥ ⊥} ∧ {cons : ConsPub l})
              { List = Body b l; nil = nilVal; cons = consVal }
```

* `nil` is a literal, **stored directly** as the definition of the field (`nil_stored`).
* `cons` returns the literal directly: the body of its innermost function is the value
  `cellVal`, with no `let` (`cons_returns_literal`).
* `List` is defined as `Body b l`, and the advertised interface has it at `⊥..Body b l`.

The annotations were fixed before any typing was attempted.  The precise type of the module
declares `cons` at `ConsPub l`, the type of the interface: the returned literal is typed at
`ListOf l u.T` directly (`ListIface/Module.lean`).  It declares `nil` at the recursive type of
its literal, as the rule for a stored literal requires.
-/

namespace ListIface

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)

/-! ## Labels -/

/-- `A`, the element type of a list, and the parameter of `IFT`. -/
abbrev LA : Label := .typ 0
/-- `List`. -/
abbrev LList : Label := .typ 1
/-- `Boolean`. -/
abbrev LBool : Label := .typ 2
/-- `T`, the type parameter of `cons`. -/
abbrev LT : Label := .typ 3
abbrev lIsEmpty : Label := .trm 0
abbrev lHead : Label := .trm 1
abbrev lTail : Label := .trm 2
abbrev lNil : Label := .trm 3
abbrev lCons : Label := .trm 4
abbrev lTrue : Label := .trm 5
abbrev lFalse : Label := .trm 6
abbrev lLoop : Label := .trm 7

/-- A path under one more binder. -/
abbrev up {t : Sig} (p : Path t) : Path (t,x) := p.rename Rename.succ

/-! ## Booleans -/

/-- `IFT = ∀(x : {A : ⊥..⊤}) ∀(t : x.A) ∀(f : x.A) x.A`. -/
abbrev IFT {t : Sig} : Ty t :=
  .all (.rcd (.typ LA .bot .top))
    (.all (.sel (.var .here) LA)
      (.all (.sel (.var (.there .here)) LA) (.sel (.var (.there (.there .here))) LA)))

/-- `λ(x : {A : ⊥..⊤}). λ(t : x.A). λ(f : x.A). t`. -/
abbrev iftTrue {t : Sig} : Val t :=
  .lam (.rcd (.typ LA .bot .top))
    (.val (.lam (.sel (.var .here) LA)
      (.val (.lam (.sel (.var (.there .here)) LA) (.path (.var (.there .here)))))))

/-- `λ(x : {A : ⊥..⊤}). λ(t : x.A). λ(f : x.A). f`. -/
abbrev iftFalse {t : Sig} : Val t :=
  .lam (.rcd (.typ LA .bot .top))
    (.val (.lam (.sel (.var .here) LA)
      (.val (.lam (.sel (.var (.there .here)) LA) (.path (.var .here))))))

/-- The precise type of the Boolean module, under its self. -/
abbrev BoolImplC {t : Sig} : Ty (t,x) :=
  .and (.and (.rcd (.typ LBool IFT IFT)) (.rcd (.trm lTrue IFT))) (.rcd (.trm lFalse IFT))

abbrev boolDefs {t : Sig} : Defs (t,x) :=
  .cons (.cons (.cons .nil (.typ LBool IFT)) (.trm lTrue (.defv iftTrue)))
    (.trm lFalse (.defv iftFalse))

/-- **The Boolean module.** -/
abbrev boolVal {t : Sig} : Val t := .new BoolImplC boolDefs

/-- `{Boolean : ⊥..IFT} ∧ {true : b.Boolean} ∧ {false : b.Boolean}`, under the self. -/
abbrev BoolC {t : Sig} : Ty (t,x) :=
  .and (.and (.rcd (.typ LBool .bot IFT)) (.rcd (.trm lTrue (.sel (.var .here) LBool))))
    (.rcd (.trm lFalse (.sel (.var .here) LBool)))

/-- **The interface of the Boolean module**, with no later. -/
abbrev BoolT {t : Sig} : Ty t := .mu BoolC

/-! ## Divergence -/

/-- `{loop : ⊤ → ⊥}`, under the self. -/
abbrev LoopC {t : Sig} : Ty (t,x) := .rcd (.trm lLoop (.all .top .bot))

/-- `ν(d : {loop : ⊤ → ⊥}) { loop = λ(w : ⊤). d.loop w }`. -/
abbrev loopVal {t : Sig} : Val t :=
  .new LoopC
    (.cons .nil
      (.trm lLoop (.defv (.lam .top (.app ((Path.var (.there .here)).sel lLoop) (.var .here))))))

/-- **Divergence**, under a variable `x`: `let d = loopVal in d.loop x`. -/
abbrev diverge {t : Sig} : Tm (t,x) :=
  .lett (.val loopVal) (.app ((Path.var .here).sel lLoop) (.var (.there .here)))

/-! ## The types of lists -/

/-- The body of the list type at a path `p`, with the bounds `L..U` of the element type. -/
abbrev ListAt {t : Sig} (b l : Path t) (L U : Ty t) (p : Path t) : Ty t :=
  .and
    (.and
      (.and (.rcd (.typ LA L U)) (.rcd (.trm lIsEmpty (.all .top (.sel (up b) LBool)))))
      (.rcd (.trm lHead (.all .top (.sel (up p) LA)))))
    (.rcd (.trm lTail (.all .top
      (.and (.sel (up l) LList) (.rcd (.typ LA .bot (.sel (up p) LA)))))))

/-- The same under the self `r` of the recursive type. -/
abbrev ListC {t : Sig} (b l : Path t) (L U : Ty t) : Ty (t,x) :=
  ListAt (up b) (up l) L.weaken U.weaken (.var .here)

/-- `μ(r. {A : L..U} ∧ {isEmpty : …} ∧ {head : …} ∧ {tail : …})`. -/
abbrev ListG {t : Sig} (b l : Path t) (L U : Ty t) : Ty t := .mu (ListC b l L U)

/-- **`Body b l`**: the definition of `List`. -/
abbrev Body {t : Sig} (b l : Path t) : Ty t := ListG b l .bot .top

/-- **`ListOf l T = l.List ∧ {A : ⊥..T}`**: lists of `T`. -/
abbrev ListOf {t : Sig} (l : Path t) (T : Ty t) : Ty t :=
  .and (.sel l LList) (.rcd (.typ LA .bot T))

/-- `{T : ⊥..⊤}`: the type of a type argument. -/
abbrev TParam {t : Sig} : Ty t := .rcd (.typ LT .bot .top)

/-- `∀(hd : u.T) ∀(tl : ListOf l u.T) ListOf l u.T`: `cons` after its type argument. -/
abbrev Cons1T {t : Sig} (l u : Path t) : Ty t :=
  .all (.sel u LT)
    (.all (ListOf (up l) (.sel (up u) LT)) (ListOf (up (up l)) (.sel (up (up u)) LT)))

/-- `∀(tl : ListOf l u.T) ListOf l u.T`: `cons` after its type argument and its head. -/
abbrev Cons2T {t : Sig} (l u : Path t) : Ty t :=
  .all (ListOf l (.sel u LT)) (ListOf (up l) (.sel (up u) LT))

/-- **The type of `cons`**: `∀(u : {T : ⊥..⊤}) ∀(hd : u.T) ∀(tl : ListOf l u.T) ListOf l u.T`. -/
abbrev ConsPub {t : Sig} (l : Path t) : Ty t := .all TParam (Cons1T (up l) (.var .here))

/-- The body of the interface at a path `l`. -/
abbrev ModAt {t : Sig} (b l : Path t) : Ty t :=
  .and (.and (.rcd (.typ LList .bot (Body b l))) (.rcd (.trm lNil (ListOf l .bot))))
    (.rcd (.trm lCons (ConsPub l)))

/-- The same under the self `l`. -/
abbrev ModC {t : Sig} (b : Path t) : Ty (t,x) := ModAt (up b) (.var .here)

/-- **The interface of the list module.** -/
abbrev Module {t : Sig} (b : Path t) : Ty t := .mu (ModC b)

/-- The body of the precise type of the implementation at a path `l`. -/
abbrev ImplAt {t : Sig} (b l : Path t) : Ty t :=
  .and (.and (.rcd (.typ LList (Body b l) (Body b l))) (.rcd (.trm lNil (ListG b l .bot .bot))))
    (.rcd (.trm lCons (ConsPub l)))

/-- The same under the self `l`: the annotation of the module literal. -/
abbrev ImplC {t : Sig} (b : Path t) : Ty (t,x) := ImplAt (up b) (.var .here)

/-! ## The implementation -/

/-- The definitions of `nil`, under its self. -/
abbrev nilDefs {t : Sig} (b : Path t) : Defs (t,x) :=
  .cons
    (.cons
      (.cons (.cons .nil (.typ LA .bot))
        (.trm lIsEmpty (.defv (.lam .top (.path ((up (up b)).sel lTrue))))))
      (.trm lHead (.defv (.lam .top diverge))))
    (.trm lTail (.defv (.lam .top diverge)))

/-- **`nil`**: the empty list. -/
abbrev nilVal {t : Sig} (b l : Path t) : Val t := .new (ListC b l .bot .bot) (nilDefs b)

/-- The definitions of a cell, under its self. -/
abbrev cellDefs {t : Sig} (b : Path t) (E : Ty t) (hd tl : Path t) : Defs (t,x) :=
  .cons
    (.cons
      (.cons (.cons .nil (.typ LA E.weaken))
        (.trm lIsEmpty (.defv (.lam .top (.path ((up (up b)).sel lFalse))))))
      (.trm lHead (.defv (.lam .top (.path (up (up hd)))))))
    (.trm lTail (.defv (.lam .top (.path (up (up tl))))))

/-- **A cell**: the object that `cons` returns, with the element type `E`. -/
abbrev cellVal {t : Sig} (b l : Path t) (E : Ty t) (hd tl : Path t) : Val t :=
  .new (ListC b l E E) (cellDefs b E hd tl)

/-- `cons` after its type argument and its head: `λ(tl : ListOf l u.T). cell`. -/
abbrev cons2 {t : Sig} (b l u hd : Path t) : Val t :=
  .lam (ListOf l (.sel u LT))
    (.val (cellVal (up b) (up l) (.sel (up u) LT) (up hd) (.var .here)))

/-- `cons` after its type argument: `λ(hd : u.T). λ(tl : ListOf l u.T). cell`. -/
abbrev cons1 {t : Sig} (b l u : Path t) : Val t :=
  .lam (.sel u LT) (.val (cons2 (up b) (up l) (up u) (.var .here)))

/-- **`cons`**: `λ(u : {T : ⊥..⊤}). λ(hd : u.T). λ(tl : ListOf l u.T). cell`. -/
abbrev consVal {t : Sig} (b l : Path t) : Val t :=
  .lam TParam (.val (cons1 (up b) (up l) (.var .here)))

/-- The definitions of the module, under its self. -/
abbrev modDefs {t : Sig} (b : Path t) : Defs (t,x) :=
  .cons
    (.cons (.cons .nil (.typ LList (Body (up b) (.var .here))))
      (.trm lNil (.defv (nilVal (up b) (.var .here)))))
    (.trm lCons (.defv (consVal (up b) (.var .here))))

/-- **The list module.** -/
abbrev listVal {t : Sig} (b : Path t) : Val t := .new (ImplC b) (modDefs b)

/-! ## The exact terms -/

/-- **`nil` is stored directly**: the definition of the field `nil` is the literal. -/
theorem nil_stored {t : Sig} (b : Path t) :
    (modDefs b).get lNil =
      some (.trm lNil (.defv (.new (ListC (up b) (.var .here) .bot .bot) (nilDefs (up b))))) :=
  rfl

/-- The definition of `List` is `Body b l`. -/
theorem list_def {t : Sig} (b : Path t) :
    (modDefs b).get LList = some (.typ LList (Body (up b) (.var .here))) := rfl

/-- **`cons` returns the literal directly**: under `u`, `hd`, `tl` the body of the innermost
function is a value, the cell with `A = u.T`, `head = λ(x : ⊤). hd`, `tail = λ(x : ⊤). tl`. -/
theorem cons_returns_literal {t : Sig} (b l : Path t) :
    consVal b l =
      .lam TParam
        (.val (.lam (.sel (.var .here) LT)
          (.val (.lam (ListOf (up (up l)) (.sel (.var (.there .here)) LT))
            (.val (.new
              (ListC (up (up (up b))) (up (up (up l))) (.sel (.var (.there (.there .here))) LT)
                (.sel (.var (.there (.there .here))) LT))
              (cellDefs (up (up (up b))) (.sel (.var (.there (.there .here))) LT)
                (.var (.there .here)) (.var .here)))))))) := rfl

/-- The definitions of `nil`, with a variable for the Boolean module: `A = ⊥`, the empty-list
Boolean, and two divergent methods. -/
theorem nil_explicit {t : Sig} (y : BVar t .var) :
    nilDefs (.var y) =
      .cons
        (.cons
          (.cons (.cons .nil (.typ LA .bot))
            (.trm lIsEmpty
              (.defv (.lam .top (.path ((Path.var (.there (.there y))).sel lTrue))))))
          (.trm lHead (.defv (.lam .top
            (.lett (.val loopVal)
              (.app ((Path.var .here).sel lLoop) (.var (.there .here))))))))
        (.trm lTail (.defv (.lam .top
          (.lett (.val loopVal)
            (.app ((Path.var .here).sel lLoop) (.var (.there .here))))))) := rfl

/-- The definitions of a cell, with variables: `A = E`, the nonempty Boolean, the supplied head
and the supplied tail. -/
theorem cell_explicit {t : Sig} (y : BVar t .var) (E : Ty t) (hd tl : BVar t .var) :
    cellDefs (.var y) E (.var hd) (.var tl) =
      .cons
        (.cons
          (.cons (.cons .nil (.typ LA E.weaken))
            (.trm lIsEmpty
              (.defv (.lam .top (.path ((Path.var (.there (.there y))).sel lFalse))))))
          (.trm lHead (.defv (.lam .top (.path (.var (.there (.there hd))))))))
        (.trm lTail (.defv (.lam .top (.path (.var (.there (.there tl))))))) := rfl

/-- The interface, with a variable for the Boolean module, written out under its self: `List`
between `⊥` and `Body`, `nil` at `l.List ∧ {A : ⊥..⊥}`, `cons` at its polymorphic type. -/
theorem module_explicit {t : Sig} (y : BVar t .var) :
    Module (.var y) =
      .mu (.and
        (.and
          (.rcd (.typ LList .bot (Body (.var (.there y)) (.var .here))))
          (.rcd (.trm lNil (.and (.sel (.var .here) LList) (.rcd (.typ LA .bot .bot))))))
        (.rcd (.trm lCons
          (.all (.rcd (.typ LT .bot .top))
            (.all (.sel (.var .here) LT)
              (.all
                (.and (.sel (.var (.there (.there .here))) LList)
                  (.rcd (.typ LA .bot (.sel (.var (.there .here)) LT))))
                (.and (.sel (.var (.there (.there (.there .here)))) LList)
                  (.rcd (.typ LA .bot (.sel (.var (.there (.there .here))) LT)))))))))) := rfl

/-- `Body`, with variables, written out under its self `r`. -/
theorem body_explicit {t : Sig} (y l : BVar t .var) :
    Body (.var y) (.var l) =
      .mu (.and
        (.and
          (.and (.rcd (.typ LA .bot .top))
            (.rcd (.trm lIsEmpty (.all .top (.sel (.var (.there (.there y))) LBool)))))
          (.rcd (.trm lHead (.all .top (.sel (.var (.there .here)) LA)))))
        (.rcd (.trm lTail (.all .top
          (.and (.sel (.var (.there (.there l))) LList)
            (.rcd (.typ LA .bot (.sel (.var (.there .here)) LA)))))))) := rfl

end ListIface

import Coercions.Direct.Archive.CoDotFix.Machine

/-!
# gDOT Figure 2 in `CoDotFix`, flattened to one module object

The pDOT original (`CoPDot/Benchmarks/Figure2.lean`: `TtAt`, `ItAt`, `TyAt`, `IyAt`, `ktS`,
`kyS`, `progS`) has a module `p` with two submodules `p.types` and `p.symbols` that refer to
each other by paths.  DOT-MNF has variables as the only paths, so here the two submodules are
flattened into the one object `p`:

```
o = ν(o) { type Option = ⊤ }
p = ν(z) { type Type     = ⊤
           type TypeTop  = z.Type
           newTypeTop    : ⊤ → z.TypeTop          = λ_. let v = ν{X = ⊤} in v
           type TypeRef  = z.Type ∧ {symb : z.Symbol}
           newTypeRef    : z.Symbol → z.TypeRef   = λs. let v = ν{symb = s} in v
           type Symbol   = {tpe : Opt} ∧ {id : Nat}       Opt = o.Option ∧ {A : ⊥..z.Type}
           newSymbol     : Opt → Nat → z.Symbol   = λt. λi. let v = ν{tpe = t; id = i} in v
           fresh         : ⊤ → z.TypeTop          = λu. z.newTypeTop u }
p.fresh p
```

`p` is allocated with a packaging coercion `unfold ; R ; fold` (subject: the new location) that
lowers every type member's lower bound to `⊥`, as in `ItAt`/`IyAt`.  `Nat` is `{n : ⊤}` as in
the original.  Singleton types in the original (`{symb : x.type}` etc.) become the ordinary
type of the variable.  No `Co.fix` is used anywhere in this file.
-/

namespace CoDotFix.Gauntlet.Figure2

open FCdot (Kind Sig BVar Rename Label)
open DotMNF (Ty Path)
open CoDotFix

/-! ## Labels -/

abbrev LOption : Label := .typ 0
abbrev LType : Label := .typ 1
abbrev LTypeTop : Label := .typ 2
abbrev LTypeRef : Label := .typ 3
abbrev LSymbol : Label := .typ 4
abbrev LA : Label := .typ 5
abbrev LX : Label := .typ 6

abbrev lnewTypeTop : Label := .trm 2
abbrev lnewTypeRef : Label := .trm 3
abbrev lnewSymbol : Label := .trm 4
abbrev lsymb : Label := .trm 5
abbrev ltpe : Label := .trm 6
abbrev lid : Label := .trm 7
abbrev ln : Label := .trm 8
abbrev lfresh : Label := .trm 9

/-! ## Types, parameterised by the variables `o` and `z` (the module self) -/

/-- `{n : ⊤}` in place of `Nat`. -/
abbrev NatT {s : Sig} : Ty s := .fld ln .top

/-- `o.Option ∧ {A : ⊥..z.Type}`. -/
abbrev Opt {s : Sig} (o z : BVar s .var) : Ty s :=
  .and (.sel (.var o) LOption) (.typ LA .bot (.sel (.var z) LType))

/-- `z.Type ∧ {symb : z.Symbol}`. -/
abbrev DR {s : Sig} (z : BVar s .var) : Ty s :=
  .and (.sel (.var z) LType) (.fld lsymb (.sel (.var z) LSymbol))

/-- `{tpe : Opt} ∧ {id : Nat}`. -/
abbrev DS {s : Sig} (o z : BVar s .var) : Ty s :=
  .and (.fld ltpe (Opt o z)) (.fld lid NatT)

/-- The flattened implementation type (members of `TtAt` and `TyAt`), right-nested. -/
abbrev PAt {s : Sig} (o z : BVar s .var) : Ty s :=
  .and (.typ LType .top .top)
  (.and (.typ LTypeTop (.sel (.var z) LType) (.sel (.var z) LType))
  (.and (.fld lnewTypeTop (.all .top (.sel (.var (.there z)) LTypeTop)))
  (.and (.typ LTypeRef (DR z) (DR z))
  (.and (.fld lnewTypeRef (.all (.sel (.var z) LSymbol) (.sel (.var (.there z)) LTypeRef)))
  (.and (.typ LSymbol (DS o z) (DS o z))
  (.and (.fld lnewSymbol (.all (Opt o z) (.all NatT (.sel (.var (.there (.there z))) LSymbol))))
        (.fld lfresh (.all .top (.sel (.var (.there z)) LTypeTop)))))))))

/-- The flattened interface (members of `ItAt` and `IyAt`): every lower bound is `⊥`. -/
abbrev IAt {s : Sig} (o z : BVar s .var) : Ty s :=
  .and (.typ LType .bot .top)
  (.and (.typ LTypeTop .bot (.sel (.var z) LType))
  (.and (.fld lnewTypeTop (.all .top (.sel (.var (.there z)) LTypeTop)))
  (.and (.typ LTypeRef .bot (DR z))
  (.and (.fld lnewTypeRef (.all (.sel (.var z) LSymbol) (.sel (.var (.there z)) LTypeRef)))
  (.and (.typ LSymbol .bot (DS o z))
  (.and (.fld lnewSymbol (.all (Opt o z) (.all NatT (.sel (.var (.there (.there z))) LSymbol))))
        (.fld lfresh (.all .top (.sel (.var (.there z)) LTypeTop)))))))))

abbrev So : Sig := ([],x)
abbrev Sp : Sig := (So,x)

/-- Bodies under the self of `p` (`.here`), with `o` at `.there .here`. -/
abbrev PBody : Ty Sp := PAt (.there .here) .here
abbrev IBody : Ty Sp := IAt (.there .here) .here

abbrev OBody {s : Sig} : Ty (s,x) := .typ LOption .top .top

/-! ## Coercion helpers -/

/-- Componentwise coercion on an intersection. -/
abbrev amap {s : Sig} {n : Nat} (c d : Co s n) : Co s n := .pair (.andL c) (.andR d)

theorem amap_typed {Γ : Ctx s} {Φ : CoEnv s n} {o} {c d : Co s n} {S S' T T' : Ty s}
    (hc : CoTy Γ Φ o c S S') (hd : CoTy Γ Φ o d T T') :
    CoTy Γ Φ o (amap c d) (.and S T) (.and S' T') :=
  .pair (.andL hc) (.andR hd)

/-- Lower a type member's lower bound to `⊥`. -/
abbrev tb {s : Sig} {n : Nat} (A : Label) : Co s n := .typ A .bot .id

/-- Member selectors in a right-nested intersection. -/
abbrev k0 {s : Sig} : Co s 0 := .seq .unfold (.andL .id)
abbrev k1 {s : Sig} : Co s 0 := .seq .unfold (.andR (.andL .id))
abbrev k2 {s : Sig} : Co s 0 := .seq .unfold (.andR (.andR (.andL .id)))
abbrev k3 {s : Sig} : Co s 0 := .seq .unfold (.andR (.andR (.andR (.andL .id))))
abbrev k5 {s : Sig} : Co s 0 :=
  .seq .unfold (.andR (.andR (.andR (.andR (.andR (.andL .id))))))
abbrev k7 {s : Sig} : Co s 0 :=
  .seq .unfold (.andR (.andR (.andR (.andR (.andR (.andR (.andR .id)))))))

/-! ## Terms -/

/-- `newTypeTop = λ_. let v = ν{X = ⊤} in v ▷ (⊤ ↝ z.Type ↝ z.TypeTop)`. -/
def newTypeTopT : Tm Sp :=
  .val (.lam .top
    (.let (.val (.obj (.typ LX .top)) .id)
      (.ref .here (.seq .top (.seq (.down (.there (.there .here)) LType k0)
        (.down (.there (.there .here)) LTypeTop k1)))))) .id

/-- `newTypeRef = λs. let v = ν{symb = s} in v ▷ (… ↝ z.TypeRef)`. -/
def newTypeRefT : Tm Sp :=
  .val (.lam (.sel (.var .here) LSymbol)
    (.let (.val (.obj (.trm lsymb (.ref (.there .here) .id))) .id)
      (.ref .here (.seq .unfold
        (.seq (.pair (.seq .top (.down (.there (.there .here)) LType k0)) .id)
          (.down (.there (.there .here)) LTypeRef k3)))))) .id

/-- `newSymbol = λt. λi. let v = ν{tpe = t; id = i} in v ▷ (… ↝ z.Symbol)`. -/
def newSymbolT : Tm Sp :=
  .val (.lam (Opt (.there .here) .here)
    (.val (.lam NatT
      (.let (.val (.obj (.and (.trm ltpe (.ref (.there (.there .here)) .id))
                              (.trm lid (.ref (.there .here) .id)))) .id)
        (.ref .here (.seq .unfold (.down (.there (.there (.there .here))) LSymbol k5))))) .id)) .id

/-- `fresh = λu. z.newTypeTop u`. -/
def freshT : Tm Sp :=
  .val (.lam .top
    (.let (.proj (.there .here) k2 lnewTypeTop)
      (.app .here .id (.there .here) .top))) .id

/-- The definitions of the flattened module, under its self `z = .here`. -/
def pDefs : Defs Sp :=
  .and (.typ LType .top)
  (.and (.typ LTypeTop (.sel (.var .here) LType))
  (.and (.trm lnewTypeTop newTypeTopT)
  (.and (.typ LTypeRef (DR .here))
  (.and (.trm lnewTypeRef newTypeRefT)
  (.and (.typ LSymbol (DS (.there .here) .here))
  (.and (.trm lnewSymbol newSymbolT)
        (.trm lfresh freshT)))))))

def pObj : Value So := .obj pDefs

/-- Packaging coercion `μ(z. PBody) ↝ μ(z. IBody)` at the new location. -/
def cPack : Co Sp 0 :=
  .seq .unfold (.seq
    (amap (tb LType) (amap (tb LTypeTop) (amap .id (amap (tb LTypeRef)
      (amap .id (amap (tb LSymbol) (amap .id .id)))))))
    .fold)

def oObj : Value [] := .obj (.typ LOption .top)

/-- `let o = ν{Option = ⊤} in let p = (ν(z) …) ▷ cPack in let f = p.fresh in
let r = f p in r ▷ (p.TypeTop ↝ p.Type ↝ ⊤)`. -/
def prog : Tm [] :=
  .let (.val oObj .id)
    (.let (.val pObj cPack)
      (.let (.proj .here k7 lfresh)
        (.let (.app .here .id (.there .here) .top)
          (.ref .here (.seq (.up (.there (.there .here)) LTypeTop k1)
                            (.up (.there (.there .here)) LType k0))))))

/-! ## Typing -/

abbrev Γo : Ctx So := Ctx.nil.cons (.mu OBody) false
abbrev Γin : Ctx Sp := Γo.cons (.mu PBody) true

theorem oObj_typed : Typed Ctx.nil (.val oObj (.mu OBody)) := .obj .dtyp

theorem newTypeTopT_typed :
    Typed Γin (.tm newTypeTopT (.all .top (.sel (.var (.there .here)) LTypeTop))) := by
  refine .val (.lam (.let (T := .mu (.typ LX .top .top)) (.val (.obj .dtyp) .id) ?_)) .id
  exact .ref (.seq .top (.seq (.down (.seq .unfold (.andL .id)))
    (.down (.seq .unfold (.andR (.andL .id))))))

theorem newTypeRefT_typed :
    Typed Γin (.tm newTypeRefT
      (.all (.sel (.var .here) LSymbol) (.sel (.var (.there .here)) LTypeRef))) := by
  refine .val (.lam (.let (.val (.obj (.dtrm (.ref .id))) .id) ?_)) .id
  exact .ref (.seq .unfold (.seq (.pair (.seq .top (.down (.seq .unfold (.andL .id)))) .id)
    (.down (.seq .unfold (.andR (.andR (.andR (.andL .id))))))))

theorem newSymbolT_typed :
    Typed Γin (.tm newSymbolT
      (.all (Opt (.there .here) .here)
        (.all NatT (.sel (.var (.there (.there .here))) LSymbol)))) := by
  refine .val (.lam (.val (.lam (.let (.val (.obj (.dand (.dtrm (.ref .id)) (.dtrm (.ref .id))
    (by decide))) .id) ?_)) .id)) .id
  exact .ref (.seq .unfold
    (.down (.seq .unfold (.andR (.andR (.andR (.andR (.andR (.andL .id)))))))))

theorem freshT_typed :
    Typed Γin (.tm freshT (.all .top (.sel (.var (.there .here)) LTypeTop))) := by
  refine .val (.lam (.let (.proj (.seq .unfold (.andR (.andR (.andL .id))))) ?_)) .id
  exact .app (T := .sel (.var (.there (.there (.there .here)))) LTypeTop) .id .top

theorem pObj_typed : Typed Γo (.val pObj (.mu PBody)) := by
  refine .obj (.dand .dtyp (.dand .dtyp (.dand (.dtrm newTypeTopT_typed) (.dand .dtyp
    (.dand (.dtrm newTypeRefT_typed) (.dand .dtyp (.dand (.dtrm newSymbolT_typed)
      (.dtrm freshT_typed) ?_) ?_) ?_) ?_) ?_) ?_) ?_) <;> decide

theorem cPack_typed :
    CoTy (Γo.cons (.mu PBody) true) CoEnv.empty (some .here) cPack
      (Ty.mu PBody).weaken (Ty.mu IBody).weaken := by
  refine .seq .unfold (.seq ?_ (.fold (T := IAt (.there (.there .here)) .here)))
  exact amap_typed (.typ .bot .id) (amap_typed (.typ .bot .id) (amap_typed .id
    (amap_typed (.typ .bot .id) (amap_typed .id (amap_typed (.typ .bot .id)
      (amap_typed .id .id))))))

/-- The module `p`, allocated with its packaging coercion, has the interface type. -/
theorem module_typed : Typed Γo (.tm (.val pObj cPack) (.mu IBody)) :=
  .val pObj_typed cPack_typed

theorem prog_typed : Typed Ctx.nil (.tm prog .top) := by
  refine .let (.val oObj_typed .id) ?_
  refine .let module_typed ?_
  refine .let (T := .all .top (.sel (.var (.there .here)) LTypeTop))
    (.proj (.seq .unfold (.andR (.andR (.andR (.andR (.andR (.andR (.andR .id))))))))) ?_
  refine .let (T := .sel (.var (.there .here)) LTypeTop) (.app (T := .sel (.var (.there (.there .here))) LTypeTop) .id .top) ?_
  exact .ref (.seq (.up (.seq .unfold (.andR (.andL .id)))) (.up (.seq .unfold (.andL .id))))

theorem prog_safe {s : Sig} {st : State s}
    (hs : MSteps (⟨.nil, [], .tm prog⟩ : State []) st) :
    st.Final ∨ ∃ (s' : Sig) (st' : State s'), MStep st st' :=
  safety prog_typed hs

end CoDotFix.Gauntlet.Figure2

import Coercions.FC.DotMNF.Machine

/-!
# DOT-MNF examples

Examples of abstract bounds, recursive objects, and unrestricted recursive
types, as `HasTy` derivations. The calculus has no base types, so `Int` and
`Nat` are replaced by distinct
closed types; the point of each example is the *shape* of the derivation,
in particular which subtyping steps go through a type selection.

Derivations are plain proof terms: `HasTy` is `Type`-valued, so a derivation
is data and is constructed, not decided (`native_decide` does not apply).
Each intermediate judgment is a named definition with its type spelled out,
which is also the readable form of the example.
-/

namespace DotMNF
namespace Examples

open FCdot (Kind Sig BVar Rename Label)

/-- `Var`, with the variable given explicitly; the declared type is read off
the context by reduction. -/
def var' {s : Sig} {Γ : Ctx s} (x : BVar s .var) {T : Ty s} (h : Γ.lookup x = T) :
    HasTy Γ (.path (.var x)) T := by
  subst h; exact .var

/-! ## Labels -/

/-- Type label `A`. -/
def lA : Label := .typ 0
/-- Type label `B`. -/
def lB : Label := .typ 1
/-- Term label `a`. -/
def la : Label := .trm 0
/-- Term label `b`. -/
def lb : Label := .trm 1
/-- Type label `T`. -/
def lT : Label := .typ 2
/-- Term label `v`. -/
def lv : Label := .trm 2

/-! ## E1: bad bounds under a lambda

`λ(x : {A : ⊤..⊥}). let y = x in y`, where the `let` retypes `x` at the
unrelated type `{B : {a : ⊤}..{a : ⊤}}` through `⊤ <: x.A <: ⊥`. -/

/-- `{A : ⊤..⊥}`: bad bounds. -/
def E1Dom : Ty s := .typ lA .top .bot
/-- `{B : {a : ⊤}..{a : ⊤}}`, unrelated to `E1Dom`. -/
def E1Res : Ty s := .typ lB (.fld la .top) (.fld la .top)

/-- Under `x : {A : ⊤..⊥}` every type is above every other. -/
def badBounds {s : Sig} {Γ : Ctx s} {x : BVar s .var}
    (hx : HasTy Γ (.path (.var x)) (.typ lA .top .bot)) (T : Ty s) :
    Sub Γ E1Dom T :=
  .trans .top (.trans (.selLower hx) (.trans (.selUpper hx) .bot))

def E1Ctx : Ctx ([],x) := .cons .nil E1Dom

def E1x : HasTy E1Ctx (.path (.var .here)) E1Dom := var' .here rfl

def E1retype : HasTy E1Ctx (.path (.var .here)) E1Res := .sub E1x (badBounds E1x E1Res)

def E1body : HasTy E1Ctx (.let (.path (.var .here)) (.path (.var .here))) E1Res :=
  .let E1retype (var' .here rfl)

def E1 : HasTy Ctx.nil
    (.val (.lam E1Dom (.let (.path (.var .here)) (.path (.var .here)))))
    (.all E1Dom E1Res) :=
  .lam E1body

/-! ## E2: recursive object with a self-referential member

`ν(x. {A = ∀(y : x.A) x.A} ∧ {a = λ(y : x.A). y})`, allocated by a `let`,
its term member selected and applied to itself.  The application typechecks
because the exact bounds of `A` give `∀(y : x.A) x.A <: x.A`. -/

/-- `∀(y : x.A) x.A`, under the object's self binder. -/
def E2A : Ty (s,x) := .all (.sel (.var .here) lA) (.sel (.var (.there .here)) lA)
/-- The same type one binder further out. -/
def E2A' : Ty (s,x,x) :=
  .all (.sel (.var (.there .here)) lA) (.sel (.var (.there (.there .here))) lA)
/-- The object's self type `{A : E2A..E2A} ∧ {a : E2A}`. -/
def E2Self : Ty (s,x) := .and (.typ lA E2A E2A) (.fld la E2A)
/-- The object's definitions. -/
def E2Defs : Defs (s,x) :=
  .and (.typ lA E2A) (.trm la (.val (.lam (.sel (.var .here) lA) (.path (.var .here)))))

theorem E2Distinct : Defs.Distinct (E2Defs (s := s)) := by
  refine .and .typ .trm ?_
  intro ℓ h
  simp only [Defs.labels, List.mem_singleton] at h ⊢
  subst h
  decide

/-- The self type is declaration-shaped. -/
theorem E2SelfDecl : Ty.Decl (E2Self (s := s)) := .and .typ .fld

def E2DefsTy : DefsTy (Ctx.consSelf Γ E2Defs E2Self) E2Defs E2Self :=
  .and .typ (.trm (.lam (var' .here rfl)))

def E2Ctx1 : Ctx ([],x) := .cons .nil (.mu E2Self)

def E2xMu : HasTy E2Ctx1 (.path (.var .here)) (.mu E2Self) := var' .here rfl
def E2xOpen : HasTy E2Ctx1 (.path (.var .here)) E2Self := .recE E2xMu
def E2xFld : HasTy E2Ctx1 (.path (.var .here)) (.fld la E2A) := .sub E2xOpen (.and2)
def E2proj : HasTy E2Ctx1 (.proj .here la) E2A := .proj E2xFld

def E2Ctx2 : Ctx ([],x,x) := .cons E2Ctx1 E2A

def E2f : HasTy E2Ctx2 (.path (.var .here)) E2A' := var' .here rfl
def E2xMu2 : HasTy E2Ctx2 (.path (.var (.there .here))) (.mu E2Self) := var' (.there .here) rfl
def E2xOpen2 : HasTy E2Ctx2 (.path (.var (.there .here)))
    (.and (.typ lA E2A' E2A') (.fld la E2A')) := .recE E2xMu2
/-- `∀(y : x.A) x.A <: x.A`, by the lower bound of the exact member `A`. -/
def E2fArg : HasTy E2Ctx2 (.path (.var .here)) (.sel (.var (.there .here)) lA) :=
  .sub E2f (.selLower (.sub E2xOpen2 (.and1)))
def E2app : HasTy E2Ctx2 (.app .here .here) (.sel (.var (.there .here)) lA) :=
  .app E2f E2fArg

/-- `let x = ν(…) in let f = x.a in f f`, at type `⊤`: the type of `f f` is
`x.A`, which may not escape the `let`. -/
def E2 : HasTy Ctx.nil
    (.let (.val (.obj E2Defs)) (.let (.proj .here la) (.app .here .here))) .top :=
  .let (.obj E2DefsTy E2Distinct)
    (.let E2proj (.sub E2app .top))

/-! ## E3: intersection with a shared member

`x : {A : ⊥..T₁} ∧ {A : T₂..⊤}` with `T₁ = {a : ⊤}` and `T₂ = {b : ⊤}`
unrelated: the two bounds of the single member `A` make `T₂ <: T₁`. -/

/-- `{a : ⊤}`, standing for `Int`. -/
def E3T1 : Ty s := .fld la .top
/-- `{b : ⊤}`, standing for `Nat`; unrelated to `E3T1`. -/
def E3T2 : Ty s := .fld lb .top
/-- `{A : ⊥..T₁} ∧ {A : T₂..⊤}`. -/
def E3Dom : Ty s := .and (.typ lA .bot E3T1) (.typ lA E3T2 .top)

def E3Ctx1 : Ctx ([],x) := .cons .nil E3Dom
def E3Ctx2 : Ctx ([],x,x) := .cons E3Ctx1 E3T2

def E3xDom : HasTy E3Ctx2 (.path (.var (.there .here))) E3Dom := var' (.there .here) rfl
def E3xLo : HasTy E3Ctx2 (.path (.var (.there .here))) (.typ lA .bot E3T1) :=
  .sub E3xDom (.and1)
def E3xHi : HasTy E3Ctx2 (.path (.var (.there .here))) (.typ lA E3T2 .top) :=
  .sub E3xDom (.and2)
/-- `T₂ <: x.A <: T₁`: the shared member, used at both bounds. -/
def E3sub : Sub E3Ctx2 E3T2 E3T1 := .trans (.selLower E3xHi) (.selUpper E3xLo)
def E3z : HasTy E3Ctx2 (.path (.var .here)) E3T1 := .sub (var' .here rfl) E3sub

def E3body : HasTy E3Ctx2 (.let (.path (.var .here)) (.path (.var .here))) E3T1 :=
  .let E3z (var' .here rfl)

def E3inner : HasTy E3Ctx1
    (.val (.lam E3T2 (.let (.path (.var .here)) (.path (.var .here))))) (.all E3T2 E3T1) :=
  .lam E3body

/-- `λ(x : {A : ⊥..T₁} ∧ {A : T₂..⊤}). λ(z : T₂). let y = z in y`. -/
def E3 : HasTy Ctx.nil
    (.val (.lam E3Dom (.val (.lam E3T2 (.let (.path (.var .here)) (.path (.var .here)))))))
    (.all E3Dom (.all E3T2 E3T1)) :=
  .lam E3inner

/-! ## E4: the counterexample of §1

`Γ = x : {B : S..T}, w : S` with `S = {A : ⊥..⊤}` and `T = {A : Int..⊤}`.
`S <: x.B <: T` gives `w : T`, hence `Int <: w.A`, hence `g n : w.A` for
`g = λ(y : w.A). y` and `n : Int`.  No realizer for `x` exists, and the
derivation is nonetheless well formed: this is why the target of Plan III
needs `member` through `trans`. -/

/-- `{a : ⊤}`, standing for `Int`. -/
def E4Int : Ty s := .fld la .top
/-- `S = {A : ⊥..⊤}`. -/
def E4S : Ty s := .typ lA .bot .top
/-- `T = {A : Int..⊤}`. -/
def E4T : Ty s := .typ lA E4Int .top
/-- `{B : S..T}`. -/
def E4X : Ty s := .typ lB E4S E4T

def E4Ctx1 : Ctx ([],x) := .cons .nil E4X
def E4Ctx2 : Ctx ([],x,x) := .cons E4Ctx1 E4S
def E4Ctx3 : Ctx ([],x,x,x) := .cons E4Ctx2 E4Int

/-- The type of `g = λ(y : w.A). y`, in the scope of `x`, `w`, `n`. -/
def E4G : Ty (s,x,x,x) :=
  .all (.sel (.var (.there .here)) lA) (.sel (.var (.there (.there .here))) lA)
/-- The same type one binder further out. -/
def E4G' : Ty (s,x,x,x,x) :=
  .all (.sel (.var (.there (.there .here))) lA)
    (.sel (.var (.there (.there (.there .here)))) lA)

def E4x : HasTy E4Ctx3 (.path (.var (.there (.there .here)))) E4X :=
  var' (.there (.there .here)) rfl
/-- `S <: x.B <: T`, the step with no realizer. -/
def E4ST : Sub E4Ctx3 E4S E4T := .trans (.selLower E4x) (.selUpper E4x)
def E4wT : HasTy E4Ctx3 (.path (.var (.there .here))) E4T :=
  .sub (var' (.there .here) rfl) E4ST
def E4g : HasTy E4Ctx3
    (.val (.lam (.sel (.var (.there .here)) lA) (.path (.var .here)))) E4G :=
  .lam (var' .here rfl)

def E4Ctx4 : Ctx ([],x,x,x,x) := .cons E4Ctx3 E4G

def E4x4 : HasTy E4Ctx4 (.path (.var (.there (.there (.there .here))))) E4X :=
  var' (.there (.there (.there .here))) rfl
def E4ST4 : Sub E4Ctx4 E4S E4T := .trans (.selLower E4x4) (.selUpper E4x4)
def E4wT4 : HasTy E4Ctx4 (.path (.var (.there (.there .here)))) E4T :=
  .sub (var' (.there (.there .here)) rfl) E4ST4
/-- `n : Int <: w.A`. -/
def E4nA : HasTy E4Ctx4 (.path (.var (.there .here)))
    (.sel (.var (.there (.there .here))) lA) :=
  .sub (var' (.there .here) rfl) (.selLower E4wT4)
def E4gv : HasTy E4Ctx4 (.path (.var .here)) E4G' := var' .here rfl
def E4app : HasTy E4Ctx4 (.app .here (.there .here))
    (.sel (.var (.there (.there .here))) lA) := .app E4gv E4nA

def E4let : HasTy E4Ctx3
    (.let (.val (.lam (.sel (.var (.there .here)) lA) (.path (.var .here))))
      (.app .here (.there .here)))
    (.sel (.var (.there .here)) lA) :=
  .let E4g E4app

/-- `λ(x : {B : S..T}). λ(w : S). λ(n : Int). let g = λ(y : w.A). y in g n`. -/
def E4 : HasTy Ctx.nil
    (.val (.lam E4X (.val (.lam E4S (.val (.lam E4Int
      (.let (.val (.lam (.sel (.var (.there .here)) lA) (.path (.var .here))))
        (.app .here (.there .here)))))))))
    (.all E4X (.all E4S (.all E4Int (.sel (.var (.there .here)) lA)))) :=
  .lam (.lam (.lam E4let))

/-! ## E5: an object returned from a function and selected after a `let`

`λ(w : {A : ⊤..⊤}). let f = λ(v : {A : ⊤..⊤}). ν(z. {a = v}) in
 let o = f w in o.a`.  The result type of `f` mentions the parameter's
member, so the application renames it to `w`; the result of the outer `let`
is `w.A`, which mentions neither `let` binder. -/

/-- `{A : ⊤..⊤}`. -/
def E5AT : Ty s := .typ lA .top .top
/-- `{a : v.A}` under the object's self binder, `v` the enclosing lambda's
parameter. -/
def E5Self : Ty (s,x,x) := .fld la (.sel (.var (.there .here)) lA)
/-- The type of `f`: `∀(v : {A : ⊤..⊤}) μ(z. {a : v.A})`. -/
def E5F : Ty s := .all E5AT (.mu E5Self)
/-- `μ(z. {a : w.A})`, the type of `f w` in the scope of `w`, `f`. -/
def E5Owned : Ty (s,x,x) := .mu (.fld la (.sel (.var (.there (.there .here))) lA))
/-- The same type one binder further out. -/
def E5Owned' : Ty (s,x,x,x) :=
  .mu (.fld la (.sel (.var (.there (.there (.there .here)))) lA))
/-- The body of `f`: `ν(z. {a = v})`. -/
def E5Obj : Tm (s,x) := .val (.obj (.trm la (.path (.var (.there .here)))))

def E5Ctx1 : Ctx ([],x) := .cons .nil E5AT
def E5Ctxv : Ctx ([],x,x) := .cons E5Ctx1 E5AT
/-- The definitions of the literal `ν(z. {a = v})`. -/
def E5Defs : Defs (s,x,x) := .trm la (.path (.var (.there .here)))
def E5Ctxz : Ctx ([],x,x,x) := .consSelf E5Ctxv E5Defs E5Self

def E5v : HasTy E5Ctxz (.path (.var (.there .here))) E5AT := var' (.there .here) rfl
/-- The field body: `v : ⊤ <: v.A`, by the lower bound of `v`'s member. -/
def E5field : HasTy E5Ctxz (.path (.var (.there .here))) (.sel (.var (.there .here)) lA) :=
  .sub (.sub E5v .top) (.selLower E5v)
def E5DefsTy : DefsTy E5Ctxz E5Defs E5Self := .trm E5field

def E5ObjTy : HasTy E5Ctxv E5Obj (.mu E5Self) :=
  .obj E5DefsTy .trm
def E5fVal : HasTy E5Ctx1 (.val (.lam E5AT E5Obj)) E5F := .lam E5ObjTy

def E5Ctxf : Ctx ([],x,x) := .cons E5Ctx1 E5F

def E5fv : HasTy E5Ctxf (.path (.var .here)) E5F := var' .here rfl
def E5w : HasTy E5Ctxf (.path (.var (.there .here))) E5AT := var' (.there .here) rfl
/-- `f w : μ(z. {a : w.A})`: the application renames `v`'s block to `w`. -/
def E5o : HasTy E5Ctxf (.app .here (.there .here)) E5Owned := .app E5fv E5w

def E5Ctxo : Ctx ([],x,x,x) := .cons E5Ctxf E5Owned

def E5oMu : HasTy E5Ctxo (.path (.var .here)) E5Owned' := var' .here rfl
def E5oOpen : HasTy E5Ctxo (.path (.var .here))
    (.fld la (.sel (.var (.there (.there .here))) lA)) := .recE E5oMu
def E5proj : HasTy E5Ctxo (.proj .here la) (.sel (.var (.there (.there .here))) lA) :=
  .proj E5oOpen

def E5oLet : HasTy E5Ctxf (.let (.app .here (.there .here)) (.proj .here la))
    (.sel (.var (.there .here)) lA) := .let E5o E5proj

def E5fLet : HasTy E5Ctx1
    (.let (.val (.lam E5AT E5Obj)) (.let (.app .here (.there .here)) (.proj .here la)))
    (.sel (.var .here) lA) := .let E5fVal E5oLet

def E5 : HasTy Ctx.nil
    (.val (.lam E5AT
      (.let (.val (.lam E5AT E5Obj)) (.let (.app .here (.there .here)) (.proj .here la)))))
    (.all E5AT (.sel (.var .here) lA)) :=
  .lam E5fLet

/-! ## E6: a field typed at its own literal's type member

`ν(x. {T = Int} ∧ {v = n})`, with `n : Int` from the enclosing scope, typed
at `μ(x. {T : Int..Int} ∧ {v : x.T})`.  The field `v` is declared at `x.T`, a
selection on the object's own self: the shape the self-alias restriction
used to forbid, now admitted by alias-tolerant resolution on the target
side. -/

/-- `{a : ⊤}`, standing for `Int`. -/
def E6Int : Ty s := .fld la .top
/-- The object's self type `{T : Int..Int} ∧ {v : x.T}`. -/
def E6Self : Ty (s,x,x) := .and (.typ lT E6Int E6Int) (.fld lv (.sel (.var .here) lT))
/-- The object's definitions: `T = Int`, `v = n` (`n` the enclosing variable). -/
def E6Defs : Defs (s,x,x) := .and (.typ lT E6Int) (.trm lv (.path (.var (.there .here))))

theorem E6Distinct : Defs.Distinct (E6Defs (s := s)) := by
  refine .and .typ .trm ?_
  intro ℓ h
  simp only [Defs.labels, List.mem_singleton] at h ⊢
  subst h
  decide

/-- The self type is declaration-shaped. -/
theorem E6SelfDecl : Ty.Decl (E6Self (s := s)) := .and .typ .fld

def E6Ctx1 : Ctx ([],x) := .cons .nil E6Int
def E6Ctxz : Ctx ([],x,x) := .consSelf E6Ctx1 E6Defs E6Self

def E6xMu : HasTy E6Ctxz (.path (.var .here)) (.mu E6Self) := var' .here rfl
def E6xOpen : HasTy E6Ctxz (.path (.var .here)) E6Self := .recE E6xMu
def E6xTyp : HasTy E6Ctxz (.path (.var .here)) (.typ lT E6Int E6Int) :=
  .sub E6xOpen (.and1)
/-- `n : Int <: x.T`, by the lower bound of the exact member `T`. -/
def E6nT : HasTy E6Ctxz (.path (.var (.there .here))) (.sel (.var .here) lT) :=
  .sub (var' (.there .here) rfl) (.selLower E6xTyp)

def E6DefsTy : DefsTy E6Ctxz E6Defs E6Self := .and .typ (.trm E6nT)

/-- `λ(n : Int). ν(x. {T = Int} ∧ {v = n})`. -/
def E6 : HasTy E6Ctx1 (.val (.obj E6Defs)) (.mu E6Self) :=
  .obj E6DefsTy E6Distinct

/-! ## E7: a two-element alias cycle

`ν(x. {A = x.B} ∧ {B = x.A})`: both type members are bare selections on the
object's own self, and each other's.  Admitted now that alias-tolerant
resolution follows same-block aliases on the target side (a cyclic alias
resolves to `⊤`, `FCdot.Ctx.resolve`); the self-alias restriction that used
to forbid this shape on the definitions is gone. -/

def E7Self : Ty (s,x) :=
  .and (.typ lA (.sel (.var .here) lB) (.sel (.var .here) lB))
    (.typ lB (.sel (.var .here) lA) (.sel (.var .here) lA))
def E7Defs : Defs (s,x) := .and (.typ lA (.sel (.var .here) lB)) (.typ lB (.sel (.var .here) lA))

theorem E7Distinct : Defs.Distinct (E7Defs (s := s)) := by
  refine .and .typ .typ ?_
  intro ℓ h
  simp only [Defs.labels, List.mem_singleton] at h ⊢
  subst h
  decide

def E7DefsTy : DefsTy (Ctx.consSelf Γ E7Defs E7Self) E7Defs E7Self := .and .typ .typ

/-- `ν(x. {A = x.B} ∧ {B = x.A})`. -/
def E7 : HasTy Ctx.nil (.val (.obj E7Defs)) (.mu E7Self) := .obj E7DefsTy E7Distinct

/-! ## E8: refining an abstract type

`λ(x : {A : ⊥..{a : ⊤}}). λ(y : x.A ∧ {a : ⊤}). y.a`, at
`∀(x : {A : ⊥..{a : ⊤}}) ∀(y : x.A ∧ {a : ⊤}) ⊤`.  The left operand of the
intersection is a type selection, so the type is not declaration-shaped:
this is the example the self-bound proposition of `FCdot` buys
(plan §13 item 9). Source intersections accept arbitrary operands.

Two derivations of the body, `y.a`: one reads `{a : ⊤}` off the refinement
by `And₂`, the other reads `x.A` off it by `And₁` and then goes through
`Sel-<:`.  `E8AndI` is the `And-I` direction, which puts the two typings of
`y` back together; it is a derivation, not a closed program. -/

/-- `{A : ⊥..{a : ⊤}}`, the declaration of the abstract type. -/
def E8Dom : Ty s := .typ lA .bot (.fld la .top)

/-- `x.A ∧ {a : ⊤}`, the refinement of `x.A`. -/
def E8Ref (x : BVar s .var) : Ty s := .and (.sel (.var x) lA) (.fld la .top)

def E8Ctx1 : Ctx ([],x) := Ctx.nil.cons E8Dom
def E8Ctx2 : Ctx ([],x,x) := E8Ctx1.cons (E8Ref .here)

/-- `y : x.A ∧ {a : ⊤}`. -/
def E8y : HasTy E8Ctx2 (.path (.var .here)) (E8Ref (.there .here)) := var' .here rfl

/-- `x : {A : ⊥..{a : ⊤}}`. -/
def E8x : HasTy E8Ctx2 (.path (.var (.there .here))) E8Dom := var' (.there .here) rfl

/-- `And₂`: the declaration operand of the refinement. -/
def E8yFld2 : HasTy E8Ctx2 (.path (.var .here)) (.fld la .top) := .sub E8y .and2

/-- `And₁`: the abstract type itself. -/
def E8yA : HasTy E8Ctx2 (.path (.var .here)) (.sel (.var (.there .here)) lA) :=
  .sub E8y .and1

/-- `Sel-<:`: the upper bound of `x`'s member `A`. -/
def E8Upper : Sub E8Ctx2 (.sel (.var (.there .here)) lA) (.fld la .top) := .selUpper E8x

/-- The same conclusion as `E8yFld2`, the other way round. -/
def E8yFld1 : HasTy E8Ctx2 (.path (.var .here)) (.fld la .top) := .sub E8yA E8Upper

/-- `And-I`: the two views of `y` recombined into the refinement. -/
def E8AndI : HasTy E8Ctx2 (.path (.var .here)) (E8Ref (.there .here)) := .andI E8yA E8yFld2

/-- `y.a`, through `And₂`. -/
def E8Body2 : HasTy E8Ctx2 (.proj .here la) .top := .proj E8yFld2

/-- `y.a`, through `And₁` and `Sel-<:`. -/
def E8Body1 : HasTy E8Ctx2 (.proj .here la) .top := .proj E8yFld1

/-- `λ(x). λ(y). y.a`, with the `And₂` derivation of the body. -/
def E8 : HasTy Ctx.nil (.val (.lam E8Dom (.val (.lam (E8Ref .here) (.proj .here la)))))
    (.all E8Dom (.all (E8Ref .here) .top)) :=
  .lam (.lam E8Body2)

/-- The same term, with the `And₁`-then-`Sel-<:` derivation of the body. -/
def E8b : HasTy Ctx.nil (.val (.lam E8Dom (.val (.lam (E8Ref .here) (.proj .here la)))))
    (.all E8Dom (.all (E8Ref .here) .top)) :=
  .lam (.lam E8Body1)

/-! ## E9: a function passed through a recursive type

`let f = λ(x : ⊤). x in let g = (let h = f in h) in g g`.
The inner let returns `μ(z. ∀(x : ⊤) ⊤)`: its body folds a function type,
and the application opens that type after the result has crossed a let
binder. Evaluation still returns the original function. -/

def E9Fn : Ty s := .all .top .top
def E9Rec : Ty s := .mu E9Fn
def E9Id : Value s := .lam .top (.path (.var .here))
def E9Ctx : Ctx ([],x) := .cons .nil E9Fn

/-- The nested let has a recursive function type as its result. -/
def E9Pack : HasTy E9Ctx (.let (.path (.var .here)) (.path (.var .here))) E9Rec :=
  .let (var' .here rfl) (.recI (var' .here rfl))

def E9CtxG : Ctx ([],x,x) := .cons E9Ctx E9Rec

def E9g : HasTy E9CtxG (.path (.var .here)) E9Rec := var' .here rfl

def E9Open : HasTy E9CtxG (.path (.var .here)) E9Fn :=
  .recE E9g

def E9Apply : HasTy E9CtxG (.app .here .here) .top :=
  .app E9Open (.sub (var' .here rfl) .top)

def E9Term : Tm [] :=
  .let (.val E9Id)
    (.let (.let (.path (.var .here)) (.path (.var .here))) (.app .here .here))

def E9 : HasTy .nil E9Term .top :=
  .let (.lam (var' .here rfl)) (.let E9Pack E9Apply)

/-- All recursive wrappers are typing steps: the program returns `f`. -/
theorem E9_runs : Steps (⟨.nil, .nil, E9Term⟩ : State [])
    (⟨.cons .nil E9Id, .nil, .path (.var .here)⟩ : State ([],x)) := by
  have happ : Step (⟨.cons .nil E9Id, .nil, .app .here .here⟩ : State ([],x))
      (⟨.cons .nil E9Id, .nil, .path (.var .here)⟩ : State ([],x)) :=
    .app (S := .top) (t := .path (.var .here)) rfl
  exact .tail (.tail (.tail (.tail (.tail (.tail (.tail .refl
    .let) .alloc) .let) .let) .rename) .rename) happ

/-! ## E10: a self-dependent intersection under recursion

`λ(x : μ(z. z.A ∧ {a : z.B})). x.a` opens the recursive body before
projecting the field. The selection operand and the field's declared type
both depend on the recursive self. -/

def E10Body : Ty (s,x) :=
  .and (.sel (.var .here) lA) (.fld la (.sel (.var .here) lB))
def E10Rec : Ty s := .mu E10Body
def E10Ctx : Ctx ([],x) := .cons .nil E10Rec

def E10x : HasTy E10Ctx (.path (.var .here)) E10Rec := var' .here rfl

def E10Open : HasTy E10Ctx (.path (.var .here)) E10Body :=
  .recE E10x

def E10Term : Tm [] := .val (.lam E10Rec (.proj .here la))

def E10 : HasTy .nil E10Term (.all E10Rec (.sel (.var .here) lB)) :=
  .lam (.proj (.sub E10Open .and2))

/-! ## E11: nested recursion with both self binders used

`λ(x : μ(z. μ(w. (w.A ∧ z.B) ∧ {a : w.A}))). x.a` opens both
recursive binders at the receiver. The inner recursive type is itself a
non-declaration operand of the outer recursive body. -/

def E11Inner : Ty (s,x,x) :=
  .and (.and (.sel (.var .here) lA) (.sel (.var (.there .here)) lB))
    (.fld la (.sel (.var .here) lA))
def E11Rec : Ty s := .mu (.mu E11Inner)
def E11Ctx : Ctx ([],x) := .cons .nil E11Rec

def E11x : HasTy E11Ctx (.path (.var .here)) E11Rec := var' .here rfl

def E11First : HasTy E11Ctx (.path (.var .here)) (.mu E11Inner) := .recE E11x

def E11Open : HasTy E11Ctx (.path (.var .here))
    (.and (.and (.sel (.var .here) lA) (.sel (.var .here) lB))
      (.fld la (.sel (.var .here) lA))) :=
  .recE E11First

def E11Term : Tm [] := .val (.lam E11Rec (.proj .here la))

def E11 : HasTy .nil E11Term (.all E11Rec (.sel (.var .here) lA)) :=
  .lam (.proj (.sub E11Open .and2))

/-! ## E12: opening recursion to a bare self selection

`λ(x : μ(z. z.A)). x` has result type `x.A`. Its recursive body has
neither a function nor an object declaration at the head. -/

def E12Rec : Ty s := .mu (.sel (.var .here) lA)
def E12Term : Tm [] := .val (.lam E12Rec (.path (.var .here)))

def E12x : HasTy (Ctx.nil.cons E12Rec) (.path (.var .here)) E12Rec := var' .here rfl

def E12 : HasTy .nil E12Term (.all E12Rec (.sel (.var .here) lA)) :=
  .lam (.recE E12x)

end Examples
end DotMNF

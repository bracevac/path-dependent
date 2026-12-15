import Coercions.Direct.Archive.CoDotFix.Run

/-!
# The full Church Boolean module on `CoDotFix`

```
R   = { pick : ⊤ → ⊤ → ⊤ }
M   = ν(z : {B : z.B ∧ R .. z.B ∧ R} ∧ {tt : ⊤ → z.B} ∧ {ff : ⊤ → z.B}
            ∧ {not : z.B → z.B} ∧ {and : z.B → z.B → z.B}) {
  type B = z.B ∧ R
  tt  = λ(u:⊤). ν(t:R){ pick = λa.λb. a }                         -- ↝ z.B by c_in
  ff  = λ(u:⊤). ν(f:R){ pick = λa.λb. b }
  not = λ(c:z.B). ν(n:R){ pick = λa.λb. (c.pick b) a }
  and = λ(c:z.B). λ(d:z.B). ν(r:R){ pick = λa.λb. (c.pick ((d.pick a) b)) b }
}
Pub = μ(z. {B : R..R} ∧ {tt : ⊤ → z.B} ∧ {ff : ⊤ → z.B} ∧ {not : z.B → z.B}
            ∧ {and : z.B → z.B → z.B})
```

The record is right-nested: `B ∧ (tt ∧ (ff ∧ (not ∧ and)))`, so the packaging
coercion `c_pub` is the two-member one of `ChurchBoolProg` with a longer tail.
All terms are in A-normal form.  The clients use only `Pub`.
-/

namespace CoDotFix

open FCdot (Kind Sig BVar Rename Label)
open DotMNF (Ty Path)

namespace BoolModule

/-! ## Labels and types -/

abbrev LB : Label := .typ 0
abbrev lpick : Label := .trm 0
abbrev ltt : Label := .trm 1
abbrev lff : Label := .trm 2
abbrev lnot : Label := .trm 3
abbrev land : Label := .trm 4

abbrev R {s : Sig} : Ty s := .fld lpick (.all .top (.all .top .top))

/-- `y.B`. -/
abbrev selB {s : Sig} (y : BVar s .var) : Ty s := .sel (.var y) LB

/-- The method signatures, under the self binder `z = .here`. -/
abbrev Rest {s : Sig} : Ty (s,x) :=
  .and (.fld ltt (.all .top (selB (.there .here))))
    (.and (.fld lff (.all .top (selB (.there .here))))
      (.and (.fld lnot (.all (selB .here) (selB (.there .here))))
        (.fld land (.all (selB .here) (.all (selB (.there .here)) (selB (.there (.there .here))))))))

abbrev ModBody {s : Sig} : Ty (s,x) :=
  .and (.typ LB (.and (selB .here) R) (.and (selB .here) R)) Rest

abbrev PubBody {s : Sig} : Ty (s,x) :=
  .and (.typ LB R R) Rest

/-! ## Coercions -/

/-- `k : μ(ModBody) ↝ {B : z.B ∧ R .. z.B ∧ R}` (also `μ(PubBody) ↝ {B : R..R}`). -/
def kB {s : Sig} : Co s 0 := .seq .unfold (.andL .id)

/-- The recursive injection `c_in = fix α. seq (pair α id) (down z B k) : R ↝ z.B`. -/
def cin {s : Sig} (z : BVar s .var) : Co s 0 :=
  .fix (.seq (.pair (.cvar 0) .id) (.down z LB (.seq .unfold (.andL .id))))

/-- Widening a Boolean `c : z.B` to `R`: `up z B k; andR id`. -/
def cout {s : Sig} (z : BVar s .var) : Co s 0 := .seq (.up z LB kB) (.andR .id)

/-- Projections out of the unfolded module record. -/
def kTT {s : Sig} : Co s 0 := .seq .unfold (.andR (.andL .id))
def kFF {s : Sig} : Co s 0 := .seq .unfold (.andR (.andR (.andL .id)))
def kNOT {s : Sig} : Co s 0 := .seq .unfold (.andR (.andR (.andR (.andL .id))))
def kAND {s : Sig} : Co s 0 := .seq .unfold (.andR (.andR (.andR (.andR .id))))

/-- Packaging `c_pub : μ(ModBody) ↝ μ(PubBody)` at the bare self `.here`. -/
def c_pub : Co ([],x) 0 :=
  .seq .unfold
    (.seq (.pair (.andL (.typ LB (.pair (cin .here) .id) (.andR .id))) (.andR .id)) .fold)

/-- The shape of the unfolded module body at a location `z`. -/
def Unfolded {s : Sig} (T0 : Ty (s,x)) (z : BVar s .var) : Prop :=
  ∃ Rest' : Ty s, T0.substVar z = .and (.typ LB (.and (selB z) R) (.and (selB z) R)) Rest'

theorem kB_typed {Γ : Ctx s} {Φ : CoEnv s n} {z : BVar s .var} {T0 : Ty (s,x)}
    (hz : Γ.lookup z = .mu T0) (hT : Unfolded T0 z) :
    CoTy Γ Φ (some z) (.seq .unfold (.andL .id)) (Γ.lookup z)
      (.typ LB (.and (selB z) R) (.and (selB z) R)) := by
  obtain ⟨Rest', hR⟩ := hT
  rw [hz]
  refine .seq .unfold ?_
  rw [hR]
  exact .andL .id

theorem cin_typed {Γ : Ctx s} {z : BVar s .var} {T0 : Ty (s,x)} (o : Option (BVar s .var))
    (hb : Γ.bare z = true) (hz : Γ.lookup z = .mu T0) (hT : Unfolded T0 z) :
    CoTy Γ CoEnv.empty o (cin z) R (selB z) := by
  refine .fix (o' := none) ?_ ?_ (.inl rfl)
  · show (_ && (Γ.bare z && _)) = true
    rw [hb]; rfl
  · exact .seq (.pair (.cvar rfl (.inl rfl)) .id) (.down (kB_typed hz hT))

theorem cout_typed {Γ : Ctx s} {z c : BVar s .var} {T0 : Ty (s,x)}
    (hz : Γ.lookup z = .mu T0) (hT : Unfolded T0 z) (hc : Γ.lookup c = selB z) :
    CoTy Γ CoEnv.empty (some c) (cout z) (Γ.lookup c) R := by
  rw [hc]
  exact .seq (.up (kB_typed hz hT)) (.andR .id)

/-- `Typed.app` with the result type given up to `T.substVar y = U`. -/
theorem appE {Γ : Ctx s} {f y : BVar s .var} {c d : Co s 0} {S : Ty s} {T : Ty (s,x)} {U : Ty s}
    (h1 : CoTy Γ CoEnv.empty (some f) c (Γ.lookup f) (.all S T))
    (h2 : CoTy Γ CoEnv.empty (some y) d (Γ.lookup y) S) (hU : T.substVar y = U) :
    Typed Γ (.tm (.app f c y d) U) := hU ▸ .app h1 h2

/-! ## The module -/

/-- `λa.λb. a`. -/
def pickA {s : Sig} : Value s := .lam .top (.val (.lam .top (.ref (.there .here) .id)) .id)
/-- `λa.λb. b`. -/
def pickB {s : Sig} : Value s := .lam .top (.val (.lam .top (.ref .here .id)) .id)

def trueRec {s : Sig} : Value s := .obj (.trm lpick (.val pickA .id))
def falseRec {s : Sig} : Value s := .obj (.trm lpick (.val pickB .id))

/-- Signature of the module's definitions: `[z]`. -/
abbrev SZ : Sig := ([],x)

/-- `tt = λ(u:⊤). let t = ν(t:R){pick = λa.λb.a} in t ▹ c_in`. -/
def ttM : Tm SZ :=
  .val (.lam .top (.let (.val trueRec .unfold) (.ref .here (cin (.there (.there .here)))))) .id

def ffM : Tm SZ :=
  .val (.lam .top (.let (.val falseRec .unfold) (.ref .here (cin (.there (.there .here)))))) .id

/-- `pick` of `not c`, in `[z, c, n, a, b]`: `let p = c.pick in let q = p b in q a`. -/
def notPick : Tm (((((SZ,x),x),x),x)) :=
  .let (.proj (.there (.there (.there .here))) (cout (.there (.there (.there (.there .here))))) lpick)
    (.let (.app .here .id (.there .here) .id)
      (.app .here .id (.there (.there (.there .here))) .id))

def notRec : Value (SZ,x) :=
  .obj (.trm lpick (.val (.lam .top (.val (.lam .top notPick) .id)) .id))

/-- `not = λ(c:z.B). let n = ν(n:R){…} in n ▹ c_in`. -/
def notM : Tm SZ :=
  .val (.lam (selB .here)
    (.let (.val notRec .unfold) (.ref .here (cin (.there (.there .here)))))) .id

/-- `pick` of `and c d`, in `[z, c, d, r, a, b]`:
`let p1 = d.pick in let p2 = p1 a in let p3 = p2 b in
 let p4 = c.pick in let p5 = p4 p3 in p5 b`. -/
def andPick : Tm ((((((SZ,x),x),x),x),x)) :=
  -- [z c d r a b]
  .let (.proj (.there (.there (.there .here))) (cout (.there (.there (.there (.there (.there .here)))))) lpick)
  -- [z c d r a b p1]
  (.let (.app .here .id (.there (.there .here)) .id)
  -- [z c d r a b p1 p2]
  (.let (.app .here .id (.there (.there .here)) .id)
  -- [z c d r a b p1 p2 p3]
  (.let (.proj (.there (.there (.there (.there (.there (.there (.there .here)))))))
          (cout (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))) lpick)
  -- [z c d r a b p1 p2 p3 p4]
  (.let (.app .here .id (.there .here) .id)
  -- [z c d r a b p1 p2 p3 p4 p5]
  (.app .here .id (.there (.there (.there (.there (.there .here))))) .id)))))

def andRec : Value ((SZ,x),x) :=
  .obj (.trm lpick (.val (.lam .top (.val (.lam .top andPick) .id)) .id))

/-- `and = λ(c:z.B). λ(d:z.B). let r = ν(r:R){…} in r ▹ c_in`. -/
def andM : Tm SZ :=
  .val (.lam (selB .here)
    (.val (.lam (selB (.there .here))
      (.let (.val andRec .unfold) (.ref .here (cin (.there (.there (.there .here))))))) .id)) .id

def boolMod : Value [] :=
  .obj (.and (.typ LB (.and (selB .here) R))
    (.and (.trm ltt ttM) (.and (.trm lff ffM) (.and (.trm lnot notM) (.trm land andM)))))

/-! ## Typing the module -/

/-- The context of the module's definitions: the bare self `z : μ(ModBody)`. -/
abbrev ΓZ : Ctx SZ := Ctx.nil.cons (.mu ModBody) true

theorem pickA_typed {Γ : Ctx s} : Typed Γ (.val (pickA (s := s)) (.all .top (.all .top .top))) :=
  .lam (.val (.lam (.ref .id)) .id)

theorem pickB_typed {Γ : Ctx s} : Typed Γ (.val (pickB (s := s)) (.all .top (.all .top .top))) :=
  .lam (.val (.lam (.ref .id)) .id)

theorem trueRec_typed {Γ : Ctx s} : Typed Γ (.val (trueRec (s := s)) (.mu R)) :=
  .obj (.dtrm (.val pickA_typed .id))

theorem falseRec_typed {Γ : Ctx s} : Typed Γ (.val (falseRec (s := s)) (.mu R)) :=
  .obj (.dtrm (.val pickB_typed .id))

theorem ttM_typed : Typed ΓZ (.tm ttM (.all .top (selB (.there .here)))) := by
  refine .val (.lam (.let (T := R) (.val trueRec_typed .unfold) ?_)) .id
  exact .ref (cin_typed _ rfl rfl ⟨_, rfl⟩)

theorem ffM_typed : Typed ΓZ (.tm ffM (.all .top (selB (.there .here)))) := by
  refine .val (.lam (.let (T := R) (.val falseRec_typed .unfold) ?_)) .id
  exact .ref (cin_typed _ rfl rfl ⟨_, rfl⟩)

theorem notPick_typed :
    Typed ((((ΓZ.cons (selB .here) false).cons (.mu R) true).cons .top false).cons .top false)
      (.tm notPick .top) := by
  refine .let (T := .all .top (.all .top .top)) (.proj (cout_typed rfl ⟨_, rfl⟩ rfl)) ?_
  refine .let (T := .all .top .top) (appE .id .id rfl) ?_
  exact appE .id .id rfl

theorem notM_typed : Typed ΓZ (.tm notM (.all (selB .here) (selB (.there .here)))) := by
  refine .val (.lam (.let (T := R) (.val (.obj (.dtrm (.val (.lam (.val (.lam notPick_typed) .id))
    .id))) .unfold) ?_)) .id
  exact .ref (cin_typed _ rfl rfl ⟨_, rfl⟩)

theorem andPick_typed :
    Typed (((((ΓZ.cons (selB .here) false).cons (selB (.there .here)) false).cons (.mu R) true).cons
      .top false).cons .top false) (.tm andPick .top) := by
  refine .let (T := .all .top (.all .top .top)) (.proj (cout_typed rfl ⟨_, rfl⟩ rfl)) ?_
  refine .let (T := .all .top .top) (appE .id .id rfl) ?_
  refine .let (T := .top) (appE .id .id rfl) ?_
  refine .let (T := .all .top (.all .top .top)) (.proj (cout_typed rfl ⟨_, rfl⟩ rfl)) ?_
  refine .let (T := .all .top .top) (appE .id .id rfl) ?_
  exact appE .id .id rfl

theorem andM_typed :
    Typed ΓZ (.tm andM (.all (selB .here) (.all (selB (.there .here)) (selB (.there (.there .here)))))) := by
  refine .val (.lam (.val (.lam (.let (T := R)
    (.val (.obj (.dtrm (.val (.lam (.val (.lam andPick_typed) .id)) .id))) .unfold) ?_)) .id)) .id
  exact .ref (cin_typed _ rfl rfl ⟨_, rfl⟩)

theorem boolMod_typed : Typed Ctx.nil (.val boolMod (.mu ModBody)) := by
  refine .obj (.dand .dtyp (.dand (.dtrm ttM_typed) (.dand (.dtrm ffM_typed)
    (.dand (.dtrm notM_typed) (.dtrm andM_typed) (by decide)) (by decide)) (by decide)) (by decide))

theorem c_pub_typed :
    CoTy ΓZ CoEnv.empty (some .here) c_pub (.mu ModBody) (.mu PubBody) := by
  refine .seq .unfold (.seq (.pair ?_ (.andR .id)) (.fold (T := PubBody)))
  exact .andL (.typ (.pair (cin_typed _ rfl rfl ⟨_, rfl⟩) .id) (.andR .id))

/-- The packaged module `M ▹ c_pub : Pub`. -/
theorem modPub_typed : Typed Ctx.nil (.tm (.val boolMod c_pub) (.mu PubBody)) :=
  .val boolMod_typed c_pub_typed

/-! ## Clients over `Pub` only

`client res`, in ANF, with `x : Pub` (coerced by `c_pub` at allocation):
```
let x  = M ▹ c_pub
let a  = λ(u:⊤).u        let b = λ(u:⊤).u            -- two fresh objects
let t  = x.tt a          let f = x.ff a
let nf = x.not f
let g  = x.and nf        let r = g res               -- res ∈ {t, f}
let p  = r.pick          let pa = p a   in pa b
```
`res = t` computes `(and (not ff) tt).pick a b` and must return `a`;
`res = f` computes `(and (not ff) ff).pick a b` and must return `b`.
-/

def idLam {s : Sig} : Value s := .lam .top (.ref .here .id)

/-- Signature after `x a b t ffm f notm nf andm` (newest first: `andm = .here`). -/
abbrev SC : Sig := (((((((((([],x),x),x),x),x),x),x),x),x),x)

/-- Client tail, in `[x a b ttm t ffm f notm nf andm]`, given the argument `res` of `g`
(`res` lives in `[x a b ttm t ffm f notm nf andm g]`). -/
def tailOf (res : BVar (SC,x) .var) : Tm SC :=
  -- [.. andm]
  .let (.app .here .id (.there .here) .id)
  -- [.. andm g]   r = g res
  (.let (.app .here .id res .id)
  -- [.. g r]      p = r.pick   (x = there^11 here)
  (.let (.proj .here (.up (.there (.there (.there (.there (.there (.there (.there (.there (.there
      (.there (.there .here))))))))))) LB kB) lpick)
  -- [.. r p]      pa = p a     (a = there^11 here)
  (.let (.app .here .id (.there (.there (.there (.there (.there (.there (.there (.there (.there
      (.there (.there .here))))))))))) .top)
  -- [.. p pa]     pa b         (b = there^11 here)
  (.app .here .id (.there (.there (.there (.there (.there (.there (.there (.there (.there
      (.there (.there .here))))))))))) .top))))

def client (res : BVar (SC,x) .var) : Tm [] :=
  .let (.val boolMod c_pub)                                   -- [x]
  (.let (.val idLam .id)                                      -- [x a]
  (.let (.val idLam .id)                                      -- [x a b]
  (.let (.proj (.there (.there .here)) kTT ltt)               -- [x a b ttm]
  (.let (.app .here .id (.there (.there .here)) .top)         -- [x a b ttm t]
  (.let (.proj (.there (.there (.there (.there .here)))) kFF lff)          -- [.. t ffm]
  (.let (.app .here .id (.there (.there (.there (.there (.there .here))))) .top)  -- [.. ffm f]
  (.let (.proj (.there (.there (.there (.there (.there (.there .here)))))) kNOT lnot) -- [.. f notm]
  (.let (.app .here .id (.there .here) .id)                   -- [.. notm nf]
  (.let (.proj (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))) kAND land)
                                                              -- [.. nf andm]
  (tailOf res))))))))))

/-- In `[x a b ttm t ffm f notm nf andm g]`: `t`. -/
abbrev resT : BVar (SC,x) .var := .there (.there (.there (.there (.there (.there .here)))))
/-- In `[x a b ttm t ffm f notm nf andm g]`: `f`. -/
abbrev resF : BVar (SC,x) .var := .there (.there (.there (.there .here)))

/-- `(and (not ff) tt).pick a b`. -/
def progA : Tm [] := client resT
/-- `(and (not ff) ff).pick a b`. -/
def progB : Tm [] := client resF

/-! ### Typing the clients -/

theorem progA_typed : Typed Ctx.nil (.tm progA .top) := by
  refine .let (T := .mu PubBody) (.val boolMod_typed c_pub_typed) ?_
  refine .let (.val (.lam (.ref .id)) .id) ?_
  refine .let (.val (.lam (.ref .id)) .id) ?_
  refine .let (.proj (.seq .unfold (.andR (.andL .id)))) ?_
  refine .let (appE .id .top rfl) ?_
  refine .let (.proj (.seq .unfold (.andR (.andR (.andL .id))))) ?_
  refine .let (appE .id .top rfl) ?_
  refine .let (.proj (.seq .unfold (.andR (.andR (.andR (.andL .id)))))) ?_
  refine .let (appE .id .id rfl) ?_
  refine .let (.proj (.seq .unfold (.andR (.andR (.andR (.andR .id)))))) ?_
  refine .let (appE .id .id rfl) ?_
  refine .let (appE .id .id rfl) ?_
  refine .let (.proj (.up (.seq .unfold (.andL .id)))) ?_
  refine .let (appE .id .top rfl) ?_
  exact appE .id .top rfl

theorem progB_typed : Typed Ctx.nil (.tm progB .top) := by
  refine .let (T := .mu PubBody) (.val boolMod_typed c_pub_typed) ?_
  refine .let (.val (.lam (.ref .id)) .id) ?_
  refine .let (.val (.lam (.ref .id)) .id) ?_
  refine .let (.proj (.seq .unfold (.andR (.andL .id)))) ?_
  refine .let (appE .id .top rfl) ?_
  refine .let (.proj (.seq .unfold (.andR (.andR (.andL .id))))) ?_
  refine .let (appE .id .top rfl) ?_
  refine .let (.proj (.seq .unfold (.andR (.andR (.andR (.andL .id)))))) ?_
  refine .let (appE .id .id rfl) ?_
  refine .let (.proj (.seq .unfold (.andR (.andR (.andR (.andR .id)))))) ?_
  refine .let (appE .id .id rfl) ?_
  refine .let (appE .id .id rfl) ?_
  refine .let (.proj (.up (.seq .unfold (.andL .id)))) ?_
  refine .let (appE .id .top rfl) ?_
  exact appE .id .top rfl

theorem progA_safe {s : Sig} {st : State s}
    (hs : MSteps (⟨.nil, [], .tm progA⟩ : State []) st) :
    st.Final ∨ ∃ (s' : Sig) (st' : State s'), MStep st st' :=
  safety progA_typed hs

theorem progB_safe {s : Sig} {st : State s}
    (hs : MSteps (⟨.nil, [], .tm progB⟩ : State []) st) :
    st.Final ∨ ∃ (s' : Sig) (st' : State s'), MStep st st' :=
  safety progB_typed hs

/-- The deliverable names: `prog` is the client that must return `a`. -/
abbrev prog : Tm [] := progA

theorem prog_typed : Typed Ctx.nil (.tm prog .top) := progA_typed

theorem prog_safe {s : Sig} {st : State s}
    (hs : MSteps (⟨.nil, [], .tm prog⟩ : State []) st) :
    st.Final ∨ ∃ (s' : Sig) (st' : State s'), MStep st st' :=
  safety prog_typed hs

/-! ## Running the clients -/

def initA : State [] := ⟨.nil, [], .tm progA⟩
def initB : State [] := ⟨.nil, [], .tm progB⟩

/-- Each client takes exactly 660 machine steps (fuel `10000` is not exhausted). -/
theorem progA_steps : State.steps 10000 initA = 660 := by decide +kernel
theorem progB_steps : State.steps 10000 initB = 660 := by decide +kernel

/-- Allocation order: `x` = 0 (the module), `a` = 1, `b` = 2. -/
theorem progA_returns_a :
    ∃ (s' : Sig) (st : State s'), MSteps initA st ∧ st.Final ∧
      ∃ y c, st.t = .tm (.ref y c) ∧ y.fromBottom = 1 := by
  have h : (State.run 660 initA).2.returnsLoc 1 = true := by decide +kernel
  exact ⟨_, _, State.run_sound 660 initA, State.returnsLoc_sound h⟩

theorem progB_returns_b :
    ∃ (s' : Sig) (st : State s'), MSteps initB st ∧ st.Final ∧
      ∃ y c, st.t = .tm (.ref y c) ∧ y.fromBottom = 2 := by
  have h : (State.run 660 initB).2.returnsLoc 2 = true := by decide +kernel
  exact ⟨_, _, State.run_sound 660 initB, State.returnsLoc_sound h⟩

/-- The run test tells the clients apart: `progA` does not return `b`, `progB` does not return `a`. -/
theorem progA_not_b : (State.run 660 initA).2.returnsLoc 2 = false := by decide +kernel
theorem progB_not_a : (State.run 660 initB).2.returnsLoc 1 = false := by decide +kernel

end BoolModule

end CoDotFix

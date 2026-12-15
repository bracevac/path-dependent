import Coercions.Direct.Archive.CoDotFix.Machine
import Coercions.Direct.Archive.CoDotFix.Elab

/-!
# Worked cyclic-type examples in `CoDotFix` (Tier 1)

1. **`ChurchBool`:** `type B = z.B ∧ R` (direct `CoTy` + source `SubFix` elaboration + concrete `Steps` runs + blocked `λ(w)` counterexample).
2. **`ChurchBoolProg`:** closed well-typed Church Boolean module & client program on the abstract machine (`prog_typed`, `prog_safe`).
3. **`MutualObjects`:** mutually recursive type members across two bare objects (`type A = y.B ∧ R; type B = x.A ∧ R`) via nested single `fix`.
4. **`ContravariantCycle`:** contravariant recursive type (`type A = z.A → ⊥`) guarded by `all`.
-/

namespace CoDotFix

open FCdot (Kind Sig BVar Rename Label)
open DotMNF (Ty Path)

/-! ## 1. Church Booleans (`type B = z.B ∧ R`) -/

namespace ChurchBool

abbrev LB : Label := .typ 0
abbrev lpick : Label := .trm 0
abbrev ltt : Label := .trm 1

abbrev R {s : Sig} : Ty s := .fld lpick (.all .top (.all .top .top))

abbrev zB {s : Sig} : Ty (s,x) := .sel (.var .here) LB
abbrev ModBody {s : Sig} : Ty (s,x) :=
  .and (.typ LB (.and zB R) (.and zB R)) (.fld ltt (.all .top (.sel (.var (.there .here)) LB)))

abbrev PubBody {s : Sig} : Ty (s,x) :=
  .and (.typ LB R R) (.fld ltt (.all .top (.sel (.var (.there .here)) LB)))

abbrev S1 : Sig := ([],x)
abbrev S2 : Sig := (S1,x)

def Γ1 : Ctx S1 where
  lookup := fun _ => .mu ModBody
  bare := fun _ => true

def Γ2 : Ctx S2 := Γ1.cons R true

abbrev x1 : BVar S1 .var := .here
abbrev x2 : BVar S2 .var := .there .here
abbrev r2 : BVar S2 .var := .here

def kB1 : Co S1 0 := .seq .unfold (.andL .id)
def kB2 : Co S2 0 := kB1.weaken

/-- Recursive coercion `c_in : R ↝ x.B`. -/
def c_in1 : Co S1 0 := .fix (.seq (.pair (.cvar 0) .id) (.down x1 LB (.seq .unfold (.andL .id))))
def c_in2 : Co S2 0 := c_in1.weaken

theorem c_in1_typed : CoTy Γ1 CoEnv.empty none c_in1 R (.sel (.var x1) LB) := by
  refine .fix (o' := none) rfl ?_ (.inl rfl)
  refine .seq (.pair (.cvar rfl (.inl rfl)) .id) ?_
  exact .down (.seq .unfold (.andL .id))

/-- The exact same `R <: x.B` proved in later-free source subtyping `SubFix` (3 lines!). -/
theorem c_in1_source : SubFix .free Γ1 CoEnv.empty none R (.sel (.var x1) LB) := by
  refine .fix (o' := none) ?_ (.inl rfl)
  refine .seq (.pair (.cvar (i := (0 : Fin 1)) (by decide) rfl (.inl rfl)) .id) ?_
  exact .downPure rfl (.seq .unfold (.andL .id))

/-- Packaging coercion `c_pub : μ(z. ModBody) ↝ μ(z. PubBody)` at bare `x`. -/
def c_pub : Co S1 0 :=
  .seq .unfold
    (.seq (.pair (.andL (.typ LB (.pair c_in1 .id) (.andR .id))) (.andR .id)) .fold)

theorem c_pub_typed : CoTy Γ1 CoEnv.empty (some x1) c_pub (.mu ModBody) (.mu PubBody) := by
  refine .seq .unfold (.seq (.pair ?_ (.andR .id)) (.fold (T := PubBody)))
  refine .andL (.typ ?_ (.andR .id))
  exact .pair c_in1_typed .id

abbrev D2 : BVar S2 .var → Label → Prop := fun y A => y = x2 ∧ A = LB

theorem run_inject :
    Steps D2 (.app (.ret ⟨r2, []⟩) c_in2) (.ret ⟨r2, [.pair c_in2 .id]⟩) := by
  refine .step (.fix rfl) ?_
  refine .step .seq ?_
  refine .step (.appCtx .pair) ?_
  refine .step .downStart ?_
  refine .step (.downEv .seq) ?_
  refine .step (.downEv (.appCtx .unfold)) ?_
  refine .step (.downEv (.andLOther (fun _ _ _ h => nomatch h))) ?_
  refine .step (.downEv .id) ?_
  exact .step (.downObj ⟨rfl, rfl⟩) .refl

theorem run_project :
    Steps D2 (.app (.ret ⟨r2, [.pair c_in2 .id]⟩) (.seq (.up x2 LB kB2) (.andR .id)))
      (.ret ⟨r2, []⟩) := by
  refine .step .seq ?_
  refine .step (.appCtx .upStart) ?_
  refine .step (.appCtx (.upEv .seq)) ?_
  refine .step (.appCtx (.upEv (.appCtx .unfold))) ?_
  refine .step (.appCtx (.upEv (.andLOther (fun _ _ _ h => nomatch h)))) ?_
  refine .step (.appCtx (.upEv .id)) ?_
  refine .step (.appCtx (.upObj ⟨rfl, rfl⟩ (fun _ _ h => nomatch h))) ?_
  refine .step .andRPair ?_
  refine .step (.appCtx .id) ?_
  exact .step .id .refl

theorem run_via_pub :
    Steps D2
      (.down (.ret ⟨r2, []⟩) LB (.ret ⟨x2, [.typ LB (.pair c_in2 .id) (.andR .id)]⟩))
      (.ret ⟨r2, [.pair c_in2 .id]⟩) := by
  refine .step .downTyp ?_
  refine .step (.downSubj .pair) ?_
  exact .step (.downObj ⟨rfl, rfl⟩) .refl

/-- Section 6 counterexample (`λ(w)` + `down w B id` inside `fix`) is statically rejected. -/
theorem counterexample_blocked :
    ProdSpine (Γ1.cons R false).bare (.seq (.pair (.cvar (0 : Fin 1)) .id) (.down .here LB .id)) = false :=
  rfl

end ChurchBool

/-! ## 2. Closed Church Boolean program on the abstract machine -/

namespace ChurchBoolProg

open ChurchBool (LB lpick ltt R zB ModBody PubBody c_in1 c_pub)

def pickTrue {s : Sig} : Value s :=
  .lam .top (.val (.lam .top (.ref (.there .here) .id)) .id)

def trueRec {s : Sig} : Value s :=
  .obj (.trm lpick (.val pickTrue .id))

def boolObj : Value [] :=
  .obj (.and (.typ LB (.and zB R))
    (.trm ltt (.val (.lam .top
      (.let (.val trueRec .unfold)
        (.ref .here (c_in1.weaken.weaken)))) .id)))

def prog : Tm [] :=
  .let (.val boolObj c_pub)
    (.let (.val (.lam .top (.ref .here .id)) .id)
      (.let (.proj (.there .here) (.seq .unfold (.andR .id)) ltt)
        (.let (.app .here .id (.there .here) .top)
          (.proj .here (.up (.there (.there (.there .here))) LB (.seq .unfold (.andL .id))) lpick))))

theorem pickTrue_typed {Γ : Ctx s} :
    Typed Γ (.val (pickTrue (s := s)) (.all .top (.all .top .top))) := by
  refine .lam (.val (.lam (.ref .id)) .id)

theorem trueRec_typed {Γ : Ctx s} :
    Typed Γ (.val (trueRec (s := s)) (.mu R)) := by
  exact .obj (.dtrm (.val pickTrue_typed .id))

theorem boolObj_typed : Typed Ctx.nil (.val boolObj (.mu ModBody)) := by
  refine .obj (.dand .dtyp (.dtrm ?_) (by decide))
  refine .val (.lam (.let (T := R) (.val trueRec_typed .unfold) ?_)) .id
  have hcin : CoTy ((Ctx.nil.cons (.mu ModBody) true).cons .top false |>.cons R false)
      CoEnv.empty none c_in1.weaken.weaken R (.sel (.var (.there (.there .here))) LB) := by
    have h1 := ChurchBool.c_in1_typed.rename0
      (Γ2 := (Ctx.nil.cons (.mu ModBody) true).cons .top false) (ρ := Rename.succ)
      (fun x => by cases x with | here => rfl | there y => nomatch y)
      (fun x _ => by cases x with | here => rfl | there y => nomatch y)
    exact h1.rename0
      (Γ2 := ((Ctx.nil.cons (.mu ModBody) true).cons .top false).cons R false) (ρ := Rename.succ)
      (fun _ => rfl) (fun _ hx => hx)
  exact .ref (hcin.anySubject (some .here))

theorem prog_typed : Typed Ctx.nil (.tm prog (.all .top (.all .top .top))) := by
  refine .let (T := .mu PubBody) (.val boolObj_typed ?_) ?_
  · refine .seq .unfold (.seq (.pair ?_ (.andR .id)) (.fold (T := PubBody)))
    refine .andL (.typ (.pair ?_ .id) (.andR .id))
    refine .fix (o' := none) rfl ?_ (.inl rfl)
    refine .seq (.pair (.cvar rfl (.inl rfl)) .id) (.down (.seq .unfold (.andL .id)))
  · refine .let (.val (.lam (.ref .id)) .id) ?_
    refine .let (.proj (.seq .unfold (.andR .id))) ?_
    refine .let (.app .id .top) ?_
    refine .proj (.up (.seq .unfold (.andL .id)))

theorem prog_safe {s : Sig} {st : State s}
    (hs : MSteps (⟨.nil, [], .tm prog⟩ : State []) st) :
    st.Final ∨ ∃ (s' : Sig) (st' : State s'), MStep st st' :=
  safety prog_typed hs

end ChurchBoolProg

/-! ## 3. Mutual recursion across two bare objects (`A = y.B ∧ R; B = x.A ∧ R`) -/

namespace MutualObjects

abbrev LA : Label := .typ 0
abbrev LB : Label := .typ 1
abbrev R {s : Sig} : Ty s := .top

abbrev S2 : Sig := (([],x),x)
abbrev x : BVar S2 .var := .there .here
abbrev y : BVar S2 .var := .here

abbrev TA : Ty S2 := .typ LA (.and (.sel (.var y) LB) R) (.and (.sel (.var y) LB) R)
abbrev TB : Ty S2 := .typ LB (.and (.sel (.var x) LA) R) (.and (.sel (.var x) LA) R)

def Γ : Ctx S2 where
  lookup
    | .here => TB
    | .there .here => TA
  bare _ := true

/-- Mutual recursion via nested/unrolled single `fix`, with zero allocation-depth order! -/
def c_A : Co S2 0 :=
  .fix (.seq (.pair (.seq (.pair (.cvar 0) .id) (.down y LB .id)) .id) (.down x LA .id))

def c_B : Co S2 0 :=
  .seq (.pair c_A .id) (.down y LB .id)

theorem c_A_typed : CoTy Γ CoEnv.empty none c_A R (.sel (.var x) LA) := by
  refine .fix (o' := none) rfl ?_ (.inl rfl)
  refine .seq (.pair (.seq (.pair (.cvar rfl (.inl rfl)) .id) (.down .id)) .id) (.down .id)

theorem c_B_typed : CoTy Γ CoEnv.empty none c_B R (.sel (.var y) LB) :=
  .seq (.pair c_A_typed .id) (.down .id)

end MutualObjects

/-! ## 4. Contravariant cycle (`type A = z.A → ⊥`) guarded by `all` -/

namespace ContravariantCycle

abbrev LA : Label := .typ 0
abbrev S1 : Sig := ([],x)
abbrev x : BVar S1 .var := .here

abbrev ABody : Ty (S1,x) :=
  .typ LA (.all (.sel (.var .here) LA) .bot) (.all (.sel (.var .here) LA) .bot)

def Γ : Ctx S1 where
  lookup _ := .mu ABody
  bare _ := true

/-- The Tier 1 coercion: `up` on the spine of the `fix`. -/
def c_self_body : Co S1 1 := .seq (.up x LA .unfold) (.seq (.all (.cvar 0) .id) (.down x LA .unfold))
def c_self : Co S1 0 := .fix c_self_body

/-- **Tier 2 rejects it**: `up` is an eliminator (it may unseal), so it is not allowed on a spine. -/
theorem c_self_rejected : ProdSpine Γ.bare c_self_body = false := rfl

/-- The same type `x.A <: x.A` in Tier 2: the `fix` moves under the `all`, so both `up`s sit inside
`all` (not on a spine) and the outer `up` is outside every `fix`. -/
def e_arrow_body : Co S1 1 :=
  .all (.seq (.up x LA .unfold) (.seq (.cvar 0) (.down x LA .unfold))) .id
def e_arrow : Co S1 0 := .fix e_arrow_body
def c_self2 : Co S1 0 := .seq (.up x LA .unfold) (.seq e_arrow (.down x LA .unfold))

theorem c_self2_typed :
    CoTy Γ CoEnv.empty none c_self2 (.sel (.var x) LA) (.sel (.var x) LA) := by
  refine .seq (.up .unfold) (.seq ?_ (.down .unfold))
  refine .fix (o' := none) rfl ?_ (.inl rfl)
  exact .all (.seq (.up .unfold) (.seq (.cvar rfl (.inl rfl)) (.down .unfold))) .id

/-- Entering `x.A` from `x.A → ⊥` needs no `fix` at all. -/
theorem enter_A :
    CoTy Γ CoEnv.empty none (.down x LA .unfold)
      (.all (.sel (.var x) LA) .bot) (.sel (.var x) LA) :=
  .down .unfold

end ContravariantCycle

end CoDotFix

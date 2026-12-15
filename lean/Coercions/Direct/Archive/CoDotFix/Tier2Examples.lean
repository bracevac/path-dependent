import Coercions.Direct.Archive.CoDotFix.Run

/-!
# Tier 2 examples: unguarded cycles through `boxDown`

1. `SelfAlias`: `type A = z.A`. The injection `c_in = fix α. boxDown x A k α : ⊤ ↝ x.A` is
   accepted by `ProdSpine`; the export `c_pub : μ(z. {A : z.A..z.A}) ↝ μ(z. {A : ⊤..⊤})` is
   typed; the module packaged with it is typed as a value. A coercion `⊤ ↝ p.A ↝ ⊤` through
   the public interface is typed (`EvTy`) and evaluated on a concrete store: it exercises
   `boxStart`, `boxObj`, `downTyp`, `upTyp`, `upSeal`, `fix` and the wrapper-clearing `top`,
   and ends at the raw view.
2. `AliasChain`: `type A1 = z.A2; type A2 = z.A1` (one object, since DOT-MNF cannot let an
   earlier object mention a later one). A view sealed at `x.A2` is moved down into `x.A1`, and
   `up` on `x.A1` takes `upObj` (the seal is for `x.A2`, not `x.A1`), then `up` on `x.A2`
   unseals it. The run shows that a seal for a different `(y, A)` does not block `up`.

Observation (no theorem): in a closed program a value of type `p.A` with `A = z.A` can only be
used at `⊤`, its only upper bound, so the machine never has to evaluate a coercion into or
out of `p.A`. The evaluation runs below are therefore at the level of `Step` on a store.
-/

namespace CoDotFix

open FCdot (Kind Sig BVar Rename Label)
open DotMNF (Ty Path)

namespace SelfAlias

abbrev LA : Label := .typ 0
abbrev LB : Label := .typ 1

/-- The object `ν(z){ type A = z.A }`, its type `μ(z. {A : z.A..z.A})`, its public type. -/
abbrev TX {s : Sig} : Ty (s,x) := .typ LA (.sel (.var .here) LA) (.sel (.var .here) LA)
abbrev TP {s : Sig} : Ty (s,x) := .typ LA .top .top
def xObj {s : Sig} : Value s := .obj (.typ LA (.sel (.var .here) LA))

/-- Some other object, the value we push through `p.A`. -/
abbrev TO {s : Sig} : Ty (s,x) := .typ LB .top .top
def oObj {s : Sig} : Value s := .obj (.typ LB .top)

theorem xObj_typed {Γ : Ctx s} : Typed Γ (.val (xObj (s := s)) (.mu TX)) := .obj .dtyp
theorem oObj_typed {Γ : Ctx s} : Typed Γ (.val (oObj (s := s)) (.mu TO)) := .obj .dtyp

/-! ### Coercions at a bare `x : μ(z. {A : z.A..z.A})` -/

section coercions

variable {s : Sig} (Γ : Ctx s) (x : BVar s .var)

abbrev xA : Ty s := .sel (.var x) LA

/-- `c_in = fix α. boxDown x A unfold α : ⊤ ↝ x.A` -/
def cinBody : Co s 1 := .boxDown x LA .unfold (.cvar 0)
def cin : Co s 0 := .fix (cinBody x)

theorem cin_prod (hb : Γ.bare x = true) : ProdSpine Γ.bare (cinBody x) = true := by
  simp [ProdSpine, ProdPair, PureK, cinBody, hb]

theorem cin_typed (hb : Γ.bare x = true) (hl : Γ.lookup x = .mu TX) {o} :
    CoTy Γ CoEnv.empty o (cin x) .top (xA x) := by
  refine .fix (o' := none) (cin_prod Γ x hb) ?_ (.inl rfl)
  refine .boxDown (S := xA x) (T := xA x) ?_ (.cvar rfl (.inl rfl))
  rw [hl]; exact .unfold

/-- `c_pub = unfold ; typ A c_in top ; fold : μ(z. {A : z.A..z.A}) ↝ μ(z. {A : ⊤..⊤})` -/
def cpub : Co s 0 := .seq .unfold (.seq (.typ LA (cin x) .top) .fold)

theorem cpub_typed (hb : Γ.bare x = true) (hl : Γ.lookup x = .mu TX) :
    CoTy Γ CoEnv.empty (some x) (cpub x) (.mu TX) (.mu TP) :=
  .seq .unfold (.seq (.typ (cin_typed Γ x hb hl) .top) (.fold (T := TP)))

end coercions

/-- Tier 1 has no lazy `down`: the Tier 1 shape of `c_in` (`fix α. α ; down x A unfold`) puts
`cvar` on the spine and is rejected by the Tier 2 (and Tier 1) `ProdSpine`. -/
theorem cin_tier1_shape_rejected {Γ : Ctx s} {x : BVar s .var} :
    ProdSpine Γ.bare (.seq (.cvar 0) (.down x LA .unfold) : Co s 1) = false := rfl

/-- The module packaged at its public type, as a term in the empty context. -/
theorem module_typed : Typed Ctx.nil (.tm (.val xObj (cpub .here)) (.mu TP)) :=
  .val xObj_typed (cpub_typed _ .here rfl rfl)

/-! ### A store with `x` and `o`, and a coercion through the public `p.A` -/

abbrev S2 : Sig := (([],x),x)
abbrev x : BVar S2 .var := .there .here
abbrev o : BVar S2 .var := .here

def σ : Store S2 := .cons (.cons .nil xObj) oObj

def Γ : Ctx S2 := (Ctx.nil.cons (.mu TX) true).cons (.mu TO) true

theorem σ_typed : StoreTy σ Γ := .cons (.cons .nil xObj_typed) oObj_typed

theorem hx : Γ.lookup x = .mu TX := rfl
theorem hb : Γ.bare x = true := rfl

/-- The public evidence for `p.A`, as it arrives at the location `x` after substituting the
let-bound `p := x ▷ c_pub`: `c_pub ; unfold : Γ(x) ↝ {A : ⊤..⊤}`. -/
def kp : Co S2 0 := .seq (cpub x) .unfold

theorem kp_typed : CoTy Γ CoEnv.empty (some x) kp (Γ.lookup x) (.typ LA .top .top) := by
  rw [hx]; exact .seq (cpub_typed Γ x hb hx) .unfold

/-- `⊤ ↝ p.A ↝ ⊤`, starting from `o`. -/
def client : Co S2 0 := .seq .top (.seq (.down x LA kp) (.up x LA kp))

def E : Ev S2 := .app (.ret ⟨o, []⟩) client

theorem E_typed : EvTy Γ E .top :=
  .app (.ret (.self .refl)) (.seq .top (.seq (.down kp_typed) (.up kp_typed)))

/-- The run ends at the raw view of `o`. -/
theorem E_runs : (Ev.run σ 100 E).isRawAt o = true := by decide +kernel

theorem E_nsteps : Ev.nsteps σ 100 E = 32 := by decide +kernel


theorem E_eval : Steps σ.Defines E (.ret ⟨o, []⟩) := by
  have h := Ev.run_sound σ 100 E
  rwa [Ev.isRawAt_sound E_runs] at h

/-- Along the way the view of `o` is sealed at `x.A` (after the `down`). -/
def E_mid : Ev S2 := .app (.ret ⟨o, []⟩) (.seq .top (.down x LA kp))

theorem E_mid_sealed :
    Ev.run σ 100 E_mid = .ret ⟨o, [.sealed x LA (cin x)]⟩ := rfl

end SelfAlias

namespace AliasChain

abbrev LA1 : Label := .typ 0
abbrev LA2 : Label := .typ 1
abbrev LB : Label := .typ 2

/-- `ν(z){ type A1 = z.A2; type A2 = z.A1 }` -/
abbrev TX {s : Sig} : Ty (s,x) :=
  .and (.typ LA1 (.sel (.var .here) LA2) (.sel (.var .here) LA2))
    (.typ LA2 (.sel (.var .here) LA1) (.sel (.var .here) LA1))
def xObj {s : Sig} : Value s :=
  .obj (.and (.typ LA1 (.sel (.var .here) LA2)) (.typ LA2 (.sel (.var .here) LA1)))

abbrev TO {s : Sig} : Ty (s,x) := .typ LB .top .top
def oObj {s : Sig} : Value s := .obj (.typ LB .top)

theorem xObj_typed {Γ : Ctx s} : Typed Γ (.val (xObj (s := s)) (.mu TX)) :=
  .obj (.dand .dtyp .dtyp (fun ℓ h1 h2 => by
    simp only [Defs.labels, List.mem_singleton] at h1 h2; rw [h1] at h2; cases h2))
theorem oObj_typed {Γ : Ctx s} : Typed Γ (.val (oObj (s := s)) (.mu TO)) := .obj .dtyp

abbrev S2 : Sig := (([],x),x)
abbrev x : BVar S2 .var := .there .here
abbrev o : BVar S2 .var := .here

def σ : Store S2 := .cons (.cons .nil xObj) oObj
def Γ : Ctx S2 := (Ctx.nil.cons (.mu TX) true).cons (.mu TO) true

theorem σ_typed : StoreTy σ Γ := .cons (.cons .nil xObj_typed) oObj_typed

abbrev xA1 : Ty S2 := .sel (.var x) LA1
abbrev xA2 : Ty S2 := .sel (.var x) LA2

def k1 : Co S2 n := .seq .unfold (.andL .id)
def k2 : Co S2 n := .seq .unfold (.andR .id)

theorem k1_typed {Φ : CoEnv S2 n} : CoTy Γ Φ (some x) k1 (Γ.lookup x) (.typ LA1 xA2 xA2) :=
  .seq .unfold (.andL .id)
theorem k2_typed {Φ : CoEnv S2 n} : CoTy Γ Φ (some x) k2 (Γ.lookup x) (.typ LA2 xA1 xA1) :=
  .seq .unfold (.andR .id)

/-- `c_in2 = fix α. boxDown x A2 k2 (boxDown x A1 k1 α) : ⊤ ↝ x.A2` -/
def cinBody : Co S2 1 := .boxDown x LA2 k2 (.boxDown x LA1 k1 (.cvar 0))
def cin2 : Co S2 0 := .fix cinBody

theorem cin2_typed {o'} : CoTy Γ CoEnv.empty o' cin2 .top xA2 :=
  .fix (o' := none) rfl (.boxDown k2_typed (.boxDown k1_typed (.cvar rfl (.inl rfl)))) (.inl rfl)

/-- `c_in2 ; down x A1 ; up x A1 ; up x A2 ; top : ⊤ ↝ ⊤`. -/
def client : Co S2 0 :=
  .seq cin2 (.seq (.down x LA1 k1) (.seq (.up x LA1 k1) (.seq (.up x LA2 k2) .top)))

def E : Ev S2 := .app (.ret ⟨o, []⟩) client

theorem E_typed : EvTy Γ E .top :=
  .app (.ret (.top .refl))
    (.seq cin2_typed (.seq (.down k1_typed) (.seq (.up k1_typed) (.seq (.up k2_typed) .top))))

theorem E_runs : (Ev.run σ 200 E).isRawAt o = true := by decide +kernel

theorem E_nsteps : Ev.nsteps σ 200 E = 36 := by decide +kernel


theorem E_eval : Steps σ.Defines E (.ret ⟨o, []⟩) := by
  have h := Ev.run_sound σ 200 E
  rwa [Ev.isRawAt_sound E_runs] at h

/-- The state where it matters: the view is sealed at `x.A2`, the `up` is on `x.A1`, and the
evidence has returned the raw object. `upSeal` does not apply (different label); `upObj`
does, and keeps the seal. -/
def V : View S2 := ⟨o, [.sealed x LA2 (.boxDown x LA1 k1 cin2)]⟩

theorem up_other_label :
    Ev.step? σ (.up (.ret V) LA1 (.ret ⟨x, []⟩)) = some (.ret V) := rfl

theorem up_same_label :
    Ev.step? σ (.up (.ret V) LA2 (.ret ⟨x, []⟩)) =
      some (.app (.ret ⟨o, []⟩) (.boxDown x LA1 k1 cin2)) := rfl

end AliasChain

end CoDotFix

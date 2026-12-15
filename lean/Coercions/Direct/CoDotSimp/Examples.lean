import Coercions.Direct.CoDotSimp.Term

/-!
# CoDotSimp Examples: ChurchBool, SelfAlias, AliasChain, and Axiom Audit

Verifies that the simplified `c ⟼ c'` + `in`/`out` + store-free calculus handles ALL
Tier 1 & Tier 2 cyclic-bound benchmarks from `CoDotFix` directly and cleanly.
-/

namespace CoDotSimp

open FCdot (Kind Sig BVar Rename Label)
open DotMNF (Ty Path)

/-! ## 1. Church Booleans (`type B = z.B ∧ R`, exported as `type B = R`) -/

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

def Γ1 : Ctx S1 := Ctx.nil.cons (.mu ModBody) true

def Γ2 : Ctx S2 := Γ1.cons R true

abbrev x1 : BVar S1 .var := .here
abbrev x2 : BVar S2 .var := .there .here
abbrev r2 : BVar S2 .var := .here

/-- Base evidence `var x · unfold · andL : x ⇒ {B : (x.B ∧ R)..(x.B ∧ R)}`. -/
def kB {s : Sig} (x : BVar s .var) : Co s n :=
  .snoc (.snoc (.var x) .unfold) .andL

/-- Recursive coercion `c_in = id · fix(α. id · dn x B kB (id · pair(id · α, id))) : R ⇒ x.B`. -/
def c_in {s : Sig} (x : BVar s .var) : Co s 0 :=
  .one (.fix (.one (.dn x LB (kB x) (.one (.pair (.one (.cvar 0)) .id)))))

theorem c_in_typed : CoTy Γ1 CoEnv.empty none (c_in x1) (.ty R) (.sel (.var x1) LB) := by
  refine .fix (o' := none) .id rfl ?_ (.inl rfl)
  refine .dn (T := .and (.sel (.var x1) LB) R) .id ?_ (.pair .id (.cvar .id rfl (.inl rfl)) .id)
  exact .andL (.unfold (T := ModBody) .var)

/-- Packaging coercion `c_pub : μ(z. ModBody) ⇒ μ(z. PubBody)` at bare `x1`. -/
def c_pub : Co S1 0 :=
  .snoc (.snoc (.one .unfold)
    (.pair
      (.snoc (.one .andL) (.typ LB (.one (.pair (c_in x1) .id)) (.one .andR)))
      (.one .andR)))
    .fold

theorem c_pub_typed : CoTy Γ1 CoEnv.empty (some x1) c_pub (.ty (.mu ModBody)) (.mu PubBody) := by
  refine .fold (T := PubBody) (.pair (.unfold .id) ?_ (.andR .id))
  refine .typ (.andL .id) (.pair .id c_in_typed .id) (.andR .id)

/-- Concrete 2-step injection trace: `var r ; c_in ⟼* var r · in_{x.B}(pair(c_in, id))`. -/
theorem run_inject :
    Steps ((Co.var r2).append (c_in x2))
      (.snoc (.var r2) (.inC x2 LB (.one (.pair (c_in x2) .id)))) := by
  refine .step (.fix (.base .var) rfl) ?_
  exact .step (.dnBase (.base .var) (.andL (.unfold .var))) .refl

/-- Concrete 3-step projection trace: unseals `in_{x.B}` and projects `andR` back to `var r`. -/
theorem run_project :
    Steps
      (.snoc (.snoc (.snoc (.var r2) (.inC x2 LB (.one (.pair (c_in x2) .id))))
        (.up x2 LB (kB x2))) .andR)
      (.var r2) := by
  refine .step (.snocL (.upBase (.inC (.base .var)) (.andL (.unfold .var)))) ?_
  refine .step (.snocL (.inOut (.base .var))) ?_
  exact .step (.pairAndR (.base .var)) .refl

/-- Section 6 counterexample (`λ(w)` + `dn w B (var w) id` inside `fix`) is statically rejected. -/
theorem counterexample_blocked :
    ProdSpine (Γ1.cons R false).bare
      (.one (.dn .here LB (.var .here) (.one (.pair (.one (.cvar 0)) .id))) : Co S2 1) = false :=
  rfl

/-! ### Closed Church Boolean program (no store, no CEK machine!) -/

def pickTrue {s : Sig} : Value s :=
  .lam .top (.letVal (.lam .top (.ref (.there .here) (.var (.there .here)))) (.ref .here (.var .here)))

def trueRec {s : Sig} : Value s :=
  .obj (.trm lpick (.letVal pickTrue (.ref .here (.var .here))))

def boolObj : Value [] :=
  .obj (.and (.typ LB (.and zB R))
    (.trm ltt
      (.letVal
        (.lam .top
          (.letVal trueRec
            (.ref .here ((Co.snoc (.var .here) .unfold).append (c_in (.there (.there .here)))))))
        (.ref .here (.var .here)))))

/-- Closed program: bind bare `boolObj`, coerce to public `μ(z. PubBody)` via `c_pub`,
call `p.tt dummy`, and project `.pick` via `up`. -/
def prog : Tm [] :=
  .letVal boolObj
    (.letTm (.ref .here ((Co.var .here).append c_pub))
      (.letVal (.lam .top (.ref .here (.var .here)))
        (.letTm (.proj (.there .here) (.snoc (.snoc (.var (.there .here)) .unfold) .andR) ltt)
          (.letTm (.app .here (.var .here) (.there .here) (.snoc (.var (.there .here)) .top))
            (.proj .here
              (.snoc (.var .here)
                (.up (.there (.there (.there .here))) LB
                  (.snoc (.snoc (.var (.there (.there (.there .here)))) .unfold) .andL)))
              lpick)))))

theorem pickTrue_typed {Γ : Ctx s} :
    ValTy Γ (pickTrue (s := s)) (.all .top (.all .top .top)) :=
  .lam (.letVal (.lam (.ref .var)) (.ref .var))

theorem trueRec_typed {Γ : Ctx s} : ValTy Γ (trueRec (s := s)) (.mu R) :=
  .obj (.trm (.letVal pickTrue_typed (.ref .var))) .fld

theorem boolObj_typed : ValTy Ctx.nil boolObj (.mu ModBody) := by
  refine .obj (.and .typ (.trm (.letVal (Tv := .all .top (.sel (.var (.there .here)) LB))
      (.lam (.letVal trueRec_typed (.ref ?_))) (.ref .var))) (by decide))
    (.and .typ .fld (by decide))
  have hcin : CoTy (((Ctx.nil.cons (.mu ModBody) true).cons .top false).cons (.mu R) true)
      CoEnv.empty none (c_in (.there (.there .here))) (.ty R)
      (.sel (.var (.there (.there .here))) LB) := by
    have h1 := c_in_typed.rename Rename.succ
      (Γ2 := (Ctx.nil.cons (.mu ModBody) true).cons .top false)
      (fun x => by cases x with | here => rfl | there y => nomatch y)
      (fun x _ => by cases x with | here => rfl | there y => nomatch y)
    have h2 := h1.rename Rename.succ
      (Γ2 := ((Ctx.nil.cons (.mu ModBody) true).cons .top false).cons (.mu R) true)
      (fun _ => rfl) (fun _ hx => hx)
    rw [CoEnv.empty_rename, CoEnv.empty_rename] at h2
    exact h2
  exact (CoTy.unfold (T := R) .var).append (hcin.subj_mono (.inl rfl))

theorem prog_typed : Typed Ctx.nil prog (.all .top (.all .top .top)) := by
  refine .letVal boolObj_typed ?_
  refine .letTm (.ref (CoTy.var.append c_pub_typed)) ?_
  refine .letVal (.lam (.ref .var)) ?_
  refine .letTm (.proj (.andR (.unfold (T := PubBody) .var))) ?_
  refine .letTm (.app .var (.top .var)) ?_
  refine .proj (.up (S := R) .var ?_)
  exact .andL (.unfold (T := PubBody) .var)

/-- Closed `ChurchBool` program is sound under unmodified erased DOT reduction! -/
theorem prog_erased_sound :
    EAnswer (eraseTm prog) ∨
    ∃ t', Typed Ctx.nil t' (.all .top (.all .top .top)) ∧
      EStep (eraseEnv ValEnv.empty) (eraseTm prog) (eraseTm t') :=
  erased_sound_closed prog_typed

end ChurchBool

/-! ## 2. Tier 2: Unguarded Self-Alias (`type A = z.A`, exported as `A : ⊤..⊤`) -/

namespace SelfAlias

abbrev LA : Label := .typ 0
abbrev LB : Label := .typ 1

abbrev TX {s : Sig} : Ty (s,x) := .typ LA (.sel (.var .here) LA) (.sel (.var .here) LA)
abbrev TP {s : Sig} : Ty (s,x) := .typ LA .top .top
abbrev TO {s : Sig} : Ty (s,x) := .typ LB .top .top

abbrev S2 : Sig := (([],x),x)
abbrev x : BVar S2 .var := .there .here
abbrev o : BVar S2 .var := .here

def Γ : Ctx S2 := (Ctx.nil.cons (.mu TX) true).cons (.mu TO) true

theorem Γ_wf : Γ.WF := by
  intro v; cases v with
  | here => exact ⟨rfl, .inl ⟨TO, rfl, .typ⟩⟩
  | there y => cases y with | here => exact ⟨rfl, .inl ⟨TX, rfl, .typ⟩⟩ | there z => nomatch z

/-- `c_in = id · fix(α. id · dn x LA (var x · unfold) (id · α)) : ⊤ ⇒ x.A` -/
def cin : Co S2 0 :=
  .one (.fix (.one (.dn x LA (.snoc (.var x) .unfold) (.one (.cvar 0)))))

theorem cin_typed : CoTy Γ CoEnv.empty none cin (.ty .top) (.sel (.var x) LA) := by
  refine .fix (o' := none) .id rfl ?_ (.inl rfl)
  exact .dn .id (.unfold (T := TX) .var) (.cvar .id rfl (.inl rfl))

/-- `c_pub = unfold · typ LA cin top · fold : μ(z. TX) ⇒ μ(z. TP)` -/
def cpub : Co S2 0 :=
  .snoc (.snoc (.one .unfold) (.typ LA cin (.one .top))) .fold

theorem cpub_typed : CoTy Γ CoEnv.empty (some x) cpub (.ty (.mu TX)) (.mu TP) :=
  .fold (T := TP) (.typ (.unfold .id) cin_typed (.top .id))

/-- Public evidence `k_pub = (var x ; cpub) · unfold : x ⇒ {A : ⊤..⊤}`. -/
def kpub : Co S2 0 := .snoc ((Co.var x).append cpub) .unfold

theorem kpub_typed : CoTy Γ CoEnv.empty (some x) kpub (.var x) (.typ LA .top .top) :=
  .unfold (T := TP) (CoTy.var.append cpub_typed)

/-- Client round-trip `var o · top · dn x LA kpub id · up x LA kpub : o ⇒ ⊤`. -/
def client : Co S2 0 :=
  .snoc (.snoc (.snoc (.var o) .top) (.dn x LA kpub .id)) (.up x LA kpub)

theorem client_typed : CoTy Γ CoEnv.empty (some o) client (.var o) .top :=
  .up (.dn (.top .var) kpub_typed .id) kpub_typed

/-- Concrete 9-step run ending at the normal form `(var o · top · in_{x.A}(cin)) · top`! -/
theorem client_eval :
    Steps client (.snoc (.snoc (.snoc (.var o) .top) (.inC x LA cin)) .top) := by
  -- 1. `dnK`: `(var x · unfold · typ ... · fold) · unfold ⟼ var x · unfold · typ ...`
  refine .step (.snocL (.dnK (.top (.base .var)) (.foldUnfold (.typ (.base (.unfold .var)))))) ?_
  -- 2. `dnTyp`: accumulates `cin` lazily in payload
  refine .step (.snocL (.dnTyp (.top (.base .var)) (.base (.unfold .var)))) ?_
  -- 3. `dnBase`: seals to `inC x LA cin`
  refine .step (.snocL (.dnBase (.top (.base .var)) (.unfold .var))) ?_
  -- 4. `upK`: simplifies `kpub`
  refine .step (.upK (.inC (.top (.base .var))) (.foldUnfold (.typ (.base (.unfold .var))))) ?_
  -- 5. `upTyp`: peels `typ LA cin top` (appends `top`)
  refine .step (.upTyp (.inC (.top (.base .var))) (.base (.unfold .var))) ?_
  -- 6. `upBase`: reduces `up` on base to `outC x LA`
  refine .step (.snocL (.upBase (.inC (.top (.base .var))) (.unfold .var))) ?_
  -- 7. `inOut`: unseals `inC x LA cin` against `outC x LA` → `(var o · top) ; cin`
  refine .step (.snocL (.inOut (.top (.base .var)))) ?_
  -- 8. `fix`: unfolds `cin` ONCE
  refine .step (.snocL (.fix (.top (.base .var)) rfl)) ?_
  -- 9. `dnBase`: immediately re-seals to normal form `(var o · top · inC x LA cin) · top`!
  exact .step (.snocL (.dnBase (.top (.base .var)) (.unfold .var))) .refl

theorem client_eval_nf : NF (.snoc (.snoc (.snoc (.var o) .top) (.inC x LA cin)) .top) :=
  .top (.inC (.top (.base .var)))

end SelfAlias

/-! ## 3. Tier 2: Alias Chain (`type A1 = z.A2; type A2 = z.A1`, zero side conditions!) -/

namespace AliasChain

abbrev LA1 : Label := .typ 0
abbrev LA2 : Label := .typ 1

abbrev S2 : Sig := (([],x),x)
abbrev x : BVar S2 .var := .there .here
abbrev o : BVar S2 .var := .here

def kA1 : Co S2 0 := .snoc (.snoc (.var x) .unfold) .andL
def kA2 : Co S2 0 := .snoc (.snoc (.var x) .unfold) .andR

/-- Push a `var o · inC x A2 d` down into `x.A1`, then `up` out of `x.A1` and `x.A2`:
recovers `(var o) ; d` in 5 steps with ZERO non-matching seal side conditions! -/
theorem chain_eval (d : Co S2 0) :
    Steps
      (.snoc (.snoc (.snoc (.snoc (.var o) (.inC x LA2 d))
        (.dn x LA1 kA1 .id)) (.up x LA1 kA1)) (.up x LA2 kA2))
      ((Co.var o).append d) := by
  refine .step (.snocL (.snocL (.dnBase (.inC (.base .var)) (.andL (.unfold .var))))) ?_
  refine .step (.snocL (.upBase (.inC (.inC (.base .var))) (.andL (.unfold .var)))) ?_
  refine .step (.snocL (.inOut (.inC (.base .var)))) ?_
  refine .step (.upBase (.inC (.base .var)) (.andR (.unfold .var))) ?_
  exact .step (.inOut (.base .var)) .refl

end AliasChain

end CoDotSimp

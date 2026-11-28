import FnCompare.Call

/-!
# Calls through one comparison of function types: the instances (GDOT-49, new)

Each instance is a real entry of a typed store with `fnOK`, the actual call derivation, and the
output that `cmpOut` computes from the entry.  Each form equation is proved by unfolding, apart
from the certificate, which comes from the theorem.

**The root of the output** (`cmpOut_root`, general): the subsumption rule with the substituted
result comparison, above the substitution of the argument typing in the narrowed entry.  The
wrappers are kept.  When the stored body is a call, the output is a typing of a call whose root
is the subsumption rule.

**1. `f f` (GDOT-48's boundary `ffCall`, unchanged).**  In `stP2` (`o`, then
`f = λ(u : ⊤). u`, declared at `F = ∀(u : ⊤) ⊤`):

```text
S₁ = ⊤     S₂ = F     c₁ = subtyp_top : F <: ⊤     c₂ = subtyp_refl : ⊤ <: ⊤     df₀ = ty_var
```

* `ffCall_form`, `ffCall_cmp`: the accepted `ffCall` has the input form, at these premises.
* `ffBody`, `ffBody_form`: the transported body is `u : ⊤` by the variable rule for `u : F`
  under `subtyp_top` (from narrowing) and then under `subtyp_refl` (the result comparison).
* `ffOut`, `ffOut_tm`: the output, certified by `cmp_app_tm`.  A typing of the path `f` at `⊤`.
* `ffOut_form`: it is `ffArg` under `subtyp_top` and then under `subtyp_refl`.  It keeps the
  wrapper of the domain comparison and the wrapper of the result comparison.
* `ffOut_ne`: it is not the shorter typing `ffArg` under `subtyp_top`.
* `ffOut_dcl`: `dclTy` of it, by `tmOK_path`.  `ff_red`: the pinned step `f f ⟼ f`.
* The declaration equality at the visible type fails as before (`DeclCall.ffCall_not_decl`).
  The certificate here does not come from `ffCall_reduct`.

**2. A detour inside `df₀`** (`detCall`, in `stP4`): `df₀` is `foFun`, the typing
`f : F <: o.A <: F` with two selection rules, and the same comparison is above it.  The theorem
applies with that `df₀` (`detOut_tm`); the output is the one of instance 1 in that context
(`detOut_form`).

**3. Result subsumption at a path, with a comparison that is not reflexivity** (`iCall`).  A
store `stI` extends `stP2` by `i = λ(u : F). u`, declared at `∀(u : F) F`.  The call `i f` at
the visible type `∀(u : F) ⊤`:

```text
S₁ = S₂ = F     c₁ = subtyp_refl     c₂ = subtyp_top : F <: ⊤     df₀ = ty_var
```

* The body of the entry is a path (`i_body_path`), so the condition on `c₂` is asked, and
  `subtyp_top` is in the spine class.
* `iOut_tm`, `iOut_form`: the output is `iArg` under `subtyp_refl` (from narrowing by
  reflexivity) and then under `subtyp_top`.  `iOut_dcl`, `i_step`, `i_red`.
* `iCall_not_decl`: the declaration equality at the visible type fails.

**4. A body that is not a path, and a result comparison outside the spine class** (`wCall`).
A store `stW` extends `stP2` by `w = λ(u : ⊤). λ(v : ⊤). v`, declared at `∀(u : ⊤) F`.  The
call `w f` at the visible type `∀(u : ⊤) o.A`:

```text
S₁ = S₂ = ⊤     c₁ = subtyp_refl     c₂ = cRes : F <: o.A     df₀ = ty_var
```

* `cRes` reads the lower bound of `o.A` at a declaration typing of `o` under a subsumption by
  reflexivity; it is not in the spine class (`cRes_not_dcl`).
* The body of the entry is a function value, not a path (`w_body_not_path`).  The conditional
  premise holds vacuously and **the output is certified** (`wOut_tm`); the uniform corollary
  does not apply to this call.
* `wOut_form`: the output is the function value under the substituted `cRes`.  `w_step`,
  `w_red`.  `wCall_conditional` collects the four facts.

**5. Where GDOT-48 also applies the two outputs differ** (`rrCall`): `f f` in `stP2` with the
comparison `subtyp_all subtyp_refl subtyp_refl` above the variable rule.  The visible type is
the declared one, so both theorems apply.  The output of GDOT-48 is the argument typing
(`rrOutD_form`); the output here is that typing under two subsumptions by reflexivity
(`rrOutC_form`).  They are different derivations (`rrOut_ne`), both certified.
-/

namespace FnCompare

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl LStep Lookups)
open SealSource
open SelfAlloc (IsPath)
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore
open PreciseSel
open DeclSub
open ClassSubst
open TermClass
open FnStore
open FnAlloc
open DeclCall

/-! ## The root of the output -/

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-- **The root of the output is the subsumption rule with the substituted result comparison**,
above the substituted narrowed entry.  When the stored body is a call, the output is a typing
of a call whose root is not the application rule. -/
theorem cmpOut_root (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)}
    (hx : G.lookup x = .all S₁ T₁) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) :
    cmpOut hγ hx c₁ c₂ d₂
      = .ty_sub (gsubst_tm d₂ (gnarrow c₁ (fnBody hγ x hx).ty)) (gsubst_sub d₂ c₂) := rfl

end

/-- The root is a subsumption by reflexivity. -/
def outerRefl {s : Sig} {G : Ctx s} {Δ : SCl s} {e : Tm s} {U : Ty s} : GTy G Δ e U → Prop
  | .ty_sub _ c => isRefl c
  | _ => False

/-! ## 1. `f f` -/

/-- **The accepted `ffCall` has the input form**: the variable rule for `f`, under the
comparison of function types with `subtyp_top` at the domain and `subtyp_refl` at the
result. -/
theorem ffCall_form :
    ffCall = .ty_all_elim (S := TopFun) (T := .top)
      (.ty_sub (.ty_var ff_declared) (.subtyp_all .subtyp_top .subtyp_refl)) ffArg := rfl

theorem ffCall_cmp : cmpCall ffCall := ff_declared

/-- **The transported body of `f`**, under `u : F`. -/
def ffBody : GTy (GP2.cons TopFun) ΔP2.lift (.path (.var .here)) .top :=
  cmpBody stP2 (x := .here) (S₁ := .top) (T₁ := .top) ff_declared .subtyp_top .subtyp_refl

/-- It is the variable rule for `u : F`, under the domain comparison and then under the result
comparison. -/
theorem ffBody_form : ffBody = .ty_sub (.ty_sub (.ty_var rfl) .subtyp_top) .subtyp_refl := rfl

/-- **The output of `ffCall`**: a typing of `f` at `⊤`. -/
def ffOut : GTy GP2 ΔP2 (.path f2) .top :=
  cmpOut stP2 (x := .here) (S₁ := .top) (T₁ := .top) ff_declared .subtyp_top .subtyp_refl ffArg

/-- **It is certified**, by the theorem. -/
theorem ffOut_tm : tmOK ffOut :=
  cmp_app_tm stP2_fn ff_declared (.ty_var ff_declared) .subtyp_top .subtyp_refl ffArg ffCall_tm
    rfl trivial (fun _ => trivial)

/-- **Its form**: the argument typing under the domain comparison and under the result
comparison. -/
theorem ffOut_form : ffOut = .ty_sub (.ty_sub ffArg .subtyp_top) .subtyp_refl := rfl

/-- It is not the shorter typing of `f` at `⊤`. -/
theorem ffOut_ne : ffOut ≠ .ty_sub ffArg .subtyp_top := by
  intro h
  have h₁ : outerRefl ffOut := by
    rw [ffOut_form]
    trivial
  rw [h] at h₁
  exact h₁

/-- `dclTy` of the output. -/
theorem ffOut_dcl : dclTy ffOut := (tmOK_path ffOut).mp ffOut_tm

/-- **The step of the pinned reduction at `f f`.** -/
theorem ff_red {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γP2, .app f2 f2⟩ c' ρ) :
    c' = ⟨_, γP2, .path f2⟩ ∧ tmOK ffOut :=
  red_app_cmp stP2 stP2_fn ff_declared (.ty_var ff_declared) .subtyp_top .subtyp_refl ffArg
    ffCall_tm rfl trivial (fun _ => trivial) hr

/-! ## 2. A detour inside the typing at the declared type -/

/-- `f : F` in the store after `k`, by the variable rule. -/
def fVar4 : GTy GP4 ΔP4 (.path f4') TopFun := .ty_var rfl

/-- `f : ∀(u : F) ⊤`, by the comparison above `foFun : f : F <: o.A <: F`. -/
def detFun : GTy GP4 ΔP4 (.path f4') (.all TopFun .top) :=
  .ty_sub foFun (.subtyp_all .subtyp_top .subtyp_refl)

/-- `f f`, with the detour inside the typing at the declared type. -/
def detCall : GTy GP4 ΔP4 (.app f4' f4') .top :=
  .ty_all_elim (S := TopFun) (T := .top) detFun fVar4

theorem detCall_tm : tmOK detCall :=
  (tmOK_app detFun fVar4).mpr ⟨⟨foFun_dcl, trivial⟩, imgAt_var _ _⟩

theorem detCall_cmp : cmpCall detCall := rfl

/-- The output. -/
def detOut : GTy GP4 ΔP4 (.path f4') .top :=
  cmpOut stP4 (x := .there (.there .here)) (S₁ := .top) (T₁ := .top) rfl .subtyp_top
    .subtyp_refl fVar4

/-- **It is certified**, by the theorem at `df₀ = foFun`. -/
theorem detOut_tm : tmOK detOut :=
  cmp_app_tm stP4_fn (x := .there (.there .here)) (S₁ := .top) (T₁ := .top) rfl foFun
    .subtyp_top .subtyp_refl fVar4 detCall_tm rfl trivial (fun _ => trivial)

theorem detOut_form : detOut = .ty_sub (.ty_sub fVar4 .subtyp_top) .subtyp_refl := rfl

/-! ## 3. Result subsumption at a path -/

/-- `λ(u : F). u`. -/
abbrev idFLam {t : Sig} : Val t := .lam TopFun (.path (.var .here))
/-- `∀(u : F) F`. -/
abbrev TidF {t : Sig} : Ty t := .all TopFun TopFun

/-- `o ↦ …, f ↦ λ(u : ⊤). u, i ↦ λ(u : F). u`. -/
abbrev γI : Store (((([] : Sig),x),x),x) := γP2.cons idFLam
abbrev GI : Ctx (((([] : Sig),x),x),x) := GP2.cons TidF
abbrev ΔI : SCl (((([] : Sig),x),x),x) := ΔP2.lift

/-- **The store with `i`**: its entry is the variable rule for its parameter. -/
def stI : GStoreTy γI GI ΔI := .lam stP2 (.ty_var rfl)

theorem stI_fn : fnOK stI := ⟨stP2_fn, trivial⟩

abbrev iI : Path (((([] : Sig),x),x),x) := .var .here
abbrev fI : Path (((([] : Sig),x),x),x) := .var (.there .here)

/-- The declared type of `i` is `∀(u : F) F`. -/
theorem i_declared : GI.lookup .here = TidF := rfl

/-- **`i : ∀(u : F) ⊤`**: reflexivity at the domain, `F <: ⊤` at the result. -/
def iFun : GTy GI ΔI (.path iI) (.all TopFun .top) :=
  .ty_sub (.ty_var i_declared) (.subtyp_all .subtyp_refl .subtyp_top)

/-- `f : F`, by the variable rule. -/
def iArg : GTy GI ΔI (.path fI) TopFun := .ty_var rfl

/-- **`i f`**, at the visible function type `∀(u : F) ⊤`. -/
def iCall : GTy GI ΔI (.app iI fI) .top := .ty_all_elim (S := TopFun) (T := .top) iFun iArg

theorem iCall_tm : tmOK iCall := (tmOK_app iFun iArg).mpr ⟨⟨trivial, trivial⟩, imgAt_var _ _⟩

theorem iCall_cmp : cmpCall iCall := i_declared

/-- The declaration equality at the visible type fails. -/
theorem iCall_not_decl : ¬ declCall iCall := fun h => nomatch (Ty.all.inj h).2

/-- **The body of the entry is a path**, so the condition on the result comparison is asked. -/
theorem i_body_path : IsPath (fnBody stI .here i_declared).body := trivial

/-- **The output of `iCall`**: a typing of `f` at `⊤`. -/
def iOut : GTy GI ΔI (.path fI) .top :=
  cmpOut stI (x := .here) (S₁ := TopFun) (T₁ := TopFun) i_declared .subtyp_refl .subtyp_top
    iArg

/-- **It is certified**, by the theorem; `subtyp_top` is in the spine class. -/
theorem iOut_tm : tmOK iOut :=
  cmp_app_tm stI_fn i_declared (.ty_var i_declared) .subtyp_refl .subtyp_top iArg iCall_tm rfl
    trivial (fun _ => trivial)

/-- **Its form**: the argument typing under reflexivity, from narrowing, and under the result
comparison `F <: ⊤`. -/
theorem iOut_form : iOut = .ty_sub (.ty_sub iArg .subtyp_refl) .subtyp_top := rfl

theorem iOut_dcl : dclTy iOut := (tmOK_path iOut).mp iOut_tm

/-- The lookup of `i`. -/
theorem i_lookups : Lookups γI (.defp iI) (.defv idFLam) := Lookups.single .lookup_var

/-- The pinned step `i f ⟼ f`. -/
theorem i_step : PDot.Source.Red ⟨_, γI, .app iI fI⟩ ⟨_, γI, .path fI⟩ Rename.id :=
  .red_app i_lookups

/-- **The step of the pinned reduction at `i f`.** -/
theorem i_red {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γI, .app iI fI⟩ c' ρ) :
    c' = ⟨_, γI, .path fI⟩ ∧ tmOK iOut :=
  red_app_cmp stI stI_fn i_declared (.ty_var i_declared) .subtyp_refl .subtyp_top iArg iCall_tm
    rfl trivial (fun _ => trivial) hr

/-! ## 4. A body that is not a path -/

/-- `λ(u : ⊤). λ(v : ⊤). v`. -/
abbrev wLam {t : Sig} : Val t := .lam .top (.val idLam)
/-- `∀(u : ⊤) F`. -/
abbrev Tw {t : Sig} : Ty t := .all .top TopFun

/-- `o ↦ …, f ↦ λ(u : ⊤). u, w ↦ λ(u : ⊤). λ(v : ⊤). v`. -/
abbrev γW : Store (((([] : Sig),x),x),x) := γP2.cons wLam
abbrev GW : Ctx (((([] : Sig),x),x),x) := GP2.cons Tw
abbrev ΔW : SCl (((([] : Sig),x),x),x) := ΔP2.lift

/-- The body of `w` under its parameter: the function value `λ(v : ⊤). v` at `F`. -/
def wBody {t : Sig} (G : Ctx t) (Δ : SCl t) : GTy (G.cons .top) Δ.lift (.val idLam) TopFun :=
  .ty_all_intro (.ty_var rfl)

/-- **The store with `w`.** -/
def stW : GStoreTy γW GW ΔW := .lam stP2 (wBody GP2 ΔP2)

theorem stW_fn : fnOK stW := ⟨stP2_fn, trivial⟩

abbrev wW : Path (((([] : Sig),x),x),x) := .var .here
abbrev fW : Path (((([] : Sig),x),x),x) := .var (.there .here)
abbrev oW : Path (((([] : Sig),x),x),x) := .var (.there (.there .here))
/-- `o`, below the parameter of `w`. -/
abbrev oW' : Path ((((([] : Sig),x),x),x),x) := .var (.there (.there (.there .here)))

/-- The declared type of `w` is `∀(u : ⊤) F`. -/
theorem w_declared : GW.lookup .here = Tw := rfl

/-- The declaration `o : {A : F..F}`, read at the unfolding of the variable rule. -/
def oDeclW : GTy GW ΔW (.path oW) TA4 := .ty_rec_elim (T := TA4) (.ty_var rfl)

/-- The same below the parameter of `w`. -/
def oDeclW' : GTy (GW.cons .top) ΔW.lift (.path oW') TA4 := .ty_rec_elim (T := TA4) (.ty_var rfl)

/-- **`F <: o.A` below the parameter**: the lower bound, read at the declaration typing under a
subsumption by reflexivity. -/
def cRes : GSub (GW.cons .top) ΔW.lift TopFun (.sel oW' mA4) :=
  .subtyp_sel2 (.ty_sub oDeclW' .subtyp_refl)

/-- **It is not in the spine class**: its declaration typing is not in `declOK`. -/
theorem cRes_not_dcl : ¬ dclSub cRes := fun h =>
  h.elim (fun a => False.elim a.2) (fun b => False.elim b.2)

/-- **`w : ∀(u : ⊤) o.A`**: reflexivity at the domain, `cRes` at the result. -/
def wFun : GTy GW ΔW (.path wW) (.all .top (.sel oW' mA4)) :=
  .ty_sub (.ty_var w_declared) (.subtyp_all .subtyp_refl cRes)

/-- `f : ⊤`. -/
def wArg : GTy GW ΔW (.path fW) .top := .ty_sub (.ty_var rfl) .subtyp_top

/-- **`w f`**, at the visible function type `∀(u : ⊤) o.A`. -/
def wCall : GTy GW ΔW (.app wW fW) (.sel oW mA4) :=
  .ty_all_elim (S := .top) (T := .sel oW' mA4) wFun wArg

theorem wCall_tm : tmOK wCall :=
  (tmOK_app wFun wArg).mpr ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

theorem wCall_cmp : cmpCall wCall := w_declared

/-- **The body of the entry is not a path.** -/
theorem w_body_not_path : ¬ IsPath (fnBody stW .here w_declared).body := fun h => h

/-- **The output of `wCall`**: a typing of the function value at `o.A`. -/
def wOut : GTy GW ΔW (.val idLam) (.sel oW mA4) :=
  cmpOut stW (x := .here) (S₁ := .top) (T₁ := TopFun) w_declared .subtyp_refl cRes wArg

/-- **It is certified**, by the theorem with the conditional premise: the body is not a path,
and the result comparison is not read. -/
theorem wOut_tm : tmOK wOut :=
  cmp_app_tm stW_fn w_declared (.ty_var w_declared) .subtyp_refl cRes wArg wCall_tm rfl trivial
    (fun h => (w_body_not_path h).elim)

/-- **Its form**: the function value under the substituted result comparison. -/
theorem wOut_form :
    wOut = .ty_sub (.ty_all_intro (.ty_var rfl)) (.subtyp_sel2 (.ty_sub oDeclW .subtyp_refl)) :=
  rfl

/-- The lookup of `w`. -/
theorem w_lookups : Lookups γW (.defp wW) (.defv wLam) := Lookups.single .lookup_var

/-- The pinned step `w f ⟼ λ(v : ⊤). v`. -/
theorem w_step : PDot.Source.Red ⟨_, γW, .app wW fW⟩ ⟨_, γW, .val idLam⟩ Rename.id :=
  .red_app w_lookups

/-- **The step of the pinned reduction at `w f`.** -/
theorem w_red {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γW, .app wW fW⟩ c' ρ) :
    c' = ⟨_, γW, .val idLam⟩ ∧ tmOK wOut :=
  red_app_cmp stW stW_fn w_declared (.ty_var w_declared) .subtyp_refl cRes wArg wCall_tm rfl
    trivial (fun h => (w_body_not_path h).elim) hr

/-- **The conditional premise is weaker than the uniform one**: a certified call whose result
comparison is outside the spine class, at a body that is not a path, with a certified
output. -/
theorem wCall_conditional :
    tmOK wCall ∧ ¬ dclSub cRes ∧ ¬ IsPath (fnBody stW .here w_declared).body ∧ tmOK wOut :=
  ⟨wCall_tm, cRes_not_dcl, w_body_not_path, wOut_tm⟩

/-! ## 5. Where the declared-type theorem also applies -/

/-- `f : F`, by the variable rule under the comparison of function types with reflexivity at
the domain and at the result. -/
def rrFun : GTy GP2 ΔP2 (.path f2) TopFun :=
  .ty_sub (.ty_var ff_declared) (.subtyp_all .subtyp_refl .subtyp_refl)

/-- `f : ⊤`. -/
def rrArg : GTy GP2 ΔP2 (.path f2) .top := .ty_sub (.ty_var rfl) .subtyp_top

/-- `f f`, at the declared function type, through the reflexive comparison. -/
def rrCall : GTy GP2 ΔP2 (.app f2 f2) .top := .ty_all_elim (S := .top) (T := .top) rrFun rrArg

theorem rrCall_tm : tmOK rrCall :=
  (tmOK_app rrFun rrArg).mpr ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

/-- It has the input form of this project. -/
theorem rrCall_cmp : cmpCall rrCall := ff_declared

/-- It satisfies the condition of GDOT-48. -/
theorem rrCall_decl : declCall rrCall := ff_declared

/-- The output of GDOT-48. -/
def rrOutD : GTy GP2 ΔP2 (.path f2) .top :=
  declOut stP2 rrFun (S := .top) (T := .top) ff_declared rrArg

/-- The output of this project. -/
def rrOutC : GTy GP2 ΔP2 (.path f2) .top :=
  cmpOut stP2 (x := .here) (S₁ := .top) (T₁ := .top) ff_declared .subtyp_refl .subtyp_refl rrArg

theorem rrOutD_tm : tmOK rrOutD := declOut_tm stP2_fn rrFun ff_declared rrArg rrCall_tm

theorem rrOutC_tm : tmOK rrOutC :=
  cmp_app_tm stP2_fn ff_declared (.ty_var ff_declared) .subtyp_refl .subtyp_refl rrArg rrCall_tm
    rfl trivial (fun _ => trivial)

/-- The output of GDOT-48 is the argument typing. -/
theorem rrOutD_form : rrOutD = rrArg := rfl

/-- The output of this project is the argument typing under two subsumptions by
reflexivity. -/
theorem rrOutC_form : rrOutC = .ty_sub (.ty_sub rrArg .subtyp_refl) .subtyp_refl := rfl

/-- **The two outputs are different derivations.** -/
theorem rrOut_ne : rrOutC ≠ rrOutD := by
  intro h
  have h₁ : outerRefl rrOutC := by
    rw [rrOutC_form]
    trivial
  rw [h, rrOutD_form] at h₁
  exact h₁

end FnCompare

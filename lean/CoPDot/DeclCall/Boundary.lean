import DeclCall.Chain

/-!
# The boundary of the declared-type condition (GDOT-48, new)

**A certified call at a different visible function type.**  In the store `stP2` of GDOT-43
(`o`, then `f = λ(u : ⊤). u`), the declared type of `f` is `F = ∀(u : ⊤) ⊤` (`ff_declared`).
The call `f f`:

```text
ffFun  :  f : F <: ∀(u : F) ⊤        by the comparison of function types, with F <: ⊤ at the domain
ffArg  :  f : F                      by the variable rule
ffCall :  f f : ⊤
```

* `ffCall_tm`: **the call is certified.**  Its function typing is in `dclTy` (a comparison of
  function types is in `dclSub` whatever its premises are), and its argument is at the row of
  the function type `F`, which asks `dclTy`.
* `ffCall_not_decl`: **the declaration equality fails**: the function typing is at
  `∀(u : F) ⊤`, and the declared type of `f` is `∀(u : ⊤) ⊤`.  So the theorem of this project
  does not apply to `ffCall`.
* `ffCall_not_spine`: it is not in the class of GDOT-47 either.
* **It is a valid typing with a typed reduct.**  `ffCall_app`: it is in the class of GDOT-43;
  `f2_lookups`, `ff_step`: `f` looks up to its value and `f f ⟼ f`; `ffCall_reduct`: the
  accepted `dcl_app_typed` types the reduct `f` at `⊤` from the store.

This is a boundary of the theorem.  It is not an untypable program and not a failure of
safety.  A certificate of the reduct here would have to carry the stored body, typed under
`u : ⊤`, to the visible domain `F`; that is not done in this project.

**The argument condition is separate** (`callBad_decl_boundary`): `callBad` (GDOT-45) is a
call at the declared function type of `g`, in a store with certified function entries, and it
is not certified; its argument fails the row.  The declaration equality does not supply the
certificate of the call.
-/

namespace DeclCall

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl LStep Lookups)
open SealSource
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

/-! ## A call at a different visible function type -/

/-- `f`, in the store after its allocation. -/
abbrev f2 : Path ((([] : Sig),x),x) := .var .here

/-- The declared type of `f` is `F`. -/
theorem ff_declared : GP2.lookup .here = TopFun := rfl

/-- The store has certified function entries. -/
theorem stP2_fn : fnOK stP2 := ⟨trivial, trivial⟩

/-- **`f : ∀(u : F) ⊤`**, from its declared type by a comparison of function types: `F <: ⊤` at
the domain, reflexivity at the result. -/
def ffFun : GTy GP2 ΔP2 (.path f2) (.all TopFun .top) :=
  .ty_sub (.ty_var rfl) (.subtyp_all .subtyp_top .subtyp_refl)

/-- `f : F`, by the variable rule. -/
def ffArg : GTy GP2 ΔP2 (.path f2) TopFun := .ty_var rfl

/-- **`f f`**, at the visible function type `∀(u : F) ⊤`. -/
def ffCall : GTy GP2 ΔP2 (.app f2 f2) .top :=
  .ty_all_elim (S := TopFun) (T := .top) ffFun ffArg

/-- **It is certified.** -/
theorem ffCall_tm : tmOK ffCall := (tmOK_app ffFun ffArg).mpr ⟨⟨trivial, trivial⟩, trivial⟩

/-- **The declaration equality fails**: the visible function type is not the declared one. -/
theorem ffCall_not_decl : ¬ declCall ffCall := fun h => nomatch (Ty.all.inj h).1

/-- It is not in the class of GDOT-47. -/
theorem ffCall_not_spine : ¬ FnAlloc.spineApp ffCall := fun h => h.2

/-- It is in the class of GDOT-43. -/
theorem ffCall_app : dclApp ffCall := ⟨trivial, trivial⟩

/-- The lookup of `f`. -/
theorem f2_lookups : Lookups γP2 (.defp f2) (.defv idLam) := Lookups.single .lookup_var

/-- The pinned step `f f ⟼ f`. -/
theorem ff_step : PDot.Source.Red ⟨_, γP2, .app f2 f2⟩ ⟨_, γP2, .path f2⟩ Rename.id :=
  .red_app f2_lookups

/-- **Its reduct is typed from the store**, by the accepted theorem. -/
theorem ffCall_reduct : Nonempty (GTy GP2 ΔP2 (.path f2) .top) :=
  dcl_app_typed stP2 stP3_plain stP3_root stP3_j ffCall ffCall_app f2_lookups

/-- **The boundary**: certified entries, a certified call, a typed reduct, and no declaration
equality. -/
theorem ffCall_boundary :
    fnOK stP2 ∧ tmOK ffCall ∧ Nonempty (GTy GP2 ΔP2 (.path f2) .top) ∧ ¬ declCall ffCall :=
  ⟨stP2_fn, ffCall_tm, ffCall_reduct, ffCall_not_decl⟩

/-! ## The argument condition -/

/-- `callBad` is a call at the declared function type of `g`. -/
theorem callBad_decl : declCall callBad := rfl

/-- **The declaration equality does not repair a failed argument certificate.** -/
theorem callBad_decl_boundary : fnOK stM ∧ declCall callBad ∧ ¬ tmOK callBad :=
  ⟨stM_fn, callBad_decl, callBad_not_tm⟩

end DeclCall

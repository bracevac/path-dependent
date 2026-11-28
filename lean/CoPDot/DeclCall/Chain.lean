import DeclCall.Call

/-!
# The chain, finished at its path result (GDOT-48, new)

The chain of GDOT-47 ended at `FnAlloc.foR`, the typing of `f o` that the accepted
substitution produces at the second call, in the store `lvK.store` (all unchanged).  Its form
is `foR_shape` (GDOT-47): the application rule at

```text
foFunR :  f : F <: o.A <: F          the variable rule for f under subtyp_refl, then the lower
                                     bound of o.A, then the upper bound of o.A
oTop   :  o : {A : ⊥..F} <: ⊤        the argument premise
```

with `F = ∀(u : ⊤) ⊤` (`foR_form`).  The function typing has two selection rules; it is not in
the class of GDOT-47.  **Its type is the declared type of `f`** (`foR_decl`): the condition of
this project holds of the actual `foR`.

* `oOut`: **the output** of the call `foR`, by `declOut` at the store `lvK.store`, the function
  typing `foFunR` and the argument premise `oTop` as `foR_shape` has them.  It is a typing of
  the path `o` at `⊤`, in the context and claims of the call.  It is the accepted substitution
  of `oTop` in the entry of `f` (`oOut_def`), and that entry is the stored body of `f` weakened
  past `f`, past `h` and past `k` (`fEntry_ty`).
* `oOut_tm`: **it is certified**, by `declOut_tm` at `lvK_cert` and `foR_tm` of GDOT-47.
  `oOut_dcl`: for a path the certificate is `dclTy` (`tmOK_path`).
* `oOut_eq`: the output is equal to the argument premise `oTop`.  The body of `f` is its
  parameter, so the substitution returns the typing of the argument.  This is a separate
  equation; the certificate above is the one from the theorem.
* `step_fo`, `fo_red`: the pinned step `f o ⟼ o`.  `chain_trace6`: the trace of GDOT-47
  extended by it: **six steps from the state after the allocation of `o` to the path `o`**.

The tree allocation of `o` before the chain has no `tmOK` certificate, as before, and this is
a chain for one program.

**The accepted `foP` and `foC` as inputs**, in their stores `stP4`, `stC4` with their
certificates `foP_tm`, `foC_tm` (GDOT-45): each satisfies the condition (`foP_decl`,
`foC_decl`), with its own argument premise (`oTop`, `oTopC`), and its output is certified
(`oOutP_tm`, `oOutC_tm`).  The output at `foP` is `oOut` (`oOutP_eq`): the store is the same
and the argument premise is the same.  The output at `foC` is its argument premise `oTopC`
(`oOutC_eq`), **and is not `oOut`** (`oOutC_ne`): it is the claim-based argument.

`kfRefl_decl`: the call `k f` of the chain, which was an input of GDOT-47, satisfies the
condition through `declCall_of_reflVar`.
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

/-! ## The final call of the chain -/

/-- **The function typing of `f` in `foR`**: `f : F <: o.A <: F`, with the reflexive wrapper
of `f`. -/
def foFunR : GTy GP4 ΔP4 (.path f4') TopFun := .ty_sub fArgR (.subtyp_sel1 dArg4)

/-- **The argument premise of `foR`**: `o : ⊤`. -/
def oTop : GTy GP4 ΔP4 (.path o4) .top := .ty_sub dArg4 .subtyp_top

/-- The form of `foR`, as GDOT-47 computed it. -/
theorem foR_form : foR = .ty_all_elim (S := .top) (T := .top) foFunR oTop := foR_shape

/-- **`foR` is a call at the declared function type of `f`.** -/
theorem foR_decl : declCall foR := by
  rw [foR_form]
  exact rfl

/-- The certificate of `foR`, at its form. -/
theorem foR_call_tm : tmOK (.ty_all_elim (S := .top) (T := .top) foFunR oTop) := by
  rw [← foR_form]
  exact foR_tm

/-- **The output at the actual `f o`**: a typing of the path `o`. -/
def oOut : GTy GP4 ΔP4 (.path o4) .top :=
  declOut lvK.store foFunR (S := .top) (T := .top) rfl oTop

/-- **It is certified**, by the theorem, from the certificates of GDOT-47. -/
theorem oOut_tm : tmOK oOut := declOut_tm lvK_cert.1 foFunR rfl oTop foR_call_tm

/-- **The corresponding spine fact.** -/
theorem oOut_dcl : dclTy oOut := (tmOK_path oOut).mp oOut_tm

/-- **The entry of `f` in the actual store**: its stored body, weakened past `f`, `h` and
`k`. -/
theorem fEntry_ty :
    (fnBody lvK.store (.there (.there .here)) (S := .top) (T := .top) rfl).ty
      = gweakenUnder (.all (.sel o3 mA4) .top) (fun _ _ => none)
          (gweakenUnder Th3 (fun _ _ => none)
            (gweakenUnder TopFun (fun _ _ => none)
              (.ty_var rfl : GTy (G4a.cons .top) Δ4a.lift (.path (.var .here)) .top))) := rfl

/-- **The output is the accepted substitution of the argument premise in that entry.** -/
theorem oOut_def :
    oOut = gsubst_tm oTop
      (fnBody lvK.store (.there (.there .here)) (S := .top) (T := .top) rfl).ty := rfl

/-- The output is equal to the argument premise. -/
theorem oOut_eq : oOut = oTop := rfl

/-- **The pinned final step.** -/
theorem step_fo :
    PDot.Source.Red ⟨_, γP4, .app f4' o4⟩ ⟨_, γP4, .path o4⟩ Rename.id :=
  .red_app f4_lookups'

/-- Every step of `f o` is to `o`, and the output types it and is certified. -/
theorem fo_red {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γP4, .app f4' o4⟩ c' ρ) :
    c' = ⟨_, γP4, .path o4⟩ ∧ tmOK oOut :=
  red_app_decl lvK.store lvK_cert.1 foFunR (S := .top) (T := .top) rfl oTop foR_call_tm hr

/-- One more step at the end of a reduction sequence. -/
theorem reds_snoc {c c' c'' : PDot.Source.Conf} (h : PDot.Source.Reds c c')
    (h' : PDot.Source.Step c' c'') : PDot.Source.Reds c c'' := by
  induction h with
  | refl => exact .step h' .refl
  | step h₁ _ ih => exact .step h₁ (ih h')

/-- **The six steps**, from the state after the allocation of `o` to the path `o`. -/
theorem chain_trace6 : PDot.Source.Reds ⟨_, γ4a, suffix⟩ ⟨_, γP4, .path o4⟩ :=
  reds_snoc chain_trace ⟨_, step_fo⟩

/-- The call `k f` of the chain satisfies the condition, through its reflexive spine. -/
theorem kfRefl_decl : declCall kfRefl := declCall_of_reflVar kSpine kSpine_refl fArgR

/-! ## The accepted `foP` and `foC` as inputs -/

/-- The form of `foP`, as GDOT-43 computed it. -/
theorem foP_form : foP = .ty_all_elim (S := .top) (T := .top) foFun oTop := foP_shape

/-- **`foP` is a call at the declared function type of `f`.** -/
theorem foP_decl : declCall foP := by
  rw [foP_form]
  exact rfl

/-- **The output at `foP`**, in its accepted store. -/
def oOutP : GTy GP4 ΔP4 (.path o4) .top :=
  declOut stP4 foFun (S := .top) (T := .top) rfl oTop

theorem oOutP_tm : tmOK oOutP := by
  have h : tmOK (.ty_all_elim (S := .top) (T := .top) foFun oTop) := by
    rw [← foP_form]
    exact foP_tm
  exact declOut_tm stP4_fn foFun rfl oTop h

/-- **It is the output of the chain**: the same store and the same argument premise. -/
theorem oOutP_eq : oOutP = oOut := rfl

/-- The argument premise of `foC`: `o : ⊤` from the claim-based declaration. -/
def oTopC : GTy GP4 ΔP4 (.path o4) .top := .ty_sub dArgC4 .subtyp_top

theorem foC_form : foC = .ty_all_elim (S := .top) (T := .top) foFunC oTopC := foC_shape

/-- **`foC` is a call at the declared function type of `f`.** -/
theorem foC_decl : declCall foC := by
  rw [foC_form]
  exact rfl

/-- **The output at `foC`**, in its accepted store, at its own argument premise. -/
def oOutC : GTy GP4 ΔP4 (.path o4) .top :=
  declOut stC4 foFunC (S := .top) (T := .top) rfl oTopC

theorem oOutC_tm : tmOK oOutC := by
  have h : tmOK (.ty_all_elim (S := .top) (T := .top) foFunC oTopC) := by
    rw [← foC_form]
    exact foC_tm
  exact declOut_tm stC4_fn foFunC rfl oTopC h

/-- It is its argument premise. -/
theorem oOutC_eq : oOutC = oTopC := rfl

/-- A typing by subsumption whose premise is a subsumption of the claim rule. -/
def claimArg {s : Sig} {G : Ctx s} {Δ : SCl s} {e : Tm s} {U : Ty s} : GTy G Δ e U → Prop
  | .ty_sub (.ty_sub (.ty_claim _) _) _ => True
  | _ => False

/-- **The output at `foC` is not the output at `foP`**: the two argument premises differ. -/
theorem oOutC_ne : oOutC ≠ oOut := by
  intro h
  have h₁ : claimArg oOutC := by
    rw [oOutC_eq]
    trivial
  have h₂ : ¬ claimArg oOut := by
    rw [oOut_eq]
    exact fun h => h
  exact h₂ (h ▸ h₁)

end DeclCall

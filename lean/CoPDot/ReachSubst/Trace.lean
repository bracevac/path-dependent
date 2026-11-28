import ReachSubst.Closed
import Coercions.PDot.Source.Reduction

/-!
# The closed caller reaches the substituted body (GDOT-33, new)

A finite trace of the program `P` of `ReachSubst/Closed.lean` under the pinned reduction
`PDot.Source.Red`, unchanged, from the configuration with the empty store.

```text
⟨∅, P⟩   ⟼   ⟨o ↦ vO,  let h = λ(x : TB). e_rev(x) in h o⟩
         ⟼   ⟨o ↦ vO, h ↦ λ(x : TB). e_rev(x),  h o⟩
         ⟼   ⟨o ↦ vO, h ↦ λ(x : TB). e_rev(x),  e_rev(o)⟩
```

* `γ1`, `γ2`: the stores after the first and the second allocation.
* `h_get`: **the store lookup of `h`**: the function stored at `h`, read in the scope of `o` and
  `h`.  `Store.get` weakens what it reads: the parameter annotation and the body are the stored
  ones renamed past `h`, under the parameter.  `body_weaken`: that renamed body is the generic
  reverse literal at the parameter, in the larger scope.  `h_lookups`: the lookup closure that
  the rule `red_app` asks for.
* `reduct_eq`: **the body that `red_app` produces**, the looked-up body with the argument `o`
  substituted for its parameter, is the term `reduct`: the reverse literal with `o` at the place
  of the parameter, in the scope of `o` and `h`.  `reduct_ty_eq`: the dependent result type of
  the call, with the same substitution, is the type `μ(z. …o…)` of `call_typed`.
* `step1`, `step2`: the two allocations, by `red_let_val`.  `step3`: **the application step**, by
  `red_app`, from the call to the substituted body, in the same store.
* `trace`: the three steps, `Reds`.

The trace says what the closed program reaches.  It is not a typing of configurations and no
preservation theorem is stated or used.
-/

namespace ReachSubst

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Conf Red Reds Step Lookups LStep)
open SealSource
open TermSubst (TB x4)
open SubstBoundary (TrrAt drrAt)

/-- The store after the first allocation: `o ↦ vO`. -/
abbrev γ1 : Store (([] : Sig),x) := Store.nil.cons vO

/-- The store after the second allocation: `o ↦ vO, h ↦ λ(x : TB). e_rev(x)`. -/
abbrev γ2 : Store ((([] : Sig),x),x) := γ1.cons lamV

/-- The stored body, renamed past `h` under its parameter, is the generic reverse literal at the
parameter in the scope of `o`, `h` and the parameter. -/
theorem body_weaken :
    erevX.rename (Rename.succ (k := .var)).lift
      = .val (.new (TrrAt (x4 (t := ((([] : Sig),x),x)))) (drrAt x4)) := rfl

/-- **The store lookup of `h`.** -/
theorem h_get :
    γ2.get .here = .lam TB (.val (.new (TrrAt (x4 (t := ((([] : Sig),x),x)))) (drrAt x4))) :=
  rfl

/-- The lookup closure for the rule `red_app`. -/
theorem h_lookups :
    Lookups γ2 (.defp (.var .here))
      (.defv (.lam TB (.val (.new (TrrAt (x4 (t := ((([] : Sig),x),x)))) (drrAt x4))))) :=
  Lookups.single (LStep.var_of_get h_get)

/-- **The body that the application step produces**: the looked-up body with `o` for its
parameter. -/
theorem reduct_eq :
    (Tm.val (.new (TrrAt (x4 (t := ((([] : Sig),x),x)))) (drrAt x4))).substPath
        (.var (.there .here)) = reduct := rfl

/-- The dependent result type of the call, with `o` for the parameter. -/
theorem reduct_ty_eq :
    (Ty.mu (TrrAt (x4 (t := ((([] : Sig),x),x))))).substPath (.var (.there .here))
      = .mu (TrrAt o5) := rfl

/-- The first allocation. -/
theorem step1 :
    Red ⟨([] : Sig), Store.nil, P⟩ ⟨(([] : Sig),x), γ1, .lett (.val lamV) callTm⟩ Rename.succ :=
  .red_let_val

/-- The second allocation. -/
theorem step2 :
    Red ⟨(([] : Sig),x), γ1, .lett (.val lamV) callTm⟩ ⟨((([] : Sig),x),x), γ2, callTm⟩
      Rename.succ :=
  .red_let_val

/-- **The application step**: from the call to the substituted body, in the same store. -/
theorem step3 :
    Red ⟨((([] : Sig),x),x), γ2, callTm⟩ ⟨((([] : Sig),x),x), γ2, reduct⟩ Rename.id :=
  .red_app h_lookups

/-- **The trace**: the closed program reaches the substituted body. -/
theorem trace : Reds ⟨([] : Sig), Store.nil, P⟩ ⟨((([] : Sig),x),x), γ2, reduct⟩ :=
  .step ⟨_, step1⟩ (.step ⟨_, step2⟩ (.step ⟨_, step3⟩ .refl))

end ReachSubst

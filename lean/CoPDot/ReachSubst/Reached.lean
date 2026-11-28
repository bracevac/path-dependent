import ReachSubst.Trace

/-!
# The substituted body has no typing in the context of the call (GDOT-33, new)

The conditional theorem `rev_gen` of `ReachSubst/General.lean`, with its hypotheses **proved for
the two contexts of the closed program** `P`.  The context is no longer `o : ⊤`: `o` is declared
at the recursive type of its literal, and the call has the function variable `h`.

* `ρs`, `σs`: environments of the first and second model for `G* = o : O`.  `sat_Gs1`, `sat_Gs2`:
  **`o` is in the denotation of `O = μ(o. {B : o.B..o.B})`** in both: the bounds are the member
  itself, so the declaration is true whatever the member of `o` is: all values in the first
  model, none in the second.  `satCl_Δs`: the claim of the tree `I_O`, `o.B : ⊤..⊤`, is true in
  the first model.
* `ρh`, `σh`: the same with a value for `h`.  `sat_Gh1`, `sat_Gh2`: **`h` is in the denotation of
  its function type** `∀(x : TB) μ(z. …)`: its value has no application result.  `satCl_Δh`: the
  lifted claims.  A derivation that uses `h` is covered: soundness is for every derivation in the
  context with `h`.
* `star_not_typed`: **the reverse literal at `o` has no typing at any type in `G*; Δ*`.**
* `reached_not_typed`: **the exact body that the call reduces to has no typing at any type in the
  context and claim environment of the call**, `G*, h : …; Δ*↑`.  Both rules for the stored
  literal, every fitting interface tree of the literal and every typing of it are excluded, as
  in `rev_gen`; the pDOT premise of the opened rule is excluded in the context with `o : O` and
  `h`.
* `arg_not_pdot`: the argument of the call has no pDOT typing at the parameter type in the
  context of the call (the second model satisfies that context, and the member `B` of `o` is
  empty in it).
* `reached_subst`: **the substitution instance at the call**: the body of the function is typed
  under its parameter in the context of the call, the argument is typed, and the substituted
  body is not.
* `reached_boundary`: the checked combination: the closed program is typed; it reduces to the
  configuration of the call and then, by the application step, to the substituted body; the call
  is typed in the context and claim environment that the derivation of the program has there;
  the substituted body is not typed there, at any type.

**Scope.**  The context and the claim environment are fixed: they are the ones of the given
derivation of `P`, with the interface tree `I_O` at the outer `let`.  The statement is not that
the reached configuration has no typing under another context for its store
(`ReachSubst/Control.lean` has one), and not a failure of a preservation theorem for
configurations, which is not stated here.
-/

namespace ReachSubst

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy Store Conf Red Reds)
open SealSource
open SelfAlloc (lB)
open TermSubst (TB x4 o4)
open SubstBoundary

/-! ## The context after the first allocation -/

abbrev ρs : Env M1 (([] : Sig),x) := econs (e0 M1) Vl.o
abbrev σs : Env M2 (([] : Sig),x) := econs (e0 M2) Vl.o

/-- `o` is in the denotation of `O`, in the first model. -/
theorem sat_Gs1 : Sat ρs Gs :=
  sat_cons (G := Ctx.nil) (S := OTy) (fun y => nomatch y)
    (show den (M := M1) OTy (e0 M1) Vl.o from ⟨fun _ h => h, fun _ h => h⟩)

/-- `o` is in the denotation of `O`, in the second model, where its member is empty. -/
theorem sat_Gs2 : Sat σs Gs :=
  sat_cons (G := Ctx.nil) (S := OTy) (fun y => nomatch y)
    (show den (M := M2) OTy (e0 M2) Vl.o from ⟨fun _ h => h, fun _ h => h⟩)

theorem full_s : Full ρs := full_econs full_e0 (v := Vl.o) (by intro h; cases h)

/-- The claim of `I_O` is true in the first model. -/
theorem satCl_Δs : SatCl ρs Δs :=
  satCl_cons (satCl_empty (e0 M1)) Vl.o _ (fun l A L U h => by
    obtain ⟨f, hf, _, rfl⟩ := claims_mem _ l A L U h
    have hf' : f ∈ [(([] : List Label),
        (⟨lB, .sel (.var .here) lB, .top, .top⟩ : SDecl ((([] : Sig),x))))] := hf
    cases List.mem_singleton.mp hf'
    exact ⟨fun _ _ => full_eval full_s l, fun _ _ => trivial⟩)

/-- **The reverse literal at `o` has no typing at any type in `G*; Δ*`.** -/
theorem star_not_typed (T : Ty (([] : Sig),x)) :
    ¬ Nonempty (STy Gs Δs (.val (.new (TrrAt (o4 (t := ([] : Sig)))) (drrAt o4))) T) :=
  rev_gen full_s sat_Gs1 satCl_Δs sat_Gs2
    (fun _ => by
      show Vl.o ≠ Vl.g
      intro e
      cases e) T

/-! ## The context of the call -/

abbrev ρh : Env M1 ((([] : Sig),x),x) := econs ρs Vl.o
abbrev σh : Env M2 ((([] : Sig),x),x) := econs σs Vl.o

/-- `h` is in the denotation of its function type, in the first model: its value has no
application result. -/
theorem sat_Gh1 : Sat ρh Gh :=
  sat_cons sat_Gs1 (show den (M := M1) Th ρs Vl.o from fun _ _ _ happ => nomatch happ.1)

/-- The same in the second model. -/
theorem sat_Gh2 : Sat σh Gh :=
  sat_cons sat_Gs2 (show den (M := M2) Th σs Vl.o from fun _ _ _ happ => nomatch happ.1)

theorem full_h : Full ρh := full_econs full_s (v := Vl.o) (by intro h; cases h)

/-- The lifted claims are true. -/
theorem satCl_Δh : SatCl ρh Δh := satCl_lift satCl_Δs Vl.o

/-- **The exact body that the call reduces to has no typing at any type, in the context and
claim environment of the call.** -/
theorem reached_not_typed (T : Ty ((([] : Sig),x),x)) : ¬ Nonempty (STy Gh Δh reduct T) :=
  rev_gen full_h sat_Gh1 satCl_Δh sat_Gh2
    (fun _ => by
      show Vl.o ≠ Vl.g
      intro e
      cases e) T

/-- **The argument of the call has no pDOT typing at the parameter type** in the context of the
call: it is typed by the claim alone.  With `rev_lit_opened`, the instance is outside both
substitution theorems of GDOT-31. -/
theorem arg_not_pdot : ¬ Nonempty (HasTy Gh (.path (.var (.there .here))) TB) := fun ⟨d⟩ => by
  have h := sty_sound (M := M2) (embed d SCl.empty) _ rfl σh sat_Gh2 (satCl_empty σh)
  have h' : Vl.o = Vl.g := h.1 Vl.o trivial
  cases h'

/-! ## The substitution instance and the combination -/

/-- **The substitution instance at the call.**  In the context and claim environment of the
call: the body of the function is typed under its parameter; the argument is typed at the
parameter type; the body with the argument for the parameter is not typed. -/
theorem reached_subst :
    Nonempty (STy (Gh.cons TB) Δh.lift
        (.val (.new (TrrAt (x4 (t := ((([] : Sig),x),x)))) (drrAt x4))) (.mu (TrrAt x4))) ∧
      Nonempty (STy Gh Δh (.path (.var (.there .here))) TB) ∧
      ¬ Nonempty (STy Gh Δh
        ((Tm.val (.new (TrrAt (x4 (t := ((([] : Sig),x),x)))) (drrAt x4))).substPath
          (.var (.there .here)))
        ((Ty.mu (TrrAt (x4 (t := ((([] : Sig),x),x))))).substPath (.var (.there .here)))) :=
  ⟨⟨rev_lit Gh Δh.lift⟩, ⟨arg_typed⟩, reached_not_typed _⟩

/-- **The checked combination.**  The closed program has a source derivation; it reduces to the
call and, by the application step, to the substituted body; the call is typed in the context
and claim environment of that derivation at the call; the substituted body has no typing there,
at any type. -/
theorem reached_boundary :
    Nonempty (STy Ctx.nil SCl.empty P .top) ∧
      Reds ⟨([] : Sig), Store.nil, P⟩ ⟨((([] : Sig),x),x), γ2, callTm⟩ ∧
      Red ⟨((([] : Sig),x),x), γ2, callTm⟩ ⟨((([] : Sig),x),x), γ2, reduct⟩ Rename.id ∧
      Nonempty (STy Gh Δh callTm (.mu (TrrAt o5))) ∧
      ∀ T : Ty ((([] : Sig),x),x), ¬ Nonempty (STy Gh Δh reduct T) :=
  ⟨⟨P_typed⟩, .step ⟨_, step1⟩ (.step ⟨_, step2⟩ .refl), step3, ⟨call_typed⟩, reached_not_typed⟩

end ReachSubst

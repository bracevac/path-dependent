import NestedStore.Candidate

/-!
# The store of `Candidate.lean` is the accepted one (GDOT-14; two more references for GDOT-15)

*Changed for GDOT-15:* the references `NestedBoundary.onm` and `NestedBoundary.nested_prog`, the
accepted program, are extracted as well; `NestedMachine/Candidate.lean` compares the erasure of
its annotated term with it.

This project does not import the accepted project of GDOT-12.  The declarations in the four
reference namespaces below are extracted by a script, verbatim, from the accepted
`probes/nested-boundary/` (sha256 of each file beside it); only the namespaces and the opens they
need are supplied.

* `erase₀`: **the source erasure of the store is the accepted store `γ₀`** of the allocated
  candidate, by `rfl`: the outer literal, its type, the nested literal with the type `C1`, the
  definition `A = w.A`, the method with the parameter annotation `w.A`, and the labels.
  `value_erase₀`: the stored value erases to the accepted outer literal.
* `ctx₀`: the context is the accepted one.  `C1_is_T1`, `To_exact`, `on_exact`.

Reference files under notes-gdot/probes/nested-boundary:
  SealStore/Examples.lean  (LA)
    ffc824f9c2750221d5731bec1b78f467aa24cc4504572092b70bfbbf7b07ec88
  SealMachine/Traces.lean  (lm, T1)
    75a5aaccd78e69564fb8a7b4140c74e34be0981b0a1038c57d4d652a28ba676e
  SealSource/Examples.lean  (zA)
    a4b71c840a900aebfdf62dfbe6637f79f68e6166a3893a3ccbb752e35603c9f1
  NestedBoundary/Candidate.lean  (S1, ln, C1, cycDefs, innerDefs, To, outerDefs, outerLit, o, on, onm, nested_prog, γ₀)
    e9c69354af49aac9fd7948cd3f60905cce0f2b3e5086242fa25d13a48a9cc679
  NestedBoundary/NoEvidence.lean  (Γ₀)
    ee9542fbd46159e686e6809d38249ae48955b8e20d96a6b8db4877ad3d7e2af5
-/

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store)

namespace SealStore.Examples

abbrev LA : Label := .typ 0

end SealStore.Examples

namespace SealMachine.Traces
open SealStore.Examples

abbrev lm : Label := .trm 0

abbrev T1 {s : Sig} : Ty (s,x) :=
  .and (.rcd (.typ LA (.sel (.var .here) LA) (.sel (.var .here) LA)))
    (.rcd (.trm lm (.all (.sel (.var .here) LA) (.sel (.var (.there .here)) LA))))

end SealMachine.Traces

namespace SealSource.Examples
open SealStore.Examples

abbrev zA {s : Sig} : Ty (s,x) := .sel (.var .here) LA

end SealSource.Examples

namespace NestedBoundary
open SealStore.Examples
open SealMachine.Traces
open SealSource.Examples

abbrev S1 : Sig := ([] : Sig),x

abbrev ln : Label := .trm 1

abbrev C1 {s : Sig} : Ty ((s,x),x) :=
  .and (.rcd (.typ (.typ 0) (.sel (.var .here) (.typ 0)) (.sel (.var .here) (.typ 0))))
    (.rcd (.trm (.trm 0) (.all (.sel (.var .here) (.typ 0)) (.sel (.var (.there .here)) (.typ 0)))))

abbrev cycDefs {s : Sig} : Defs (s,x) :=
  .cons (.cons .nil (.typ LA zA)) (.trm lm (.defv (.lam zA (.path (.var .here)))))

abbrev innerDefs {s : Sig} : Defs ((s,x),x) := cycDefs

abbrev To {s : Sig} : Ty (s,x) := .rcd (.trm ln (.mu C1))

abbrev outerDefs {s : Sig} : Defs (s,x) := .cons .nil (.trm ln (.defv (.new C1 innerDefs)))

abbrev outerLit : Val [] := .new To outerDefs

abbrev o : Path S1 := .var .here

abbrev on : Path S1 := o.sel ln

abbrev onm : Path S1 := on.sel lm

abbrev nested_prog : Tm [] := .lett (.val outerLit) (.app onm on)

abbrev γ₀ : Store S1 := Store.nil.cons outerLit

abbrev Γ₀ : Ctx S1 := Ctx.nil.cons (.mu To)

end NestedBoundary

namespace NestedStore.Candidate

/-- **The source erasure of the store is the accepted store of the allocated candidate.** -/
theorem erase₀ : σ₀.plain.erase = NestedBoundary.γ₀ := rfl

/-- The stored value erases to the accepted outer literal. -/
theorem value_erase₀ : v₀.erase = NestedBoundary.outerLit := rfl

/-- The context is the accepted one. -/
theorem ctx₀ : LocSeals.Witness.Γ₀ = NestedBoundary.Γ₀ := rfl

/-- The type of the nested literal is the accepted `C1`, which is the accepted `T1`. -/
theorem C1_exact {s : Sig} : (LocSeals.Witness.C1 : Ty ((s,x),x)) = NestedBoundary.C1 := rfl
theorem C1_is_T1 {s : Sig} : (LocSeals.Witness.C1 : Ty ((s,x),x)) = SealMachine.Traces.T1 := rfl

theorem To_exact {s : Sig} : (LocSeals.Witness.To : Ty (s,x)) = NestedBoundary.To := rfl
theorem on_exact : LocSeals.Witness.on = NestedBoundary.on := rfl

end NestedStore.Candidate

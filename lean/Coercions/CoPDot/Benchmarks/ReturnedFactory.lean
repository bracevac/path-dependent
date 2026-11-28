import Coercions.CoPDot.PDot.Syntax

/-!
# Returned cyclic factory benchmark

`let g = λ(u : ⊤). ν(z : {n : μ(w. C(w))}) { n = ν(w : C(w)) { A = w.A; m = λ(v : w.A). v } }
 in let o = g g in o.n.m o.n`
where `C(w) = {A : w.A..w.A} ∧ {m : ∀(v : w.A) w.A}`.
-/

namespace CoPDot.Benchmarks.ReturnedFactory

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)

abbrev LA : Label := .typ 0
abbrev lm : Label := .trm 0
abbrev ln : Label := .trm 1

abbrev zA {s : Sig} : Ty (s,x) := .sel (.var .here) LA

abbrev C1 {s : Sig} : Ty ((s,x),x) :=
  .and (.rcd (.typ LA (.sel (.var .here) LA) (.sel (.var .here) LA)))
    (.rcd (.trm lm (.all (.sel (.var .here) LA) (.sel (.var (.there .here)) LA))))

abbrev cycDefs {s : Sig} : Defs (s,x) :=
  .cons (.cons .nil (.typ LA zA)) (.trm lm (.defv (.lam zA (.path (.var .here)))))

abbrev innerDefs {s : Sig} : Defs ((s,x),x) := cycDefs
abbrev To {s : Sig} : Ty (s,x) := .rcd (.trm ln (.mu C1))
abbrev outerDefs {s : Sig} : Defs (s,x) := .cons .nil (.trm ln (.defv (.new C1 innerDefs)))
abbrev candVal {s : Sig} : Val s := .new To outerDefs
abbrev cand {s : Sig} : Tm s := .val candVal

abbrev S0 : Sig := []
abbrev S1 : Sig := S0,x
abbrev S2 : Sig := S1,x
abbrev g1 : Path S1 := .var .here
abbrev o : Path S2 := .var .here
abbrev on : Path S2 := o.sel ln
abbrev onm : Path S2 := on.sel lm

/-- `let g = λ(u : ⊤). cand in let o = g g in o.n.m o.n`. -/
abbrev ret_prog : Tm [] :=
  .lett (.val (.lam .top cand)) (.lett (.app g1 g1) (.app onm on))

end CoPDot.Benchmarks.ReturnedFactory

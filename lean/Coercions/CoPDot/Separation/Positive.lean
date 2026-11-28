import Coercions.CoPDot.Separation.SealSourceOld

/-!
# The candidate, and its typing by the source rules (GDOT-11)

The closed program of the separation, with its literal and parameter annotations:

```text
let x = ν(z : {A : z.A..z.A} ∧ {m : ∀(v : z.A) z.A}) { A = z.A; m = λ(v : z.A). v } in x.m x
```

* `cyc_prog`: the term.  It is the term `SealSourceOld.Examples.cyc_prog` of the accepted source
  front end, which is the erasure of the accepted `prog1`.
* `cyc_src`: **the program is typed by the source rules**, at `⊤`: the derivation of the accepted
  `SealSourceOld/Examples.lean`, with the interface `A : ⊤..⊤ as z.A` supplied by the derivation.

`SealSourceOld/Rules.lean` in this project is a byte-identical copy of the accepted one: the source
judgments, over the pinned source syntax, with no import but the pinned source typing.  The
definitions of this module (`LA`, `lm`, `zA`, `T1`, `cyc_prog`, `cycI`, `single`, `cyc_src`) are
copied from the accepted `SealStore/Examples.lean`, `SealMachine/Traces.lean` and
`SealSourceOld/Examples.lean`, with the same text for the terms.  The safety of the program is
proved in the accepted projects and is not repeated here.
-/

namespace SourceSeparation

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source
open SealSourceOld

abbrev LA : Label := .typ 0
abbrev lm : Label := .trm 0

/-- `z.A`. -/
abbrev zA {s : Sig} : Ty (s,x) := .sel (.var .here) LA

/-- `{A : z.A..z.A} ∧ {m : ∀(v : z.A) z.A}`, under the self. -/
abbrev T1 {s : Sig} : Ty (s,x) :=
  .and (.rcd (.typ LA (.sel (.var .here) LA) (.sel (.var .here) LA)))
    (.rcd (.trm lm (.all (.sel (.var .here) LA) (.sel (.var (.there .here)) LA))))

/-- `let x = ν(z : {A : z.A..z.A} ∧ {m : ∀(v : z.A) z.A}) {A = z.A; m = λ(v : z.A). v} in x.m x`. -/
abbrev cyc_prog : Tm [] :=
  .lett (.val (.new T1
      (.cons (.cons .nil (.typ LA zA)) (.trm lm (.defv (.lam zA (.path (.var .here))))))))
    (.app ((Path.var .here).sel lm) (.var .here))

/-- The interface `A : ⊤..⊤ as z.A`. -/
abbrev cycI {s : Sig} : List (SDecl (s,x)) := [⟨LA, zA, .top, .top⟩]

/-- A family over an interface with one declaration. -/
def single {s : Sig} {e₀ : SDecl s} {X : SDecl s → Type} (f : X e₀) : ∀ e, e ∈ [e₀] → X e :=
  fun _ he => (List.mem_singleton.mp he) ▸ f

/-- **The program is typed by the source rules**, at `⊤`. -/
def cyc_src : STy .nil SCl.empty cyc_prog .top :=
  .ty_let_seal (T := T1) (U := .top) cycI
    (.ty_defs_cons (.ty_defs_one .ty_def_typ) (.ty_def_all (.ty_all_intro (.ty_var rfl))) rfl)
    (by decide)
    (fun e he => by cases List.mem_singleton.mp he; rfl)
    (single (.inj (U := .top) rfl))
    (single .top)
    (.ty_sub
      (.ty_all_elim (S := zA) (T := .sel (.var (.there .here)) LA)
        (.ty_new_elim (.ty_sub (.ty_rec_elim (T := T1) (.ty_var rfl)) .subtyp_and12))
        (.ty_sub (.ty_var rfl)
          (.subtyp_trans .subtyp_top (.subtyp_sel2 (T := .top) (.ty_claim rfl)))))
      .subtyp_top)

theorem cyc_source_typed : Nonempty (STy .nil SCl.empty cyc_prog .top) := ⟨cyc_src⟩

end SourceSeparation

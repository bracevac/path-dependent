import Coercions.CoPDot.Checker.Core

/-!
# M3/M4: refusals

* `bad_refused`, `bad_untypable` (checked): `ν(z : {A : ⊤..⊥}) { A = ⊤ }` is refused, and **it has
  no derivation at any type**: every derivation of a literal goes through its definitions at its
  precise annotation, and `A = ⊤` is typed only at `{A : ⊤..⊤}`.
* `letDep_refused`, `letDep_typable` (checked): a function whose body is a `let` with body type
  `y.A`, bound by a `let`.  The checker infers the function's type; the body type mentions the
  bound variable `y` and does not strengthen (`strTy`), so the function gets no type, and the
  term is refused.  It is typable, with `y.A` subsumed to `⊤`.  A refusal is not a proof of
  untypability.
-/

namespace CoPDot.Checker.Refusals

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSourceW
open CoPDot.CoreReview (STyA SDefA SDefsA SSubA)

/-! ## An ill-typed literal -/

abbrev LA : Label := .typ 460
abbrev badT {s : Sig} : Ty (s,x) := .rcd (.typ LA .top .bot)
abbrev badDs {s : Sig} : Defs (s,x) := .cons .nil (.typ LA .top)
abbrev bad : Tm [] := .val (.new badT badDs)

theorem bad_refused : check 30 bad .top = .reject := by decide +kernel

theorem defs_bad {s : Sig} {G : Ctx (s,x)} {Δ : SCl (s,x)} {r : Path (s,x)}
    (d : SDefsA G Δ r badDs badT) : False := by
  cases d with
  | ty_defs_one d => cases d

theorem lit_bad {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {V : Ty s} (d : STyA G Δ t V) :
    t = .val (.new badT badDs) → False := by
  intro h
  match d with
  | .ty_new_intro dd => cases h; exact defs_bad dd
  | .ty_new_pub _ dd _ _ => cases h; exact defs_bad dd
  | .ty_sub d₁ _ => exact lit_bad d₁ h
  | .ty_var _ => cases h
  | .ty_all_intro _ => cases h
  | .ty_all_elim _ _ => cases h
  | .ty_new_elim _ => cases h
  | .ty_rcd_intro _ => cases h
  | .ty_let _ _ => cases h
  | .ty_sngl _ _ => cases h
  | .ty_path_elim _ _ => cases h
  | .ty_rec_intro _ => cases h
  | .ty_rec_elim _ => cases h
  | .ty_and_intro _ _ => cases h
  | .ty_sngl_refl _ => cases h
  | .ty_claim _ => cases h
  | .ty_let_tree _ _ _ _ => cases h

/-- **The literal is untypable**, at every type and in every context and claim environment. -/
theorem bad_untypable {G : Ctx []} {Δ : SCl []} (T : Ty []) : ¬ Nonempty (STyA G Δ bad T) :=
  fun ⟨d⟩ => lit_bad d rfl

/-! ## A `let` whose body type mentions its variable, in an inferred function -/

abbrev LA2 : Label := .typ 461
abbrev lm2 : Label := .trm 461

/-- `{A : ⊤..⊤} ∧ {m : ∀(v : ⊤) z.A}`. -/
abbrev TY {s : Sig} : Ty (s,x) :=
  .and (.rcd (.typ LA2 .top .top)) (.rcd (.trm lm2 (.all .top (.sel (.var (.there .here)) LA2))))

/-- `{ A = ⊤; m = λ(v : ⊤). v }`. -/
abbrev dsY {s : Sig} : Defs (s,x) :=
  .cons (.cons .nil (.typ LA2 .top)) (.trm lm2 (.defv (.lam .top (.path (.var .here)))))

/-- `let f = λ(u : ⊤). (let y = ν(z : TY) dsY in y.m y) in f`: the body of the function has the
type `y.A`, which mentions `y`. -/
abbrev letDep : Tm [] :=
  .lett (.val (.lam .top (.lett (.val (.new TY dsY))
    (.app ((Path.var .here).sel lm2) (.var .here))))) (.path (.var .here))

theorem letDep_refused : check 30 letDep .top = .reject := by decide +kernel

/-- The inner literal at its precise type: `v : ⊤ <: z.A` by the precise lower bound. -/
def litY {s : Sig} (G : Ctx s) (Δ : SCl s) : STyA G Δ (.val (.new TY dsY)) (.mu TY) :=
  .ty_new_intro (.ty_defs_cons (.ty_defs_one .ty_def_typ)
    (.ty_def_all (.ty_all_intro (.ty_sub (.ty_var rfl)
      (.subtyp_sel2 (T := .top) (.ty_sub (.ty_var rfl) .subtyp_and11))))) rfl)

/-- **It is typable**: the inner `let` at `⊤`, by subsumption of `y.A`. -/
def letDep_ty : STyA .nil SCl.empty letDep .top :=
  .ty_let (T := .all .top .top)
    (.ty_all_intro
      (.ty_let (T := .mu TY) (litY _ _)
        (.ty_sub
          (.ty_all_elim (S := .top) (T := .sel (.var (.there .here)) LA2)
            (.ty_new_elim (.ty_sub (.ty_rec_elim (T := TY) (.ty_var rfl)) .subtyp_and12))
            (.ty_sub (.ty_var rfl) .subtyp_top))
          .subtyp_top)))
    (.ty_sub (.ty_var rfl) .subtyp_top)

theorem letDep_typable : Nonempty (STyA .nil SCl.empty letDep .top) := ⟨letDep_ty⟩

end CoPDot.Checker.Refusals

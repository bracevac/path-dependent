import CoPDot.Checker.Core
import CoPDot.CoreReview.Retain
import OptWApps

/-!
# M3: refusals

* `bad_refused`, `bad_untypable` (checked): `ν(z : {A : ⊤..⊥}) { A = ⊤ }` is refused, and **it has
  no derivation at any type**: every derivation of a literal goes through its definitions at its
  precise annotation, and `A = ⊤` is typed only at `{A : ⊤..⊤}`.
* `option_refused`, `option_typable` (checked): **the Option module at its exported interface is
  refused, and it is typable** (the accepted `OptW.modExport_w`, through `retain`).  A refusal is
  not a proof of untypability.  The accepted derivation uses `μ`-to-`μ` subtyping (`subtyp_mu`),
  which the checker does not attempt.
* `letLam_refused`, `letLam_typable` (checked): a function whose body is a `let`, bound by a
  `let`: the checker infers no type for a `let` (`inferTm`), and the term is typable.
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

/-! ## A refused benchmark that is typable -/

theorem option_refused :
    check 30 (.val OptQ.modP) (OptQ.E OptQ.hoptionModT) = .reject := by
  decide +kernel

theorem option_typable :
    Nonempty (STyA .nil SCl.empty (.val OptQ.modP) (OptQ.E OptQ.hoptionModT)) :=
  ⟨CoPDot.CoreReview.retain (OptW.modExport_w _)⟩

/-! ## A `let` in an inferred function -/

/-- `let f = λ(u : ⊤). (let y = u in y) in f`. -/
abbrev letLam : Tm [] :=
  .lett (.val (.lam .top (.lett (.path (.var .here)) (.path (.var .here))))) (.path (.var .here))

theorem letLam_refused : check 30 letLam .top = .reject := by decide +kernel

def letLam_ty : STyA .nil SCl.empty letLam .top :=
  .ty_let (T := .all .top .top)
    (.ty_all_intro (.ty_let (T := .top) (.ty_var rfl) (.ty_var rfl)))
    (.ty_sub (.ty_var rfl) .subtyp_top)

theorem letLam_typable : Nonempty (STyA .nil SCl.empty letLam .top) := ⟨letLam_ty⟩

end CoPDot.Checker.Refusals

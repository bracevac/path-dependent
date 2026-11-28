import Coercions.CoPDot.Separation.Views.View

/-!
# The bad-bounds boundary

`litB` is the closed precise literal `ν(x : {A : ⊤..⊤}) {A = ⊤}`.

* `no_bad_evidence`: under its implementation self, in the empty context, at the relation
  `V-New` uses, **no** path evidence has the type `{A : ⊤..⊥}`.  Proof: the literal is typed, so it
  can be allocated in a typed store; the evidence, opened at the allocated root, would give the
  coercion `dn ; up : ⊤ <: ⊥` over that store, against `StoreTy.consistent`.
  `no_bad_view` is the instance for a view.  The hypotheses that are used are visible in the
  statement and the proof: the empty context, the typed literal `litB_typed`.
* `no_bad_nested_evidence`: the same for the nested literal `ν(x){a = ν(w){A = ⊤}}`, at any type
  with bounds `⊤..⊥`.

What the claimed interface would justify if it were assumed:

* `bad_self_coercion`: under a self **assumed** at `{A : ⊤..⊥}`, `dn (var x) A ; up (var x) A`
  is a typed coercion from `⊤` to `⊥`.
* `bad_nested_coercion`: under a self assumed at `{a : μ(w. {A : ⊤..⊥})}`, the same through the
  field `a`, and with it a typed coercion between the opened member declarations
  `{A : ⊤..⊤} <: {A : ⊤..⊥}`.

The last two are typings under an assumed context.  They show that evidence checked under the
interface it is meant to justify proves anything.  They are not closed counterexamples to a
particular introduction rule: that would also need the rule and, for the nested case, a way to
pass from the opened declarations to the recursive field types, which this calculus does not
have as a coercion.
-/

namespace CoPDotViews.BadBounds

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv)
open PinnedPDot.Ann
open PinnedPDot.Eval (Joinable)
open PinnedPDot.Store (AStore StoreTy SubTyped)

abbrev S1 : Sig := ([] : Sig),x

abbrev LA : Label := .typ 0
abbrev la : Label := .trm 0

/-- `{A : ⊤..⊤}`, the implementation type. -/
abbrev TA {s : Sig} : Ty s := .rcd (.typ LA .top .top)
/-- `{A : ⊤..⊥}`, the claimed interface. -/
abbrev IA {s : Sig} : Ty s := .rcd (.typ LA .top .bot)

/-- `ν(x : {A : ⊤..⊤}) {A = ⊤}`. -/
abbrev litB : AVal [] := .new TA (.cons .nil (.typ LA .top))

theorem litB_typed (J : PRel []) : VTy J Ctx.nil litB (.mu TA) := .new (.one .typ)

/-- Evidence typed under a self binder, opened at the allocated root. -/
theorem open_at_root {s : Sig} {J₁ J₂ : PRel (s,x)} (hJ : ∀ p q, J₁ p q → J₂ p q) {Γ : Ctx s}
    {T U : Ty (s,x)} {E : PEv (s,x)} (h : PTy J₁ (Γ.consSelf T) E U) :
    PTy J₂ (Γ.cons (.mu T)) (E.esubst PinnedPDot.Store.ESub.openRoot) U := by
  have h' := h.esubst (SubTyped.openRoot hJ Γ T)
  rw [PinnedPDot.Store.ESub.openRoot_paths, PinnedPDot.Ann.Ty.subst_id] at h'
  exact h'

/-- The empty scope has no paths. -/
theorem no_path_nil : ∀ (_ : Path ([] : Sig)), False
  | .var y => nomatch y
  | .sel p _ => no_path_nil p

/-- Over the empty scope every relation, lifted under one binder, is included in the lookup
relation of any store context with one root: the lifted relation only adds reflexivity. -/
theorem lift_nil_le (J : PRel []) (V : Ty []) :
    ∀ p q, J.lift p q → Joinable (Ctx.nil.cons V) p q := by
  intro p q h
  cases h
  · exact ⟨p, .refl p, .refl p⟩
  · rename_i p' _ _
    exact (no_path_nil p').elim

/-- No evidence has the type `{A : ⊤..⊥}` under the implementation self of the closed literal,
at the relation `V-New` uses for any ambient relation `J` of the empty scope. -/
theorem no_bad_evidence (J : PRel []) (E : PEv S1) :
    ¬ PTy J.lift (Ctx.nil.consSelf TA) E IA := by
  intro hE
  have hσ : StoreTy (AStore.nil.cons litB) (Ctx.nil.cons (.mu TA)) := .cons .nil (litB_typed _)
  have hE' := open_at_root (lift_nil_le J (.mu TA)) hE
  exact hσ.consistent (.seq (.dn hE') (.up hE'))

/-- In particular no view of that literal has the member `A` at `⊤..⊥`. -/
theorem no_bad_view (J : PRel []) :
    ¬ ∃ E : PEv S1, E.path = .var .here ∧ PTy J.lift (Ctx.nil.consSelf TA) E IA :=
  fun ⟨E, _, hE⟩ => no_bad_evidence J E hE

/-- `{a : μ(w. {A : ⊤..⊤})}`. -/
abbrev TN : Ty S1 := .rcd (.trm la (.mu TA))

/-- `ν(x) {a = ν(w : {A : ⊤..⊤}) {A = ⊤}}`, with the witness `sel (var x) a`. -/
abbrev litN : AVal [] :=
  .new TN (.cons .nil (.new la TA (.cons .nil (.typ LA .top)) (.sel (.var .here) la)))

theorem litN_typed (J : PRel []) : VTy J Ctx.nil litN (.mu TN) :=
  .new (.one (.new rfl (.sel .var) rfl (.one .typ)))

/-- Under the implementation self of the nested literal no evidence has a declaration of `A` at
`⊤..⊥`, for any path. -/
theorem no_bad_nested_evidence (J : PRel []) (E : PEv S1) :
    ¬ PTy J.lift (Ctx.nil.consSelf TN) E IA := by
  intro hE
  have hσ : StoreTy (AStore.nil.cons litN) (Ctx.nil.cons (.mu TN)) := .cons .nil (litN_typed _)
  have hE' := open_at_root (lift_nil_le J (.mu TN)) hE
  exact hσ.consistent (.seq (.dn hE') (.up hE'))

/-! ## Under the claimed interface, assumed -/

/-- Under a self assumed at `{A : ⊤..⊥}` the finite coercion `dn ; up` is typed from `⊤` to
`⊥`. -/
theorem bad_self_coercion {s : Sig} (J : PRel (s,x)) (Γ : Ctx s) :
    CTy J (Γ.consSelf IA) (.seq (.dn (.var .here) LA) (.up (.var .here) LA)) .top .bot :=
  .seq (.dn .var) (.up .var)

/-- `{a : μ(w. {A : ⊤..⊥})}`, the claimed nested interface. -/
abbrev IN {s : Sig} : Ty (s,x) := .rcd (.trm la (.mu IA))

/-- Evidence for `x.a` at the bad declaration, from the assumed interface. -/
abbrev RN {s : Sig} : PEv (s,x) := .unfold (.sel (.var .here) la)

theorem RN_typed {s : Sig} (J : PRel (s,x)) (Γ : Ctx s) : PTy J (Γ.consSelf IN) RN IA :=
  PTy.unfold (T := IA) (.sel .var)

/-- Under a self assumed at the bad nested interface: `⊤ <: ⊥`, and the coercion between the
opened member declarations. -/
theorem bad_nested_coercion {s : Sig} (J : PRel (s,x)) (Γ : Ctx s) :
    CTy J (Γ.consSelf IN) (.seq (.dn RN LA) (.up RN LA)) .top .bot ∧
      CTy J (Γ.consSelf IN) (.typ LA .id (.seq (.dn RN LA) (.up RN LA))) TA IA :=
  ⟨.seq (.dn (RN_typed J Γ)) (.up (RN_typed J Γ)),
    .typ .id (.seq (.dn (RN_typed J Γ)) (.up (RN_typed J Γ)))⟩

end CoPDotViews.BadBounds

import EmptyObj.Witness

/-!
# The annotated calculus with the empty definition list: the empty literal (GDOT-78)

**Generated.**  From `namespace EmptyC` to `end EmptyC`, this file is the text of the reviewed
query file `notes-gdot/empty-object-query/EmptyAnnotated.lean` (sha256
eedd2c89b4e906ac117ee91774999bc09d08051058d19a00170c887f4c47f7c4), unchanged.

It is true in **this** environment only: the annotated calculus of the package `tower/` has
the rule `DsTy.nil`.  The obstruction statements of the reviewed
`EmptyObstruction.lean` are true of the frozen annotated calculus and are checked there, by
`frozen/obstruction.sh`.
-/

namespace EmptyC

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Conf Reds NormForm PathSafe)
open CoPDotProbe (PRel)
open CoPDotAnn
open CoPDotEval (SealTab)
open CoPDotMach
open CoPDotBridge
open SealPaths
open SealStore
open SealSource
open Coverage
open CovOpen
open EmptyQ

/-- **The added rule**: the empty list of definitions, at `⊤`. -/
theorem ann_defs {s : Sig} (J : PRel s) (Γ : Ctx s) (r : Path s) : DsTy J Γ r .nil .top := .nil

/-- The empty literal is a typed value at `μ(x. ⊤)`, by the unchanged rule `V-New`. -/
theorem ann_value {s : Sig} (J : PRel s) (Γ : Ctx s) : VTy J Γ (.new .top .nil) (.mu .top) :=
  .new .nil

/-- The annotation of the empty literal: the literal itself, under the identity coercion. -/
abbrev emptyA {s : Sig} : ATm s := .val (.new .top .nil) .id

/-- **Exact erasure**: the internal representation of the empty object is the empty object. -/
theorem emptyA_erase {s : Sig} : (emptyA : ATm s).erase = emptyT := rfl

theorem ann_term {s : Sig} (J : PRel s) (Γ : Ctx s) : TTy J Γ emptyA (.mu .top) :=
  .val (ann_value J Γ) .id

/-- **`EmptyAnn`**, in the candidate environment. -/
theorem emptyAnn : EmptyAnn := fun J G => ⟨emptyA, ann_term J G, rfl⟩

theorem emptyA_backed {s : Sig} (Ξ : SealTab s) : (emptyA : ATm s).Backed Ξ :=
  plain_tm_backed _ _ ⟨trivial, trivial⟩

/-- **The annotation contract of the candidate target, at the empty literal.** -/
theorem telabE_at_empty {s : Sig} (G : Ctx s) (Δ : SCl s) (J : PRel s) :
    ∃ a, TTy J G a (.mu .top) ∧ a.erase = emptyT ∧ ∀ Ξ, Matches Δ Ξ → a.Backed Ξ :=
  ⟨emptyA, ann_term J G, rfl, fun Ξ _ => emptyA_backed Ξ⟩

theorem empty_adm : Adm (Eq : PRel []) .nil SealTab.empty emptyA (.mu .top) :=
  ⟨ann_term _ _, emptyA_backed _⟩

/-- **`EmptySafe`**: the closed empty literal is safe, by the rebuilt direct safety theorem and
the rebuilt lifting theorem of the annotated calculus. -/
theorem emptySafe : EmptySafe :=
  ⟨fun hc => admissible_erasure_safety empty_adm hc,
    ⟨emptyA, empty_adm, rfl, fun hc => reach_annotated empty_adm hc⟩⟩

/-- `let x = ν(x : ⊤){} in x`, annotated. -/
abbrev letEmptyA : ATm [] := .lett emptyA (.path (.var .here) (.var .here))

theorem letEmptyA_typed : TTy (Eq : PRel []) .nil letEmptyA (.mu .top) :=
  .lett (ann_term _ _) (.path .var rfl)

theorem letEmptyA_adm : Adm (Eq : PRel []) .nil SealTab.empty letEmptyA (.mu .top) :=
  ⟨letEmptyA_typed, plain_tm_backed _ _ ⟨⟨trivial, trivial⟩, trivial⟩⟩

/-- **A program that allocates the empty object is safe**: `let x = ν(x : ⊤){} in x`, at
`μ(x. ⊤)`.  The store of its run holds the empty literal. -/
theorem letEmpty_safe : SafeImage (.lett emptyT (.path (.var .here))) (.mu .top) :=
  ⟨fun hc => admissible_erasure_safety letEmptyA_adm hc,
    ⟨letEmptyA, letEmptyA_adm, rfl, fun hc => reach_annotated letEmptyA_adm hc⟩⟩

end EmptyC

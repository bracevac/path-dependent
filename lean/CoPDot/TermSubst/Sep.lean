import TermSubst.PDot
import SelfAlloc.Checks

/-!
# A path typed in the extended judgment and not in pDOT (GDOT-31, new)

The complete substitution theorem of `TermSubst/Terms.lean` asks for the replacement path typed
in the pinned pDOT judgment.  This module shows a replacement that the extended judgment types
and pDOT does not: so that hypothesis excludes it.  It is a fact about the two typings of one
path.  It is **not** a statement that a substituted sequent has no derivation.

* `Triv`: the types with no information: `⊤`, and intersections and recursive types of such.
  `triv_subst`, `triv_rename`: the class is closed under substitution and renaming.
* `triv_ty`, `triv_sub`: **in a context whose variables are all declared at such types, pDOT
  types a path only if it is a variable, and only at such a type**; and pDOT subtyping keeps the
  class upwards.  By one recursion on pDOT derivations: a record, a selection, a function type
  and a singleton are not in the class, so the rules that need a path at one of them have no
  instance.
* `no_pdot_rcd`, `no_pdot_sngl`: in such a context no path has a record type or a singleton
  type in pDOT; in particular pDOT does not derive `o : o.type` for `o : ⊤`.
* `claim_only_path`: for `o : ⊤` with the claim `o.B : ⊤..⊤`, the extended judgment has
  `o : {B : ⊤..⊤}`, by the claim rule, and pDOT does not.
-/

namespace TermSubst

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl)
open SealSource
open SelfAlloc (lB Δc claim_present)

/-- The types with no information: `⊤`, intersections and recursive types of such. -/
def Triv : {s : Sig} → Ty s → Prop
  | _, .top => True
  | _, .and T U => Triv T ∧ Triv U
  | _, .mu T => Triv T
  | _, .bot => False
  | _, .rcd _ => False
  | _, .sel _ _ => False
  | _, .all _ _ => False
  | _, .sngl _ => False

/-- The class is closed under substitution, in both directions. -/
theorem triv_subst : ∀ {s t : Sig} (T : Ty s) (σ : PathSubst s t), Triv (T.subst σ) ↔ Triv T
  | _, _, .top, _ => Iff.rfl
  | _, _, .bot, _ => Iff.rfl
  | _, _, .rcd _, _ => Iff.rfl
  | _, _, .and T U, σ => by
      show Triv (T.subst σ) ∧ Triv (U.subst σ) ↔ Triv T ∧ Triv U
      rw [triv_subst T σ, triv_subst U σ]
  | _, _, .sel _ _, _ => Iff.rfl
  | _, _, .mu T, σ => triv_subst T σ.lift
  | _, _, .all _ _, _ => Iff.rfl
  | _, _, .sngl _, _ => Iff.rfl

/-- The class is closed under renaming. -/
theorem triv_rename {s t : Sig} (T : Ty s) (ρ : Rename s t) : Triv (T.rename ρ) ↔ Triv T := by
  rw [← Ty.subst_ofRename]
  exact triv_subst T _

/-- A context whose variables are all declared at types with no information. -/
def TrivCtx {s : Sig} (G : Ctx s) : Prop := ∀ y : BVar s .var, Triv (G.lookup y)

mutual
/-- **In such a context pDOT types a path only if it is a variable, at a type with no
information.** -/
theorem triv_ty : ∀ {s : Sig} {G : Ctx s} {e : Tm s} {T : Ty s}, HasTy G e T → TrivCtx G →
    ∀ p : Path s, e = .path p → (∃ y, p = .var y) ∧ Triv T
  | _, _, _, _, .ty_var (x := x) h, hG, _, rfl => ⟨⟨x, rfl⟩, h ▸ hG x⟩
  | _, _, _, _, .ty_all_intro _, _, _, he => nomatch he
  | _, _, _, _, .ty_all_elim _ _, _, _, he => nomatch he
  | _, _, _, _, .ty_new_intro _, _, _, he => nomatch he
  | _, _, _, _, .ty_new_elim d, hG, _, rfl => (triv_ty d hG _ rfl).2.elim
  | _, _, _, _, .ty_rcd_intro (p := p) (a := a) d, hG, _, rfl => by
      obtain ⟨⟨y, hy⟩, _⟩ := triv_ty d hG (p.sel a) rfl
      cases hy
  | _, _, _, _, .ty_let _ _, _, _, he => nomatch he
  | _, _, _, _, .ty_sngl d₁ _, hG, _, rfl => (triv_ty d₁ hG _ rfl).2.elim
  | _, _, _, _, .ty_path_elim d₁ _, hG, _, rfl => (triv_ty d₁ hG _ rfl).2.elim
  | _, _, _, _, .ty_rec_intro (p := p) (T := T) d, hG, _, rfl =>
      ⟨(triv_ty d hG _ rfl).1, (triv_subst T (PathSubst.one p)).mp (triv_ty d hG _ rfl).2⟩
  | _, _, _, _, .ty_rec_elim (p := p) (T := T) d, hG, _, rfl =>
      ⟨(triv_ty d hG _ rfl).1, (triv_subst T (PathSubst.one p)).mpr (triv_ty d hG _ rfl).2⟩
  | _, _, _, _, .ty_and_intro d₁ d₂, hG, _, rfl =>
      ⟨(triv_ty d₁ hG _ rfl).1, (triv_ty d₁ hG _ rfl).2, (triv_ty d₂ hG _ rfl).2⟩
  | _, _, _, _, .ty_sub d₁ d₂, hG, p, he =>
      ⟨(triv_ty d₁ hG p he).1, triv_sub d₂ hG (triv_ty d₁ hG p he).2⟩
/-- **pDOT subtyping keeps the class upwards**, in such a context. -/
theorem triv_sub : ∀ {s : Sig} {G : Ctx s} {S U : Ty s}, Sub G S U → TrivCtx G →
    Triv S → Triv U
  | _, _, _, _, .subtyp_top, _, _ => trivial
  | _, _, _, _, .subtyp_bot, _, h => h.elim
  | _, _, _, _, .subtyp_refl, _, h => h
  | _, _, _, _, .subtyp_trans d₁ d₂, hG, h => triv_sub d₂ hG (triv_sub d₁ hG h)
  | _, _, _, _, .subtyp_and11, _, h => h.1
  | _, _, _, _, .subtyp_and12, _, h => h.2
  | _, _, _, _, .subtyp_and2 d₁ d₂, hG, h => ⟨triv_sub d₁ hG h, triv_sub d₂ hG h⟩
  | _, _, _, _, .subtyp_fld _, _, h => h.elim
  | _, _, _, _, .subtyp_typ _ _, _, h => h.elim
  | _, _, _, _, .subtyp_sngl_pq dp _ _, hG, _ => (triv_ty dp hG _ rfl).2.elim
  | _, _, _, _, .subtyp_sngl_qp dp _ _, hG, _ => (triv_ty dp hG _ rfl).2.elim
  | _, _, _, _, .subtyp_sel2 d, hG, _ => (triv_ty d hG _ rfl).2.elim
  | _, _, _, _, .subtyp_sel1 d, hG, _ => (triv_ty d hG _ rfl).2.elim
  | _, _, _, _, .subtyp_all _ _, _, h => h.elim
end

/-- **In such a context no path has a record type in pDOT.** -/
theorem no_pdot_rcd {s : Sig} {G : Ctx s} (hG : TrivCtx G) (p : Path s) (D : Dec s) :
    ¬ Nonempty (HasTy G (.path p) (.rcd D)) :=
  fun ⟨d⟩ => (triv_ty d hG p rfl).2

/-- **In such a context no path has a singleton type in pDOT**: in particular not its own. -/
theorem no_pdot_sngl {s : Sig} {G : Ctx s} (hG : TrivCtx G) (p q : Path s) :
    ¬ Nonempty (HasTy G (.path p) (.sngl q)) :=
  fun ⟨d⟩ => (triv_ty d hG p rfl).2

/-- The context `o : ⊤`. -/
theorem trivCtx_top : TrivCtx (Ctx.nil.cons (.top : Ty ([] : Sig)))
  | .here => trivial

/-- **A path typed by a claim, with no pDOT typing.**  For `o : ⊤` with the claim
`o.B : ⊤..⊤`: the extended judgment has `o : {B : ⊤..⊤}`; pDOT does not. -/
theorem claim_only_path :
    Nonempty (STy (Ctx.nil.cons (.top : Ty ([] : Sig))) Δc (.path (.var .here))
        (.rcd (.typ lB .top .top))) ∧
      ¬ Nonempty (HasTy (Ctx.nil.cons (.top : Ty ([] : Sig))) (.path (.var .here))
        (.rcd (.typ lB .top .top))) :=
  ⟨⟨.ty_claim claim_present⟩, no_pdot_rcd trivCtx_top _ _⟩

end TermSubst

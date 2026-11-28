import Coercions.CoPDot.Sealed.Ordinary
import Coercions.CoPDot.Sealed.BoolModule

/-!
# M2: the Boolean module needs a non-empty tree at its interface

A derivation of a literal is the literal rule (`ty_new_intro` or `ty_new_pub`) under any number
of subsumptions.  `HeadEmpty d`: that literal rule is `ty_new_intro`, or `ty_new_pub` with a
tree whose flattening is empty, so it has no claim.

* `head_gen`: for a derivation of the module literal at a type `V` with `HeadEmpty`, the
  allocation variable is in the interpretation of `V`, in the model of
  `CoPDot/Sealed/Ordinary.lean` with every selection empty.  The precise type holds there,
  because the carrier's bounds `x.B ∧ R` are empty.  The certificate of `ty_new_pub` is read by
  `path_sound` and each subsumption by `sub_sound`, at the empty outer environment.
* `pub_needs_tree` (checked): **no derivation of the module at `Pub` has an empty head tree.**
  `Pub` publishes `x.B : R..R`, and `R`, a record of a function, is everything in the model.  So
  every derivation at `Pub` goes through `ty_new_pub` with a tree that declares a member.

This is a theorem about the literal at its interface.  It says nothing about the client: the
client is also typed at the precise type of the module.  The definitions are typed with the claim
(`BoolModule.ctorTy`); whether they have a claim-free derivation is not settled here, since the
model does not interpret lambdas.
-/

namespace CoPDot.Sealed.Necessity

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSourceW
open CoPDot.CoreReview (STyA SDefsA SSubA)
open CoPDot.ClaimScope (Asg)
open CoPDot.Sealed.Ordinary

/-- The literal rule at the head of a derivation, through subsumption, has no claim. -/
def HeadEmpty {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} : STyA G Δ t T → Prop
  | .ty_new_intro _ => True
  | .ty_new_pub M _ _ _ => M.flat = []
  | .ty_sub d _ => HeadEmpty d
  | _ => False

/-- Every selection empty. -/
def ρ0 : Asg ([],x) := fun _ _ _ => False

def σ0 : PathSubst [] ([],x) := ⟨fun y => nomatch y⟩

theorem closed_subst (V : Ty []) : V.subst σ0 = V.weaken := by
  rw [Ty.weaken, ← PDotU.Ty.subst_ofRename]
  congr 1
  exact PathSubst.funext' (fun y => nomatch y)

theorem valid_nil : VO ρ0 σ0 Ctx.nil SCl.empty where
  var := fun y => nomatch y
  claim := fun _ _ _ _ h => nomatch h

/-- The module is in its precise type in the model: its carrier's bounds are empty. -/
theorem precise_holds : Int0 ρ0 (Ty.mu BoolModule.T : Ty []).weaken (.var .here) := by
  refine int_mu.mpr (int_and.mpr ⟨int_and.mpr ⟨int_and.mpr ⟨int_typ.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩)
  · intro q h; exact (int_sel.mp (int_and.mp h).1).elim
  · intro q h; exact h.elim
  · exact int_trm.mpr int_all
  · exact int_trm.mpr int_all
  · exact int_trm.mpr int_all

/-- **A derivation of a literal with an empty head tree puts the allocation path in its
type**, through any substitution that validates the context, when the path is in the literal's
precise type. -/
theorem head_gen {s s₀ : Sig} {ρ : Asg s₀} {G : Ctx s} {Δ : SCl s} {t : Tm s} {V : Ty s}
    (d : STyA G Δ t V) :
    ∀ (σ : PathSubst s s₀) (r : Path s₀) (T : Ty (s,x)) (ds : Defs (s,x)),
      t = .val (.new T ds) → VO ρ σ G Δ → Int0 ρ ((Ty.mu T).subst σ) r → HeadEmpty d →
        Int0 ρ (V.subst σ) r := by
  intro σ r T ds ht hV hr hH
  match d with
  | .ty_new_intro _ =>
      cases ht
      exact hr
  | .ty_new_pub M _ _ dp =>
      cases ht
      have hM : M.flat = [] := hH
      have hV' := hV.cons (U := .mu T) hr (N := claims M.flat) (by intro l A; rw [hM]; rfl)
      have h := path_sound dp (ext σ r) hV'
      rw [ext_ty_weaken] at h
      exact h
  | .ty_sub d₁ c => exact sub_sound c σ hV r (head_gen d₁ σ r T ds ht hV hr hH)
  | .ty_var _ => exact hH.elim
  | .ty_all_intro _ => exact hH.elim
  | .ty_all_elim _ _ => exact hH.elim
  | .ty_new_elim _ => exact hH.elim
  | .ty_rcd_intro _ => exact hH.elim
  | .ty_let _ _ => exact hH.elim
  | .ty_sngl _ _ => exact hH.elim
  | .ty_path_elim _ _ => exact hH.elim
  | .ty_rec_intro _ => exact hH.elim
  | .ty_rec_elim _ => exact hH.elim
  | .ty_and_intro _ _ => exact hH.elim
  | .ty_sngl_refl _ => exact hH.elim
  | .ty_claim _ => exact hH.elim
  | .ty_let_tree _ _ _ _ => exact hH.elim

/-- **The module at its interface needs a non-empty tree**: no derivation at `Pub` has an empty
head tree. -/
theorem pub_needs_tree (d : STyA .nil SCl.empty (.val BoolModule.modV) BoolModule.Pub) :
    ¬ HeadEmpty d := by
  intro h
  have hx0 := head_gen d σ0 (.var .here) _ _ rfl valid_nil (by rw [closed_subst]; exact precise_holds) h
  rw [closed_subst] at hx0
  have hx := int_mu.mp hx0
  have hB := (int_typ.mp (int_and.mp (int_and.mp (int_and.mp hx).1).1).1).1
  exact hB (.var .here) (int_trm.mpr int_all)

/-- The checked derivation of `BoolModule.modPub` is such a derivation. -/
example : HeadEmpty BoolModule.modPub → False := pub_needs_tree _

end CoPDot.Sealed.Necessity

import OpenedPilot.Instance

/-!
# Derivations with no tree introduction (GDOT-36, new)

A predicate on the **derivations** of the accepted source judgments of `SealSource/Rules.lean`.
It is defined by recursion on the derivation.  It is not a predicate on the term, and it says
nothing about annotations.

* `tyTF d`, for `d : STy G Δ t T`: **`d` uses neither `ty_let_tree` nor `ty_new_pub`**, at any
  tree, the empty tree included, and the same holds of every premise of `d` in the four
  judgments.
* `subTF d`, for `d : SSub G Δ S T`; `defTF d`, for `d : SDef G Δ r dd D`; `defsTF d`, for
  `d : SDefs G Δ r ds T`: the same.

Every other rule is kept with its side conditions, which are premises of the accepted
constructors and are not touched: the variable rule, functions, applications, **ordinary
literals** (`ty_new_intro`), **ordinary lets** (`ty_let`), the path rules, subsumption, **the
use of a claim** (`ty_claim`), the two rules for a nested literal, every subtyping rule.

**The claim rule is in the fragment.**  The predicate restricts where a tree may be *introduced*
inside the derivation.  A claim of the environment `Δ`, put there by a sealed literal outside,
is used freely.

**The pDOT premise of `ty_def_new`.**  That rule has a derivation of the pinned pDOT judgment
`DefsTy` in its premise.  pDOT has no tree rule, so there is nothing to ask of it: the rule is
in the fragment with no condition on that premise (`defTF (.ty_def_new ht d) = True`).  Its
annotation is the plain annotation of the accepted coverage theorem.

**The premise in avoiding mode of `subtyp_mu`.**  `NSub` and `NPath` have no term rule and no
tree rule; `subTF (.subtyp_mu d) = True`.

* `tyTF_path`, `subTF_all`: **the condition is automatic for paths and for subtyping.**  Every
  derivation that types a path satisfies `tyTF`, and every subtyping derivation satisfies
  `subTF`: the two excluded rules conclude for a `let` and for a literal value, and the term
  premises of the subtyping rules are path typings.  So the predicate constrains the spine of
  term and definition derivations only.  It is still defined through all premises.
* `embed_tf`, `embedSub_tf`, `embedDef_tf`, `embedDefs_tf`: **the translation of every pDOT
  derivation is in the fragment.**

This is a sufficient condition for the result of `OpenedFragment/Elab.lean`.  It is not claimed
to describe every derivation, or every premise, with an annotation that has no sealed literal
term.
-/

namespace OpenedFragment

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub)
open SealSource

mutual
/-- **No tree introduction in a term derivation.** -/
def tyTF {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} : STy G Δ t T → Prop
  | .ty_var _ => True
  | .ty_all_intro d => tyTF d
  | .ty_all_elim d₁ d₂ => tyTF d₁ ∧ tyTF d₂
  | .ty_new_intro d => defsTF d
  | .ty_new_elim d => tyTF d
  | .ty_rcd_intro d => tyTF d
  | .ty_let d₁ d₂ => tyTF d₁ ∧ tyTF d₂
  | .ty_sngl d₁ d₂ => tyTF d₁ ∧ tyTF d₂
  | .ty_path_elim d₁ d₂ => tyTF d₁ ∧ tyTF d₂
  | .ty_rec_intro d => tyTF d
  | .ty_rec_elim d => tyTF d
  | .ty_and_intro d₁ d₂ => tyTF d₁ ∧ tyTF d₂
  | .ty_sub d c => tyTF d ∧ subTF c
  | .ty_claim _ => True
  | .ty_let_tree _ _ _ _ => False
  | .ty_new_pub _ _ _ _ => False
/-- No tree introduction in a subtyping derivation. -/
def subTF {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} : SSub G Δ S T → Prop
  | .subtyp_top => True
  | .subtyp_bot => True
  | .subtyp_refl => True
  | .subtyp_trans d₁ d₂ => subTF d₁ ∧ subTF d₂
  | .subtyp_and11 => True
  | .subtyp_and12 => True
  | .subtyp_and2 d₁ d₂ => subTF d₁ ∧ subTF d₂
  | .subtyp_fld d => subTF d
  | .subtyp_typ d₁ d₂ => subTF d₁ ∧ subTF d₂
  | .subtyp_sngl_pq dp dq _ => tyTF dp ∧ tyTF dq
  | .subtyp_sngl_qp dp dq _ => tyTF dp ∧ tyTF dq
  | .subtyp_sel2 d => tyTF d
  | .subtyp_sel1 d => tyTF d
  | .subtyp_all d₁ d₂ => subTF d₁ ∧ subTF d₂
  | .subtyp_mu _ => True
/-- No tree introduction in the derivation of a definition.  The pDOT premise of `ty_def_new`
has no tree rule. -/
def defTF {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {dd : Def s} {D : Dec s} :
    SDef G Δ r dd D → Prop
  | .ty_def_typ => True
  | .ty_def_all d => tyTF d
  | .ty_def_new _ _ => True
  | .ty_def_path d => tyTF d
  | .ty_def_new_fresh _ d => defsTF d
/-- No tree introduction in the derivation of a definition list. -/
def defsTF {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s} :
    SDefs G Δ r ds T → Prop
  | .ty_defs_one d => defTF d
  | .ty_defs_cons d₁ d₂ _ => defsTF d₁ ∧ defTF d₂
end

/-! ## The condition is automatic for paths and for subtyping -/

mutual
/-- A derivation that types a path has no tree introduction. -/
theorem tyTF_of_path : ∀ {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s}
    (d : STy G Δ t T) (p : Path s), t = .path p → tyTF d
  | _, _, _, _, _, .ty_var _, _, _ => trivial
  | _, _, _, _, _, .ty_all_intro _, _, e => nomatch e
  | _, _, _, _, _, .ty_all_elim _ _, _, e => nomatch e
  | _, _, _, _, _, .ty_new_intro _, _, e => nomatch e
  | _, _, _, _, _, .ty_new_elim d, _, _ => tyTF_of_path d _ rfl
  | _, _, _, _, _, .ty_rcd_intro d, _, _ => tyTF_of_path d _ rfl
  | _, _, _, _, _, .ty_let _ _, _, e => nomatch e
  | _, _, _, _, _, .ty_sngl d₁ d₂, _, _ => ⟨tyTF_of_path d₁ _ rfl, tyTF_of_path d₂ _ rfl⟩
  | _, _, _, _, _, .ty_path_elim d₁ d₂, _, _ => ⟨tyTF_of_path d₁ _ rfl, tyTF_of_path d₂ _ rfl⟩
  | _, _, _, _, _, .ty_rec_intro d, _, _ => tyTF_of_path d _ rfl
  | _, _, _, _, _, .ty_rec_elim d, _, _ => tyTF_of_path d _ rfl
  | _, _, _, _, _, .ty_and_intro d₁ d₂, _, _ => ⟨tyTF_of_path d₁ _ rfl, tyTF_of_path d₂ _ rfl⟩
  | _, _, _, _, _, .ty_sub d c, p, e => ⟨tyTF_of_path d p e, subTF_all c⟩
  | _, _, _, _, _, .ty_claim _, _, _ => trivial
  | _, _, _, _, _, .ty_let_tree _ _ _ _, _, e => nomatch e
  | _, _, _, _, _, .ty_new_pub _ _ _ _, _, e => nomatch e
/-- **Every subtyping derivation has no tree introduction.** -/
theorem subTF_all : ∀ {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} (d : SSub G Δ S T), subTF d
  | _, _, _, _, _, .subtyp_top => trivial
  | _, _, _, _, _, .subtyp_bot => trivial
  | _, _, _, _, _, .subtyp_refl => trivial
  | _, _, _, _, _, .subtyp_trans d₁ d₂ => ⟨subTF_all d₁, subTF_all d₂⟩
  | _, _, _, _, _, .subtyp_and11 => trivial
  | _, _, _, _, _, .subtyp_and12 => trivial
  | _, _, _, _, _, .subtyp_and2 d₁ d₂ => ⟨subTF_all d₁, subTF_all d₂⟩
  | _, _, _, _, _, .subtyp_fld d => subTF_all d
  | _, _, _, _, _, .subtyp_typ d₁ d₂ => ⟨subTF_all d₁, subTF_all d₂⟩
  | _, _, _, _, _, .subtyp_sngl_pq dp dq _ => ⟨tyTF_of_path dp _ rfl, tyTF_of_path dq _ rfl⟩
  | _, _, _, _, _, .subtyp_sngl_qp dp dq _ => ⟨tyTF_of_path dp _ rfl, tyTF_of_path dq _ rfl⟩
  | _, _, _, _, _, .subtyp_sel2 d => tyTF_of_path d _ rfl
  | _, _, _, _, _, .subtyp_sel1 d => tyTF_of_path d _ rfl
  | _, _, _, _, _, .subtyp_all d₁ d₂ => ⟨subTF_all d₁, subTF_all d₂⟩
  | _, _, _, _, _, .subtyp_mu _ => trivial
end

/-- **Every derivation that types a path has no tree introduction.** -/
theorem tyTF_path {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s} {T : Ty s}
    (d : STy G Δ (.path p) T) : tyTF d :=
  tyTF_of_path d p rfl

/-! ## The translation of pDOT is in the fragment -/

mutual
theorem embed_tf : ∀ {s : Sig} {G : Ctx s} {t : Tm s} {T : Ty s} (d : HasTy G t T) (Δ : SCl s),
    tyTF (embed d Δ)
  | _, _, _, _, .ty_var _, _ => trivial
  | _, _, _, _, .ty_all_intro d, Δ => embed_tf d Δ.lift
  | _, _, _, _, .ty_all_elim d₁ d₂, Δ => ⟨embed_tf d₁ Δ, embed_tf d₂ Δ⟩
  | _, _, _, _, .ty_new_intro d, Δ => embedDefs_tf d Δ.lift
  | _, _, _, _, .ty_new_elim d, Δ => embed_tf d Δ
  | _, _, _, _, .ty_rcd_intro d, Δ => embed_tf d Δ
  | _, _, _, _, .ty_let d₁ d₂, Δ => ⟨embed_tf d₁ Δ, embed_tf d₂ Δ.lift⟩
  | _, _, _, _, .ty_sngl d₁ d₂, Δ => ⟨embed_tf d₁ Δ, embed_tf d₂ Δ⟩
  | _, _, _, _, .ty_path_elim d₁ d₂, Δ => ⟨embed_tf d₁ Δ, embed_tf d₂ Δ⟩
  | _, _, _, _, .ty_rec_intro d, Δ => embed_tf d Δ
  | _, _, _, _, .ty_rec_elim d, Δ => embed_tf d Δ
  | _, _, _, _, .ty_and_intro d₁ d₂, Δ => ⟨embed_tf d₁ Δ, embed_tf d₂ Δ⟩
  | _, _, _, _, .ty_sub d₁ _, Δ => ⟨embed_tf d₁ Δ, subTF_all _⟩
theorem embedDef_tf : ∀ {s : Sig} {G : Ctx s} {r : Path s} {dd : Def s} {D : Dec s}
    (d : DefTy G r dd D) (Δ : SCl s), defTF (embedDef d Δ)
  | _, _, _, _, _, .ty_def_typ, _ => trivial
  | _, _, _, _, _, .ty_def_all d, Δ => embed_tf d Δ
  | _, _, _, _, _, .ty_def_new _ _, _ => trivial
  | _, _, _, _, _, .ty_def_path d, Δ => embed_tf d Δ
theorem embedDefs_tf : ∀ {s : Sig} {G : Ctx s} {r : Path s} {ds : Defs s} {T : Ty s}
    (d : DefsTy G r ds T) (Δ : SCl s), defsTF (embedDefs d Δ)
  | _, _, _, _, _, .ty_defs_one d, Δ => embedDef_tf d Δ
  | _, _, _, _, _, .ty_defs_cons d₁ d₂ _, Δ => ⟨embedDefs_tf d₁ Δ, embedDef_tf d₂ Δ⟩
end

/-- The translation of a pDOT subtyping derivation, as every subtyping derivation. -/
theorem embedSub_tf {s : Sig} {G : Ctx s} {S T : Ty s} (d : Sub G S T) (Δ : SCl s) :
    subTF (embedSub d Δ) :=
  subTF_all _

end OpenedFragment

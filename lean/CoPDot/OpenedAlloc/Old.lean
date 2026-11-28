import OpenedAlloc.Caller

/-!
# The accepted derivations without `ty_new_pub` are derivations of the outer judgment (GDOT-39)

The outer judgment has the rules of the accepted source judgment `STy`, `SSub`, `SDef`, `SDefs`
with two differences: it has no `ty_new_pub`, and its opened rule for a stored literal has a
fragment derivation where the accepted one has a pDOT derivation.  pDOT is included in the
fragment.  So:

* `tyNP`, `subNP`, `defNP`, `defsNP`: a predicate on the derivations of the accepted judgments:
  **`ty_new_pub` is not used**, in the derivation or in a premise in the four judgments.  The
  allocation rule `ty_let_tree` is allowed, with its definitions and continuation checked by the
  recursion; its tree premise is not a derivation of the four judgments and is taken as it is.
* `sinc`, `sincSub`, `sincDef`, `sincDefs`: **every accepted derivation that does not use
  `ty_new_pub` is a derivation of the outer judgment.**  The accepted opened rule, with its pDOT
  premise, goes to the opened rule here at the accepted inclusion of that premise into the
  fragment.  The accepted allocation rule goes to the allocation rule, with the same tree and
  the same tree derivation.
* `P_typed_np`, `P_G_is_old`: the accepted derivation `P_typed` of the closed caller does not use
  `ty_new_pub`, and its inclusion is the derivation `P_G`.

This is not an inclusion of every accepted derivation: one that uses `ty_new_pub` has no image,
and nothing is said about whether its sequent has another derivation here.  There is no
translation in the other direction: the reduct of the closed caller is typed here and has no
accepted typing (`OpenedAlloc/Caller.lean`).
-/

namespace OpenedAlloc

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open ReachSubst
open OpenedRec

mutual
/-- `ty_new_pub` is not used in a term derivation of the accepted judgment. -/
def tyNP {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} : STy G Δ t T → Prop
  | .ty_var _ => True
  | .ty_all_intro d => tyNP d
  | .ty_all_elim d₁ d₂ => tyNP d₁ ∧ tyNP d₂
  | .ty_new_intro d => defsNP d
  | .ty_new_elim d => tyNP d
  | .ty_rcd_intro d => tyNP d
  | .ty_let d₁ d₂ => tyNP d₁ ∧ tyNP d₂
  | .ty_sngl d₁ d₂ => tyNP d₁ ∧ tyNP d₂
  | .ty_path_elim d₁ d₂ => tyNP d₁ ∧ tyNP d₂
  | .ty_rec_intro d => tyNP d
  | .ty_rec_elim d => tyNP d
  | .ty_and_intro d₁ d₂ => tyNP d₁ ∧ tyNP d₂
  | .ty_sub d c => tyNP d ∧ subNP c
  | .ty_claim _ => True
  | .ty_let_tree _ dd _ du => defsNP dd ∧ tyNP du
  | .ty_new_pub _ _ _ _ => False
def subNP {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} : SSub G Δ S T → Prop
  | .subtyp_top => True
  | .subtyp_bot => True
  | .subtyp_refl => True
  | .subtyp_trans d₁ d₂ => subNP d₁ ∧ subNP d₂
  | .subtyp_and11 => True
  | .subtyp_and12 => True
  | .subtyp_and2 d₁ d₂ => subNP d₁ ∧ subNP d₂
  | .subtyp_fld d => subNP d
  | .subtyp_typ d₁ d₂ => subNP d₁ ∧ subNP d₂
  | .subtyp_sngl_pq dp dq _ => tyNP dp ∧ tyNP dq
  | .subtyp_sngl_qp dp dq _ => tyNP dp ∧ tyNP dq
  | .subtyp_sel2 d => tyNP d
  | .subtyp_sel1 d => tyNP d
  | .subtyp_all d₁ d₂ => subNP d₁ ∧ subNP d₂
  | .subtyp_mu _ => True
def defNP {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {dd : Def s} {D : Dec s} :
    SDef G Δ r dd D → Prop
  | .ty_def_typ => True
  | .ty_def_all d => tyNP d
  | .ty_def_new _ _ => True
  | .ty_def_path d => tyNP d
  | .ty_def_new_fresh _ d => defsNP d
def defsNP {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s} :
    SDefs G Δ r ds T → Prop
  | .ty_defs_one d => defNP d
  | .ty_defs_cons d₁ d₂ _ => defsNP d₁ ∧ defNP d₂
end

mutual
/-- **Every accepted term derivation without `ty_new_pub` is a derivation of the outer
judgment.** -/
def sinc {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} :
    (d : STy G Δ t T) → tyNP d → GTy G Δ t T
  | .ty_var h, _ => .ty_var h
  | .ty_all_intro d, h => .ty_all_intro (sinc d h)
  | .ty_all_elim d₁ d₂, h => .ty_all_elim (sinc d₁ h.1) (sinc d₂ h.2)
  | .ty_new_intro d, h => .ty_new_intro (sincDefs d h)
  | .ty_new_elim d, h => .ty_new_elim (sinc d h)
  | .ty_rcd_intro d, h => .ty_rcd_intro (sinc d h)
  | .ty_let d₁ d₂, h => .ty_let (sinc d₁ h.1) (sinc d₂ h.2)
  | .ty_sngl d₁ d₂, h => .ty_sngl (sinc d₁ h.1) (sinc d₂ h.2)
  | .ty_path_elim d₁ d₂, h => .ty_path_elim (sinc d₁ h.1) (sinc d₂ h.2)
  | .ty_rec_intro d, h => .ty_rec_intro (sinc d h)
  | .ty_rec_elim d, h => .ty_rec_elim (sinc d h)
  | .ty_and_intro d₁ d₂, h => .ty_and_intro (sinc d₁ h.1) (sinc d₂ h.2)
  | .ty_sub d c, h => .ty_sub (sinc d h.1) (sincSub c h.2)
  | .ty_claim e, _ => .ty_claim e
  | .ty_let_tree M dd dt du, h => .ty_let_tree M (sincDefs dd h.1) dt (sinc du h.2)
  | .ty_new_pub _ _ _ _, h => h.elim
def sincSub {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} :
    (d : SSub G Δ S T) → subNP d → GSub G Δ S T
  | .subtyp_top, _ => .subtyp_top
  | .subtyp_bot, _ => .subtyp_bot
  | .subtyp_refl, _ => .subtyp_refl
  | .subtyp_trans d₁ d₂, h => .subtyp_trans (sincSub d₁ h.1) (sincSub d₂ h.2)
  | .subtyp_and11, _ => .subtyp_and11
  | .subtyp_and12, _ => .subtyp_and12
  | .subtyp_and2 d₁ d₂, h => .subtyp_and2 (sincSub d₁ h.1) (sincSub d₂ h.2)
  | .subtyp_fld d, h => .subtyp_fld (sincSub d h)
  | .subtyp_typ d₁ d₂, h => .subtyp_typ (sincSub d₁ h.1) (sincSub d₂ h.2)
  | .subtyp_sngl_pq dp dq r, h => .subtyp_sngl_pq (sinc dp h.1) (sinc dq h.2) r
  | .subtyp_sngl_qp dp dq r, h => .subtyp_sngl_qp (sinc dp h.1) (sinc dq h.2) r
  | .subtyp_sel2 d, h => .subtyp_sel2 (sinc d h)
  | .subtyp_sel1 d, h => .subtyp_sel1 (sinc d h)
  | .subtyp_all d₁ d₂, h => .subtyp_all (sincSub d₁ h.1) (sincSub d₂ h.2)
  | .subtyp_mu d, _ => .subtyp_mu d
/-- The accepted opened rule, with its pDOT premise, goes to the opened rule of the outer
judgment at the inclusion of that premise into the fragment. -/
def sincDef {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {dd : Def s} {D : Dec s} :
    (d : SDef G Δ r dd D) → defNP d → GDef G Δ r dd D
  | .ty_def_typ, _ => .ty_def_typ
  | .ty_def_all d, h => .ty_def_all (sinc d h)
  | .ty_def_new ht d, _ => .ty_def_open ht (pinclDefs d Δ)
  | .ty_def_path d, h => .ty_def_path (sinc d h)
  | .ty_def_new_fresh ht d, h => .ty_def_new_fresh ht (sincDefs d h)
def sincDefs {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s} :
    (d : SDefs G Δ r ds T) → defsNP d → GDefs G Δ r ds T
  | .ty_defs_one d, h => .ty_defs_one (sincDef d h)
  | .ty_defs_cons d₁ d₂ hn, h => .ty_defs_cons (sincDefs d₁ h.1) (sincDef d₂ h.2) hn
end

/-- The accepted derivation of the closed caller does not use `ty_new_pub`. -/
theorem P_typed_np : tyNP P_typed :=
  ⟨trivial, trivial, ⟨trivial, trivial⟩, trivial⟩

/-- **Its inclusion is the derivation `P_G`.** -/
theorem P_G_is_old : sinc P_typed P_typed_np = P_G := rfl

end OpenedAlloc

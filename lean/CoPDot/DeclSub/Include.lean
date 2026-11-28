import DeclSub.Bounds

/-!
# The class of GDOT-42 is included, and its controls are kept (GDOT-43, new)

**Inclusion** (`selTy_dcl`, `selSub_dcl`, `selApp_dcl`).  Every derivation in the class of
GDOT-42 (`PreciseSel.selTy`, `selSub`, `selApp`) is in the class of this project (`dclTy`,
`dclSub`, `dclApp`).  The two classes have the same condition at every rule but the two
selection rules; there GDOT-42 asks for a precise reading or the claim rule, and both are bases
of `declOK` (`declOK_of_prec`, `declOK_of_claim`).  By recursion on the derivation.

This is an inclusion of the class of GDOT-42.  Nothing is said of the class of GDOT-41
(`OuterStore.spineTy`), which is a different class.

**The controls of GDOT-42 through the inclusion** and the general result of this project
(`dcl_app_typed`, `dmn_sub`): the detour through an exact function member; the original call of
the closed caller and the call whose parameter types are compared through the claim; the call
through two type members with the older upper bound; and the comparison `b.A <: ⊥`.  The
statements about the meaning alone — the witness and the compatibility at the member defined
through itself, the absence of a witness without its claim and at `⊥`, and the compatibility of
the later claim — are theorems about `Mn` and `claims_ok`, which this project does not change;
they stand as copied.
-/

namespace DeclSub

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl ReplDec LStep Lookups)
open SubstBoundary (TrrAt drrAt)
open SealSource
open ReachSubst
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore
open PreciseSel

/-! ## The two bases -/

/-- **A precise reading is a declaration derivation in the class.** -/
theorem declOK_of_prec : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {W : Ty s} →
    (d : GTy G Δ e W) → precTy d → declOK d
  | _, _, _, _, _, .ty_var _, _ => trivial
  | _, _, _, _, _, .ty_all_intro _, h => by rw [precTy] at h; exact h.elim
  | _, _, _, _, _, .ty_all_elim _ _, h => by rw [precTy] at h; exact h.elim
  | _, _, _, _, _, .ty_new_intro _, h => by rw [precTy] at h; exact h.elim
  | _, _, _, _, _, .ty_new_elim _, h => precTy_new_elim.mp h
  | _, _, _, _, _, .ty_rcd_intro _, h => by rw [precTy] at h; exact h.elim
  | _, _, _, _, _, .ty_let _ _, h => by rw [precTy] at h; exact h.elim
  | _, _, _, _, _, .ty_sngl _ _, h => by rw [precTy] at h; exact h.elim
  | _, _, _, _, _, .ty_path_elim _ _, h => by rw [precTy] at h; exact h.elim
  | _, _, _, _, _, .ty_rec_intro _, h => by rw [precTy] at h; exact h.elim
  | _, _, _, _, _, .ty_rec_elim _, h => precTy_rec_elim.mp h
  | _, _, _, _, _, .ty_and_intro _ _, h => by rw [precTy] at h; exact h.elim
  | _, _, _, _, _, .ty_sub _ _, h => Or.inl (precTy_sub.mp h)
  | _, _, _, _, _, .ty_claim _, h => by rw [precTy] at h; exact h.elim
  | _, _, _, _, _, .ty_let_tree _ _ _ _, h => by rw [precTy] at h; exact h.elim

/-- **The claim rule is a declaration derivation in the class.** -/
theorem declOK_of_claim : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {W : Ty s} →
    (d : GTy G Δ e W) → gisClaim d → declOK d
  | _, _, _, _, _, .ty_var _, h => h.elim
  | _, _, _, _, _, .ty_all_intro _, h => h.elim
  | _, _, _, _, _, .ty_all_elim _ _, h => h.elim
  | _, _, _, _, _, .ty_new_intro _, h => h.elim
  | _, _, _, _, _, .ty_new_elim _, h => h.elim
  | _, _, _, _, _, .ty_rcd_intro _, h => h.elim
  | _, _, _, _, _, .ty_let _ _, h => h.elim
  | _, _, _, _, _, .ty_sngl _ _, h => h.elim
  | _, _, _, _, _, .ty_path_elim _ _, h => h.elim
  | _, _, _, _, _, .ty_rec_intro _, h => h.elim
  | _, _, _, _, _, .ty_rec_elim _, h => h.elim
  | _, _, _, _, _, .ty_and_intro _ _, h => h.elim
  | _, _, _, _, _, .ty_sub _ _, h => h.elim
  | _, _, _, _, _, .ty_claim _, _ => trivial
  | _, _, _, _, _, .ty_let_tree _ _ _ _, h => h.elim

/-! ## The inclusion -/

mutual
/-- **A path typing in the class of GDOT-42 is in the class.** -/
theorem selTy_dcl : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    (d : GTy G Δ e U) → selTy d → dclTy d
  | _, _, _, _, _, .ty_var _, _ => trivial
  | _, _, _, _, _, .ty_all_intro _, _ => trivial
  | _, _, _, _, _, .ty_all_elim _ _, _ => trivial
  | _, _, _, _, _, .ty_new_intro _, _ => trivial
  | _, _, _, _, _, .ty_new_elim d, h => selTy_dcl d h
  | _, _, _, _, _, .ty_rcd_intro d, h => selTy_dcl d h
  | _, _, _, _, _, .ty_let _ _, _ => trivial
  | _, _, _, _, _, .ty_sngl d₁ d₂, h => ⟨selTy_dcl d₁ h.1, selTy_dcl d₂ h.2.1, h.2.2⟩
  | _, _, _, _, _, .ty_path_elim d₁ _, h => selTy_dcl d₁ h
  | _, _, _, _, _, .ty_rec_intro d, h => selTy_dcl d h
  | _, _, _, _, _, .ty_rec_elim d, h => selTy_dcl d h
  | _, _, _, _, _, .ty_and_intro d₁ d₂, h => ⟨selTy_dcl d₁ h.1, selTy_dcl d₂ h.2⟩
  | _, _, _, _, _, .ty_sub d c, h => ⟨selTy_dcl d h.1, selSub_dcl c h.2⟩
  | _, _, _, _, _, .ty_claim _, _ => trivial
  | _, _, _, _, _, .ty_let_tree _ _ _ _, _ => trivial
/-- **A comparison in the class of GDOT-42 is in the class.** -/
theorem selSub_dcl : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {S U : Ty s} →
    (c : GSub G Δ S U) → selSub c → dclSub c
  | _, _, _, _, _, .subtyp_top, _ => trivial
  | _, _, _, _, _, .subtyp_bot, _ => trivial
  | _, _, _, _, _, .subtyp_refl, _ => trivial
  | _, _, _, _, _, .subtyp_trans c₁ c₂, h => ⟨selSub_dcl c₁ h.1, selSub_dcl c₂ h.2⟩
  | _, _, _, _, _, .subtyp_and11, _ => trivial
  | _, _, _, _, _, .subtyp_and12, _ => trivial
  | _, _, _, _, _, .subtyp_and2 c₁ c₂, h => ⟨selSub_dcl c₁ h.1, selSub_dcl c₂ h.2⟩
  | _, _, _, _, _, .subtyp_fld c, h => selSub_dcl c h
  | _, _, _, _, _, .subtyp_typ _ _, _ => trivial
  | _, _, _, _, _, .subtyp_sngl_pq d _ _, h => ⟨selTy_dcl d h.1, h.2⟩
  | _, _, _, _, _, .subtyp_sngl_qp d _ _, h => ⟨selTy_dcl d h.1, h.2⟩
  | _, _, _, _, _, .subtyp_sel2 d, h => h.elim (declOK_of_prec d) (declOK_of_claim d)
  | _, _, _, _, _, .subtyp_sel1 d, h => h.elim (declOK_of_prec d) (declOK_of_claim d)
  | _, _, _, _, _, .subtyp_all _ _, _ => trivial
  | _, _, _, _, _, .subtyp_mu _, h => h.elim
end

/-- **A typing of an application in the class of GDOT-42 is in the class.** -/
theorem selApp_dcl : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    (d : GTy G Δ e U) → selApp d → dclApp d
  | _, _, _, _, _, .ty_var _, h => h.elim
  | _, _, _, _, _, .ty_all_intro _, h => h.elim
  | _, _, _, _, _, .ty_all_elim d _, h => selTy_dcl d h
  | _, _, _, _, _, .ty_new_intro _, h => h.elim
  | _, _, _, _, _, .ty_new_elim _, h => h.elim
  | _, _, _, _, _, .ty_rcd_intro _, h => h.elim
  | _, _, _, _, _, .ty_let _ _, h => h.elim
  | _, _, _, _, _, .ty_sngl _ _, h => h.elim
  | _, _, _, _, _, .ty_path_elim _ _, h => h.elim
  | _, _, _, _, _, .ty_rec_intro _, h => h.elim
  | _, _, _, _, _, .ty_rec_elim _, h => h.elim
  | _, _, _, _, _, .ty_and_intro _ _, h => h.elim
  | _, _, _, _, _, .ty_sub d _, h => selApp_dcl d h
  | _, _, _, _, _, .ty_claim _, h => h.elim
  | _, _, _, _, _, .ty_let_tree _ _ _ _, h => h.elim

/-! ## The controls of GDOT-42, through the inclusion -/

/-- **Control 1**: the reduct of the given `detourCall`. -/
theorem detour_dcl : Nonempty (GTy Gd Δd (.path da) .top) :=
  dcl_app_typed stored stored_plain stored_root stored_j detourCall
    (selApp_dcl detourCall detourCall_spine) f_lookups

/-- **Control 2**: the reduct of the original call `h o`. -/
theorem call_dcl : Nonempty (GTy Gh Δh reduct (.mu (TrrAt o5))) :=
  dcl_app_typed store2 store2_plain store2_root store2_j call_G
    (selApp_dcl call_G call_sel_spine) h_lookups

/-- **Control 2**: the reduct of the call whose parameter types are compared through the
claim. -/
theorem claimCall_dcl : Nonempty (GTy Gk Δh (.path (.var (.there .here))) .top) :=
  dcl_app_typed storek storek_plain storek_root storek_j claimCall
    (selApp_dcl claimCall ⟨trivial, trivial⟩) k_lookups

/-- **Control 3**: the comparison `b.A <: ⊥` is followed. -/
theorem bottom_followed_dcl (q : Path (([] : Sig),x)) :
    Mn γb Gb SCl.empty.lift q (.sel (.var .here) mA) → Mn γb Gb SCl.empty.lift q .bot :=
  dmn_sub bA_bot (selSub_dcl bA_bot bA_bot_spine) γb
    (storeFacts storeb storeb_plain storeb_root storeb_j) q

/-- **Control 4**: the reduct of the call through the two type members. -/
theorem chain_dcl : Nonempty (GTy G4 Δ4 (.path a4) .top) :=
  dcl_app_typed store4 store4_plain store4_root store4_j chainCall
    (selApp_dcl chainCall chainFun_spine) f4_lookups

end DeclSub

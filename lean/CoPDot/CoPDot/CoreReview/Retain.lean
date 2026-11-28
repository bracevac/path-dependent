import CoPDot.CoreReview.Absorbed

/-!
# GDOT-89 review: the frozen opened fragment and every accepted derivation embed

* `embF` (with `embFDef`, `embFDefs`, `embFSub`): every derivation of the frozen fragment
  `OpenedRecW.FTy` is a derivation of the absorbed judgment `STyA` of the same sequent.  Each
  constructor of the fragment is a constructor of the main judgment.
* `retain` (with `retainDef`, `retainDefs`, `retainSub`): every accepted `OptW.STyw` derivation is
  an `STyA` derivation of the same sequent; the old `ty_def_open` premise is embedded by
  `embFDefs`.
-/

namespace CoPDot.CoreReview

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSourceW

mutual
def embF {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} :
    OpenedRecW.FTy G Δ t T → STyA G Δ t T
  | .ty_var h => .ty_var h
  | .ty_all_intro d => .ty_all_intro (embF d)
  | .ty_all_elim d₁ d₂ => .ty_all_elim (embF d₁) (embF d₂)
  | .ty_new_intro d => .ty_new_intro (embFDefs d)
  | .ty_new_elim d => .ty_new_elim (embF d)
  | .ty_rcd_intro d => .ty_rcd_intro (embF d)
  | .ty_let d₁ d₂ => .ty_let (embF d₁) (embF d₂)
  | .ty_sngl d₁ d₂ => .ty_sngl (embF d₁) (embF d₂)
  | .ty_path_elim d₁ d₂ => .ty_path_elim (embF d₁) (embF d₂)
  | .ty_rec_intro d => .ty_rec_intro (embF d)
  | .ty_rec_elim d => .ty_rec_elim (embF d)
  | .ty_and_intro d₁ d₂ => .ty_and_intro (embF d₁) (embF d₂)
  | .ty_sub d c => .ty_sub (embF d) (embFSub c)
  | .ty_claim h => .ty_claim h
def embFDef {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {d : Def s} {D : Dec s} :
    OpenedRecW.FDef G Δ r d D → SDefA G Δ r d D
  | .ty_def_typ => .ty_def_typ
  | .ty_def_all d => .ty_def_all (embF d)
  | .ty_def_open h d => .ty_def_open h (embFDefs d)
  | .ty_def_path d => .ty_def_path (embF d)
  | .ty_def_new_fresh h d => .ty_def_new_fresh h (embFDefs d)
def embFDefs {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s} :
    OpenedRecW.FDefs G Δ r ds T → SDefsA G Δ r ds T
  | .ty_defs_one d => .ty_defs_one (embFDef d)
  | .ty_defs_cons ds d h => .ty_defs_cons (embFDefs ds) (embFDef d) h
def embFSub {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} :
    OpenedRecW.FSub G Δ S T → SSubA G Δ S T
  | .subtyp_top => .subtyp_top
  | .subtyp_bot => .subtyp_bot
  | .subtyp_refl => .subtyp_refl
  | .subtyp_trans c₁ c₂ => .subtyp_trans (embFSub c₁) (embFSub c₂)
  | .subtyp_and11 => .subtyp_and11
  | .subtyp_and12 => .subtyp_and12
  | .subtyp_and2 c₁ c₂ => .subtyp_and2 (embFSub c₁) (embFSub c₂)
  | .subtyp_fld c => .subtyp_fld (embFSub c)
  | .subtyp_typ c₁ c₂ => .subtyp_typ (embFSub c₁) (embFSub c₂)
  | .subtyp_sngl_pq d₁ d₂ h => .subtyp_sngl_pq (embF d₁) (embF d₂) h
  | .subtyp_sngl_qp d₁ d₂ h => .subtyp_sngl_qp (embF d₁) (embF d₂) h
  | .subtyp_sel2 d => .subtyp_sel2 (embF d)
  | .subtyp_sel1 d => .subtyp_sel1 (embF d)
  | .subtyp_all c₁ c₂ => .subtyp_all (embFSub c₁) (embFSub c₂)
  | .subtyp_mu n => .subtyp_mu n
end

mutual
def retain {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} :
    OptW.STyw G Δ t T → STyA G Δ t T
  | .ty_var h => .ty_var h
  | .ty_all_intro d => .ty_all_intro (retain d)
  | .ty_all_elim d₁ d₂ => .ty_all_elim (retain d₁) (retain d₂)
  | .ty_new_intro d => .ty_new_intro (retainDefs d)
  | .ty_new_elim d => .ty_new_elim (retain d)
  | .ty_rcd_intro d => .ty_rcd_intro (retain d)
  | .ty_let d₁ d₂ => .ty_let (retain d₁) (retain d₂)
  | .ty_sngl d₁ d₂ => .ty_sngl (retain d₁) (retain d₂)
  | .ty_path_elim d₁ d₂ => .ty_path_elim (retain d₁) (retain d₂)
  | .ty_rec_intro d => .ty_rec_intro (retain d)
  | .ty_rec_elim d => .ty_rec_elim (retain d)
  | .ty_and_intro d₁ d₂ => .ty_and_intro (retain d₁) (retain d₂)
  | .ty_sngl_refl d => .ty_sngl_refl (retain d)
  | .ty_sub d c => .ty_sub (retain d) (retainSub c)
  | .ty_claim h => .ty_claim h
  | .ty_let_tree M d k u => .ty_let_tree M (retainDefs d) k (retain u)
  | .ty_new_pub M d k a => .ty_new_pub M (retainDefs d) k (retain a)
def retainDef {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {d : Def s} {D : Dec s} :
    OptW.SDefw G Δ r d D → SDefA G Δ r d D
  | .ty_def_typ => .ty_def_typ
  | .ty_def_all d => .ty_def_all (retain d)
  | .ty_def_new h d => .ty_def_new h d
  | .ty_def_path d => .ty_def_path (retain d)
  | .ty_def_new_fresh h d => .ty_def_new_fresh h (retainDefs d)
  | .ty_def_open h d => .ty_def_open h (embFDefs d)
def retainDefs {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s} :
    OptW.SDefsw G Δ r ds T → SDefsA G Δ r ds T
  | .ty_defs_nil => .ty_defs_nil
  | .ty_defs_one d => .ty_defs_one (retainDef d)
  | .ty_defs_cons ds d h => .ty_defs_cons (retainDefs ds) (retainDef d) h
def retainSub {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} :
    OptW.SSubw G Δ S T → SSubA G Δ S T
  | .subtyp_top => .subtyp_top
  | .subtyp_bot => .subtyp_bot
  | .subtyp_refl => .subtyp_refl
  | .subtyp_trans c₁ c₂ => .subtyp_trans (retainSub c₁) (retainSub c₂)
  | .subtyp_and11 => .subtyp_and11
  | .subtyp_and12 => .subtyp_and12
  | .subtyp_and2 c₁ c₂ => .subtyp_and2 (retainSub c₁) (retainSub c₂)
  | .subtyp_or1 => .subtyp_or1
  | .subtyp_or2 => .subtyp_or2
  | .subtyp_or_elim c₁ c₂ => .subtyp_or_elim (retainSub c₁) (retainSub c₂)
  | .subtyp_sngl_self d => .subtyp_sngl_self (retain d)
  | .subtyp_fld c => .subtyp_fld (retainSub c)
  | .subtyp_typ c₁ c₂ => .subtyp_typ (retainSub c₁) (retainSub c₂)
  | .subtyp_sngl_pq d₁ d₂ h => .subtyp_sngl_pq (retain d₁) (retain d₂) h
  | .subtyp_sngl_qp d₁ d₂ h => .subtyp_sngl_qp (retain d₁) (retain d₂) h
  | .subtyp_sel2 d => .subtyp_sel2 (retain d)
  | .subtyp_sel1 d => .subtyp_sel1 (retain d)
  | .subtyp_all c₁ c₂ => .subtyp_all (retainSub c₁) (retainSub c₂)
  | .subtyp_mu n => .subtyp_mu n
  | .subtyp_mu_elim => .subtyp_mu_elim
end

end CoPDot.CoreReview

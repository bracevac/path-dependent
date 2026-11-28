import Coercions.CoPDot.Core.Review.Absorbed

/-!
# M1: `SDefA.ty_def_new` is redundant in the absorbed judgment

* `embP` (with `embPDef`, `embPDefs`, `embPSub`): every pinned pDOT derivation is an `STyA`
  derivation of the same sequent, at **every** claim environment.  pDOT's nested-literal rule
  goes to `ty_def_open`, with the embedded opened premise.
* `NoDN` (with `NoDNDef`, `NoDNDefs`, `NoDNSub`): a derivation uses no `ty_def_new`.
* `elimDN`: every `STyA` derivation, rewritten without `ty_def_new` (`elimDN_noDN`).
* `defNew_redundant`: so every sequent of `STyA` has a derivation with no `ty_def_new`.
-/

namespace CoPDot.CoreReview

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl)
open SealSourceW

mutual
/-- **pDOT typing in the absorbed judgment**, at any claim environment. -/
def embP {s : Sig} {G : Ctx s} {t : Tm s} {T : Ty s} : HasTy G t T → (Δ : SCl s) → STyA G Δ t T
  | .ty_var h, _ => .ty_var h
  | .ty_all_intro d, Δ => .ty_all_intro (embP d Δ.lift)
  | .ty_all_elim d₁ d₂, Δ => .ty_all_elim (embP d₁ Δ) (embP d₂ Δ)
  | .ty_new_intro d, Δ => .ty_new_intro (embPDefs d Δ.lift)
  | .ty_new_elim d, Δ => .ty_new_elim (embP d Δ)
  | .ty_rcd_intro d, Δ => .ty_rcd_intro (embP d Δ)
  | .ty_let d₁ d₂, Δ => .ty_let (embP d₁ Δ) (embP d₂ Δ.lift)
  | .ty_sngl d₁ d₂, Δ => .ty_sngl (embP d₁ Δ) (embP d₂ Δ)
  | .ty_path_elim d₁ d₂, Δ => .ty_path_elim (embP d₁ Δ) (embP d₂ Δ)
  | .ty_rec_intro d, Δ => .ty_rec_intro (embP d Δ)
  | .ty_rec_elim d, Δ => .ty_rec_elim (embP d Δ)
  | .ty_and_intro d₁ d₂, Δ => .ty_and_intro (embP d₁ Δ) (embP d₂ Δ)
  | .ty_sub d c, Δ => .ty_sub (embP d Δ) (embPSub c Δ)
def embPDef {s : Sig} {G : Ctx s} {r : Path s} {d : Def s} {D : Dec s} :
    DefTy G r d D → (Δ : SCl s) → SDefA G Δ r d D
  | .ty_def_typ, _ => .ty_def_typ
  | .ty_def_all d, Δ => .ty_def_all (embP d Δ)
  -- pDOT's nested literal: the opened rule of the absorbed judgment
  | .ty_def_new h d, Δ => .ty_def_open h (embPDefs d Δ)
  | .ty_def_path d, Δ => .ty_def_path (embP d Δ)
def embPDefs {s : Sig} {G : Ctx s} {r : Path s} {ds : Defs s} {T : Ty s} :
    DefsTy G r ds T → (Δ : SCl s) → SDefsA G Δ r ds T
  | .ty_defs_one d, Δ => .ty_defs_one (embPDef d Δ)
  | .ty_defs_cons ds d h, Δ => .ty_defs_cons (embPDefs ds Δ) (embPDef d Δ) h
def embPSub {s : Sig} {G : Ctx s} {S T : Ty s} : Sub G S T → (Δ : SCl s) → SSubA G Δ S T
  | .subtyp_top, _ => .subtyp_top
  | .subtyp_bot, _ => .subtyp_bot
  | .subtyp_refl, _ => .subtyp_refl
  | .subtyp_trans c₁ c₂, Δ => .subtyp_trans (embPSub c₁ Δ) (embPSub c₂ Δ)
  | .subtyp_and11, _ => .subtyp_and11
  | .subtyp_and12, _ => .subtyp_and12
  | .subtyp_and2 c₁ c₂, Δ => .subtyp_and2 (embPSub c₁ Δ) (embPSub c₂ Δ)
  | .subtyp_fld c, Δ => .subtyp_fld (embPSub c Δ)
  | .subtyp_typ c₁ c₂, Δ => .subtyp_typ (embPSub c₁ Δ) (embPSub c₂ Δ)
  | .subtyp_sngl_pq d₁ d₂ h, Δ => .subtyp_sngl_pq (embP d₁ Δ) (embP d₂ Δ) h
  | .subtyp_sngl_qp d₁ d₂ h, Δ => .subtyp_sngl_qp (embP d₁ Δ) (embP d₂ Δ) h
  | .subtyp_sel2 d, Δ => .subtyp_sel2 (embP d Δ)
  | .subtyp_sel1 d, Δ => .subtyp_sel1 (embP d Δ)
  | .subtyp_all c₁ c₂, Δ => .subtyp_all (embPSub c₁ Δ) (embPSub c₂ Δ.lift)
end

mutual
/-- The derivation uses no `ty_def_new`. -/
def NoDN {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} : STyA G Δ t T → Prop
  | .ty_var _ => True
  | .ty_all_intro d => NoDN d
  | .ty_all_elim d₁ d₂ => NoDN d₁ ∧ NoDN d₂
  | .ty_new_intro d => NoDNDefs d
  | .ty_new_elim d => NoDN d
  | .ty_rcd_intro d => NoDN d
  | .ty_let d₁ d₂ => NoDN d₁ ∧ NoDN d₂
  | .ty_sngl d₁ d₂ => NoDN d₁ ∧ NoDN d₂
  | .ty_path_elim d₁ d₂ => NoDN d₁ ∧ NoDN d₂
  | .ty_rec_intro d => NoDN d
  | .ty_rec_elim d => NoDN d
  | .ty_and_intro d₁ d₂ => NoDN d₁ ∧ NoDN d₂
  | .ty_sngl_refl d => NoDN d
  | .ty_sub d c => NoDN d ∧ NoDNSub c
  | .ty_claim _ => True
  | .ty_let_tree _ d _ u => NoDNDefs d ∧ NoDN u
  | .ty_new_pub _ d _ a => NoDNDefs d ∧ NoDN a
def NoDNDef {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {d : Def s} {D : Dec s} :
    SDefA G Δ r d D → Prop
  | .ty_def_typ => True
  | .ty_def_all d => NoDN d
  | .ty_def_new _ _ => False
  | .ty_def_path d => NoDN d
  | .ty_def_new_fresh _ d => NoDNDefs d
  | .ty_def_open _ d => NoDNDefs d
def NoDNDefs {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s} :
    SDefsA G Δ r ds T → Prop
  | .ty_defs_nil => True
  | .ty_defs_one d => NoDNDef d
  | .ty_defs_cons ds d _ => NoDNDefs ds ∧ NoDNDef d
def NoDNSub {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} : SSubA G Δ S T → Prop
  | .subtyp_top => True
  | .subtyp_bot => True
  | .subtyp_refl => True
  | .subtyp_trans c₁ c₂ => NoDNSub c₁ ∧ NoDNSub c₂
  | .subtyp_and11 => True
  | .subtyp_and12 => True
  | .subtyp_and2 c₁ c₂ => NoDNSub c₁ ∧ NoDNSub c₂
  | .subtyp_or1 => True
  | .subtyp_or2 => True
  | .subtyp_or_elim c₁ c₂ => NoDNSub c₁ ∧ NoDNSub c₂
  | .subtyp_sngl_self d => NoDN d
  | .subtyp_fld c => NoDNSub c
  | .subtyp_typ c₁ c₂ => NoDNSub c₁ ∧ NoDNSub c₂
  | .subtyp_sngl_pq d₁ d₂ _ => NoDN d₁ ∧ NoDN d₂
  | .subtyp_sngl_qp d₁ d₂ _ => NoDN d₁ ∧ NoDN d₂
  | .subtyp_sel2 d => NoDN d
  | .subtyp_sel1 d => NoDN d
  | .subtyp_all c₁ c₂ => NoDNSub c₁ ∧ NoDNSub c₂
  | .subtyp_mu _ => True
  | .subtyp_mu_elim => True
end

mutual
/-- **The embedding uses no `ty_def_new`.** -/
theorem embP_noDN {s : Sig} {G : Ctx s} {t : Tm s} {T : Ty s} :
    (d : HasTy G t T) → (Δ : SCl s) → NoDN (embP d Δ)
  | .ty_var _, _ => trivial
  | .ty_all_intro d, Δ => embP_noDN d Δ.lift
  | .ty_all_elim d₁ d₂, Δ => ⟨embP_noDN d₁ Δ, embP_noDN d₂ Δ⟩
  | .ty_new_intro d, Δ => embPDefs_noDN d Δ.lift
  | .ty_new_elim d, Δ => embP_noDN d Δ
  | .ty_rcd_intro d, Δ => embP_noDN d Δ
  | .ty_let d₁ d₂, Δ => ⟨embP_noDN d₁ Δ, embP_noDN d₂ Δ.lift⟩
  | .ty_sngl d₁ d₂, Δ => ⟨embP_noDN d₁ Δ, embP_noDN d₂ Δ⟩
  | .ty_path_elim d₁ d₂, Δ => ⟨embP_noDN d₁ Δ, embP_noDN d₂ Δ⟩
  | .ty_rec_intro d, Δ => embP_noDN d Δ
  | .ty_rec_elim d, Δ => embP_noDN d Δ
  | .ty_and_intro d₁ d₂, Δ => ⟨embP_noDN d₁ Δ, embP_noDN d₂ Δ⟩
  | .ty_sub d c, Δ => ⟨embP_noDN d Δ, embPSub_noDN c Δ⟩
theorem embPDef_noDN {s : Sig} {G : Ctx s} {r : Path s} {d : Def s} {D : Dec s} :
    (e : DefTy G r d D) → (Δ : SCl s) → NoDNDef (embPDef e Δ)
  | .ty_def_typ, _ => trivial
  | .ty_def_all d, Δ => embP_noDN d Δ
  | .ty_def_new _ d, Δ => embPDefs_noDN d Δ
  | .ty_def_path d, Δ => embP_noDN d Δ
theorem embPDefs_noDN {s : Sig} {G : Ctx s} {r : Path s} {ds : Defs s} {T : Ty s} :
    (e : DefsTy G r ds T) → (Δ : SCl s) → NoDNDefs (embPDefs e Δ)
  | .ty_defs_one d, Δ => embPDef_noDN d Δ
  | .ty_defs_cons ds d _, Δ => ⟨embPDefs_noDN ds Δ, embPDef_noDN d Δ⟩
theorem embPSub_noDN {s : Sig} {G : Ctx s} {S T : Ty s} :
    (c : Sub G S T) → (Δ : SCl s) → NoDNSub (embPSub c Δ)
  | .subtyp_top, _ => trivial
  | .subtyp_bot, _ => trivial
  | .subtyp_refl, _ => trivial
  | .subtyp_trans c₁ c₂, Δ => ⟨embPSub_noDN c₁ Δ, embPSub_noDN c₂ Δ⟩
  | .subtyp_and11, _ => trivial
  | .subtyp_and12, _ => trivial
  | .subtyp_and2 c₁ c₂, Δ => ⟨embPSub_noDN c₁ Δ, embPSub_noDN c₂ Δ⟩
  | .subtyp_fld c, Δ => embPSub_noDN c Δ
  | .subtyp_typ c₁ c₂, Δ => ⟨embPSub_noDN c₁ Δ, embPSub_noDN c₂ Δ⟩
  | .subtyp_sngl_pq d₁ d₂ _, Δ => ⟨embP_noDN d₁ Δ, embP_noDN d₂ Δ⟩
  | .subtyp_sngl_qp d₁ d₂ _, Δ => ⟨embP_noDN d₁ Δ, embP_noDN d₂ Δ⟩
  | .subtyp_sel2 d, Δ => embP_noDN d Δ
  | .subtyp_sel1 d, Δ => embP_noDN d Δ
  | .subtyp_all c₁ c₂, Δ => ⟨embPSub_noDN c₁ Δ, embPSub_noDN c₂ Δ.lift⟩
end

mutual
/-- **A derivation without `ty_def_new`**, of the same sequent. -/
def elimDN {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} :
    STyA G Δ t T → STyA G Δ t T
  | .ty_var h => .ty_var h
  | .ty_all_intro d => .ty_all_intro (elimDN d)
  | .ty_all_elim d₁ d₂ => .ty_all_elim (elimDN d₁) (elimDN d₂)
  | .ty_new_intro d => .ty_new_intro (elimDNDefs d)
  | .ty_new_elim d => .ty_new_elim (elimDN d)
  | .ty_rcd_intro d => .ty_rcd_intro (elimDN d)
  | .ty_let d₁ d₂ => .ty_let (elimDN d₁) (elimDN d₂)
  | .ty_sngl d₁ d₂ => .ty_sngl (elimDN d₁) (elimDN d₂)
  | .ty_path_elim d₁ d₂ => .ty_path_elim (elimDN d₁) (elimDN d₂)
  | .ty_rec_intro d => .ty_rec_intro (elimDN d)
  | .ty_rec_elim d => .ty_rec_elim (elimDN d)
  | .ty_and_intro d₁ d₂ => .ty_and_intro (elimDN d₁) (elimDN d₂)
  | .ty_sngl_refl d => .ty_sngl_refl (elimDN d)
  | .ty_sub d c => .ty_sub (elimDN d) (elimDNSub c)
  | .ty_claim h => .ty_claim h
  | .ty_let_tree M d k u => .ty_let_tree M (elimDNDefs d) k (elimDN u)
  | .ty_new_pub M d k a => .ty_new_pub M (elimDNDefs d) k (elimDN a)
def elimDNDef {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {d : Def s} {D : Dec s} :
    SDefA G Δ r d D → SDefA G Δ r d D
  | .ty_def_typ => .ty_def_typ
  | .ty_def_all d => .ty_def_all (elimDN d)
  -- the pDOT premise, embedded: the opened rule
  | .ty_def_new h d => .ty_def_open h (embPDefs d Δ)
  | .ty_def_path d => .ty_def_path (elimDN d)
  | .ty_def_new_fresh h d => .ty_def_new_fresh h (elimDNDefs d)
  | .ty_def_open h d => .ty_def_open h (elimDNDefs d)
def elimDNDefs {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s} :
    SDefsA G Δ r ds T → SDefsA G Δ r ds T
  | .ty_defs_nil => .ty_defs_nil
  | .ty_defs_one d => .ty_defs_one (elimDNDef d)
  | .ty_defs_cons ds d h => .ty_defs_cons (elimDNDefs ds) (elimDNDef d) h
def elimDNSub {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} : SSubA G Δ S T → SSubA G Δ S T
  | .subtyp_top => .subtyp_top
  | .subtyp_bot => .subtyp_bot
  | .subtyp_refl => .subtyp_refl
  | .subtyp_trans c₁ c₂ => .subtyp_trans (elimDNSub c₁) (elimDNSub c₂)
  | .subtyp_and11 => .subtyp_and11
  | .subtyp_and12 => .subtyp_and12
  | .subtyp_and2 c₁ c₂ => .subtyp_and2 (elimDNSub c₁) (elimDNSub c₂)
  | .subtyp_or1 => .subtyp_or1
  | .subtyp_or2 => .subtyp_or2
  | .subtyp_or_elim c₁ c₂ => .subtyp_or_elim (elimDNSub c₁) (elimDNSub c₂)
  | .subtyp_sngl_self d => .subtyp_sngl_self (elimDN d)
  | .subtyp_fld c => .subtyp_fld (elimDNSub c)
  | .subtyp_typ c₁ c₂ => .subtyp_typ (elimDNSub c₁) (elimDNSub c₂)
  | .subtyp_sngl_pq d₁ d₂ h => .subtyp_sngl_pq (elimDN d₁) (elimDN d₂) h
  | .subtyp_sngl_qp d₁ d₂ h => .subtyp_sngl_qp (elimDN d₁) (elimDN d₂) h
  | .subtyp_sel2 d => .subtyp_sel2 (elimDN d)
  | .subtyp_sel1 d => .subtyp_sel1 (elimDN d)
  | .subtyp_all c₁ c₂ => .subtyp_all (elimDNSub c₁) (elimDNSub c₂)
  | .subtyp_mu n => .subtyp_mu n
  | .subtyp_mu_elim => .subtyp_mu_elim
end

mutual
theorem elimDN_noDN {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} :
    (d : STyA G Δ t T) → NoDN (elimDN d)
  | .ty_var _ => trivial
  | .ty_all_intro d => elimDN_noDN d
  | .ty_all_elim d₁ d₂ => ⟨elimDN_noDN d₁, elimDN_noDN d₂⟩
  | .ty_new_intro d => elimDNDefs_noDN d
  | .ty_new_elim d => elimDN_noDN d
  | .ty_rcd_intro d => elimDN_noDN d
  | .ty_let d₁ d₂ => ⟨elimDN_noDN d₁, elimDN_noDN d₂⟩
  | .ty_sngl d₁ d₂ => ⟨elimDN_noDN d₁, elimDN_noDN d₂⟩
  | .ty_path_elim d₁ d₂ => ⟨elimDN_noDN d₁, elimDN_noDN d₂⟩
  | .ty_rec_intro d => elimDN_noDN d
  | .ty_rec_elim d => elimDN_noDN d
  | .ty_and_intro d₁ d₂ => ⟨elimDN_noDN d₁, elimDN_noDN d₂⟩
  | .ty_sngl_refl d => elimDN_noDN d
  | .ty_sub d c => ⟨elimDN_noDN d, elimDNSub_noDN c⟩
  | .ty_claim _ => trivial
  | .ty_let_tree _ d _ u => ⟨elimDNDefs_noDN d, elimDN_noDN u⟩
  | .ty_new_pub _ d _ a => ⟨elimDNDefs_noDN d, elimDN_noDN a⟩
theorem elimDNDef_noDN {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {d : Def s} {D : Dec s} :
    (e : SDefA G Δ r d D) → NoDNDef (elimDNDef e)
  | .ty_def_typ => trivial
  | .ty_def_all d => elimDN_noDN d
  | .ty_def_new _ d => embPDefs_noDN d Δ
  | .ty_def_path d => elimDN_noDN d
  | .ty_def_new_fresh _ d => elimDNDefs_noDN d
  | .ty_def_open _ d => elimDNDefs_noDN d
theorem elimDNDefs_noDN {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s}
    {T : Ty s} : (e : SDefsA G Δ r ds T) → NoDNDefs (elimDNDefs e)
  | .ty_defs_nil => trivial
  | .ty_defs_one d => elimDNDef_noDN d
  | .ty_defs_cons ds d _ => ⟨elimDNDefs_noDN ds, elimDNDef_noDN d⟩
theorem elimDNSub_noDN {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} :
    (c : SSubA G Δ S T) → NoDNSub (elimDNSub c)
  | .subtyp_top => trivial
  | .subtyp_bot => trivial
  | .subtyp_refl => trivial
  | .subtyp_trans c₁ c₂ => ⟨elimDNSub_noDN c₁, elimDNSub_noDN c₂⟩
  | .subtyp_and11 => trivial
  | .subtyp_and12 => trivial
  | .subtyp_and2 c₁ c₂ => ⟨elimDNSub_noDN c₁, elimDNSub_noDN c₂⟩
  | .subtyp_or1 => trivial
  | .subtyp_or2 => trivial
  | .subtyp_or_elim c₁ c₂ => ⟨elimDNSub_noDN c₁, elimDNSub_noDN c₂⟩
  | .subtyp_sngl_self d => elimDN_noDN d
  | .subtyp_fld c => elimDNSub_noDN c
  | .subtyp_typ c₁ c₂ => ⟨elimDNSub_noDN c₁, elimDNSub_noDN c₂⟩
  | .subtyp_sngl_pq d₁ d₂ _ => ⟨elimDN_noDN d₁, elimDN_noDN d₂⟩
  | .subtyp_sngl_qp d₁ d₂ _ => ⟨elimDN_noDN d₁, elimDN_noDN d₂⟩
  | .subtyp_sel2 d => elimDN_noDN d
  | .subtyp_sel1 d => elimDN_noDN d
  | .subtyp_all c₁ c₂ => ⟨elimDNSub_noDN c₁, elimDNSub_noDN c₂⟩
  | .subtyp_mu _ => trivial
  | .subtyp_mu_elim => trivial
end

/-- **`ty_def_new` is redundant** (checked): every sequent of the absorbed judgment has a
derivation that uses no `ty_def_new`, with the same context, claims, term and type. -/
theorem defNew_redundant {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s}
    (d : STyA G Δ t T) : ∃ d' : STyA G Δ t T, NoDN d' :=
  ⟨elimDN d, elimDN_noDN d⟩

end CoPDot.CoreReview

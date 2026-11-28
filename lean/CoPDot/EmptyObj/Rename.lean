import EmptyObj.Target

/-!
# Port of `CovOpenProof/Rename.lean` to the candidate judgments (GDOT-78)

**Generated.**  From `namespace EmptyP` to the end, this file is the text of the accepted module
`CovOpenProof/Rename.lean` of GDOT-74 (sha256
10fb5f020ce1efb374e97c6051dc2efc58b74d490cf7c613cfd349b39df42f77; the same bytes in the package
`tower/`), from its `namespace` line, with these names replaced everywhere: `STyo`, `SDefo`,
`SDefso`, `SSubo` by `STye`, `SDefe`, `SDefse`, `SSube`; `F1o`, `Memso`, `F1otop` by `F1e`, `Memse`,
`F1etop`; `sincl…` by `esincl…`; the contract names by those of `EmptyObj/Contracts.lean`; `oelab…`
by `eelab…`.  The namespace is `EmptyP`, and `CovOpenProof` is opened for the accepted declarations
that are not ported: the inner contracts and their helpers.  A declaration of this file hides the
accepted one of the same short name.

**Added to the accepted text:** the four inclusions `esincl…` of the accepted `STy` into the
candidate, by composition; one case in `orn_defs`, for `ty_defs_nil`.

Copied comments speak of GDOT-74 and of "the frozen contracts"; here the contracts are those of the
candidate.
-/

namespace EmptyP

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Repl)
open SealSource
open SrcWeaken
open SrcSubst (ClSub)
open TermWeaken
open NestedRel (retype)
open SelfAlloc (IsPath)
open OpenedRec (FTy FSub FDef FDefs)
open OpenedSubst (FCtxSub sb_fty sb_fsub sb_fdefs fretype)
open CovOpen
open CovOpenProof
open EmptyQ
open EmptyC

/-! ## The accepted public judgment in the candidate target -/

/-- Every derivation of the accepted `STy` is a derivation of the candidate target: the frozen
inclusion into `STyo`, then `eincl`. -/
def esincl {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} (d : STy G Δ t T) :
    STye G Δ t T := eincl (CovOpen.sincl d)
def esinclDef {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {d : Def s} {D : Dec s}
    (h : SDef G Δ r d D) : SDefe G Δ r d D := einclDef (CovOpen.sinclDef h)
def esinclDefs {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s}
    (h : SDefs G Δ r ds T) : SDefse G Δ r ds T := einclDefs (CovOpen.sinclDefs h)
def esinclSub {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} (h : SSub G Δ S T) :
    SSube G Δ S T := einclSub (CovOpen.sinclSub h)


/-! ## The fragment along a renaming -/

section
variable {s t : Sig} {ρ : Rename s t} {G₁ : Ctx s} {G₂ : Ctx t} {Δ₁ : SCl s} {Δ₂ : SCl t}

/-- The context condition of the substitution theorem, at a renaming. -/
def fctxOfRen (hG : CtxRen ρ G₁ G₂) : FCtxSub (PathSubst.ofRename ρ) G₁ G₂ Δ₂ := fun y =>
  fretype (Ty.subst_ofRename _ ρ).symm (.ty_var (hG y))

/-- The claim condition of the substitution theorem, at a renaming. -/
theorem clSubOfRen (hΔ : ClRen ρ Δ₁ Δ₂) : ClSub (PathSubst.ofRename ρ) Δ₁ Δ₂ := by
  intro p A L U h
  rw [Path.subst_ofRename, Ty.subst_ofRename, Ty.subst_ofRename]
  exact hΔ p A L U h

/-- **A term of the fragment along a renaming.** -/
def frn_tm {e : Tm s} {U : Ty s} (d : FTy G₁ Δ₁ e U) (ρ : Rename s t) (hG : CtxRen ρ G₁ G₂)
    (hΔ : ClRen ρ Δ₁ Δ₂) : FTy G₂ Δ₂ (e.rename ρ) (U.rename ρ) := by
  have h := sb_fty d (PathSubst.ofRename ρ) (fctxOfRen hG) (clSubOfRen hΔ)
  rw [Tm.subst_ofRename, Ty.subst_ofRename] at h
  exact h

/-- **A subtyping of the fragment along a renaming.** -/
def frn_sub {S U : Ty s} (d : FSub G₁ Δ₁ S U) (ρ : Rename s t) (hG : CtxRen ρ G₁ G₂)
    (hΔ : ClRen ρ Δ₁ Δ₂) : FSub G₂ Δ₂ (S.rename ρ) (U.rename ρ) := by
  have h := sb_fsub d (PathSubst.ofRename ρ) (fctxOfRen hG) (clSubOfRen hΔ)
  rw [Ty.subst_ofRename, Ty.subst_ofRename] at h
  exact h

/-- **A definition list of the fragment along a renaming.** -/
def frn_defs {r : Path s} {ds : Defs s} {T : Ty s} (d : FDefs G₁ Δ₁ r ds T) (ρ : Rename s t)
    (hG : CtxRen ρ G₁ G₂) (hΔ : ClRen ρ Δ₁ Δ₂) :
    FDefs G₂ Δ₂ (r.rename ρ) (ds.rename ρ) (T.rename ρ) := by
  have h := sb_fdefs d (PathSubst.ofRename ρ) (fctxOfRen hG) (clSubOfRen hΔ)
  rw [Path.subst_ofRename, Defs.subst_ofRename, Ty.subst_ofRename] at h
  exact h

end

/-- A term of the fragment under a new variable. -/
def fweaken_tm {s : Sig} {G : Ctx s} {Δ : SCl s} (V : Ty s)
    (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) {e : Tm s} {U : Ty s}
    (d : FTy G Δ e U) : FTy (G.cons V) (Δ.cons N) e.weaken U.weaken :=
  frn_tm d Rename.succ (CtxRen.succ_cons G V) (ClRen.succ_cons Δ N)

/-! ## Paths and subtyping of the extended target, in the accepted judgment -/

mutual
/-- **A typing of a path in the extended target is an accepted typing of it.** -/
def toSO : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    STye G Δ e U → IsPath e → STy G Δ e U
  | _, _, _, _, _, .ty_var h, _ => .ty_var h
  | _, _, _, _, _, .ty_all_intro _, hp => False.elim hp
  | _, _, _, _, _, .ty_all_elim _ _, hp => False.elim hp
  | _, _, _, _, _, .ty_new_intro _, hp => False.elim hp
  | _, _, _, _, _, .ty_new_elim d, _ => .ty_new_elim (toSO d trivial)
  | _, _, _, _, _, .ty_rcd_intro d, _ => .ty_rcd_intro (toSO d trivial)
  | _, _, _, _, _, .ty_let _ _, hp => False.elim hp
  | _, _, _, _, _, .ty_sngl d₁ d₂, _ => .ty_sngl (toSO d₁ trivial) (toSO d₂ trivial)
  | _, _, _, _, _, .ty_path_elim d₁ d₂, _ => .ty_path_elim (toSO d₁ trivial) (toSO d₂ trivial)
  | _, _, _, _, _, .ty_rec_intro d, _ => .ty_rec_intro (toSO d trivial)
  | _, _, _, _, _, .ty_rec_elim d, _ => .ty_rec_elim (toSO d trivial)
  | _, _, _, _, _, .ty_and_intro d₁ d₂, _ => .ty_and_intro (toSO d₁ trivial) (toSO d₂ trivial)
  | _, _, _, _, _, .ty_sub d c, hp => .ty_sub (toSO d hp) (toSsubO c)
  | _, _, _, _, _, .ty_claim h, _ => .ty_claim h
  | _, _, _, _, _, .ty_let_tree _ _ _ _, hp => False.elim hp
  | _, _, _, _, _, .ty_new_pub _ _ _ _, hp => False.elim hp
/-- **A subtyping of the extended target is an accepted subtyping.** -/
def toSsubO : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {S U : Ty s} →
    SSube G Δ S U → SSub G Δ S U
  | _, _, _, _, _, .subtyp_top => .subtyp_top
  | _, _, _, _, _, .subtyp_bot => .subtyp_bot
  | _, _, _, _, _, .subtyp_refl => .subtyp_refl
  | _, _, _, _, _, .subtyp_trans d₁ d₂ => .subtyp_trans (toSsubO d₁) (toSsubO d₂)
  | _, _, _, _, _, .subtyp_and11 => .subtyp_and11
  | _, _, _, _, _, .subtyp_and12 => .subtyp_and12
  | _, _, _, _, _, .subtyp_and2 d₁ d₂ => .subtyp_and2 (toSsubO d₁) (toSsubO d₂)
  | _, _, _, _, _, .subtyp_fld d => .subtyp_fld (toSsubO d)
  | _, _, _, _, _, .subtyp_typ d₁ d₂ => .subtyp_typ (toSsubO d₁) (toSsubO d₂)
  | _, _, _, _, _, .subtyp_sngl_pq dp dq r =>
      .subtyp_sngl_pq (toSO dp trivial) (toSO dq trivial) r
  | _, _, _, _, _, .subtyp_sngl_qp dp dq r =>
      .subtyp_sngl_qp (toSO dp trivial) (toSO dq trivial) r
  | _, _, _, _, _, .subtyp_sel2 d => .subtyp_sel2 (toSO d trivial)
  | _, _, _, _, _, .subtyp_sel1 d => .subtyp_sel1 (toSO d trivial)
  | _, _, _, _, _, .subtyp_all d₁ d₂ => .subtyp_all (toSsubO d₁) (toSsubO d₂)
  | _, _, _, _, _, .subtyp_mu d => .subtyp_mu d
end

/-- A typing of a path in the extended target, as an accepted typing. -/
def toSpathO {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s} {U : Ty s}
    (d : STye G Δ (.path p) U) : STy G Δ (.path p) U := toSO d trivial

/-! ## The extended target along a renaming -/

/-- A derivation of the extended target at an equal type. -/
def oretype {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T U : Ty s} (e : T = U)
    (h : STye G Δ t T) : STye G Δ t U := e ▸ h

mutual
/-- **Source typing of any term along a renaming.** -/
def orn_tm : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {e : Tm s} → {U : Ty s} →
    STye G₁ Δ₁ e U → {t : Sig} → (ρ : Rename s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} →
    CtxRen ρ G₁ G₂ → ClRen ρ Δ₁ Δ₂ → STye G₂ Δ₂ (e.rename ρ) (U.rename ρ)
  | _, _, _, _, _, .ty_var h, _, ρ, _, _, hG, _ =>
      .ty_var ((hG _).trans (congrArg (fun T => T.rename ρ) h))
  | _, _, _, _, _, .ty_all_intro d, _, ρ, _, _, hG, hΔ =>
      .ty_all_intro (orn_tm d ρ.lift (hG.cons _) hΔ.lift)
  | _, _, _, _, _, .ty_all_elim (q := q) (T := T) d₁ d₂, _, ρ, _, _, hG, hΔ =>
      oretype (open_rename T q ρ).symm
        (.ty_all_elim (T := T.rename ρ.lift) (orn_tm d₁ ρ hG hΔ) (orn_tm d₂ ρ hG hΔ))
  | _, _, _, _, _, .ty_new_intro d, _, ρ, _, _, hG, hΔ =>
      .ty_new_intro (orn_defs d ρ.lift (hG.consSelf _) hΔ.lift)
  | _, _, _, _, _, .ty_new_elim d, _, ρ, _, _, hG, hΔ => .ty_new_elim (orn_tm d ρ hG hΔ)
  | _, _, _, _, _, .ty_rcd_intro d, _, ρ, _, _, hG, hΔ => .ty_rcd_intro (orn_tm d ρ hG hΔ)
  | _, _, _, _, _, .ty_let (U := U) d₁ d₂, _, ρ, _, _, hG, hΔ =>
      .ty_let (orn_tm d₁ ρ hG hΔ)
        (oretype (weaken_rename U ρ) (orn_tm d₂ ρ.lift (hG.cons _) hΔ.lift))
  | _, _, _, _, _, .ty_sngl d₁ d₂, _, ρ, _, _, hG, hΔ =>
      .ty_sngl (orn_tm d₁ ρ hG hΔ) (orn_tm d₂ ρ hG hΔ)
  | _, _, _, _, _, .ty_path_elim d₁ d₂, _, ρ, _, _, hG, hΔ =>
      .ty_path_elim (orn_tm d₁ ρ hG hΔ) (orn_tm d₂ ρ hG hΔ)
  | _, _, _, _, _, .ty_rec_intro (p := p) (T := T) d, _, ρ, _, _, hG, hΔ =>
      .ty_rec_intro (oretype (open_rename T p ρ) (orn_tm d ρ hG hΔ))
  | _, _, _, _, _, .ty_rec_elim (p := p) (T := T) d, _, ρ, _, _, hG, hΔ =>
      oretype (open_rename T p ρ).symm (.ty_rec_elim (T := T.rename ρ.lift) (orn_tm d ρ hG hΔ))
  | _, _, _, _, _, .ty_and_intro d₁ d₂, _, ρ, _, _, hG, hΔ =>
      .ty_and_intro (orn_tm d₁ ρ hG hΔ) (orn_tm d₂ ρ hG hΔ)
  | _, _, _, _, _, .ty_sub d₁ d₂, _, ρ, _, _, hG, hΔ =>
      .ty_sub (orn_tm d₁ ρ hG hΔ) (esinclSub (rn_sub (toSsubO d₂) ρ hG hΔ))
  | _, _, _, _, _, .ty_claim h, _, _, _, _, _, hΔ => .ty_claim (hΔ _ _ _ _ h)
  | _, _, _, _, _, .ty_let_tree (U := U) M dd dt du, _, ρ, _, _, hG, hΔ =>
      .ty_let_tree (M.subst (PathSubst.ofRename ρ))
        (orn_defs dd ρ.lift (hG.consSelf _) (clRen_cons_tree hΔ M))
        (rn_tree dt ρ hG hΔ (LvRen.outer ρ) (Nat.le_refl _))
        (oretype (weaken_rename U ρ) (orn_tm du ρ.lift (hG.cons _) (clRen_cons_tree hΔ M)))
  | _, _, _, _, _, .ty_new_pub (V := V) M dd dt dv, _, ρ, _, _, hG, hΔ =>
      .ty_new_pub (M.subst (PathSubst.ofRename ρ))
        (orn_defs dd ρ.lift (hG.consSelf _) (clRen_cons_tree hΔ M))
        (rn_tree dt ρ hG hΔ (LvRen.outer ρ) (Nat.le_refl _))
        (oretype (weaken_rename V ρ) (orn_tm dv ρ.lift (hG.cons _) (clRen_cons_tree hΔ M)))
/-- **Source typing of a definition along a renaming.**  Both rules for a nested literal: the
opened one, whose premise is a pDOT derivation, and the one under a fresh self. -/
def orn_def : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {r : Path s} → {d : Def s} → {D : Dec s} →
    SDefe G₁ Δ₁ r d D → {t : Sig} → (ρ : Rename s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} →
    CtxRen ρ G₁ G₂ → ClRen ρ Δ₁ Δ₂ → SDefe G₂ Δ₂ (r.rename ρ) (d.rename ρ) (D.rename ρ)
  | _, _, _, _, _, _, .ty_def_typ, _, _, _, _, _, _ => .ty_def_typ
  | _, _, _, _, _, _, .ty_def_all d, _, ρ, _, _, hG, hΔ => .ty_def_all (orn_tm d ρ hG hΔ)
  | _, _, _, _, _, _, .ty_def_new (T := T) (r := r) (b := b) (ds := ds) ht d, _, ρ, _, _, hG, _ =>
      .ty_def_new (CoPDotStore.tight_mu_rename ht ρ)
        (pdefs_cast (defs_open_rename ds (r.sel b) ρ) (open_rename T (r.sel b) ρ)
          (prn_defs d ρ hG))
  | _, _, _, _, _, _, .ty_def_open (T := T) (r := r) (b := b) (ds := ds) ht d, _, ρ, _, _, hG, hΔ =>
      .ty_def_open (CoPDotStore.tight_mu_rename ht ρ)
        (OpenedSubst.fdefs_cast (defs_open_rename ds (r.sel b) ρ) (open_rename T (r.sel b) ρ)
          (frn_defs d ρ hG hΔ))
  | _, _, _, _, _, _, .ty_def_path d, _, ρ, _, _, hG, hΔ => .ty_def_path (orn_tm d ρ hG hΔ)
  | _, _, _, _, _, _, .ty_def_new_fresh ht d, _, ρ, _, _, hG, hΔ =>
      .ty_def_new_fresh (CoPDotStore.tight_mu_rename ht ρ)
        (orn_defs d ρ.lift (hG.consSelf _) hΔ.lift)
/-- **Source typing of a list of definitions along a renaming.** -/
def orn_defs : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {r : Path s} → {ds : Defs s} →
    {T : Ty s} → SDefse G₁ Δ₁ r ds T → {t : Sig} → (ρ : Rename s t) → {G₂ : Ctx t} →
    {Δ₂ : SCl t} → CtxRen ρ G₁ G₂ → ClRen ρ Δ₁ Δ₂ →
    SDefse G₂ Δ₂ (r.rename ρ) (ds.rename ρ) (T.rename ρ)
  | _, _, _, _, _, _, .ty_defs_nil, _, _, _, _, _, _ => .ty_defs_nil
  | _, _, _, _, _, _, .ty_defs_one d, _, ρ, _, _, hG, hΔ => .ty_defs_one (orn_def d ρ hG hΔ)
  | _, _, _, _, _, _, .ty_defs_cons d₁ d₂ h, _, ρ, _, _, hG, hΔ =>
      .ty_defs_cons (orn_defs d₁ ρ hG hΔ) (orn_def d₂ ρ hG hΔ) (hasnt_label_rename h ρ)
end

/-! ## Weakening under a new variable -/

/-- **A term of the extended target under a new variable**, declared at any `V`, with any
claims `N`. -/
def oweaken_tm {s : Sig} {G : Ctx s} {Δ : SCl s} (V : Ty s)
    (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) {t : Tm s} {U : Ty s}
    (d : STye G Δ t U) : STye (G.cons V) (Δ.cons N) t.weaken U.weaken :=
  orn_tm d Rename.succ (CtxRen.succ_cons G V) (ClRen.succ_cons Δ N)

end EmptyP

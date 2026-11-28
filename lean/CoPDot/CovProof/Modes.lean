import CovProof.Erase

/-!
# The mode contracts: `C1gNP`, `C1gNS`, `C1gOP`, `C1gOS`, `C1gJ` (GDOT-68, new)

Proofs of five frozen contracts of `Coverage/Contracts.lean`, by structural recursion on the
marked derivations of the classes N, O and J.

* `trNP`, `trNS`: class N under `InvN`, into the accepted avoiding mode at the same set.
  `trNSp`: a derivation of N⁺ carries an avoiding typing of a path from the erased left type to
  the erased right type (`NPath.sub`, the accepted `mu_npath_sub` for a recursive step whose
  self is readable, `rec_elim` and `rec_intro` for the two steps at a constant body).
* `trOP`, `trOS`: class O under `Inv`, into `STy` at a path and `SSub`.  The premise of a
  recursive-subtyping step is in N; it is translated under `invToN` and gives the accepted
  `subtyp_mu`.  `trOSp`: a derivation of O⁺ carries an ordinary typing of a path, **along any
  renaming of the target context**: at the identity it is the step at a path of `iP_ISub`, and
  at the weakening under an allocation variable it is the step that the object rule uses.
* `trJS`: class J under `AnchLe`, in every target context, into the accepted justification mode
  at the same level: `JSub.inj` for a lower bound at a leaf; `JPath.claim` and `JSub.sel1` for
  an upper bound at a leaf rooted below the level.
* `c1gNP : C1gNP`, `c1gNS : C1gNS`, `c1gOP : C1gOP`, `c1gOS : C1gOS`, `c1gJ : C1gJ`.
-/

namespace CovProof

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open SrcWeaken
open SrcSubst
open NestedRel (retype)
open SelfAlloc (nretype)

/-- The erasure of a recursive type at a weakened body. -/
theorem erase_mu_weaken {s : Sig} (T : GTy s) :
    (GTy.mu (T.weaken : GTy (s,x))).erase = .mu (T.erase.weaken) := by
  show Ty.mu (T.weaken : GTy (s,x)).erase = _
  rw [GTy.erase_weaken]

/-! ## Class N -/

mutual
def trNP {s : Sig} {Γ : GCtx s} {u a : Av s} {Θ : GCl s} {p : Path s} {T : GTy s} {i : Nat} :
    NP Γ u a Θ p T i → (G : Ctx s) → (Δ : SCl s) → InvN Γ u a Θ G Δ → NPath G Δ a p T.erase
  | .var (x := x) hu ha h, _, _, inv =>
      nretype (by rw [← h, erase_lookup]) (inv.wit x hu ha)
  | .leaf hΘ _, _, _, inv => .claim (inv.anch _ _ _ _ hΘ)
  | .fldE d, G, Δ, inv => .new_elim (trNP d G Δ inv)
  | .fldI d, G, Δ, inv => .rcd_intro (trNP d G Δ inv)
  | .later d, G, Δ, inv => trNP d G Δ inv
  | .muI (p := p) (T := T) d, G, Δ, inv =>
      .rec_intro (nretype (GTy.erase_substPath T p) (trNP d G Δ inv))
  | .muE (p := p) (T := T) d, G, Δ, inv =>
      nretype (GTy.erase_substPath T p).symm (.rec_elim (trNP d G Δ inv))
  | .snglTrans d₁ d₂, G, Δ, inv => .sngl (trNP d₁ G Δ inv) (trNP d₂ G Δ inv)
  | .snglE d₁ d₂, G, Δ, inv => .path_elim (trNP d₁ G Δ inv) (trNP d₂ G Δ inv)
  | .isub c d, G, Δ, inv => trNSp c G Δ inv (trNP d G Δ inv)
def trNS {s : Sig} {Γ : GCtx s} {u a : Av s} {Θ : GCl s} {i : Nat} {T₁ T₂ : GTy s} :
    NS Γ u a Θ i T₁ T₂ → (G : Ctx s) → (Δ : SCl s) → InvN Γ u a Θ G Δ →
    NSub G Δ a T₁.erase T₂.erase
  | .refl, _, _, _ => .refl
  | .trans c₁ c₂, G, Δ, inv => .trans (trNS c₁ G Δ inv) (trNS c₂ G Δ inv)
  | .laterIdx c, G, Δ, inv => trNS c G Δ inv
  | .idxLater c, G, Δ, inv => trNS c G Δ inv
  | .addLater, _, _, _ => .refl
  | .top, _, _, _ => .top
  | .bot, _, _, _ => .bot
  | .and1, _, _, _ => .and11
  | .and2, _, _, _ => .and12
  | .and c₁ c₂, G, Δ, inv => .and2 (trNS c₁ G Δ inv) (trNS c₂ G Δ inv)
  | .selStp d, G, Δ, inv => .sel1 (trNP d G Δ inv)
  | .stpSel d, G, Δ, inv => .sel2 (trNP d G Δ inv)
  | .muMu (i := i) (T₁ := T₁) c, G, Δ, inv =>
      .mu (trNS c (G.consSelf T₁.erase) Δ.lift
        (invNUnderSelf inv (GTy.laterN i T₁) T₁.erase _ (fun _ => rfl)
          (fun h => Bool.noConfusion (h : true = false))))
  | .all (i := i) (T₂ := T₂) c₁ c₂, G, Δ, inv =>
      .all (trNS c₁ G Δ inv)
        (trNS c₂ (G.cons T₂.erase) Δ.lift
          (invNParam inv (GTy.laterN (i + 1) T₂) T₂.erase (GTy.erase_laterN _ _)))
  | .fld c, G, Δ, inv => .fld (trNS c G Δ inv)
  | .typ c₁ c₂, G, Δ, inv => .typ (trNS c₁ G Δ inv) (trNS c₂ G Δ inv)
  | .eq h, _, _, _ => nsretype rfl (geq_erase h) .refl
def trNSp {s : Sig} {Γ : GCtx s} {u a : Av s} {Θ : GCl s} {i : Nat} {T₁ T₂ : GTy s} :
    NSp Γ u a Θ i T₁ T₂ → (G : Ctx s) → (Δ : SCl s) → InvN Γ u a Θ G Δ → {p : Path s} →
    NPath G Δ a p T₁.erase → NPath G Δ a p T₂.erase
  | .ofN c, G, Δ, inv, _, d => .sub d (trNS c G Δ inv)
  | .trans c₁ c₂, G, Δ, inv, _, d => trNSp c₂ G Δ inv (trNSp c₁ G Δ inv d)
  | .muStp (T := T), _, _, _, p, d =>
      nretype (Ty.weaken_substPath T.erase p) (.rec_elim (nretype (erase_mu_weaken T) d))
  | .stpMu (T := T), _, _, _, p, d =>
      nretype (erase_mu_weaken T).symm
        (.rec_intro (nretype (Ty.weaken_substPath T.erase p).symm d))
  | .muMu (i := i) (T₁ := T₁) c, G, Δ, inv, _, d =>
      mu_npath_sub d
        (trNS c (G.consSelf T₁.erase) Δ.lift
          (invNUnderSelf inv (GTy.laterN i T₁) T₁.erase _ (fun _ => rfl)
            (fun _ => nretype (GTy.erase_laterN i T₁).symm (.var rfl rfl))))
end

/-- **C1g, class N, path typing.** -/
def c1gNP : C1gNP := fun _ _ _ _ _ _ _ d G Δ inv => trNP d G Δ inv

/-- **C1g, class N, subtyping.** -/
def c1gNS : C1gNS := fun _ _ _ _ _ _ _ c G Δ inv => trNS c G Δ inv

/-! ## Class O -/

mutual
def trOP {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {p : Path s} {T : GTy s} {i : Nat} :
    OP Γ u Θ p T i → (G : Ctx s) → (Δ : SCl s) → Inv Γ u Θ G Δ → STy G Δ (.path p) T.erase
  | .var (x := x) hu h, _, _, inv => retype (by rw [← h, erase_lookup]) (inv.wit x hu)
  | .leaf hΘ _, _, _, inv => .ty_claim (inv.anch _ _ _ _ hΘ)
  | .fldE d, G, Δ, inv => .ty_new_elim (trOP d G Δ inv)
  | .fldI d, G, Δ, inv => .ty_rcd_intro (trOP d G Δ inv)
  | .later d, G, Δ, inv => trOP d G Δ inv
  | .muI (p := p) (T := T) d, G, Δ, inv =>
      .ty_rec_intro (retype (GTy.erase_substPath T p) (trOP d G Δ inv))
  | .muE (p := p) (T := T) d, G, Δ, inv =>
      retype (GTy.erase_substPath T p).symm (.ty_rec_elim (trOP d G Δ inv))
  | .snglTrans d₁ d₂, G, Δ, inv => .ty_sngl (trOP d₁ G Δ inv) (trOP d₂ G Δ inv)
  | .snglE d₁ d₂, G, Δ, inv => .ty_path_elim (trOP d₁ G Δ inv) (trOP d₂ G Δ inv)
  | .isub (T₁ := T₁) (T₂ := T₂) c d, G, Δ, inv =>
      retype (Ty.rename_id T₂.erase)
        (trOSp c G Δ inv Rename.id (ctxRen_id G) (clRen_id Δ)
          (retype (Ty.rename_id T₁.erase).symm (trOP d G Δ inv)))
def trOS {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {i : Nat} {T₁ T₂ : GTy s} :
    OS Γ u Θ i T₁ T₂ → (G : Ctx s) → (Δ : SCl s) → Inv Γ u Θ G Δ → SSub G Δ T₁.erase T₂.erase
  | .refl, _, _, _ => .subtyp_refl
  | .trans c₁ c₂, G, Δ, inv => .subtyp_trans (trOS c₁ G Δ inv) (trOS c₂ G Δ inv)
  | .laterIdx c, G, Δ, inv => trOS c G Δ inv
  | .idxLater c, G, Δ, inv => trOS c G Δ inv
  | .addLater, _, _, _ => .subtyp_refl
  | .top, _, _, _ => .subtyp_top
  | .bot, _, _, _ => .subtyp_bot
  | .and1, _, _, _ => .subtyp_and11
  | .and2, _, _, _ => .subtyp_and12
  | .and c₁ c₂, G, Δ, inv => .subtyp_and2 (trOS c₁ G Δ inv) (trOS c₂ G Δ inv)
  | .selStp d, G, Δ, inv => .subtyp_sel1 (trOP d G Δ inv)
  | .stpSel d, G, Δ, inv => .subtyp_sel2 (trOP d G Δ inv)
  | .muMu (i := i) (T₁ := T₁) c, G, Δ, inv =>
      .subtyp_mu (trNS c (G.consSelf T₁.erase) Δ.lift
        (invToN inv (GTy.laterN i T₁) T₁.erase))
  | .all (i := i) (T₂ := T₂) c₁ c₂, G, Δ, inv =>
      .subtyp_all (trOS c₁ G Δ inv)
        (trOS c₂ (G.cons T₂.erase) Δ.lift
          (invParam inv (GTy.laterN (i + 1) T₂) T₂.erase (GTy.erase_laterN _ _)))
  | .fld c, G, Δ, inv => .subtyp_fld (trOS c G Δ inv)
  | .typ c₁ c₂, G, Δ, inv => .subtyp_typ (trOS c₁ G Δ inv) (trOS c₂ G Δ inv)
  | .eq h, _, _, _ => sretype rfl (geq_erase h) .subtyp_refl
/-- A derivation of O⁺ at a path, along a renaming of the target context. -/
def trOSp {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {i : Nat} {T₁ T₂ : GTy s} :
    OSp Γ u Θ i T₁ T₂ → (G : Ctx s) → (Δ : SCl s) → Inv Γ u Θ G Δ → {t : Sig} →
    (ρ : Rename s t) → {G' : Ctx t} → {Δ' : SCl t} → CtxRen ρ G G' → ClRen ρ Δ Δ' →
    {p : Path t} → STy G' Δ' (.path p) (T₁.erase.rename ρ) →
    STy G' Δ' (.path p) (T₂.erase.rename ρ)
  | .ofO c, G, Δ, inv, _, ρ, _, _, hG, hΔ, _, d => .ty_sub d (rn_sub (trOS c G Δ inv) ρ hG hΔ)
  | .trans c₁ c₂, G, Δ, inv, _, ρ, _, _, hG, hΔ, _, d =>
      trOSp c₂ G Δ inv ρ hG hΔ (trOSp c₁ G Δ inv ρ hG hΔ d)
  | .muStp (T := T), _, _, _, _, ρ, _, _, _, _, p, d =>
      retype (Ty.weaken_substPath (T.erase.rename ρ) p)
        (.ty_rec_elim (retype (by rw [erase_mu_weaken]; show Ty.mu _ = _; rw [weaken_rename]) d))
  | .stpMu (T := T), _, _, _, _, ρ, _, _, _, _, p, d =>
      retype (by rw [erase_mu_weaken]; show Ty.mu _ = Ty.mu _; rw [weaken_rename])
        (.ty_rec_intro (T := (T.erase.rename ρ).weaken)
          (retype (Ty.weaken_substPath (T.erase.rename ρ) p).symm d))
  | .muMu (i := i) (T₁ := T₁) c, G, Δ, inv, _, ρ, _, _, hG, hΔ, _, d =>
      mu_path_sub d
        (rn_sub
          (trOS c (G.consSelf T₁.erase) Δ.lift
            (invSelfReadable inv (GTy.laterN i T₁) T₁.erase (GTy.erase_laterN i T₁)))
          ρ.lift (hG.consSelf T₁.erase) hΔ.lift)
end

/-- **C1g, class O, path typing.** -/
def c1gOP : C1gOP := fun _ _ _ _ _ _ d G Δ inv => trOP d G Δ inv

/-- **C1g, class O, subtyping.** -/
def c1gOS : C1gOS := fun _ _ _ _ _ _ c G Δ inv => trOS c G Δ inv

/-- A derivation of O⁺ at a path of the same context. -/
def trOSpId {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {i : Nat} {T₁ T₂ : GTy s}
    (c : OSp Γ u Θ i T₁ T₂) (G : Ctx s) (Δ : SCl s) (inv : Inv Γ u Θ G Δ) {p : Path s}
    (d : STy G Δ (.path p) T₁.erase) : STy G Δ (.path p) T₂.erase :=
  retype (Ty.rename_id T₂.erase)
    (trOSp c G Δ inv Rename.id (ctxRen_id G) (clRen_id Δ)
      (retype (Ty.rename_id T₁.erase).symm d))

/-! ## Class J -/

def trJS {s : Sig} {n : Nat} {Θ : GCl s} {Γ : GCtx s} {i : Nat} {T₁ T₂ : GTy s} :
    JS n Θ Γ i T₁ T₂ → (G : Ctx s) → (Δ : SCl s) → AnchLe Θ Δ → JSub n G Δ T₁.erase T₂.erase
  | .refl, _, _, _ => .refl
  | .trans c₁ c₂, G, Δ, h => .trans (trJS c₁ G Δ h) (trJS c₂ G Δ h)
  | .top, _, _, _ => .top
  | .bot, _, _, _ => .bot
  | .and1, _, _, _ => .and11
  | .and2, _, _, _ => .and12
  | .and c₁ c₂, G, Δ, h => .and2 (trJS c₁ G Δ h) (trJS c₂ G Δ h)
  | .fld c, G, Δ, h => .fld (trJS c G Δ h)
  | .typ c₁ c₂, G, Δ, h => .typ (trJS c₁ G Δ h) (trJS c₂ G Δ h)
  | .laterIdx c, G, Δ, h => trJS c G Δ h
  | .idxLater c, G, Δ, h => trJS c G Δ h
  | .addLater, _, _, _ => .refl
  | .eq he, _, _, _ => jretype rfl (geq_erase he) .refl
  | .low hΘ _, _, _, h => .inj (h _ _ _ _ hΘ)
  | .up hΘ hl _, _, _, h => .sel1 (.claim (h _ _ _ _ hΘ) hl) hl

/-- **C1g, class J.** -/
def c1gJ : C1gJ := fun _ _ _ _ _ _ c G Δ h => trJS c G Δ h

end CovProof

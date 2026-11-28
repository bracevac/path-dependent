import CovAnd

/-!
# Ported from `CovProof/Modes.lean` (GDOT-71, new)

Generated.  The declarations of the accepted module `CovProof/Modes.lean` that mention a marked family the
extension replaces, or a declaration ported before, with the names of the families replaced
(`OP`, `OS`, `OSp`, `F1`, `F1top`, `Mems` by `OPa`, `OSa`, `OSpa`, `F1a`, `F1atop`, `Memsa`) and
the names of the contracts and of their inhabitants given the suffix `a`.  The statements and
the proofs are otherwise the accepted text.  The other declarations of that module are used as
they are, from the namespace `CovProof`.

Ported: `trOP`, `trOS`, `trOSp`, `c1gOPa`, `c1gOSa`, `trOSpId`.

**One case is added**, in `trOSp`, for the constructor `OSpa.and`: the two premises are
translated at the same path, and the accepted rule `ty_and_intro` of the target gives the
intersection.  It is the only new proof text of the ported modules.
-/



namespace CovAndProof

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open SrcWeaken
open SrcSubst
open NestedRel (retype)
open SelfAlloc (nretype)
open CovProof
open CovAnd

/-! ## Class O -/

mutual
def trOP {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {p : Path s} {T : GTy s} {i : Nat} :
    OPa Γ u Θ p T i → (G : Ctx s) → (Δ : SCl s) → Inv Γ u Θ G Δ → STy G Δ (.path p) T.erase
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
    OSa Γ u Θ i T₁ T₂ → (G : Ctx s) → (Δ : SCl s) → Inv Γ u Θ G Δ → SSub G Δ T₁.erase T₂.erase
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
    OSpa Γ u Θ i T₁ T₂ → (G : Ctx s) → (Δ : SCl s) → Inv Γ u Θ G Δ → {t : Sig} →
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
  /- The added rule: the two translations at the same path, by the intersection rule of the
  target. -/
  | .and c₁ c₂, G, Δ, inv, _, ρ, _, _, hG, hΔ, _, d =>
      .ty_and_intro (trOSp c₁ G Δ inv ρ hG hΔ d) (trOSp c₂ G Δ inv ρ hG hΔ d)
end

/-- **C1ga, class O, path typing.** -/
def c1gOPa : C1gOPa := fun _ _ _ _ _ _ d G Δ inv => trOP d G Δ inv

/-- **C1ga, class O, subtyping.** -/
def c1gOSa : C1gOSa := fun _ _ _ _ _ _ c G Δ inv => trOS c G Δ inv

/-- A derivation of O⁺ at a path of the same context. -/
def trOSpId {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {i : Nat} {T₁ T₂ : GTy s}
    (c : OSpa Γ u Θ i T₁ T₂) (G : Ctx s) (Δ : SCl s) (inv : Inv Γ u Θ G Δ) {p : Path s}
    (d : STy G Δ (.path p) T₁.erase) : STy G Δ (.path p) T₂.erase :=
  retype (Ty.rename_id T₂.erase)
    (trOSp c G Δ inv Rename.id (ctxRen_id G) (clRen_id Δ)
      (retype (Ty.rename_id T₁.erase).symm d))

end CovAndProof

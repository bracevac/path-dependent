import CovOpenProof.Repl

/-!
# The inner path typing and subtyping, along a substitution (GDOT-74, new)

Proofs of three frozen contracts of `CovOpen/Contracts.lean`:

* `c1gIPo : C1gIPo`: an inner path typing, in the **unchanged** `STy`, at the substituted path
  and the substituted erased type;
* `c1gISo : C1gISo`: an inner subtyping, in the unchanged `SSub`, at the substituted erased
  types;
* `c1gISpo : C1gISpo`: the inner class `ISp`, as a transformation of a typing of a target path.

`trIP`, `trIS`, `trISp`: by mutual structural recursion on the marked derivation, under the
frozen invariant `InvΩ`.  Each copied rule has the target rule of the accepted `trOP`, `trOS`,
`trOSp` (`CovAndProof/Modes.lean`), at the substituted indices.

* A variable: `InvΩ.wit`.  A leaf: the claim at the substituted path, `InvΩ.anch`.
* `odecl`: `InvΩ.decl`, at the erased entry.  `oself`: the translation of its premise, because
  the opened self goes where its path goes (`InvΩ.eqn`).
* `oreplL`, `oreplR`: reflexivity, because the two sides have the same substituted erasure
  (`replStar_subst`, obligation (R)).
* The function rule of subtyping: under the parameter, by the frozen `b1`.
* `ISp.muStp`, `ISp.stpMu`: `ty_rec_elim` and `ty_rec_intro` at the path.
-/

namespace CovOpenProof

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open SrcSubst (weaken_subst)
open NestedRel (retype)
open CovProof (erase_lookup geq_erase erase_mu_weaken sretype)
open CovOpen

/-! ## Under a parameter, at a given target declaration -/

/-- `b1`, with the target declaration given up to an equation of erasures. -/
def b1' {s s' : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {Ω : Op s} {σ : PathSubst s s'}
    {G : Ctx s'} {Δ : SCl s'} (inv : InvΩ Γ u Θ Ω σ G Δ) (X : GTy s) (S : Ty s)
    (hX : X.erase = S) :
    InvΩ (Γ.cons X) u.lift Θ.lift Ω.lift σ.lift (G.cons (S.subst σ)) Δ.lift :=
  hX ▸ b1 inv X

/-- The recursive type of a weakened body, erased and substituted. -/
theorem erase_mu_weaken_subst {s s' : Sig} (T : GTy s) (σ : PathSubst s s') :
    (GTy.mu (T.weaken : GTy (s,x))).erase.subst σ = Ty.mu (T.erase.subst σ).weaken := by
  rw [erase_mu_weaken]
  show Ty.mu (T.erase.weaken.subst σ.lift) = _
  rw [weaken_subst]

/-! ## The translation -/

mutual
/-- **C1gIPo, by recursion on the marked derivation.** -/
def trIP {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {Ω : Op s} {p : Path s} {T : GTy s}
    {i : Nat} : IP Γ u Θ Ω p T i → {s' : Sig} → (σ : PathSubst s s') → (G : Ctx s') →
    (Δ : SCl s') → InvΩ Γ u Θ Ω σ G Δ → STy G Δ (.path (p.subst σ)) (T.erase.subst σ)
  | .var (x := x) hΩ hu h, _, _, _, _, inv =>
      retype (by rw [← h, erase_lookup]) (inv.wit x hΩ hu)
  | .leaf hΘ _, _, _, _, _, inv => .ty_claim (inv.anch _ _ _ _ hΘ)
  | .fldE d, _, σ, G, Δ, inv => .ty_new_elim (trIP d σ G Δ inv)
  | .fldI d, _, σ, G, Δ, inv => .ty_rcd_intro (trIP d σ G Δ inv)
  | .later d, _, σ, G, Δ, inv => trIP d σ G Δ inv
  | .muI (p := p) (T := T) d, _, σ, G, Δ, inv =>
      .ty_rec_intro (T := T.erase.subst σ.lift)
        (retype (by rw [GTy.erase_substPath, Ty.substPath_subst]) (trIP d σ G Δ inv))
  | .muE (p := p) (T := T) d, _, σ, G, Δ, inv =>
      retype (by rw [GTy.erase_substPath, Ty.substPath_subst])
        (.ty_rec_elim (T := T.erase.subst σ.lift) (trIP d σ G Δ inv))
  | .snglTrans d₁ d₂, _, σ, G, Δ, inv => .ty_sngl (trIP d₁ σ G Δ inv) (trIP d₂ σ G Δ inv)
  | .snglE d₁ d₂, _, σ, G, Δ, inv => .ty_path_elim (trIP d₁ σ G Δ inv) (trIP d₂ σ G Δ inv)
  | .isub c d, _, σ, G, Δ, inv => trISp c σ G Δ inv (trIP d σ G Δ inv)
  | .odecl (w := w) (q := q) (D := D) (S := S) hΩ hu h, _, _, _, _, inv =>
      inv.decl w q D.erase S.erase hΩ hu (by rw [← erase_lookup, h]; rfl)
  | .oself (w := w) (q := q) (T := T) hΩ _ d, _, σ, G, Δ, inv => by
      have h := trIP d σ G Δ inv
      rw [← inv.eqn w q hΩ] at h
      exact h
/-- **C1gISo, by recursion on the marked derivation.** -/
def trIS {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {Ω : Op s} {i : Nat} {T₁ T₂ : GTy s} :
    IS Γ u Θ Ω i T₁ T₂ → {s' : Sig} → (σ : PathSubst s s') → (G : Ctx s') → (Δ : SCl s') →
    InvΩ Γ u Θ Ω σ G Δ → SSub G Δ (T₁.erase.subst σ) (T₂.erase.subst σ)
  | .refl, _, _, _, _, _ => .subtyp_refl
  | .trans c₁ c₂, _, σ, G, Δ, inv => .subtyp_trans (trIS c₁ σ G Δ inv) (trIS c₂ σ G Δ inv)
  | .laterIdx c, _, σ, G, Δ, inv => trIS c σ G Δ inv
  | .idxLater c, _, σ, G, Δ, inv => trIS c σ G Δ inv
  | .addLater, _, _, _, _, _ => .subtyp_refl
  | .top, _, _, _, _, _ => .subtyp_top
  | .bot, _, _, _, _, _ => .subtyp_bot
  | .and1, _, _, _, _, _ => .subtyp_and11
  | .and2, _, _, _, _, _ => .subtyp_and12
  | .and c₁ c₂, _, σ, G, Δ, inv => .subtyp_and2 (trIS c₁ σ G Δ inv) (trIS c₂ σ G Δ inv)
  | .selStp d, _, σ, G, Δ, inv => .subtyp_sel1 (trIP d σ G Δ inv)
  | .stpSel d, _, σ, G, Δ, inv => .subtyp_sel2 (trIP d σ G Δ inv)
  | .all (i := i) (T₂ := T₂) c₁ c₂, _, σ, G, Δ, inv =>
      .subtyp_all (trIS c₁ σ G Δ inv)
        (trIS c₂ σ.lift (G.cons (T₂.erase.subst σ)) Δ.lift
          (b1' inv (GTy.laterN (i + 1) T₂) T₂.erase (GTy.erase_laterN _ _)))
  | .fld c, _, σ, G, Δ, inv => .subtyp_fld (trIS c σ G Δ inv)
  | .typ c₁ c₂, _, σ, G, Δ, inv => .subtyp_typ (trIS c₁ σ G Δ inv) (trIS c₂ σ G Δ inv)
  | .eq h, _, σ, _, _, _ =>
      sretype rfl (congrArg (fun X => Ty.subst X σ) (geq_erase h)) .subtyp_refl
  | .oreplL (w := w) (q := q) hΩ _ r, _, σ, _, _, inv =>
      sretype rfl (replStar_subst (p := .var w) (q := q) σ (inv.eqn w q hΩ) r) .subtyp_refl
  | .oreplR (w := w) (q := q) hΩ _ r, _, σ, _, _, inv =>
      sretype rfl (replStar_subst (p := q) (q := .var w) σ (inv.eqn w q hΩ).symm r)
        .subtyp_refl
/-- **C1gISpo, by recursion on the marked derivation**: a typing of a target path at the
substituted first type gives one at the substituted second type. -/
def trISp {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {Ω : Op s} {i : Nat} {T₁ T₂ : GTy s} :
    ISp Γ u Θ Ω i T₁ T₂ → {s' : Sig} → (σ : PathSubst s s') → (G : Ctx s') → (Δ : SCl s') →
    InvΩ Γ u Θ Ω σ G Δ → {p : Path s'} → STy G Δ (.path p) (T₁.erase.subst σ) →
    STy G Δ (.path p) (T₂.erase.subst σ)
  | .ofO c, _, σ, G, Δ, inv, _, d => .ty_sub d (trIS c σ G Δ inv)
  | .trans c₁ c₂, _, σ, G, Δ, inv, _, d => trISp c₂ σ G Δ inv (trISp c₁ σ G Δ inv d)
  | .muStp (T := T), _, σ, _, _, _, p, d =>
      retype (Ty.weaken_substPath (T.erase.subst σ) p)
        (.ty_rec_elim (T := (T.erase.subst σ).weaken) (retype (erase_mu_weaken_subst T σ) d))
  | .stpMu (T := T), _, σ, _, _, _, p, d =>
      retype (erase_mu_weaken_subst T σ).symm
        (.ty_rec_intro (T := (T.erase.subst σ).weaken)
          (retype (Ty.weaken_substPath (T.erase.subst σ) p).symm d))
  | .and c₁ c₂, _, σ, G, Δ, inv, _, d =>
      .ty_and_intro (trISp c₁ σ G Δ inv d) (trISp c₂ σ G Δ inv d)
end

/-! ## The three frozen contracts -/

/-- **C1gIPo.** -/
def c1gIPo : C1gIPo := fun _ _ _ _ _ _ _ d σ G Δ inv => trIP d σ G Δ inv

/-- **C1gISo.** -/
def c1gISo : C1gISo := fun _ _ _ _ _ _ _ c σ G Δ inv => trIS c σ G Δ inv

/-- **C1gISpo.** -/
def c1gISpo : C1gISpo := fun _ _ _ _ _ _ _ c σ G Δ inv _ d => trISp c σ G Δ inv d

end CovOpenProof

import CovOpenProof.InnerModes

/-!
# The inner terms, along a substitution (GDOT-74, new)

`c1gIFo : C1gIFo`: the image of an inner term derivation, with the path substitution applied,
is typed in the frozen fragment at the substituted erased type.

`trIF`: by structural recursion on the marked derivation, under the frozen invariant `InvΩ`.
The cases are those of the accepted `trF1` (`CovAndProof/Terms.lean`) for the eight rules of
the inner family, with the rules of the fragment:

* a path: `trIP`, and the accepted inclusion of a path typing into the fragment;
* an application and a projection: `appPathTyF`, `appTmTyF`, `projTmTyF`, and the commutation of
  the image with the substitution (`App_subst`, `Proj_subst`);
* a function and a `let`: under the binder, by the frozen `b2` (stripping) and `b1` (a
  parameter);
* a subsumption: `trIS`, and the accepted inclusion of a subtyping into the fragment.
-/

namespace CovOpenProof

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open SrcSubst (weaken_subst)
open OpenedRec (FTy FSub FDef FDefs inclPath inclSub')
open OpenedSubst (fretype)
open CovOpen

/-- A fragment derivation at an equal term. -/
def fcastTm {s : Sig} {G : Ctx s} {Δ : SCl s} {t t' : Tm s} {T : Ty s} (e : t = t')
    (h : FTy G Δ t T) : FTy G Δ t' T := e ▸ h

/-- The erasure of a weakened type, under a lifted substitution. -/
theorem erase_weaken_subst {s s' : Sig} (T : GTy s) (σ : PathSubst s s') :
    (T.weaken : GTy (s,x)).erase.subst σ.lift = (T.erase.subst σ).weaken := by
  rw [GTy.erase_weaken, weaken_subst]

/-- **C1gIFo, by recursion on the marked derivation.** -/
def trIF {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {Ω : Op s} {e : GTm s} {T : GTy s} :
    (D : IF Γ u Θ Ω e T) → {s' : Sig} → (σ : PathSubst s s') → (G : Ctx s') → (Δ : SCl s') →
    InvΩ Γ u Θ Ω σ G Δ → FTy G Δ (D.img.subst σ) (T.erase.subst σ)
  | .path d, _, σ, G, Δ, inv => inclPath (trIP d σ G Δ inv)
  | .appP (T₂ := T₂) (p₂ := p₂) d₁ d₂, _, σ, G, Δ, inv =>
      fretype (by rw [GTy.erase_substPath, Ty.substPath_subst])
        (fcastTm (App_subst σ d₁.img (.path p₂)).symm
          (appPathTyF (T := T₂.erase.subst σ.lift) (trIF d₁ σ G Δ inv) (trIP d₂ σ G Δ inv)))
  | .app (T₁ := T₁) (T₂ := T₂) d₁ d₂, _, σ, G, Δ, inv =>
      fcastTm (App_subst σ d₁.img d₂.img).symm
        (appTmTyF (S := T₁.erase.subst σ) (R := T₂.erase.subst σ)
          (fretype (congrArg (Ty.all (T₁.erase.subst σ)) (erase_weaken_subst T₂ σ))
            (trIF d₁ σ G Δ inv))
          (trIF d₂ σ G Δ inv))
  | .proj (l := l) d, _, σ, G, Δ, inv =>
      fcastTm (Proj_subst σ l d.img).symm (projTmTyF (trIF d σ G Δ inv))
  | .lam (T₁ := T₁) hs d, _, σ, G, Δ, inv =>
      .ty_all_intro (trIF d σ.lift (G.cons (T₁.erase.subst σ)) Δ.lift (b1 (b2 hs inv) T₁))
  | .sub c d, _, σ, G, Δ, inv => .ty_sub (trIF d σ G Δ inv) (inclSub' (trIS c σ G Δ inv))
  | .skip d, _, σ, G, Δ, inv => trIF d σ G Δ inv
  | .lett (T₁ := T₁) (T₂ := T₂) hs db d₂, _, σ, G, Δ, inv =>
      .ty_let (trIF d₂ σ G Δ inv)
        (fretype (erase_weaken_subst T₂ σ)
          (trIF db σ.lift (G.cons (T₁.erase.subst σ)) Δ.lift (b1 (b2 hs inv) T₁)))

/-- **C1gIFo.** -/
def c1gIFo : C1gIFo := fun _ _ _ _ _ _ D σ G Δ inv => trIF D σ G Δ inv

end CovOpenProof

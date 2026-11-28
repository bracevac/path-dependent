import CovOpenProof.Terms

/-!
# The image is the given program (GDOT-74)

The frozen contracts `C2o` and `C2Ro` of `CovOpen/Contracts.lean`: the image of a marked
derivation is related by the frozen translation relation `Tr` to its source with `skip`
deleted, and the frozen readback of the image is the observable source, up to the frozen `Eqv`.

* `c2IF`, `c2IM` (new): the terms and the members **inside an opened object**.  Their images
  (`IF.img`, `IMems.defs`) follow the source constructor by constructor, as the outer ones do.
* `c2Tm`, `c2M`: ported from the accepted `CovAndProof/Image.lean`, for `F1o` and `Memso`, with
  **one case added**, for `opened`: the image of an opened member is a stored literal with the
  inner definitions, which is the clause `TrD.ob` of the frozen relation.
* `c2o`, `c2Ro`: the contracts.  The recovery is the accepted `r2Tm` at `c2Tm`.
-/

namespace CovOpenProof

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovProof
open CovAnd
open CovOpen

/-! ## Inside an opened object -/

theorem c2IF {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {Ω : Op s} {e : GTm s}
    {T : GTy s} : (D : IF Γ u Θ Ω e T) → Tr e.eraseSkip D.img
  | .path (p := p) _ => by
      show Tr (path2tm p).eraseSkip (.path p)
      rw [eraseSkip_path2tm]
      exact .path
  | .appP (e₁ := e₁) (p₂ := p₂) d₁ _ => by
      show Tr (.app e₁.eraseSkip (path2tm p₂).eraseSkip) (App d₁.img (.path p₂))
      rw [eraseSkip_path2tm]
      exact .app (c2IF d₁) .path
  | .app d₁ d₂ => .app (c2IF d₁) (c2IF d₂)
  | .proj d => .proj (c2IF d)
  | .lam _ d => .lam (c2IF d)
  | .sub _ d => c2IF d
  | .skip d => c2IF d
  | .lett _ db d₂ => .lett (c2IF d₂) (c2IF db)

theorem c2IM {t : Sig} {Γ : GCtx t} {ud ub : Av t} {Θ : GCl t} {Ω : Op t} {ds : GDms t}
    {T : GTy t} : (m : IMems Γ ud ub Θ Ω ds T) → TrDs ds.eraseSkip m.defs
  | .nil => .nil
  | .plain _ _ m _ => .cons .tysyn (c2IM m)
  | .fn _ db _ m _ => .cons (.fn (c2IF db)) (c2IM m)
  | .pathm _ _ m _ => .cons .pt (c2IM m)
  | .opened m' _ m _ => .cons (.ob (c2IM m')) (c2IM m)

/-! ## Terms and objects -/

mutual
theorem c2Tm {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    (D : F1o Γ u Θ e T) → Tr e.eraseSkip D.img
  | .path (p := p) _ => by
      show Tr (path2tm p).eraseSkip (.path p)
      rw [eraseSkip_path2tm]
      exact .path
  | .appP (e₁ := e₁) (p₂ := p₂) d₁ _ => by
      show Tr (.app e₁.eraseSkip (path2tm p₂).eraseSkip) (App d₁.img (.path p₂))
      rw [eraseSkip_path2tm]
      exact .app (c2Tm d₁) .path
  | .app d₁ d₂ => .app (c2Tm d₁) (c2Tm d₂)
  | .proj d => .proj (c2Tm d)
  | .lam _ d => .lam (c2Tm d)
  | .sub _ d => c2Tm d
  | .skip d => c2Tm d
  | .obj m _ => .obj (c2M m)
  | .lett _ db d₂ => .lett (c2Tm d₂) (c2Tm db)
  | .letobj m _ db => .lett (.obj (c2M m)) (c2Tm db)
theorem c2M {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memso n Γ ud ub ΘO ΘJ ds T I ks) → TrDs ds.eraseSkip m.defs
  | .nil => .nil
  | .sealed _ _ m _ => .cons .tysyn (c2M m)
  | .plain _ _ m _ => .cons .tysyn (c2M m)
  | .fn _ db _ m _ => .cons (.fn (c2Tm db)) (c2M m)
  | .stored m' _ m _ => .cons (.ob (c2M m')) (c2M m)
  | .pathm _ _ m _ => .cons .pt (c2M m)
  | .opened m' _ m _ => .cons (.ob (c2IM m')) (c2M m)
end

/-! ## The contracts -/

/-- **C2o.** -/
theorem c2o : C2o := fun _ _ _ _ _ D => c2Tm D

/-- **C2Ro.** -/
theorem c2Ro : C2Ro := fun _ _ _ _ _ D => r2Tm (c2Tm D)

end CovOpenProof

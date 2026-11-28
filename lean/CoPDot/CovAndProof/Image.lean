import CovAndProof.Terms

/-!
# Ported from `CovProof/Image.lean` (GDOT-71, new)

Generated.  The declarations of the accepted module `CovProof/Image.lean` that mention a marked family the
extension replaces, or a declaration ported before, with the names of the families replaced
(`OP`, `OS`, `OSp`, `F1`, `F1top`, `Mems` by `OPa`, `OSa`, `OSpa`, `F1a`, `F1atop`, `Memsa`) and
the names of the contracts and of their inhabitants given the suffix `a`.  The statements and
the proofs are otherwise the accepted text.  The other declarations of that module are used as
they are, from the namespace `CovProof`.

Ported: `c2Tm`, `c2M`, `c2a`, `c2Ra`.
-/



namespace CovAndProof

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovProof
open CovAnd

mutual
theorem c2Tm {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    (D : F1a Γ u Θ e T) → Tr e.eraseSkip D.img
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
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) → TrDs ds.eraseSkip m.defs
  | .nil => .nil
  | .sealed _ _ m _ => .cons .tysyn (c2M m)
  | .plain _ _ m _ => .cons .tysyn (c2M m)
  | .fn _ db _ m _ => .cons (.fn (c2Tm db)) (c2M m)
  | .stored m' _ m _ => .cons (.ob (c2M m')) (c2M m)
  | .pathm _ _ m _ => .cons .pt (c2M m)
end

/-- **C2a.** -/
theorem c2a : C2a := fun _ _ _ _ _ D => c2Tm D

/-- **C2Ra.** -/
theorem c2Ra : C2Ra := fun _ _ _ _ _ D => r2Tm (c2Tm D)

end CovAndProof

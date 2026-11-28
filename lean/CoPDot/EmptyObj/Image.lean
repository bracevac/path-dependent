import EmptyObj.Terms

/-!
# Port of `CovOpenProof/Image.lean` to the candidate judgments (GDOT-78)

**Generated.**  From `namespace EmptyP` to the end, this file is the text of the accepted module
`CovOpenProof/Image.lean` of GDOT-74 (sha256
de323d6424efda8bb3866d4e37365ea6307bd29707abf46732af109510dbb316; the same bytes in the package
`tower/`), from its `namespace` line, with these names replaced everywhere: `STyo`, `SDefo`,
`SDefso`, `SSubo` by `STye`, `SDefe`, `SDefse`, `SSube`; `F1o`, `Memso`, `F1otop` by `F1e`, `Memse`,
`F1etop`; `sincl…` by `esincl…`; the contract names by those of `EmptyObj/Contracts.lean`; `oelab…`
by `eelab…`.  The namespace is `EmptyP`, and `CovOpenProof` is opened for the accepted declarations
that are not ported: the inner contracts and their helpers.  A declaration of this file hides the
accepted one of the same short name.

**Added to the accepted text:** one case in `c2Tm`, for `objEmpty`: the clause `Tr.obj` at the empty
list.

Copied comments speak of GDOT-74 and of "the frozen contracts"; here the contracts are those of the
candidate.
-/

namespace EmptyP

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovProof
open CovAnd
open CovOpen
open CovOpenProof
open EmptyQ
open EmptyC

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
    (D : F1e Γ u Θ e T) → Tr e.eraseSkip D.img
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
  | .objEmpty _ => .obj (T := .top) .nil
  | .lett _ db d₂ => .lett (c2Tm d₂) (c2Tm db)
  | .letobj m _ db => .lett (.obj (c2M m)) (c2Tm db)
theorem c2M {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memse n Γ ud ub ΘO ΘJ ds T I ks) → TrDs ds.eraseSkip m.defs
  | .nil => .nil
  | .sealed _ _ m _ => .cons .tysyn (c2M m)
  | .plain _ _ m _ => .cons .tysyn (c2M m)
  | .fn _ db _ m _ => .cons (.fn (c2Tm db)) (c2M m)
  | .stored m' _ m _ => .cons (.ob (c2M m')) (c2M m)
  | .pathm _ _ m _ => .cons .pt (c2M m)
  | .opened m' _ m _ => .cons (.ob (c2IM m')) (c2M m)
end

/-! ## The contracts -/

/-- **C2e.** -/
theorem c2e : C2e := fun _ _ _ _ _ D => c2Tm D

/-- **C2Re.** -/
theorem c2Re : C2Re := fun _ _ _ _ _ D => r2Tm (c2Tm D)

end EmptyP

import CovOpen.Marked

/-!
# The image of a derivation with opened objects (GDOT-73, new)

Definitions only.  **The image is a function of the marked derivation alone**: it reads no
derivation of a path-typing or subtyping class, no target derivation and no certificate.

* The inner family: `IF.img`, the clauses of the accepted `F1a.img` for its eight rules;
  `IMems.decs`, `IMems.prec`, `IMems.defs`, the clauses of the accepted `Memsa` functions for
  `nil`, `plain`, `fn`, `pathm`, and for a nested `opened` member the clause that the accepted
  functions have for a stored member.
* The outer family: `F1o.img`, `Memso.decs`, `Memso.prec`, `Memso.defs`, `Memso.lit`,
  `Memso.tree`, `Memso.itree`.  The text is that of `CovAnd/Image.lean` (lines 24-83) with the
  two names replaced, and one clause added to `Memso.decs` and one to `Memso.defs`, for
  `opened`: **the clause of `stored`**, with the inner functions at the child.

An opened member and a stored member with the same definitions have the same image.  The rule
`opened` adds no node to the sealing: `Memso.tree` and `Memso.itree` read the indices `I` and
`ks`, which the rule does not change.

The accepted `App`, `Proj`, `andL`, `toDefs` are used as they are.
-/

namespace CovOpen

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovAnd

/-! ## The inside of an opened object -/

/-- **The image of an inner term.** -/
def IF.img {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {Ω : Op s} {e : GTm s} {T : GTy s} :
    IF Γ u Θ Ω e T → Tm s
  | .path (p := p) _ => .path p
  | .appP (p₂ := p₂) d₁ _ => App d₁.img (.path p₂)
  | .app d₁ d₂ => App d₁.img d₂.img
  | .proj (l := l) d => Proj d.img l
  | .lam (T₁ := T₁) _ d => .val (.lam T₁.erase d.img)
  | .sub _ d => d.img
  | .skip d => d.img
  | .lett _ db d₂ => .lett d₂.img db.img

/-- **The precise declarations** of the members of an opened object, in the order of its list. -/
def IMems.decs {t : Sig} {Γ : GCtx t} {ud ub : Av t} {Θ : GCl t} {Ω : Op t} {ds : GDms t}
    {T : GTy t} : IMems Γ ud ub Θ Ω ds T → List (Dec t)
  | .nil => []
  | .plain (A := A) (V := V) _ _ m _ => .typ A V.erase V.erase :: m.decs
  | .fn (a := a) (T₁ := T₁) (T₂ := T₂) _ _ _ m _ => .trm a (.all T₁.erase T₂.erase) :: m.decs
  | .pathm (a := a) (p := p) _ _ m _ => .trm a (.sngl p) :: m.decs
  | .opened (b := b) m' _ m _ => .trm b (.mu (andL m'.decs)) :: m.decs

/-- **The precise body** of an opened object. -/
def IMems.prec {t : Sig} {Γ : GCtx t} {ud ub : Av t} {Θ : GCl t} {Ω : Op t} {ds : GDms t}
    {T : GTy t} (m : IMems Γ ud ub Θ Ω ds T) : Ty t := andL m.decs

/-- **The definitions** of an opened object, in the order of its list. -/
def IMems.defs {t : Sig} {Γ : GCtx t} {ud ub : Av t} {Θ : GCl t} {Ω : Op t} {ds : GDms t}
    {T : GTy t} : IMems Γ ud ub Θ Ω ds T → List (Def t)
  | .nil => []
  | .plain (A := A) (V := V) _ _ m _ => .typ A V.erase :: m.defs
  | .fn (a := a) (T₁ := T₁) _ db _ m _ => .trm a (.defv (.lam T₁.erase db.img)) :: m.defs
  | .pathm (a := a) (p := p) _ _ m _ => .trm a (.defp p) :: m.defs
  | .opened (b := b) m' _ m _ => .trm b (.defv (.new m'.prec (toDefs m'.defs))) :: m.defs

/-! ## Terms and objects -/

/-- **The precise declarations** of the members of an object, in the order of its list. -/
def Memso.decs {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    Memso n Γ ud ub ΘO ΘJ ds T I ks → List (Dec t)
  | .nil => []
  | .sealed (A := A) (V := V) _ _ m _ => .typ A V.erase V.erase :: m.decs
  | .plain (A := A) (V := V) _ _ m _ => .typ A V.erase V.erase :: m.decs
  | .fn (a := a) (T₁ := T₁) (T₂ := T₂) _ _ _ m _ => .trm a (.all T₁.erase T₂.erase) :: m.decs
  | .stored (b := b) m' _ m _ => .trm b (.mu (andL m'.decs)) :: m.decs
  | .opened (b := b) m' _ m _ => .trm b (.mu (andL m'.decs)) :: m.decs
  | .pathm (a := a) (p := p) _ _ m _ => .trm a (.sngl p) :: m.decs

/-- **The precise body** `T_p` of an object. -/
def Memso.prec {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} (m : Memso n Γ ud ub ΘO ΘJ ds T I ks) :
    Ty t := andL m.decs

/-! ## The image -/

mutual
/-- **The image `⟦D⟧`** of a marked derivation: a term of the pinned syntax. -/
def F1o.img {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    F1o Γ u Θ e T → Tm s
  | .path (p := p) _ => .path p
  | .appP (p₂ := p₂) d₁ _ => App d₁.img (.path p₂)
  | .app d₁ d₂ => App d₁.img d₂.img
  | .proj (l := l) d => Proj d.img l
  | .lam (T₁ := T₁) _ d => .val (.lam T₁.erase d.img)
  | .sub _ d => d.img
  | .skip d => d.img
  | .obj m _ => .val (.new m.prec (toDefs m.defs))
  | .lett _ db d₂ => .lett d₂.img db.img
  | .letobj m _ db => .lett (.val (.new m.prec (toDefs m.defs))) db.img
/-- **The definitions `ds°`** of an object, in the order of its list. -/
def Memso.defs {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    Memso n Γ ud ub ΘO ΘJ ds T I ks → List (Def t)
  | .nil => []
  | .sealed (A := A) (V := V) _ _ m _ => .typ A V.erase :: m.defs
  | .plain (A := A) (V := V) _ _ m _ => .typ A V.erase :: m.defs
  | .fn (a := a) (T₁ := T₁) _ db _ m _ => .trm a (.defv (.lam T₁.erase db.img)) :: m.defs
  | .stored (b := b) m' _ m _ => .trm b (.defv (.new m'.prec (toDefs m'.defs))) :: m.defs
  | .opened (b := b) m' _ m _ => .trm b (.defv (.new m'.prec (toDefs m'.defs))) :: m.defs
  | .pathm (a := a) (p := p) _ _ m _ => .trm a (.defp p) :: m.defs
end

/-- The literal that is the image of an object. -/
def Memso.lit {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {ΘO ΘJ : GCl (s,x)}
    {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)}
    (m : Memso n Γ ud ub ΘO ΘJ ds T I ks) : Val s := .new m.prec (toDefs m.defs)

/-! ## Trees -/

/-- The sealing of an object: the tree of the generated indices of its definition list. -/
def Memso.tree {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {ΘO ΘJ : GCl (s,x)}
    {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)}
    (_ : Memso n Γ ud ub ΘO ΘJ ds T I ks) : GTree s := .node I ks

/-- **The interface tree `M`** of the target for an object: the erasure of its sealing. -/
def Memso.itree {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {ΘO ΘJ : GCl (s,x)}
    {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)}
    (m : Memso n Γ ud ub ΘO ΘJ ds T I ks) : STree s := m.tree.erase

end CovOpen

import Coverage.Image
import CovAnd.Marked

/-!
# The image of a derivation of the extended fragment (GDOT-70, new)

Definitions only.  `F1a.img`, `Memsa.decs`, `Memsa.prec`, `Memsa.defs`, `Memsa.lit`,
`Memsa.tree`, `Memsa.itree`: **the same computation as the frozen image** of
`Coverage/Image.lean`, constructor by constructor, on the derivations of the new families.  The
text is that of `Coverage/Image.lean` (lines 60-119) with the names of the families replaced.
The image does not read a derivation of class O, O⁺, N or J: the added rule `OSpa.and` has no
case in it.  The frozen `App`, `Proj`, `andL`, `toDefs`, `AnchLe`, `Inv` and `InvN` are used
as they are; they do not mention a marked family.
-/

namespace CovAnd

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage

/-- **The precise declarations** of the members of an object, in the order of its list. -/
def Memsa.decs {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    Memsa n Γ ud ub ΘO ΘJ ds T I ks → List (Dec t)
  | .nil => []
  | .sealed (A := A) (V := V) _ _ m _ => .typ A V.erase V.erase :: m.decs
  | .plain (A := A) (V := V) _ _ m _ => .typ A V.erase V.erase :: m.decs
  | .fn (a := a) (T₁ := T₁) (T₂ := T₂) _ _ _ m _ => .trm a (.all T₁.erase T₂.erase) :: m.decs
  | .stored (b := b) m' _ m _ => .trm b (.mu (andL m'.decs)) :: m.decs
  | .pathm (a := a) (p := p) _ _ m _ => .trm a (.sngl p) :: m.decs

/-- **The precise body** `T_p` of an object. -/
def Memsa.prec {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) :
    Ty t := andL m.decs

/-! ## The image -/

mutual
/-- **The image `⟦D⟧`** of a marked derivation: a term of the pinned syntax. -/
def F1a.img {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    F1a Γ u Θ e T → Tm s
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
def Memsa.defs {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    Memsa n Γ ud ub ΘO ΘJ ds T I ks → List (Def t)
  | .nil => []
  | .sealed (A := A) (V := V) _ _ m _ => .typ A V.erase :: m.defs
  | .plain (A := A) (V := V) _ _ m _ => .typ A V.erase :: m.defs
  | .fn (a := a) (T₁ := T₁) _ db _ m _ => .trm a (.defv (.lam T₁.erase db.img)) :: m.defs
  | .stored (b := b) m' _ m _ => .trm b (.defv (.new m'.prec (toDefs m'.defs))) :: m.defs
  | .pathm (a := a) (p := p) _ _ m _ => .trm a (.defp p) :: m.defs
end

/-- The literal that is the image of an object. -/
def Memsa.lit {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {ΘO ΘJ : GCl (s,x)}
    {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)}
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) : Val s := .new m.prec (toDefs m.defs)

/-! ## Trees -/

/-- The sealing of an object: the tree of the generated indices of its definition list. -/
def Memsa.tree {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {ΘO ΘJ : GCl (s,x)}
    {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)}
    (_ : Memsa n Γ ud ub ΘO ΘJ ds T I ks) : GTree s := .node I ks

/-- **The interface tree `M`** of the target for an object: the erasure of its sealing. -/
def Memsa.itree {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {ΘO ΘJ : GCl (s,x)}
    {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)}
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) : STree s := m.tree.erase

end CovAnd

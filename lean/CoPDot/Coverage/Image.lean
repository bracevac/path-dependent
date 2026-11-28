import Coverage.Marked

/-!
# The image of a marked derivation, and the context relations (GDOT-67, new)

Definitions only.  `coverage-contract.md` 3.1 and 3.2.  Every function here is total and is
defined by structural recursion on its argument.  **None takes a target context, a claim
environment, a target typing derivation, a tree derivation or any certificate as an argument**:
the image of a derivation is a term of the pinned syntax computed from the marked derivation
alone.

* `App`, `Proj`: the application and projection of the pinned syntax for images of terms,
  with a `let` for each part that is not a path (contract 3.3).
* `andL`: the left-nested intersection of a list of declarations; `toDefs`: a list of
  definitions as pinned `Defs`, the first oldest.
* `Mems.decs`: **the precise declarations** of the members of an object: `{A : V°..V°}` for
  a type member, `{a : ∀(x : T₁°) T₂°}` for a function at the erased type of its
  `iT_All_I_Strong` (the choice of U5), `{a : μ(w. T'_p)}` for a stored object, `{a : p.type}`
  for a path.  `Mems.prec`: the precise body `T_p`.
* `F1.img`, `Mems.defs`: **the image** `⟦D⟧`, and the definitions `ds°`.
* `Mems.tree`: the sealing of the object as the tree of its generated indices; `Mems.itree`: the
  interface tree `M` of the target, its erasure.
* `AnchLe`: anchors against claims, `Σ ≤ Δ`.  `Inv`, `InvN`: the two context relations.  They
  are structures in `Type`: a family of typing derivations and a proposition.
-/

namespace Coverage

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit

/-! ## Applications and projections of images -/

/-- The application of two images: of paths when both are paths, otherwise with a `let` for
each one that is not. -/
def App : Tm s → Tm s → Tm s
  | .path p, .path q => .app p q
  | .path p, t₂ => .lett t₂ (.app p.weaken (.var .here))
  | t₁, .path q => .lett t₁ (.app (.var .here) q.weaken)
  | t₁, t₂ => .lett t₁ (.lett t₂.weaken (.app (.var (.there .here)) (.var .here)))

/-- The projection of an image: inside the path when it is a path, otherwise with a `let`. -/
def Proj : Tm s → Label → Tm s
  | .path p, a => .path (p.sel a)
  | t, a => .lett t (.path ((Path.var .here).sel a))

/-! ## Precise bodies and definition lists -/

/-- The left-nested intersection of a non-empty list of declarations.  (`⊤` at the empty list,
which no object has.) -/
def andL : List (Dec t) → Ty t
  | [] => .top
  | D :: Ds => Ds.foldl (fun T D => .and T (.rcd D)) (.rcd D)

/-- A list of definitions as pinned `Defs`, the first definition oldest. -/
def toDefs (L : List (Def t)) : Defs t := L.foldl (fun ds d => .cons ds d) .nil

/-- **The precise declarations** of the members of an object, in the order of its list. -/
def Mems.decs {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    Mems n Γ ud ub ΘO ΘJ ds T I ks → List (Dec t)
  | .nil => []
  | .sealed (A := A) (V := V) _ _ m _ => .typ A V.erase V.erase :: m.decs
  | .plain (A := A) (V := V) _ _ m _ => .typ A V.erase V.erase :: m.decs
  | .fn (a := a) (T₁ := T₁) (T₂ := T₂) _ _ _ m _ => .trm a (.all T₁.erase T₂.erase) :: m.decs
  | .stored (b := b) m' _ m _ => .trm b (.mu (andL m'.decs)) :: m.decs
  | .pathm (a := a) (p := p) _ _ m _ => .trm a (.sngl p) :: m.decs

/-- **The precise body** `T_p` of an object. -/
def Mems.prec {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) :
    Ty t := andL m.decs

/-! ## The image -/

mutual
/-- **The image `⟦D⟧`** of a marked derivation: a term of the pinned syntax. -/
def F1.img {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    F1 Γ u Θ e T → Tm s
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
def Mems.defs {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    Mems n Γ ud ub ΘO ΘJ ds T I ks → List (Def t)
  | .nil => []
  | .sealed (A := A) (V := V) _ _ m _ => .typ A V.erase :: m.defs
  | .plain (A := A) (V := V) _ _ m _ => .typ A V.erase :: m.defs
  | .fn (a := a) (T₁ := T₁) _ db _ m _ => .trm a (.defv (.lam T₁.erase db.img)) :: m.defs
  | .stored (b := b) m' _ m _ => .trm b (.defv (.new m'.prec (toDefs m'.defs))) :: m.defs
  | .pathm (a := a) (p := p) _ _ m _ => .trm a (.defp p) :: m.defs
end

/-- The literal that is the image of an object. -/
def Mems.lit {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {ΘO ΘJ : GCl (s,x)}
    {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)}
    (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) : Val s := .new m.prec (toDefs m.defs)

/-! ## Trees -/

/-- The sealing of an object: the tree of the generated indices of its definition list. -/
def Mems.tree {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {ΘO ΘJ : GCl (s,x)}
    {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)}
    (_ : Mems n Γ ud ub ΘO ΘJ ds T I ks) : GTree s := .node I ks

/-- **The interface tree `M`** of the target for an object: the erasure of its sealing. -/
def Mems.itree {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {ΘO ΘJ : GCl (s,x)}
    {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)}
    (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) : STree s := m.tree.erase

/-! ## The relations between the two contexts -/

/-- **Anchors against claims**, `Σ ≤ Δ`: every anchor is a claim, after erasure. -/
def AnchLe {s : Sig} (Θ : GCl s) (Δ : SCl s) : Prop :=
  ∀ (p : Path s) (A : Label) (L U : GTy s), Θ p A = some (L, U) →
    Δ p A = some (L.erase, U.erase)

/-- **`Inv`, for ordinary positions.**  (I1): a typing of every readable variable at the
erased declaration of the gDOT context, in the target context and claims.  (I2): the anchors
are claims. -/
structure Inv {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (G : Ctx s) (Δ : SCl s) :
    Type where
  wit : (x : BVar s .var) → u x = false → STy G Δ (.path (.var x)) (Γ.erase.lookup x)
  anch : AnchLe Θ Δ

/-- **`InvN`, for avoiding positions.**  (N1): an avoiding typing, at the same set `a`, of
every variable that is readable **and not avoided**.  (N2): the anchors are claims.  Nothing is
asked for an unreadable or an avoided variable. -/
structure InvN {s : Sig} (Γ : GCtx s) (u a : Av s) (Θ : GCl s) (G : Ctx s) (Δ : SCl s) :
    Type where
  wit : (x : BVar s .var) → u x = false → a x = false →
    NPath G Δ a (.var x) (Γ.erase.lookup x)
  anch : AnchLe Θ Δ

end Coverage

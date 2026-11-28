import Coercions.PDot.Source.Typing

/-!
# Source typing with member claims at paths and interface trees (GDOT-8 to GDOT-10; GDOT-17, 18, 21)

A source typing discipline over the pinned pDOT syntax.  Terms, types, definitions and reduction
are the pinned ones.  Nothing in this module mentions coercions, evidence, annotated terms, seal
metadata, seal tables, admissibility or the machine: the judgments are defined by their own
rules, over source syntax and source derivations only.  Its one import is the pinned source
typing.  The annotation theorem is in `SealSource/Elab.lean`.

*Changed for GDOT-21.*  The rule of GDOT-18 for a literal with an interface tree in any term
position gave the literal its precise recursive type.  It is replaced by `ty_new_pub`: **the
literal has every type `V` that the variable of its allocation has**, where that variable is at
the precise type `μ(z. T)` and has the claims of the tree.  The third premise is an ordinary
derivation of this judgment for the path of that variable; it names no evidence, no coercion and
no table.  `ty_new_tree`, the rule of GDOT-18, is the derived rule `STy.ty_new_tree` after the
mutual block: the case where the third premise is the variable rule.  Nothing else of this file
is changed; the judgment of GDOT-18 is preserved as `SealSourceValues` and mapped into this one
in `SealSource/IncludeValues.lean`.

*Changed for GDOT-18.*  One rule is added to `STy`, `ty_new_tree`: **a literal with an interface
tree in any term position**, at its precise recursive type.  Its definitions are typed with the
claims of the tree and the tree is checked exactly as at `ty_let_tree`; nothing outside the
literal gets a claim.  Every other declaration of this file is the accepted text of GDOT-17.

*Changed for GDOT-17.*  The accepted rules had claims at variables and, at a `let` of a literal,
a list of declarations for the root.  Here:

* `SCl s`, a **claim environment keyed by a path**: for an anchor path and a type-member label,
  at most one pair of bounds.  `SCl.cons Δ N` is `Δ` under a new variable, with the entries `N`
  at the paths rooted at it; `SCl.lift` has none.  `unweaken` is the source-side inverse of
  weakening, where there is one, and `level` the source-side level of a variable.
* `SDecl`, an interface declaration `A : L..U as V`.  `STree`, **an interface tree**: the
  declarations of a literal, under its self, and for some of its field labels the tree of the
  literal stored there, under that self too.  A tree is a parameter of a derivation, not syntax.
  `STree.root I` and `STree.empty` are the root-only and the empty tree.
* `STree.flat`: the declarations of the whole tree in the scope of the root self, each with the
  fields that lead to its literal; a declaration of a nested literal is instantiated at the path
  of that literal, by the source path substitution.  `claims L`: the claim entries of a
  flattened list, at the full path `z.b₁.….b_k` and the label; the first declaration at a key.
  `STree.subst`: a tree under a path substitution of its outer scope.
* `JPath n`, `JSub n`: **justification mode with one allocation root**.  `n` is the level of the
  root self of the tree and is the same at every node.  A variable is read only if it is that
  root (`root`); a claim is fetched only at a path rooted below `n` (`claim`); an upper bound is
  projected only at a path rooted below `n` (`sel1`); the lower bound of a claimed member is
  injected at its anchor, at any path, without fetching (`inj`); there is no rule for function
  or recursive types.  A root that merely differs from the newest self is not enough: an
  enclosing self and a sibling under the same root have a level that is not below `n`.
* `TreeTy n G Δ T ds M`, `KidsTy`: the tree fits the definitions.  At every node: each
  declaration names a type member the literal defines, with that definition; the keys of the
  flattened node, fields and label, have no duplicate; the two bounds of each declaration are
  derived in justification mode, in the environment extended by **the claims of that node's own
  subtree** at its self; each child is at a field whose definition is a literal, and fits it.
* `STy`, `SDef`, `SDefs`, `SSub`: the four pDOT judgments with a claim environment.  Every pDOT
  rule is a rule.  `ty_claim` uses a claim, at a path.  `ty_let_tree` introduces the claims of a
  tree at a `let` whose initializer is syntactically a literal.  `ty_new_pub` (GDOT-21) types a
  literal with a tree where it stands, at any type its allocation variable has, and gives its
  context no claim.  The ordinary `let`, the
  function binder, the fresh self of `ty_new_intro` and of `ty_def_new_fresh`, and the binder of
  a recursive type give their variable **no claim**.
* `Av`, `NPath`, `NSub`, `SSub.subtyp_mu` (GDOT-10): avoiding mode and subtyping between
  recursive types, with claims at paths.
* `embed` and its companions: every pDOT derivation is a derivation of this judgment.
-/

namespace SealSource

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl)

/-! ## Claim environments -/

/-- A claim environment: bounds of sealed type members, by anchor path and label. -/
def SCl (s : Sig) : Type := Path s → Label → Option (Ty s × Ty s)

/-- No claim. -/
def SCl.empty : SCl s := fun _ _ => none

/-- The path of the outer scope whose weakening is `l`; none when `l` is rooted at the new
variable. -/
def unweaken : Path (s,x) → Option (Path s)
  | .var .here => none
  | .var (.there y) => some (.var y)
  | .sel p a => (unweaken p).map (·.sel a)

/-- Under a new variable, with the entries `N` at the paths rooted at it.  The older entries are
kept, weakened, at the weakened paths. -/
def SCl.cons (Δ : SCl s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) : SCl (s,x) :=
  fun l A =>
    match unweaken l with
    | none => N l A
    | some l₀ => (Δ l₀ A).map (fun b => (b.1.weaken, b.2.weaken))

/-- Under a new variable with no entry. -/
def SCl.lift (Δ : SCl s) : SCl (s,x) := Δ.cons (fun _ _ => none)

/-- The level of a variable: the number of variables of its scope that are older. -/
def level : {s : Sig} → {k : Kind} → BVar s k → Nat
  | _, _, .here (s := s) => s.length
  | _, _, .there y => level y

/-! ## Interface declarations and trees -/

/-- An interface declaration `A : L..U as V`: the claimed bounds of the member `A`, and the
definition `V` that the literal gives it. -/
structure SDecl (s : Sig) where
  A : Label
  V : Ty s
  L : Ty s
  U : Ty s

mutual
/-- The interface tree of a literal whose outer scope is `s`: its declarations, under its self,
and the trees of literals stored in it. -/
inductive STree : Sig → Type where
  | node : List (SDecl (s,x)) → STrees (s,x) → STree s
/-- The trees of the literals stored in a literal, by field label, newest last. -/
inductive STrees : Sig → Type where
  | nil : STrees s
  | cons : STrees s → Label → STree s → STrees s
end

/-- Declarations at the literal itself only. -/
def STree.root (I : List (SDecl (s,x))) : STree s := .node I .nil

/-- No declaration anywhere. -/
def STree.empty : STree s := .node [] .nil

/-- A declaration with its self replaced by the path `p`. -/
def instDecl (e : SDecl (s,x)) (p : Path s) : SDecl s :=
  ⟨e.A, e.V.substPath p, e.L.substPath p, e.U.substPath p⟩

/-- The path `p.b₁.….b_k`. -/
def fieldPath (p : Path s) : List Label → Path s
  | [] => p
  | b :: fs => fieldPath (p.sel b) fs

mutual
/-- **Flattening.**  The declarations of the tree, each with the fields that lead to its literal,
in the scope of the root self. -/
def STree.flat : STree s → List (List Label × SDecl (s,x))
  | .node I kids => I.map (fun e => ([], e)) ++ STrees.flatWith (.var .here) kids
/-- The flattened declarations of the literals stored in a literal whose self is at `p`. -/
def STrees.flatWith (p : Path t) : STrees t → List (List Label × SDecl t)
  | .nil => []
  | .cons ks b M =>
      STrees.flatWith p ks
        ++ (STree.flat M).map (fun f => (b :: f.1, instDecl f.2 (p.sel b)))
end

/-- The key of a flattened declaration: its fields and its label. -/
def fkey (f : List Label × SDecl t) : List Label × Label := (f.1, f.2.A)

/-- **The claims of a flattened list**, under the self of the root: at the path of each
declaration's literal and its label, its bounds.  The first declaration at a key. -/
def claims : List (List Label × SDecl (s,x)) → Path (s,x) → Label →
    Option (Ty (s,x) × Ty (s,x))
  | [], _, _ => none
  | f :: L, l, A =>
      if fieldPath (.var .here) f.1 = l ∧ f.2.A = A then some (f.2.L, f.2.U) else claims L l A

/-- A declaration under a path substitution. -/
def SDecl.subst (e : SDecl s₁) (σ : PathSubst s₁ s₂) : SDecl s₂ :=
  ⟨e.A, e.V.subst σ, e.L.subst σ, e.U.subst σ⟩

mutual
/-- **A tree under a path substitution of its outer scope**, lifted under the selves.  It is what
a call does to the tree of a literal in a function body. -/
def STree.subst (σ : PathSubst s₁ s₂) : STree s₁ → STree s₂
  | .node I kids => .node (I.map (·.subst σ.lift)) (STrees.subst σ.lift kids)
def STrees.subst (σ : PathSubst t₁ t₂) : STrees t₁ → STrees t₂
  | .nil => .nil
  | .cons ks b M => .cons (STrees.subst σ ks) b (STree.subst σ M)
end

/-! ## Justification mode, with one allocation root -/

mutual
/-- `Γ; Δ ⊢ⱼⁿ p : T`, path typing in justification mode at the allocation root of level `n`. -/
inductive JPath (n : Nat) : Ctx s → SCl s → Path s → Ty s → Type where
  /-- J-Root: **the allocation root**, at its declared type.  No other variable is read. -/
  | root : level y = n → G.lookup y = T → JPath n G Δ (.var y) T
  /-- J-Claim: a claim is fetched **at a path rooted below the allocation boundary**. -/
  | claim : Δ l A = some (L, U) → level l.root < n → JPath n G Δ l (.rcd (.typ A L U))
  | new_elim : JPath n G Δ p (.rcd (.trm a T)) → JPath n G Δ (p.sel a) T
  | rcd_intro : JPath n G Δ (p.sel a) T → JPath n G Δ p (.rcd (.trm a T))
  | sngl : JPath n G Δ p (.sngl q) → JPath n G Δ q T → JPath n G Δ p T
  | path_elim : JPath n G Δ p (.sngl q) → JPath n G Δ (q.sel a) T →
      JPath n G Δ (p.sel a) (.sngl (q.sel a))
  | rec_intro : JPath n G Δ p (T.substPath p) → JPath n G Δ p (.mu T)
  | rec_elim : JPath n G Δ p (.mu T) → JPath n G Δ p (T.substPath p)
  | and_intro : JPath n G Δ p T → JPath n G Δ p U → JPath n G Δ p (.and T U)
  | sub : JPath n G Δ p T → JSub n G Δ T U → JPath n G Δ p U
/-- `Γ; Δ ⊢ⱼⁿ S <: T`, subtyping in justification mode. -/
inductive JSub (n : Nat) : Ctx s → SCl s → Ty s → Ty s → Type where
  | top : JSub n G Δ T .top
  | bot : JSub n G Δ .bot T
  | refl : JSub n G Δ T T
  | trans : JSub n G Δ S T → JSub n G Δ T U → JSub n G Δ S U
  | and11 : JSub n G Δ (.and T U) T
  | and12 : JSub n G Δ (.and T U) U
  | and2 : JSub n G Δ S T → JSub n G Δ S U → JSub n G Δ S (.and T U)
  | fld : JSub n G Δ T U → JSub n G Δ (.rcd (.trm a T)) (.rcd (.trm a U))
  | typ : JSub n G Δ S₂ S₁ → JSub n G Δ T₁ T₂ →
      JSub n G Δ (.rcd (.typ A S₁ T₁)) (.rcd (.typ A S₂ T₂))
  | sngl_pq : JPath n G Δ p (.sngl q) → JPath n G Δ q U → Repl p q T T' → JSub n G Δ T T'
  | sngl_qp : JPath n G Δ p (.sngl q) → JPath n G Δ q U → Repl q p T T' → JSub n G Δ T T'
  /-- J-Sel2: a lower bound, at any path. -/
  | sel2 : JPath n G Δ p (.rcd (.typ A S T)) → JSub n G Δ S (.sel p A)
  /-- J-Sel1: an upper bound, **at a path rooted below the allocation boundary**. -/
  | sel1 : JPath n G Δ p (.rcd (.typ A S T)) → level p.root < n → JSub n G Δ (.sel p A) T
  /-- J-Inj: the lower bound of a claimed member, at its anchor.  The claim is not fetched: this
  is how a declaration of the tree, at any node, justifies its own lower bound. -/
  | inj : Δ l A = some (L, U) → JSub n G Δ L (.sel l A)
end

/-! ## An interface tree against the definitions of a literal -/

mutual
/-- `TreeTy n Γ Δ T ds M`: the tree `M` fits the literal `ν(z : T) ds`, at the allocation root of
level `n`. -/
inductive TreeTy (n : Nat) : {s : Sig} → Ctx s → SCl s → Ty (s,x) → Defs (s,x) → STree s →
    Type where
  | node {s : Sig} {G : Ctx s} {Δ : SCl s} {T : Ty (s,x)} {ds : Defs (s,x)}
      {I : List (SDecl (s,x))} {kids : STrees (s,x)} :
      -- each declaration names a type member that this literal defines, with its definition
      (∀ e, e ∈ I → ds.get e.A = some (.typ e.A e.V)) →
      -- no two declarations of the flattened node have the same fields and label
      ((STree.flat (.node I kids)).map fkey).Nodup →
      -- the two bounds, in the environment with the claims of this node's subtree at its self
      (∀ e, e ∈ I →
        JSub n (G.consSelf T) (Δ.cons (claims (STree.flat (.node I kids)))) e.L e.V) →
      (∀ e, e ∈ I →
        JSub n (G.consSelf T) (Δ.cons (claims (STree.flat (.node I kids)))) e.V e.U) →
      KidsTy n (G.consSelf T) (Δ.cons (claims (STree.flat (.node I kids)))) ds kids →
      TreeTy n G Δ T ds (.node I kids)
/-- The children: each at a field whose definition is a literal. -/
inductive KidsTy (n : Nat) : {t : Sig} → Ctx t → SCl t → Defs t → STrees t → Type where
  | nil {t : Sig} {G : Ctx t} {Δ : SCl t} {ds : Defs t} : KidsTy n G Δ ds .nil
  | cons {t : Sig} {G : Ctx t} {Δ : SCl t} {ds : Defs t} {ks : STrees t} {b : Label}
      {M : STree t} {T' : Ty (t,x)} {ds' : Defs (t,x)} :
      KidsTy n G Δ ds ks → ds.get b = some (.trm b (.defv (.new T' ds'))) →
      TreeTy n G Δ T' ds' M → KidsTy n G Δ ds (.cons ks b M)
end

/-! ## Avoiding mode (GDOT-10)

Path typing and subtyping that do not **read** the variables of a set `a` as evidence.  It is
the certificate of the rule for recursive types: `subtyp_mu` below, and `NSub.mu` here.  The
rules are all the pDOT rules for paths and subtyping, the claim rule and the rule for recursive
types.  Only `var` has a condition.  Types and paths may name an avoided variable freely. -/

/-- A set of variables of a scope. -/
def Av (s : Sig) : Type := BVar s .var → Bool

/-- The empty set. -/
def Av.none : Av s := fun _ => false

/-- Under a binder whose variable is **not** avoided: an avoided `z` becomes `there z`. -/
def Av.lift (a : Av s) : Av (s,x) := fun
  | .here => false
  | .there y => a y

/-- Under a binder whose variable **is** avoided: the self of a recursive type. -/
def Av.self (a : Av s) : Av (s,x) := fun
  | .here => true
  | .there y => a y

mutual
/-- `Γ; Δ ⊢ⁿ p : T`, avoiding `a`. -/
inductive NPath : Ctx s → SCl s → Av s → Path s → Ty s → Type where
  /-- **A variable is read only if it is not avoided.**  The one rule with a condition. -/
  | var : a x = false → G.lookup x = T → NPath G Δ a (.var x) T
  /-- A claim is not an evidence variable: no condition.  (GDOT-17: at any anchor path.) -/
  | claim : Δ l A = some (L, U) → NPath G Δ a l (.rcd (.typ A L U))
  | new_elim : NPath G Δ a p (.rcd (.trm b T)) → NPath G Δ a (p.sel b) T
  | rcd_intro : NPath G Δ a (p.sel b) T → NPath G Δ a p (.rcd (.trm b T))
  | sngl : NPath G Δ a p (.sngl q) → NPath G Δ a q T → NPath G Δ a p T
  | path_elim : NPath G Δ a p (.sngl q) → NPath G Δ a (q.sel b) T →
      NPath G Δ a (p.sel b) (.sngl (q.sel b))
  | rec_intro : NPath G Δ a p (T.substPath p) → NPath G Δ a p (.mu T)
  | rec_elim : NPath G Δ a p (.mu T) → NPath G Δ a p (T.substPath p)
  | and_intro : NPath G Δ a p T → NPath G Δ a p U → NPath G Δ a p (.and T U)
  | sub : NPath G Δ a p T → NSub G Δ a T U → NPath G Δ a p U
/-- `Γ; Δ ⊢ⁿ S <: T`, avoiding `a`. -/
inductive NSub : Ctx s → SCl s → Av s → Ty s → Ty s → Type where
  | top : NSub G Δ a T .top
  | bot : NSub G Δ a .bot T
  | refl : NSub G Δ a T T
  | trans : NSub G Δ a S T → NSub G Δ a T U → NSub G Δ a S U
  | and11 : NSub G Δ a (.and T U) T
  | and12 : NSub G Δ a (.and T U) U
  | and2 : NSub G Δ a S T → NSub G Δ a S U → NSub G Δ a S (.and T U)
  | fld : NSub G Δ a T U → NSub G Δ a (.rcd (.trm b T)) (.rcd (.trm b U))
  | typ : NSub G Δ a S₂ S₁ → NSub G Δ a T₁ T₂ →
      NSub G Δ a (.rcd (.typ A S₁ T₁)) (.rcd (.typ A S₂ T₂))
  | sngl_pq : NPath G Δ a p (.sngl q) → NPath G Δ a q U → Repl p q T T' → NSub G Δ a T T'
  | sngl_qp : NPath G Δ a p (.sngl q) → NPath G Δ a q U → Repl q p T T' → NSub G Δ a T T'
  | sel2 : NPath G Δ a p (.rcd (.typ A S T)) → NSub G Δ a S (.sel p A)
  | sel1 : NPath G Δ a p (.rcd (.typ A S T)) → NSub G Δ a (.sel p A) T
  /-- Function types: the codomain under the argument, **which may be read**; the avoided
  variables are shifted. -/
  | all : NSub G Δ a S₂ S₁ → NSub (G.cons S₂) Δ.lift a.lift T₁ T₂ →
      NSub G Δ a (.all S₁ T₁) (.all S₂ T₂)
  /-- Recursive types, nested: the body avoids the outer variables **and** its own self. -/
  | mu : NSub (G.consSelf T) Δ.lift a.self T U → NSub G Δ a (.mu T) (.mu U)
end

/-! ## The four judgments with a claim environment -/

mutual
/-- `Γ; Δ ⊢ t : T`. -/
inductive STy : Ctx s → SCl s → Tm s → Ty s → Type where
  | ty_var : G.lookup x = T → STy G Δ (.path (.var x)) T
  | ty_all_intro : STy (G.cons S) Δ.lift t U → STy G Δ (.val (.lam S t)) (.all S U)
  | ty_all_elim : STy G Δ (.path p) (.all S T) → STy G Δ (.path q) S →
      STy G Δ (.app p q) (T.substPath q)
  /-- An unsealed literal: its self has no claim. -/
  | ty_new_intro : SDefs (G.consSelf T) Δ.lift (.var .here) ds T →
      STy G Δ (.val (.new T ds)) (.mu T)
  | ty_new_elim : STy G Δ (.path p) (.rcd (.trm a T)) → STy G Δ (.path (p.sel a)) T
  | ty_rcd_intro : STy G Δ (.path (p.sel a)) T → STy G Δ (.path p) (.rcd (.trm a T))
  /-- The ordinary `let`: the bound variable has no claim, whatever the initializer. -/
  | ty_let : STy G Δ t T → STy (G.cons T) Δ.lift u U.weaken → STy G Δ (.lett t u) U
  | ty_sngl : STy G Δ (.path p) (.sngl q) → STy G Δ (.path q) T → STy G Δ (.path p) T
  | ty_path_elim : STy G Δ (.path p) (.sngl q) → STy G Δ (.path (q.sel a)) T →
      STy G Δ (.path (p.sel a)) (.sngl (q.sel a))
  | ty_rec_intro : STy G Δ (.path p) (T.substPath p) → STy G Δ (.path p) (.mu T)
  | ty_rec_elim : STy G Δ (.path p) (.mu T) → STy G Δ (.path p) (T.substPath p)
  | ty_and_intro : STy G Δ (.path p) T → STy G Δ (.path p) U → STy G Δ (.path p) (.and T U)
  | ty_sub : STy G Δ t T → SSub G Δ T U → STy G Δ t U
  /-- **S-Claim** (GDOT-17: at a path): an anchor path has the member bounds that the environment
  records for it. -/
  | ty_claim : Δ l A = some (L, U) → STy G Δ (.path l) (.rcd (.typ A L U))
  /-- **S-LetTree** (GDOT-17): a `let` whose initializer is **syntactically** a literal, with an
  interface tree `M` for the literal and the literals directly stored in it.  The literal keeps
  its precise type `μ(z. T)`, and the bound variable has it.

  * The definitions of the root literal are typed under its self with the claims collected from
    the whole tree: at the self and at the paths `z.b₁.….b_k` of the nested literals.  A nested
    literal among them is typed by `ty_def_new` or by `ty_def_new_fresh`, as before: **its own
    self has no claim**, and it may use the claims of the tree at paths from the root self.
  * `TreeTy` checks the tree against the definitions and derives the two bounds of every
    declaration in justification mode, at the level of the root self: the length of the scope.
  * The continuation is typed with the same collected claims under the bound variable.

  The rule that it replaces, for a list of declarations at the root, is the case `STree.root I`
  (`SealSource/Translate.lean`). -/
  | ty_let_tree (M : STree s) :
      SDefs (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T →
      TreeTy s.length G Δ T ds M →
      STy (G.cons (.mu T)) (Δ.cons (claims M.flat)) u U.weaken →
      STy G Δ (.lett (.val (.new T ds)) u) U
  /-- **S-NewPub** (GDOT-21): a literal with an interface tree `M`, **in any term position**, at
  **any type `V` that the variable of its allocation has**.

  * The first two premises are the first two premises of `ty_let_tree`: the definitions of the
    root literal are typed under its self, at the precise type `T`, with the claims collected
    from the whole tree; and `TreeTy` checks the tree against the definitions at the level of the
    root self, the length of the scope.
  * The third premise is **an ordinary derivation of this judgment for a path**: the variable
    `x` that the literal will be allocated at, declared at the precise recursive type `μ(z. T)`,
    with the claims of the tree at `x` and at the paths `x.b₁.….b_k`, has the type `V`.  It is
    the judgment that the continuation of `ty_let_tree` would use for its bound variable.  The
    self of the definitions (`G.consSelf T`) and the allocation variable (`G.cons (μ T)`) are
    different binders.  The premise mentions no evidence, no coercion, no table and no run.
  * **No claim leaves the literal.**  The conclusion is in `Δ`.  A binder that later receives
    this value is the binder of an ordinary `let`, of a function or of a recursive type, and
    those use `Δ.lift`: the receiver has the type `V`, and no claim.

  The rule of GDOT-18, at the precise type, is the case `V = μ(z. T)` with the variable rule
  (`STy.ty_new_tree` below). -/
  | ty_new_pub (M : STree s) :
      SDefs (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T →
      TreeTy s.length G Δ T ds M →
      STy (G.cons (.mu T)) (Δ.cons (claims M.flat)) (.path (.var .here)) V.weaken →
      STy G Δ (.val (.new T ds)) V
/-- `Γ; Δ ⊢[r] d : D`. -/
inductive SDef : Ctx s → SCl s → Path s → Def s → Dec s → Type where
  | ty_def_typ : SDef G Δ r (.typ A T) (.typ A T T)
  | ty_def_all : STy G Δ (.val (.lam T t)) (.all U V) →
      SDef G Δ r (.trm b (.defv (.lam T t))) (.trm b (.all U V))
  /-- A nested literal, opened, as in pDOT: its opened body is typed **by the pDOT rules**.  This
  rule is kept for the embedding of pDOT derivations.  The new rules inside a nested literal go
  through `ty_def_new_fresh`. -/
  | ty_def_new : (Ty.mu T).tight = true →
      DefsTy G (r.sel b) (ds.substPath (r.sel b)) (T.substPath (r.sel b)) →
      SDef G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
  | ty_def_path : STy G Δ (.path q) T → SDef G Δ r (.trm b (.defp q)) (.trm b (.sngl q))
  /-- **A nested literal, un-opened** (GDOT-9): its body is typed under a fresh self at the
  precise type `T`, by the extended rules, as `ty_new_intro` types a root literal.  The nested
  self has no claim; the claims of the enclosing scope are kept through the lift.  The body may
  use claims and may contain sealed `let`s, at any depth. -/
  | ty_def_new_fresh : (Ty.mu T).tight = true →
      SDefs (G.consSelf T) Δ.lift (.var .here) ds T →
      SDef G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
/-- `Γ; Δ ⊢[r] ds :: T`. -/
inductive SDefs : Ctx s → SCl s → Path s → Defs s → Ty s → Type where
  | ty_defs_one : SDef G Δ r d D → SDefs G Δ r (.cons .nil d) (.rcd D)
  | ty_defs_cons : SDefs G Δ r ds T → SDef G Δ r d D → ds.hasnt d.label →
      SDefs G Δ r (.cons ds d) (.and T (.rcd D))
/-- `Γ; Δ ⊢ S <: T`. -/
inductive SSub : Ctx s → SCl s → Ty s → Ty s → Type where
  | subtyp_top : SSub G Δ T .top
  | subtyp_bot : SSub G Δ .bot T
  | subtyp_refl : SSub G Δ T T
  | subtyp_trans : SSub G Δ S T → SSub G Δ T U → SSub G Δ S U
  | subtyp_and11 : SSub G Δ (.and T U) T
  | subtyp_and12 : SSub G Δ (.and T U) U
  | subtyp_and2 : SSub G Δ S T → SSub G Δ S U → SSub G Δ S (.and T U)
  | subtyp_fld : SSub G Δ T U → SSub G Δ (.rcd (.trm a T)) (.rcd (.trm a U))
  | subtyp_typ : SSub G Δ S₂ S₁ → SSub G Δ T₁ T₂ →
      SSub G Δ (.rcd (.typ A S₁ T₁)) (.rcd (.typ A S₂ T₂))
  | subtyp_sngl_pq : STy G Δ (.path p) (.sngl q) → STy G Δ (.path q) U → Repl p q T T' →
      SSub G Δ T T'
  | subtyp_sngl_qp : STy G Δ (.path p) (.sngl q) → STy G Δ (.path q) U → Repl q p T T' →
      SSub G Δ T T'
  | subtyp_sel2 : STy G Δ (.path p) (.rcd (.typ A S T)) → SSub G Δ S (.sel p A)
  | subtyp_sel1 : STy G Δ (.path p) (.rcd (.typ A S T)) → SSub G Δ (.sel p A) T
  | subtyp_all : SSub G Δ S₂ S₁ → SSub (G.cons S₂) Δ.lift T₁ T₂ →
      SSub G Δ (.all S₁ T₁) (.all S₂ T₂)
  /-- **S-Mu** (GDOT-10): subtyping between recursive types.  The bodies are compared under the
  self at the precise source body, in avoiding mode at the set of that self alone: the
  derivation does not read the self as evidence.  The self has no claim; older claims are kept
  through the lift. -/
  | subtyp_mu : NSub (G.consSelf T) Δ.lift Av.none.self T U → SSub G Δ (.mu T) (.mu U)
end

/-- **S-NewTree** (GDOT-18), derived: a literal with an interface tree, in any term position, at
its precise recursive type `μ(z. T)`.  The allocation variable has that type by the variable
rule. -/
def STy.ty_new_tree {s : Sig} {G : Ctx s} {Δ : SCl s} {T : Ty (s,x)} {ds : Defs (s,x)}
    (M : STree s) (dds : SDefs (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T)
    (dtree : TreeTy s.length G Δ T ds M) : STy G Δ (.val (.new T ds)) (.mu T) :=
  .ty_new_pub M dds dtree (.ty_var rfl)

/-! ## Every pDOT derivation is a derivation of the new judgment -/

mutual
/-- The embedding of a term derivation, at every claim environment. -/
def embed {s : Sig} {G : Ctx s} {t : Tm s} {T : Ty s} : HasTy G t T → (Δ : SCl s) → STy G Δ t T
  | .ty_var h, _ => .ty_var h
  | .ty_all_intro d, Δ => .ty_all_intro (embed d Δ.lift)
  | .ty_all_elim d₁ d₂, Δ => .ty_all_elim (embed d₁ Δ) (embed d₂ Δ)
  | .ty_new_intro d, Δ => .ty_new_intro (embedDefs d Δ.lift)
  | .ty_new_elim d, Δ => .ty_new_elim (embed d Δ)
  | .ty_rcd_intro d, Δ => .ty_rcd_intro (embed d Δ)
  | .ty_let d₁ d₂, Δ => .ty_let (embed d₁ Δ) (embed d₂ Δ.lift)
  | .ty_sngl d₁ d₂, Δ => .ty_sngl (embed d₁ Δ) (embed d₂ Δ)
  | .ty_path_elim d₁ d₂, Δ => .ty_path_elim (embed d₁ Δ) (embed d₂ Δ)
  | .ty_rec_intro d, Δ => .ty_rec_intro (embed d Δ)
  | .ty_rec_elim d, Δ => .ty_rec_elim (embed d Δ)
  | .ty_and_intro d₁ d₂, Δ => .ty_and_intro (embed d₁ Δ) (embed d₂ Δ)
  | .ty_sub d₁ d₂, Δ => .ty_sub (embed d₁ Δ) (embedSub d₂ Δ)
def embedSub {s : Sig} {G : Ctx s} {S T : Ty s} : Sub G S T → (Δ : SCl s) → SSub G Δ S T
  | .subtyp_top, _ => .subtyp_top
  | .subtyp_bot, _ => .subtyp_bot
  | .subtyp_refl, _ => .subtyp_refl
  | .subtyp_trans d₁ d₂, Δ => .subtyp_trans (embedSub d₁ Δ) (embedSub d₂ Δ)
  | .subtyp_and11, _ => .subtyp_and11
  | .subtyp_and12, _ => .subtyp_and12
  | .subtyp_and2 d₁ d₂, Δ => .subtyp_and2 (embedSub d₁ Δ) (embedSub d₂ Δ)
  | .subtyp_fld d, Δ => .subtyp_fld (embedSub d Δ)
  | .subtyp_typ d₁ d₂, Δ => .subtyp_typ (embedSub d₁ Δ) (embedSub d₂ Δ)
  | .subtyp_sngl_pq d₁ d₂ r, Δ => .subtyp_sngl_pq (embed d₁ Δ) (embed d₂ Δ) r
  | .subtyp_sngl_qp d₁ d₂ r, Δ => .subtyp_sngl_qp (embed d₁ Δ) (embed d₂ Δ) r
  | .subtyp_sel2 d, Δ => .subtyp_sel2 (embed d Δ)
  | .subtyp_sel1 d, Δ => .subtyp_sel1 (embed d Δ)
  | .subtyp_all d₁ d₂, Δ => .subtyp_all (embedSub d₁ Δ) (embedSub d₂ Δ.lift)
def embedDef {s : Sig} {G : Ctx s} {r : Path s} {d : Def s} {D : Dec s} :
    DefTy G r d D → (Δ : SCl s) → SDef G Δ r d D
  | .ty_def_typ, _ => .ty_def_typ
  | .ty_def_all d, Δ => .ty_def_all (embed d Δ)
  | .ty_def_new ht d, _ => .ty_def_new ht d
  | .ty_def_path d, Δ => .ty_def_path (embed d Δ)
def embedDefs {s : Sig} {G : Ctx s} {r : Path s} {ds : Defs s} {T : Ty s} :
    DefsTy G r ds T → (Δ : SCl s) → SDefs G Δ r ds T
  | .ty_defs_one d, Δ => .ty_defs_one (embedDef d Δ)
  | .ty_defs_cons d₁ d₂ h, Δ => .ty_defs_cons (embedDefs d₁ Δ) (embedDef d₂ Δ) h
end

/-- **Every pDOT typing is a typing of the new judgment**, at every claim environment. -/
theorem embedding {s : Sig} {G : Ctx s} {t : Tm s} {T : Ty s} (d : HasTy G t T) (Δ : SCl s) :
    Nonempty (STy G Δ t T) := ⟨embed d Δ⟩

theorem embedding_sub {s : Sig} {G : Ctx s} {S T : Ty s} (d : Sub G S T) (Δ : SCl s) :
    Nonempty (SSub G Δ S T) := ⟨embedSub d Δ⟩

theorem embedding_defs {s : Sig} {G : Ctx s} {r : Path s} {ds : Defs s} {T : Ty s}
    (d : DefsTy G r ds T) (Δ : SCl s) : Nonempty (SDefs G Δ r ds T) := ⟨embedDefs d Δ⟩

end SealSource

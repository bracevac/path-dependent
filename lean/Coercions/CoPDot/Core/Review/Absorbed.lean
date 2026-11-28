import Coercions.CoPDot.Core.Rules

/-!
# The opened literal absorbed into the main judgment

`STyA`, `SDefA`, `SDefsA`, `SSubA` are `OptW.STyw`, `SDefw`, `SDefsw`, `SSubw` **with one premise
changed**: `SDefA.ty_def_open` types the opened definitions of a stored literal by `SDefsA`, the
main definitions judgment, at the opened path, instead of the frozen fragment
`OpenedRecW.FDefs`.  Every other constructor, premise and conclusion is the accepted one; the
block is generated from `OptW.lean` by renaming.  Nothing in the core is changed.

The four results for this judgment are `CoPDot.CoreReview.generalA` (`CoPDot/CoreReview/Elab.lean`).
-/

namespace CoPDot.CoreReview

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl)
open SealSourceW

mutual
/-- `Γ; Δ ⊢ t : T`. -/
inductive STyA : Ctx s → SCl s → Tm s → Ty s → Type where
  | ty_var : G.lookup x = T → STyA G Δ (.path (.var x)) T
  | ty_all_intro : STyA (G.cons S) Δ.lift t U → STyA G Δ (.val (.lam S t)) (.all S U)
  | ty_all_elim : STyA G Δ (.path p) (.all S T) → STyA G Δ (.path q) S →
      STyA G Δ (.app p q) (T.substPath q)
  /-- An unsealed literal: its self has no claim. -/
  | ty_new_intro : SDefsA (G.consSelf T) Δ.lift (.var .here) ds T →
      STyA G Δ (.val (.new T ds)) (.mu T)
  | ty_new_elim : STyA G Δ (.path p) (.rcd (.trm a T)) → STyA G Δ (.path (p.sel a)) T
  | ty_rcd_intro : STyA G Δ (.path (p.sel a)) T → STyA G Δ (.path p) (.rcd (.trm a T))
  /-- The ordinary `let`: the bound variable has no claim, whatever the initializer. -/
  | ty_let : STyA G Δ t T → STyA (G.cons T) Δ.lift u U.weaken → STyA G Δ (.lett t u) U
  | ty_sngl : STyA G Δ (.path p) (.sngl q) → STyA G Δ (.path q) T → STyA G Δ (.path p) T
  | ty_path_elim : STyA G Δ (.path p) (.sngl q) → STyA G Δ (.path (q.sel a)) T →
      STyA G Δ (.path (p.sel a)) (.sngl (q.sel a))
  | ty_rec_intro : STyA G Δ (.path p) (T.substPath p) → STyA G Δ (.path p) (.mu T)
  | ty_rec_elim : STyA G Δ (.path p) (.mu T) → STyA G Δ (.path p) (T.substPath p)
  | ty_and_intro : STyA G Δ (.path p) T → STyA G Δ (.path p) U → STyA G Δ (.path p) (.and T U)
  /-- **Added** (`iP_Sngl_Refl`, erased): a typed path at its own singleton. -/
  | ty_sngl_refl : STyA G Δ (.path p) T → STyA G Δ (.path p) (.sngl p)
  | ty_sub : STyA G Δ t T → SSubA G Δ T U → STyA G Δ t U
  /-- **S-Claim** (GDOT-17: at a path): an anchor path has the member bounds that the environment
  records for it. -/
  | ty_claim : Δ l A = some (L, U) → STyA G Δ (.path l) (.rcd (.typ A L U))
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
  (`SealSourceW/Translate.lean`). -/
  | ty_let_tree (M : STree s) :
      SDefsA (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T →
      TreeTy s.length G Δ T ds M →
      STyA (G.cons (.mu T)) (Δ.cons (claims M.flat)) u U.weaken →
      STyA G Δ (.lett (.val (.new T ds)) u) U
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
  (`STyA.ty_new_tree` below). -/
  | ty_new_pub (M : STree s) :
      SDefsA (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T →
      TreeTy s.length G Δ T ds M →
      STyA (G.cons (.mu T)) (Δ.cons (claims M.flat)) (.path (.var .here)) V.weaken →
      STyA G Δ (.val (.new T ds)) V
/-- `Γ; Δ ⊢[r] d : D`. -/
inductive SDefA : Ctx s → SCl s → Path s → Def s → Dec s → Type where
  | ty_def_typ : SDefA G Δ r (.typ A T) (.typ A T T)
  | ty_def_all : STyA G Δ (.val (.lam T t)) (.all U V) →
      SDefA G Δ r (.trm b (.defv (.lam T t))) (.trm b (.all U V))
  /-- A nested literal, opened, as in pDOT: its opened body is typed **by the pDOT rules**.  This
  rule is kept for the embedding of pDOT derivations.  It is redundant here: `ty_def_open` with the
  embedded premise replaces it (`CoPDot/CoreReview/DefNew.lean`, `defNew_redundant`). -/
  | ty_def_new : (Ty.mu T).tight = true →
      DefsTy G (r.sel b) (ds.substPath (r.sel b)) (T.substPath (r.sel b)) →
      SDefA G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
  | ty_def_path : STyA G Δ (.path q) T → SDefA G Δ r (.trm b (.defp q)) (.trm b (.sngl q))
  /-- **A nested literal, un-opened** (GDOT-9): its body is typed under a fresh self at the
  precise type `T`, by the extended rules, as `ty_new_intro` types a root literal.  The nested
  self has no claim; the claims of the enclosing scope are kept through the lift.  The body may
  use claims and may contain sealed `let`s, at any depth. -/
  | ty_def_new_fresh : (Ty.mu T).tight = true →
      SDefsA (G.consSelf T) Δ.lift (.var .here) ds T →
      SDefA G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
  /-- **The changed rule**: a stored literal, opened, with its opened body typed by `SDefsA`,
  this judgment, at the opened path `r.b`.  `OptW.SDefw.ty_def_open` types it in the frozen
  fragment `OpenedRecW.FDefs`. -/
  | ty_def_open : (Ty.mu T).tight = true →
      SDefsA G Δ (r.sel b) (ds.substPath (r.sel b)) (T.substPath (r.sel b)) →
      SDefA G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
/-- `Γ; Δ ⊢[r] ds :: T`. -/
inductive SDefsA : Ctx s → SCl s → Path s → Defs s → Ty s → Type where
  /-- **The added rule** (GDOT-77, candidate): the empty list of definitions, at `⊤`.  The
  artifact's `iD_Nil`.  The pinned pDOT judgment `DefsTy`, the accepted `SDefs` and `SDefso` and
  the frozen fragment `FDefs` have no such rule. -/
  | ty_defs_nil : SDefsA G Δ r .nil .top
  | ty_defs_one : SDefA G Δ r d D → SDefsA G Δ r (.cons .nil d) (.rcd D)
  | ty_defs_cons : SDefsA G Δ r ds T → SDefA G Δ r d D → ds.hasnt d.label →
      SDefsA G Δ r (.cons ds d) (.and T (.rcd D))
/-- `Γ; Δ ⊢ S <: T`. -/
inductive SSubA : Ctx s → SCl s → Ty s → Ty s → Type where
  | subtyp_top : SSubA G Δ T .top
  | subtyp_bot : SSubA G Δ .bot T
  | subtyp_refl : SSubA G Δ T T
  | subtyp_trans : SSubA G Δ S T → SSubA G Δ T U → SSubA G Δ S U
  | subtyp_and11 : SSubA G Δ (.and T U) T
  | subtyp_and12 : SSubA G Δ (.and T U) U
  | subtyp_and2 : SSubA G Δ S T → SSubA G Δ S U → SSubA G Δ S (.and T U)
  /-- **Added** (`iStp_Or1`, `iStp_Or2`, `iOr_Stp`, `iSngl_Stp_Self`, erased). -/
  | subtyp_or1 : SSubA G Δ T (.or T U)
  | subtyp_or2 : SSubA G Δ U (.or T U)
  | subtyp_or_elim : SSubA G Δ T V → SSubA G Δ U V → SSubA G Δ (.or T U) V
  | subtyp_sngl_self : STyA G Δ (.path p) T → SSubA G Δ (.sngl p) T
  | subtyp_fld : SSubA G Δ T U → SSubA G Δ (.rcd (.trm a T)) (.rcd (.trm a U))
  | subtyp_typ : SSubA G Δ S₂ S₁ → SSubA G Δ T₁ T₂ →
      SSubA G Δ (.rcd (.typ A S₁ T₁)) (.rcd (.typ A S₂ T₂))
  | subtyp_sngl_pq : STyA G Δ (.path p) (.sngl q) → STyA G Δ (.path q) U → Repl p q T T' →
      SSubA G Δ T T'
  | subtyp_sngl_qp : STyA G Δ (.path p) (.sngl q) → STyA G Δ (.path q) U → Repl q p T T' →
      SSubA G Δ T T'
  | subtyp_sel2 : STyA G Δ (.path p) (.rcd (.typ A S T)) → SSubA G Δ S (.sel p A)
  | subtyp_sel1 : STyA G Δ (.path p) (.rcd (.typ A S T)) → SSubA G Δ (.sel p A) T
  | subtyp_all : SSubA G Δ S₂ S₁ → SSubA (G.cons S₂) Δ.lift T₁ T₂ →
      SSubA G Δ (.all S₁ T₁) (.all S₂ T₂)
  /-- **S-Mu** (GDOT-10): subtyping between recursive types.  The bodies are compared under the
  self at the precise source body, in avoiding mode at the set of that self alone: the
  derivation does not read the self as evidence.  The self has no claim; older claims are kept
  through the lift. -/
  | subtyp_mu : NSub (G.consSelf T) Δ.lift Av.none.self T U → SSubA G Δ (.mu T) (.mu U)
  /-- **Added (GDOT-80-R1)** (`iMu_Stp`, erased): a self-independent recursive type is below its body. -/
  | subtyp_mu_elim : SSubA G Δ (.mu T.weaken) T
end

end CoPDot.CoreReview

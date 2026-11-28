import CovAndProof

/-!
# The target with the opened rule (GDOT-73, new)

Definitions and structural maps only.

**The judgments** `STyo`, `SSubo`, `SDefo`, `SDefso`: the mutual block of the accepted
`SealSource/Rules.lean` (its lines 312-428), with the four names replaced, and **one added
constructor** in `SDefo`:

```text
(μ(w. T)).tight        G; Δ ⊢F[r.b]  ds[w := r.b] :: T[w := r.b]          (OpenedRec.FDefs)
──────────────────────────────────────────────────────────────────────────── ty_def_open
G; Δ ⊢[r]  { b = ν(w : T) ds }  :  { b : μ(w. T) }
```

Its premise is a derivation of the **frozen** fragment `OpenedRec.FDefs`, not of `SDefso`.  It
is the accepted constructor `OpenedAlloc.GDef.ty_def_open`.  Every other rule is kept: the
public literal `ty_new_pub`, the allocation rule `ty_let_tree`, both accepted rules for a
stored literal (`ty_def_new`, `ty_def_new_fresh`), the use of a claim, every subtyping rule.
The text of the block below is generated from the accepted file; the comments of the copied
rules are the accepted ones, with the names replaced.

`SCl`, the trees, `JPath`/`JSub`, `TreeTy`/`KidsTy`, `Av`, `NPath`/`NSub` are the accepted ones:
they are defined before the accepted block and do not mention it.

**The inclusions**, total, constructor to constructor, with no predicate:

* `sincl`, `sinclDef`, `sinclDefs`, `sinclSub`: every derivation of the accepted
  `SealSource.STy`, `SDef`, `SDefs`, `SSub`.
* `gincl`, `ginclDef`, `ginclDefs`, `ginclSub`: every derivation of the accepted
  `OpenedAlloc.GTy`, `GDef`, `GDefs`, `GSub`.  The opened rule goes to the added rule with the
  same premise.
* `fincl`, `finclDef`, `finclDefs`, `finclSub`: the frozen fragment, by the accepted
  `OpenedAlloc.ginc` and its companions.

No safety statement is proved here; the contract types are in `CovOpen/Contracts.lean`.
-/

namespace CovOpen

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl)
open SealSource
open OpenedRec (FTy FSub FDef FDefs)
open OpenedAlloc (GTy GSub GDef GDefs)

/-! ## The four judgments -/

mutual
/-- `Γ; Δ ⊢ t : T`. -/
inductive STyo : Ctx s → SCl s → Tm s → Ty s → Type where
  | ty_var : G.lookup x = T → STyo G Δ (.path (.var x)) T
  | ty_all_intro : STyo (G.cons S) Δ.lift t U → STyo G Δ (.val (.lam S t)) (.all S U)
  | ty_all_elim : STyo G Δ (.path p) (.all S T) → STyo G Δ (.path q) S →
      STyo G Δ (.app p q) (T.substPath q)
  /-- An unsealed literal: its self has no claim. -/
  | ty_new_intro : SDefso (G.consSelf T) Δ.lift (.var .here) ds T →
      STyo G Δ (.val (.new T ds)) (.mu T)
  | ty_new_elim : STyo G Δ (.path p) (.rcd (.trm a T)) → STyo G Δ (.path (p.sel a)) T
  | ty_rcd_intro : STyo G Δ (.path (p.sel a)) T → STyo G Δ (.path p) (.rcd (.trm a T))
  /-- The ordinary `let`: the bound variable has no claim, whatever the initializer. -/
  | ty_let : STyo G Δ t T → STyo (G.cons T) Δ.lift u U.weaken → STyo G Δ (.lett t u) U
  | ty_sngl : STyo G Δ (.path p) (.sngl q) → STyo G Δ (.path q) T → STyo G Δ (.path p) T
  | ty_path_elim : STyo G Δ (.path p) (.sngl q) → STyo G Δ (.path (q.sel a)) T →
      STyo G Δ (.path (p.sel a)) (.sngl (q.sel a))
  | ty_rec_intro : STyo G Δ (.path p) (T.substPath p) → STyo G Δ (.path p) (.mu T)
  | ty_rec_elim : STyo G Δ (.path p) (.mu T) → STyo G Δ (.path p) (T.substPath p)
  | ty_and_intro : STyo G Δ (.path p) T → STyo G Δ (.path p) U → STyo G Δ (.path p) (.and T U)
  | ty_sub : STyo G Δ t T → SSubo G Δ T U → STyo G Δ t U
  /-- **S-Claim** (GDOT-17: at a path): an anchor path has the member bounds that the environment
  records for it. -/
  | ty_claim : Δ l A = some (L, U) → STyo G Δ (.path l) (.rcd (.typ A L U))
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
      SDefso (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T →
      TreeTy s.length G Δ T ds M →
      STyo (G.cons (.mu T)) (Δ.cons (claims M.flat)) u U.weaken →
      STyo G Δ (.lett (.val (.new T ds)) u) U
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
  (`STyo.ty_new_tree` below). -/
  | ty_new_pub (M : STree s) :
      SDefso (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T →
      TreeTy s.length G Δ T ds M →
      STyo (G.cons (.mu T)) (Δ.cons (claims M.flat)) (.path (.var .here)) V.weaken →
      STyo G Δ (.val (.new T ds)) V
/-- `Γ; Δ ⊢[r] d : D`. -/
inductive SDefo : Ctx s → SCl s → Path s → Def s → Dec s → Type where
  | ty_def_typ : SDefo G Δ r (.typ A T) (.typ A T T)
  | ty_def_all : STyo G Δ (.val (.lam T t)) (.all U V) →
      SDefo G Δ r (.trm b (.defv (.lam T t))) (.trm b (.all U V))
  /-- A nested literal, opened, as in pDOT: its opened body is typed **by the pDOT rules**.  This
  rule is kept for the embedding of pDOT derivations.  The new rules inside a nested literal go
  through `ty_def_new_fresh`. -/
  | ty_def_new : (Ty.mu T).tight = true →
      DefsTy G (r.sel b) (ds.substPath (r.sel b)) (T.substPath (r.sel b)) →
      SDefo G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
  | ty_def_path : STyo G Δ (.path q) T → SDefo G Δ r (.trm b (.defp q)) (.trm b (.sngl q))
  /-- **A nested literal, un-opened** (GDOT-9): its body is typed under a fresh self at the
  precise type `T`, by the extended rules, as `ty_new_intro` types a root literal.  The nested
  self has no claim; the claims of the enclosing scope are kept through the lift.  The body may
  use claims and may contain sealed `let`s, at any depth. -/
  | ty_def_new_fresh : (Ty.mu T).tight = true →
      SDefso (G.consSelf T) Δ.lift (.var .here) ds T →
      SDefo G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
  /-- **The added rule** (GDOT-73): a stored literal, opened, with its opened body typed **in
  the frozen fragment** `OpenedRec.FDefs`.  It is the constructor
  `OpenedAlloc.GDef.ty_def_open`, in this judgment. -/
  | ty_def_open : (Ty.mu T).tight = true →
      FDefs G Δ (r.sel b) (ds.substPath (r.sel b)) (T.substPath (r.sel b)) →
      SDefo G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
/-- `Γ; Δ ⊢[r] ds :: T`. -/
inductive SDefso : Ctx s → SCl s → Path s → Defs s → Ty s → Type where
  | ty_defs_one : SDefo G Δ r d D → SDefso G Δ r (.cons .nil d) (.rcd D)
  | ty_defs_cons : SDefso G Δ r ds T → SDefo G Δ r d D → ds.hasnt d.label →
      SDefso G Δ r (.cons ds d) (.and T (.rcd D))
/-- `Γ; Δ ⊢ S <: T`. -/
inductive SSubo : Ctx s → SCl s → Ty s → Ty s → Type where
  | subtyp_top : SSubo G Δ T .top
  | subtyp_bot : SSubo G Δ .bot T
  | subtyp_refl : SSubo G Δ T T
  | subtyp_trans : SSubo G Δ S T → SSubo G Δ T U → SSubo G Δ S U
  | subtyp_and11 : SSubo G Δ (.and T U) T
  | subtyp_and12 : SSubo G Δ (.and T U) U
  | subtyp_and2 : SSubo G Δ S T → SSubo G Δ S U → SSubo G Δ S (.and T U)
  | subtyp_fld : SSubo G Δ T U → SSubo G Δ (.rcd (.trm a T)) (.rcd (.trm a U))
  | subtyp_typ : SSubo G Δ S₂ S₁ → SSubo G Δ T₁ T₂ →
      SSubo G Δ (.rcd (.typ A S₁ T₁)) (.rcd (.typ A S₂ T₂))
  | subtyp_sngl_pq : STyo G Δ (.path p) (.sngl q) → STyo G Δ (.path q) U → Repl p q T T' →
      SSubo G Δ T T'
  | subtyp_sngl_qp : STyo G Δ (.path p) (.sngl q) → STyo G Δ (.path q) U → Repl q p T T' →
      SSubo G Δ T T'
  | subtyp_sel2 : STyo G Δ (.path p) (.rcd (.typ A S T)) → SSubo G Δ S (.sel p A)
  | subtyp_sel1 : STyo G Δ (.path p) (.rcd (.typ A S T)) → SSubo G Δ (.sel p A) T
  | subtyp_all : SSubo G Δ S₂ S₁ → SSubo (G.cons S₂) Δ.lift T₁ T₂ →
      SSubo G Δ (.all S₁ T₁) (.all S₂ T₂)
  /-- **S-Mu** (GDOT-10): subtyping between recursive types.  The bodies are compared under the
  self at the precise source body, in avoiding mode at the set of that self alone: the
  derivation does not read the self as evidence.  The self has no claim; older claims are kept
  through the lift. -/
  | subtyp_mu : NSub (G.consSelf T) Δ.lift Av.none.self T U → SSubo G Δ (.mu T) (.mu U)
end

/-! ## Every accepted public-interface derivation is a derivation here

**T-incl.**  Total: every constructor of the accepted judgment goes to the constructor of the
same name.  There is no predicate on the derivation. -/

mutual
def sincl {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} :
    STy G Δ t T → STyo G Δ t T
  | .ty_var h => .ty_var h
  | .ty_all_intro d => .ty_all_intro (sincl d)
  | .ty_all_elim d₁ d₂ => .ty_all_elim (sincl d₁) (sincl d₂)
  | .ty_new_intro d => .ty_new_intro (sinclDefs d)
  | .ty_new_elim d => .ty_new_elim (sincl d)
  | .ty_rcd_intro d => .ty_rcd_intro (sincl d)
  | .ty_let d₁ d₂ => .ty_let (sincl d₁) (sincl d₂)
  | .ty_sngl d₁ d₂ => .ty_sngl (sincl d₁) (sincl d₂)
  | .ty_path_elim d₁ d₂ => .ty_path_elim (sincl d₁) (sincl d₂)
  | .ty_rec_intro d => .ty_rec_intro (sincl d)
  | .ty_rec_elim d => .ty_rec_elim (sincl d)
  | .ty_and_intro d₁ d₂ => .ty_and_intro (sincl d₁) (sincl d₂)
  | .ty_sub d c => .ty_sub (sincl d) (sinclSub c)
  | .ty_claim h => .ty_claim h
  | .ty_let_tree M dds dtree du => .ty_let_tree M (sinclDefs dds) dtree (sincl du)
  | .ty_new_pub M dds dtree dp => .ty_new_pub M (sinclDefs dds) dtree (sincl dp)
def sinclDef {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {d : Def s} {D : Dec s} :
    SDef G Δ r d D → SDefo G Δ r d D
  | .ty_def_typ => .ty_def_typ
  | .ty_def_all d => .ty_def_all (sincl d)
  | .ty_def_new ht d => .ty_def_new ht d
  | .ty_def_path d => .ty_def_path (sincl d)
  | .ty_def_new_fresh ht d => .ty_def_new_fresh ht (sinclDefs d)
def sinclDefs {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s} :
    SDefs G Δ r ds T → SDefso G Δ r ds T
  | .ty_defs_one d => .ty_defs_one (sinclDef d)
  | .ty_defs_cons d₁ d₂ h => .ty_defs_cons (sinclDefs d₁) (sinclDef d₂) h
def sinclSub {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} :
    SSub G Δ S T → SSubo G Δ S T
  | .subtyp_top => .subtyp_top
  | .subtyp_bot => .subtyp_bot
  | .subtyp_refl => .subtyp_refl
  | .subtyp_trans c₁ c₂ => .subtyp_trans (sinclSub c₁) (sinclSub c₂)
  | .subtyp_and11 => .subtyp_and11
  | .subtyp_and12 => .subtyp_and12
  | .subtyp_and2 c₁ c₂ => .subtyp_and2 (sinclSub c₁) (sinclSub c₂)
  | .subtyp_fld c => .subtyp_fld (sinclSub c)
  | .subtyp_typ c₁ c₂ => .subtyp_typ (sinclSub c₁) (sinclSub c₂)
  | .subtyp_sngl_pq d₁ d₂ r => .subtyp_sngl_pq (sincl d₁) (sincl d₂) r
  | .subtyp_sngl_qp d₁ d₂ r => .subtyp_sngl_qp (sincl d₁) (sincl d₂) r
  | .subtyp_sel2 d => .subtyp_sel2 (sincl d)
  | .subtyp_sel1 d => .subtyp_sel1 (sincl d)
  | .subtyp_all c₁ c₂ => .subtyp_all (sinclSub c₁) (sinclSub c₂)
  | .subtyp_mu d => .subtyp_mu d
end

/-! ## Every accepted derivation of the allocation judgment is a derivation here

**T-ginc.**  Total: the opened rule of `OpenedAlloc.GDef` goes to the added rule, with the same
premise in the frozen fragment. -/

mutual
def gincl {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} :
    GTy G Δ t T → STyo G Δ t T
  | .ty_var h => .ty_var h
  | .ty_all_intro d => .ty_all_intro (gincl d)
  | .ty_all_elim d₁ d₂ => .ty_all_elim (gincl d₁) (gincl d₂)
  | .ty_new_intro d => .ty_new_intro (ginclDefs d)
  | .ty_new_elim d => .ty_new_elim (gincl d)
  | .ty_rcd_intro d => .ty_rcd_intro (gincl d)
  | .ty_let d₁ d₂ => .ty_let (gincl d₁) (gincl d₂)
  | .ty_sngl d₁ d₂ => .ty_sngl (gincl d₁) (gincl d₂)
  | .ty_path_elim d₁ d₂ => .ty_path_elim (gincl d₁) (gincl d₂)
  | .ty_rec_intro d => .ty_rec_intro (gincl d)
  | .ty_rec_elim d => .ty_rec_elim (gincl d)
  | .ty_and_intro d₁ d₂ => .ty_and_intro (gincl d₁) (gincl d₂)
  | .ty_sub d c => .ty_sub (gincl d) (ginclSub c)
  | .ty_claim h => .ty_claim h
  | .ty_let_tree M dds dtree du => .ty_let_tree M (ginclDefs dds) dtree (gincl du)
def ginclDef {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {d : Def s} {D : Dec s} :
    GDef G Δ r d D → SDefo G Δ r d D
  | .ty_def_typ => .ty_def_typ
  | .ty_def_all d => .ty_def_all (gincl d)
  | .ty_def_open ht d => .ty_def_open ht d
  | .ty_def_path d => .ty_def_path (gincl d)
  | .ty_def_new_fresh ht d => .ty_def_new_fresh ht (ginclDefs d)
def ginclDefs {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s} :
    GDefs G Δ r ds T → SDefso G Δ r ds T
  | .ty_defs_one d => .ty_defs_one (ginclDef d)
  | .ty_defs_cons d₁ d₂ h => .ty_defs_cons (ginclDefs d₁) (ginclDef d₂) h
def ginclSub {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} :
    GSub G Δ S T → SSubo G Δ S T
  | .subtyp_top => .subtyp_top
  | .subtyp_bot => .subtyp_bot
  | .subtyp_refl => .subtyp_refl
  | .subtyp_trans c₁ c₂ => .subtyp_trans (ginclSub c₁) (ginclSub c₂)
  | .subtyp_and11 => .subtyp_and11
  | .subtyp_and12 => .subtyp_and12
  | .subtyp_and2 c₁ c₂ => .subtyp_and2 (ginclSub c₁) (ginclSub c₂)
  | .subtyp_fld c => .subtyp_fld (ginclSub c)
  | .subtyp_typ c₁ c₂ => .subtyp_typ (ginclSub c₁) (ginclSub c₂)
  | .subtyp_sngl_pq d₁ d₂ r => .subtyp_sngl_pq (gincl d₁) (gincl d₂) r
  | .subtyp_sngl_qp d₁ d₂ r => .subtyp_sngl_qp (gincl d₁) (gincl d₂) r
  | .subtyp_sel2 d => .subtyp_sel2 (gincl d)
  | .subtyp_sel1 d => .subtyp_sel1 (gincl d)
  | .subtyp_all c₁ c₂ => .subtyp_all (ginclSub c₁) (ginclSub c₂)
  | .subtyp_mu d => .subtyp_mu d
end

/-! ## The frozen fragment -/

/-- The fragment, by the accepted `OpenedAlloc.ginc`. -/
def fincl {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} (d : FTy G Δ t T) :
    STyo G Δ t T := gincl (OpenedAlloc.ginc d)
def finclDef {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {d : Def s} {D : Dec s}
    (h : FDef G Δ r d D) : SDefo G Δ r d D := ginclDef (OpenedAlloc.gincDef h)
def finclDefs {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s}
    (h : FDefs G Δ r ds T) : SDefso G Δ r ds T := ginclDefs (OpenedAlloc.gincDefs h)
def finclSub {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} (h : FSub G Δ S T) :
    SSubo G Δ S T := ginclSub (OpenedAlloc.gincSub h)

end CovOpen

import EmptyObj.Source

/-!
# The candidate target and the candidate marked family (GDOT-78)

**Generated.**  Sections 1 and 2 of the reviewed query file
`notes-gdot/empty-object-query/EmptyCandidate.lean` (sha256
b1b8a86039513384d8c88e1f138578f1391cae924dccd44f53f28ff0b1ae3f8a), unchanged, with its namespace and `open` lines.

* `STye`, `SDefe`, `SDefse`, `SSube`: the mutual block of the accepted `CovOpen/Target.lean`
  with the names replaced and **one constructor added**, `SDefse.ty_defs_nil`.  `eincl` and its
  three companions: every derivation of `STyo` is a derivation here.
* `F1e`, `Memse`, `F1etop`: the mutual block of the accepted `CovOpen/Marked.lean` with the names
  replaced and **one constructor added**, `F1e.objEmpty`.  Forgetting into the transcribed gDOT
  rules; the images; `inclE`, `inclEM`: every derivation of `F1o` is a derivation here, with the
  same image.
-/

namespace EmptyC

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl Conf Reds NormForm
  PathSafe Store)
open CoPDotProbe (PRel)
open CoPDotAnn
open CoPDotEval (SealTab)
open CoPDotMach
open CoPDotBridge
open SealPaths
open SealStore
open SealSource
open OpenedRec (FTy FSub FDef FDefs)
open RuleAudit
open Coverage
open CovAnd
open CovOpen
open Fig2Q.Module
open Fig2Q.Figure2
open Fig2C
open EmptyQ

/-! ## 1. The candidate target -/

mutual
/-- `Γ; Δ ⊢ t : T`. -/
inductive STye : Ctx s → SCl s → Tm s → Ty s → Type where
  | ty_var : G.lookup x = T → STye G Δ (.path (.var x)) T
  | ty_all_intro : STye (G.cons S) Δ.lift t U → STye G Δ (.val (.lam S t)) (.all S U)
  | ty_all_elim : STye G Δ (.path p) (.all S T) → STye G Δ (.path q) S →
      STye G Δ (.app p q) (T.substPath q)
  /-- An unsealed literal: its self has no claim. -/
  | ty_new_intro : SDefse (G.consSelf T) Δ.lift (.var .here) ds T →
      STye G Δ (.val (.new T ds)) (.mu T)
  | ty_new_elim : STye G Δ (.path p) (.rcd (.trm a T)) → STye G Δ (.path (p.sel a)) T
  | ty_rcd_intro : STye G Δ (.path (p.sel a)) T → STye G Δ (.path p) (.rcd (.trm a T))
  /-- The ordinary `let`: the bound variable has no claim, whatever the initializer. -/
  | ty_let : STye G Δ t T → STye (G.cons T) Δ.lift u U.weaken → STye G Δ (.lett t u) U
  | ty_sngl : STye G Δ (.path p) (.sngl q) → STye G Δ (.path q) T → STye G Δ (.path p) T
  | ty_path_elim : STye G Δ (.path p) (.sngl q) → STye G Δ (.path (q.sel a)) T →
      STye G Δ (.path (p.sel a)) (.sngl (q.sel a))
  | ty_rec_intro : STye G Δ (.path p) (T.substPath p) → STye G Δ (.path p) (.mu T)
  | ty_rec_elim : STye G Δ (.path p) (.mu T) → STye G Δ (.path p) (T.substPath p)
  | ty_and_intro : STye G Δ (.path p) T → STye G Δ (.path p) U → STye G Δ (.path p) (.and T U)
  | ty_sub : STye G Δ t T → SSube G Δ T U → STye G Δ t U
  /-- **S-Claim** (GDOT-17: at a path): an anchor path has the member bounds that the environment
  records for it. -/
  | ty_claim : Δ l A = some (L, U) → STye G Δ (.path l) (.rcd (.typ A L U))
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
      SDefse (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T →
      TreeTy s.length G Δ T ds M →
      STye (G.cons (.mu T)) (Δ.cons (claims M.flat)) u U.weaken →
      STye G Δ (.lett (.val (.new T ds)) u) U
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
  (`STye.ty_new_tree` below). -/
  | ty_new_pub (M : STree s) :
      SDefse (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T →
      TreeTy s.length G Δ T ds M →
      STye (G.cons (.mu T)) (Δ.cons (claims M.flat)) (.path (.var .here)) V.weaken →
      STye G Δ (.val (.new T ds)) V
/-- `Γ; Δ ⊢[r] d : D`. -/
inductive SDefe : Ctx s → SCl s → Path s → Def s → Dec s → Type where
  | ty_def_typ : SDefe G Δ r (.typ A T) (.typ A T T)
  | ty_def_all : STye G Δ (.val (.lam T t)) (.all U V) →
      SDefe G Δ r (.trm b (.defv (.lam T t))) (.trm b (.all U V))
  /-- A nested literal, opened, as in pDOT: its opened body is typed **by the pDOT rules**.  This
  rule is kept for the embedding of pDOT derivations.  The new rules inside a nested literal go
  through `ty_def_new_fresh`. -/
  | ty_def_new : (Ty.mu T).tight = true →
      DefsTy G (r.sel b) (ds.substPath (r.sel b)) (T.substPath (r.sel b)) →
      SDefe G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
  | ty_def_path : STye G Δ (.path q) T → SDefe G Δ r (.trm b (.defp q)) (.trm b (.sngl q))
  /-- **A nested literal, un-opened** (GDOT-9): its body is typed under a fresh self at the
  precise type `T`, by the extended rules, as `ty_new_intro` types a root literal.  The nested
  self has no claim; the claims of the enclosing scope are kept through the lift.  The body may
  use claims and may contain sealed `let`s, at any depth. -/
  | ty_def_new_fresh : (Ty.mu T).tight = true →
      SDefse (G.consSelf T) Δ.lift (.var .here) ds T →
      SDefe G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
  /-- **The added rule** (GDOT-73): a stored literal, opened, with its opened body typed **in
  the frozen fragment** `OpenedRec.FDefs`.  It is the constructor
  `OpenedAlloc.GDef.ty_def_open`, in this judgment. -/
  | ty_def_open : (Ty.mu T).tight = true →
      FDefs G Δ (r.sel b) (ds.substPath (r.sel b)) (T.substPath (r.sel b)) →
      SDefe G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
/-- `Γ; Δ ⊢[r] ds :: T`. -/
inductive SDefse : Ctx s → SCl s → Path s → Defs s → Ty s → Type where
  /-- **The added rule** (GDOT-77, candidate): the empty list of definitions, at `⊤`.  The
  artifact's `iD_Nil`.  The pinned pDOT judgment `DefsTy`, the accepted `SDefs` and `SDefso` and
  the frozen fragment `FDefs` have no such rule. -/
  | ty_defs_nil : SDefse G Δ r .nil .top
  | ty_defs_one : SDefe G Δ r d D → SDefse G Δ r (.cons .nil d) (.rcd D)
  | ty_defs_cons : SDefse G Δ r ds T → SDefe G Δ r d D → ds.hasnt d.label →
      SDefse G Δ r (.cons ds d) (.and T (.rcd D))
/-- `Γ; Δ ⊢ S <: T`. -/
inductive SSube : Ctx s → SCl s → Ty s → Ty s → Type where
  | subtyp_top : SSube G Δ T .top
  | subtyp_bot : SSube G Δ .bot T
  | subtyp_refl : SSube G Δ T T
  | subtyp_trans : SSube G Δ S T → SSube G Δ T U → SSube G Δ S U
  | subtyp_and11 : SSube G Δ (.and T U) T
  | subtyp_and12 : SSube G Δ (.and T U) U
  | subtyp_and2 : SSube G Δ S T → SSube G Δ S U → SSube G Δ S (.and T U)
  | subtyp_fld : SSube G Δ T U → SSube G Δ (.rcd (.trm a T)) (.rcd (.trm a U))
  | subtyp_typ : SSube G Δ S₂ S₁ → SSube G Δ T₁ T₂ →
      SSube G Δ (.rcd (.typ A S₁ T₁)) (.rcd (.typ A S₂ T₂))
  | subtyp_sngl_pq : STye G Δ (.path p) (.sngl q) → STye G Δ (.path q) U → Repl p q T T' →
      SSube G Δ T T'
  | subtyp_sngl_qp : STye G Δ (.path p) (.sngl q) → STye G Δ (.path q) U → Repl q p T T' →
      SSube G Δ T T'
  | subtyp_sel2 : STye G Δ (.path p) (.rcd (.typ A S T)) → SSube G Δ S (.sel p A)
  | subtyp_sel1 : STye G Δ (.path p) (.rcd (.typ A S T)) → SSube G Δ (.sel p A) T
  | subtyp_all : SSube G Δ S₂ S₁ → SSube (G.cons S₂) Δ.lift T₁ T₂ →
      SSube G Δ (.all S₁ T₁) (.all S₂ T₂)
  /-- **S-Mu** (GDOT-10): subtyping between recursive types.  The bodies are compared under the
  self at the precise source body, in avoiding mode at the set of that self alone: the
  derivation does not read the self as evidence.  The self has no claim; older claims are kept
  through the lift. -/
  | subtyp_mu : NSub (G.consSelf T) Δ.lift Av.none.self T U → SSube G Δ (.mu T) (.mu U)
end

/-! ### Every derivation of the frozen target is a derivation here

Total, constructor to constructor; no predicate on the derivation. -/

mutual
def eincl {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} :
    STyo G Δ t T → STye G Δ t T
  | .ty_var h => .ty_var h
  | .ty_all_intro d => .ty_all_intro (eincl d)
  | .ty_all_elim d₁ d₂ => .ty_all_elim (eincl d₁) (eincl d₂)
  | .ty_new_intro d => .ty_new_intro (einclDefs d)
  | .ty_new_elim d => .ty_new_elim (eincl d)
  | .ty_rcd_intro d => .ty_rcd_intro (eincl d)
  | .ty_let d₁ d₂ => .ty_let (eincl d₁) (eincl d₂)
  | .ty_sngl d₁ d₂ => .ty_sngl (eincl d₁) (eincl d₂)
  | .ty_path_elim d₁ d₂ => .ty_path_elim (eincl d₁) (eincl d₂)
  | .ty_rec_intro d => .ty_rec_intro (eincl d)
  | .ty_rec_elim d => .ty_rec_elim (eincl d)
  | .ty_and_intro d₁ d₂ => .ty_and_intro (eincl d₁) (eincl d₂)
  | .ty_sub d c => .ty_sub (eincl d) (einclSub c)
  | .ty_claim h => .ty_claim h
  | .ty_let_tree M dds dtree du => .ty_let_tree M (einclDefs dds) dtree (eincl du)
  | .ty_new_pub M dds dtree dp => .ty_new_pub M (einclDefs dds) dtree (eincl dp)
def einclDef {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {d : Def s} {D : Dec s} :
    SDefo G Δ r d D → SDefe G Δ r d D
  | .ty_def_typ => .ty_def_typ
  | .ty_def_all d => .ty_def_all (eincl d)
  | .ty_def_new ht d => .ty_def_new ht d
  | .ty_def_path d => .ty_def_path (eincl d)
  | .ty_def_new_fresh ht d => .ty_def_new_fresh ht (einclDefs d)
  | .ty_def_open ht d => .ty_def_open ht d
def einclDefs {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s} :
    SDefso G Δ r ds T → SDefse G Δ r ds T
  | .ty_defs_one d => .ty_defs_one (einclDef d)
  | .ty_defs_cons d₁ d₂ h => .ty_defs_cons (einclDefs d₁) (einclDef d₂) h
def einclSub {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} :
    SSubo G Δ S T → SSube G Δ S T
  | .subtyp_top => .subtyp_top
  | .subtyp_bot => .subtyp_bot
  | .subtyp_refl => .subtyp_refl
  | .subtyp_trans c₁ c₂ => .subtyp_trans (einclSub c₁) (einclSub c₂)
  | .subtyp_and11 => .subtyp_and11
  | .subtyp_and12 => .subtyp_and12
  | .subtyp_and2 c₁ c₂ => .subtyp_and2 (einclSub c₁) (einclSub c₂)
  | .subtyp_fld c => .subtyp_fld (einclSub c)
  | .subtyp_typ c₁ c₂ => .subtyp_typ (einclSub c₁) (einclSub c₂)
  | .subtyp_sngl_pq d₁ d₂ r => .subtyp_sngl_pq (eincl d₁) (eincl d₂) r
  | .subtyp_sngl_qp d₁ d₂ r => .subtyp_sngl_qp (eincl d₁) (eincl d₂) r
  | .subtyp_sel2 d => .subtyp_sel2 (eincl d)
  | .subtyp_sel1 d => .subtyp_sel1 (eincl d)
  | .subtyp_all c₁ c₂ => .subtyp_all (einclSub c₁) (einclSub c₂)
  | .subtyp_mu d => .subtyp_mu d
end

/-! ## 2. The candidate marked family -/

mutual
/-- **The marked term judgment `F1e`**, at `(Γ, u, Θ)`. -/
inductive F1e : {s : Sig} → GCtx s → Av s → GCl s → GTm s → GTy s → Type where
  /-- `iT_Path`. -/
  | path : OPa Γ u Θ p T 0 → F1e Γ u Θ (path2tm p) T
  /-- `iT_All_E_p`. -/
  | appP : F1e Γ u Θ e₁ (.all T₁ T₂) → OPa Γ u Θ p₂ T₁ 0 →
      F1e Γ u Θ (.app e₁ (path2tm p₂)) (T₂.substPath p₂)
  /-- `iT_All_E`. -/
  | app : F1e Γ u Θ e₁ (.all T₁ T₂.weaken) → F1e Γ u Θ e₂ T₁ → F1e Γ u Θ (.app e₁ e₂) T₂
  /-- `iT_Obj_E`. -/
  | proj : F1e Γ u Θ e (.rcd (.trm l T)) → F1e Γ u Θ (.proj e l) T
  /-- `iT_All_I_Strong`. -/
  | lam : CtxStrip Γ Γ' → F1e (Γ'.cons T₁) u.lift Θ.lift e T₂ →
      F1e Γ u Θ (.tv (.abs e)) (.all T₁ T₂)
  /-- `iT_ISub`. -/
  | sub : OSa Γ u Θ 0 T₁ T₂ → F1e Γ u Θ e T₁ → F1e Γ u Θ e T₂
  /-- `iT_Skip`. -/
  | skip : F1e Γ u Θ e (.later T) → F1e Γ u Θ (.skip e) T
  /-- A **root object**: `iT_Obj_I`, then `iT_ISub` with a subsumption in O⁺.  In its
  definitions its self is unreadable (`u.self`); in the bodies of its functions it is readable
  (`u.lift`); the anchors of its tree are added for both kinds of premise. -/
  | obj {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {l : Label} {d : GDm (s,x)}
      {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)}
      {V : GTy s} :
      Memse s.length (Γ.consSelf (.later T)) u.self u.lift
        (Θ.cons (GTree.anch (.node I ks))) (Θ.cons (GTree.anch (.node I ks)))
        (.cons l d ds) T I ks →
      OSpa Γ u Θ 0 (.mu T) V → F1e Γ u Θ (.tv (.obj (.cons l d ds))) V
  /-- Mark (m2), **let**: `iT_All_E` over `iT_All_I_Strong`. -/
  | lett : CtxStrip Γ Γ' → F1e (Γ'.cons T₁) u.lift Θ.lift b T₂.weaken → F1e Γ u Θ e₂ T₁ →
      F1e Γ u Θ (.app (.tv (.abs b)) e₂) T₂
  /-- Mark (m2), **let of a root object**: `iT_All_E` over `iT_All_I_Strong` and `iT_Obj_I`.
  The body has the anchors of the object at the bound variable. -/
  | letobj {s : Sig} {Γ Γ' : GCtx s} {u : Av s} {Θ : GCl s} {l : Label} {d : GDm (s,x)}
      {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)}
      {b : GTm (s,x)} {T₂ : GTy s} :
      Memse s.length (Γ.consSelf (.later T)) u.self u.lift
        (Θ.cons (GTree.anch (.node I ks))) (Θ.cons (GTree.anch (.node I ks)))
        (.cons l d ds) T I ks →
      CtxStrip Γ Γ' →
      F1e (Γ'.cons (.mu T)) u.lift (Θ.cons (GTree.anch (.node I ks))) b T₂.weaken →
      F1e Γ u Θ (.app (.tv (.abs b)) (.tv (.obj (.cons l d ds)))) T₂
  /-- **The added rule** (GDOT-77, candidate): **the empty object, as a term**: `iT_Obj_I` over
  `iD_Nil`, then `iT_ISub` with a subsumption in the frozen class O⁺.  Its declared body is `⊤`.
  It has no member, no self to read, no sealing and no anchor. -/
  | objEmpty {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {V : GTy s} :
      OSpa Γ u Θ 0 (.mu .top) V → F1e Γ u Θ (.tv (.obj .nil)) V
/-- **The object discipline**: the definitions of an object, in the scope `t` of its self.
`n` is the level of the root self; `ud`, `ub` are unreadable in the definitions and in the
function bodies; `ΘO` are the anchors of ordinary premises and `ΘJ` those of the bounds of
sealed members.  `I` and `ks` are generated: the sealed members of this list and the sealings
of the objects stored by it. -/
inductive Memse : {t : Sig} → Nat → GCtx t → Av t → Av t → GCl t → GCl t → GDms t → GTy t →
    List (GDecl t) → GTrees t → Type where
  /-- `iD_Nil`: the empty tail. -/
  | nil : Memse n Γ ud ub ΘO ΘJ .nil .top [] .nil
  /-- `iD_Cons` over `iD_Typ_Abs`, the member **sealed** (mark m1): both premises in J. -/
  | sealed : JS n ΘJ Γ 0 L (.later V) → JS n ΘJ Γ 0 (.later V) U →
      Memse n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt A →
      Memse n Γ ud ub ΘO ΘJ (.cons A (.tysyn V) ds) (.and (.rcd (.typ A L U)) T)
        (⟨A, V, L, U⟩ :: I) ks
  /-- `iD_Cons` over `iD_Typ_Abs`, the member **plain** (mark m1): both premises in O. -/
  | plain : OSa Γ ud ΘO 0 L (.later V) → OSa Γ ud ΘO 0 (.later V) U →
      Memse n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt A →
      Memse n Γ ud ub ΘO ΘJ (.cons A (.tysyn V) ds) (.and (.rcd (.typ A L U)) T) I ks
  /-- A function member: `iD_Val`, `iT_ISub`, `iT_All_I_Strong`.  The body is at `ub`. -/
  | fn : CtxStrip Γ Γ' → F1e (Γ'.cons T₁) ub.lift ΘO.lift e T₂ → OSa Γ ud ΘO 0 (.all T₁ T₂) F →
      Memse n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt a →
      Memse n Γ ud ub ΘO ΘJ (.cons a (.fn e) ds) (.and (.rcd (.trm a F)) T) I ks
  /-- A **stored object**: `iD_Val`, `iT_ISub` with a subsumption in O⁺, `iT_Obj_I`.  In its
  own definitions its self is unreadable; in its function bodies it is unreadable when its
  subtree has a sealed member (`keep`); ordinary premises get no anchor at its self; the
  bounds of its sealed members get the anchors of its subtree at its self. -/
  | stored {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {l' : Label}
      {d' : GDm (t,x)} {ds' : GDms (t,x)} {T' : GTy (t,x)} {I' : List (GDecl (t,x))}
      {ks' : GTrees (t,x)} {T'' : GTy t} {ds : GDms t} {T : GTy t} {I : List (GDecl t)}
      {ks : GTrees t} {b : Label} :
      Memse n (Γ.consSelf (.later T')) ud.self (keep (GTree.sealed (.node I' ks')) ub) ΘO.lift
        (ΘJ.cons (GTree.anch (.node I' ks'))) (.cons l' d' ds') T' I' ks' →
      OSpa Γ ud ΘO 0 (.mu T') T'' →
      Memse n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt b →
      Memse n Γ ud ub ΘO ΘJ (.cons b (.ob (.cons l' d' ds')) ds) (.and (.rcd (.trm b T'')) T) I
        (ks.cons b (.node I' ks'))
  /-- A path member: `iD_Path`, `iD_Path_Sub`. -/
  | pathm : OPa Γ ud ΘO p T₀ 0 → OSa Γ ud ΘO 0 T₀ Tx →
      Memse n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt a →
      Memse n Γ ud ub ΘO ΘJ (.cons a (.pt p) ds) (.and (.rcd (.trm a Tx)) T) I ks
  /-- **The added rule** (GDOT-73): **an opened object**, `iD_Cons` over `iD_Path_Sub` over
  `iD_Val_New`.  The scope is not empty and `z`, its newest variable, is the self of the
  enclosing object.  The self `w` of the stored object is declared at `▷T'` **and at the
  singleton of `z.b`**.  Its definitions are in the inner family `IMems`, with `w` opened at
  `z.b`; `w` is unreadable in the definitions and readable in the function bodies.  **The
  child is not empty.**  The subsumption is in the frozen class O⁺.  No node is added to the
  sealing: `I` and `ks` are those of the tail. -/
  | opened {t : Sig} {n : Nat} {Γ : GCtx (t,x)} {ud ub : Av (t,x)} {ΘO ΘJ : GCl (t,x)}
      {l' : Label} {d' : GDm ((t,x),x)} {ds' : GDms ((t,x),x)} {T' : GTy ((t,x),x)}
      {T'' : GTy (t,x)} {ds : GDms (t,x)} {T : GTy (t,x)} {I : List (GDecl (t,x))}
      {ks : GTrees (t,x)} {b : Label} :
      IMems (Γ.consSelf (.and (.later T') (.sngl ((Path.var (.there .here)).sel b))))
        ud.self ub.lift ΘO.lift (Op.none.opened ((Path.var .here).sel b))
        (.cons l' d' ds') T' →
      OSpa Γ ud ΘO 0 (.mu T') T'' →
      Memse n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt b →
      Memse n Γ ud ub ΘO ΘJ (.cons b (.ob (.cons l' d' ds')) ds) (.and (.rcd (.trm b T'')) T)
        I ks
end

/-- A **top-level** `F1e` derivation: every variable readable, no anchor. -/
abbrev F1etop {s : Sig} (Γ : GCtx s) (e : GTm s) (T : GTy s) : Type := F1e Γ Av.none GCl.empty e T

/-! ### Forgetting the marks

Every derivation of the candidate family is a derivation of the transcribed gDOT rules, of the
same sequent.  The added rule forgets to `iT_ISub` over `iT_Obj_I` over **`iD_Nil`**. -/

mutual
/-- **Every `F1e` derivation is a transcribed derivation of the same sequent**, in the extended
transcription.  The cases are those of the accepted `F1a.forget`, with the accepted forgetting
maps of the reused families composed with the raw inclusion. -/
def F1e.forget {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    F1e Γ u Θ e T → GTypo Γ e T
  | .path d => .iT_Path (rawPath d.forget)
  | .appP d₁ d₂ => .iT_All_E_p d₁.forget (rawPath d₂.forget)
  | .app d₁ d₂ => .iT_All_E d₁.forget d₂.forget
  | .proj d => .iT_Obj_E d.forget
  | .lam h d => .iT_All_I_Strong h d.forget
  | .sub c d => .iT_ISub (rawSub c.forget) d.forget
  | .skip d => .iT_Skip d.forget
  | .obj m c => .iT_ISub (rawSub c.forget) (.iT_Obj_I m.forget)
  | .objEmpty c => .iT_ISub (rawSub c.forget) (.iT_Obj_I .iD_Nil)
  | .lett h db d₂ => .iT_All_E (.iT_All_I_Strong h db.forget) d₂.forget
  | .letobj m h db => .iT_All_E (.iT_All_I_Strong h db.forget) (.iT_Obj_I m.forget)
def Memse.forget {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    Memse n Γ ud ub ΘO ΘJ ds T I ks → GDmsTyo Γ ds T
  | .nil => .iD_Nil
  | .sealed c₁ c₂ m h =>
      .iD_Cons (.iD_Typ_Abs (rawSub c₁.forget) (rawSub c₂.forget)) m.forget h
  | .plain c₁ c₂ m h =>
      .iD_Cons (.iD_Typ_Abs (rawSub c₁.forget) (rawSub c₂.forget)) m.forget h
  | .fn hs db c m h =>
      .iD_Cons (.iD_Val_fn (.iT_ISub (rawSub c.forget) (.iT_All_I_Strong hs db.forget)))
        m.forget h
  | .stored m' c m h =>
      .iD_Cons (.iD_Val_ob (.iT_ISub (rawSub c.forget) (.iT_Obj_I m'.forget))) m.forget h
  | .pathm d c m h =>
      .iD_Cons (.iD_Path_Sub (rawSub c.forget) (.iD_Path (rawPath d.forget))) m.forget h
  | .opened m' c m h =>
      .iD_Cons (.iD_Path_Sub (rawSub c.forget) (.iD_Val_New m'.forget)) m.forget h
end

/-! ## Terms and objects -/

/-- **The precise declarations** of the members of an object, in the order of its list. -/
def Memse.decs {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    Memse n Γ ud ub ΘO ΘJ ds T I ks → List (Dec t)
  | .nil => []
  | .sealed (A := A) (V := V) _ _ m _ => .typ A V.erase V.erase :: m.decs
  | .plain (A := A) (V := V) _ _ m _ => .typ A V.erase V.erase :: m.decs
  | .fn (a := a) (T₁ := T₁) (T₂ := T₂) _ _ _ m _ => .trm a (.all T₁.erase T₂.erase) :: m.decs
  | .stored (b := b) m' _ m _ => .trm b (.mu (andL m'.decs)) :: m.decs
  | .opened (b := b) m' _ m _ => .trm b (.mu (andL m'.decs)) :: m.decs
  | .pathm (a := a) (p := p) _ _ m _ => .trm a (.sngl p) :: m.decs

/-- **The precise body** `T_p` of an object. -/
def Memse.prec {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} (m : Memse n Γ ud ub ΘO ΘJ ds T I ks) :
    Ty t := andL m.decs

/-! ## The image -/

mutual
/-- **The image `⟦D⟧`** of a marked derivation: a term of the pinned syntax. -/
def F1e.img {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    F1e Γ u Θ e T → Tm s
  | .path (p := p) _ => .path p
  | .appP (p₂ := p₂) d₁ _ => App d₁.img (.path p₂)
  | .app d₁ d₂ => App d₁.img d₂.img
  | .proj (l := l) d => Proj d.img l
  | .lam (T₁ := T₁) _ d => .val (.lam T₁.erase d.img)
  | .sub _ d => d.img
  | .skip d => d.img
  | .obj m _ => .val (.new m.prec (toDefs m.defs))
  | .objEmpty _ => .val (.new .top .nil)
  | .lett _ db d₂ => .lett d₂.img db.img
  | .letobj m _ db => .lett (.val (.new m.prec (toDefs m.defs))) db.img
/-- **The definitions `ds°`** of an object, in the order of its list. -/
def Memse.defs {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    Memse n Γ ud ub ΘO ΘJ ds T I ks → List (Def t)
  | .nil => []
  | .sealed (A := A) (V := V) _ _ m _ => .typ A V.erase :: m.defs
  | .plain (A := A) (V := V) _ _ m _ => .typ A V.erase :: m.defs
  | .fn (a := a) (T₁ := T₁) _ db _ m _ => .trm a (.defv (.lam T₁.erase db.img)) :: m.defs
  | .stored (b := b) m' _ m _ => .trm b (.defv (.new m'.prec (toDefs m'.defs))) :: m.defs
  | .opened (b := b) m' _ m _ => .trm b (.defv (.new m'.prec (toDefs m'.defs))) :: m.defs
  | .pathm (a := a) (p := p) _ _ m _ => .trm a (.defp p) :: m.defs
end

/-- The literal that is the image of an object. -/
def Memse.lit {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {ΘO ΘJ : GCl (s,x)}
    {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)}
    (m : Memse n Γ ud ub ΘO ΘJ ds T I ks) : Val s := .new m.prec (toDefs m.defs)

/-! ## Trees -/

/-- The sealing of an object: the tree of the generated indices of its definition list. -/
def Memse.tree {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {ΘO ΘJ : GCl (s,x)}
    {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)}
    (_ : Memse n Γ ud ub ΘO ΘJ ds T I ks) : GTree s := .node I ks

/-- **The interface tree `M`** of the target for an object: the erasure of its sealing. -/
def Memse.itree {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {ΘO ΘJ : GCl (s,x)}
    {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)}
    (m : Memse n Γ ud ub ΘO ΘJ ds T I ks) : STree s := m.tree.erase


/-! ## The inclusion -/

mutual
/-- **S-incl**, terms. -/
def inclE {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    F1o Γ u Θ e T → F1e Γ u Θ e T
  | .path d => .path d
  | .appP d₁ d₂ => .appP (inclE d₁) d₂
  | .app d₁ d₂ => .app (inclE d₁) (inclE d₂)
  | .proj d => .proj (inclE d)
  | .lam h d => .lam h (inclE d)
  | .sub c d => .sub c (inclE d)
  | .skip d => .skip (inclE d)
  | .obj m c => .obj (inclEM m) c
  | .lett h db d₂ => .lett h (inclE db) (inclE d₂)
  | .letobj m h db => .letobj (inclEM m) h (inclE db)
/-- **S-incl**, members. -/
def inclEM {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    Memso n Γ ud ub ΘO ΘJ ds T I ks → Memse n Γ ud ub ΘO ΘJ ds T I ks
  | .nil => .nil
  | .sealed c₁ c₂ m h => .sealed c₁ c₂ (inclEM m) h
  | .plain c₁ c₂ m h => .plain c₁ c₂ (inclEM m) h
  | .fn hs db c m h => .fn hs (inclE db) c (inclEM m) h
  | .stored m' c m h => .stored (inclEM m') c (inclEM m) h
  | .pathm d c m h => .pathm d c (inclEM m) h
  | .opened m' c m h => .opened m' c (inclEM m) h
end

/-- **S-incl**, top level. -/
def inclETop {s : Sig} {Γ : GCtx s} {e : GTm s} {T : GTy s} (D : F1otop Γ e T) : F1etop Γ e T :=
  inclE D


/-! ## The image is kept -/

mutual
/-- **The image of the transported derivation is the image of the given one.** -/
theorem inclE_img {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    (D : F1o Γ u Θ e T) → (inclE D).img = D.img
  | .path _ => rfl
  | .appP (p₂ := p₂) d₁ _ => congrArg (fun t => App t (.path p₂)) (inclE_img d₁)
  | .app d₁ d₂ => by
      show App (inclE d₁).img (inclE d₂).img = App d₁.img d₂.img
      rw [inclE_img d₁, inclE_img d₂]
  | .proj (l := l) d => congrArg (fun t => Proj t l) (inclE_img d)
  | .lam (T₁ := T₁) _ d => congrArg (fun t => Tm.val (.lam T₁.erase t)) (inclE_img d)
  | .sub _ d => inclE_img d
  | .skip d => inclE_img d
  | .obj m _ => by
      show Tm.val (.new (andL (inclEM m).decs) (toDefs (inclEM m).defs))
        = Tm.val (.new (andL m.decs) (toDefs m.defs))
      rw [(inclEM_img m).1, (inclEM_img m).2]
  | .lett _ db d₂ => by
      show Tm.lett (inclE d₂).img (inclE db).img = Tm.lett d₂.img db.img
      rw [inclE_img d₂, inclE_img db]
  | .letobj m _ db => by
      show Tm.lett (.val (.new (andL (inclEM m).decs) (toDefs (inclEM m).defs)))
          (inclE db).img
        = Tm.lett (.val (.new (andL m.decs) (toDefs m.defs))) db.img
      rw [(inclEM_img m).1, (inclEM_img m).2, inclE_img db]
/-- The precise declarations and the definitions of the transported object are those of the
given one. -/
theorem inclEM_img {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memso n Γ ud ub ΘO ΘJ ds T I ks) →
      (inclEM m).decs = m.decs ∧ (inclEM m).defs = m.defs
  | .nil => ⟨rfl, rfl⟩
  | .sealed (A := A) (V := V) _ _ m _ =>
      ⟨congrArg (List.cons (Dec.typ A V.erase V.erase)) (inclEM_img m).1,
        congrArg (List.cons (Def.typ A V.erase)) (inclEM_img m).2⟩
  | .plain (A := A) (V := V) _ _ m _ =>
      ⟨congrArg (List.cons (Dec.typ A V.erase V.erase)) (inclEM_img m).1,
        congrArg (List.cons (Def.typ A V.erase)) (inclEM_img m).2⟩
  | .fn (a := a) (T₁ := T₁) (T₂ := T₂) _ db _ m _ =>
      ⟨congrArg (List.cons (Dec.trm a (.all T₁.erase T₂.erase))) (inclEM_img m).1, by
        show Def.trm a (.defv (.lam T₁.erase (inclE db).img)) :: (inclEM m).defs
          = Def.trm a (.defv (.lam T₁.erase db.img)) :: m.defs
        rw [inclE_img db, (inclEM_img m).2]⟩
  | .stored (b := b) m' _ m _ =>
      ⟨by
        show Dec.trm b (.mu (andL (inclEM m').decs)) :: (inclEM m).decs
          = Dec.trm b (.mu (andL m'.decs)) :: m.decs
        rw [(inclEM_img m').1, (inclEM_img m).1], by
        show Def.trm b (.defv (.new (andL (inclEM m').decs) (toDefs (inclEM m').defs)))
            :: (inclEM m).defs
          = Def.trm b (.defv (.new (andL m'.decs) (toDefs m'.defs))) :: m.defs
        rw [(inclEM_img m').1, (inclEM_img m').2, (inclEM_img m).2]⟩
  | .pathm (a := a) (p := p) _ _ m _ =>
      ⟨congrArg (List.cons (Dec.trm a (.sngl p))) (inclEM_img m).1,
        congrArg (List.cons (Def.trm a (.defp p))) (inclEM_img m).2⟩
  | .opened (b := b) m' _ m _ =>
      ⟨congrArg (List.cons (Dec.trm b (.mu (andL m'.decs)))) (inclEM_img m).1,
        congrArg (List.cons (Def.trm b (.defv (.new m'.prec (toDefs m'.defs))))) (inclEM_img m).2⟩
end

/-- The image of a top-level derivation is kept. -/
theorem inclETop_img {s : Sig} {Γ : GCtx s} {e : GTm s} {T : GTy s} (D : F1otop Γ e T) :
    (inclETop D).img = D.img := inclE_img D

end EmptyC

import OpenedSubst.Instances

/-!
# An outer judgment with the allocation rule, around the fragment (GDOT-39, new)

Four judgments of their own, over the source syntax, the contexts and the claim environments of
the accepted source judgment:

```text
G; Δ ⊢G t : T          GTy          G; Δ ⊢G S <: T          GSub
G; Δ ⊢G[r] d : D       GDef         G; Δ ⊢G[r] ds :: T      GDefs
```

They are an **outer layer** around the fragment `FTy`, `FSub`, `FDef`, `FDefs` of GDOT-37
(`OpenedRec/Rules.lean`, accepted, unchanged).  The rules are those of the fragment, with their
side conditions and with their premises in the outer judgments, and two differences.

**1. The allocation rule** (`ty_let_tree`): the accepted rule of `STy` for a `let` of a literal
with an interface tree, with its definitions and its continuation in the outer judgments.

```text
M : STree s
G, z :ˢ T; Δ, claims(M) ⊢G[z] ds :: T          TreeTy s.length G Δ T ds M
G, x : μ(z. T); Δ, claims(M) ⊢G u : U
───────────────────────────────────────────────────────────────────────────── ty_let_tree
G; Δ ⊢G let x = ν(z : T) ds in u : U
```

`STree`, `TreeTy`, `KidsTy` and the justification mode are the accepted ones, unchanged; the
level of the allocation root is the length of the scope.  The tree is data of the derivation.
The source syntax is unchanged.  **This rule adds claims**: the definitions and the
continuation are typed with the claims of the tree at the new variable.

**2. The opened rule takes its premise in the frozen fragment** (`ty_def_open`):

```text
(μ(w. T)).tight        G; Δ ⊢F[r.b]  ds[w := r.b] :: T[w := r.b]          (OpenedRec.FDefs)
──────────────────────────────────────────────────────────────────────────── ty_def_open
G; Δ ⊢G[r]  { b = ν(w : T) ds }  :  { b : μ(w. T) }
```

Its premise is a derivation of `OpenedRec.FDefs`, not of `GDefs`.  Inside an opened premise the
claims of `Δ` are used freely, and the opened rule of the fragment is used again; **no tree is
introduced there**, because the fragment has no rule that does.  Everywhere else — in a function
body, in the body of an ordinary literal, in the body of a stored literal typed under a fresh
self (`ty_def_new_fresh`, whose premise is in `GDefs`), in an initializer, in a continuation —
the outer rules apply, the allocation rule among them.

There is no `ty_new_pub`.  Recursive subtyping keeps the accepted premise in avoiding mode.

**Inclusions.**

* `ginc`, `gincSub`, `gincDef`, `gincDefs`: **every derivation of the fragment is a derivation of
  the outer judgments.**  The opened rule of the fragment goes to the opened rule here with the
  same premise.
* `gpincl`, `gpinclDefs`: pDOT, through the accepted inclusion into the fragment.

Nothing is claimed about an inclusion of every derivation of the accepted source judgment, and
there is no translation of an outer derivation into the accepted source judgment.
-/

namespace OpenedAlloc

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl)
open SealSource
open OpenedRec

mutual
/-- `G; Δ ⊢G t : T`. -/
inductive GTy : Ctx s → SCl s → Tm s → Ty s → Type where
  | ty_var : G.lookup x = T → GTy G Δ (.path (.var x)) T
  | ty_all_intro : GTy (G.cons S) Δ.lift t U → GTy G Δ (.val (.lam S t)) (.all S U)
  | ty_all_elim : GTy G Δ (.path p) (.all S T) → GTy G Δ (.path q) S →
      GTy G Δ (.app p q) (T.substPath q)
  /-- An ordinary literal: its self has no claim. -/
  | ty_new_intro : GDefs (G.consSelf T) Δ.lift (.var .here) ds T →
      GTy G Δ (.val (.new T ds)) (.mu T)
  | ty_new_elim : GTy G Δ (.path p) (.rcd (.trm a T)) → GTy G Δ (.path (p.sel a)) T
  | ty_rcd_intro : GTy G Δ (.path (p.sel a)) T → GTy G Δ (.path p) (.rcd (.trm a T))
  /-- The ordinary `let`: the bound variable has no claim. -/
  | ty_let : GTy G Δ t T → GTy (G.cons T) Δ.lift u U.weaken → GTy G Δ (.lett t u) U
  | ty_sngl : GTy G Δ (.path p) (.sngl q) → GTy G Δ (.path q) T → GTy G Δ (.path p) T
  | ty_path_elim : GTy G Δ (.path p) (.sngl q) → GTy G Δ (.path (q.sel a)) T →
      GTy G Δ (.path (p.sel a)) (.sngl (q.sel a))
  | ty_rec_intro : GTy G Δ (.path p) (T.substPath p) → GTy G Δ (.path p) (.mu T)
  | ty_rec_elim : GTy G Δ (.path p) (.mu T) → GTy G Δ (.path p) (T.substPath p)
  | ty_and_intro : GTy G Δ (.path p) T → GTy G Δ (.path p) U → GTy G Δ (.path p) (.and T U)
  | ty_sub : GTy G Δ t T → GSub G Δ T U → GTy G Δ t U
  /-- The use of a claim of the environment. -/
  | ty_claim : Δ l A = some (L, U) → GTy G Δ (.path l) (.rcd (.typ A L U))
  /-- **The allocation rule**: a `let` of a literal with an interface tree.  The definitions and
  the continuation are typed in this judgment, with the claims of the tree. -/
  | ty_let_tree (M : STree s) :
      GDefs (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T →
      TreeTy s.length G Δ T ds M →
      GTy (G.cons (.mu T)) (Δ.cons (claims M.flat)) u U.weaken →
      GTy G Δ (.lett (.val (.new T ds)) u) U
/-- `G; Δ ⊢G[r] d : D`. -/
inductive GDef : Ctx s → SCl s → Path s → Def s → Dec s → Type where
  | ty_def_typ : GDef G Δ r (.typ A T) (.typ A T T)
  | ty_def_all : GTy G Δ (.val (.lam T t)) (.all U V) →
      GDef G Δ r (.trm b (.defv (.lam T t))) (.trm b (.all U V))
  /-- **A stored literal, opened**: its opened body is typed **in the fragment**. -/
  | ty_def_open : (Ty.mu T).tight = true →
      FDefs G Δ (r.sel b) (ds.substPath (r.sel b)) (T.substPath (r.sel b)) →
      GDef G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
  | ty_def_path : GTy G Δ (.path q) T → GDef G Δ r (.trm b (.defp q)) (.trm b (.sngl q))
  /-- A stored literal, un-opened: its body under a fresh self, in this judgment. -/
  | ty_def_new_fresh : (Ty.mu T).tight = true →
      GDefs (G.consSelf T) Δ.lift (.var .here) ds T →
      GDef G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
/-- `G; Δ ⊢G[r] ds :: T`. -/
inductive GDefs : Ctx s → SCl s → Path s → Defs s → Ty s → Type where
  | ty_defs_one : GDef G Δ r d D → GDefs G Δ r (.cons .nil d) (.rcd D)
  | ty_defs_cons : GDefs G Δ r ds T → GDef G Δ r d D → ds.hasnt d.label →
      GDefs G Δ r (.cons ds d) (.and T (.rcd D))
/-- `G; Δ ⊢G S <: T`. -/
inductive GSub : Ctx s → SCl s → Ty s → Ty s → Type where
  | subtyp_top : GSub G Δ T .top
  | subtyp_bot : GSub G Δ .bot T
  | subtyp_refl : GSub G Δ T T
  | subtyp_trans : GSub G Δ S T → GSub G Δ T U → GSub G Δ S U
  | subtyp_and11 : GSub G Δ (.and T U) T
  | subtyp_and12 : GSub G Δ (.and T U) U
  | subtyp_and2 : GSub G Δ S T → GSub G Δ S U → GSub G Δ S (.and T U)
  | subtyp_fld : GSub G Δ T U → GSub G Δ (.rcd (.trm a T)) (.rcd (.trm a U))
  | subtyp_typ : GSub G Δ S₂ S₁ → GSub G Δ T₁ T₂ →
      GSub G Δ (.rcd (.typ A S₁ T₁)) (.rcd (.typ A S₂ T₂))
  | subtyp_sngl_pq : GTy G Δ (.path p) (.sngl q) → GTy G Δ (.path q) U → Repl p q T T' →
      GSub G Δ T T'
  | subtyp_sngl_qp : GTy G Δ (.path p) (.sngl q) → GTy G Δ (.path q) U → Repl q p T T' →
      GSub G Δ T T'
  | subtyp_sel2 : GTy G Δ (.path p) (.rcd (.typ A S T)) → GSub G Δ S (.sel p A)
  | subtyp_sel1 : GTy G Δ (.path p) (.rcd (.typ A S T)) → GSub G Δ (.sel p A) T
  | subtyp_all : GSub G Δ S₂ S₁ → GSub (G.cons S₂) Δ.lift T₁ T₂ →
      GSub G Δ (.all S₁ T₁) (.all S₂ T₂)
  /-- Recursive types: the accepted premise in avoiding mode, unchanged. -/
  | subtyp_mu : NSub (G.consSelf T) Δ.lift Av.none.self T U → GSub G Δ (.mu T) (.mu U)
end

/-! ## The fragment is included -/

mutual
/-- **Every term typing of the fragment is a typing of the outer judgment.** -/
def ginc {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} : FTy G Δ t T → GTy G Δ t T
  | .ty_var h => .ty_var h
  | .ty_all_intro d => .ty_all_intro (ginc d)
  | .ty_all_elim d₁ d₂ => .ty_all_elim (ginc d₁) (ginc d₂)
  | .ty_new_intro d => .ty_new_intro (gincDefs d)
  | .ty_new_elim d => .ty_new_elim (ginc d)
  | .ty_rcd_intro d => .ty_rcd_intro (ginc d)
  | .ty_let d₁ d₂ => .ty_let (ginc d₁) (ginc d₂)
  | .ty_sngl d₁ d₂ => .ty_sngl (ginc d₁) (ginc d₂)
  | .ty_path_elim d₁ d₂ => .ty_path_elim (ginc d₁) (ginc d₂)
  | .ty_rec_intro d => .ty_rec_intro (ginc d)
  | .ty_rec_elim d => .ty_rec_elim (ginc d)
  | .ty_and_intro d₁ d₂ => .ty_and_intro (ginc d₁) (ginc d₂)
  | .ty_sub d c => .ty_sub (ginc d) (gincSub c)
  | .ty_claim e => .ty_claim e
def gincSub {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} : FSub G Δ S T → GSub G Δ S T
  | .subtyp_top => .subtyp_top
  | .subtyp_bot => .subtyp_bot
  | .subtyp_refl => .subtyp_refl
  | .subtyp_trans d₁ d₂ => .subtyp_trans (gincSub d₁) (gincSub d₂)
  | .subtyp_and11 => .subtyp_and11
  | .subtyp_and12 => .subtyp_and12
  | .subtyp_and2 d₁ d₂ => .subtyp_and2 (gincSub d₁) (gincSub d₂)
  | .subtyp_fld d => .subtyp_fld (gincSub d)
  | .subtyp_typ d₁ d₂ => .subtyp_typ (gincSub d₁) (gincSub d₂)
  | .subtyp_sngl_pq dp dq r => .subtyp_sngl_pq (ginc dp) (ginc dq) r
  | .subtyp_sngl_qp dp dq r => .subtyp_sngl_qp (ginc dp) (ginc dq) r
  | .subtyp_sel2 d => .subtyp_sel2 (ginc d)
  | .subtyp_sel1 d => .subtyp_sel1 (ginc d)
  | .subtyp_all d₁ d₂ => .subtyp_all (gincSub d₁) (gincSub d₂)
  | .subtyp_mu d => .subtyp_mu d
/-- The opened rule of the fragment goes to the opened rule of the outer judgment, with the same
premise. -/
def gincDef {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {dd : Def s} {D : Dec s} :
    FDef G Δ r dd D → GDef G Δ r dd D
  | .ty_def_typ => .ty_def_typ
  | .ty_def_all d => .ty_def_all (ginc d)
  | .ty_def_open ht d => .ty_def_open ht d
  | .ty_def_path d => .ty_def_path (ginc d)
  | .ty_def_new_fresh ht d => .ty_def_new_fresh ht (gincDefs d)
def gincDefs {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s} :
    FDefs G Δ r ds T → GDefs G Δ r ds T
  | .ty_defs_one d => .ty_defs_one (gincDef d)
  | .ty_defs_cons d₁ d₂ h => .ty_defs_cons (gincDefs d₁) (gincDef d₂) h
end

/-- **pDOT is included**, through the accepted inclusion into the fragment. -/
def gpincl {s : Sig} {G : Ctx s} {t : Tm s} {T : Ty s} (d : HasTy G t T) (Δ : SCl s) :
    GTy G Δ t T :=
  ginc (pincl d Δ)

/-- The same for definition lists. -/
def gpinclDefs {s : Sig} {G : Ctx s} {r : Path s} {ds : Defs s} {T : Ty s}
    (d : DefsTy G r ds T) (Δ : SCl s) : GDefs G Δ r ds T :=
  gincDefs (pinclDefs d Δ)

end OpenedAlloc

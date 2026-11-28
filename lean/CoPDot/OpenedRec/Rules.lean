import OpenedFragment.Instances

/-!
# The fragment as a judgment, with the opened rule recursive (GDOT-37, new)

Four judgments of their own, over the source syntax, the contexts and the claim environments of
the accepted source judgment (`SealSource/Rules.lean`, unchanged):

```text
G; Δ ⊢F t : T          FTy          G; Δ ⊢F S <: T          FSub
G; Δ ⊢F[r] d : D       FDef         G; Δ ⊢F[r] ds :: T      FDefs
```

**The rules** are the accepted rules of `STy`, `SSub`, `SDef`, `SDefs`, with their side
conditions, except:

* `ty_let_tree` and `ty_new_pub` are **absent**.  No rule of these judgments introduces a tree.
  The claim environment is changed only by the lift under a binder, so a claim of `Δ` is one
  that the surrounding context supplied.  `ty_claim` uses it.
* The opened rule for a stored literal **takes its premise in `FDefs`**:

```text
(μ(w. T)).tight        G; Δ ⊢F[r.b]  ds[w := r.b] :: T[w := r.b]
────────────────────────────────────────────────────────────────── ty_def_open
G; Δ ⊢F[r]  { b = ν(w : T) ds }  :  { b : μ(w. T) }
```

  The accepted rule `SDef.ty_def_new` has a pDOT derivation in that place, and the pilot rule of
  GDOT-35 an accepted `SDefs` derivation.  Here the premise is a derivation of the judgment that
  is being defined: it may use claims, and it may use `ty_def_open` again.  There is one opened
  rule; the accepted one is its case with a premise from pDOT (`pinclDef`).

Kept: the variable rule, functions, applications, ordinary literals (`ty_new_intro`), ordinary
lets, the path rules, subsumption, the use of a claim, the fresh-self rule for a nested literal
(`ty_def_new_fresh`), the two rules for definition lists, every subtyping rule.

**Recursive subtyping.**  `subtyp_mu` has the accepted premise, unchanged: a derivation of the
accepted avoiding judgment `NSub` under the self.  `NSub` and `NPath` are judgments about paths
and types.  They have no rule for a term or a definition, so they have no tree rule and no
opened rule, and nothing in them depends on which of the two source judgments is around them.
The rule is not strengthened, and there is no singleton rule.

**Inclusions.**

* `pincl`, `pinclSub`, `pinclDef`, `pinclDefs`: every derivation of the pinned pDOT judgments is
  a derivation here, in every claim environment.  The pDOT opened rule goes to `ty_def_open`,
  with its premise included by the recursion.
* `incl`, `inclSub`, `inclDef`, `inclDefs`: **every accepted derivation that satisfies the
  predicate of GDOT-36 is a derivation here.**  The accepted `ty_def_new`, whose premise is a
  pDOT derivation, goes to `ty_def_open` at the inclusion of that premise.  `inclPath`,
  `inclSub'`: for a path and for subtyping the predicate is automatic.

These are inclusions into the new judgments.  There is no translation back: a term typed here
need not have a typing in the accepted judgment in the same context (`OpenedRec/Examples.lean`).
-/

namespace OpenedRec

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl)
open SealSource
open OpenedFragment

mutual
/-- `G; Δ ⊢F t : T`. -/
inductive FTy : Ctx s → SCl s → Tm s → Ty s → Type where
  | ty_var : G.lookup x = T → FTy G Δ (.path (.var x)) T
  | ty_all_intro : FTy (G.cons S) Δ.lift t U → FTy G Δ (.val (.lam S t)) (.all S U)
  | ty_all_elim : FTy G Δ (.path p) (.all S T) → FTy G Δ (.path q) S →
      FTy G Δ (.app p q) (T.substPath q)
  /-- An ordinary literal: its self has no claim. -/
  | ty_new_intro : FDefs (G.consSelf T) Δ.lift (.var .here) ds T →
      FTy G Δ (.val (.new T ds)) (.mu T)
  | ty_new_elim : FTy G Δ (.path p) (.rcd (.trm a T)) → FTy G Δ (.path (p.sel a)) T
  | ty_rcd_intro : FTy G Δ (.path (p.sel a)) T → FTy G Δ (.path p) (.rcd (.trm a T))
  /-- The ordinary `let`: the bound variable has no claim. -/
  | ty_let : FTy G Δ t T → FTy (G.cons T) Δ.lift u U.weaken → FTy G Δ (.lett t u) U
  | ty_sngl : FTy G Δ (.path p) (.sngl q) → FTy G Δ (.path q) T → FTy G Δ (.path p) T
  | ty_path_elim : FTy G Δ (.path p) (.sngl q) → FTy G Δ (.path (q.sel a)) T →
      FTy G Δ (.path (p.sel a)) (.sngl (q.sel a))
  | ty_rec_intro : FTy G Δ (.path p) (T.substPath p) → FTy G Δ (.path p) (.mu T)
  | ty_rec_elim : FTy G Δ (.path p) (.mu T) → FTy G Δ (.path p) (T.substPath p)
  | ty_and_intro : FTy G Δ (.path p) T → FTy G Δ (.path p) U → FTy G Δ (.path p) (.and T U)
  | ty_sub : FTy G Δ t T → FSub G Δ T U → FTy G Δ t U
  /-- The use of a claim of the environment. -/
  | ty_claim : Δ l A = some (L, U) → FTy G Δ (.path l) (.rcd (.typ A L U))
/-- `G; Δ ⊢F[r] d : D`. -/
inductive FDef : Ctx s → SCl s → Path s → Def s → Dec s → Type where
  | ty_def_typ : FDef G Δ r (.typ A T) (.typ A T T)
  | ty_def_all : FTy G Δ (.val (.lam T t)) (.all U V) →
      FDef G Δ r (.trm b (.defv (.lam T t))) (.trm b (.all U V))
  /-- **A stored literal, opened**: its body, opened at its path, is typed **in this
  judgment**. -/
  | ty_def_open : (Ty.mu T).tight = true →
      FDefs G Δ (r.sel b) (ds.substPath (r.sel b)) (T.substPath (r.sel b)) →
      FDef G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
  | ty_def_path : FTy G Δ (.path q) T → FDef G Δ r (.trm b (.defp q)) (.trm b (.sngl q))
  /-- A stored literal, un-opened: its body under a fresh self, which has no claim. -/
  | ty_def_new_fresh : (Ty.mu T).tight = true →
      FDefs (G.consSelf T) Δ.lift (.var .here) ds T →
      FDef G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
/-- `G; Δ ⊢F[r] ds :: T`. -/
inductive FDefs : Ctx s → SCl s → Path s → Defs s → Ty s → Type where
  | ty_defs_one : FDef G Δ r d D → FDefs G Δ r (.cons .nil d) (.rcd D)
  | ty_defs_cons : FDefs G Δ r ds T → FDef G Δ r d D → ds.hasnt d.label →
      FDefs G Δ r (.cons ds d) (.and T (.rcd D))
/-- `G; Δ ⊢F S <: T`. -/
inductive FSub : Ctx s → SCl s → Ty s → Ty s → Type where
  | subtyp_top : FSub G Δ T .top
  | subtyp_bot : FSub G Δ .bot T
  | subtyp_refl : FSub G Δ T T
  | subtyp_trans : FSub G Δ S T → FSub G Δ T U → FSub G Δ S U
  | subtyp_and11 : FSub G Δ (.and T U) T
  | subtyp_and12 : FSub G Δ (.and T U) U
  | subtyp_and2 : FSub G Δ S T → FSub G Δ S U → FSub G Δ S (.and T U)
  | subtyp_fld : FSub G Δ T U → FSub G Δ (.rcd (.trm a T)) (.rcd (.trm a U))
  | subtyp_typ : FSub G Δ S₂ S₁ → FSub G Δ T₁ T₂ →
      FSub G Δ (.rcd (.typ A S₁ T₁)) (.rcd (.typ A S₂ T₂))
  | subtyp_sngl_pq : FTy G Δ (.path p) (.sngl q) → FTy G Δ (.path q) U → Repl p q T T' →
      FSub G Δ T T'
  | subtyp_sngl_qp : FTy G Δ (.path p) (.sngl q) → FTy G Δ (.path q) U → Repl q p T T' →
      FSub G Δ T T'
  | subtyp_sel2 : FTy G Δ (.path p) (.rcd (.typ A S T)) → FSub G Δ S (.sel p A)
  | subtyp_sel1 : FTy G Δ (.path p) (.rcd (.typ A S T)) → FSub G Δ (.sel p A) T
  | subtyp_all : FSub G Δ S₂ S₁ → FSub (G.cons S₂) Δ.lift T₁ T₂ →
      FSub G Δ (.all S₁ T₁) (.all S₂ T₂)
  /-- Recursive types: the accepted premise in avoiding mode, unchanged. -/
  | subtyp_mu : NSub (G.consSelf T) Δ.lift Av.none.self T U → FSub G Δ (.mu T) (.mu U)
end

/-! ## pDOT is included -/

mutual
/-- **Every pDOT typing is a typing here**, in every claim environment. -/
def pincl {s : Sig} {G : Ctx s} {t : Tm s} {T : Ty s} : HasTy G t T → (Δ : SCl s) → FTy G Δ t T
  | .ty_var h, _ => .ty_var h
  | .ty_all_intro d, Δ => .ty_all_intro (pincl d Δ.lift)
  | .ty_all_elim d₁ d₂, Δ => .ty_all_elim (pincl d₁ Δ) (pincl d₂ Δ)
  | .ty_new_intro d, Δ => .ty_new_intro (pinclDefs d Δ.lift)
  | .ty_new_elim d, Δ => .ty_new_elim (pincl d Δ)
  | .ty_rcd_intro d, Δ => .ty_rcd_intro (pincl d Δ)
  | .ty_let d₁ d₂, Δ => .ty_let (pincl d₁ Δ) (pincl d₂ Δ.lift)
  | .ty_sngl d₁ d₂, Δ => .ty_sngl (pincl d₁ Δ) (pincl d₂ Δ)
  | .ty_path_elim d₁ d₂, Δ => .ty_path_elim (pincl d₁ Δ) (pincl d₂ Δ)
  | .ty_rec_intro d, Δ => .ty_rec_intro (pincl d Δ)
  | .ty_rec_elim d, Δ => .ty_rec_elim (pincl d Δ)
  | .ty_and_intro d₁ d₂, Δ => .ty_and_intro (pincl d₁ Δ) (pincl d₂ Δ)
  | .ty_sub d₁ d₂, Δ => .ty_sub (pincl d₁ Δ) (pinclSub d₂ Δ)
def pinclSub {s : Sig} {G : Ctx s} {S T : Ty s} : Sub G S T → (Δ : SCl s) → FSub G Δ S T
  | .subtyp_top, _ => .subtyp_top
  | .subtyp_bot, _ => .subtyp_bot
  | .subtyp_refl, _ => .subtyp_refl
  | .subtyp_trans d₁ d₂, Δ => .subtyp_trans (pinclSub d₁ Δ) (pinclSub d₂ Δ)
  | .subtyp_and11, _ => .subtyp_and11
  | .subtyp_and12, _ => .subtyp_and12
  | .subtyp_and2 d₁ d₂, Δ => .subtyp_and2 (pinclSub d₁ Δ) (pinclSub d₂ Δ)
  | .subtyp_fld d, Δ => .subtyp_fld (pinclSub d Δ)
  | .subtyp_typ d₁ d₂, Δ => .subtyp_typ (pinclSub d₁ Δ) (pinclSub d₂ Δ)
  | .subtyp_sngl_pq d₁ d₂ r, Δ => .subtyp_sngl_pq (pincl d₁ Δ) (pincl d₂ Δ) r
  | .subtyp_sngl_qp d₁ d₂ r, Δ => .subtyp_sngl_qp (pincl d₁ Δ) (pincl d₂ Δ) r
  | .subtyp_sel2 d, Δ => .subtyp_sel2 (pincl d Δ)
  | .subtyp_sel1 d, Δ => .subtyp_sel1 (pincl d Δ)
  | .subtyp_all d₁ d₂, Δ => .subtyp_all (pinclSub d₁ Δ) (pinclSub d₂ Δ.lift)
/-- The pDOT opened rule goes to the opened rule of this judgment, with its premise included. -/
def pinclDef {s : Sig} {G : Ctx s} {r : Path s} {d : Def s} {D : Dec s} :
    DefTy G r d D → (Δ : SCl s) → FDef G Δ r d D
  | .ty_def_typ, _ => .ty_def_typ
  | .ty_def_all d, Δ => .ty_def_all (pincl d Δ)
  | .ty_def_new ht d, Δ => .ty_def_open ht (pinclDefs d Δ)
  | .ty_def_path d, Δ => .ty_def_path (pincl d Δ)
def pinclDefs {s : Sig} {G : Ctx s} {r : Path s} {ds : Defs s} {T : Ty s} :
    DefsTy G r ds T → (Δ : SCl s) → FDefs G Δ r ds T
  | .ty_defs_one d, Δ => .ty_defs_one (pinclDef d Δ)
  | .ty_defs_cons d₁ d₂ h, Δ => .ty_defs_cons (pinclDefs d₁ Δ) (pinclDef d₂ Δ) h
end

/-! ## The accepted derivations with no tree introduction are included -/

mutual
/-- **Every accepted term derivation with no tree introduction is a derivation here.** -/
def incl {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} :
    (d : STy G Δ t T) → tyTF d → FTy G Δ t T
  | .ty_var h, _ => .ty_var h
  | .ty_all_intro d, h => .ty_all_intro (incl d h)
  | .ty_all_elim d₁ d₂, h => .ty_all_elim (incl d₁ h.1) (incl d₂ h.2)
  | .ty_new_intro d, h => .ty_new_intro (inclDefs d h)
  | .ty_new_elim d, h => .ty_new_elim (incl d h)
  | .ty_rcd_intro d, h => .ty_rcd_intro (incl d h)
  | .ty_let d₁ d₂, h => .ty_let (incl d₁ h.1) (incl d₂ h.2)
  | .ty_sngl d₁ d₂, h => .ty_sngl (incl d₁ h.1) (incl d₂ h.2)
  | .ty_path_elim d₁ d₂, h => .ty_path_elim (incl d₁ h.1) (incl d₂ h.2)
  | .ty_rec_intro d, h => .ty_rec_intro (incl d h)
  | .ty_rec_elim d, h => .ty_rec_elim (incl d h)
  | .ty_and_intro d₁ d₂, h => .ty_and_intro (incl d₁ h.1) (incl d₂ h.2)
  | .ty_sub d c, h => .ty_sub (incl d h.1) (inclSub c h.2)
  | .ty_claim e, _ => .ty_claim e
  | .ty_let_tree _ _ _ _, h => h.elim
  | .ty_new_pub _ _ _ _, h => h.elim
def inclSub {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} :
    (d : SSub G Δ S T) → subTF d → FSub G Δ S T
  | .subtyp_top, _ => .subtyp_top
  | .subtyp_bot, _ => .subtyp_bot
  | .subtyp_refl, _ => .subtyp_refl
  | .subtyp_trans d₁ d₂, h => .subtyp_trans (inclSub d₁ h.1) (inclSub d₂ h.2)
  | .subtyp_and11, _ => .subtyp_and11
  | .subtyp_and12, _ => .subtyp_and12
  | .subtyp_and2 d₁ d₂, h => .subtyp_and2 (inclSub d₁ h.1) (inclSub d₂ h.2)
  | .subtyp_fld d, h => .subtyp_fld (inclSub d h)
  | .subtyp_typ d₁ d₂, h => .subtyp_typ (inclSub d₁ h.1) (inclSub d₂ h.2)
  | .subtyp_sngl_pq dp dq r, h => .subtyp_sngl_pq (incl dp h.1) (incl dq h.2) r
  | .subtyp_sngl_qp dp dq r, h => .subtyp_sngl_qp (incl dp h.1) (incl dq h.2) r
  | .subtyp_sel2 d, h => .subtyp_sel2 (incl d h)
  | .subtyp_sel1 d, h => .subtyp_sel1 (incl d h)
  | .subtyp_all d₁ d₂, h => .subtyp_all (inclSub d₁ h.1) (inclSub d₂ h.2)
  | .subtyp_mu d, _ => .subtyp_mu d
/-- The accepted opened rule, with its pDOT premise, goes to the opened rule of this judgment at
the inclusion of that premise. -/
def inclDef {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {dd : Def s} {D : Dec s} :
    (d : SDef G Δ r dd D) → defTF d → FDef G Δ r dd D
  | .ty_def_typ, _ => .ty_def_typ
  | .ty_def_all d, h => .ty_def_all (incl d h)
  | .ty_def_new ht d, _ => .ty_def_open ht (pinclDefs d Δ)
  | .ty_def_path d, h => .ty_def_path (incl d h)
  | .ty_def_new_fresh ht d, h => .ty_def_new_fresh ht (inclDefs d h)
def inclDefs {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s} :
    (d : SDefs G Δ r ds T) → defsTF d → FDefs G Δ r ds T
  | .ty_defs_one d, h => .ty_defs_one (inclDef d h)
  | .ty_defs_cons d₁ d₂ hn, h => .ty_defs_cons (inclDefs d₁ h.1) (inclDef d₂ h.2) hn
end

/-- Every accepted typing of a path is a typing here. -/
def inclPath {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s} {T : Ty s}
    (d : STy G Δ (.path p) T) : FTy G Δ (.path p) T :=
  incl d (tyTF_path d)

/-- Every accepted subtyping derivation is a subtyping derivation here. -/
def inclSub' {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} (d : SSub G Δ S T) : FSub G Δ S T :=
  inclSub d (subTF_all d)

end OpenedRec

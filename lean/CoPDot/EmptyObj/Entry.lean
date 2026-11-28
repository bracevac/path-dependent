import EmptyObj.Tree

/-!
# Port of `CovOpenProof/Entry.lean` to the candidate judgments (GDOT-78)

**Generated.**  From `namespace EmptyP` to the end, this file is the text of the accepted module
`CovOpenProof/Entry.lean` of GDOT-74 (sha256
ab3037a6899182279b0b5c73984e4b1a6cb88a0d623514c504a3c76df1df7524; the same bytes in the package
`tower/`), from its `namespace` line, with these names replaced everywhere: `STyo`, `SDefo`,
`SDefso`, `SSubo` by `STye`, `SDefe`, `SDefse`, `SSube`; `F1o`, `Memso`, `F1otop` by `F1e`, `Memse`,
`F1etop`; `sincl…` by `esincl…`; the contract names by those of `EmptyObj/Contracts.lean`; `oelab…`
by `eelab…`.  The namespace is `EmptyP`, and `CovOpenProof` is opened for the accepted declarations
that are not ported: the inner contracts and their helpers.  A declaration of this file hides the
accepted one of the same short name.

**Added to the accepted text:** nothing.

Copied comments speak of GDOT-74 and of "the frozen contracts"; here the contracts are those of the
candidate.
-/

namespace EmptyP

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open OpenedRec (FTy FSub FDef FDefs)
open CovOpen
open CovOpenProof
open EmptyQ
open EmptyC

section
variable {s : Sig} {Γ : GCtx (s,x)} {u : Av (s,x)} {Θ : GCl (s,x)} {G : Ctx (s,x)}
  {Δ : SCl (s,x)}

/-- The path of a field of the newest variable is kept by the identity substitution. -/
theorem fpath_id (b : Label) :
    ((Path.var .here).sel b : Path (s,x)).subst (PathSubst.ofRename Rename.id)
      = (Path.var .here).sel b :=
  CoPDotAnn.Path.subst_id _

/-- **The invariant for the definitions of an opened member of an outer object.** -/
def invOpenD (inv : Inv Γ u Θ G Δ) (T' : GTy ((s,x),x)) (b : Label) :
    InvΩ (Γ.consSelf (.and (.later T') (.sngl ((Path.var (.there .here)).sel b)))) u.self
      Θ.lift (Op.none.opened ((Path.var .here).sel b))
      (PathSubst.one ((Path.var .here).sel b)) G Δ := by
  have h := e1 (e0 inv) T' ((Path.var .here).sel b)
  rw [fpath_id, ext_id] at h
  exact h

/-- **The invariant for the function bodies of an opened member of an outer object**, from a
typing of its path at its declared body. -/
def invOpenB (inv : Inv Γ u Θ G Δ) (T' : GTy ((s,x),x)) (b : Label)
    (W : STy G Δ (.path ((Path.var .here).sel b))
      (T'.erase.subst (PathSubst.one ((Path.var .here).sel b)))) :
    InvΩ (Γ.consSelf (.and (.later T') (.sngl ((Path.var (.there .here)).sel b)))) u.lift
      Θ.lift (Op.none.opened ((Path.var .here).sel b))
      (PathSubst.one ((Path.var .here).sel b)) G Δ := by
  have h := e2 (e0 inv) T' ((Path.var .here).sel b) (by rw [fpath_id, ext_id]; exact W)
  rw [fpath_id, ext_id] at h
  exact h

end

section
variable {s : Sig} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {Θ : GCl (s,x)} {G : Ctx (s,x)}
  {Δ : SCl (s,x)} {b : Label} {T' : GTy ((s,x),x)} {ds' : GDms ((s,x),x)}
  {ud' ub' : Av ((s,x),x)}

/-- **The self of an opened member at its declared body**, at its path: W°, from the frozen
invariant of the outer object and the path at the opened precise body. -/
def wOuter
    (m' : IMems (Γ.consSelf (.and (.later T') (.sngl ((Path.var (.there .here)).sel b))))
      ud.self ub' Θ.lift (Op.none.opened ((Path.var .here).sel b)) ds' T')
    (inv : Inv Γ ud Θ G Δ)
    (hp : STy G Δ (.path ((Path.var .here).sel b))
      (m'.prec.substPath ((Path.var .here).sel b))) :
    STy G Δ (.path ((Path.var .here).sel b)) (T'.erase.substPath ((Path.var .here).sel b)) :=
  wIobj m' (PathSubst.one ((Path.var .here).sel b)) G Δ (invOpenD inv T' b) hp

end

/-- **The premise of `ty_def_open` for an opened member of an outer object**: its definitions,
opened at its path, in the frozen fragment.  The typing of the member's self at its declared
body, which the invariant for its function bodies asks for, is derived here (`wOuter`). -/
def openedBody {s : Sig} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {Θ : GCl (s,x)} {G : Ctx (s,x)}
    {Δ : SCl (s,x)} {b : Label} {T' : GTy ((s,x),x)} {l' : Label} {d' : GDm ((s,x),x)}
    {ds' : GDms ((s,x),x)}
    (m' : IMems (Γ.consSelf (.and (.later T') (.sngl ((Path.var (.there .here)).sel b))))
      ud.self ub.lift Θ.lift (Op.none.opened ((Path.var .here).sel b)) (.cons l' d' ds') T')
    (invD : Inv Γ ud Θ G Δ) (invB : Inv Γ ub Θ G Δ)
    (hp : STy G Δ (.path ((Path.var .here).sel b))
      (m'.prec.substPath ((Path.var .here).sel b))) :
    FDefs G Δ ((Path.var .here).sel b) ((toDefs m'.defs).substPath ((Path.var .here).sel b))
      (m'.prec.substPath ((Path.var .here).sel b)) :=
  c1gIMo _ _ _ _ _ _ _ _ _ m' (PathSubst.one ((Path.var .here).sel b)) G Δ
    (invOpenD invD T' b) (invOpenB invB T' b (wOuter m' invD hp)) hp

/-! ## The member, at the self of the outer object -/

/-- **The path is the newest variable.**  The recursion over the members of an outer object is
at any scope and any path, as the accepted one; an opened member is at a non-empty scope, and
its rule is used at the self of the object.  This predicate records that; every use of the
recursion is at the self, by the constructor. -/
inductive AtSelf : {t : Sig} → Path t → Prop where
  | here {t₀ : Sig} : AtSelf (Path.var .here : Path (t₀,x))

theorem AtSelf.eq {s : Sig} {r : Path (s,x)} (h : AtSelf r) : r = Path.var .here := by
  cases h
  rfl

/-- **An opened member of an outer object is typed by the added rule `ty_def_open`**, from the
two frozen invariants of the object and its self at the precise declaration of the member. -/
def openedDef {s : Sig} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {Θ : GCl (s,x)} {G : Ctx (s,x)}
    {Δ : SCl (s,x)} {b : Label} {T' : GTy ((s,x),x)} {l' : Label} {d' : GDm ((s,x),x)}
    {ds' : GDms ((s,x),x)}
    (m' : IMems (Γ.consSelf (.and (.later T') (.sngl ((Path.var (.there .here)).sel b))))
      ud.self ub.lift Θ.lift (Op.none.opened ((Path.var .here).sel b)) (.cons l' d' ds') T')
    (invD : Inv Γ ud Θ G Δ) (invB : Inv Γ ub Θ G Δ) {r : Path (s,x)} (hr : AtSelf r)
    (hp : STy G Δ (.path r) (.rcd (.trm b (.mu m'.prec)))) :
    SDefe G Δ r (.trm b (.defv (.new m'.prec (toDefs m'.defs)))) (.trm b (.mu m'.prec)) := by
  have e := hr.eq
  subst e
  exact .ty_def_open (iprec_tight m')
    (openedBody m' invD invB (.ty_rec_elim (.ty_new_elim hp)))

end EmptyP

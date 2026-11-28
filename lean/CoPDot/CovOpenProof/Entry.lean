import CovOpenProof.Tree

/-!
# Entry into an opened object from an outer object (GDOT-74, new)

An opened member `b` of an outer object is entered from the **frozen** invariant
`Coverage.Inv` of the outer object, at the substitution of the path `z.b` for the new self.
Here `z` is the self of the outer object, the newest variable, and the target context is that
of the definitions of the outer object.

* `invOpenD`: the invariant for the **definitions** of the child.  The frozen `e0` and `e1`:
  **no typing of the new self is used.**
* `wOuter`: the child's self at its **declared** body, at the path `z.b`: W° (`wIobj`), from
  `invOpenD` and the path `z.b` at the opened **precise** body of the child.
* `invOpenB`: the invariant for the **function bodies** of the child.  The frozen `e0` and
  `e2`, at a typing of `z.b` at the declared body.
* `openedBody`: **the premise of `ty_def_open`**: the definitions of the child, opened at
  `z.b`, in the frozen fragment.  `invOpenD`; `wOuter`; `invOpenB` at that derived typing; the
  inner member translation `trIMems`.
* `openedDef`: the member itself, by the added target rule `ty_def_open`, at the self of the
  outer object (`AtSelf`).

The substitution of the frozen `e1` and `e2` at the identity is `ext (identity) (z.b)`; it is
the substitution `PathSubst.one (z.b)` of the opened rule, by the frozen `ext_id`.
-/

namespace CovOpenProof

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open OpenedRec (FTy FSub FDef FDefs)
open CovOpen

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
    SDefo G Δ r (.trm b (.defv (.new m'.prec (toDefs m'.defs)))) (.trm b (.mu m'.prec)) := by
  have e := hr.eq
  subst e
  exact .ty_def_open (iprec_tight m')
    (openedBody m' invD invB (.ty_rec_elim (.ty_new_elim hp)))

end CovOpenProof

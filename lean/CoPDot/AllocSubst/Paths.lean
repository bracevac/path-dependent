import OpenedAlloc.Old

/-!
# Outer path typing and subtyping are those of the fragment (GDOT-40, new)

The outer judgment `GTy`, `GSub`, `GDef`, `GDefs` (`OpenedAlloc/Rules.lean`, accepted,
unchanged) differs from the fragment in the allocation rule and in the premises of the rules
for terms that are not paths and for definitions.  Its rules for **paths** and for
**subtyping** are those of the fragment.  So, for those two only:

* `toF`, `toFsub`: **an outer typing of a path is a fragment typing of that path, and an outer
  subtyping is a fragment subtyping**, in the same context and claims.  One mutual recursion.
  The allocation rule concludes for a `let`, so it contradicts the hypothesis that the term is a
  path.  The premise of `subtyp_mu` is the same accepted derivation on both sides.
* `toFpath`: the form for a path.

With `ginc`, `gincSub` (GDOT-39) the two judgments have the same path typings and the same
subtypings; with `toS`, `toSsub` (GDOT-38) so has the accepted source judgment.  **For paths
and subtyping only**: no outer typing of a literal, a function or a `let` is translated, and
no outer definition.

**The condition on contexts.**

* `GCtxSub σ G₁ G₂ Δ₂`: **the image of every variable has the substituted declaration of the
  variable, in the outer judgment**, in the target context and claims.  A family of outer
  derivations.  An image may be typed through a claim.

**Its conversions and its forms under binders.**

* `GCtxSub.toF`, `GCtxSub.ofF`: it is the fragment condition `FCtxSub` of GDOT-38, by `toFpath`
  and `ginc`.  `GCtxSub.toS`, `GCtxSub.ofS`: and the accepted condition `CtxSub` of GDOT-29.
* `GCtxSub.cons`, `GCtxSub.consSelf`: under a variable binder and under a precise self binder,
  with the lifted substitution and the lifted claims.
* `GCtxSub.consN`, `GCtxSub.consSelfN`: **the same, with any claims at the new variable in the
  target environment**: the form that the allocation rule needs, where the new variable has the
  claims of the substituted tree.  By the accepted `TermSubst.ctxSub_cons`,
  `TermSubst.ctxSub_consSelf` (GDOT-31), applied through the conversions: the images are path
  typings; they are weakened under the binder into the environment with those claims.
* `GCtxSub.toN`: the images in avoiding mode with nothing avoided, for the avoiding premise of
  `subtyp_mu`.
* `GCtxSub.one_cons`, `GCtxSub.one_self`: the removal of the newest variable.

* `gretype`, `gdef_repath`, `gdefs_repath`, `gtm_cast`: a derivation at equal indices.
-/

namespace AllocSubst

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Repl)
open SealSource
open SelfAlloc (IsPath)
open SrcSubst (CtxSub NCtxSub ClSub)
open TermSubst (ctxSub_cons ctxSub_consSelf)
open OpenedRec
open OpenedSubst
open OpenedAlloc

/-! ## Paths and subtyping, back to the fragment -/

mutual
/-- **An outer typing of a path is a fragment typing of it.**  The rules that conclude no path,
the allocation rule among them, contradict the hypothesis. -/
def toF : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    GTy G Δ e U → IsPath e → FTy G Δ e U
  | _, _, _, _, _, .ty_var h, _ => .ty_var h
  | _, _, _, _, _, .ty_all_intro _, hp => False.elim hp
  | _, _, _, _, _, .ty_all_elim _ _, hp => False.elim hp
  | _, _, _, _, _, .ty_new_intro _, hp => False.elim hp
  | _, _, _, _, _, .ty_new_elim d, _ => .ty_new_elim (toF d trivial)
  | _, _, _, _, _, .ty_rcd_intro d, _ => .ty_rcd_intro (toF d trivial)
  | _, _, _, _, _, .ty_let _ _, hp => False.elim hp
  | _, _, _, _, _, .ty_sngl d₁ d₂, _ => .ty_sngl (toF d₁ trivial) (toF d₂ trivial)
  | _, _, _, _, _, .ty_path_elim d₁ d₂, _ => .ty_path_elim (toF d₁ trivial) (toF d₂ trivial)
  | _, _, _, _, _, .ty_rec_intro d, _ => .ty_rec_intro (toF d trivial)
  | _, _, _, _, _, .ty_rec_elim d, _ => .ty_rec_elim (toF d trivial)
  | _, _, _, _, _, .ty_and_intro d₁ d₂, _ => .ty_and_intro (toF d₁ trivial) (toF d₂ trivial)
  | _, _, _, _, _, .ty_sub d c, hp => .ty_sub (toF d hp) (toFsub c)
  | _, _, _, _, _, .ty_claim h, _ => .ty_claim h
  | _, _, _, _, _, .ty_let_tree _ _ _ _, hp => False.elim hp
/-- **An outer subtyping is a fragment subtyping.** -/
def toFsub : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {S U : Ty s} →
    GSub G Δ S U → FSub G Δ S U
  | _, _, _, _, _, .subtyp_top => .subtyp_top
  | _, _, _, _, _, .subtyp_bot => .subtyp_bot
  | _, _, _, _, _, .subtyp_refl => .subtyp_refl
  | _, _, _, _, _, .subtyp_trans d₁ d₂ => .subtyp_trans (toFsub d₁) (toFsub d₂)
  | _, _, _, _, _, .subtyp_and11 => .subtyp_and11
  | _, _, _, _, _, .subtyp_and12 => .subtyp_and12
  | _, _, _, _, _, .subtyp_and2 d₁ d₂ => .subtyp_and2 (toFsub d₁) (toFsub d₂)
  | _, _, _, _, _, .subtyp_fld d => .subtyp_fld (toFsub d)
  | _, _, _, _, _, .subtyp_typ d₁ d₂ => .subtyp_typ (toFsub d₁) (toFsub d₂)
  | _, _, _, _, _, .subtyp_sngl_pq dp dq r => .subtyp_sngl_pq (toF dp trivial) (toF dq trivial) r
  | _, _, _, _, _, .subtyp_sngl_qp dp dq r => .subtyp_sngl_qp (toF dp trivial) (toF dq trivial) r
  | _, _, _, _, _, .subtyp_sel2 d => .subtyp_sel2 (toF d trivial)
  | _, _, _, _, _, .subtyp_sel1 d => .subtyp_sel1 (toF d trivial)
  | _, _, _, _, _, .subtyp_all d₁ d₂ => .subtyp_all (toFsub d₁) (toFsub d₂)
  | _, _, _, _, _, .subtyp_mu d => .subtyp_mu d
end

/-- An outer typing of a path, as a fragment typing. -/
def toFpath {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s} {U : Ty s}
    (d : GTy G Δ (.path p) U) : FTy G Δ (.path p) U :=
  toF d trivial

/-! ## Derivations at equal indices -/

/-- An outer derivation at an equal type. -/
def gretype {s : Sig} {G : Ctx s} {Δ : SCl s} {u : Tm s} {T U : Ty s} (e : T = U)
    (h : GTy G Δ u T) : GTy G Δ u U := e ▸ h

/-- An outer derivation at an equal term and an equal type. -/
def gtm_cast {s : Sig} {G : Ctx s} {Δ : SCl s} {u u' : Tm s} {T T' : Ty s} (e₁ : u = u')
    (e₂ : T = T') (h : GTy G Δ u T) : GTy G Δ u' T' := e₁ ▸ e₂ ▸ h

/-- An outer definition derivation at an equal index path. -/
def gdef_repath {s : Sig} {G : Ctx s} {Δ : SCl s} {r r' : Path s} {d : Def s} {D : Dec s}
    (e : r = r') (h : GDef G Δ r d D) : GDef G Δ r' d D := e ▸ h

/-- An outer definitions derivation at an equal index path. -/
def gdefs_repath {s : Sig} {G : Ctx s} {Δ : SCl s} {r r' : Path s} {ds : Defs s} {T : Ty s}
    (e : r = r') (h : GDefs G Δ r ds T) : GDefs G Δ r' ds T := e ▸ h

/-! ## The condition on contexts -/

/-- **Contexts**: the image of every variable has the substituted declaration of the variable,
**in the outer judgment**, in the target context and claims.  A family of derivations. -/
def GCtxSub {s t : Sig} (σ : PathSubst s t) (G₁ : Ctx s) (G₂ : Ctx t) (Δ₂ : SCl t) : Type :=
  (y : BVar s .var) → GTy G₂ Δ₂ (.path (σ.var y)) ((G₁.lookup y).subst σ)

section
variable {s t : Sig} {σ : PathSubst s t} {G₁ : Ctx s} {G₂ : Ctx t} {Δ₂ : SCl t}

/-- **The outer condition gives the fragment condition**: the images are paths. -/
def GCtxSub.toF (h : GCtxSub σ G₁ G₂ Δ₂) : FCtxSub σ G₁ G₂ Δ₂ := fun y => toFpath (h y)

/-- And conversely. -/
def GCtxSub.ofF (h : FCtxSub σ G₁ G₂ Δ₂) : GCtxSub σ G₁ G₂ Δ₂ := fun y => ginc (h y)

/-- The outer condition gives the accepted condition of GDOT-29. -/
def GCtxSub.toS (h : GCtxSub σ G₁ G₂ Δ₂) : CtxSub σ G₁ G₂ Δ₂ := h.toF.toS

/-- And conversely. -/
def GCtxSub.ofS (h : CtxSub σ G₁ G₂ Δ₂) : GCtxSub σ G₁ G₂ Δ₂ := GCtxSub.ofF (FCtxSub.ofS h)

/-- **Under the same variable binder, with any claims at the new variable in the target**: the
declaration is substituted, the substitution is lifted, and the images of the older variables
are weakened into that environment. -/
def GCtxSub.consN (h : GCtxSub σ G₁ G₂ Δ₂) (S : Ty s)
    (N : Path (t,x) → Label → Option (Ty (t,x) × Ty (t,x))) :
    GCtxSub σ.lift (G₁.cons S) (G₂.cons (S.subst σ)) (Δ₂.cons N) :=
  GCtxSub.ofS (ctxSub_cons h.toS S N)

/-- **Under the same precise self binder, with any claims at the self in the target.** -/
def GCtxSub.consSelfN (h : GCtxSub σ G₁ G₂ Δ₂) (T : Ty (s,x))
    (N : Path (t,x) → Label → Option (Ty (t,x) × Ty (t,x))) :
    GCtxSub σ.lift (G₁.consSelf T) (G₂.consSelf (T.subst σ.lift)) (Δ₂.cons N) :=
  GCtxSub.ofS (ctxSub_consSelf h.toS T N)

/-- Under the same variable binder, with the lifted claims. -/
def GCtxSub.cons (h : GCtxSub σ G₁ G₂ Δ₂) (S : Ty s) :
    GCtxSub σ.lift (G₁.cons S) (G₂.cons (S.subst σ)) Δ₂.lift :=
  h.consN S (fun _ _ => none)

/-- Under the same precise self binder, with the lifted claims. -/
def GCtxSub.consSelf (h : GCtxSub σ G₁ G₂ Δ₂) (T : Ty (s,x)) :
    GCtxSub σ.lift (G₁.consSelf T) (G₂.consSelf (T.subst σ.lift)) Δ₂.lift :=
  h.consSelfN T (fun _ _ => none)

/-- **The images in avoiding mode, with nothing avoided.** -/
def GCtxSub.toN (h : GCtxSub σ G₁ G₂ Δ₂) : NCtxSub σ G₁ Av.none G₂ Δ₂ Av.none := h.toF.toN

end

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- **Removal of a variable binder**: the replacement has the declared type, in the outer
judgment. -/
def GCtxSub.one_cons {p : Path s} {V : Ty s} (hp : GTy G Δ (.path p) V) :
    GCtxSub (PathSubst.one p) (G.cons V) G Δ := fun y =>
  match y with
  | .here => gretype (Ty.weaken_substPath V p).symm hp
  | .there y' => gretype (Ty.weaken_substPath (G.lookup y') p).symm (.ty_var rfl)

/-- **Removal of a precise self binder**: the replacement has the body opened at itself. -/
def GCtxSub.one_self {p : Path s} {T : Ty (s,x)} (hp : GTy G Δ (.path p) (T.substPath p)) :
    GCtxSub (PathSubst.one p) (G.consSelf T) G Δ := fun y =>
  match y with
  | .here => hp
  | .there y' => gretype (Ty.weaken_substPath (G.lookup y') p).symm (.ty_var rfl)

end

end AllocSubst

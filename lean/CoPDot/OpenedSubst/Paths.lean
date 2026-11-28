import OpenedRec.Examples

/-!
# Path typing and subtyping of the fragment are those of the accepted judgment (GDOT-38, new)

The fragment `FTy`, `FSub`, `FDef`, `FDefs` (`OpenedRec/Rules.lean`, accepted) differs from the
accepted source judgment in the rules for terms that are not paths and for definitions.  Its
rules for **paths** and for **subtyping** are the accepted ones, copied.  So, for those two
only, there is a translation back:

* `toS`, `toSsub`: **a fragment typing of a path is an accepted typing of that path, and a
  fragment subtyping is an accepted subtyping**, in the same context and claims.  One mutual
  recursion: the term premises of the subtyping rules type paths, and the premise of
  `subtyp_mu` is the same accepted derivation in avoiding mode on both sides.
* `toSpath`: the form for a path.

With the inclusions `inclPath`, `inclSub'` of GDOT-37 the two judgments have the same path
typings and the same subtypings.  **This is for paths and subtyping only.**  There is no
translation of a fragment typing of a literal, a function or a `let`, or of a definition: the
reduct of the closed caller is typed in the fragment and has no accepted typing
(`no_translation_back`, accepted).

**The conditions of the substitution theorem.**

* `FCtxSub σ G₁ G₂ Δ₂`: **the image of every variable has the substituted declaration of the
  variable, in the fragment**, in the target context and claims.  A family of fragment
  derivations.  An image may be typed through a claim.
* `SrcSubst.ClSub` (GDOT-29, accepted): a claim is found at the substituted path with the
  substituted bounds.  Unchanged.

**The conditions under binders, and in avoiding mode.**

* `FCtxSub.toS`, `FCtxSub.ofS`: the fragment condition is the accepted condition `CtxSub` of
  GDOT-29, by `toSpath` and `inclPath`.
* `FCtxSub.cons`, `FCtxSub.consSelf`: under a variable binder and under a precise self binder,
  with the lifted substitution and the lifted claims: the new variable is its own image; the
  image of an older variable is weakened.  The weakening is the accepted one for path typing
  (`CtxSub.cons`, `CtxSub.consSelf`, by `weaken_path`, `weaken_self_path` of GDOT-28), applied
  through the translation.
* `FCtxSub.toN`: **the images in avoiding mode with nothing avoided**: the fragment typing of an
  image is translated to an accepted path typing and then to avoiding mode at `Av.none`
  (`path_to_npath`, accepted).  This is what the avoiding premise of `subtyp_mu` uses, with the
  accepted `NCtxSub.consSelf` under the avoided self.

* `FCtxSub.one_cons`, `FCtxSub.one_self`: the removal of the newest variable, declared by a
  variable binder with a path at its type, or by a precise self with a path at the opened body.

* `fretype`, `frepath`, `fdef_repath`, `fdefs_repath`, `fdefs_cast`: a derivation at an equal
  type, path, or definitions.
-/

namespace OpenedSubst

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Repl)
open SealSource
open SelfAlloc (IsPath)
open SrcSubst (CtxSub NCtxSub ClSub path_to_npath)
open OpenedRec

/-! ## Paths and subtyping, back to the accepted judgment -/

mutual
/-- **A fragment typing of a path is an accepted typing of it.**  The rules that conclude no
path contradict the hypothesis. -/
def toS : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    FTy G Δ e U → IsPath e → STy G Δ e U
  | _, _, _, _, _, .ty_var h, _ => .ty_var h
  | _, _, _, _, _, .ty_all_intro _, hp => False.elim hp
  | _, _, _, _, _, .ty_all_elim _ _, hp => False.elim hp
  | _, _, _, _, _, .ty_new_intro _, hp => False.elim hp
  | _, _, _, _, _, .ty_new_elim d, _ => .ty_new_elim (toS d trivial)
  | _, _, _, _, _, .ty_rcd_intro d, _ => .ty_rcd_intro (toS d trivial)
  | _, _, _, _, _, .ty_let _ _, hp => False.elim hp
  | _, _, _, _, _, .ty_sngl d₁ d₂, _ => .ty_sngl (toS d₁ trivial) (toS d₂ trivial)
  | _, _, _, _, _, .ty_path_elim d₁ d₂, _ => .ty_path_elim (toS d₁ trivial) (toS d₂ trivial)
  | _, _, _, _, _, .ty_rec_intro d, _ => .ty_rec_intro (toS d trivial)
  | _, _, _, _, _, .ty_rec_elim d, _ => .ty_rec_elim (toS d trivial)
  | _, _, _, _, _, .ty_and_intro d₁ d₂, _ => .ty_and_intro (toS d₁ trivial) (toS d₂ trivial)
  | _, _, _, _, _, .ty_sub d c, hp => .ty_sub (toS d hp) (toSsub c)
  | _, _, _, _, _, .ty_claim h, _ => .ty_claim h
/-- **A fragment subtyping is an accepted subtyping.**  The premise of the rule for recursive
types is the same accepted derivation on both sides. -/
def toSsub : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {S U : Ty s} →
    FSub G Δ S U → SSub G Δ S U
  | _, _, _, _, _, .subtyp_top => .subtyp_top
  | _, _, _, _, _, .subtyp_bot => .subtyp_bot
  | _, _, _, _, _, .subtyp_refl => .subtyp_refl
  | _, _, _, _, _, .subtyp_trans d₁ d₂ => .subtyp_trans (toSsub d₁) (toSsub d₂)
  | _, _, _, _, _, .subtyp_and11 => .subtyp_and11
  | _, _, _, _, _, .subtyp_and12 => .subtyp_and12
  | _, _, _, _, _, .subtyp_and2 d₁ d₂ => .subtyp_and2 (toSsub d₁) (toSsub d₂)
  | _, _, _, _, _, .subtyp_fld d => .subtyp_fld (toSsub d)
  | _, _, _, _, _, .subtyp_typ d₁ d₂ => .subtyp_typ (toSsub d₁) (toSsub d₂)
  | _, _, _, _, _, .subtyp_sngl_pq dp dq r => .subtyp_sngl_pq (toS dp trivial) (toS dq trivial) r
  | _, _, _, _, _, .subtyp_sngl_qp dp dq r => .subtyp_sngl_qp (toS dp trivial) (toS dq trivial) r
  | _, _, _, _, _, .subtyp_sel2 d => .subtyp_sel2 (toS d trivial)
  | _, _, _, _, _, .subtyp_sel1 d => .subtyp_sel1 (toS d trivial)
  | _, _, _, _, _, .subtyp_all d₁ d₂ => .subtyp_all (toSsub d₁) (toSsub d₂)
  | _, _, _, _, _, .subtyp_mu d => .subtyp_mu d
end

/-- A fragment typing of a path, as an accepted typing. -/
def toSpath {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s} {U : Ty s}
    (d : FTy G Δ (.path p) U) : STy G Δ (.path p) U :=
  toS d trivial

/-! ## Derivations at equal indices -/

/-- A fragment derivation at an equal type. -/
def fretype {s : Sig} {G : Ctx s} {Δ : SCl s} {u : Tm s} {T U : Ty s} (e : T = U)
    (h : FTy G Δ u T) : FTy G Δ u U := e ▸ h

/-- A fragment derivation for an equal path. -/
def frepath {s : Sig} {G : Ctx s} {Δ : SCl s} {p q : Path s} {T : Ty s} (e : p = q)
    (h : FTy G Δ (.path p) T) : FTy G Δ (.path q) T := e ▸ h

/-- A definition derivation at an equal index path. -/
def fdef_repath {s : Sig} {G : Ctx s} {Δ : SCl s} {r r' : Path s} {d : Def s} {D : Dec s}
    (e : r = r') (h : FDef G Δ r d D) : FDef G Δ r' d D := e ▸ h

/-- A definitions derivation at an equal index path. -/
def fdefs_repath {s : Sig} {G : Ctx s} {Δ : SCl s} {r r' : Path s} {ds : Defs s} {T : Ty s}
    (e : r = r') (h : FDefs G Δ r ds T) : FDefs G Δ r' ds T := e ▸ h

/-- A definitions derivation at equal definitions and an equal type. -/
def fdefs_cast {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds ds' : Defs s} {T T' : Ty s}
    (e₁ : ds = ds') (e₂ : T = T') (h : FDefs G Δ r ds T) : FDefs G Δ r ds' T' := e₁ ▸ e₂ ▸ h

/-! ## The condition on contexts -/

/-- **Contexts**: the image of every variable has the substituted declaration of the variable,
**in the fragment**, in the target context and claims.  A family of derivations. -/
def FCtxSub {s t : Sig} (σ : PathSubst s t) (G₁ : Ctx s) (G₂ : Ctx t) (Δ₂ : SCl t) : Type :=
  (y : BVar s .var) → FTy G₂ Δ₂ (.path (σ.var y)) ((G₁.lookup y).subst σ)

section
variable {s t : Sig} {σ : PathSubst s t} {G₁ : Ctx s} {G₂ : Ctx t} {Δ₂ : SCl t}

/-- The fragment condition gives the accepted condition of GDOT-29: the images are paths. -/
def FCtxSub.toS (h : FCtxSub σ G₁ G₂ Δ₂) : CtxSub σ G₁ G₂ Δ₂ := fun y => toSpath (h y)

/-- And conversely. -/
def FCtxSub.ofS (h : CtxSub σ G₁ G₂ Δ₂) : FCtxSub σ G₁ G₂ Δ₂ := fun y => inclPath (h y)

/-- **Under the same variable binder**: the declaration is substituted, the substitution and the
claims are lifted, and the images of the older variables are weakened. -/
def FCtxSub.cons (h : FCtxSub σ G₁ G₂ Δ₂) (S : Ty s) :
    FCtxSub σ.lift (G₁.cons S) (G₂.cons (S.subst σ)) Δ₂.lift :=
  FCtxSub.ofS (h.toS.cons S)

/-- **Under the same precise self binder**: its body is substituted by the lifted
substitution. -/
def FCtxSub.consSelf (h : FCtxSub σ G₁ G₂ Δ₂) (T : Ty (s,x)) :
    FCtxSub σ.lift (G₁.consSelf T) (G₂.consSelf (T.subst σ.lift)) Δ₂.lift :=
  FCtxSub.ofS (h.toS.consSelf T)

/-- **The images in avoiding mode, with nothing avoided**: from the fragment typing of each
image, by the translation of path typing and the accepted conversion. -/
def FCtxSub.toN (h : FCtxSub σ G₁ G₂ Δ₂) : NCtxSub σ G₁ Av.none G₂ Δ₂ Av.none :=
  fun y _ => path_to_npath (toSpath (h y))

end

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- **Removal of a variable binder**: the replacement has the declared type, in the fragment. -/
def FCtxSub.one_cons {p : Path s} {V : Ty s} (hp : FTy G Δ (.path p) V) :
    FCtxSub (PathSubst.one p) (G.cons V) G Δ := fun y =>
  match y with
  | .here => fretype (Ty.weaken_substPath V p).symm hp
  | .there y' => fretype (Ty.weaken_substPath (G.lookup y') p).symm (.ty_var rfl)

/-- **Removal of a precise self binder**: the replacement has the body opened at itself. -/
def FCtxSub.one_self {p : Path s} {T : Ty (s,x)} (hp : FTy G Δ (.path p) (T.substPath p)) :
    FCtxSub (PathSubst.one p) (G.consSelf T) G Δ := fun y =>
  match y with
  | .here => hp
  | .there y' => fretype (Ty.weaken_substPath (G.lookup y') p).symm (.ty_var rfl)

end

end OpenedSubst

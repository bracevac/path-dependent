import PathDecomp.Checks

/-!
# The accepted narrowing and the computed decomposition (GDOT-62, new)

**A typing moved along an equation of its term and one of its type.**  The accepted `gtm_cast`
(GDOT-40) is used by the accepted narrowing.

* `Split.reterm`: a decomposition at an equal term.  The term is an index of `Split` that only
  the proof field `tm_eq` reads, so this is a record with that equation composed; no
  component is moved.  `reterm_rfl`, `reterm_T`, `reterm_base`, `reterm_typing`,
  `reterm_frames`, `reterm_plug`.
* `split_gtm_cast`: **the decomposition of `gtm_cast he hU d` is the decomposition of `d`,
  moved along `hU` by the accepted `Split.retype` and then along `he`.**
* `gtm_cast_heq2`, `gtm_cast_gretype`.

**The accepted narrowing** (`gnarrowCore_def`, `gnarrow_def`, by computation):

```text
gnarrowCore hs d = gtm_cast (tm_id e) (ty_id U) (sb_gty d idS (gctx_narrow hs) (clSub_id Δ'))
gnarrow c d      = gnarrowCore (gweakenSub S' (fun _ _ => none) c) d
```

It is the accepted substitution of derivations at the identity path substitution `idS`, **at
the family `gctx_narrow hs`**, which is not the family of variable rules:

* `gctx_narrow_here`: at the newest variable it is the variable rule **under the comparison
  `hs`**, moved along `ty_id`;
* `gctx_narrow_there`: at an older variable it is the variable rule, moved along `ty_id`.

So the identity path substitution does not give an identity on typings: the substituted
derivation has the comparison `hs` at every use of the narrowed variable.

**The narrowed decomposition** (`Split.narrow`, `split_gnarrowCore`, `split_gnarrow`):

```text
split (gnarrowCore hs d) = (split d).narrow hs
r.narrow hs = ((r.sb idS (gctx_narrow hs) (clSub_id Δ')).retype (ty_id U)).reterm (tm_id e)
```

by `split_sb` of GDOT-61 at those data and `split_gtm_cast`.  The frames are the accepted
`sbFrames` at `idS`, `gctx_narrow hs` and `clSub_id`: each continuation premise is narrowed
under its own binder by the accepted extension `(gctx_narrow hs).cons` of the family, each
wrapper by the accepted `sb_gsub`.

* `narrow_T`, `narrow_base`: the hole type and the base term are those of `r`, by `ty_id` and
  `tm_id`.
* `narrow_typing`: **the base typing is the accepted narrowing of the base typing** (`HEq`).
* `narrow_depth`: as many frames.  `narrow_plug`, `split_narrow_plug`: reconstruction.
* `narrow_stop`: at a stopped term it is the stop at the whole narrowed derivation.
* `narrow_snoc`: its form at a nonempty stack.

No certificate is assumed, and no statement about the accepted narrowing is proved again.
-/

namespace CallDecomp

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl LStep Lookups)
open SealSource
open SelfAlloc (IsPath)
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore
open PreciseSel
open DeclSub
open ClassSubst
open TermClass
open FnStore
open FnAlloc
open DeclCall
open FnCompare
open SubCall
open SubAlloc
open PathLet
open LetInit
open LetAlloc
open LetFrames
open LetDecomp
open StoppedBase
open InitCompare
open ConditionalStep
open ReturnedDecomp
open SrcSubst (ClSub weaken_subst)
open PathDecomp

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-! ## A decomposition at an equal term -/

/-- **A decomposition at an equal term**: the same hole type, base, base typing and frames. -/
def _root_.LetDecomp.Split.reterm {e e' : Tm s} {U : Ty s} (h : e = e')
    (r : Split G Δ e U) : Split G Δ e' U :=
  ⟨r.T, r.base, r.typing, r.frames, r.tm_eq.trans h⟩

theorem reterm_rfl {e : Tm s} {U : Ty s} (r : Split G Δ e U) : r.reterm rfl = r := rfl

theorem reterm_T {e e' : Tm s} {U : Ty s} (h : e = e') (r : Split G Δ e U) :
    (r.reterm h).T = r.T := rfl

theorem reterm_base {e e' : Tm s} {U : Ty s} (h : e = e') (r : Split G Δ e U) :
    (r.reterm h).base = r.base := rfl

theorem reterm_typing {e e' : Tm s} {U : Ty s} (h : e = e') (r : Split G Δ e U) :
    (r.reterm h).typing = r.typing := rfl

theorem reterm_frames {e e' : Tm s} {U : Ty s} (h : e = e') (r : Split G Δ e U) :
    (r.reterm h).frames = r.frames := rfl

/-- Its plugged typing is the plugged typing, moved along the equation of the term. -/
theorem reterm_plug {e e' : Tm s} {U : Ty s} (h : e = e') (r : Split G Δ e U) :
    (r.reterm h).plug = gtm_cast h rfl r.plug := by
  subst h
  rfl

/-- A typing moved along an equation of its term and one of its type is that typing,
heterogeneously. -/
theorem gtm_cast_heq2 {e e' : Tm s} {U U' : Ty s} (he : e = e') (hU : U = U')
    (d : GTy G Δ e U) : HEq (gtm_cast he hU d) d := by
  subst he
  subst hU
  exact HEq.rfl

/-- The two transports, one after the other. -/
theorem gtm_cast_gretype {e e' : Tm s} {U U' : Ty s} (he : e = e') (hU : U = U')
    (d : GTy G Δ e U) : gtm_cast he rfl (gretype hU d) = gtm_cast he hU d := by
  subst he
  subst hU
  rfl

/-- **The decomposition of a typing moved along an equation of its term and one of its type**:
the decomposition, moved along the equation of the type and then along that of the term. -/
theorem split_gtm_cast {e e' : Tm s} {U U' : Ty s} (he : e = e') (hU : U = U')
    (d : GTy G Δ e U) : split (gtm_cast he hU d) = ((split d).retype hU).reterm he := by
  subst he
  subst hU
  rfl

/-- The accepted substitution at heterogeneously equal typings of equal terms at equal
types. -/
theorem sb_gty_heq {t : Sig} {G₂ : Ctx t} {Δ₂ : SCl t} {e e' : Tm s} {U U' : Ty s}
    (he : e = e') (hU : U = U') {d : GTy G Δ e U} {d' : GTy G Δ e' U'} (h : HEq d d')
    (σ : PathSubst s t) (hG : GCtxSub σ G G₂ Δ₂) (hΔ : ClSub σ Δ Δ₂) :
    HEq (sb_gty d σ hG hΔ) (sb_gty d' σ hG hΔ) := by
  subst he
  subst hU
  cases eq_of_heq h
  exact HEq.rfl

/-- A term that is not stopped has a computed frame. -/
theorem depth_pos_of_not_stopped : {e : Tm s} → ¬ Stopped e → 0 < depth e
  | .lett (.app p q) u, _ => depth_pos (t := .app p q) trivial u
  | .lett (.lett t₀ u₀) u, _ => depth_pos (t := .lett t₀ u₀) trivial u
  | .lett (.path _) _, h => False.elim (h (fun hf => hf))
  | .lett (.val _) _, h => False.elim (h (fun hf => hf))
  | .app _ _, h => False.elim (h trivial)
  | .path _, h => False.elim (h trivial)
  | .val _, h => False.elim (h trivial)

/-- A term that is not stopped is followed. -/
theorem follow_of_not_stopped : {e : Tm s} → ¬ Stopped e → Follow e
  | .lett _ _, _ => trivial
  | .app _ _, _ => trivial
  | .path _, h => False.elim (h trivial)
  | .val _, h => False.elim (h trivial)

/-- The computed stack of a typing of a term that is not stopped is not empty. -/
theorem split_pos {e : Tm s} {U : Ty s} (d : GTy G Δ e U) (hn : ¬ Stopped e) :
    0 < (split d).frames.depth :=
  (split_depth d).symm ▸ depth_pos_of_not_stopped hn

end

section
variable {s : Sig} {G : Ctx s} {S S' : Ty s} {Δ' : SCl (s,x)}

/-! ## The accepted narrowing -/

/-- **The accepted narrowing is the accepted substitution at the identity path substitution
and the narrowing family**, moved along the equations of the term and of the type. -/
theorem gnarrowCore_def {e : Tm (s,x)} {U : Ty (s,x)}
    (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) (d : GTy (G.cons S) Δ' e U) :
    gnarrowCore hs d
      = gtm_cast (tm_id e) (ty_id U) (sb_gty d idS (gctx_narrow hs) (clSub_id Δ')) := rfl

/-- Narrowing under a parameter: at the weakened comparison. -/
theorem gnarrow_def {Δ : SCl s} {e : Tm (s,x)} {U : Ty (s,x)} (c : GSub G Δ S' S)
    (d : GTy (G.cons S) Δ.lift e U) :
    gnarrow c d = gnarrowCore (gweakenSub S' (fun _ _ => none) c) d := rfl

/-- **The narrowing family at the newest variable**: the variable rule under the comparison. -/
theorem gctx_narrow_here (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) :
    gctx_narrow hs .here = gretype (ty_id _).symm (.ty_sub (.ty_var rfl) hs) := rfl

/-- The narrowing family at an older variable: the variable rule. -/
theorem gctx_narrow_there (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) (y : BVar s .var) :
    gctx_narrow hs (.there y) = gretype (ty_id _).symm (.ty_var rfl) := rfl

/-! ## The narrowed decomposition -/

/-- **A decomposition along the accepted narrowing**: along the accepted substitution at the
identity path substitution and the narrowing family, moved along the two equations. -/
def _root_.LetDecomp.Split.narrow {e : Tm (s,x)} {U : Ty (s,x)}
    (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) (r : Split (G.cons S) Δ' e U) :
    Split (G.cons S') Δ' e U :=
  ((r.sb idS (gctx_narrow hs) (clSub_id Δ')).retype (ty_id U)).reterm (tm_id e)

/-- **The computed decomposition of a narrowed typing.** -/
theorem split_gnarrowCore {e : Tm (s,x)} {U : Ty (s,x)}
    (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) (d : GTy (G.cons S) Δ' e U) :
    split (gnarrowCore hs d) = (split d).narrow hs :=
  (split_gtm_cast (tm_id e) (ty_id U) (sb_gty d idS (gctx_narrow hs) (clSub_id Δ'))).trans
    (congrArg (fun r => (r.retype (ty_id U)).reterm (tm_id e))
      (split_sb d idS (gctx_narrow hs) (clSub_id Δ')))

/-- The same under a parameter. -/
theorem split_gnarrow {Δ : SCl s} {e : Tm (s,x)} {U : Ty (s,x)} (c : GSub G Δ S' S)
    (d : GTy (G.cons S) Δ.lift e U) :
    split (gnarrow c d) = (split d).narrow (gweakenSub S' (fun _ _ => none) c) :=
  split_gnarrowCore (gweakenSub S' (fun _ _ => none) c) d

variable {e : Tm (s,x)} {U : Ty (s,x)}

/-- The hole type is kept. -/
theorem narrow_T (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) (r : Split (G.cons S) Δ' e U) :
    (r.narrow hs).T = r.T :=
  (retype_T (ty_id U) (r.sb idS (gctx_narrow hs) (clSub_id Δ'))).trans (ty_id r.T)

/-- The base term is kept. -/
theorem narrow_base (hs : GSub (G.cons S') Δ' S'.weaken S.weaken)
    (r : Split (G.cons S) Δ' e U) : (r.narrow hs).base = r.base :=
  (retype_base (ty_id U) (r.sb idS (gctx_narrow hs) (clSub_id Δ'))).trans (tm_id r.base)

/-- **The base typing is the accepted narrowing of the base typing.** -/
theorem narrow_typing (hs : GSub (G.cons S') Δ' S'.weaken S.weaken)
    (r : Split (G.cons S) Δ' e U) : HEq (r.narrow hs).typing (gnarrowCore hs r.typing) :=
  (retype_typing (ty_id U) (r.sb idS (gctx_narrow hs) (clSub_id Δ'))).trans
    (gtm_cast_heq2 (tm_id r.base) (ty_id r.T)
      (sb_gty r.typing idS (gctx_narrow hs) (clSub_id Δ'))).symm

/-- As many frames. -/
theorem narrow_depth (hs : GSub (G.cons S') Δ' S'.weaken S.weaken)
    (r : Split (G.cons S) Δ' e U) : (r.narrow hs).frames.depth = r.frames.depth :=
  (retype_depth (ty_id U) (r.sb idS (gctx_narrow hs) (clSub_id Δ'))).trans
    (sbFrames_depth idS (gctx_narrow hs) (clSub_id Δ') r.frames)

/-- **Its plugged typing**: the accepted narrowing of the plugged typing. -/
theorem narrow_plug (hs : GSub (G.cons S') Δ' S'.weaken S.weaken)
    (r : Split (G.cons S) Δ' e U) : (r.narrow hs).plug = gnarrowCore hs r.plug :=
  (reterm_plug (tm_id e) _).trans
    ((congrArg (gtm_cast (tm_id e) rfl)
        ((retype_plug (ty_id U) (r.sb idS (gctx_narrow hs) (clSub_id Δ'))).trans
          (congrArg (gretype (ty_id U)) (sb_plug r idS (gctx_narrow hs) (clSub_id Δ'))))).trans
      (gtm_cast_gretype (tm_id e) (ty_id U) _))

/-- **Reconstruction**: the narrowed decomposition, plugged, is the narrowed typing. -/
theorem split_narrow_plug (hs : GSub (G.cons S') Δ' S'.weaken S.weaken)
    (d : GTy (G.cons S) Δ' e U) : ((split d).narrow hs).plug = gnarrowCore hs d :=
  (narrow_plug hs (split d)).trans (congrArg (gnarrowCore hs) (split_plug d))

/-- **At a stopped term**: the stop at the whole narrowed derivation. -/
theorem narrow_stop (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) (d : GTy (G.cons S) Δ' e U)
    (h : Stopped e) : (Split.stop d).narrow hs = .stop (gnarrowCore hs d) :=
  ((congrArg (fun r => r.narrow hs) (split_stopped d h)).symm.trans
    (split_gnarrowCore hs d).symm).trans (split_stopped (gnarrowCore hs d) h)

/-- **At a nonempty stack**: the base typing substituted, the frames mapped, the wrappers of
the outermost frame moved along the equation of the type. -/
theorem narrow_snoc (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) {b : Tm (s,x)}
    {T T' V : Ty (s,x)} {u : Tm ((s,x),x)} (d₀ : GTy (G.cons S) Δ' b T)
    (fs : Frames (G.cons S) Δ' T T') (du : GTy ((G.cons S).cons T') Δ'.lift u V.weaken)
    (w₀ : Wraps (G.cons S) Δ' V U) (hb : (Frames.snoc fs du w₀).tm b = e) :
    (⟨T, b, d₀, .snoc fs du w₀, hb⟩ : Split (G.cons S) Δ' e U).narrow hs
      = ⟨T.subst idS, b.subst idS, sb_gty d₀ idS (gctx_narrow hs) (clSub_id Δ'),
          .snoc (sbFrames idS (gctx_narrow hs) (clSub_id Δ') fs)
            (sbCont du idS (gctx_narrow hs) (clSub_id Δ'))
            ((sbWraps idS (gctx_narrow hs) (clSub_id Δ') w₀).retype (ty_id U)),
          ((sbFrames_tm idS (gctx_narrow hs) (clSub_id Δ') (.snoc fs du w₀) b).trans
            (congrArg (fun z => Tm.subst z idS) hb)).trans (tm_id e)⟩ :=
  congrArg (fun r => r.reterm (tm_id e))
    (retype_snoc (ty_id U) (sb_gty d₀ idS (gctx_narrow hs) (clSub_id Δ'))
      (sbFrames idS (gctx_narrow hs) (clSub_id Δ') fs)
      (sbCont du idS (gctx_narrow hs) (clSub_id Δ'))
      (sbWraps idS (gctx_narrow hs) (clSub_id Δ') w₀)
      ((sbFrames_tm idS (gctx_narrow hs) (clSub_id Δ') (.snoc fs du w₀) b).trans
        (congrArg (fun z => Tm.subst z idS) hb)))

end

end CallDecomp

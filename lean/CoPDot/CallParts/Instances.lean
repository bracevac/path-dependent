import CallParts.Parts

/-!
# The parts of a call typing after the removal of a variable and after narrowing (GDOT-64, new)

The instances of `appParts_sb` (GDOT-64) at the two accepted operations that locate the next
call typing in GDOT-61, GDOT-62 and GDOT-63.

**The family at a variable** (`sb_var`, by computation): the accepted substitution at the
variable rule is the typing that the family gives for that variable, moved along the equation
of the declared type.

**A path for the newest variable.**  The accepted `gsubst_tm dp d` is the accepted substitution
at `PathSubst.one p₀`, the family `GCtxSub.one_cons dp` and `ClSub.one` (GDOT-61).

* `appParts_gsubst`: `appParts (gsubst_tm dp d) = (appParts d).sb (one p₀) (one_cons dp) _`.
* `appParts_gsubst_plug`: reconstruction of the actual `gsubst_tm dp d`.
* `one_cons_here`, `one_cons_there`: the family is the given typing `dp` of the path at the
  removed variable, and the variable rule at an older one.  A function premise or an argument
  premise that is the variable rule for the removed variable becomes `dp`, with every
  comparison of `dp`.

**The accepted narrowing.**  `gnarrowCore hs d` is the accepted substitution at the identity
path substitution, the narrowing family `gctx_narrow hs` and `clSub_id`, moved by `gtm_cast`
along `tm_id` and `ty_id` (GDOT-62).

* `AppParts.narrow hs a`: the parts along that substitution, moved along `path_id` for the two
  paths and `ty_id` for the type.
* `appParts_gnarrowCore`, `appParts_gnarrow`: **the computed parts of a narrowed call typing
  are the narrowed parts.**
* `parts_narrow_dom`, `parts_narrow_res`: the domain and the result as computed, `dom[id]` and
  `res[id↑]`; `parts_narrow_dom_eq`, `parts_narrow_res_eq` (`idS_lift`, `ty_id_lift`): they
  are the domain and the result.
* `parts_narrow_fn_sb`, `parts_narrow_arg_sb`, `parts_narrow_wraps`, `parts_narrow_length`:
  the function typing, the argument typing and the wrappers are those of the substitution at
  the narrowing family; as many wrappers.  `parts_narrow_fn`, `parts_narrow_arg`: **they are
  the accepted narrowings of the function typing and of the argument typing.**
* `sb_var_narrow_here`, `sb_var_narrow_there`: **the identity on paths is not the identity on
  typings**: the variable rule at the narrowed variable becomes the variable rule under the
  comparison `hs`; at an older variable it stays the variable rule.
* `parts_narrow_typing`, `appParts_gnarrowCore_plug`: reconstruction of the actual narrowed
  typing.

**Narrowing, then a path for the newest variable**: the located base of the comparison call
of GDOT-62 is `gsubst_tm arg (gnarrow c₁ d)`.

* `appParts_gsubst_gnarrow`: its parts are the parts of `d`, narrowed at the weakened `c₁`,
  then along the substitution of the argument, in that order.
* `appParts_gsubst_gnarrow_plug`: reconstruction.

No statement of this file has a certificate, an image condition, a spine-class condition or a
witness among its hypotheses.  The only lookup equations are the premise of the variable rule
in `sb_var`, `sb_var_narrow_here` and `sb_var_narrow_there`; no statement has a lookup equation
of a call case.
-/

namespace CallParts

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
open CallDecomp
open AllocDecomp
section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-! ## The typing family at a variable -/

/-- **The accepted substitution at the variable rule is the given typing of the image**, moved
along the equation of the declared type.  The family is data: it may contain comparisons. -/
theorem sb_var {t : Sig} {G₂ : Ctx t} {Δ₂ : SCl t} {y : BVar s .var} {T : Ty s}
    (h : G.lookup y = T) (σ : PathSubst s t) (hG : GCtxSub σ G G₂ Δ₂) (hΔ : ClSub σ Δ Δ₂) :
    sb_gty (.ty_var h : GTy G Δ (.path (.var y)) T) σ hG hΔ
      = gretype (congrArg (fun T => T.subst σ) h) (hG y) := rfl

/-! ## A path for the newest variable -/

/-- **The parts of a call typing with a path for the newest variable**: the accepted
`gsubst_tm` is the accepted substitution at `PathSubst.one`, the family `GCtxSub.one_cons` of
the given typing of the path, and `ClSub.one`. -/
theorem appParts_gsubst {p₀ : Path s} {V : Ty s} (dp : GTy G Δ (.path p₀) V)
    {q p : Path (s,x)} {U : Ty (s,x)} (d : GTy (G.cons V) Δ.lift (.app q p) U) :
    appParts (gsubst_tm dp d)
      = (appParts d).sb (PathSubst.one p₀) (GCtxSub.one_cons dp) (ClSub.one Δ p₀) :=
  appParts_sb d (PathSubst.one p₀) (GCtxSub.one_cons dp) (ClSub.one Δ p₀)

/-- **Reconstruction of the actual typing.** -/
theorem appParts_gsubst_plug {p₀ : Path s} {V : Ty s} (dp : GTy G Δ (.path p₀) V)
    {q p : Path (s,x)} {U : Ty (s,x)} (d : GTy (G.cons V) Δ.lift (.app q p) U) :
    ((appParts d).sb (PathSubst.one p₀) (GCtxSub.one_cons dp) (ClSub.one Δ p₀)).typing
      = gsubst_tm dp d :=
  appParts_sb_plug d (PathSubst.one p₀) (GCtxSub.one_cons dp) (ClSub.one Δ p₀)

/-- The family at the removed variable is the given typing of the path, moved along the
equation of the weakened declaration. -/
theorem one_cons_here {p₀ : Path s} {V : Ty s} (dp : GTy G Δ (.path p₀) V) :
    GCtxSub.one_cons dp .here = gretype (Ty.weaken_substPath V p₀).symm dp := rfl

/-- The family at an older variable is the variable rule. -/
theorem one_cons_there {p₀ : Path s} {V : Ty s} (dp : GTy G Δ (.path p₀) V)
    (y : BVar s .var) :
    GCtxSub.one_cons dp (.there y)
      = gretype (Ty.weaken_substPath (G.lookup y) p₀).symm (.ty_var rfl) := rfl

/-! ## The identity substitution under a binder -/

theorem idS_lift : (idS : PathSubst s s).lift = idS := by
  show (PathSubst.ofRename (Rename.id : Rename s s)).lift = PathSubst.ofRename Rename.id
  rw [Paths.FCdot.PathSubst.lift_ofRename, Paths.FCdot.Rename.lift_id]

theorem ty_id_lift (T : Ty (s,x)) : T.subst (idS : PathSubst s s).lift = T := by
  rw [idS_lift]
  exact ty_id T

/-! ## The accepted narrowing -/

variable {S S' : Ty s} {Δ' : SCl (s,x)}

/-- **The parts along the accepted narrowing**: along the accepted substitution at the
identity path substitution, the narrowing family and the accepted statement on the claims,
moved along the equations that the identity substitution keeps the two paths and the type. -/
def _root_.SubCall.AppParts.narrow (hs : GSub (G.cons S') Δ' S'.weaken S.weaken)
    {q p : Path (s,x)} {U : Ty (s,x)} (a : AppParts (G.cons S) Δ' q p U) :
    AppParts (G.cons S') Δ' q p U :=
  (a.sb idS (gctx_narrow hs) (clSub_id Δ')).cast (path_id q) (path_id p) (ty_id U)

/-- **The computed parts of a narrowed call typing are the narrowed parts.** -/
theorem appParts_gnarrowCore (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) {q p : Path (s,x)}
    {U : Ty (s,x)} (d : GTy (G.cons S) Δ' (.app q p) U) :
    appParts (gnarrowCore hs d) = (appParts d).narrow hs :=
  (appParts_gtm_cast (tm_id (.app q p)) (ty_id U)
      (sb_gty d idS (gctx_narrow hs) (clSub_id Δ'))).trans
    (congrArg
      (fun a : AppParts (G.cons S') Δ' (q.subst idS) (p.subst idS) (U.subst idS) =>
        a.cast (path_id q) (path_id p) (ty_id U))
      (appParts_sb d idS (gctx_narrow hs) (clSub_id Δ')))

/-- The same under a parameter. -/
theorem appParts_gnarrow {Δ : SCl s} (c : GSub G Δ S' S) {q p : Path (s,x)} {U : Ty (s,x)}
    (d : GTy (G.cons S) Δ.lift (.app q p) U) :
    appParts (gnarrow c d) = (appParts d).narrow (gweakenSub S' (fun _ _ => none) c) :=
  appParts_gnarrowCore (gweakenSub S' (fun _ _ => none) c) d

/-- The domain of the narrowed parts, as computed. -/
theorem parts_narrow_dom (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) {q p : Path (s,x)}
    {U : Ty (s,x)} (a : AppParts (G.cons S) Δ' q p U) :
    (a.narrow hs).dom = a.dom.subst idS := rfl

/-- The result of the narrowed parts, as computed. -/
theorem parts_narrow_res (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) {q p : Path (s,x)}
    {U : Ty (s,x)} (a : AppParts (G.cons S) Δ' q p U) :
    (a.narrow hs).res = a.res.subst (idS : PathSubst (s,x) (s,x)).lift := rfl

/-- **The domain is kept.** -/
theorem parts_narrow_dom_eq (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) {q p : Path (s,x)}
    {U : Ty (s,x)} (a : AppParts (G.cons S) Δ' q p U) : (a.narrow hs).dom = a.dom :=
  ty_id a.dom

/-- **The result is kept.** -/
theorem parts_narrow_res_eq (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) {q p : Path (s,x)}
    {U : Ty (s,x)} (a : AppParts (G.cons S) Δ' q p U) : (a.narrow hs).res = a.res :=
  ty_id_lift a.res

/-- The function typing of the narrowed parts is the accepted substitution of the function
typing at the narrowing family. -/
theorem parts_narrow_fn_sb (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) {q p : Path (s,x)}
    {U : Ty (s,x)} (a : AppParts (G.cons S) Δ' q p U) :
    HEq (a.narrow hs).fn (sb_gty a.fn idS (gctx_narrow hs) (clSub_id Δ')) :=
  parts_cast_fn (path_id q) (path_id p) (ty_id U) (a.sb idS (gctx_narrow hs) (clSub_id Δ'))

/-- **The function typing of the narrowed parts is the accepted narrowing of the function
typing.** -/
theorem parts_narrow_fn (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) {q p : Path (s,x)}
    {U : Ty (s,x)} (a : AppParts (G.cons S) Δ' q p U) :
    HEq (a.narrow hs).fn (gnarrowCore hs a.fn) :=
  (parts_narrow_fn_sb hs a).trans
    (gtm_cast_heq2 (tm_id (.path q)) (ty_id (.all a.dom a.res))
      (sb_gty a.fn idS (gctx_narrow hs) (clSub_id Δ'))).symm

/-- The argument typing of the narrowed parts is the accepted substitution of the argument
typing at the narrowing family. -/
theorem parts_narrow_arg_sb (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) {q p : Path (s,x)}
    {U : Ty (s,x)} (a : AppParts (G.cons S) Δ' q p U) :
    HEq (a.narrow hs).arg (sb_gty a.arg idS (gctx_narrow hs) (clSub_id Δ')) :=
  parts_cast_arg (path_id q) (path_id p) (ty_id U) (a.sb idS (gctx_narrow hs) (clSub_id Δ'))

/-- **The argument typing of the narrowed parts is the accepted narrowing of the argument
typing.** -/
theorem parts_narrow_arg (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) {q p : Path (s,x)}
    {U : Ty (s,x)} (a : AppParts (G.cons S) Δ' q p U) :
    HEq (a.narrow hs).arg (gnarrowCore hs a.arg) :=
  (parts_narrow_arg_sb hs a).trans
    (gtm_cast_heq2 (tm_id (.path p)) (ty_id a.dom)
      (sb_gty a.arg idS (gctx_narrow hs) (clSub_id Δ'))).symm

/-- **The wrappers of the narrowed parts are the wrappers along the narrowing family**, each
comparison by the accepted `sb_gsub`, in order. -/
theorem parts_narrow_wraps (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) {q p : Path (s,x)}
    {U : Ty (s,x)} (a : AppParts (G.cons S) Δ' q p U) :
    HEq (a.narrow hs).wraps (sbWraps idS (gctx_narrow hs) (clSub_id Δ') a.wraps) :=
  (parts_cast_wraps (path_id q) (path_id p) (ty_id U)
      (a.sb idS (gctx_narrow hs) (clSub_id Δ'))).trans
    (parts_sb_wraps_heq idS (gctx_narrow hs) (clSub_id Δ') a)

/-- **As many wrappers.** -/
theorem parts_narrow_length (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) {q p : Path (s,x)}
    {U : Ty (s,x)} (a : AppParts (G.cons S) Δ' q p U) :
    (a.narrow hs).wraps.length = a.wraps.length :=
  (parts_cast_length (path_id q) (path_id p) (ty_id U)
      (a.sb idS (gctx_narrow hs) (clSub_id Δ'))).trans
    (parts_sb_length idS (gctx_narrow hs) (clSub_id Δ') a)

/-- **Reconstruction**: the typing of the narrowed parts is the accepted narrowing of the
typing of the parts. -/
theorem parts_narrow_typing (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) {q p : Path (s,x)}
    {U : Ty (s,x)} (a : AppParts (G.cons S) Δ' q p U) :
    (a.narrow hs).typing = gnarrowCore hs a.typing :=
  (parts_cast_typing (path_id q) (path_id p) (ty_id U)
      (a.sb idS (gctx_narrow hs) (clSub_id Δ'))).trans
    (congrArg (gtm_cast (tm_id (.app q p)) (ty_id U))
      (parts_sb_typing idS (gctx_narrow hs) (clSub_id Δ') a))

/-- **Reconstruction of the actual narrowed typing.** -/
theorem appParts_gnarrowCore_plug (hs : GSub (G.cons S') Δ' S'.weaken S.weaken)
    {q p : Path (s,x)} {U : Ty (s,x)} (d : GTy (G.cons S) Δ' (.app q p) U) :
    ((appParts d).narrow hs).typing = gnarrowCore hs d :=
  (parts_narrow_typing hs (appParts d)).trans
    (congrArg (fun z : GTy (G.cons S) Δ' (.app q p) U => gnarrowCore hs z)
      (appParts_typing d))

/-- **The narrowing family at the narrowed variable**: a function typing or an argument
typing that is the variable rule at the narrowed variable becomes the variable rule under the
comparison of the narrowing, although the path substitution is the identity. -/
theorem sb_var_narrow_here (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) {T : Ty (s,x)}
    (h : (G.cons S).lookup .here = T) :
    sb_gty (.ty_var h : GTy (G.cons S) Δ' (.path (.var .here)) T) idS (gctx_narrow hs)
        (clSub_id Δ')
      = gretype (congrArg (fun T => T.subst idS) h)
          (gretype (ty_id _).symm (.ty_sub (.ty_var rfl) hs)) := rfl

/-- At an older variable: the variable rule. -/
theorem sb_var_narrow_there (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) {T : Ty (s,x)}
    (y : BVar s .var) (h : (G.cons S).lookup (.there y) = T) :
    sb_gty (.ty_var h : GTy (G.cons S) Δ' (.path (.var (.there y))) T) idS (gctx_narrow hs)
        (clSub_id Δ')
      = gretype (congrArg (fun T => T.subst idS) h)
          (gretype (ty_id _).symm
            (.ty_var rfl : GTy (G.cons S') Δ' (.path (.var (.there y)))
              ((G.cons S').lookup (.there y)))) := rfl

/-! ## Narrowing, then a path for the newest variable -/

/-- **The base of the comparison call**: the parts of the stored call typing narrowed by the
domain comparison, and then along the substitution of the argument, in the accepted order. -/
theorem appParts_gsubst_gnarrow {Δ : SCl s} (c : GSub G Δ S' S) {p₀ : Path s}
    (dp : GTy G Δ (.path p₀) S') {q p : Path (s,x)} {U : Ty (s,x)}
    (d : GTy (G.cons S) Δ.lift (.app q p) U) :
    appParts (gsubst_tm dp (gnarrow c d))
      = ((appParts d).narrow (gweakenSub S' (fun _ _ => none) c)).sb (PathSubst.one p₀)
          (GCtxSub.one_cons dp) (ClSub.one Δ p₀) :=
  (appParts_gsubst dp (gnarrow c d)).trans
    (congrArg
      (fun a : AppParts (G.cons S') Δ.lift q p U =>
        a.sb (PathSubst.one p₀) (GCtxSub.one_cons dp) (ClSub.one Δ p₀))
      (appParts_gnarrow c d))

/-- **Reconstruction of the actual typing.** -/
theorem appParts_gsubst_gnarrow_plug {Δ : SCl s} (c : GSub G Δ S' S) {p₀ : Path s}
    (dp : GTy G Δ (.path p₀) S') {q p : Path (s,x)} {U : Ty (s,x)}
    (d : GTy (G.cons S) Δ.lift (.app q p) U) :
    (((appParts d).narrow (gweakenSub S' (fun _ _ => none) c)).sb (PathSubst.one p₀)
        (GCtxSub.one_cons dp) (ClSub.one Δ p₀)).typing
      = gsubst_tm dp (gnarrow c d) :=
  (congrArg AppParts.typing (appParts_gsubst_gnarrow c dp d).symm).trans
    (appParts_typing (gsubst_tm dp (gnarrow c d)))

end

end CallParts

import AllocDecomp.Checks

/-!
# The parts of a call typing along the accepted substitution (GDOT-64, new)

For a typing `d` of an application `q p` at `U`, the accepted extraction `appParts d`
(GDOT-50) is the application rule under its subsumptions:

```text
dom,  res,  fn : q : ∀(dom) res,  arg : p : dom,  wraps : res[p] ⟶ U      (appParts d).typing = d
```

**The accepted substitution at the application rule** (`sb_app`, by computation):

```text
sb_gty (ty_all_elim df d₂) σ hG hΔ
  = gretype (Ty.substPath_subst T p σ).symm (ty_all_elim (sb_gty df σ hG hΔ) (sb_gty d₂ σ hG hΔ))
```

The application rule on the substituted premises is at `res[σ↑][p[σ]]`; the substituted typing
is at `res[p][σ]`.  The substituted wrappers therefore start at `res[p][σ]`, and the wrappers of
the mapped parts must start at `res[σ↑][p[σ]]`.

**Two transports of a list of comparisons.**  The accepted `Wraps.retype` moves the last type.
`Wraps.restart` moves the first type.  Both are transports along an equation; no comparison is
added, removed or changed:

* `restart_heq`, `retype_wraps_heq`: the same list; `restart_length`, `retype_length`: as many
  comparisons; `restart_snoc`: the last comparison is the last comparison; `restart_nil`: the
  empty list at the new first type is the empty list moved along the equation of its last
  type.
* `restart_app`, `retype_app`: around a typing.

**Parts at equal indices.**

* `AppParts.retype`, `appParts_gretype`: the parts of a typing moved by `gretype` along an
  equation of its type: the wrappers moved at their last type.  `parts_retype_typing`.
* `AppParts.cast`, `appParts_gtm_cast`: the parts of a typing moved by the accepted `gtm_cast`
  along an equation of applications and an equation of types.  The equation of applications
  gives one equation for the function path and one for the argument path.  The function typing
  and the argument typing are moved along the equation of their path; the wrappers along the
  equation `res[p] = res[p']` of their first type and along the equation of their last type;
  the domain and the result are kept.  `parts_cast_dom`, `parts_cast_res`, `parts_cast_fn`,
  `parts_cast_arg`, `parts_cast_wraps`, `parts_cast_length`, `parts_cast_typing`.

**The mapped parts** `a.sb σ hG hΔ` (`AppParts.sb`), for a substitution `σ` with its data
`hG : GCtxSub σ G₁ G₂ Δ₂`, the typing of every image, and `hΔ : ClSub σ Δ₁ Δ₂`:

```text
dom[σ],   res[σ↑],   sb_gty a.fn σ hG hΔ,   sb_gty a.arg σ hG hΔ,
(sbWraps σ hG hΔ a.wraps).restart (Ty.substPath_subst a.res p σ)
```

The family `hG` is kept as given: at a variable the accepted substitution is the typing that
`hG` gives, which may contain comparisons, so the function premise and the argument premise of
the mapped parts may have comparisons that the given ones do not have.  They are inside those
premises.  The outer comparisons are those of the given parts, each through the accepted
`sb_gsub`, in their order (`parts_sb_snoc`, `parts_sb_length`, `parts_sb_wraps_heq`).

**The equation** (`appParts_sb`), for every typing `d` of an application and every
substitution with its data:

```text
appParts (sb_gty d σ hG hΔ) = (appParts d).sb σ hG hΔ
```

An equality of records at the computed extraction of the actual substituted typing.

* `appParts_sb_app`: at the application rule: the substituted premises and the empty list.
* `appParts_sb_sub`: at subsumption: the parts of the substituted premise, with the accepted
  substitution of the comparison as one more wrapper.  By computation.
* `parts_sb_typing`: **reconstruction**: the typing of the mapped parts is the accepted
  substitution of the typing of the parts.  `appParts_sb_typing`: the computed parts of that
  typing are the mapped parts.  `appParts_sb_plug`: the typing of the mapped parts of
  `appParts d` is the actual `sb_gty d σ hG hΔ`.

No statement of this file has a certificate, an image condition, a spine-class condition, a
lookup equation or a witness among its hypotheses.  The equation is about a given typing of an
application: it does not say that the image of a function variable is a variable, nor that a
declared type is the function type of the mapped parts.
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

/-! ## A list of comparisons at an equal first type -/

/-- **A list of comparisons moved along an equation of its first type.**  The accepted
`Wraps.retype` moves the last type. -/
def _root_.SubCall.Wraps.restart {T T' U : Ty s} (h : T = T') (w : Wraps G Δ T U) :
    Wraps G Δ T' U :=
  h ▸ w

theorem restart_rfl {T U : Ty s} (w : Wraps G Δ T U) : w.restart rfl = w := rfl

/-- The list is the same list. -/
theorem restart_heq {T T' U : Ty s} (h : T = T') (w : Wraps G Δ T U) :
    HEq (w.restart h) w := by
  subst h
  exact HEq.rfl

/-- The empty list at the new first type is the empty list moved along the equation of its
last type. -/
theorem restart_nil {T T' : Ty s} (h : T = T') :
    (Wraps.nil : Wraps G Δ T T).restart h = (Wraps.nil : Wraps G Δ T' T').retype h.symm := by
  subst h
  rfl

/-- **The comparisons are kept, in their order**: the last one is the last one. -/
theorem restart_snoc {T T' U V : Ty s} (h : T = T') (w : Wraps G Δ T U) (c : GSub G Δ U V) :
    (Wraps.snoc w c).restart h = .snoc (w.restart h) c := by
  subst h
  rfl

/-- **As many comparisons.** -/
theorem restart_length {T T' U : Ty s} (h : T = T') (w : Wraps G Δ T U) :
    (w.restart h).length = w.length := by
  subst h
  rfl

/-- **Around a typing**: the moved list around a typing at the new first type is the list
around that typing moved back along the equation. -/
theorem restart_app {T T' U : Ty s} (h : T = T') (w : Wraps G Δ T U) {e : Tm s}
    (d : GTy G Δ e T') : (w.restart h).app d = w.app (gretype h.symm d) := by
  subst h
  rfl

/-- The same at the last type: the accepted `Wraps.retype` around a typing. -/
theorem retype_app {T U U' : Ty s} (h : U = U') (w : Wraps G Δ T U) {e : Tm s}
    (d : GTy G Δ e T) : (w.retype h).app d = gretype h (w.app d) := by
  subst h
  rfl

theorem retype_length {T U U' : Ty s} (h : U = U') (w : Wraps G Δ T U) :
    (w.retype h).length = w.length := by
  subst h
  rfl

/-- The list moved along an equation of its last type is the same list. -/
theorem retype_wraps_heq {T U U' : Ty s} (h : U = U') (w : Wraps G Δ T U) :
    HEq (w.retype h) w := by
  subst h
  exact HEq.rfl

/-! ## Call parts at equal indices -/

/-- **Parts at an equal type**: the wrappers moved along the equation of their last type; the
domain, the result, the function typing and the argument typing are kept. -/
def _root_.SubCall.AppParts.retype {q p : Path s} {U U' : Ty s} (h : U = U')
    (a : AppParts G Δ q p U) : AppParts G Δ q p U' :=
  ⟨a.dom, a.res, a.fn, a.arg, a.wraps.retype h⟩

theorem parts_retype_rfl {q p : Path s} {U : Ty s} (a : AppParts G Δ q p U) :
    a.retype rfl = a := rfl

/-- **The parts of a typing moved along an equation of its type.** -/
theorem appParts_gretype {q p : Path s} {U U' : Ty s} (h : U = U')
    (d : GTy G Δ (.app q p) U) : appParts (gretype h d) = (appParts d).retype h := by
  subst h
  rfl

/-- Its typing is the typing of the parts, moved. -/
theorem parts_retype_typing {q p : Path s} {U U' : Ty s} (h : U = U')
    (a : AppParts G Δ q p U) : (a.retype h).typing = gretype h a.typing :=
  retype_app h a.wraps a.base

/-- **Parts at an equal function path, an equal argument path and an equal type.**  The
function typing and the argument typing are moved along the equation of their path by the
accepted `gtm_cast`; the wrappers are moved along the equation `res[p] = res[p']` of their
first type and along the equation of their last type; the domain and the result are kept. -/
def _root_.SubCall.AppParts.cast {q q' p p' : Path s} {U U' : Ty s} (hq : q = q')
    (hp : p = p') (hU : U = U') (a : AppParts G Δ q p U) : AppParts G Δ q' p' U' :=
  ⟨a.dom, a.res, gtm_cast (congrArg Tm.path hq) rfl a.fn,
    gtm_cast (congrArg Tm.path hp) rfl a.arg,
    (a.wraps.restart (congrArg a.res.substPath hp)).retype hU⟩

theorem parts_cast_rfl {q p : Path s} {U : Ty s} (a : AppParts G Δ q p U) :
    a.cast rfl rfl rfl = a := rfl

/-- **The parts of a typing moved by the accepted `gtm_cast`** along an equation of
applications and an equation of types: the parts, moved along the equations of the two paths
and of the type. -/
theorem appParts_gtm_cast {q q' p p' : Path s} {U U' : Ty s}
    (he : Tm.app q p = Tm.app q' p') (hU : U = U') (d : GTy G Δ (.app q p) U) :
    appParts (gtm_cast he hU d)
      = (appParts d).cast (Tm.app.inj he).1 (Tm.app.inj he).2 hU := by
  cases he
  subst hU
  rfl

theorem parts_cast_dom {q q' p p' : Path s} {U U' : Ty s} (hq : q = q') (hp : p = p')
    (hU : U = U') (a : AppParts G Δ q p U) : (a.cast hq hp hU).dom = a.dom := rfl

theorem parts_cast_res {q q' p p' : Path s} {U U' : Ty s} (hq : q = q') (hp : p = p')
    (hU : U = U') (a : AppParts G Δ q p U) : (a.cast hq hp hU).res = a.res := rfl

/-- The function typing is the same derivation. -/
theorem parts_cast_fn {q q' p p' : Path s} {U U' : Ty s} (hq : q = q') (hp : p = p')
    (hU : U = U') (a : AppParts G Δ q p U) : HEq (a.cast hq hp hU).fn a.fn :=
  gtm_cast_heq2 (congrArg Tm.path hq) rfl a.fn

/-- The argument typing is the same derivation. -/
theorem parts_cast_arg {q q' p p' : Path s} {U U' : Ty s} (hq : q = q') (hp : p = p')
    (hU : U = U') (a : AppParts G Δ q p U) : HEq (a.cast hq hp hU).arg a.arg :=
  gtm_cast_heq2 (congrArg Tm.path hp) rfl a.arg

/-- **As many wrappers.** -/
theorem parts_cast_length {q q' p p' : Path s} {U U' : Ty s} (hq : q = q') (hp : p = p')
    (hU : U = U') (a : AppParts G Δ q p U) :
    (a.cast hq hp hU).wraps.length = a.wraps.length :=
  (retype_length hU _).trans (restart_length _ a.wraps)

/-- The wrappers are the same list. -/
theorem parts_cast_wraps {q q' p p' : Path s} {U U' : Ty s} (hq : q = q') (hp : p = p')
    (hU : U = U') (a : AppParts G Δ q p U) : HEq (a.cast hq hp hU).wraps a.wraps := by
  subst hq
  subst hp
  subst hU
  exact HEq.rfl

/-- **Its typing is the typing of the parts, moved by the accepted `gtm_cast`.** -/
theorem parts_cast_typing {q q' p p' : Path s} {U U' : Ty s} (hq : q = q') (hp : p = p')
    (hU : U = U') (a : AppParts G Δ q p U) :
    (a.cast hq hp hU).typing
      = gtm_cast (show Tm.app q p = Tm.app q' p' from hq ▸ hp ▸ rfl) hU a.typing := by
  subst hq
  subst hp
  subst hU
  rfl

end

/-! ## The parts along a substitution -/

section
variable {s t : Sig} {G₁ : Ctx s} {Δ₁ : SCl s} {G₂ : Ctx t} {Δ₂ : SCl t}

/-- **The accepted substitution at the application rule**: the application rule on the
substituted premises, moved along the accepted equation of the opened result type. -/
theorem sb_app {q p : Path s} {S : Ty s} {T : Ty (s,x)} (df : GTy G₁ Δ₁ (.path q) (.all S T))
    (d₂ : GTy G₁ Δ₁ (.path p) S) (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂)
    (hΔ : ClSub σ Δ₁ Δ₂) :
    sb_gty (.ty_all_elim df d₂) σ hG hΔ
      = gretype (Ty.substPath_subst T p σ).symm
          (.ty_all_elim (T := T.subst σ.lift) (sb_gty df σ hG hΔ) (sb_gty d₂ σ hG hΔ)) := rfl

/-- **The parts along a substitution with its data.**

* the domain and the result: `dom[σ]`, `res[σ↑]`;
* the function typing and the argument typing: their accepted substitutions, with the given
  typing family `hG` and the given statement `hΔ` on the claims;
* the wrappers: each comparison by the accepted `sb_gsub`, in order (`sbWraps`), and the
  list moved along the accepted equation `res[p][σ] = res[σ↑][p[σ]]` of its first type. -/
def _root_.SubCall.AppParts.sb (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂)
    (hΔ : ClSub σ Δ₁ Δ₂) {q p : Path s} {U : Ty s} (a : AppParts G₁ Δ₁ q p U) :
    AppParts G₂ Δ₂ (q.subst σ) (p.subst σ) (U.subst σ) :=
  ⟨a.dom.subst σ, a.res.subst σ.lift, sb_gty a.fn σ hG hΔ, sb_gty a.arg σ hG hΔ,
    (sbWraps σ hG hΔ a.wraps).restart (Ty.substPath_subst a.res p σ)⟩

theorem parts_sb_dom (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂)
    {q p : Path s} {U : Ty s} (a : AppParts G₁ Δ₁ q p U) :
    (a.sb σ hG hΔ).dom = a.dom.subst σ := rfl

theorem parts_sb_res (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂)
    {q p : Path s} {U : Ty s} (a : AppParts G₁ Δ₁ q p U) :
    (a.sb σ hG hΔ).res = a.res.subst σ.lift := rfl

/-- **The function typing is the accepted substitution of the function typing.** -/
theorem parts_sb_fn (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂)
    {q p : Path s} {U : Ty s} (a : AppParts G₁ Δ₁ q p U) :
    (a.sb σ hG hΔ).fn = sb_gty a.fn σ hG hΔ := rfl

/-- **The argument typing is the accepted substitution of the argument typing.** -/
theorem parts_sb_arg (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂)
    {q p : Path s} {U : Ty s} (a : AppParts G₁ Δ₁ q p U) :
    (a.sb σ hG hΔ).arg = sb_gty a.arg σ hG hΔ := rfl

/-- The wrappers, with the equation of their first type. -/
theorem parts_sb_wraps (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂)
    {q p : Path s} {U : Ty s} (a : AppParts G₁ Δ₁ q p U) :
    (a.sb σ hG hΔ).wraps
      = (sbWraps σ hG hΔ a.wraps).restart (Ty.substPath_subst a.res p σ) := rfl

/-- The wrappers are the substituted list. -/
theorem parts_sb_wraps_heq (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂)
    (hΔ : ClSub σ Δ₁ Δ₂) {q p : Path s} {U : Ty s} (a : AppParts G₁ Δ₁ q p U) :
    HEq (a.sb σ hG hΔ).wraps (sbWraps σ hG hΔ a.wraps) :=
  restart_heq _ _

/-- A substituted list has as many comparisons. -/
theorem sbWraps_length (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂)
    {T : Ty s} : {U : Ty s} → (w : Wraps G₁ Δ₁ T U) → (sbWraps σ hG hΔ w).length = w.length
  | _, .nil => rfl
  | _, .snoc w _ => congrArg (· + 1) (sbWraps_length σ hG hΔ w)

/-- **As many wrappers.** -/
theorem parts_sb_length (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂)
    {q p : Path s} {U : Ty s} (a : AppParts G₁ Δ₁ q p U) :
    (a.sb σ hG hΔ).wraps.length = a.wraps.length :=
  (restart_length _ _).trans (sbWraps_length σ hG hΔ a.wraps)

/-- No wrapper: the empty list, at the equation of the opened result type. -/
theorem parts_sb_nil (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂)
    {q p : Path s} {S : Ty s} {T : Ty (s,x)} (df : GTy G₁ Δ₁ (.path q) (.all S T))
    (d₂ : GTy G₁ Δ₁ (.path p) S) :
    (AppParts.mk S T df d₂ .nil).sb σ hG hΔ
      = ⟨S.subst σ, T.subst σ.lift, sb_gty df σ hG hΔ, sb_gty d₂ σ hG hΔ,
          (Wraps.nil : Wraps G₂ Δ₂ _ _).retype (Ty.substPath_subst T p σ).symm⟩ :=
  congrArg (AppParts.mk (S.subst σ) (T.subst σ.lift) (sb_gty df σ hG hΔ) (sb_gty d₂ σ hG hΔ))
    (restart_nil (Ty.substPath_subst T p σ))

/-- **One more wrapper**: the accepted substitution of the comparison, last. -/
theorem parts_sb_snoc (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂)
    {q p : Path s} {U V : Ty s} (a : AppParts G₁ Δ₁ q p U) (c : GSub G₁ Δ₁ U V) :
    (AppParts.mk a.dom a.res a.fn a.arg (.snoc a.wraps c)).sb σ hG hΔ
      = ⟨(a.sb σ hG hΔ).dom, (a.sb σ hG hΔ).res, (a.sb σ hG hΔ).fn, (a.sb σ hG hΔ).arg,
          .snoc (a.sb σ hG hΔ).wraps (sb_gsub c σ hG hΔ)⟩ :=
  congrArg
    (AppParts.mk (a.dom.subst σ) (a.res.subst σ.lift) (sb_gty a.fn σ hG hΔ)
      (sb_gty a.arg σ hG hΔ))
    (restart_snoc (Ty.substPath_subst a.res p σ) (sbWraps σ hG hΔ a.wraps)
      (sb_gsub c σ hG hΔ))

/-- **Reconstruction**: the typing of the mapped parts is the accepted substitution of the
typing of the parts. -/
theorem parts_sb_typing (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂)
    {q p : Path s} {U : Ty s} (a : AppParts G₁ Δ₁ q p U) :
    (a.sb σ hG hΔ).typing = sb_gty a.typing σ hG hΔ :=
  (restart_app (Ty.substPath_subst a.res p σ) (sbWraps σ hG hΔ a.wraps)
      (.ty_all_elim (T := a.res.subst σ.lift) (sb_gty a.fn σ hG hΔ)
        (sb_gty a.arg σ hG hΔ))).trans
    (sb_wraps σ hG hΔ a.base a.wraps).symm

/-- **The computed parts of the substituted typing of given parts are the mapped parts.** -/
theorem appParts_sb_typing (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂)
    {q p : Path s} {U : Ty s} (a : AppParts G₁ Δ₁ q p U) :
    appParts (sb_gty a.typing σ hG hΔ) = a.sb σ hG hΔ :=
  (congrArg appParts (parts_sb_typing σ hG hΔ a).symm).trans
    (appParts_wraps (sb_gty a.fn σ hG hΔ) (sb_gty a.arg σ hG hΔ) (a.sb σ hG hΔ).wraps)

/-- **The computed parts of a substituted call typing are the mapped parts of the computed
parts of the typing**, for every typing of an application and every substitution with its
data. -/
theorem appParts_sb {q p : Path s} {U : Ty s} (d : GTy G₁ Δ₁ (.app q p) U)
    (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) :
    appParts (sb_gty d σ hG hΔ) = (appParts d).sb σ hG hΔ :=
  (congrArg (fun z : GTy G₁ Δ₁ (.app q p) U => appParts (sb_gty z σ hG hΔ))
      (appParts_typing d).symm).trans
    (appParts_sb_typing σ hG hΔ (appParts d))

/-- **Reconstruction of the actual substituted typing** from the mapped parts of the computed
parts. -/
theorem appParts_sb_plug {q p : Path s} {U : Ty s} (d : GTy G₁ Δ₁ (.app q p) U)
    (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) :
    ((appParts d).sb σ hG hΔ).typing = sb_gty d σ hG hΔ :=
  (parts_sb_typing σ hG hΔ (appParts d)).trans
    (congrArg (fun z : GTy G₁ Δ₁ (.app q p) U => sb_gty z σ hG hΔ) (appParts_typing d))

/-- At the application rule: the substituted premises and no comparison. -/
theorem appParts_sb_app {q p : Path s} {S : Ty s} {T : Ty (s,x)}
    (df : GTy G₁ Δ₁ (.path q) (.all S T)) (d₂ : GTy G₁ Δ₁ (.path p) S) (σ : PathSubst s t)
    (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) :
    appParts (sb_gty (.ty_all_elim df d₂) σ hG hΔ)
      = ⟨S.subst σ, T.subst σ.lift, sb_gty df σ hG hΔ, sb_gty d₂ σ hG hΔ,
          (Wraps.nil : Wraps G₂ Δ₂ _ _).retype (Ty.substPath_subst T p σ).symm⟩ :=
  (appParts_sb (.ty_all_elim df d₂) σ hG hΔ).trans (parts_sb_nil σ hG hΔ df d₂)

/-- At subsumption: the parts of the substituted premise, with the accepted substitution of
the comparison as one more wrapper. -/
theorem appParts_sb_sub {q p : Path s} {T U : Ty s} (d : GTy G₁ Δ₁ (.app q p) T)
    (c : GSub G₁ Δ₁ T U) (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂)
    (hΔ : ClSub σ Δ₁ Δ₂) :
    appParts (sb_gty (.ty_sub d c) σ hG hΔ)
      = ⟨(appParts (sb_gty d σ hG hΔ)).dom, (appParts (sb_gty d σ hG hΔ)).res,
          (appParts (sb_gty d σ hG hΔ)).fn, (appParts (sb_gty d σ hG hΔ)).arg,
          .snoc (appParts (sb_gty d σ hG hΔ)).wraps (sb_gsub c σ hG hΔ)⟩ := rfl

end

end CallParts

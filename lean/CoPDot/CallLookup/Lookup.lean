import CallParts.Checks

/-!
# The declaration of the function variable at a mapped call typing (GDOT-65, new)

One premise of the declared-type case `Ready.decl` of GDOT-59 (accepted, unchanged), at a
typing `d` whose computed base is the call `x p`:

```text
hx : G.lookup x = ∀((appParts ((split d).baseAt hb)).dom) (appParts ((split d).baseAt hb)).res
```

This file is about that equation at a call typing that the accepted substitution or the
accepted narrowing returns.  It is not about the other premises of `Ready.decl`, and it does
not give a witness.

**The function type of the parts** (`AppParts.fnTy`): `∀(dom) res`.  `fnTy_baseAt`,
`decl_slot_iff`, `decl_slot`: at a typing `B` of an application, the premise above is the
equation `G.lookup x = (appParts B).fnTy`, by the accepted `split_app` and `Split.baseAt`.

**Any substitution with its data.**  `fnTy_sb`, `fnTy_sb_all`: by the equation of GDOT-64 the
function type of the computed parts of `sb_gty d σ hG hΔ` is `(∀(dom) res)[σ]`, that is
`∀(dom[σ]) res[σ↑]`.  `lookup_sb` gives the lookup equation of a target variable `y` at those
computed parts from two premises:

```text
hx : G₁.lookup x = (appParts d).fnTy            the source equation
hl : G₂.lookup y = (G₁.lookup x)[σ]             the declaration of y
```

`sbAt`, `sbAt_parts`, `sbAt_fnTy`, `lookup_sbAt`: the same at the typing whose function path
is `y`, moved along a third premise `hv : σ.var x = .var y`.  The typing family `hG` gives a
typing of the image of `x`.  It gives neither `hv` nor `hl`.  The statements below derive
them from the two accepted operations, or leave exactly one equation.

**Removal of the newest variable** (`gsubst_tm dp d`, with `dp : p₀ : V`, at
`PathSubst.one p₀`, `GCtxSub.one_cons dp`, `ClSub.one`).

* **An older function variable** `y↑`.  `one_var_there`: its image is `y`.
  `lookup_one_there`: `G.lookup y = ((G, z : V).lookup y↑)[p₀]`, by the pinned lookup
  (`lookup_cons_there`) and `Ty.weaken_substPath`.  **`lookup_gsubst_there`**: from the source
  equation alone, `G.lookup y` is the function type of the computed parts of the actual
  `gsubst_tm dp d`.  `lookup_gsubst_there_all`: with the result under the lifted substitution.
* **The removed function variable.**  `one_var_here`: its image is the path `p₀`.
  `fnTy_gsubst_here`: under the source equation the function type of the computed parts is
  the type `V` of the removed binder (`lookup_one_here`).  **`lookup_gsubst_here_iff`**: for
  any variable `y`, `G.lookup y` is that function type exactly when `G.lookup y = V`.  This is
  an equation between types, for every `y`.  `Ready.decl` asks for it at the function variable
  of the call; the statement does not say that `y` is the image of the removed variable.
  **`lookup_gsubst_here`**: the path is the variable `y` (in the type of `dp`), and the
  residual premise is `hy : G.lookup y = V`.  `lookup_gsubst_here_at`: the same for a
  path `p₀` with the premise `hv : p₀ = .var y`, at the typing moved along it.  The typing
  `dp : y : V` is not used as evidence for `hy`: it can be a subsumption.  `gsubst_here_fn`:
  the function premise of the mapped parts is `dp`, with every comparison of it.

**Narrowing of the newest declaration** (`gnarrowCore hs d`, from `G, z : S` to `G, z : S'`,
at `idS`, `gctx_narrow hs`, `clSub_id`; `gnarrow c d` under a parameter).

* `fnTy_gnarrowCore`, `fnTy_gnarrow`: the function type of the computed parts of the narrowed
  typing is that of the given parts (`parts_narrow_dom_eq`, `parts_narrow_res_eq`).
* **An older function variable.**  `lookup_narrow_there`: the same declaration in the two
  contexts.  `lookup_gnarrowCore_there_iff`, **`lookup_gnarrowCore_there`**,
  `lookup_gnarrow_there`: the target equation holds exactly when the source equation holds.
* **The narrowed function variable.**  **`lookup_gnarrowCore_here_iff`**,
  `lookup_gnarrow_here_iff`: under the source equation the target equation holds exactly when
  `S'↑ = S↑`.  `lookup_gnarrowCore_here`, `lookup_gnarrow_here`: from that equation.
  `lookup_gnarrowCore_here_eq`, `lookup_gnarrow_here_eq`: **`S' = S` is a sufficient case**; it
  is not stated to be necessary.  The comparison `hs` is a subtyping derivation and is not
  used for any of these equations.  `gnarrow_here_fn`: it stays in the function premise.

**Narrowing, then removal** (`lookup_gsubst_gnarrow_there`): an older function variable
through the base `gsubst_tm dp (gnarrow c d)` of the comparison call, by the two results in
the accepted order.

No statement here has a certificate, an image condition, a spine-class condition or a witness
among its hypotheses, and none concludes one.  The lookup hypotheses are: the source equation
`hx`; the residual equations `hl` (any substitution), `hy` (the removed variable) and `he` (the
narrowed variable); the equation `h` at the parts of the typing in `decl_slot`; and the premise
`h` of the variable rule in `gsubst_here_fn` and `gnarrow_here_fn`.  The hypothesis on the
image of the function variable is `hv`; `hb` is the equation of the base term that
`Ready.decl` takes; `hs` and `c` are the comparison of the narrowing.
-/

namespace CallLookup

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
open CallParts
section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-! ## The function type of the parts, and the lookup premise of the declared-type case -/

/-- **The function type of the application rule of the parts.** -/
abbrev _root_.SubCall.AppParts.fnTy {q p : Path s} {U : Ty s} (a : AppParts G Δ q p U) :
    Ty s :=
  .all a.dom a.res

/-- **At a typing of an application the parts at the computed base have the function type of
the parts of the typing**: the accepted decomposition of an application is the stop, and the
base typing at the named term is the typing. -/
theorem fnTy_baseAt {q p : Path s} {U : Ty s} (B : GTy G Δ (.app q p) U)
    (hb : (split B).base = .app q p) :
    (appParts ((split B).baseAt hb)).fnTy = (appParts B).fnTy := by
  have key : ∀ (r : Split G Δ (.app q p) U) (hb : r.base = .app q p), r = .stop B →
      (appParts (r.baseAt hb)).fnTy = (appParts B).fnTy := by
    intro r hb e
    subst e
    rfl
  exact key (split B) hb (split_app B)

/-- **The lookup premise of the declared-type case at a call typing** is the equation between
the declaration of the function variable and the function type of the parts of the typing. -/
theorem decl_slot_iff {x : BVar s .var} {p : Path s} {U : Ty s}
    (B : GTy G Δ (.app (.var x) p) U) (hb : (split B).base = .app (.var x) p) :
    G.lookup x
        = .all (appParts ((split B).baseAt hb)).dom (appParts ((split B).baseAt hb)).res
      ↔ G.lookup x = (appParts B).fnTy :=
  ⟨fun h => h.trans (fnTy_baseAt B hb), fun h => h.trans (fnTy_baseAt B hb).symm⟩

/-- The premise, from the equation at the parts of the typing. -/
theorem decl_slot {x : BVar s .var} {p : Path s} {U : Ty s} (B : GTy G Δ (.app (.var x) p) U)
    (hb : (split B).base = .app (.var x) p) (h : G.lookup x = (appParts B).fnTy) :
    G.lookup x
      = .all (appParts ((split B).baseAt hb)).dom (appParts ((split B).baseAt hb)).res :=
  (decl_slot_iff B hb).mpr h

/-! ## The pinned lookup at a variable binder -/

/-- The declaration of the newest variable is the weakened type of its binder. -/
theorem lookup_cons_here (G : Ctx s) (V : Ty s) : (G.cons V).lookup .here = V.weaken := rfl

/-- The declaration of an older variable is its weakened declaration. -/
theorem lookup_cons_there (G : Ctx s) (V : Ty s) (y : BVar s .var) :
    (G.cons V).lookup (.there y) = (G.lookup y).weaken := rfl

end

/-! ## Any substitution: the two facts -/

section
variable {s t : Sig} {G₁ : Ctx s} {Δ₁ : SCl s} {G₂ : Ctx t} {Δ₂ : SCl t}

/-- **The function type of the computed parts of a substituted call typing is the substituted
function type of the parts**: `∀(dom[σ]) res[σ↑]`, by the equation of GDOT-64. -/
theorem fnTy_sb {q p : Path s} {U : Ty s} (d : GTy G₁ Δ₁ (.app q p) U) (σ : PathSubst s t)
    (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) :
    (appParts (sb_gty d σ hG hΔ)).fnTy = (appParts d).fnTy.subst σ :=
  congrArg AppParts.fnTy (appParts_sb d σ hG hΔ)

/-- The dependent result under the lifted substitution. -/
theorem fnTy_sb_all {q p : Path s} {U : Ty s} (d : GTy G₁ Δ₁ (.app q p) U)
    (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) :
    (appParts (sb_gty d σ hG hΔ)).fnTy
      = .all ((appParts d).dom.subst σ) ((appParts d).res.subst σ.lift) :=
  fnTy_sb d σ hG hΔ

/-- **The substituted typing at the variable that is the image of the function variable**:
the accepted substitution, moved along the equation of the function path. -/
def sbAt {x : BVar s .var} {p : Path s} {U : Ty s} (d : GTy G₁ Δ₁ (.app (.var x) p) U)
    (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) {y : BVar t .var}
    (hv : σ.var x = .var y) : GTy G₂ Δ₂ (.app (.var y) (p.subst σ)) (U.subst σ) :=
  gtm_cast (congrArg (fun q => Tm.app q (p.subst σ)) hv) rfl (sb_gty d σ hG hΔ)

/-- **Its computed parts**: the mapped parts, moved along the equation of the function
path. -/
theorem sbAt_parts {x : BVar s .var} {p : Path s} {U : Ty s}
    (d : GTy G₁ Δ₁ (.app (.var x) p) U) (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂)
    (hΔ : ClSub σ Δ₁ Δ₂) {y : BVar t .var} (hv : σ.var x = .var y) :
    appParts (sbAt d σ hG hΔ hv) = ((appParts d).sb σ hG hΔ).cast hv rfl rfl :=
  (appParts_gtm_cast (congrArg (fun q => Tm.app q (p.subst σ)) hv) rfl
      (sb_gty d σ hG hΔ)).trans
    (congrArg (fun a : AppParts G₂ Δ₂ (σ.var x) (p.subst σ) (U.subst σ) => a.cast hv rfl rfl)
      (appParts_sb d σ hG hΔ))

/-- The function type is that of the substituted typing. -/
theorem sbAt_fnTy {x : BVar s .var} {p : Path s} {U : Ty s}
    (d : GTy G₁ Δ₁ (.app (.var x) p) U) (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂)
    (hΔ : ClSub σ Δ₁ Δ₂) {y : BVar t .var} (hv : σ.var x = .var y) :
    (appParts (sbAt d σ hG hΔ hv)).fnTy = (appParts d).fnTy.subst σ :=
  congrArg AppParts.fnTy (sbAt_parts d σ hG hΔ hv)

/-- **The lookup equation at the computed parts of a substituted call typing**, from the
source equation and the declaration of a target variable `y`:

```text
G₁.lookup x = ∀(dom) res         G₂.lookup y = (G₁.lookup x)[σ]
```

The typing family `hG` gives a typing of the image of `x`; it does not give the second
equation. -/
theorem lookup_sb {x : BVar s .var} {p : Path s} {U : Ty s}
    (d : GTy G₁ Δ₁ (.app (.var x) p) U) (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂)
    (hΔ : ClSub σ Δ₁ Δ₂) {y : BVar t .var} (hx : G₁.lookup x = (appParts d).fnTy)
    (hl : G₂.lookup y = (G₁.lookup x).subst σ) :
    G₂.lookup y = (appParts (sb_gty d σ hG hΔ)).fnTy :=
  hl.trans ((congrArg (fun T => T.subst σ) hx).trans (fnTy_sb d σ hG hΔ).symm)

/-- **The same at the typing whose function path is the target variable**: with the third
fact, that the image of the function variable is that variable. -/
theorem lookup_sbAt {x : BVar s .var} {p : Path s} {U : Ty s}
    (d : GTy G₁ Δ₁ (.app (.var x) p) U) (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂)
    (hΔ : ClSub σ Δ₁ Δ₂) {y : BVar t .var} (hv : σ.var x = .var y)
    (hx : G₁.lookup x = (appParts d).fnTy) (hl : G₂.lookup y = (G₁.lookup x).subst σ) :
    G₂.lookup y = (appParts (sbAt d σ hG hΔ hv)).fnTy :=
  hl.trans ((congrArg (fun T => T.subst σ) hx).trans (sbAt_fnTy d σ hG hΔ hv).symm)

end

/-! ## Removal of the newest variable -/

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s} {p₀ : Path s} {V : Ty s}

/-- The image of an older variable is that variable. -/
theorem one_var_there (p₀ : Path s) (y : BVar s .var) :
    (PathSubst.one p₀).var (.there y) = .var y := rfl

/-- The image of the removed variable is the path. -/
theorem one_var_here (p₀ : Path s) : (PathSubst.one p₀).var .here = p₀ := rfl

/-- **The declaration of an older variable, after the removal**: its declaration in the
extended context, with the path for the removed variable.  By the pinned lookup and
`Ty.weaken_substPath`. -/
theorem lookup_one_there (G : Ctx s) (V : Ty s) (p₀ : Path s) (y : BVar s .var) :
    G.lookup y = ((G.cons V).lookup (.there y)).subst (PathSubst.one p₀) :=
  (Ty.weaken_substPath (G.lookup y) p₀).symm

/-- The declaration of the removed variable, with the path for it, is the type of its
binder. -/
theorem lookup_one_here (G : Ctx s) (V : Ty s) (p₀ : Path s) :
    ((G.cons V).lookup .here).subst (PathSubst.one p₀) = V :=
  Ty.weaken_substPath V p₀

/-- The function type of the computed parts after the removal. -/
theorem fnTy_gsubst (dp : GTy G Δ (.path p₀) V) {q p : Path (s,x)} {U : Ty (s,x)}
    (d : GTy (G.cons V) Δ.lift (.app q p) U) :
    (appParts (gsubst_tm dp d)).fnTy = (appParts d).fnTy.subst (PathSubst.one p₀) :=
  fnTy_sb d (PathSubst.one p₀) (GCtxSub.one_cons dp) (ClSub.one Δ p₀)

/-- **An older function variable.**  The call `y↑ p` under the removed binder becomes a call
of `y`, and the declaration of `y` is the function type of the computed parts of the actual
`gsubst_tm dp d`, from the source equation alone. -/
theorem lookup_gsubst_there (dp : GTy G Δ (.path p₀) V) {y : BVar s .var} {p : Path (s,x)}
    {U : Ty (s,x)} (d : GTy (G.cons V) Δ.lift (.app (.var (.there y)) p) U)
    (hx : (G.cons V).lookup (.there y) = (appParts d).fnTy) :
    G.lookup y = (appParts (gsubst_tm dp d)).fnTy :=
  lookup_sb d (PathSubst.one p₀) (GCtxSub.one_cons dp) (ClSub.one Δ p₀) hx
    (lookup_one_there G V p₀ y)

/-- The same, with the result under the lifted substitution. -/
theorem lookup_gsubst_there_all (dp : GTy G Δ (.path p₀) V) {y : BVar s .var}
    {p : Path (s,x)} {U : Ty (s,x)} (d : GTy (G.cons V) Δ.lift (.app (.var (.there y)) p) U)
    (hx : (G.cons V).lookup (.there y) = (appParts d).fnTy) :
    G.lookup y
      = .all ((appParts d).dom.subst (PathSubst.one p₀))
          ((appParts d).res.subst (PathSubst.one p₀).lift) :=
  (lookup_gsubst_there dp d hx).trans (fnTy_gsubst dp d)

/-- **The removed function variable: the function type.**  Under the source equation the
function type of the computed parts of `gsubst_tm dp d` is the type `V` of the removed
binder. -/
theorem fnTy_gsubst_here (dp : GTy G Δ (.path p₀) V) {p : Path (s,x)} {U : Ty (s,x)}
    (d : GTy (G.cons V) Δ.lift (.app (.var .here) p) U)
    (hx : (G.cons V).lookup .here = (appParts d).fnTy) :
    (appParts (gsubst_tm dp d)).fnTy = V :=
  (fnTy_gsubst dp d).trans
    ((congrArg (fun T => T.subst (PathSubst.one p₀)) hx).symm.trans (lookup_one_here G V p₀))

/-- **The removed function variable: the exact remaining equation.**  For any variable `y`,
its declaration is the function type of the computed parts exactly when it is `V`. -/
theorem lookup_gsubst_here_iff (dp : GTy G Δ (.path p₀) V) {p : Path (s,x)} {U : Ty (s,x)}
    (d : GTy (G.cons V) Δ.lift (.app (.var .here) p) U)
    (hx : (G.cons V).lookup .here = (appParts d).fnTy) (y : BVar s .var) :
    G.lookup y = (appParts (gsubst_tm dp d)).fnTy ↔ G.lookup y = V :=
  ⟨fun h => h.trans (fnTy_gsubst_here dp d hx), fun h => h.trans (fnTy_gsubst_here dp d hx).symm⟩

/-- **The removed function variable, replaced by a variable.**  The path is the variable `y`,
so the call `z p` becomes a call of `y`; with the declaration equation `G.lookup y = V` the
declaration of `y` is the function type of the computed parts.  The typing `dp` of `y` at `V`
is not used for this: it can be a subsumption. -/
theorem lookup_gsubst_here {y : BVar s .var} (dp : GTy G Δ (.path (.var y)) V)
    {p : Path (s,x)} {U : Ty (s,x)} (d : GTy (G.cons V) Δ.lift (.app (.var .here) p) U)
    (hx : (G.cons V).lookup .here = (appParts d).fnTy) (hy : G.lookup y = V) :
    G.lookup y = (appParts (gsubst_tm dp d)).fnTy :=
  (lookup_gsubst_here_iff dp d hx y).mpr hy

/-- **The same with the requirement on the path stated as an equation**: for any path `p₀`
with `p₀ = y`, at the typing moved along that equation. -/
theorem lookup_gsubst_here_at {y : BVar s .var} (hv : p₀ = .var y)
    (dp : GTy G Δ (.path p₀) V) {p : Path (s,x)} {U : Ty (s,x)}
    (d : GTy (G.cons V) Δ.lift (.app (.var .here) p) U)
    (hx : (G.cons V).lookup .here = (appParts d).fnTy) (hy : G.lookup y = V) :
    G.lookup y
      = (appParts
          (sbAt d (PathSubst.one p₀) (GCtxSub.one_cons dp) (ClSub.one Δ p₀)
            (y := y) hv)).fnTy :=
  lookup_sbAt d (PathSubst.one p₀) (GCtxSub.one_cons dp) (ClSub.one Δ p₀) hv hx
    (hy.trans (lookup_one_here G V p₀).symm)

/-- **The function premise is the given typing of the path**, moved along the equation of the
weakened declaration: every comparison of `dp` is kept. -/
theorem gsubst_here_fn (dp : GTy G Δ (.path p₀) V) {T : Ty (s,x)}
    (h : (G.cons V).lookup .here = T) :
    sb_gty (.ty_var h : GTy (G.cons V) Δ.lift (.path (.var .here)) T) (PathSubst.one p₀)
        (GCtxSub.one_cons dp) (ClSub.one Δ p₀)
      = gretype (congrArg (fun T => T.subst (PathSubst.one p₀)) h)
          (gretype (Ty.weaken_substPath V p₀).symm dp) := rfl

end

/-! ## Narrowing of the newest declaration -/

section
variable {s : Sig} {G : Ctx s} {S S' : Ty s} {Δ' : SCl (s,x)}

/-- The identity keeps every variable. -/
theorem id_var (z : BVar s .var) : (idS : PathSubst s s).var z = .var z := rfl

/-- **The function type of the computed parts of a narrowed call typing is the function type
of the parts**: the domain and the result are kept (`parts_narrow_dom_eq`,
`parts_narrow_res_eq`). -/
theorem fnTy_gnarrowCore (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) {q p : Path (s,x)}
    {U : Ty (s,x)} (d : GTy (G.cons S) Δ' (.app q p) U) :
    (appParts (gnarrowCore hs d)).fnTy = (appParts d).fnTy :=
  (congrArg AppParts.fnTy (appParts_gnarrowCore hs d)).trans
    ((congrArg (fun T => Ty.all T ((appParts d).narrow hs).res)
        (parts_narrow_dom_eq hs (appParts d))).trans
      (congrArg (Ty.all (appParts d).dom) (parts_narrow_res_eq hs (appParts d))))

/-- An older variable has the same declaration in the two contexts. -/
theorem lookup_narrow_there (G : Ctx s) (S S' : Ty s) (y : BVar s .var) :
    (G.cons S').lookup (.there y) = (G.cons S).lookup (.there y) := rfl

/-- **An older function variable**: its declaration is the function type of the computed
parts of the narrowed typing exactly when it is that of the parts of the given typing. -/
theorem lookup_gnarrowCore_there_iff (hs : GSub (G.cons S') Δ' S'.weaken S.weaken)
    {y : BVar s .var} {p : Path (s,x)} {U : Ty (s,x)}
    (d : GTy (G.cons S) Δ' (.app (.var (.there y)) p) U) :
    (G.cons S').lookup (.there y) = (appParts (gnarrowCore hs d)).fnTy
      ↔ (G.cons S).lookup (.there y) = (appParts d).fnTy :=
  ⟨fun h => h.trans (fnTy_gnarrowCore hs d), fun h => h.trans (fnTy_gnarrowCore hs d).symm⟩

/-- **An older function variable**: the target equation from the source one. -/
theorem lookup_gnarrowCore_there (hs : GSub (G.cons S') Δ' S'.weaken S.weaken)
    {y : BVar s .var} {p : Path (s,x)} {U : Ty (s,x)}
    (d : GTy (G.cons S) Δ' (.app (.var (.there y)) p) U)
    (hx : (G.cons S).lookup (.there y) = (appParts d).fnTy) :
    (G.cons S').lookup (.there y) = (appParts (gnarrowCore hs d)).fnTy :=
  (lookup_gnarrowCore_there_iff hs d).mpr hx

/-- **The narrowed function variable: the exact remaining equation.**  Under the source
equation, the smaller declaration is the function type of the computed parts of the narrowed
typing exactly when the two weakened declarations are equal. -/
theorem lookup_gnarrowCore_here_iff (hs : GSub (G.cons S') Δ' S'.weaken S.weaken)
    {p : Path (s,x)} {U : Ty (s,x)} (d : GTy (G.cons S) Δ' (.app (.var .here) p) U)
    (hx : (G.cons S).lookup .here = (appParts d).fnTy) :
    (G.cons S').lookup .here = (appParts (gnarrowCore hs d)).fnTy
      ↔ S'.weaken = S.weaken :=
  ⟨fun h => h.trans ((fnTy_gnarrowCore hs d).trans hx.symm),
    fun h => h.trans (hx.trans (fnTy_gnarrowCore hs d).symm)⟩

/-- The narrowed function variable, from the equation of the weakened declarations. -/
theorem lookup_gnarrowCore_here (hs : GSub (G.cons S') Δ' S'.weaken S.weaken)
    {p : Path (s,x)} {U : Ty (s,x)} (d : GTy (G.cons S) Δ' (.app (.var .here) p) U)
    (hx : (G.cons S).lookup .here = (appParts d).fnTy) (he : S'.weaken = S.weaken) :
    (G.cons S').lookup .here = (appParts (gnarrowCore hs d)).fnTy :=
  (lookup_gnarrowCore_here_iff hs d hx).mpr he

/-- **A sufficient case**: equal declarations.  The comparison `hs` is not used for this. -/
theorem lookup_gnarrowCore_here_eq (hs : GSub (G.cons S') Δ' S'.weaken S.weaken)
    {p : Path (s,x)} {U : Ty (s,x)} (d : GTy (G.cons S) Δ' (.app (.var .here) p) U)
    (hx : (G.cons S).lookup .here = (appParts d).fnTy) (he : S' = S) :
    (G.cons S').lookup .here = (appParts (gnarrowCore hs d)).fnTy :=
  lookup_gnarrowCore_here hs d hx (congrArg Ty.weaken he)

/-- **The function premise at the narrowed variable keeps the comparison**, whatever the
declarations are. -/
theorem gnarrow_here_fn (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) {T : Ty (s,x)}
    (h : (G.cons S).lookup .here = T) :
    sb_gty (.ty_var h : GTy (G.cons S) Δ' (.path (.var .here)) T) idS (gctx_narrow hs)
        (clSub_id Δ')
      = gretype (congrArg (fun T => T.subst idS) h)
          (gretype (ty_id _).symm (.ty_sub (.ty_var rfl) hs)) :=
  sb_var_narrow_here hs h

/-! ### Under a parameter -/

variable {Δ : SCl s}

theorem fnTy_gnarrow (c : GSub G Δ S' S) {q p : Path (s,x)} {U : Ty (s,x)}
    (d : GTy (G.cons S) Δ.lift (.app q p) U) :
    (appParts (gnarrow c d)).fnTy = (appParts d).fnTy :=
  fnTy_gnarrowCore (gweakenSub S' (fun _ _ => none) c) d

/-- An older function variable. -/
theorem lookup_gnarrow_there (c : GSub G Δ S' S) {y : BVar s .var} {p : Path (s,x)}
    {U : Ty (s,x)} (d : GTy (G.cons S) Δ.lift (.app (.var (.there y)) p) U)
    (hx : (G.cons S).lookup (.there y) = (appParts d).fnTy) :
    (G.cons S').lookup (.there y) = (appParts (gnarrow c d)).fnTy :=
  lookup_gnarrowCore_there (gweakenSub S' (fun _ _ => none) c) d hx

/-- The narrowed function variable: the exact remaining equation. -/
theorem lookup_gnarrow_here_iff (c : GSub G Δ S' S) {p : Path (s,x)} {U : Ty (s,x)}
    (d : GTy (G.cons S) Δ.lift (.app (.var .here) p) U)
    (hx : (G.cons S).lookup .here = (appParts d).fnTy) :
    (G.cons S').lookup .here = (appParts (gnarrow c d)).fnTy ↔ S'.weaken = S.weaken :=
  lookup_gnarrowCore_here_iff (gweakenSub S' (fun _ _ => none) c) d hx

theorem lookup_gnarrow_here (c : GSub G Δ S' S) {p : Path (s,x)} {U : Ty (s,x)}
    (d : GTy (G.cons S) Δ.lift (.app (.var .here) p) U)
    (hx : (G.cons S).lookup .here = (appParts d).fnTy) (he : S'.weaken = S.weaken) :
    (G.cons S').lookup .here = (appParts (gnarrow c d)).fnTy :=
  (lookup_gnarrow_here_iff c d hx).mpr he

/-- A sufficient case: equal declarations. -/
theorem lookup_gnarrow_here_eq (c : GSub G Δ S' S) {p : Path (s,x)} {U : Ty (s,x)}
    (d : GTy (G.cons S) Δ.lift (.app (.var .here) p) U)
    (hx : (G.cons S).lookup .here = (appParts d).fnTy) (he : S' = S) :
    (G.cons S').lookup .here = (appParts (gnarrow c d)).fnTy :=
  lookup_gnarrow_here c d hx (congrArg Ty.weaken he)

/-! ## Narrowing, then removal of the newest variable -/

/-- **An older function variable through the base of the comparison call**: the narrowing,
then the removal, in the accepted order. -/
theorem lookup_gsubst_gnarrow_there (c : GSub G Δ S' S) {p₀ : Path s}
    (dp : GTy G Δ (.path p₀) S') {y : BVar s .var} {p : Path (s,x)} {U : Ty (s,x)}
    (d : GTy (G.cons S) Δ.lift (.app (.var (.there y)) p) U)
    (hx : (G.cons S).lookup (.there y) = (appParts d).fnTy) :
    G.lookup y = (appParts (gsubst_tm dp (gnarrow c d))).fnTy :=
  lookup_gsubst_there dp (gnarrow c d) (lookup_gnarrow_there c d hx)

end

end CallLookup

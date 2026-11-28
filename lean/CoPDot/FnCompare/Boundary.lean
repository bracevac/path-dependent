import FnCompare.Instances

/-!
# Calls through one comparison of function types: the boundaries (GDOT-49, new)

Each boundary is a real store entry and an actual call derivation.  A negative statement is
about one named derivation.  None of them says that a reduct has no typing or no certified
typing; where a certified typing of the same reduct is at hand, it is given.

**A. A declared parameter type in the row `prec`** (`gCmp`).  In `stM` (GDOT-45),
`g = λ(x : μ(z. {A : F..F})). λ(y : x.A). y x`.  The call `g o` through the comparison
`subtyp_all subtyp_refl subtyp_refl` above the variable rule, with the argument by the variable
rule:

* The call is certified (`gCmp_tm`) and has the input form (`gCmp_cmp`).  The declared
  parameter type is a recursive type; its row is `prec` (`g_row`), and the premise
  `need S₁ = plain` of the theorem fails.
* **The narrowing family.**  The transport narrows the entry by the accepted `gnarrow`, which
  substitutes along `gctx_narrow`.  The image of the parameter in that family is the variable
  rule under the weakened comparison (`narrow_param_image`).  If that image fails the row of
  the declared type, the family fails the image condition of GDOT-44 (`narrow_family_fails`).
  At a recursive type and reflexivity it fails (`g_narrow_img`, by `narrow_refl_mu`;
  `g_family`).  This is a failure of a sufficient condition.
* **The actual derivations**, each computed by unfolding: the narrowed entry reads `x.A <: F`
  at the unfolding of the variable rule under reflexivity (`gNarrow_form`), and is not
  certified (`gNarrow_not_tm`); so the transported body is not (`gBody_not_tm`); and the
  output is the substitution of GDOT-45 at the argument typing of `callBad`, under a
  subsumption by reflexivity (`gOutC_form`), and is not certified (`gOutC_not_tm`).
* **GDOT-48 certifies this call**: the visible function type is the declared one
  (`gCmp_decl`), and its output `gOutD` is certified (`gOutD_tm`); it is the accepted `gOut`
  (`gOutD_eq`).  `gOutC` and `gOutD` type the same reduct at the same type.  The restriction to
  the row `plain` belongs to the transport of this project and is not added to GDOT-48.
* `gCmp_boundary` collects these.

**B. A domain comparison outside the spine class** (`domCall`, in `stP2`).  `f f` at the
visible type `∀(u : o.A) ⊤`, with `c₁ = cDom : o.A <: F <: ⊤`, whose first step reads the upper
bound at a declaration typing under a subsumption by reflexivity:

* The call is certified (`domCall_tm`): its certificate does not read `c₁`
  (`cmpCall_tm_iff`).  The declared parameter type `⊤` is in the row `plain`, and the result
  comparison is reflexivity.  `cDom` is not in `dclSub` (`cDom_not_dcl`).
* The actual output is the argument typing under `cDom` and under reflexivity (`domOut_form`),
  and it is not certified (`domOut_not_tm`).  So `dclSub c₁` does not follow from the
  certificate of the call, and this output needs it.
* The reduct `f` has a certified typing at `⊤` (`rrArg_tm`).

**C. A result comparison outside the spine class, at a path body** (`resCall`, in `stI`).
`i f` at the visible type `∀(u : F) o.A`, with `c₂ = cResI : F <: o.A` read at a declaration
typing under reflexivity:

* The call is certified (`resCall_tm`); the body of the entry is a path; `cResI` is not in
  `dclSub` (`cResI_not_dcl`).
* The transported body is not certified (`resBody_not_tm`, by `cmpBody_tm_iff`), and the
  actual output, the argument typing under reflexivity and under the substituted comparison
  (`resOut_form`), is not certified (`resOut_not_tm`).
* The reduct `f` has a certified typing at `o.A` (`resAlt_tm`).
* Compare instance 4 of `FnCompare/Instances.lean`: the same kind of comparison at a body that
  is not a path leaves the output certified.

**D. The argument condition is separate** (`argCall`, in `stP2`).  `f o` at the visible type
`∀(u : μ(z. {A : F..F})) ⊤`, with `c₁ = subtyp_top`, `c₂ = subtyp_refl` and the argument
`o : μ(z. {A : F..F})` by the variable rule under reflexivity:

* The three conditions on the comparisons hold (`argCall_conditions`).  The call is not
  certified (`argCall_not_tm`): the visible domain is in the row `prec` and the argument typing
  is not a precise reading.  The theorem does not apply; the conditions on the comparisons do
  not supply the row of the argument.
* In this instance the actual output is certified nevertheless (`argOut_tm`,
  `argOut_form`).  The certificate of the call is a sufficient premise; it is not shown
  necessary, and here it is not.
* `DeclCall.callBad_decl_boundary` (GDOT-48) stays: a call at the declared type whose
  argument fails the row.
-/

namespace FnCompare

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

/-! ## The narrowing family -/

section
variable {s : Sig} {G : Ctx s}

/-- **The image of the parameter in the narrowing family**: the variable rule under the
comparison. -/
theorem narrow_param_image {S S' : Ty s} {Δ' : SCl (s,x)}
    (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) :
    gctx_narrow hs .here
      = gretype (ty_id _).symm
          (.ty_sub (.ty_var rfl : GTy (G.cons S') Δ' (.path (.var .here)) S'.weaken) hs) :=
  rfl

/-- **If that image fails the row of the declared type, the narrowing family fails the image
condition.** -/
theorem narrow_family_fails {S S' : Ty s} {Δ' : SCl (s,x)}
    (hs : GSub (G.cons S') Δ' S'.weaken S.weaken)
    (h : ¬ imgOK S (.ty_sub (.ty_var rfl) hs :
      GTy (G.cons S') Δ' (.path (.var .here)) S.weaken)) :
    ¬ ImgOK (gctx_narrow hs) := by
  intro hI
  have h₁ : imgAt (need S.weaken)
      (gretype (ty_id _).symm
        (.ty_sub (.ty_var rfl : GTy (G.cons S') Δ' (.path (.var .here)) S'.weaken) hs)) :=
    hI .here
  rw [need_weaken] at h₁
  exact h ((imgAt_gretype _ _ _).mp h₁)

end

/-! ## A. A declared parameter type in the row `prec` -/

/-- The declared type of `g`. -/
theorem g_declared : GM.lookup .here = Tg := rfl

/-- `g` at its declared type, by the variable rule under the comparison of function types with
reflexivity at the domain and at the result. -/
def gCmpFun : GTy GM ΔM (.path (.var .here)) Tg :=
  .ty_sub (.ty_var g_declared) (.subtyp_all .subtyp_refl .subtyp_refl)

/-- **`g o`** through that comparison, the argument by the variable rule. -/
def gCmp : GTy GM ΔM (.app (.var .here) o4) (.all (.sel o4 mA4) .top) :=
  .ty_all_elim (S := .mu TA4) (T := .all xA .top) gCmpFun oVarM

/-- The call is certified. -/
theorem gCmp_tm : tmOK gCmp := (tmOK_app gCmpFun oVarM).mpr ⟨⟨trivial, trivial⟩, imgAt_var _ _⟩

/-- It has the input form. -/
theorem gCmp_cmp : cmpCall gCmp := g_declared

/-- **The declared parameter type of `g` is in the row `prec`.** -/
theorem g_row : need (Ty.mu TA4 : Ty ((((([] : Sig),x),x),x),x)) = .prec := rfl

/-- **The image of the parameter under narrowing by reflexivity fails that row.** -/
theorem g_narrow_img :
    ¬ imgOK (Ty.mu TA4 : Ty ((((([] : Sig),x),x),x),x))
      (.ty_sub (.ty_var rfl) (gweakenSub (.mu TA4) (fun _ _ => none) .subtyp_refl) :
        GTy (GM.cons (.mu TA4)) ΔM.lift (.path (.var .here)) (Ty.mu TA4).weaken) :=
  narrow_refl_mu TA4

/-- **The narrowing family of the transport fails the image condition.** -/
theorem g_family :
    ¬ ImgOK (gctx_narrow
      (gweakenSub (.mu TA4) (fun _ _ => none)
        (.subtyp_refl : GSub GM ΔM (.mu TA4) (.mu TA4)))) :=
  narrow_family_fails _ g_narrow_img

/-- **The narrowed entry of `g`**, by the accepted narrowing at reflexivity. -/
def gNarrow : GTy (GM.cons (.mu TA4)) ΔM.lift innerLam (.all xA .top) :=
  gnarrow .subtyp_refl (fnBody stM .here g_declared).ty

/-- **Its form**: `x.A <: F` is read at the unfolding of the variable rule for `x` under a
subsumption by reflexivity. -/
theorem gNarrow_form :
    gNarrow
      = .ty_all_intro
          (.ty_all_elim (S := .top) (T := .top)
            (.ty_sub (.ty_var rfl)
              (.subtyp_sel1 (p := .var (.there .here)) (A := mA4) (S := TopFun) (T := TopFun)
                (.ty_rec_elim (T := TA4) (.ty_sub (.ty_var rfl) .subtyp_refl))))
            (.ty_sub (.ty_sub (.ty_var rfl) .subtyp_refl) .subtyp_top)) := rfl

/-- **The narrowed entry is not certified.** -/
theorem gNarrow_not_tm : ¬ tmOK gNarrow := by
  rw [gNarrow_form]
  intro h
  have h₁ := ((tmOK_app _ _).mp ((tmOK_lam _).mp h)).1
  exact (precTy_sub.mp h₁.2).2.elim

/-- The transported body at the reflexive comparison. -/
def gBody : GTy (GM.cons (.mu TA4)) ΔM.lift innerLam (.all xA .top) :=
  cmpBody stM (x := .here) (S₁ := .mu TA4) (T₁ := .all xA .top) g_declared .subtyp_refl
    .subtyp_refl

/-- **The transported body is not certified.** -/
theorem gBody_not_tm : ¬ tmOK gBody := fun h =>
  gNarrow_not_tm ((cmpBody_tm_iff stM g_declared _ _).mp h).1

/-- **The output of the transport at `gCmp`.** -/
def gOutC : GTy GM ΔM (.val (.lam (.sel o4 mA4) (.app (.var .here) o5)))
    (.all (.sel o4 mA4) .top) :=
  cmpOut stM (x := .here) (S₁ := .mu TA4) (T₁ := .all xA .top) g_declared .subtyp_refl
    .subtyp_refl oVarM

/-- **Its form**: the substitution of GDOT-45 at the argument typing of `callBad`, under a
subsumption by reflexivity. -/
theorem gOutC_form : gOutC = .ty_sub (gsubst_tm oReflM (muBody GM ΔM)) .subtyp_refl := rfl

/-- **The output of the transport is not certified.** -/
theorem gOutC_not_tm : ¬ tmOK gOutC := by
  rw [gOutC_form]
  exact fun h =>
    subBad_not_tm
      ((tmOK_sub (gsubst_tm oReflM (muBody GM ΔM)) .subtyp_refl (fun hp => hp)).mp h)

/-- The call satisfies the condition of GDOT-48. -/
theorem gCmp_decl : declCall gCmp := g_declared

/-- **The output of GDOT-48 at the same call.** -/
def gOutD : GTy GM ΔM (.val (.lam (.sel o4 mA4) (.app (.var .here) o5)))
    (.all (.sel o4 mA4) .top) :=
  declOut stM gCmpFun (S := .mu TA4) (T := .all xA .top) g_declared oVarM

/-- **It is certified**, by the theorem of GDOT-48. -/
theorem gOutD_tm : tmOK gOutD := declOut_tm stM_fn gCmpFun g_declared oVarM gCmp_tm

/-- It is the accepted output of the bare call. -/
theorem gOutD_eq : gOutD = gOut := rfl

/-- **The boundary at a recursive parameter type**: certified entries and a certified call of
the input form; the declared parameter type in the row `prec`; the narrowed entry and the
output of the transport not certified; the output of GDOT-48, a typing of the same reduct at
the same type, certified. -/
theorem gCmp_boundary :
    fnOK stM ∧ tmOK gCmp ∧ cmpCall gCmp
      ∧ need (Ty.mu TA4 : Ty ((((([] : Sig),x),x),x),x)) = .prec
      ∧ ¬ tmOK gNarrow ∧ ¬ tmOK gOutC ∧ tmOK gOutD :=
  ⟨stM_fn, gCmp_tm, gCmp_cmp, g_row, gNarrow_not_tm, gOutC_not_tm, gOutD_tm⟩

/-! ## B. A domain comparison outside the spine class -/

/-- `o`, in the store after `f`. -/
abbrev o2 : Path ((([] : Sig),x),x) := .var (.there .here)

/-- The declaration `o : {A : F..F}`, read at the unfolding of the variable rule. -/
def oDecl2 : GTy GP2 ΔP2 (.path o2) TA4 := .ty_rec_elim (T := TA4) (.ty_var rfl)

/-- **`o.A <: F <: ⊤`**: the upper bound read at the declaration typing under a subsumption by
reflexivity, then `subtyp_top`. -/
def cDom : GSub GP2 ΔP2 (.sel o2 mA4) .top :=
  .subtyp_trans (.subtyp_sel1 (S := TopFun) (T := TopFun) (.ty_sub oDecl2 .subtyp_refl))
    .subtyp_top

/-- **It is not in the spine class.** -/
theorem cDom_not_dcl : ¬ dclSub cDom := fun h =>
  h.1.elim (fun a => False.elim a.2) (fun b => False.elim b.2)

/-- `f : ∀(u : o.A) ⊤`, by `cDom` at the domain and reflexivity at the result. -/
def domFun : GTy GP2 ΔP2 (.path f2) (.all (.sel o2 mA4) .top) :=
  .ty_sub (.ty_var ff_declared) (.subtyp_all cDom .subtyp_refl)

/-- `f : o.A`, by the lower bound at the declaration typing. -/
def domArg : GTy GP2 ΔP2 (.path f2) (.sel o2 mA4) :=
  .ty_sub (.ty_var rfl) (.subtyp_sel2 (S := TopFun) (T := TopFun) oDecl2)

/-- **`f f`**, at the visible function type `∀(u : o.A) ⊤`. -/
def domCall : GTy GP2 ΔP2 (.app f2 f2) .top :=
  .ty_all_elim (S := .sel o2 mA4) (T := .top) domFun domArg

/-- **The call is certified**: its certificate does not read the domain comparison. -/
theorem domCall_tm : tmOK domCall :=
  (tmOK_app domFun domArg).mpr ⟨⟨trivial, trivial⟩, ⟨trivial, precTy_var⟩⟩

theorem domCall_cmp : cmpCall domCall := ff_declared

/-- The output of the transport at `domCall`. -/
def domOut : GTy GP2 ΔP2 (.path f2) .top :=
  cmpOut stP2 (x := .here) (S₁ := .top) (T₁ := .top) ff_declared cDom .subtyp_refl domArg

/-- **Its form**: the argument typing under `cDom` and under reflexivity. -/
theorem domOut_form : domOut = .ty_sub (.ty_sub domArg cDom) .subtyp_refl := rfl

/-- **The output is not certified**: it reads `cDom` on its spine. -/
theorem domOut_not_tm : ¬ tmOK domOut := by
  rw [domOut_form]
  exact fun h => cDom_not_dcl ((tmOK_sub_path _ _).mp h).1.2

/-- The reduct `f` has a certified typing at `⊤`. -/
theorem rrArg_tm : tmOK rrArg := ⟨trivial, trivial⟩

/-- **The boundary at the domain comparison**: a certified call of the input form at a
declared parameter type in the row `plain`, a domain comparison outside the spine class, and
the output of the transport not certified. -/
theorem domCall_boundary :
    fnOK stP2 ∧ tmOK domCall ∧ cmpCall domCall
      ∧ need (Ty.top : Ty ((([] : Sig),x),x)) = .plain ∧ ¬ dclSub cDom ∧ ¬ tmOK domOut :=
  ⟨stP2_fn, domCall_tm, domCall_cmp, rfl, cDom_not_dcl, domOut_not_tm⟩

/-! ## C. A result comparison outside the spine class, at a path body -/

abbrev oI : Path (((([] : Sig),x),x),x) := .var (.there (.there .here))
/-- `o`, below the parameter of `i`. -/
abbrev oI' : Path ((((([] : Sig),x),x),x),x) := .var (.there (.there (.there .here)))

/-- The declaration `o : {A : F..F}` in the store with `i`. -/
def oDeclI : GTy GI ΔI (.path oI) TA4 := .ty_rec_elim (T := TA4) (.ty_var rfl)

/-- The same below the parameter of `i`. -/
def oDeclI' : GTy (GI.cons TopFun) ΔI.lift (.path oI') TA4 :=
  .ty_rec_elim (T := TA4) (.ty_var rfl)

/-- **`F <: o.A` below the parameter**, read at the declaration typing under a subsumption by
reflexivity. -/
def cResI : GSub (GI.cons TopFun) ΔI.lift TopFun (.sel oI' mA4) :=
  .subtyp_sel2 (.ty_sub oDeclI' .subtyp_refl)

theorem cResI_not_dcl : ¬ dclSub cResI := fun h =>
  h.elim (fun a => False.elim a.2) (fun b => False.elim b.2)

/-- `i : ∀(u : F) o.A`, by reflexivity at the domain and `cResI` at the result. -/
def resFun : GTy GI ΔI (.path iI) (.all TopFun (.sel oI' mA4)) :=
  .ty_sub (.ty_var i_declared) (.subtyp_all .subtyp_refl cResI)

/-- **`i f`**, at the visible function type `∀(u : F) o.A`. -/
def resCall : GTy GI ΔI (.app iI fI) (.sel oI mA4) :=
  .ty_all_elim (S := TopFun) (T := .sel oI' mA4) resFun iArg

/-- **The call is certified**: its certificate does not read the result comparison. -/
theorem resCall_tm : tmOK resCall :=
  (tmOK_app resFun iArg).mpr ⟨⟨trivial, trivial⟩, imgAt_var _ _⟩

theorem resCall_cmp : cmpCall resCall := i_declared

/-- The transported body at `resCall`. -/
def resBody : GTy (GI.cons TopFun) ΔI.lift (.path (.var .here)) (.sel oI' mA4) :=
  cmpBody stI (x := .here) (S₁ := TopFun) (T₁ := TopFun) i_declared .subtyp_refl cResI

/-- **The transported body is not certified**: the body of the entry is a path. -/
theorem resBody_not_tm : ¬ tmOK resBody := fun h =>
  cResI_not_dcl (((cmpBody_tm_iff stI i_declared _ _).mp h).2 i_body_path)

/-- The output of the transport at `resCall`. -/
def resOut : GTy GI ΔI (.path fI) (.sel oI mA4) :=
  cmpOut stI (x := .here) (S₁ := TopFun) (T₁ := TopFun) i_declared .subtyp_refl cResI iArg

/-- **Its form**: the argument typing under reflexivity and under the substituted result
comparison. -/
theorem resOut_form :
    resOut
      = .ty_sub (.ty_sub iArg .subtyp_refl) (.subtyp_sel2 (.ty_sub oDeclI .subtyp_refl)) :=
  rfl

/-- **The output is not certified.** -/
theorem resOut_not_tm : ¬ tmOK resOut := by
  rw [resOut_form]
  exact fun h =>
    ((tmOK_sub_path _ _).mp h).2.elim (fun a => False.elim a.2) (fun b => False.elim b.2)

/-- A certified typing of the reduct `f` at `o.A`. -/
def resAlt : GTy GI ΔI (.path fI) (.sel oI mA4) :=
  .ty_sub (.ty_var rfl) (.subtyp_sel2 (S := TopFun) (T := TopFun) oDeclI)

theorem resAlt_tm : tmOK resAlt := ⟨trivial, precTy_var⟩

/-- **The boundary at the result comparison**: a certified call of the input form whose stored
body is a path, a result comparison outside the spine class, and the transported body and the
output of the transport not certified. -/
theorem resCall_boundary :
    fnOK stI ∧ tmOK resCall ∧ cmpCall resCall ∧ IsPath (fnBody stI .here i_declared).body
      ∧ ¬ dclSub cResI ∧ ¬ tmOK resBody ∧ ¬ tmOK resOut :=
  ⟨stI_fn, resCall_tm, resCall_cmp, i_body_path, cResI_not_dcl, resBody_not_tm, resOut_not_tm⟩

/-! ## D. The argument condition -/

/-- `f : ∀(u : μ(z. {A : F..F})) ⊤`, by `subtyp_top` at the domain and reflexivity at the
result. -/
def argFun : GTy GP2 ΔP2 (.path f2) (.all (.mu TA4) .top) :=
  .ty_sub (.ty_var ff_declared) (.subtyp_all .subtyp_top .subtyp_refl)

/-- `o : μ(z. {A : F..F})`, by the variable rule under a subsumption by reflexivity. -/
def oRefl2 : GTy GP2 ΔP2 (.path o2) (.mu TA4) := .ty_sub (.ty_var rfl) .subtyp_refl

/-- **`f o`**, at the visible function type `∀(u : μ(z. {A : F..F})) ⊤`. -/
def argCall : GTy GP2 ΔP2 (.app f2 o2) .top :=
  .ty_all_elim (S := .mu TA4) (T := .top) argFun oRefl2

theorem argCall_cmp : cmpCall argCall := ff_declared

/-- **The call is not certified**: the argument typing is not a precise reading, and the
visible domain is a recursive type. -/
theorem argCall_not_tm : ¬ tmOK argCall := fun h =>
  (precTy_sub.mp ((tmOK_app _ _).mp h).2.2).2.elim

/-- **The three conditions on the comparisons hold.** -/
theorem argCall_conditions :
    need (Ty.top : Ty ((([] : Sig),x),x)) = .plain
      ∧ dclSub (.subtyp_top : GSub GP2 ΔP2 (.mu TA4) .top)
      ∧ dclSub (.subtyp_refl : GSub (GP2.cons (.mu TA4)) ΔP2.lift .top .top) :=
  ⟨rfl, trivial, trivial⟩

/-- The output of the transport at `argCall`. -/
def argOut : GTy GP2 ΔP2 (.path o2) .top :=
  cmpOut stP2 (x := .here) (S₁ := .top) (T₁ := .top) ff_declared .subtyp_top .subtyp_refl
    oRefl2

theorem argOut_form : argOut = .ty_sub (.ty_sub oRefl2 .subtyp_top) .subtyp_refl := rfl

/-- **In this instance the output is certified**, though the theorem does not apply. -/
theorem argOut_tm : tmOK argOut := by
  rw [argOut_form]
  exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩

/-- **The argument condition is a premise of its own**: the input form and the three
conditions on the comparisons, and no certificate of the call.  The certificate of the call
is sufficient for the theorem; in this instance the output is certified without it. -/
theorem argCall_boundary :
    fnOK stP2 ∧ cmpCall argCall ∧ ¬ tmOK argCall ∧ tmOK argOut :=
  ⟨stP2_fn, argCall_cmp, argCall_not_tm, argOut_tm⟩

end FnCompare

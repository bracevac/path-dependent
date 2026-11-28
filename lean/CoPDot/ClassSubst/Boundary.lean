import ClassSubst.Param

/-!
# Checks of the image condition at its boundary (GDOT-44, new)

Small derivations over the contexts of GDOT-43 (`GP3`: `o : μ(z. {A : F..F})`, `f`, `h`), each
substituted by the accepted `gsubst_tm`, `gsubst_sub`.

**A precise reading does not stay precise at a direct member declaration** (`xRead`).  The
variable rule for `x : {A : ⊥..F}` is a precise reading.  After the substitution of `o` for `x`
at `dArgP` it is the image `dArgP` (`xRead_out`), which is not precise (`xRead_not_prec`).  It
is a declaration derivation in the class (`xRead_decl`), which is what the indexed precision
lemma states at a type-member declaration.

**A precise image under recursive unfolding** (`cMu`).  For `x : μ(z. {A : F..F})`, the
comparison `x.A <: F` reads the declaration by unfolding `x`.  Its declaration premise is the
unfolding of the variable rule.

* With the image `oVar` (`o` by the variable rule, a precise reading), the substituted
  comparison is in the class, by the general theorem (`cMu_prec_image`).
* With the image `oRefl` (`o` by the variable rule under a subsumption by reflexivity), which is
  in `dclTy` (`oRefl_dclTy`) and not precise (`oRefl_not_prec`), **the substituted comparison is
  not in the class** (`cMu_fails`).  The output is computed: `cMu_out`.

**A declaration image at a direct member** (`cTyp`).  For `x : {A : ⊥..F}`, the comparison
`x.A <: F` reads the declaration at the variable rule.

* With the image `dArgP` the substituted comparison is in the class (`cTyp_holds`).
* With the image `oTrans` (the same change of bounds composed with reflexivity by
  transitivity), which is in `dclTy` (`oTrans_dclTy`) and not in `declOK` (`oTrans_not_decl`),
  **the substituted comparison is not in the class** (`cTyp_fails`, output `cTyp_out`).

So **the condition `dclTy` of every image is not sufficient**, at a recursive type and at a
type-member declaration (`dclTy_only_fails_mu`, `dclTy_only_fails_typ`: every image of the
family is in `dclTy`, the source comparison is in the class, the output is not).  These are
failures of the class of the output derivation.  In each pair the two outputs are derivations
of the same comparison `o.A <: F` in the same context and claims; nothing is said against its
typing, and the class of the output with the other image is proved.

**An image that is a path with a field** (`cFld`).  In a context with
`w : {b : {A : ⊥..F}}`, the image of `x : {A : ⊥..F}` is the path `w.b`, typed by a field
selection at the variable rule (`wb`), a precise reading at a type-member declaration
(`wb_img`).  The substituted comparison `w.b.A <: F` is in the class (`cFld_image`).

**The two rows `decl` and `prec` ask the same of an image at a type that is not a type-member
declaration** (`declOK_prec`): there a declaration derivation in the class is a precise reading,
since the claim rule and the comparison of type declarations end at a type-member declaration.
So the row `prec` is the row `decl` read at the three composite types.
-/

namespace ClassSubst

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl)
open SealSource
open SrcSubst (ClSub)
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore
open PreciseSel
open DeclSub

/-! ## A precise reading at a direct member declaration -/

/-- `x : {A : ⊥..F}` by the variable rule, in the scope of the parameter of `h`. -/
def xRead : GTy (GP3.cons TI) ΔP3.lift (.path (.var .here)) TI := .ty_var rfl

theorem xRead_prec : precTy xRead := precTy_var

/-- **After substitution it is a declaration derivation in the class.** -/
theorem xRead_decl : declOK (gsubst_tm dArgP xRead) :=
  declOK_gsubst_tm dArgP dArgP_img xRead trivial

/-- **The output of the accepted substitution is the image.** -/
theorem xRead_out : gsubst_tm dArgP xRead = dArgP := rfl

/-- **And it is not a precise reading.** -/
theorem xRead_not_prec : ¬ precTy (gsubst_tm dArgP xRead) := by
  rw [xRead_out]
  exact dArgP_not_prec

/-! ## A precise image under recursive unfolding -/

/-- The family that removes the newest variable has its images in `dclTy` when the replacement
derivation is. -/
theorem one_cons_dclTy {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s} {V : Ty s}
    (hp : GTy G Δ (.path p) V) (h : dclTy hp) : ∀ y, dclTy (GCtxSub.one_cons hp y) := by
  intro y
  match y with
  | .here =>
      show dclTy (gretype (Ty.weaken_substPath V p).symm hp)
      exact (dclTy_gretype _ _).mpr h
  | .there y' =>
      show dclTy (gretype (Ty.weaken_substPath (G.lookup y') p).symm (.ty_var rfl))
      exact (dclTy_gretype _ _).mpr trivial

/-- `x.A <: F` for `x : μ(z. {A : F..F})`, by the unfolding of `x`. -/
def cMu : GSub (GP3.cons (.mu TA4)) ΔP3.lift (.sel (.var .here) mA4) TopFun :=
  .subtyp_sel1 (S := TopFun) (T := TopFun) (.ty_rec_elim (T := TA4) (.ty_var rfl))

theorem cMu_dcl : dclSub cMu := precTy_var

/-- `o : μ(z. {A : F..F})` by the variable rule. -/
def oVar : GTy GP3 ΔP3 (.path o3) (.mu TA4) := .ty_var rfl

theorem oVar_img : imgOK (Ty.mu (TA4 : Ty ((((([] : Sig),x),x),x),x))) oVar := imgAt_var _ _

/-- **With the precise image the substituted comparison is in the class.** -/
theorem cMu_prec_image : dclSub (gsubst_sub oVar cMu) :=
  dclSub_gsubst_sub oVar oVar_img cMu cMu_dcl

/-- `o : μ(z. {A : F..F})` by the variable rule under a subsumption by reflexivity. -/
def oRefl : GTy GP3 ΔP3 (.path o3) (.mu TA4) := .ty_sub (.ty_var rfl) .subtyp_refl

theorem oRefl_dclTy : dclTy oRefl := ⟨trivial, trivial⟩

theorem oRefl_not_prec : ¬ precTy oRefl := fun h => (precTy_sub.mp h).2.elim

/-- Every image of the family is in `dclTy`. -/
theorem oRefl_family : ∀ y, dclTy (GCtxSub.one_cons oRefl y) :=
  one_cons_dclTy oRefl oRefl_dclTy

/-- **The output of the accepted substitution**: the selection rule at the unfolding of the
image. -/
theorem cMu_out :
    gsubst_sub oRefl cMu = .subtyp_sel1 (S := TopFun) (T := TopFun) (.ty_rec_elim (T := TA4) oRefl) :=
  rfl

/-- **With the image that is not precise the substituted comparison is not in the class.** -/
theorem cMu_fails : ¬ dclSub (gsubst_sub oRefl cMu) := by
  rw [cMu_out]
  exact oRefl_not_prec

/-- **`dclTy` of every image is not sufficient at a recursive type.** -/
theorem dclTy_only_fails_mu :
    (∀ y, dclTy (GCtxSub.one_cons oRefl y)) ∧ dclSub cMu ∧
      ¬ dclSub (sb_gsub cMu (PathSubst.one o3) (GCtxSub.one_cons oRefl) (ClSub.one ΔP3 o3)) :=
  ⟨oRefl_family, cMu_dcl, cMu_fails⟩

/-! ## A declaration image at a direct member -/

/-- `x.A <: F` for `x : {A : ⊥..F}`, at the variable rule. -/
def cTyp : GSub (GP3.cons TI) ΔP3.lift (.sel (.var .here) mA4) TopFun :=
  .subtyp_sel1 (S := .bot) (T := TopFun) (.ty_var rfl)

theorem cTyp_dcl : dclSub cTyp := trivial

/-- **With the subsumed declaration as image the substituted comparison is in the class.** -/
theorem cTyp_holds : dclSub (gsubst_sub dArgP cTyp) :=
  dclSub_gsubst_sub dArgP dArgP_img cTyp cTyp_dcl

/-- `o : {A : ⊥..F}`: the change of bounds composed with reflexivity by transitivity. -/
def oTrans : GTy GP3 ΔP3 (.path o3) TI :=
  .ty_sub oDecl3 (.subtyp_trans (.subtyp_typ .subtyp_bot .subtyp_refl) .subtyp_refl)

theorem oTrans_dclTy : dclTy oTrans := ⟨trivial, trivial, trivial⟩

theorem oTrans_not_decl : ¬ declOK oTrans := fun h =>
  h.elim (fun h' => h'.2.elim) (fun h' => h'.2.elim)

theorem oTrans_family : ∀ y, dclTy (GCtxSub.one_cons oTrans y) :=
  one_cons_dclTy oTrans oTrans_dclTy

/-- **The output of the accepted substitution**: the selection rule at the image. -/
theorem cTyp_out :
    gsubst_sub oTrans cTyp = .subtyp_sel1 (S := .bot) (T := TopFun) oTrans := rfl

/-- **With the image outside `declOK` the substituted comparison is not in the class.** -/
theorem cTyp_fails : ¬ dclSub (gsubst_sub oTrans cTyp) := by
  rw [cTyp_out]
  exact oTrans_not_decl

/-- **`dclTy` of every image is not sufficient at a type-member declaration.** -/
theorem dclTy_only_fails_typ :
    (∀ y, dclTy (GCtxSub.one_cons oTrans y)) ∧ dclSub cTyp ∧
      ¬ dclSub (sb_gsub cTyp (PathSubst.one o3) (GCtxSub.one_cons oTrans) (ClSub.one ΔP3 o3)) :=
  ⟨oTrans_family, cTyp_dcl, cTyp_fails⟩

/-! ## An image that is a path with a field -/

/-- A field. -/
abbrev bF : Label := .trm 9

/-- `w : {b : {A : ⊥..F}}`. -/
abbrev Gw : Ctx (([] : Sig),x) := Ctx.nil.cons (.rcd (.trm bF TI))

/-- **`w.b : {A : ⊥..F}`**, by the selection of the field at the variable rule. -/
def wb : GTy Gw SCl.empty.lift (.path (.sel (.var .here) bF)) TI := .ty_new_elim (.ty_var rfl)

/-- It satisfies the row of a type-member declaration. -/
theorem wb_img : imgOK (TI : Ty (([] : Sig),x)) wb := ⟨trivial, precTy_var⟩

/-- `x.A <: F` for `x : {A : ⊥..F}`, in that context. -/
def cFld : GSub (Gw.cons TI) SCl.empty.lift.lift (.sel (.var .here) mA4) TopFun :=
  .subtyp_sel1 (S := .bot) (T := TopFun) (.ty_var rfl)

/-- **The substituted comparison `w.b.A <: F`.** -/
def cFld_out : GSub Gw SCl.empty.lift (.sel (.sel (.var .here) bF) mA4) TopFun :=
  gsubst_sub wb cFld

/-- **It is in the class**: the image is a path with a field. -/
theorem cFld_image : dclSub cFld_out := dclSub_gsubst_sub wb wb_img cFld trivial

/-! ## The rows `decl` and `prec` -/

/-- A comparison in `typOK` ends at a type-member declaration. -/
theorem typOK_tgt {s : Sig} {G : Ctx s} {Δ : SCl s} {S U : Ty s} (c : GSub G Δ S U)
    (h : typOK c) : need U = .decl := by
  cases c with
  | subtyp_typ _ _ => rfl
  | _ => exact h.elim

/-- **At a type that is not a type-member declaration, a declaration derivation in the class is
a precise reading.** -/
theorem declOK_prec {s : Sig} {G : Ctx s} {Δ : SCl s} {e : Tm s} {W : Ty s} (d : GTy G Δ e W)
    (hd : declOK d) (hn : need W ≠ .decl) : precTy d := by
  cases d with
  | ty_var _ => exact precTy_var
  | ty_new_elim d => exact precTy_new_elim.mpr hd
  | ty_rec_elim d => exact precTy_rec_elim.mpr hd
  | ty_sub d c =>
      exact hd.elim (fun h => precTy_sub.mpr h) (fun h => (hn (typOK_tgt c h.2)).elim)
  | ty_claim _ => exact (hn rfl).elim
  | _ => exact hd.elim

end ClassSubst

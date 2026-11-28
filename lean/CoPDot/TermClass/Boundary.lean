import TermClass.Suffix

/-!
# The boundary of the certificate (GDOT-45, new)

**A call that is in the class of GDOT-43 and is not certified.**  Over the store of GDOT-43
before its first application (`stP3`: `o : μ(z. {A : F..F})`, `f`, `h`), one more function is
allocated:

```text
g = λ(x : μ(z. {A : F..F})). λ(y : x.A). y x
```

Its parameter is declared at a recursive type, and its body reads `x.A <: F` by the unfolding
of `x`.  The body is certified (`muBody_tm`); the store `stM` has it as the entry of `g`.

* `callGood`: `g o` with the argument `o` typed by the variable rule.  **Certified**
  (`callGood_tm`).
* `callBad`: `g o` with the argument typed by the variable rule under a subsumption by
  reflexivity (`oReflM`, as `oRefl` of GDOT-44).  The argument typing is in `dclTy` and is not a
  precise reading.  **`callBad` is in `dclApp`** (`callBad_app`) **and is not certified**
  (`callBad_not_tm`): the row of the parameter type, a recursive type, asks a precise reading.
* **This is a boundary of the certificate and not of typing**: `callBad` is a derivation, and
  its reduct is typed from the store by the accepted `dcl_app_typed` (`callBad_reduct`), which
  does not read the argument typing.

**The argument condition is what the transport uses.**  The body of `g` under its parameter,
in the context of the call, is certified (`muBody_tm`).

* With the argument typing of `callGood`, the substituted body is certified (`subGood_tm`, by
  `tmOK_beta`).
* With the argument typing of `callBad`, **the substituted body is not certified**
  (`subBad_not_tm`): its output is computed (`subBad_out`), and the call `y o` inside it reads
  `o.A <: F` at the unfolding of a derivation that is not precise.

**Narrowing.**  The accepted narrowing `gnarrow` is the accepted substitution at the identity,
with the family `gctx_narrow`: the narrowed variable has the variable rule under the
comparison, and every other variable has the variable rule.

* `imgOK_gctx_narrow`: that family satisfies the condition when the subsumed variable rule
  satisfies the row of the larger declaration.
* `tmOK_gnarrow`: so narrowing keeps the certificate **when the larger declaration is in the
  row `plain` and the comparison is in `dclSub`**.  A function type is in that row.
* `narrow_not_prec`: at a declaration in the row `prec`, the subsumed variable rule satisfies
  the row only if the comparison is a projection of an intersection.  `narrow_refl_mu`: in
  particular narrowing by reflexivity at a recursive type does not satisfy it.

These three are statements about the image condition at the accepted narrowing family.  They
are recorded for the obligations that this project leaves open; no certificate of a body
recovered through narrowing is derived from them here.
-/

namespace TermClass

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl LStep Lookups)
open SealSource
open SrcSubst (ClSub)
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore
open PreciseSel
open DeclSub
open ClassSubst

/-! ## A function with a parameter at a recursive type -/

/-- **The call `y x` under `x : μ(z. {A : F..F})` and `y : x.A`**: `y : x.A <: F` by the upper
bound of the declaration read at the unfolding of `x`. -/
def muInner {t : Sig} (G : Ctx t) (Δ : SCl t) :
    GTy ((G.cons (.mu TA4)).cons xA) Δ.lift.lift yx .top :=
  .ty_all_elim (S := .top) (T := .top)
    (.ty_sub (.ty_var rfl)
      (.subtyp_sel1 (p := .var (.there .here)) (A := mA4) (S := TopFun) (T := TopFun)
        (.ty_rec_elim (T := TA4) (.ty_var rfl))))
    (.ty_sub (.ty_var rfl) .subtyp_top)

/-- The body of `g` under its parameter. -/
def muBody {t : Sig} (G : Ctx t) (Δ : SCl t) :
    GTy (G.cons (.mu TA4)) Δ.lift innerLam (.all xA .top) :=
  .ty_all_intro (muInner G Δ)

/-- **The body of `g` is certified.** -/
theorem muBody_tm {t : Sig} (G : Ctx t) (Δ : SCl t) : tmOK (muBody G Δ) :=
  (tmOK_lam (muInner G Δ)).mpr ((tmOK_app _ _).mpr ⟨⟨trivial, precTy_var⟩, ⟨trivial, trivial⟩⟩)

/-- `g`. -/
abbrev gLam {t : Sig} : Val t := .lam (.mu TA4) innerLam

/-- `∀(x : μ(z. {A : F..F})) ∀(y : x.A) ⊤`. -/
abbrev Tg {t : Sig} : Ty t := .all (.mu TA4) (.all xA .top)

/-- `o ↦ …, f ↦ …, h ↦ …, g ↦ λ(x : μ(z. {A : F..F})). λ(y : x.A). y x`. -/
abbrev γM : Store ((((([] : Sig),x),x),x),x) := γP3.cons gLam
abbrev GM : Ctx ((((([] : Sig),x),x),x),x) := GP3.cons Tg
abbrev ΔM : SCl ((((([] : Sig),x),x),x),x) := ΔP3.lift

/-- **The store with `g`**: its entry is the certified body. -/
def stM : GStoreTy γM GM ΔM := .lam stP3 (muBody GP3 ΔP3)

theorem stM_plain : stM.plain := stP3_plain

theorem stM_root : stM.rootTrees := stP3_root

theorem stM_j : stM.jtrees := stP3_j

/-- The lookup of `g`. -/
theorem g_lookups : Lookups γM (.defp (.var .here)) (.defv gLam) := Lookups.single .lookup_var

/-! ## The two calls -/

/-- `o : μ(z. {A : F..F})` by the variable rule. -/
def oVarM : GTy GM ΔM (.path o4) (.mu TA4) := .ty_var rfl

/-- `o : μ(z. {A : F..F})` by the variable rule under a subsumption by reflexivity. -/
def oReflM : GTy GM ΔM (.path o4) (.mu TA4) := .ty_sub (.ty_var rfl) .subtyp_refl

theorem oReflM_dclTy : dclTy oReflM := ⟨trivial, trivial⟩

theorem oReflM_not_prec : ¬ precTy oReflM := fun h => (precTy_sub.mp h).2.elim

/-- **`g o`, the argument by the variable rule.** -/
def callGood : GTy GM ΔM (.app (.var .here) o4) (.all (.sel o4 mA4) .top) :=
  .ty_all_elim (S := .mu TA4) (T := .all xA .top) (.ty_var rfl) oVarM

/-- **`g o`, the argument by the variable rule under a subsumption by reflexivity.** -/
def callBad : GTy GM ΔM (.app (.var .here) o4) (.all (.sel o4 mA4) .top) :=
  .ty_all_elim (S := .mu TA4) (T := .all xA .top) (.ty_var rfl) oReflM

/-- **The first call is certified.** -/
theorem callGood_tm : tmOK callGood := (tmOK_app _ _).mpr ⟨trivial, imgAt_var _ _⟩

/-- **The second call is in the class of GDOT-43.** -/
theorem callBad_app : dclApp callBad := trivial

/-- **The second call is not certified**: its argument typing is not a precise reading, and
the parameter type is a recursive type. -/
theorem callBad_not_tm : ¬ tmOK callBad := fun h =>
  oReflM_not_prec ((tmOK_app _ _).mp h).2.2

/-- **The reduct of the second call is typed from the store**, by the accepted theorem. -/
theorem callBad_reduct :
    Nonempty (GTy GM ΔM
      (.val (.lam (.sel o4 mA4)
        (.app (.var .here) (.var (.there (.there (.there (.there .here))))))))
      (.all (.sel o4 mA4) .top)) :=
  dcl_app_typed stM stM_plain stM_root stM_j callBad callBad_app g_lookups

/-! ## The substituted body -/

/-- **With the argument typing of the certified call, the substituted body is certified.** -/
theorem subGood_tm : tmOK (gsubst_tm oVarM (muBody GM ΔM)) :=
  tmOK_beta callGood_tm (muBody GM ΔM) (muBody_tm GM ΔM)

/-- `o`, below the parameter `y`. -/
abbrev o5 : Path (((((([] : Sig),x),x),x),x),x) := .var (.there (.there (.there (.there .here))))

/-- The argument typing of the second call, weakened below `y`. -/
def oReflW : GTy (GM.cons (.sel o4 mA4)) ΔM.lift (.path o5) (.mu TA4) :=
  .ty_sub (.ty_var rfl) .subtyp_refl

/-- **The output of the accepted substitution at the argument typing of the second call**:
the call `y o` reads `o.A <: F` at the unfolding of that argument typing. -/
theorem subBad_out :
    gsubst_tm oReflM (muBody GM ΔM)
      = .ty_all_intro
          (.ty_all_elim (S := .top) (T := .top)
            (.ty_sub (.ty_var rfl)
              (.subtyp_sel1 (p := o5) (A := mA4) (S := TopFun) (T := TopFun)
                (.ty_rec_elim (T := TA4) oReflW)))
            (.ty_sub oReflW .subtyp_top)) := rfl

/-- **With the argument typing of the second call, the substituted body is not certified.** -/
theorem subBad_not_tm : ¬ tmOK (gsubst_tm oReflM (muBody GM ΔM)) := by
  rw [subBad_out]
  intro h
  have h₁ := ((tmOK_app _ _).mp ((tmOK_lam _).mp h)).1
  exact (precTy_sub.mp h₁.2).2.elim

/-- **A certified body and an argument in `dclTy` do not give a certified substituted body**:
the row of the parameter type is used. -/
theorem argument_row_used :
    tmOK (muBody GM ΔM) ∧ dclTy oReflM ∧ ¬ tmOK (gsubst_tm oReflM (muBody GM ΔM)) :=
  ⟨muBody_tm GM ΔM, oReflM_dclTy, subBad_not_tm⟩

/-! ## The image condition at the accepted narrowing family -/

section
variable {s : Sig} {G : Ctx s}

/-- **The narrowing family satisfies the condition** when the variable rule under the
comparison satisfies the row of the larger declaration. -/
theorem imgOK_gctx_narrow {S S' : Ty s} {Δ' : SCl (s,x)}
    (hs : GSub (G.cons S') Δ' S'.weaken S.weaken)
    (h : imgOK S (.ty_sub (.ty_var rfl) hs : GTy (G.cons S') Δ' (.path (.var .here)) S.weaken)) :
    ImgOK (gctx_narrow hs) := by
  intro y
  match y with
  | .here =>
      show imgAt (need S.weaken)
        (gretype (ty_id _).symm
          (.ty_sub (.ty_var rfl : GTy (G.cons S') Δ' (.path (.var .here)) S'.weaken) hs))
      rw [need_weaken]
      exact (imgAt_gretype _ _ _).mpr h
  | .there y' =>
      show imgAt (need (G.lookup y').weaken) (gretype (ty_id _).symm (.ty_var rfl))
      exact (imgAt_gretype _ _ _).mpr (imgAt_var _ _)

/-- **Narrowing keeps the certificate at a declaration in the row `plain`**, when the
comparison is in the class. -/
theorem tmOK_gnarrow {Δ : SCl s} {S S' : Ty s} {e : Tm (s,x)} {U : Ty (s,x)}
    (hs : GSub G Δ S' S) (hn : need S = .plain) (hc : dclSub hs)
    (d : GTy (G.cons S) Δ.lift e U) (hd : tmOK d) : tmOK (gnarrow hs d) := by
  have hi : imgOK S (.ty_sub (.ty_var rfl) (gweakenSub S' (fun _ _ => none) hs) :
      GTy (G.cons S') Δ.lift (.path (.var .here)) S.weaken) := by
    unfold imgOK
    rw [hn]
    exact ⟨trivial, dclSub_gweakenSub _ _ hs hc⟩
  exact (tmOK_gtm_cast _ _ _).mpr (tmOK_subst d hd _ _ _ (imgOK_gctx_narrow _ hi))

/-- **At a declaration in the row `prec`** the variable rule under a comparison satisfies the
row only if the comparison is a projection of an intersection. -/
theorem narrow_not_prec {S S' : Ty s} {Δ' : SCl (s,x)}
    (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) (hn : need S = .prec) (hp : ¬ isAndProj hs) :
    ¬ imgOK S (.ty_sub (.ty_var rfl) hs : GTy (G.cons S') Δ' (.path (.var .here)) S.weaken) := by
  unfold imgOK
  rw [hn]
  exact fun h => hp (precTy_sub.mp h.2).2

/-- The projection of an intersection, at a comparison moved along equations of its types. -/
theorem isAndProj_gsubCast {Δ : SCl s} {S S' U U' : Ty s} (e₁ : S = S') (e₂ : U = U')
    (c : GSub G Δ S U) : isAndProj (gsubCast e₁ e₂ c) ↔ isAndProj c := by
  subst e₁
  subst e₂
  exact Iff.rfl

/-- **Narrowing by reflexivity at a recursive type does not satisfy the row.** -/
theorem narrow_refl_mu {Δ : SCl s} (T : Ty (s,x)) :
    ¬ imgOK (Ty.mu T)
      (.ty_sub (.ty_var rfl) (gweakenSub (.mu T) (fun _ _ => none) .subtyp_refl) :
        GTy (G.cons (.mu T)) Δ.lift (.path (.var .here)) (Ty.mu T).weaken) :=
  narrow_not_prec _ rfl (fun h => ((isAndProj_gsubCast _ _ _).mp h).elim)

end

end TermClass

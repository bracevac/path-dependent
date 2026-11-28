import InitCompare.Families

/-!
# Four checks of the allocation under initializer comparisons (GDOT-58, new)

All in the store with `i` (`stI`: `o`, then `f = λ(v : ⊤). v` at `F`, then `i`).  `F` is
`∀(v : ⊤) ⊤`.  The comparison `cOutI : F <: o.A` is not in the spine class, and neither is its
weakening `cResI`.

**A. The accepted residual `rLet`**: `let h = λ(v : ⊤). v in f`, the function value under one
comparison by reflexivity.

* `r_lam`: the extracted parts of the initializer; the list is `[subtyp_refl]`.
* `r_compose`: the actual composite is `subtyp_trans subtyp_refl subtyp_refl`.  It is not
  `subtyp_refl`.
* `r_record`: the record is `initAlloc stI pInit [subtyp_refl] pCont []`.
* `rOut`: the output at the computed base and (empty) frames.  `rOut_cont`: it is the
  continuation premise narrowed by that composite.  `rOut_certs`: **the store and the output
  are certified**, by the sufficient interface.
* The accepted `rLet_residual` still holds: the condition `noWraps` of GDOT-57 fails.  The
  derivation is not replaced by `pLet`.  `rOut_form`: the narrowed derivation is the variable
  rule for `f`; this continuation does not use the new variable.

**B. A nonempty computed frame stack**: `rIn` is `let z = (let h = λ(v : ⊤). v in f) in z`, the
ordinary rule with `rLet` as initializer typing.

* `rIn_tm`: certified.  `split_rIn`: one computed frame around `rLet`.
* `rfOut`: the output in the computed frame, weakened once.  `rfOut_certs`: the store and the
  output are certified; the certificate of the frame comes from `rIn_tm`.  `rfOut_form`.
* `rf_record`, `rf_step` (the pinned step, through the computed decomposition), `rf_red` (any
  step).

**C. The comparison `cOutI` around the introduction rule, and a continuation that returns the
new variable**: `selLet` is `let h = λ(v : ⊤). v in h` at `o.A`, the function value typed at
`o.A` by `cOutI`, the continuation the variable rule for `h`.

* `selLet_tm`: the input is certified.  `sel_store`: the new store is certified, by the
  unconditional result.  `sel_W`: the declaration of `h` is the precise `F`, not `o.A`.
* `sel_lam`, `sel_compose`: the list is `[cOutI]`, the actual composite
  `subtyp_trans subtyp_refl cOutI`.
* `selOut`: the computed output.  `selOut_cont`: the continuation premise narrowed by that
  composite.  **`selOut_form`: its actual form** is the variable rule for `h` under the
  weakened composite `subtyp_trans subtyp_refl cResI`.
* **`selOut_not_tm`: the computed output is not certified**, read from that form: a
  subsumption at a path asks its comparison in the spine class, and `cResI` is not.  This is
  not obtained from the failure of a sufficient premise.  `sel_narrow_not_tm`: by the exact
  decomposition, the narrowed continuation premise itself is not certified.
* `sel_plain`, `sel_not_dcl`: of the two sufficient premises, the row holds and the class of
  the comparisons fails.
* `selAlt`: a typing of the same reduct `h` at the same type `o.A` in the same store, by the
  lower bound of `o.A` read at the declaration typing of `o` itself; `selAlt_tm`: certified.
  It does not certify the computed derivation.  `sel_boundary`.

**D. The same comparison, and a continuation that ignores the new variable**: `ctlLet` is
`let h = λ(v : ⊤). v in f`, the function value typed at `o.A` by `cOutI`, the continuation the
variable rule for the old `f`.

* `ctl_compose`: the same composite.  `ctlOut`, `ctlOut_cont`, `ctlOut_form`: the narrowed
  derivation is the variable rule for `f`.
* **`ctlOut_tm`: the computed output is certified**, while `ctl_not_dcl`: the sufficient
  premise on the comparisons fails.  `ctl_control`.
* So the failure of the sufficient premise is not the failure of the certificate.  What is
  proved is these two derivations; no statement is made about every continuation.

All negatives are about one computed derivation and its certificate.  None says that a term
has no typing, and none is a failure of safety.
-/

namespace InitCompare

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

/-! ## A. The accepted residual -/

/-- **The extracted parts of the initializer of `rLet`**: one comparison by reflexivity. -/
theorem r_lam :
    lamParts (splitLet rLet rLet_tm (rfl : (split rLet).base = innerI)).init
      = ⟨.top, pInit, .snoc .nil .subtyp_refl⟩ := rfl

/-- **The actual composite**: the initial reflexivity, then the comparison of the list. -/
theorem r_compose :
    compose (lamParts (splitLet rLet rLet_tm (rfl : (split rLet).base = innerI)).init).wraps
      = .subtyp_trans .subtyp_refl .subtyp_refl := rfl

/-- **The record.** -/
theorem r_record :
    letVal stI ((split rLet).baseAt (b := innerI) rfl)
      = initAlloc stI pInit (.snoc .nil .subtyp_refl) (V := TopFun) pCont .nil :=
  xinit_record stI rLet rLet_tm (rfl : (split rLet).base = innerI)

/-- **The output**: at the computed base and its empty stack. -/
def rOut : GTy GI4 ΔI4 (.path fI4) TopFun :=
  allocPlug (letVal stI ((split rLet).baseAt (b := innerI) rfl)) (split rLet).frames

/-- It is the continuation premise narrowed by the actual composite. -/
theorem rOut_cont : rOut = gnarrow (.subtyp_trans .subtyp_refl .subtyp_refl) pCont := rfl

/-- **The store and the output are certified**, by the sufficient interface. -/
theorem rOut_certs : fnOK stI4 ∧ tmOK rOut :=
  xinit_suff_certified stI_fn rLet rLet_tm (rfl : (split rLet).base = innerI) rfl
    ⟨trivial, trivial⟩ (fun _ => trivial)

/-- The narrowed derivation is the variable rule for `f`: the new variable is not used. -/
theorem rOut_form : rOut = .ty_var rfl := rfl

/-! ## B. A nonempty computed frame stack -/

/-- **`let z = (let h = λ(v : ⊤). v in f) in z`**, with `rLet` as initializer typing. -/
def rIn : GTy GI ΔI progI TopFun := .ty_let (T := TopFun) (U := TopFun) rLet zCont

/-- **It is certified.** -/
theorem rIn_tm : tmOK rIn := ⟨rLet_tm, trivial⟩

/-- **Its computed decomposition**: one frame around `rLet`. -/
theorem split_rIn :
    split rIn = ⟨TopFun, innerI, rLet, .snoc (V := TopFun) .nil zCont .nil, rfl⟩ := rfl

/-- The record at the computed base. -/
theorem rf_record :
    letVal stI ((split rIn).baseAt (b := innerI) rfl)
      = initAlloc stI pInit (.snoc .nil .subtyp_refl) (V := TopFun) pCont .nil :=
  xinit_record stI rIn rIn_tm (rfl : (split rIn).base = innerI)

/-- **The output**: in the computed frame, weakened once. -/
def rfOut : GTy GI4 ΔI4 progI4 TopFun :=
  allocPlug (letVal stI ((split rIn).baseAt (b := innerI) rfl)) (split rIn).frames

/-- **The store and the output are certified**; the certificate of the frame is from
`rIn_tm`. -/
theorem rfOut_certs : fnOK stI4 ∧ tmOK rfOut :=
  xinit_suff_certified stI_fn rIn rIn_tm (rfl : (split rIn).base = innerI) rfl
    ⟨trivial, trivial⟩ (fun _ => trivial)

/-- Its form: the weakened frame around the output of A. -/
theorem rfOut_form : rfOut = .ty_let (T := TopFun) (U := TopFun) rOut zCont4 := rfl

/-- **The pinned step**, through the computed decomposition. -/
theorem rf_step : PDot.Source.Red ⟨_, γI, progI⟩ ⟨_, γI4, progI4⟩ Rename.succ :=
  split_alloc_step rIn (rfl : (split rIn).base = innerI)
    (letVal stI ((split rIn).baseAt (b := innerI) rfl))

/-- **Any step of the term**: its target, the weakening renaming and both certificates. -/
theorem rf_red {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γI, progI⟩ c' ρ) :
    c' = ⟨_, γI4, progI4⟩
      ∧ HEq ρ (Rename.succ : Rename (((([] : Sig),x),x),x) ((((([] : Sig),x),x),x),x))
      ∧ fnOK stI4 ∧ tmOK rfOut :=
  red_xinit stI_fn rIn rIn_tm (rfl : (split rIn).base = innerI) rfl ⟨trivial, trivial⟩
    (fun _ => trivial) hr

/-! ## C. `cOutI` around the introduction rule; the continuation returns the new variable -/

/-- `let h = λ(v : ⊤). v in h`. -/
abbrev selTm : Tm (((([] : Sig),x),x),x) := .lett (.val idLam) (.path (.var .here))

/-- `λ(v : ⊤). v : o.A`, by the introduction rule under `cOutI`. -/
def selInit : GTy GI ΔI (.val idLam) (.sel oI mA4) := .ty_sub (.ty_all_intro pInit) cOutI

/-- **`let h = λ(v : ⊤). v in h : o.A`**, the continuation the variable rule for `h`. -/
def selLet : GTy GI ΔI selTm (.sel oI mA4) :=
  .ty_let (T := .sel oI mA4) (U := .sel oI mA4) selInit bCont

/-- **The input is certified.** -/
theorem selLet_tm : tmOK selLet := ⟨trivial, trivial⟩

/-- The extracted parts of the initializer: the one comparison `cOutI`. -/
theorem sel_lam :
    lamParts (splitLet selLet selLet_tm (rfl : (split selLet).base = selTm)).init
      = ⟨.top, pInit, .snoc .nil cOutI⟩ := rfl

/-- **The actual composite used by the narrowing.** -/
theorem sel_compose :
    compose (lamParts (splitLet selLet selLet_tm (rfl : (split selLet).base = selTm)).init).wraps
      = .subtyp_trans .subtyp_refl cOutI := rfl

/-- **The declaration of the allocated function is the precise function type.** -/
theorem sel_W : (letVal stI ((split selLet).baseAt (b := selTm) rfl)).W = TopFun := rfl

/-- **The new store is certified**, by the unconditional result. -/
theorem sel_store : fnOK (letVal stI ((split selLet).baseAt (b := selTm) rfl)).store :=
  xinit_fn stI_fn selLet selLet_tm (rfl : (split selLet).base = selTm)

/-- **The computed output.** -/
def selOut : GTy GI4 ΔI4 (.path (.var .here)) (.sel oI' mA4) :=
  allocPlug (letVal stI ((split selLet).baseAt (b := selTm) rfl)) (split selLet).frames

/-- It is the continuation premise narrowed by the actual composite. -/
theorem selOut_cont : selOut = gnarrow (.subtyp_trans .subtyp_refl cOutI) bCont := rfl

/-- **Its actual form**: the variable rule for the new variable, under the weakened
composite. -/
theorem selOut_form :
    selOut = .ty_sub (.ty_var rfl) (.subtyp_trans .subtyp_refl cResI) := rfl

/-- **The computed output is not certified**, from its actual form: the comparison of a
subsumption at a path is asked in the spine class, and `cResI` is not in it. -/
theorem selOut_not_tm : ¬ tmOK selOut := fun h =>
  have h' : dclTy (.ty_var rfl : GTy GI4 ΔI4 (.path (.var .here)) TopFun)
      ∧ dclSub (.subtyp_trans .subtyp_refl cResI : GSub GI4 ΔI4 TopFun (.sel oI' mA4)) :=
    (congrArg tmOK selOut_form).mp h
  have h'' : dclSub (.subtyp_refl : GSub GI4 ΔI4 TopFun TopFun) ∧ dclSub cResI := h'.2
  cResI_not_dcl h''.2

/-- The narrowed continuation premise is not certified, by the exact decomposition. -/
theorem sel_narrow_not_tm :
    ¬ tmOK (gnarrow
      (compose (lamParts (splitLet selLet selLet_tm
        (rfl : (split selLet).base = selTm)).init).wraps)
      (splitLet selLet selLet_tm (rfl : (split selLet).base = selTm)).cont) :=
  fun h => selOut_not_tm
    ((xinit_exact stI selLet selLet_tm (rfl : (split selLet).base = selTm)).mpr
      ⟨h, fun _ => trivial⟩)

/-- The first sufficient premise holds: the type of the initializer is in the row `plain`. -/
theorem sel_plain :
    need (splitLet selLet selLet_tm (rfl : (split selLet).base = selTm)).T = .plain := rfl

/-- The second sufficient premise fails: the comparison is not in the spine class. -/
theorem sel_not_dcl :
    ¬ (lamParts (splitLet selLet selLet_tm (rfl : (split selLet).base = selTm)).init).wraps.dcl :=
  fun h => cOutI_not_dcl h.2

/-- **A typing of the same reduct at the same type in the same store**: the lower bound of
`o.A`, read at the declaration typing of `o` itself. -/
def selAlt : GTy GI4 ΔI4 (.path (.var .here)) (.sel oI' mA4) :=
  .ty_sub (.ty_var rfl) (.subtyp_sel2 (S := TopFun) (T := TopFun) oDeclI')

/-- **It is certified.** -/
theorem selAlt_tm : tmOK selAlt := ⟨trivial, precTy_var⟩

/-- **The boundary at the narrowing**: a certified input, certified entries of the new store,
the precise declaration, the computed output not certified, and a certified typing of the same
reduct at the same type. -/
theorem sel_boundary :
    tmOK selLet ∧ fnOK (letVal stI ((split selLet).baseAt (b := selTm) rfl)).store
      ∧ (letVal stI ((split selLet).baseAt (b := selTm) rfl)).W = TopFun
      ∧ ¬ tmOK selOut ∧ tmOK selAlt :=
  ⟨selLet_tm, sel_store, sel_W, selOut_not_tm, selAlt_tm⟩

/-! ## D. The same comparison; the continuation ignores the new variable -/

/-- The continuation `f : F`, under `h : o.A`: the variable rule for the old variable. -/
def ctlCont : GTy (GI.cons (.sel oI mA4)) ΔI.lift (.path fI4) TopFun := .ty_var rfl

/-- **`let h = λ(v : ⊤). v in f : F`**, the function value typed at `o.A` by `cOutI`. -/
def ctlLet : GTy GI ΔI innerI TopFun :=
  .ty_let (T := .sel oI mA4) (U := TopFun) selInit ctlCont

/-- **The input is certified.** -/
theorem ctlLet_tm : tmOK ctlLet := ⟨trivial, trivial⟩

/-- The same composite as in C. -/
theorem ctl_compose :
    compose (lamParts (splitLet ctlLet ctlLet_tm (rfl : (split ctlLet).base = innerI)).init).wraps
      = .subtyp_trans .subtyp_refl cOutI := rfl

/-- **The computed output.** -/
def ctlOut : GTy GI4 ΔI4 (.path fI4) TopFun :=
  allocPlug (letVal stI ((split ctlLet).baseAt (b := innerI) rfl)) (split ctlLet).frames

/-- It is the continuation premise narrowed by that composite. -/
theorem ctlOut_cont : ctlOut = gnarrow (.subtyp_trans .subtyp_refl cOutI) ctlCont := rfl

/-- Its actual form: the variable rule for `f`.  The composite does not occur. -/
theorem ctlOut_form : ctlOut = .ty_var rfl := rfl

/-- **The computed output is certified.** -/
theorem ctlOut_tm : tmOK ctlOut := (congrArg tmOK ctlOut_form).mpr trivial

/-- The sufficient premise on the comparisons fails here as in C. -/
theorem ctl_not_dcl :
    ¬ (lamParts (splitLet ctlLet ctlLet_tm (rfl : (split ctlLet).base = innerI)).init).wraps.dcl :=
  fun h => cOutI_not_dcl h.2

/-- **The control**: a certified input, the sufficient premise on the comparisons false,
certified entries of the new store, and the computed output certified. -/
theorem ctl_control :
    tmOK ctlLet
      ∧ ¬ (lamParts (splitLet ctlLet ctlLet_tm
            (rfl : (split ctlLet).base = innerI)).init).wraps.dcl
      ∧ fnOK (letVal stI ((split ctlLet).baseAt (b := innerI) rfl)).store ∧ tmOK ctlOut :=
  ⟨ctlLet_tm, ctl_not_dcl, xinit_fn stI_fn ctlLet ctlLet_tm (rfl : (split ctlLet).base = innerI),
    ctlOut_tm⟩

end InitCompare

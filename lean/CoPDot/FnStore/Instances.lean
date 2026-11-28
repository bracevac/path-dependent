import FnStore.Apply

/-!
# The stores and calls of GDOT-43 and GDOT-45, from their entries (GDOT-46, new)

**The stores** `stP3`, `stP4`, `stC4` (GDOT-43) and `stM` (GDOT-45), unchanged, have certified
function entries: `stP3_fn`, `stP4_fn`, `stC4_fn`, `stM_fn`.  Each is checked on the allocation
premises that the store has, with the certificates of GDOT-45: the body of `f`, the body of `h`
(`hBody_tm`), the entries of `k` (`kBodyP_tm`, `kBodyC_tm`), the body of `g` (`muBody_tm`).  The
literal entry of `o` is not inspected.

**The calls.**  Each is the accepted derivation, of the form `ty_all_elim (ty_var _) d₂`
(`isBare`).  For each: the derivation of the body that `fnBody` extracts (an equation by
unfolding), the output `appOut` at its source reduct and type, its certificate by `appOut_tm`,
and the step of the pinned reduction by `red_app_certified`.

* **`h o` in `stP3`** (`hoP`, `hoC`).  The extracted body is the entry of `h`, typed at
  `GP2`, `ΔP2` when `h` was allocated, weakened below its parameter past `h`
  (`hEntry_ty`).  Outputs `hoOut`, `hoOutC` type the function value `λ(y : o.A). y o` at
  `∀(y : o.A) ⊤`.  **They are equal to the accepted `kTyP` and `kTyC`** (`hoOut_eq`,
  `hoOutC_eq`).
* **`k f` in `stP4` and in `stC4`** (`contP`, `contC`).  The extracted body is the entry of
  `k` weakened past `k`, which is `kBody4`, `kBodyC4` (`kEntry_ty`, `kEntryC_ty`).  Outputs
  `kfOut`, `kfOutC` type `f o` at `⊤`.  **They are equal to the accepted `foP` and `foC`**
  (`kfOut_eq`, `kfOutC_eq`).
* **`g o` in `stM`** (`callGood`): the parameter is at a recursive type, the argument is the
  variable rule, the extracted body is the entry `muBody` weakened past `g` (`gEntry_ty`).
  Output `gOut`; it is equal to the substitution of GDOT-45 at the hand-written body
  (`gOut_eq`).

The five equalities are checked by unfolding both sides.  They are not used for a certificate:
each certificate is that of the extractor output, by the theorem.  The hand-written bodies of
GDOT-43 at the larger context (`hBody GP3 ΔP3`, `muBody GM ΔM`) are not inputs here.  In these
stores the weakened entry is equal to the hand-written body as a derivation (`hEntry_eq`,
`gEntry_eq`); that is a fact about these closed derivations, recorded and not used.

**An older function.**

* `hoP4`: `h o` in `stP4`, after the allocation of `k`.  `h` is not the newest variable; its
  entry is weakened past `h` and then past `k` (`hEntry4_ty`).  Output `hoOut4`, certified.
* `callL`: `h b` in `stL`, the store `stP3` extended by a literal
  `b = ν(z : {A : F..F}) {A = F}` allocated with a checked tree, whose claim `b.A : F..F` is in
  the claim environment.  The entry of `h` is weakened past the literal at its recursive type
  and with the claims of its tree (`hEntryL_ty`).  The argument `b : {A : ⊥..F}` is typed by the
  claim of the new literal.  Output `outL`, certified.  A test of the recovery of an entry and
  of its weakening; nothing is claimed of the literal or of a method.

**The boundary `callBad`** (GDOT-45), in the same store `stM` and with the same lookup of `g`:
its argument typing fails the row, so the premise of the theorem is missing
(`callBad_not_tm`).  Its typing and its typed reduct (`callBad_reduct`) are as accepted.  The
output derivation exists for it too, since `appOut` is defined for every argument typing
(`badOut`); it is the derivation that GDOT-45 computed (`badOut_eq`) and is not certified
(`badOut_not_tm`).  This is not a counterexample to the theorem.

**The call in the continuation of the accepted extension lemma is not an input either.**  The
continuation that `letVal` returns after the allocations of `f` and `h` (`DeclSub.lvH.cont`,
GDOT-43) is not the typing `ty_let hoP contP` of GDOT-43: each allocation narrows the
continuation by reflexivity at its variable.  Its form is computed (`lvH_cont`): the call `h o`
is `hoRefl`, whose function typing is the variable rule under a subsumption by reflexivity.
`hoRefl` is certified (`hoRefl_tm`) and is not of the form of the theorem (`hoRefl_not_bare`).
The instances above are at the accepted derivations `hoP`, `contP` of GDOT-43, which have that
form.

**`foP` and `foC` are outputs and not inputs.**  The last call `f o` has a variable as its
function path, but the accepted `foP`, `foC` type that path through a subsumption by two
selection rules (`foP_shape` of GDOT-43), so they are not of the form of the theorem
(`foP_not_bare`, `foC_not_bare`).  No typing of `f o` by the variable rule is put in their
place, and no certified reduct of `f o` is derived here.
-/

namespace FnStore

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl LStep Lookups)
open SealSource
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore
open PreciseSel
open DeclSub
open ClassSubst
open TermClass

/-! ## The entries of the stores -/

/-- **The store before the first application**: the bodies of `f` and of `h`. -/
theorem stP3_fn : fnOK stP3 := ⟨⟨trivial, trivial⟩, hBody_tm GP2 ΔP2⟩

/-- **The store after the allocation of `k`**: the entry of `k` that substitution typed. -/
theorem stP4_fn : fnOK stP4 := ⟨stP3_fn, kBodyP_tm⟩

theorem stC4_fn : fnOK stC4 := ⟨stP3_fn, kBodyC_tm⟩

/-- **The store with `g`.** -/
theorem stM_fn : fnOK stM := ⟨stP3_fn, muBody_tm GP3 ΔP3⟩

/-! ## The form of the input -/

/-- **An application whose function typing is the variable rule**, with nothing around it. -/
def isBare {s : Sig} {G : Ctx s} {Δ : SCl s} {e : Tm s} {U : Ty s} : GTy G Δ e U → Prop
  | .ty_all_elim (.ty_var _) _ => True
  | _ => False

theorem hoP_bare : isBare hoP := trivial

theorem hoC_bare : isBare hoC := trivial

theorem contP_bare : isBare contP := trivial

theorem contC_bare : isBare contC := trivial

theorem callGood_bare : isBare callGood := trivial

/-- **`foP` is not of that form**: its function typing is a subsumption. -/
theorem foP_not_bare : ¬ isBare foP := by
  rw [foP_shape]
  exact fun h => h

theorem foC_not_bare : ¬ isBare foC := by
  rw [foC_shape]
  exact fun h => h

/-! ## The call in the continuation of the accepted extension lemma -/

/-- **`h o`, the function typed by the variable rule under a subsumption by reflexivity.** -/
def hoRefl : GTy GP3 ΔP3 (.app h3 o3) (.all (.sel o3 mA4) .top) :=
  .ty_all_elim (S := TI) (T := .all xA .top) (.ty_sub (.ty_var rfl) .subtyp_refl) dArgP

/-- `k f`, with `f` typed through that subsumption before the lower bound of `o.A`. -/
def contRefl : GTy GP4 ΔP4 (.app k4 f4') .top :=
  .ty_all_elim (S := .sel o4 mA4) (T := .top) (.ty_var rfl)
    (.ty_sub (.ty_sub (.ty_var rfl) .subtyp_refl) (.subtyp_sel2 oDecl4))

/-- **The continuation that the accepted extension lemma returns after the allocations of `f`
and `h`**: each allocation narrows the continuation by reflexivity at its variable, so the
variable rule for `f` and for `h` is under a subsumption by reflexivity. -/
theorem lvH_cont : DeclSub.lvH.cont = .ty_let (U := .top) hoRefl contRefl := rfl

/-- **Its call `h o` is certified.** -/
theorem hoRefl_tm : tmOK hoRefl := (tmOK_app _ _).mpr ⟨⟨trivial, trivial⟩, dArgP_img⟩

/-- **It is not of the form of the theorem**: its function typing is a subsumption. -/
theorem hoRefl_not_bare : ¬ isBare hoRefl := fun h => h

/-! ## The first call, `h o` -/

/-- **The body of `h`, from the store**: its entry, typed when `h` was allocated, weakened
below its parameter past `h`. -/
theorem hEntry_ty :
    (fnBody stP3 .here (S := TI) (T := .all xA .top) rfl).ty
      = gweakenUnder Th3 (fun _ _ => none) (hBody GP2 ΔP2) := rfl

/-- **In this store the weakened entry is the body of `h` written in the context of the
call.** -/
theorem hEntry_eq : gweakenUnder Th3 (fun _ _ => none) (hBody GP2 ΔP2) = hBody GP3 ΔP3 := rfl

/-- **The output at `h o`**: a typing of `λ(y : o.A). y o` at the type of the call. -/
def hoOut : GTy GP3 ΔP3 (.val kLam) (.all (.sel o3 mA4) .top) :=
  appOut stP3 (x := .here) (S := TI) (T := .all xA .top) rfl dArgP

/-- **It is certified**, by the theorem. -/
theorem hoOut_tm : tmOK hoOut :=
  appOut_tm stP3_fn (x := .here) (S := TI) (T := .all xA .top) rfl dArgP hoP_tm

/-- **It is the accepted `kTyP`.** -/
theorem hoOut_eq : hoOut = kTyP := rfl

/-- **The step of the pinned reduction at `h o`.** -/
theorem ho_red {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γP3, .app h3 o3⟩ c' ρ) :
    c' = ⟨_, γP3, .val kLam⟩ ∧ tmOK hoOut :=
  red_app_certified stP3 stP3_fn (x := .here) (S := TI) (T := .all xA .top) rfl dArgP hoP_tm hr

/-- The same with the claim-typed argument. -/
def hoOutC : GTy GP3 ΔP3 (.val kLam) (.all (.sel o3 mA4) .top) :=
  appOut stP3 (x := .here) (S := TI) (T := .all xA .top) rfl dArgC

theorem hoOutC_tm : tmOK hoOutC :=
  appOut_tm stP3_fn (x := .here) (S := TI) (T := .all xA .top) rfl dArgC hoC_tm

theorem hoOutC_eq : hoOutC = kTyC := rfl

theorem hoC_red {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γP3, .app h3 o3⟩ c' ρ) :
    c' = ⟨_, γP3, .val kLam⟩ ∧ tmOK hoOutC :=
  red_app_certified stP3 stP3_fn (x := .here) (S := TI) (T := .all xA .top) rfl dArgC hoC_tm hr

/-! ## The second call, `k f` -/

/-- **The body of `k`, from the store**: its entry weakened past `k`. -/
theorem kEntry_ty :
    (fnBody stP4 .here (S := .sel o4 mA4) (T := .top) rfl).ty = kBody4 := rfl

/-- **The output at `k f`**: a typing of `f o` at the type of the call. -/
def kfOut : GTy GP4 ΔP4 (.app f4' o4) .top :=
  appOut stP4 (x := .here) (S := .sel o4 mA4) (T := .top) rfl fArg

/-- **It is certified**, by the theorem. -/
theorem kfOut_tm : tmOK kfOut :=
  appOut_tm stP4_fn (x := .here) (S := .sel o4 mA4) (T := .top) rfl fArg contP_tm

/-- **It is the accepted `foP`.** -/
theorem kfOut_eq : kfOut = foP := rfl

/-- **The step of the pinned reduction at `k f`.** -/
theorem kf_red {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γP4, .app k4 f4'⟩ c' ρ) :
    c' = ⟨_, γP4, .app f4' o4⟩ ∧ tmOK kfOut :=
  red_app_certified stP4 stP4_fn (x := .here) (S := .sel o4 mA4) (T := .top) rfl fArg contP_tm hr

/-- The same in the store whose entry of `k` comes from the claim-typed argument. -/
theorem kEntryC_ty :
    (fnBody stC4 .here (S := .sel o4 mA4) (T := .top) rfl).ty = kBodyC4 := rfl

def kfOutC : GTy GP4 ΔP4 (.app f4' o4) .top :=
  appOut stC4 (x := .here) (S := .sel o4 mA4) (T := .top) rfl fArgC

theorem kfOutC_tm : tmOK kfOutC :=
  appOut_tm stC4_fn (x := .here) (S := .sel o4 mA4) (T := .top) rfl fArgC contC_tm

theorem kfOutC_eq : kfOutC = foC := rfl

theorem kfC_red {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γP4, .app k4 f4'⟩ c' ρ) :
    c' = ⟨_, γP4, .app f4' o4⟩ ∧ tmOK kfOutC :=
  red_app_certified stC4 stC4_fn (x := .here) (S := .sel o4 mA4) (T := .top) rfl fArgC contC_tm hr

/-! ## A parameter at a recursive type, `g o` -/

/-- **The body of `g`, from the store**: its entry weakened past `g`. -/
theorem gEntry_ty :
    (fnBody stM .here (S := .mu TA4) (T := .all xA .top) rfl).ty
      = gweakenUnder Tg (fun _ _ => none) (muBody GP3 ΔP3) := rfl

/-- In this store the weakened entry is the body of `g` written in the context of the call. -/
theorem gEntry_eq : gweakenUnder Tg (fun _ _ => none) (muBody GP3 ΔP3) = muBody GM ΔM := rfl

/-- **The output at `g o`**, the argument by the variable rule. -/
def gOut : GTy GM ΔM (.val (.lam (.sel o4 mA4) (.app (.var .here) o5)))
    (.all (.sel o4 mA4) .top) :=
  appOut stM (x := .here) (S := .mu TA4) (T := .all xA .top) rfl oVarM

/-- **It is certified**, by the theorem. -/
theorem gOut_tm : tmOK gOut :=
  appOut_tm stM_fn (x := .here) (S := .mu TA4) (T := .all xA .top) rfl oVarM callGood_tm

/-- It is the substitution of GDOT-45 at the body written in the context of the call. -/
theorem gOut_eq : gOut = gsubst_tm oVarM (muBody GM ΔM) := rfl

/-- **The step of the pinned reduction at `g o`.** -/
theorem g_red {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γM, .app (.var .here) o4⟩ c' ρ) :
    c' = ⟨_, γM, .val (.lam (.sel o4 mA4) (.app (.var .here) o5))⟩ ∧ tmOK gOut :=
  red_app_certified stM stM_fn (x := .here) (S := .mu TA4) (T := .all xA .top) rfl oVarM
    callGood_tm hr

/-! ## The boundary: the same store and lookup, an argument that fails the row -/

/-- The output derivation at the argument typing of `callBad`.  It exists: `appOut` is defined
for every argument typing. -/
def badOut : GTy GM ΔM (.val (.lam (.sel o4 mA4) (.app (.var .here) o5)))
    (.all (.sel o4 mA4) .top) :=
  appOut stM (x := .here) (S := .mu TA4) (T := .all xA .top) rfl oReflM

/-- It is the derivation that GDOT-45 computed. -/
theorem badOut_eq : badOut = gsubst_tm oReflM (muBody GM ΔM) := rfl

/-- **It is not certified.** -/
theorem badOut_not_tm : ¬ tmOK badOut := by
  rw [badOut_eq]
  exact subBad_not_tm

/-- **The boundary**: the function entries of the store are certified and `g` looks up to its
value, but the call is not certified; it is in the class of GDOT-43, and its output is not
certified. -/
theorem callBad_boundary :
    fnOK stM ∧ Lookups γM (.defp (.var .here)) (.defv gLam) ∧ isBare callBad ∧
      dclApp callBad ∧ ¬ tmOK callBad ∧ ¬ tmOK badOut :=
  ⟨stM_fn, g_lookups, trivial, callBad_app, callBad_not_tm, badOut_not_tm⟩

/-! ## An older function, past a later function -/

/-- `h`, after the allocation of `k`. -/
abbrev h4 : Path ((((([] : Sig),x),x),x),x) := .var (.there .here)

theorem dArg4_img : imgOK (TI : Ty ((((([] : Sig),x),x),x),x)) dArg4 :=
  ⟨⟨trivial, trivial⟩, Or.inr ⟨precTy_var, trivial, trivial⟩⟩

/-- **`h o`, in the store after the allocation of `k`.** -/
def hoP4 : GTy GP4 ΔP4 (.app h4 o4) (.all (.sel o4 mA4) .top) :=
  .ty_all_elim (S := TI) (T := .all xA .top) (.ty_var rfl) dArg4

theorem hoP4_tm : tmOK hoP4 := (tmOK_app _ _).mpr ⟨trivial, dArg4_img⟩

/-- **The body of `h`, from that store**: its entry weakened past `h` and then past `k`. -/
theorem hEntry4_ty :
    (fnBody stP4 (.there .here) (S := TI) (T := .all xA .top) rfl).ty
      = gweakenUnder (.all (.sel o3 mA4) .top) (fun _ _ => none)
          (gweakenUnder Th3 (fun _ _ => none) (hBody GP2 ΔP2)) := rfl

/-- **The output**: a typing of `λ(y : o.A). y o`. -/
def hoOut4 : GTy GP4 ΔP4 (.val (.lam (.sel o4 mA4) (.app (.var .here) o5)))
    (.all (.sel o4 mA4) .top) :=
  appOut stP4 (x := .there .here) (S := TI) (T := .all xA .top) rfl dArg4

theorem hoOut4_tm : tmOK hoOut4 :=
  appOut_tm stP4_fn (x := .there .here) (S := TI) (T := .all xA .top) rfl dArg4 hoP4_tm

/-! ## An older function, past a later literal with claims -/

/-- `o ↦ …, f ↦ …, h ↦ …, b ↦ ν(z : {A : F..F}) {A = F}`. -/
abbrev γL : Store ((((([] : Sig),x),x),x),x) := γP3.cons (.new TA4 dA4)
abbrev GL : Ctx ((((([] : Sig),x),x),x),x) := GP3.cons (.mu TA4)
abbrev ΔL : SCl ((((([] : Sig),x),x),x),x) :=
  ΔP3.cons (claims (IA4 (t := (((([] : Sig),x),x),x))).flat)

/-- The tree of `b` fits: both bounds by reflexivity. -/
def treeL : TreeTy (((([] : Sig),x),x),x).length GP3 ΔP3 TA4 dA4 IA4 :=
  .node (fun e he => by cases List.mem_singleton.mp he; rfl)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
    (ResultInterface.Source.single .refl) (ResultInterface.Source.single .refl) .nil

/-- **The store with the later literal**, allocated with its checked tree. -/
def stL : GStoreTy γL GL ΔL := stP3.allocTree IA4 (.ty_defs_one .ty_def_typ) treeL

/-- Its function entries are those of `stP3`. -/
theorem stL_fn : fnOK stL := stP3_fn

/-- The claim of `b`. -/
theorem bL_claim : ΔL (.var .here) mA4 = some (TopFun, TopFun) := rfl

/-- **`b : {A : ⊥..F}`, from the claim of the new literal.** -/
def dArgL : GTy GL ΔL (.path (.var .here)) TI :=
  .ty_sub (.ty_claim bL_claim) (.subtyp_typ .subtyp_bot .subtyp_refl)

theorem dArgL_img : imgOK (TI : Ty ((((([] : Sig),x),x),x),x)) dArgL :=
  ⟨⟨trivial, trivial⟩, Or.inr ⟨trivial, trivial, trivial⟩⟩

/-- **`h b`.** -/
def callL : GTy GL ΔL (.app (.var (.there .here)) (.var .here))
    (.all (.sel (.var .here) mA4) .top) :=
  .ty_all_elim (S := TI) (T := .all xA .top) (.ty_var rfl) dArgL

theorem callL_tm : tmOK callL := (tmOK_app _ _).mpr ⟨trivial, dArgL_img⟩

/-- The lookup of `h`. -/
theorem hL_lookups : Lookups γL (.defp (.var (.there .here))) (.defv hLam) :=
  Lookups.single .lookup_var

/-- **The body of `h`, from that store**: its entry weakened past `h` and then past the
literal, at its recursive type and with the claims of its tree. -/
theorem hEntryL_ty :
    (fnBody stL (.there .here) (S := TI) (T := .all xA .top) rfl).ty
      = gweakenUnder (.mu TA4) (claims (IA4 (t := (((([] : Sig),x),x),x))).flat)
          (gweakenUnder Th3 (fun _ _ => none) (hBody GP2 ΔP2)) := rfl

/-- **The output**: a typing of `λ(y : b.A). y b`. -/
def outL : GTy GL ΔL
    (.val (.lam (.sel (.var .here) mA4) (.app (.var .here) (.var (.there .here)))))
    (.all (.sel (.var .here) mA4) .top) :=
  appOut stL (x := .there .here) (S := TI) (T := .all xA .top) rfl dArgL

theorem outL_tm : tmOK outL :=
  appOut_tm stL_fn (x := .there .here) (S := TI) (T := .all xA .top) rfl dArgL callL_tm

/-- **The step of the pinned reduction at `h b`.** -/
theorem hL_red {c' : PDot.Source.Conf} {ρ : Rename _ c'.s}
    (hr : PDot.Source.Red ⟨_, γL, .app (.var (.there .here)) (.var .here)⟩ c' ρ) :
    c' = ⟨_, γL, .val (.lam (.sel (.var .here) mA4)
      (.app (.var .here) (.var (.there .here))))⟩ ∧ tmOK outL :=
  red_app_certified stL stL_fn (x := .there .here) (S := TI) (T := .all xA .top) rfl dArgL
    callL_tm hr

end FnStore

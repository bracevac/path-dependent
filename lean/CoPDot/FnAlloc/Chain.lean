import FnAlloc.Spine

/-!
# The actual continuations of the caller, through its two applications (GDOT-47, new)

The chain starts **after** the accepted allocation of `o` by the rule with a tree, at the store
`DeclSub.lvO.store` and the continuation `DeclSub.lvO.cont` (GDOT-43, unchanged).  No
certificate is claimed for `prog_ty` or for that allocation.

```text
lvO.store, lvO.cont                              let f = … in let h = … in let k = h o in k f
  allocate f      lvF = letVal lvO.store lvO.cont
  allocate h      lvH = letVal lvF.store lvF.cont      let k = h o in k f
  reduce h o      red_let_tgt (red_app …)              let k = λ(y : o.A). y o in k f
  allocate k      lvK = letVal lvH.store kLetR         k f
  reduce k f      red_app …                            f o
```

Every state has a store typing with `fnOK` and a typing of its term with `tmOK`.  Each link is
an instance of one of the two general results (`letVal_certified_of_eq`, `spineOut_tm`) applied
to the certificate of the state before it.  The typings are the outputs of the accepted
`letVal` and of the accepted substitution; no typing of the same term is put in their place.

* **Start**: `lvO_fn` (the store has no function entry yet; established directly) and
  `lvO_cont_tm` (GDOT-45).  `lvO_form`: the continuation is a `let` of a function value typed
  by the introduction rule.
* **After `f`** (`lvF_cert`): the general allocation result.  `lvF_form`: the returned
  continuation is again of that form; it is `gnarrow subtyp_refl` of the premise, and in it the
  variable rule for `f` is under `subtyp_refl` (inside `contRefl`).
* **After `h`** (`lvH_cert`): the general allocation result at `lvF`.  By the accepted equation
  `FnStore.lvH_cont` the continuation is `ty_let hoRefl contRefl`; `lvH_prem`: the certificates
  of these two premises, from the certificate of the continuation.
* **`h o`** (`hoOutR`, `hoOutR_tm`): the general application result at `hoRefl`, whose function
  typing `hSpine` is the variable rule under one `subtyp_refl` (`hoRefl_form`,
  `hSpine_refl`).  **Its output is `hoOut`** of GDOT-46 (`hoOutR_eq`).  `step_ho`: the pinned
  step `red_let_tgt (red_app …)`; the continuation is renamed by the identity (`cont_id`), and
  its typing `contRefl` is kept.  `kLetR`, `kLetR_tm`: the typing of the reduced `let`, with
  that output and `contRefl`, and its certificate.
* **After `k`** (`lvK`, `lvK_cert`): the general allocation result at `kLetR`.  `kLetR_form`:
  its initializer is the introduction at the stored body `kBodyP`, by the accepted `hoOut_eq`
  and `kTyP_intro`.  **`lvK.store` is the accepted `stP4`** (`lvK_store`).  `lvK_cont`: the
  returned continuation is `kfRefl`, with the variable rule for `k` under `subtyp_refl`
  (`kSpine`) and the argument typing `fArgR`.  It is not `contP`.
* **`k f`** (`foR`, `foR_tm`): the general application result at `kfRefl`.  The output types
  the source term `f o` at `⊤`.  `step_kf`: the pinned step.
* `step_f`, `step_h`, `step_ho`, `step_k`, `step_kf`, `chain_trace`: the five states are those
  of the pinned reduction, from the state after the allocation of `o` to `f o`.

**The argument typing and the final derivation.**  `fArgR` is
`ty_sub (ty_sub (ty_var _) subtyp_refl) (subtyp_sel2 oDecl4)`: the argument `fArg` of GDOT-43
with one reflexive wrapper on the variable rule for `f`, added when `f` was allocated.  The
output is the substitution of `fArgR` in `kBody4` (`foR_def`), and its form is `foR_shape`.
**It is not `foP`** (`foR_ne_foP`): `foP` is the substitution of `fArg`, and the two differ by
that wrapper.  No wrapper is erased.

**Boundaries** (`spineApp`: an application whose function typing is in the class).

* `hoRefl_spine`, `kfRefl_spine`: the two calls of the chain are inputs.
* `foR_not_spine`: **the final typing of `f o` is not an input**: its function typing has a
  selection rule above the wrapped variable rule.  It is certified (`foR_tm`), and the chain
  stops there.  `foP_not_spine`, `foC_not_spine`: neither are the accepted `foP`, `foC`.
* `callBad_spine_boundary`: `callBad` (GDOT-45) is in a store with certified function entries
  and its function typing is in the class, and it is not certified: its argument fails the row.

A finite chain for one program.  It is not a statement about every execution.
-/

namespace FnAlloc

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
open FnStore

/-! ## The start -/

/-- **The store after the allocation of `o` has no function entry.** -/
theorem lvO_fn : fnOK DeclSub.lvO.store := trivial

/-- The rest of the suffix, under `f`. -/
def restO : GTy GP2 ΔP2 (.lett (.val hLam) (.lett (.app h3 o3) (.app k4 f4'))) .top :=
  .ty_let (T := Th3) (U := .top) (.ty_all_intro (hBody GP2 ΔP2)) (.ty_let (U := .top) hoP contP)

/-- **The continuation after `o` is a `let` of a function value typed by the introduction
rule.** -/
theorem lvO_form :
    DeclSub.lvO.cont = .ty_let (T := TopFun) (U := .top) (.ty_all_intro (.ty_var rfl)) restO :=
  rfl

/-! ## The allocation of `f` -/

/-- **After `f`**: the store and the continuation that the accepted extension returns are
certified, by the general result. -/
theorem lvF_cert : fnOK DeclSub.lvF.store ∧ tmOK DeclSub.lvF.cont :=
  letVal_certified_of_eq lvO_fn DeclSub.lvO.cont _ _ lvO_form lvO_cont_tm

/-- **The continuation after `f` is again of that form.**  It is the narrowed premise: the
variable rule for `f`, inside `contRefl`, is under `subtyp_refl`. -/
theorem lvF_form :
    DeclSub.lvF.cont
      = .ty_let (T := Th3) (U := .top) (.ty_all_intro (hBody GP2 ΔP2))
          (.ty_let (U := .top) hoP contRefl) := rfl

/-! ## The allocation of `h` -/

/-- **After `h`**: by the general result, from the certificates after `f`. -/
theorem lvH_cert : fnOK DeclSub.lvH.store ∧ tmOK DeclSub.lvH.cont :=
  letVal_certified_of_eq lvF_cert.1 DeclSub.lvF.cont _ _ lvF_form lvF_cert.2

/-- **The certificates of the two premises of the continuation after `h`**, from its
certificate and the accepted equation for it. -/
theorem lvH_prem : tmOK hoRefl ∧ tmOK contRefl := by
  have h := lvH_cert.2
  rw [lvH_cont] at h
  exact (tmOK_let (U := .top) hoRefl contRefl).mp h

/-! ## The application `h o` -/

/-- The typing of `h` in that continuation: the variable rule under one `subtyp_refl`. -/
def hSpine : GTy GP3 ΔP3 (.path h3) (.all TI (.all xA .top)) :=
  .ty_sub (.ty_var rfl) .subtyp_refl

theorem hoRefl_form : hoRefl = .ty_all_elim (S := TI) (T := .all xA .top) hSpine dArgP := rfl

theorem hSpine_refl : reflVar hSpine := ⟨trivial, trivial⟩

/-- **The output at the actual call `h o`**, in the actual store: a typing of
`λ(y : o.A). y o`. -/
def hoOutR : GTy GP3 ΔP3 (.val kLam) (.all (.sel o3 mA4) .top) :=
  spineOut DeclSub.lvH.store hSpine hSpine_refl dArgP

/-- **It is certified**, by the general result, from the certificates after `h`. -/
theorem hoOutR_tm : tmOK hoOutR :=
  spineOut_tm lvH_cert.1 hSpine hSpine_refl dArgP (hoRefl_form ▸ lvH_prem.1)

/-- **It is the output `hoOut` of GDOT-46.** -/
theorem hoOutR_eq : hoOutR = hoOut := rfl

/-- The continuation `k f` is renamed by the identity in that step. -/
theorem cont_id :
    (Tm.app k4 f4').rename (Rename.id (s := (((([] : Sig),x),x),x))).lift = .app k4 f4' := rfl

/-- **The pinned step**: `h o` is reduced in the initializer of the `let` of `k`. -/
theorem step_ho :
    PDot.Source.Red ⟨_, γP3, .lett (.app h3 o3) (.app k4 f4')⟩
      ⟨_, γP3, .lett (.val kLam) (.app k4 f4')⟩ Rename.id :=
  .red_let_tgt (.red_app h3_lookups)

/-- **The typing of the reduced `let`**: the output at `h o`, and the continuation typing
`contRefl` as it was. -/
def kLetR : GTy GP3 ΔP3 (.lett (.val kLam) (.app k4 f4')) .top :=
  .ty_let (U := .top) hoOutR contRefl

/-- **It is certified.** -/
theorem kLetR_tm : tmOK kLetR :=
  (tmOK_let (U := .top) hoOutR contRefl).mpr ⟨hoOutR_tm, lvH_prem.2⟩

/-! ## The allocation of `k` -/

/-- **The reduced `let` is a `let` of a function value typed by the introduction rule**, at the
stored body `kBodyP`: by the accepted equations `hoOut_eq` and `kTyP_intro`. -/
theorem kLetR_form : kLetR = .ty_let (U := .top) (.ty_all_intro kBodyP) contRefl :=
  congrArg (fun d => GTy.ty_let (U := .top) d contRefl)
    (hoOutR_eq.trans (hoOut_eq.trans kTyP_intro))

/-- **The output of the accepted extension at the `let` of `k`.** -/
def lvK := letVal DeclSub.lvH.store kLetR

/-- **After `k`**: by the general result, from the certificate of the reduced `let`. -/
theorem lvK_cert : fnOK lvK.store ∧ tmOK lvK.cont :=
  letVal_certified_of_eq lvH_cert.1 kLetR kBodyP contRefl kLetR_form kLetR_tm

/-- **Its store is the accepted `stP4`.** -/
theorem lvK_store : lvK.store = stP4 := rfl

/-- The typing of `k` in the returned continuation: the variable rule under one
`subtyp_refl`. -/
def kSpine : GTy GP4 ΔP4 (.path k4) (.all (.sel o4 mA4) .top) :=
  .ty_sub (.ty_var rfl) .subtyp_refl

theorem kSpine_refl : reflVar kSpine := ⟨trivial, trivial⟩

/-- **The argument typing in the returned continuation**: `f : F <: o.A`, the variable rule
for `f` under the `subtyp_refl` that its allocation added. -/
def fArgR : GTy GP4 ΔP4 (.path f4') (.sel o4 mA4) :=
  .ty_sub (.ty_sub (.ty_var rfl) .subtyp_refl) (.subtyp_sel2 oDecl4)

/-- `k f`, as the accepted extension returns it. -/
def kfRefl : GTy GP4 ΔP4 (.app k4 f4') .top :=
  .ty_all_elim (S := .sel o4 mA4) (T := .top) kSpine fArgR

/-- **The continuation after `k`.**  It is not `contP`. -/
theorem lvK_cont : lvK.cont = kfRefl := rfl

/-! ## The application `k f` -/

/-- **The output at the actual call `k f`**, in the actual store: a typing of `f o`. -/
def foR : GTy GP4 ΔP4 (.app f4' o4) .top :=
  spineOut lvK.store kSpine kSpine_refl fArgR

/-- **It is certified**, by the general result, from the certificates after `k`. -/
theorem foR_tm : tmOK foR := by
  have h := lvK_cert.2
  rw [lvK_cont] at h
  exact spineOut_tm lvK_cert.1 kSpine kSpine_refl fArgR h

/-- **The pinned step.** -/
theorem step_kf :
    PDot.Source.Red ⟨_, γP4, .app k4 f4'⟩ ⟨_, γP4, .app f4' o4⟩ Rename.id :=
  .red_app k4_lookups

/-- **The output is the accepted substitution of the actual argument typing in the entry of
`k` weakened past `k`.** -/
theorem foR_def : foR = gsubst_tm fArgR kBody4 := rfl

/-- **Its form**: the function typing of `f o` is `f : F <: o.A <: F`, with the variable rule
for `f` under `subtyp_refl`. -/
theorem foR_shape :
    foR = .ty_all_elim (S := .top) (T := .top) (.ty_sub fArgR (.subtyp_sel1 dArg4))
      (.ty_sub dArg4 .subtyp_top) := rfl

/-- Three nested subsumptions in the function typing of an application. -/
def threeSubs {s : Sig} {G : Ctx s} {Δ : SCl s} {e : Tm s} {U : Ty s} : GTy G Δ e U → Prop
  | .ty_all_elim (.ty_sub (.ty_sub (.ty_sub _ _) _) _) _ => True
  | _ => False

/-- **The output is not the accepted `foP`**: it has the reflexive wrapper of `f`. -/
theorem foR_ne_foP : foR ≠ foP := by
  intro h
  have h₁ : threeSubs foR := by
    rw [foR_shape]
    trivial
  have h₂ : ¬ threeSubs foP := by
    rw [foP_shape]
    exact fun h => h
  exact h₂ (h ▸ h₁)

/-! ## The states of the chain, in the pinned reduction -/

/-- The allocation of `f`. -/
theorem step_f :
    PDot.Source.Red ⟨_, γ4a, suffix⟩
      ⟨_, γP2, .lett (.val hLam) (.lett (.app h3 o3) (.app k4 f4'))⟩ Rename.succ :=
  .red_let_val

/-- The allocation of `h`. -/
theorem step_h :
    PDot.Source.Red ⟨_, γP2, .lett (.val hLam) (.lett (.app h3 o3) (.app k4 f4'))⟩
      ⟨_, γP3, .lett (.app h3 o3) (.app k4 f4')⟩ Rename.succ :=
  .red_let_val

/-- The allocation of `k`. -/
theorem step_k :
    PDot.Source.Red ⟨_, γP3, .lett (.val kLam) (.app k4 f4')⟩ ⟨_, γP4, .app k4 f4'⟩
      Rename.succ :=
  .red_let_val

/-- **The five steps of the chain**, from the state after the allocation of `o` to `f o`. -/
theorem chain_trace :
    PDot.Source.Reds ⟨_, γ4a, suffix⟩ ⟨_, γP4, .app f4' o4⟩ :=
  .step ⟨_, step_f⟩ (.step ⟨_, step_h⟩ (.step ⟨_, step_ho⟩ (.step ⟨_, step_k⟩
    (.step ⟨_, step_kf⟩ .refl))))

/-! ## Boundaries -/

/-- **An application whose function typing is in the class.** -/
def spineApp {s : Sig} {G : Ctx s} {Δ : SCl s} {e : Tm s} {U : Ty s} : GTy G Δ e U → Prop
  | .ty_all_elim df _ => reflVar df
  | _ => False

theorem hoRefl_spine : spineApp hoRefl := ⟨trivial, trivial⟩

theorem kfRefl_spine : spineApp kfRefl := ⟨trivial, trivial⟩

/-- **The final typing of `f o` is not an input of the application result**: its function
typing has a selection rule. -/
theorem foR_not_spine : ¬ spineApp foR := by
  rw [foR_shape]
  exact fun h => h.2

/-- **Neither are the accepted `foP` and `foC`.** -/
theorem foP_not_spine : ¬ spineApp foP := by
  rw [foP_shape]
  exact fun h => h.2

theorem foC_not_spine : ¬ spineApp foC := by
  rw [foC_shape]
  exact fun h => h.2

/-- **The argument condition**: a store with certified function entries and a function typing
in the class do not certify a call whose argument fails the row. -/
theorem callBad_spine_boundary : fnOK stM ∧ spineApp callBad ∧ ¬ tmOK callBad :=
  ⟨stM_fn, trivial, callBad_not_tm⟩

end FnAlloc

import FnAlloc.Chain

/-!
# A call at the declared function type of its variable (GDOT-48, new)

**The condition** (`declCall`), on a derivation whose root is the application rule
`ty_all_elim df d₂` with a variable `x` as function path and `df : x : ∀(z : S) T`:

```text
G.lookup x = ∀(z : S) T
```

* `S` and `T` are those of that application rule: the type that its first premise `df` has.
  The equation is between the declaration of `x` in the context and that type.  It is an
  equality of types, not a comparison in either direction.
* No other visible type is chosen, the context is not altered, the argument typing is not
  replaced, and nothing is assumed of a stored body.
* **The derivation `df` is not restricted** beyond what the certificate `tmOK` of the call
  asks of it.  It may use a selection rule or another comparison, if the type it ends at is
  the declared one.
* The function path is a variable and the root is the application rule: no subsumption around
  the application, and no function reached through a field.  A typing of the variable `x` that
  uses more rules is still a typing of the path `x`; it is not a different function path.
* The equation and the certificate of the call are premises.  This is not a result for every
  function typing.

**The output** (`declOut`): the unchanged `FnStore.appOut` at that equation (GDOT-46): the
accepted `gsubst_tm` applied to the given argument typing `d₂` and to the body that `fnBody`
extracts from the store derivation (`declOut_def`).  It types the reduct in the context and
claims of the call at `T[p/z]`, the type of the call.  The function typing `df` is an argument
of `declOut` only to name the call; the derivation does not contain it.

**The certificate** (`decl_app_tm`, `declOut_tm`), from `fnOK hγ`, the equation and
`tmOK (ty_all_elim df d₂)`.  Its three dependencies, separately:

* `call_img`: the certificate of the call gives the row of the domain `S` for `d₂`;
* `fnBody_tm` (GDOT-46): `fnOK` gives the certificate of the extracted body;
* the equation identifies the declaration of the stored function with the type of the call,
  so the body is typed under `S` at `T`.

Then `tmOK_gsubst_tm` (GDOT-45).  The comparisons inside `df` are not interpreted.  No typing is
taken out of `dcl_canon`, and no certificate of a looked-up body is assumed.  `declCall_tm`: the
same with the predicate on the original call as hypothesis.

**The lookup form** (`declRed`, `declRed_tm`, `decl_app_certified`): at the body of any given
lookup of `x`, with one cast along the equation of the bodies.  **The pinned step**
(`red_app_decl`): the reduct is the body of the entry with the argument, in the same store.

No `plain`, `rootTrees` or `jtrees`.  The premises are `GStoreTy`, `fnOK`, the certificate of
the call and the equation.

**The reflexive case of GDOT-47 is included** (`declCall_of_reflVar`): a function typing in
`reflVar` gives the equation by `reflVar_lookup`, and the output is `spineOut`
(`declOut_spine`).  The bare case: `declCall_bare`.

**Independence from the function typing** (`declOut_indep`): for one variable, one declared
type and one argument typing, two function typings give the same output.  Nothing is said of a
change of the argument typing; the output contains it.

Not shown: the equation from an arbitrary `df`; preservation of the condition by substitution
or reduction.
-/

namespace DeclCall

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
open FnAlloc

/-! ## The condition -/

/-- **An application of a variable at its declared function type**: the root is the
application rule, the function path is a variable, and the type of the function typing is the
declaration of that variable. -/
def declCall {s : Sig} {G : Ctx s} {Δ : SCl s} {e : Tm s} {U : Ty s} : GTy G Δ e U → Prop
  | .ty_all_elim (p := .var x) (S := S) (T := T) _ _ => G.lookup x = .all S T
  | _ => False

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-- **The condition at an application of a variable** is the equation. -/
theorem declCall_app {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (df : GTy G Δ (.path (.var x)) (.all S T)) {p : Path s} (d₂ : GTy G Δ (.path p) S) :
    declCall (.ty_all_elim df d₂) ↔ G.lookup x = .all S T :=
  Iff.rfl

/-- The bare call satisfies it. -/
theorem declCall_bare {x : BVar s .var} {S : Ty s} {T : Ty (s,x)} (hx : G.lookup x = .all S T)
    {p : Path s} (d₂ : GTy G Δ (.path p) S) :
    declCall (.ty_all_elim (Δ := Δ) (.ty_var hx) d₂) :=
  hx

/-- **The reflexive case of GDOT-47 satisfies it**: the equation is the one derived from the
function typing. -/
theorem declCall_of_reflVar {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (df : GTy G Δ (.path (.var x)) (.all S T)) (h : reflVar df) {p : Path s}
    (d₂ : GTy G Δ (.path p) S) : declCall (.ty_all_elim df d₂) :=
  reflVar_lookup df h x rfl

/-! ## The output -/

/-- **The output of the call `ty_all_elim df d₂`**: the construction of GDOT-46 at the
equation.  The function typing names the call; the derivation does not contain it. -/
def declOut (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (_df : GTy G Δ (.path (.var x)) (.all S T)) (hx : G.lookup x = .all S T) {p : Path s}
    (d₂ : GTy G Δ (.path p) S) :
    GTy G Δ ((fnBody hγ x hx).body.substPath p) (T.substPath p) :=
  appOut hγ hx d₂

/-- It is the unchanged `appOut`. -/
theorem declOut_eq (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (df : GTy G Δ (.path (.var x)) (.all S T)) (hx : G.lookup x = .all S T) {p : Path s}
    (d₂ : GTy G Δ (.path p) S) : declOut hγ df hx d₂ = appOut hγ hx d₂ := rfl

/-- **Its computation**: the accepted substitution of the argument typing in the body that the
store derivation has for the variable. -/
theorem declOut_def (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (df : GTy G Δ (.path (.var x)) (.all S T)) (hx : G.lookup x = .all S T) {p : Path s}
    (d₂ : GTy G Δ (.path p) S) :
    declOut hγ df hx d₂ = gsubst_tm d₂ (fnBody hγ x hx).ty := rfl

/-! ## The certificate -/

/-- **From the certificate of the call**: the row of the domain for the argument typing. -/
theorem call_img {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (df : GTy G Δ (.path (.var x)) (.all S T)) {p : Path s} (d₂ : GTy G Δ (.path p) S)
    (hc : tmOK (.ty_all_elim df d₂)) : imgOK S d₂ :=
  ((tmOK_app df d₂).mp hc).2

/-- **The output of a call at the declared function type is certified.** -/
theorem decl_app_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T)) (hx : G.lookup x = .all S T)
    {p : Path s} (d₂ : GTy G Δ (.path p) S) (hc : tmOK (.ty_all_elim df d₂)) :
    tmOK (appOut hγ hx d₂) :=
  tmOK_gsubst_tm d₂ (call_img df d₂ hc) (fnBody hγ x hx).ty (fnBody_tm hf hx)

/-- The same, named by the call. -/
theorem declOut_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T)) (hx : G.lookup x = .all S T)
    {p : Path s} (d₂ : GTy G Δ (.path p) S) (hc : tmOK (.ty_all_elim df d₂)) :
    tmOK (declOut hγ df hx d₂) :=
  decl_app_tm hf df hx d₂ hc

/-- **With the predicate on the original call as hypothesis.** -/
theorem declCall_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T)) {p : Path s}
    (d₂ : GTy G Δ (.path p) S) (hd : declCall (.ty_all_elim df d₂))
    (hc : tmOK (.ty_all_elim df d₂)) : tmOK (declOut hγ df hd d₂) :=
  decl_app_tm hf df hd d₂ hc

/-! ## The lookup form and the pinned step -/

/-- **The output at the body of a given lookup**, moved along the equation of the bodies. -/
def declRed (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (_df : GTy G Δ (.path (.var x)) (.all S T)) (hx : G.lookup x = .all S T) {p : Path s}
    (d₂ : GTy G Δ (.path p) S) {S₀ : Ty s} {body : Tm (s,x)}
    (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) :
    GTy G Δ (body.substPath p) (T.substPath p) :=
  redOut hγ hx d₂ hl

theorem declRed_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T)) (hx : G.lookup x = .all S T)
    {p : Path s} (d₂ : GTy G Δ (.path p) S) (hc : tmOK (.ty_all_elim df d₂)) {S₀ : Ty s}
    {body : Tm (s,x)} (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) :
    tmOK (declRed hγ df hx d₂ hl) :=
  (tmOK_gtm_cast _ rfl (appOut hγ hx d₂)).mpr (decl_app_tm hf df hx d₂ hc)

/-- **One application step, certified**, for a call at the declared function type. -/
theorem decl_app_certified (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T)) (hx : G.lookup x = .all S T)
    {p : Path s} (d₂ : GTy G Δ (.path p) S) (hc : tmOK (.ty_all_elim df d₂)) {S₀ : Ty s}
    {body : Tm (s,x)} (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) :
    ∃ dout : GTy G Δ (body.substPath p) (T.substPath p),
      dout = declRed hγ df hx d₂ hl ∧ tmOK dout :=
  ⟨_, rfl, declRed_tm hf df hx d₂ hc hl⟩

/-- **The step of the pinned reduction**, for a call at the declared function type. -/
theorem red_app_decl (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T)) (hx : G.lookup x = .all S T)
    {p : Path s} (d₂ : GTy G Δ (.path p) S) (hc : tmOK (.ty_all_elim df d₂))
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, .app (.var x) p⟩ c' ρ) :
    c' = ⟨s, γ, (fnBody hγ x hx).body.substPath p⟩ ∧ tmOK (declOut hγ df hx d₂) := by
  cases hr with
  | red_app hl =>
      refine ⟨?_, decl_app_tm hf df hx d₂ hc⟩
      rw [(fnBody_lookup hγ hx hl).2]

/-! ## The reflexive case, and independence from the function typing -/

/-- **At a function typing of the class of GDOT-47 the output is `spineOut`.** -/
theorem declOut_spine (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (df : GTy G Δ (.path (.var x)) (.all S T)) (h : reflVar df) {p : Path s}
    (d₂ : GTy G Δ (.path p) S) :
    declOut hγ df (declCall_of_reflVar df h d₂) d₂ = spineOut hγ df h d₂ := rfl

/-- **The output does not depend on the function typing**: for one variable, one declared type
and one argument typing, two function typings give the same derivation. -/
theorem declOut_indep (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (df df' : GTy G Δ (.path (.var x)) (.all S T)) (hx hx' : G.lookup x = .all S T)
    {p : Path s} (d₂ : GTy G Δ (.path p) S) :
    declOut hγ df hx d₂ = declOut hγ df' hx' d₂ := rfl

end

end DeclCall

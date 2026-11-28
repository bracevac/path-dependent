import FnStore.Entry

/-!
# One application step from the store, certified (GDOT-46, new)

For a call whose function typing is the variable rule:

```text
hγ : GStoreTy γ G Δ                         fnOK hγ
hx : G.lookup x = ∀(z : S) T
d₂ : G; Δ ⊢G p : S
tmOK (ty_all_elim (ty_var hx) d₂)
hl : γ ⊢ x ⤳* λ(z : S₀). body
──────────────────────────────────────────────────────────────
redOut hγ hx d₂ hl : G; Δ ⊢G body[p/z] : T[p/z]             tmOK (redOut hγ hx d₂ hl)
```

* `appOut hγ hx d₂`: **the output derivation**.  It is the accepted `gsubst_tm` (GDOT-40,
  unchanged) applied to the argument typing `d₂` and to the derivation of the body that
  `fnBody` extracts from the store derivation.  It types the extracted body with `p` for its
  parameter, in the context and claims of the call, at the type of the call.  It is defined for
  every `d₂`; the certificate is a separate statement.
* `appOut_tm`: **it is certified**, when the function entries of the store are (`fnOK`) and the
  call is (`tmOK`).  By `tmOK_beta` of GDOT-45, at the extracted body and its certificate
  `fnBody_tm`.  No typing of a body and no certificate of a body is a hypothesis.
* `bare_tm`: the certificate of such a call is the row of the domain for the argument typing;
  the variable rule has no condition.
* `redOut hγ hx d₂ hl`: the same derivation at the body of **any given lookup** of `x`, moved
  along the equation `body = (fnBody hγ x hx).body` of `fnBody_lookup`.  This is the only cast.
  `redOut_tm`: it is certified.  `app_certified`: the two together, in the form above.
* `red_app_certified`: **for the pinned reduction.**  Every step of `x p` from the store `γ`
  is to the configuration with the same store and the term `(fnBody hγ x hx).body[p/z]`, which
  is the term that `appOut` types; the context, the claims and the type are those of the call.
  `red_app_certified'`: the same with the reduct as an unknown.

**The scope of the input is exact**: the derivation `ty_all_elim (ty_var hx) d₂` itself.  No
subsumption or other rule in the typing of the function path, no subsumption around the
application, no lookup through a field or an alias.  The argument typing `d₂` is any
derivation that satisfies the row of `S`; precision is asked only where that row asks it.

One step.  The store does not change in it.  No invariant of configurations and no statement
about several steps is made.  `plain`, `rootTrees` and `jtrees` are not used.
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

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-- **The output of the step**: the accepted substitution of the argument typing in the body
that the store derivation has for the function variable. -/
def appOut (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (hx : G.lookup x = .all S T) {p : Path s} (d₂ : GTy G Δ (.path p) S) :
    GTy G Δ ((fnBody hγ x hx).body.substPath p) (T.substPath p) :=
  gsubst_tm d₂ (fnBody hγ x hx).ty

/-- The certificate of a call whose function typing is the variable rule is the row of the
domain for the argument typing. -/
theorem bare_tm {x : BVar s .var} {S : Ty s} {T : Ty (s,x)} (hx : G.lookup x = .all S T)
    {p : Path s} (d₂ : GTy G Δ (.path p) S) :
    tmOK (.ty_all_elim (Δ := Δ) (.ty_var hx) d₂) ↔ imgOK S d₂ :=
  ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-- **The output is certified.** -/
theorem appOut_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T : Ty (s,x)} (hx : G.lookup x = .all S T) {p : Path s} (d₂ : GTy G Δ (.path p) S)
    (hc : tmOK (.ty_all_elim (.ty_var hx) d₂)) : tmOK (appOut hγ hx d₂) :=
  tmOK_beta hc (fnBody hγ x hx).ty (fnBody_tm hf hx)

/-- **The output at the body of a given lookup**: the same derivation, along the equation of
the looked-up body with the body of the entry. -/
def redOut (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (hx : G.lookup x = .all S T) {p : Path s} (d₂ : GTy G Δ (.path p) S) {S₀ : Ty s}
    {body : Tm (s,x)} (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) :
    GTy G Δ (body.substPath p) (T.substPath p) :=
  gtm_cast (congrArg (fun b => Tm.substPath b p) (fnBody_lookup hγ hx hl).2.symm) rfl
    (appOut hγ hx d₂)

/-- **It is certified.** -/
theorem redOut_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T : Ty (s,x)} (hx : G.lookup x = .all S T) {p : Path s} (d₂ : GTy G Δ (.path p) S)
    (hc : tmOK (.ty_all_elim (.ty_var hx) d₂)) {S₀ : Ty s} {body : Tm (s,x)}
    (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) : tmOK (redOut hγ hx d₂ hl) :=
  (tmOK_gtm_cast _ _ _).mpr (appOut_tm hf hx d₂ hc)

/-- **One application step, certified**: a typing of the reduct at the type of the call, which
is the accepted substitution at the extracted body, and its certificate. -/
theorem app_certified (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T : Ty (s,x)} (hx : G.lookup x = .all S T) {p : Path s} (d₂ : GTy G Δ (.path p) S)
    (hc : tmOK (.ty_all_elim (.ty_var hx) d₂)) {S₀ : Ty s} {body : Tm (s,x)}
    (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) :
    ∃ dout : GTy G Δ (body.substPath p) (T.substPath p),
      dout = redOut hγ hx d₂ hl ∧ tmOK dout :=
  ⟨_, rfl, redOut_tm hf hx d₂ hc hl⟩

/-- **The step of the pinned reduction**: the reduct is the extracted body with the argument for
its parameter, in the same store, and the output derivation types it and is certified. -/
theorem red_app_certified (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T : Ty (s,x)} (hx : G.lookup x = .all S T) {p : Path s} (d₂ : GTy G Δ (.path p) S)
    (hc : tmOK (.ty_all_elim (.ty_var hx) d₂)) {c' : PDot.Source.Conf}
    {ρ : Rename s c'.s} (hr : PDot.Source.Red ⟨s, γ, .app (.var x) p⟩ c' ρ) :
    c' = ⟨s, γ, (fnBody hγ x hx).body.substPath p⟩ ∧ tmOK (appOut hγ hx d₂) := by
  cases hr with
  | red_app hl =>
      refine ⟨?_, appOut_tm hf hx d₂ hc⟩
      rw [(fnBody_lookup hγ hx hl).2]

/-- **The same, with the reduct as an unknown**: a term, a typing of it in the context and
claims of the call at the type of the call, and its certificate. -/
theorem red_app_certified' (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T : Ty (s,x)} (hx : G.lookup x = .all S T) {p : Path s} (d₂ : GTy G Δ (.path p) S)
    (hc : tmOK (.ty_all_elim (.ty_var hx) d₂)) {c' : PDot.Source.Conf}
    {ρ : Rename s c'.s} (hr : PDot.Source.Red ⟨s, γ, .app (.var x) p⟩ c' ρ) :
    ∃ (t' : Tm s) (dout : GTy G Δ t' (T.substPath p)), c' = ⟨s, γ, t'⟩ ∧ tmOK dout :=
  ⟨_, appOut hγ hx d₂, (red_app_certified hγ hf hx d₂ hc hr).1,
    (red_app_certified hγ hf hx d₂ hc hr).2⟩

end

end FnStore

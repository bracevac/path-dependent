import SubCall.Wraps

/-!
# An application under finite subsumption wrappers (GDOT-50, new)

**The input**: one application of a variable `x` under zero or more subsumptions,

```text
w.app (ty_all_elim df d₂)        w : Wraps (T[p/z]) U
```

with the wrappers `w` of `SubCall/Wraps.lean`: the actual comparisons around the whole call,
in their order.  The base call `ty_all_elim df d₂` is in one of two accepted forms.  **The two
are kept apart**; a call can be in both, with different outputs (`FnCompare.rrOut_ne`), and
nothing here chooses between them, normalizes one, or says that they agree.

**The output**: the same wrappers, in the same order, around the accepted output of the base
call.  It types the reduct at the final type `U`, in the context and claims of the call.

```text
declWrapOut = w.app (declOut hγ df hx d₂)            the base at the declared type      (GDOT-48)
cmpWrapOut  = w.app (cmpOut hγ hx c₁ c₂ d₂)          the base through one comparison    (GDOT-49)
```

* No wrapper: the accepted output (`declWrapOut_nil`, `cmpWrapOut_nil`).  One wrapper:
  `ty_sub out c` (`declWrapOut_one`, `cmpWrapOut_one`).  One more: `declWrapOut_snoc`,
  `cmpWrapOut_snoc`.
* No comparison is composed, no reflexivity is removed, no other typing is chosen.

**The shape of the stored body** (`entry_isPath`, `lookup_isPath`): the body of the entry with
the argument for its parameter is a path exactly when the body of the entry is; so is the body
of any given lookup of `x` with the argument.

**The wrapper condition**: `IsPath entry.body → w.dcl`.  When the stored body is a path, every
comparison around the call is in the spine class; otherwise nothing.

**The certificates.**

* `decl_wrap_iff`, `cmp_wrap_iff`: **the condition is necessary and sufficient** for the
  certificate of the wrapped output, given the hypotheses of the base theorem.  The certificate
  of the wrapped input is used only for its base call (`tmOK_wraps_app`): at an application the
  wrappers are not read, so the condition does not follow from it.
* `decl_wrap_tm`, `cmp_wrap_tm`: the certificate of the output.  `decl_wrap_tm_uniform`,
  `cmp_wrap_tm_uniform`: with `w.dcl` unconditionally.
* `decl_sub_iff`, `cmp_sub_iff`: the case of one wrapper, `tmOK (ty_sub out c) ↔
  (IsPath entry.body → dclSub c)`.

The certificate of the base output is not assumed: it is `declOut_tm` (GDOT-48) or `cmp_app_tm`
(GDOT-49), from `fnOK` and the certificate of the base call.  The hypotheses are `GStoreTy`,
`fnOK`, the actual wrapped call, the conditions of its family, and the wrapper condition.  None
of the older `plain`, `rootTrees`, `jtrees`.

**The lookup form** (`declWrapRed`, `cmpWrapRed`, with `_tm` and `_certified`): the wrappers
around the accepted output at the body of a given lookup.  The one cast is the one of the base
output, inside the wrappers; `declWrapRed_eq`, `cmpWrapRed_eq` move it outside.  **The pinned
step** (`red_wrap_decl`, `red_wrap_cmp`): the reduct is the body of the entry with the
argument, in the same store, and the output types it at `U`.

**On an actual derivation** (`declPartsOut`, `declParts_tm`, `red_parts_decl`): for any typing
`d` of `x p` whose application rule is at the declared type of `x`, the output is computed
from `appParts d`: its wrappers around the output of its application rule.

Not shown: that the wrapper condition is kept by reduction; a subsumption around a `let`.
-/

namespace SubCall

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

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-! ## The shape of the stored body -/

/-- **The body of the entry with the argument is a path exactly when the body of the entry
is.** -/
theorem entry_isPath (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (hx : G.lookup x = .all S T) (p : Path s) :
    IsPath ((fnBody hγ x hx).body.substPath p) ↔ IsPath (fnBody hγ x hx).body :=
  isPath_substPath _ p

/-- **The body of a given lookup with the argument is a path exactly when the body of the
entry is.** -/
theorem lookup_isPath (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (hx : G.lookup x = .all S T) {S₀ : Ty s} {body : Tm (s,x)}
    (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) (p : Path s) :
    IsPath (body.substPath p) ↔ IsPath (fnBody hγ x hx).body := by
  rw [(fnBody_lookup hγ hx hl).2]
  exact isPath_substPath _ p

/-! ## The base at the declared type (GDOT-48) -/

/-- **The output of a wrapped call at the declared function type**: the same wrappers around
`declOut`. -/
def declWrapOut (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (df : GTy G Δ (.path (.var x)) (.all S T)) (hx : G.lookup x = .all S T) {p : Path s}
    (d₂ : GTy G Δ (.path p) S) {U : Ty s} (w : Wraps G Δ (T.substPath p) U) :
    GTy G Δ ((fnBody hγ x hx).body.substPath p) U :=
  w.app (declOut hγ df hx d₂)

/-- No wrapper: the accepted output. -/
theorem declWrapOut_nil (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (df : GTy G Δ (.path (.var x)) (.all S T)) (hx : G.lookup x = .all S T) {p : Path s}
    (d₂ : GTy G Δ (.path p) S) : declWrapOut hγ df hx d₂ .nil = declOut hγ df hx d₂ := rfl

/-- **One wrapper**: the subsumption rule with that comparison around the accepted output. -/
theorem declWrapOut_one (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (df : GTy G Δ (.path (.var x)) (.all S T)) (hx : G.lookup x = .all S T) {p : Path s}
    (d₂ : GTy G Δ (.path p) S) {U : Ty s} (c : GSub G Δ (T.substPath p) U) :
    declWrapOut hγ df hx d₂ (.snoc .nil c) = .ty_sub (declOut hγ df hx d₂) c := rfl

/-- One more wrapper. -/
theorem declWrapOut_snoc (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (df : GTy G Δ (.path (.var x)) (.all S T)) (hx : G.lookup x = .all S T) {p : Path s}
    (d₂ : GTy G Δ (.path p) S) {U V : Ty s} (w : Wraps G Δ (T.substPath p) U)
    (c : GSub G Δ U V) :
    declWrapOut hγ df hx d₂ (.snoc w c) = .ty_sub (declWrapOut hγ df hx d₂ w) c := rfl

/-- **The wrapper condition is necessary and sufficient** for the certificate of the wrapped
output of a call at the declared function type. -/
theorem decl_wrap_iff {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T)) (hx : G.lookup x = .all S T)
    {p : Path s} (d₂ : GTy G Δ (.path p) S) {U : Ty s} (w : Wraps G Δ (T.substPath p) U)
    (hc : tmOK (w.app (.ty_all_elim df d₂))) :
    tmOK (declWrapOut hγ df hx d₂ w) ↔ (IsPath (fnBody hγ x hx).body → w.dcl) :=
  wraps_out_iff w (declOut hγ df hx d₂)
    (declOut_tm hf df hx d₂ ((tmOK_wraps_app w (.ty_all_elim df d₂)).mp hc))

/-- **The wrapped output of a call at the declared function type is certified.** -/
theorem decl_wrap_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T)) (hx : G.lookup x = .all S T)
    {p : Path s} (d₂ : GTy G Δ (.path p) S) {U : Ty s} (w : Wraps G Δ (T.substPath p) U)
    (hc : tmOK (w.app (.ty_all_elim df d₂)))
    (hw : IsPath (fnBody hγ x hx).body → w.dcl) : tmOK (declWrapOut hγ df hx d₂ w) :=
  (decl_wrap_iff hf df hx d₂ w hc).mpr hw

/-- **The uniform corollary**: every comparison around the call in the spine class. -/
theorem decl_wrap_tm_uniform {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var}
    {S : Ty s} {T : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T))
    (hx : G.lookup x = .all S T) {p : Path s} (d₂ : GTy G Δ (.path p) S) {U : Ty s}
    (w : Wraps G Δ (T.substPath p) U) (hc : tmOK (w.app (.ty_all_elim df d₂))) (hw : w.dcl) :
    tmOK (declWrapOut hγ df hx d₂ w) :=
  decl_wrap_tm hf df hx d₂ w hc (fun _ => hw)

/-- **One wrapper**, at the declared function type. -/
theorem decl_sub_iff {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T)) (hx : G.lookup x = .all S T)
    {p : Path s} (d₂ : GTy G Δ (.path p) S) {U : Ty s} (c : GSub G Δ (T.substPath p) U)
    (hc : tmOK (.ty_sub (.ty_all_elim df d₂) c)) :
    tmOK (.ty_sub (declOut hγ df hx d₂) c) ↔ (IsPath (fnBody hγ x hx).body → dclSub c) :=
  sub_out_iff (declOut hγ df hx d₂)
    (declOut_tm hf df hx d₂ ((tmOK_wraps_app (.snoc .nil c) (.ty_all_elim df d₂)).mp hc)) c

/-- **The output at the body of a given lookup**: the wrappers around the accepted output at
that body. -/
def declWrapRed (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (df : GTy G Δ (.path (.var x)) (.all S T)) (hx : G.lookup x = .all S T) {p : Path s}
    (d₂ : GTy G Δ (.path p) S) {U : Ty s} (w : Wraps G Δ (T.substPath p) U) {S₀ : Ty s}
    {body : Tm (s,x)} (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) :
    GTy G Δ (body.substPath p) U :=
  w.app (declRed hγ df hx d₂ hl)

/-- It is the wrapped output, moved along the equation of the bodies. -/
theorem declWrapRed_eq (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (df : GTy G Δ (.path (.var x)) (.all S T)) (hx : G.lookup x = .all S T) {p : Path s}
    (d₂ : GTy G Δ (.path p) S) {U : Ty s} (w : Wraps G Δ (T.substPath p) U) {S₀ : Ty s}
    {body : Tm (s,x)} (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) :
    declWrapRed hγ df hx d₂ w hl
      = gtm_cast (congrArg (fun b => Tm.substPath b p) (fnBody_lookup hγ hx hl).2.symm) rfl
          (declWrapOut hγ df hx d₂ w) :=
  wraps_gtm_cast _ w (appOut hγ hx d₂)

theorem declWrapRed_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T)) (hx : G.lookup x = .all S T)
    {p : Path s} (d₂ : GTy G Δ (.path p) S) {U : Ty s} (w : Wraps G Δ (T.substPath p) U)
    (hc : tmOK (w.app (.ty_all_elim df d₂)))
    (hw : IsPath (fnBody hγ x hx).body → w.dcl) {S₀ : Ty s} {body : Tm (s,x)}
    (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) :
    tmOK (declWrapRed hγ df hx d₂ w hl) :=
  (tmOK_wraps_iff w (declRed hγ df hx d₂ hl)).mpr
    ⟨declRed_tm hf df hx d₂ ((tmOK_wraps_app w (.ty_all_elim df d₂)).mp hc) hl,
      fun hp => hw ((lookup_isPath hγ hx hl p).mp hp)⟩

/-- **One application step under wrappers, certified**, at the declared function type. -/
theorem decl_wrap_certified (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {x : BVar s .var}
    {S : Ty s} {T : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T))
    (hx : G.lookup x = .all S T) {p : Path s} (d₂ : GTy G Δ (.path p) S) {U : Ty s}
    (w : Wraps G Δ (T.substPath p) U) (hc : tmOK (w.app (.ty_all_elim df d₂)))
    (hw : IsPath (fnBody hγ x hx).body → w.dcl) {S₀ : Ty s} {body : Tm (s,x)}
    (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) :
    ∃ dout : GTy G Δ (body.substPath p) U,
      dout = declWrapRed hγ df hx d₂ w hl ∧ tmOK dout :=
  ⟨_, rfl, declWrapRed_tm hf df hx d₂ w hc hw hl⟩

/-- **The step of the pinned reduction**, for a wrapped call at the declared function type. -/
theorem red_wrap_decl (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T)) (hx : G.lookup x = .all S T)
    {p : Path s} (d₂ : GTy G Δ (.path p) S) {U : Ty s} (w : Wraps G Δ (T.substPath p) U)
    (hc : tmOK (w.app (.ty_all_elim df d₂)))
    (hw : IsPath (fnBody hγ x hx).body → w.dcl)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, .app (.var x) p⟩ c' ρ) :
    c' = ⟨s, γ, (fnBody hγ x hx).body.substPath p⟩ ∧ tmOK (declWrapOut hγ df hx d₂ w) := by
  cases hr with
  | red_app hl =>
      refine ⟨?_, decl_wrap_tm hf df hx d₂ w hc hw⟩
      rw [(fnBody_lookup hγ hx hl).2]

/-! ## The base through one comparison of function types (GDOT-49) -/

/-- **The output of a wrapped call through one comparison of function types**: the same
wrappers around `cmpOut`. -/
def cmpWrapOut (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)}
    (hx : G.lookup x = .all S₁ T₁) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) {U : Ty s}
    (w : Wraps G Δ (T₂.substPath p) U) :
    GTy G Δ ((fnBody hγ x hx).body.substPath p) U :=
  w.app (cmpOut hγ hx c₁ c₂ d₂)

/-- No wrapper: the accepted output. -/
theorem cmpWrapOut_nil (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) :
    cmpWrapOut hγ hx c₁ c₂ d₂ .nil = cmpOut hγ hx c₁ c₂ d₂ := rfl

/-- **One wrapper**: the subsumption rule with that comparison around the accepted output. -/
theorem cmpWrapOut_one (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) {U : Ty s}
    (c : GSub G Δ (T₂.substPath p) U) :
    cmpWrapOut hγ hx c₁ c₂ d₂ (.snoc .nil c) = .ty_sub (cmpOut hγ hx c₁ c₂ d₂) c := rfl

/-- One more wrapper. -/
theorem cmpWrapOut_snoc (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) {U V : Ty s}
    (w : Wraps G Δ (T₂.substPath p) U) (c : GSub G Δ U V) :
    cmpWrapOut hγ hx c₁ c₂ d₂ (.snoc w c) = .ty_sub (cmpWrapOut hγ hx c₁ c₂ d₂ w) c := rfl

/-- **The wrapper condition is necessary and sufficient** for the certificate of the wrapped
output of a call through one comparison of function types. -/
theorem cmp_wrap_iff {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) {U : Ty s}
    (w : Wraps G Δ (T₂.substPath p) U)
    (hc : tmOK (w.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂)))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁)
    (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂) :
    tmOK (cmpWrapOut hγ hx c₁ c₂ d₂ w) ↔ (IsPath (fnBody hγ x hx).body → w.dcl) :=
  wraps_out_iff w (cmpOut hγ hx c₁ c₂ d₂)
    (cmp_app_tm hf hx df₀ c₁ c₂ d₂
      ((tmOK_wraps_app w (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂)).mp hc) hn h₁ h₂)

/-- **The wrapped output of a call through one comparison of function types is certified.** -/
theorem cmp_wrap_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) {U : Ty s}
    (w : Wraps G Δ (T₂.substPath p) U)
    (hc : tmOK (w.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂)))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁)
    (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    (hw : IsPath (fnBody hγ x hx).body → w.dcl) : tmOK (cmpWrapOut hγ hx c₁ c₂ d₂ w) :=
  (cmp_wrap_iff hf hx df₀ c₁ c₂ d₂ w hc hn h₁ h₂).mpr hw

/-- **The uniform corollary**: the result comparison and every comparison around the call in
the spine class. -/
theorem cmp_wrap_tm_uniform {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var}
    {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) {U : Ty s}
    (w : Wraps G Δ (T₂.substPath p) U)
    (hc : tmOK (w.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂)))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁) (h₂ : dclSub c₂) (hw : w.dcl) :
    tmOK (cmpWrapOut hγ hx c₁ c₂ d₂ w) :=
  cmp_wrap_tm hf hx df₀ c₁ c₂ d₂ w hc hn h₁ (fun _ => h₂) (fun _ => hw)

/-- **One wrapper**, through one comparison of function types. -/
theorem cmp_sub_iff {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) {U : Ty s}
    (c : GSub G Δ (T₂.substPath p) U)
    (hc : tmOK (.ty_sub (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂) c))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁)
    (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂) :
    tmOK (.ty_sub (cmpOut hγ hx c₁ c₂ d₂) c) ↔ (IsPath (fnBody hγ x hx).body → dclSub c) :=
  sub_out_iff (cmpOut hγ hx c₁ c₂ d₂)
    (cmp_app_tm hf hx df₀ c₁ c₂ d₂
      ((tmOK_wraps_app (.snoc .nil c)
        (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂)).mp hc) hn h₁ h₂) c

/-- **The output at the body of a given lookup**: the wrappers around the accepted output at
that body. -/
def cmpWrapRed (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)}
    (hx : G.lookup x = .all S₁ T₁) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) {U : Ty s}
    (w : Wraps G Δ (T₂.substPath p) U) {S₀ : Ty s} {body : Tm (s,x)}
    (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) :
    GTy G Δ (body.substPath p) U :=
  w.app (cmpRed hγ hx c₁ c₂ d₂ hl)

/-- It is the wrapped output, moved along the equation of the bodies. -/
theorem cmpWrapRed_eq (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) {U : Ty s}
    (w : Wraps G Δ (T₂.substPath p) U) {S₀ : Ty s} {body : Tm (s,x)}
    (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) :
    cmpWrapRed hγ hx c₁ c₂ d₂ w hl
      = gtm_cast (congrArg (fun b => Tm.substPath b p) (fnBody_lookup hγ hx hl).2.symm) rfl
          (cmpWrapOut hγ hx c₁ c₂ d₂ w) :=
  wraps_gtm_cast _ w (cmpOut hγ hx c₁ c₂ d₂)

theorem cmpWrapRed_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) {U : Ty s}
    (w : Wraps G Δ (T₂.substPath p) U)
    (hc : tmOK (w.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂)))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁)
    (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    (hw : IsPath (fnBody hγ x hx).body → w.dcl) {S₀ : Ty s} {body : Tm (s,x)}
    (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) :
    tmOK (cmpWrapRed hγ hx c₁ c₂ d₂ w hl) :=
  (tmOK_wraps_iff w (cmpRed hγ hx c₁ c₂ d₂ hl)).mpr
    ⟨cmpRed_tm hf hx df₀ c₁ c₂ d₂
        ((tmOK_wraps_app w (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂)).mp hc) hn h₁ h₂
        hl,
      fun hp => hw ((lookup_isPath hγ hx hl p).mp hp)⟩

/-- **One application step under wrappers, certified**, through one comparison of function
types. -/
theorem cmp_wrap_certified (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {x : BVar s .var}
    {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) {U : Ty s}
    (w : Wraps G Δ (T₂.substPath p) U)
    (hc : tmOK (w.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂)))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁)
    (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    (hw : IsPath (fnBody hγ x hx).body → w.dcl) {S₀ : Ty s} {body : Tm (s,x)}
    (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) :
    ∃ dout : GTy G Δ (body.substPath p) U,
      dout = cmpWrapRed hγ hx c₁ c₂ d₂ w hl ∧ tmOK dout :=
  ⟨_, rfl, cmpWrapRed_tm hf hx df₀ c₁ c₂ d₂ w hc hn h₁ h₂ hw hl⟩

/-- **The step of the pinned reduction**, for a wrapped call through one comparison of
function types. -/
theorem red_wrap_cmp (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) {U : Ty s}
    (w : Wraps G Δ (T₂.substPath p) U)
    (hc : tmOK (w.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂)))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁)
    (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    (hw : IsPath (fnBody hγ x hx).body → w.dcl)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, .app (.var x) p⟩ c' ρ) :
    c' = ⟨s, γ, (fnBody hγ x hx).body.substPath p⟩ ∧ tmOK (cmpWrapOut hγ hx c₁ c₂ d₂ w) := by
  cases hr with
  | red_app hl =>
      refine ⟨?_, cmp_wrap_tm hf hx df₀ c₁ c₂ d₂ w hc hn h₁ h₂ hw⟩
      rw [(fnBody_lookup hγ hx hl).2]

/-! ## On an actual derivation, at the declared type -/

/-- **The output computed from an actual typing of `x p`** whose application rule is at the
declared function type of `x`: the wrappers of the derivation around the output of its
application rule. -/
def declPartsOut (hγ : GStoreTy γ G Δ) {x : BVar s .var} {p : Path s} {U : Ty s}
    (d : GTy G Δ (.app (.var x) p) U)
    (hx : G.lookup x = .all (appParts d).dom (appParts d).res) :
    GTy G Δ ((fnBody hγ x hx).body.substPath p) U :=
  declWrapOut hγ (appParts d).fn hx (appParts d).arg (appParts d).wraps

/-- **It is certified**, from the certificate of the given derivation. -/
theorem declParts_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {p : Path s}
    {U : Ty s} (d : GTy G Δ (.app (.var x) p) U)
    (hx : G.lookup x = .all (appParts d).dom (appParts d).res) (hc : tmOK d)
    (hw : IsPath (fnBody hγ x hx).body → (appParts d).wraps.dcl) :
    tmOK (declPartsOut hγ d hx) :=
  wraps_out_iff (appParts d).wraps (declOut hγ (appParts d).fn hx (appParts d).arg)
    (declOut_tm hf (appParts d).fn hx (appParts d).arg ((tmOK_appParts d).mp hc)) |>.mpr hw

/-- **The step of the pinned reduction**, on an actual typing of `x p`. -/
theorem red_parts_decl (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {x : BVar s .var} {p : Path s}
    {U : Ty s} (d : GTy G Δ (.app (.var x) p) U)
    (hx : G.lookup x = .all (appParts d).dom (appParts d).res) (hc : tmOK d)
    (hw : IsPath (fnBody hγ x hx).body → (appParts d).wraps.dcl)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, .app (.var x) p⟩ c' ρ) :
    c' = ⟨s, γ, (fnBody hγ x hx).body.substPath p⟩ ∧ tmOK (declPartsOut hγ d hx) := by
  cases hr with
  | red_app hl =>
      refine ⟨?_, declParts_tm hf d hx hc hw⟩
      rw [(fnBody_lookup hγ hx hl).2]

end

end SubCall

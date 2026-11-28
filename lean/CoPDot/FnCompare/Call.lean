import DeclCall.Boundary

/-!
# A call through one comparison of function types (GDOT-49, new)

**The input form** (`cmpCall`, `cmpCall_app`).  An application of a variable `x` whose function
typing is one comparison of function types above a typing at the declared type of `x`:

```text
hx  : G.lookup x = ∀(z : S₁) T₁
df₀ : x : ∀(z : S₁) T₁
c₁  : S₂ <: S₁
c₂  : T₁ <: T₂                         under z : S₂
df  = ty_sub df₀ (subtyp_all c₁ c₂)    : x : ∀(z : S₂) T₂
d₂  : p : S₂
call = ty_all_elim df d₂               : x p : T₂[p/z]
```

* The statements below take `df₀`, `c₁`, `c₂` and `d₂` as explicit parameters and name the call
  by the constructors above.  The comparisons are the premises of the comparison rule of the
  call; no other comparison between the same types is chosen.
* **Two domains.**  `S₁` is the declared parameter type: the stored body is typed under it.
  `S₂` is the visible domain: the argument is typed at it.
* The declaration equality is about the type of `df₀`.  The visible function type
  `∀(z : S₂) T₂` is the declared one only if `S₁ = S₂` and `T₁ = T₂` (`cmp_decl_iff`).
* `df₀` is not restricted beyond what the certificate of the call asks.  There is one
  comparison of function types, directly above `df₀`; no chain of comparisons that change the
  function type.

**The certificate of the call does not read the two comparisons** (`cmpCall_tm_iff`): it is
`dclTy df₀` and the row of `S₂` for `d₂`.  The spine class admits a comparison of function
types whatever its premises are.  So the conditions on `c₁` and `c₂` below are premises of
their own.

**The transported body** (`cmpBody`) **and the output** (`cmpOut`), with `entry = fnBody hγ x hx`
extracted from the store derivation:

```text
cmpBody = ty_sub (gnarrow c₁ entry.ty) c₂     : entry.body : T₂           under z : S₂
cmpOut  = gsubst_tm d₂ cmpBody                : entry.body[p/z] : T₂[p/z]
```

Both definitions are these terms as they stand: the accepted narrowing of the entry by `c₁`,
the subsumption rule with `c₂`, the accepted substitution of `d₂`.  They need no index cast of
their own; the casts are those inside the accepted `gnarrow` and `gsubst_tm`.  The output does
not contain `df₀`.

**The conditions**, on the comparison premises and on the syntax of the stored body:

```text
need S₁ = plain          dclSub c₁          IsPath entry.body → dclSub c₂
```

* `need S₁ = plain` is the row of the *declared* parameter type in the image condition of
  GDOT-44.  It is not the older store predicate `plain`.
* The third is asked only when the body of the entry is a path.

**Why the third is conditional** (`tmOK_sub_iff`).  The certificate reads a subsumption in two
ways.  At a path it is the spine class: the premise in `dclTy` and the comparison in `dclSub`.
At a term that is not a path it is the certificate of the premise, and the comparison is not
read.  In one statement: `tmOK (ty_sub d c) ↔ tmOK d ∧ (IsPath e → dclSub c)`.  Hence
`cmpBody_tm_iff`: given the certificate of the narrowed entry, the condition on `c₂` is
equivalent to the certificate of `cmpBody`.

**The certificates.**

* `cmpNarrow_tm`: the narrowed entry, from `fnBody_tm` and `tmOK_gnarrow` (GDOT-45), which
  uses `need S₁ = plain` and `dclSub c₁`.
* `cmpBody_tm`: the transported body.
* `cmp_app_tm`: **the output**, by `tmOK_gsubst_tm` at the row of `S₂` for `d₂`, which the
  certificate of the call supplies (`call_img`).
* `cmp_app_tm_uniform`: the corollary with `dclSub c₂` unconditionally.
* `cmpCall_out_tm`: the same with the predicate on the call as hypothesis.

No certificate of the narrowed body, of the subsumed body or of the reduct is assumed; each is
derived from the stored entry.  Nothing is taken out of `dcl_canon`.

**The lookup form** (`cmpRed`, `cmpRed_tm`, `cmp_app_certified`): at the body of any given
lookup of `x`, with one cast along the equation of the bodies.  The parameter type of the
looked-up function is the declared `S₁` (`cmp_lookup_dom`).  **The pinned step**
(`red_app_cmp`): the reduct is the body of the entry with the argument, in the same store, and
the output types it in the context and claims of the call at `T₂[p/z]`.

The premises are `GStoreTy`, `fnOK`, the certificate of the call, the declaration equality of
`df₀`, and the three conditions.  None of the older `plain`, `rootTrees`, `jtrees`.

GDOT-48 stays as it is.  This theorem does not contain it: GDOT-48 has no condition on the
row of the domain.  Where both apply the two outputs are different terms in general; no
equality with `declOut` is stated here (see `FnCompare/Instances.lean`).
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

/-! ## The input form -/

/-- **An application of a variable through one comparison of function types above a typing at
its declared type**: the root is the application rule, the function path is a variable `x`, the
function typing is the subsumption rule with the comparison rule of function types, and the
type of the premise of that subsumption is the declaration of `x`. -/
def cmpCall {s : Sig} {G : Ctx s} {Δ : SCl s} {e : Tm s} {U : Ty s} : GTy G Δ e U → Prop
  | .ty_all_elim (p := .var x) (.ty_sub (T := .all S₁ T₁) _ (.subtyp_all _ _)) _ =>
      G.lookup x = .all S₁ T₁
  | _ => False

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-- **The form at explicit premises** is the declaration equality of `df₀`. -/
theorem cmpCall_app {x : BVar s .var} {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)}
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) :
    cmpCall (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂) ↔ G.lookup x = .all S₁ T₁ :=
  Iff.rfl

/-- **The certificate of the call does not read the two comparisons**: it is the spine class of
`df₀` and the row of the visible domain for the argument typing. -/
theorem cmpCall_tm_iff {x : BVar s .var} {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)}
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) :
    tmOK (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂) ↔ dclTy df₀ ∧ imgOK S₂ d₂ :=
  ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, trivial⟩, h.2⟩⟩

/-- **The declaration equality of GDOT-48 at the visible type**: under the equation for `df₀`
it holds exactly when the two function types are equal. -/
theorem cmp_decl_iff {x : BVar s .var} {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)}
    (hx : G.lookup x = .all S₁ T₁) (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁))
    (c₁ : GSub G Δ S₂ S₁) (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s}
    (d₂ : GTy G Δ (.path p) S₂) :
    declCall (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂) ↔ S₁ = S₂ ∧ T₁ = T₂ := by
  rw [declCall_app, hx]
  exact ⟨fun h => ⟨(Ty.all.inj h).1, (Ty.all.inj h).2⟩, fun h => by rw [h.1, h.2]⟩

/-! ## The transported body and the output -/

/-- **The transported body**: the entry narrowed by the domain comparison, under the result
comparison. -/
def cmpBody (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)}
    (hx : G.lookup x = .all S₁ T₁) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) :
    GTy (G.cons S₂) Δ.lift (fnBody hγ x hx).body T₂ :=
  .ty_sub (gnarrow c₁ (fnBody hγ x hx).ty) c₂

/-- **The output**: the accepted substitution of the argument typing in the transported
body. -/
def cmpOut (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)}
    (hx : G.lookup x = .all S₁ T₁) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) :
    GTy G Δ ((fnBody hγ x hx).body.substPath p) (T₂.substPath p) :=
  gsubst_tm d₂ (cmpBody hγ hx c₁ c₂)

/-- The transported body, written out. -/
theorem cmpBody_def (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)}
    (hx : G.lookup x = .all S₁ T₁) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) :
    cmpBody hγ hx c₁ c₂ = .ty_sub (gnarrow c₁ (fnBody hγ x hx).ty) c₂ := rfl

/-- The output, written out. -/
theorem cmpOut_def (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)}
    (hx : G.lookup x = .all S₁ T₁) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) :
    cmpOut hγ hx c₁ c₂ d₂
      = gsubst_tm d₂ (.ty_sub (gnarrow c₁ (fnBody hγ x hx).ty) c₂) := rfl

/-! ## Subsumption in the certificate -/

/-- **A subsumption is certified exactly when its premise is, and, at a path, the comparison is
in the spine class.**  At a term that is not a path the comparison is not read. -/
theorem tmOK_sub_iff {e : Tm s} {T U : Ty s} (d : GTy G Δ e T) (c : GSub G Δ T U) :
    tmOK (.ty_sub d c) ↔ tmOK d ∧ (IsPath e → dclSub c) := by
  cases e with
  | path p =>
      exact ⟨fun h => ⟨(tmOK_path d).mpr ((tmOK_sub_path d c).mp h).1,
          fun _ => ((tmOK_sub_path d c).mp h).2⟩,
        fun h => (tmOK_sub_path d c).mpr ⟨(tmOK_path d).mp h.1, h.2 trivial⟩⟩
  | val v =>
      exact ⟨fun h => ⟨(tmOK_sub d c (fun hp => hp)).mp h, fun hp => hp.elim⟩,
        fun h => (tmOK_sub d c (fun hp => hp)).mpr h.1⟩
  | app p q =>
      exact ⟨fun h => ⟨(tmOK_sub d c (fun hp => hp)).mp h, fun hp => hp.elim⟩,
        fun h => (tmOK_sub d c (fun hp => hp)).mpr h.1⟩
  | lett t u =>
      exact ⟨fun h => ⟨(tmOK_sub d c (fun hp => hp)).mp h, fun hp => hp.elim⟩,
        fun h => (tmOK_sub d c (fun hp => hp)).mpr h.1⟩

/-! ## The certificates -/

/-- **The narrowed entry is certified**, at a declared parameter type in the row `plain` and a
domain comparison in the spine class. -/
theorem cmpNarrow_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁) (c₁ : GSub G Δ S₂ S₁)
    (hn : need S₁ = .plain) (h₁ : dclSub c₁) : tmOK (gnarrow c₁ (fnBody hγ x hx).ty) :=
  tmOK_gnarrow c₁ hn h₁ (fnBody hγ x hx).ty (fnBody_tm hf hx)

/-- **The certificate of the transported body**, exactly: that of the narrowed entry, and the
result comparison in the spine class when the body of the entry is a path. -/
theorem cmpBody_tm_iff (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) :
    tmOK (cmpBody hγ hx c₁ c₂)
      ↔ tmOK (gnarrow c₁ (fnBody hγ x hx).ty) ∧ (IsPath (fnBody hγ x hx).body → dclSub c₂) :=
  tmOK_sub_iff _ c₂

/-- **The transported body is certified.** -/
theorem cmpBody_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (hn : need S₁ = .plain) (h₁ : dclSub c₁)
    (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂) : tmOK (cmpBody hγ hx c₁ c₂) :=
  (cmpBody_tm_iff hγ hx c₁ c₂).mpr ⟨cmpNarrow_tm hf hx c₁ hn h₁, h₂⟩

/-- **The output of a call through one comparison of function types is certified.** -/
theorem cmp_app_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂)
    (hc : tmOK (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁)
    (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂) : tmOK (cmpOut hγ hx c₁ c₂ d₂) :=
  tmOK_gsubst_tm d₂ (call_img (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂ hc) (cmpBody hγ hx c₁ c₂)
    (cmpBody_tm hf hx c₁ c₂ hn h₁ h₂)

/-- **The uniform corollary**: the result comparison in the spine class, whatever the body
is. -/
theorem cmp_app_tm_uniform {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var}
    {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂)
    (hc : tmOK (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁) (h₂ : dclSub c₂) :
    tmOK (cmpOut hγ hx c₁ c₂ d₂) :=
  cmp_app_tm hf hx df₀ c₁ c₂ d₂ hc hn h₁ (fun _ => h₂)

/-- **With the predicate on the call as hypothesis.** -/
theorem cmpCall_out_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂)
    (hd : cmpCall (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (hc : tmOK (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁)
    (h₂ : IsPath (fnBody hγ x hd).body → dclSub c₂) : tmOK (cmpOut hγ hd c₁ c₂ d₂) :=
  cmp_app_tm hf hd df₀ c₁ c₂ d₂ hc hn h₁ h₂

/-! ## The lookup form and the pinned step -/

/-- **A lookup of the variable has the declared parameter type**, not the visible one. -/
theorem cmp_lookup_dom (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S₁ : Ty s} {T₁ : Ty (s,x)}
    (hx : G.lookup x = .all S₁ T₁) {S₀ : Ty s} {body : Tm (s,x)}
    (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) : S₀ = S₁ :=
  (fnBody_lookup hγ hx hl).1

/-- **The output at the body of a given lookup**, moved along the equation of the bodies. -/
def cmpRed (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)}
    (hx : G.lookup x = .all S₁ T₁) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) {S₀ : Ty s}
    {body : Tm (s,x)} (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) :
    GTy G Δ (body.substPath p) (T₂.substPath p) :=
  gtm_cast (congrArg (fun b => Tm.substPath b p) (fnBody_lookup hγ hx hl).2.symm) rfl
    (cmpOut hγ hx c₁ c₂ d₂)

theorem cmpRed_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂)
    (hc : tmOK (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁)
    (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂) {S₀ : Ty s} {body : Tm (s,x)}
    (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) :
    tmOK (cmpRed hγ hx c₁ c₂ d₂ hl) :=
  (tmOK_gtm_cast _ rfl (cmpOut hγ hx c₁ c₂ d₂)).mpr (cmp_app_tm hf hx df₀ c₁ c₂ d₂ hc hn h₁ h₂)

/-- **One application step, certified**, for a call through one comparison of function
types. -/
theorem cmp_app_certified (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {x : BVar s .var}
    {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂)
    (hc : tmOK (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁)
    (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂) {S₀ : Ty s} {body : Tm (s,x)}
    (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) :
    ∃ dout : GTy G Δ (body.substPath p) (T₂.substPath p),
      dout = cmpRed hγ hx c₁ c₂ d₂ hl ∧ tmOK dout :=
  ⟨_, rfl, cmpRed_tm hf hx df₀ c₁ c₂ d₂ hc hn h₁ h₂ hl⟩

/-- **The step of the pinned reduction**, for a call through one comparison of function
types. -/
theorem red_app_cmp (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂)
    (hc : tmOK (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁)
    (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, .app (.var x) p⟩ c' ρ) :
    c' = ⟨s, γ, (fnBody hγ x hx).body.substPath p⟩ ∧ tmOK (cmpOut hγ hx c₁ c₂ d₂) := by
  cases hr with
  | red_app hl =>
      refine ⟨?_, cmp_app_tm hf hx df₀ c₁ c₂ d₂ hc hn h₁ h₂⟩
      rw [(fnBody_lookup hγ hx hl).2]

end

end FnCompare

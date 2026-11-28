import ConditionalStep.Terminal

/-!
# The supported cases, as data (GDOT-59, new)

For an actual `hγ : GStoreTy γ G Δ`, `d : t : U` and `hd : tmOK d`, `Ready hγ d hd` is a type
whose elements name **one supported case** at the computed base `(split d).typing`, with the
conditions of the accepted result for that case.  It is data: the two cases for a call are
separate constructors, and an element says which one was chosen.

```text
path hb               the computed base term is a path                       no step
fn hb                 the computed base term is a function value             no step
decl hb hx hw         a call of a variable at its declared function type     GDOT-56
cmp hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw
                      a call through one comparison of function types        GDOT-56
letPath hb hI hw      a let of a path                                        GDOT-57
letFn hb hn hc hw     a let of a function value                              GDOT-58
```

Every constructor has the equation `hb` naming the computed base term, and then exactly the
premises of the accepted result:

* `decl`: `hx`, the declaration of the function variable is the function type of the
  application rule, at the domain and codomain that the accepted `appParts` extracts from the
  computed base; `hw`, the wrapper condition on the extracted comparisons when the stored body
  is a path.  **The function typing of the call is arbitrary**: it is not asked to be the
  variable rule.
* `cmp`: the displayed function typing `ty_sub df₀ (subtyp_all c₁ c₂)` with an arbitrary `df₀`
  at the declared type `hx`, the argument typing and the comparisons, and `he`, their equality
  with the computed base; `hn`, the declared domain in the row `plain`; `h₁`, `h₂`, the two
  comparisons in the spine class (the second when the stored body is a path); `hw`, the
  wrapper condition.  `cmp_parts`: under `he` the accepted `appParts` of the computed base are
  the displayed data, so the displayed function typing is the actual one.
* `letPath`: `hI`, the image row of the path typing extracted by `splitLet`; `hw`, the
  condition on the extracted comparisons when the continuation is a path.
* `letFn`: `hn`, the type of the initializer extracted by `splitLet` in the row `plain`;
  `hc`, the comparisons around the introduction rule extracted by `lamParts` in the spine
  class; `hw`, the condition on the weakened extracted comparisons of the `let` when the
  continuation is a path.

**What a witness does not contain.**  No typing of a reduct, no certificate of an output, no
statement about a step, and no certificate of the narrowed continuation of an allocation: only
conditions on the input.  The conditions `hw` of the two call cases and `h₂` read the stored
body of the function in the typed store `hγ`; this is the store of the input.

**The two call cases are not disjoint** (`ov_both`, accepted), and no priority between them is
set: a witness is a choice.  There is no case for another call.

**The connection with the classification of GDOT-57.**  For an equation `hb` naming the
computed base term, the form `splitForm d hd` is the constructor of that term at the data the
witness uses, up to the term index: `splitForm_path`, `splitForm_fn`, `splitForm_app`,
`splitForm_letPath`, `splitForm_letFn`.  With `splitForm_typing` the form gives back the
computed base.
-/

namespace ConditionalStep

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
open InitCompare

/-- **A supported case at the computed base of a certified derivation in a typed store**, with
the conditions of the accepted result for that case.  The family of a call is part of the
data. -/
inductive Ready {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} (hγ : GStoreTy γ G Δ)
    {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d) : Type where
  | path {p : Path s} (hb : (split d).base = .path p) : Ready hγ d hd
  | fn {S : Ty s} {b : Tm (s,x)} (hb : (split d).base = .val (.lam S b)) : Ready hγ d hd
  | decl {x : BVar s .var} {p : Path s} (hb : (split d).base = .app (.var x) p)
      (hx : G.lookup x
        = .all (appParts ((split d).baseAt hb)).dom (appParts ((split d).baseAt hb)).res)
      (hw : IsPath (fnBody hγ x hx).body → (appParts ((split d).baseAt hb)).wraps.dcl) :
      Ready hγ d hd
  | cmp {x : BVar s .var} {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)} {p : Path s}
      (hb : (split d).base = .app (.var x) p) (hx : G.lookup x = .all S₁ T₁)
      (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
      (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (d₂ : GTy G Δ (.path p) S₂)
      (wIn : Wraps G Δ (T₂.substPath p) (split d).T)
      (he : (split d).baseAt hb
        = wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
      (hn : need S₁ = .plain) (h₁ : dclSub c₁)
      (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
      (hw : IsPath (fnBody hγ x hx).body → wIn.dcl) : Ready hγ d hd
  | letPath {p : Path s} {u₀ : Tm (s,x)} (hb : (split d).base = .lett (.path p) u₀)
      (hI : imgOK (splitLet d hd hb).T (splitLet d hd hb).init)
      (hw : IsPath u₀ → (splitLet d hd hb).wraps.dcl) : Ready hγ d hd
  | letFn {S : Ty s} {b : Tm (s,x)} {u₀ : Tm (s,x)}
      (hb : (split d).base = .lett (.val (.lam S b)) u₀)
      (hn : need (splitLet d hd hb).T = .plain)
      (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
      (hw : IsPath u₀
        → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
            (splitLet d hd hb).wraps).dcl) : Ready hγ d hd

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-! ## The comparison case reconstructs the actual function typing -/

/-- **Under the equation of the comparison case, the accepted parts of the computed base are
the displayed data.** -/
theorem cmp_parts {t : Tm s} {U : Ty s} (d : GTy G Δ t U) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} {p : Path s} (hb : (split d).base = .app (.var x) p)
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (d₂ : GTy G Δ (.path p) S₂)
    (wIn : Wraps G Δ (T₂.substPath p) (split d).T)
    (he : (split d).baseAt hb
      = wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂)) :
    appParts ((split d).baseAt hb)
      = ⟨S₂, T₂, .ty_sub df₀ (.subtyp_all c₁ c₂), d₂, wIn⟩ := by
  rw [he]
  exact appParts_wraps (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂ wIn

/-! ## The classification at a named term -/

/-- The classification does not depend on the name of the term. -/
theorem classify_cast {b b' : Tm s} {T : Ty s} (hb : b = b') (d₀ : GTy G Δ b T)
    (hs : Stopped b) (hd₀ : tmOK d₀) (hs' : Stopped b') (hd' : tmOK (gtm_cast hb rfl d₀)) :
    HEq (classify d₀ hs hd₀) (classify (gtm_cast hb rfl d₀) hs' hd') := by
  subst hb
  exact HEq.rfl

theorem classify_path {p : Path s} {T : Ty s} (d₀ : GTy G Δ (.path p) T)
    (hs : Stopped (Tm.path p)) (hd₀ : tmOK d₀) :
    classify d₀ hs hd₀ = .path d₀ ((tmOK_path d₀).mp hd₀) := rfl

theorem classify_app {q p : Path s} {T : Ty s} (d₀ : GTy G Δ (.app q p) T)
    (hs : Stopped (Tm.app q p)) (hd₀ : tmOK d₀) :
    classify d₀ hs hd₀ = .app (appParts d₀) := rfl

theorem classify_letPath {p : Path s} {u : Tm (s,x)} {T : Ty s}
    (d₀ : GTy G Δ (.lett (.path p) u) T) (hs : Stopped (Tm.lett (.path p) u))
    (hd₀ : tmOK d₀) :
    classify d₀ hs hd₀
      = .letPath (letParts d₀ hd₀).init (letParts d₀ hd₀).cont (letParts d₀ hd₀).wraps := rfl

theorem form_lam {S : Ty s} {b : Tm (s,x)} {T : Ty s} :
    (vv : ValView G Δ (.lam S b) T) → (h : tmOK vv.typing) →
      vv.form h = .fn vv.lam.body vv.lam.wraps
  | .fn _ _, _ => rfl

theorem letForm_lam {S : Ty s} {b : Tm (s,x)} {T₁ : Ty s} :
    (vv : ValView G Δ (.lam S b) T₁) → (h : tmOK vv.typing) → {u : Tm (s,x)} → {V T : Ty s} →
    (du : GTy (G.cons T₁) Δ.lift u V.weaken) → (w : Wraps G Δ V T) →
      vv.letForm h du w = .letFn vv.lam.body vv.lam.wraps du w
  | .fn _ _, _, _, _, _, _, _ => rfl

theorem classify_fn {S : Ty s} {b : Tm (s,x)} {T : Ty s} (d₀ : GTy G Δ (.val (.lam S b)) T)
    (hs : Stopped (Tm.val (.lam S b))) (hd₀ : tmOK d₀) :
    classify d₀ hs hd₀ = .fn (lamParts d₀).body (lamParts d₀).wraps :=
  form_lam (valView d₀) _

theorem classify_letFn {S : Ty s} {b : Tm (s,x)} {u : Tm (s,x)} {T : Ty s}
    (d₀ : GTy G Δ (.lett (.val (.lam S b)) u) T) (hs : Stopped (Tm.lett (.val (.lam S b)) u))
    (hd₀ : tmOK d₀) :
    classify d₀ hs hd₀
      = .letFn (lamParts (letParts d₀ hd₀).init).body (lamParts (letParts d₀ hd₀).init).wraps
          (letParts d₀ hd₀).cont (letParts d₀ hd₀).wraps :=
  letForm_lam (valView (letParts d₀ hd₀).init) _ (letParts d₀ hd₀).cont (letParts d₀ hd₀).wraps

/-! ## The form of the computed base, at the data of a witness -/

variable {t : Tm s} {U : Ty s}

/-- The computed base at a named term is stopped. -/
theorem base_stopped (d : GTy G Δ t U) {b : Tm s} (hb : (split d).base = b) : Stopped b := by
  subst hb
  exact split_base_stopped d

/-- The computed base typing at a named term is certified. -/
theorem base_tm (d : GTy G Δ t U) (hd : tmOK d) {b : Tm s} (hb : (split d).base = b) :
    tmOK ((split d).baseAt hb) :=
  (baseAt_tm (split d) hb).mpr ((split_tm_iff d).mp hd).1

/-- **The form of the computed base is the classification of the base at the named term.** -/
theorem splitForm_at (d : GTy G Δ t U) (hd : tmOK d) {b : Tm s} (hb : (split d).base = b) :
    HEq (splitForm d hd) (classify ((split d).baseAt hb) (base_stopped d hb) (base_tm d hd hb)) :=
  classify_cast hb (split d).typing (split_base_stopped d) ((split_tm_iff d).mp hd).1
    (base_stopped d hb) (base_tm d hd hb)

/-- At a path. -/
theorem splitForm_path (d : GTy G Δ t U) (hd : tmOK d) {p : Path s}
    (hb : (split d).base = .path p) :
    HEq (splitForm d hd)
      (BaseForm.path ((split d).baseAt hb) ((tmOK_path _).mp (base_tm d hd hb))) :=
  splitForm_at d hd hb

/-- At a function value. -/
theorem splitForm_fn (d : GTy G Δ t U) (hd : tmOK d) {S : Ty s} {b : Tm (s,x)}
    (hb : (split d).base = .val (.lam S b)) :
    HEq (splitForm d hd)
      (BaseForm.fn (lamParts ((split d).baseAt hb)).body (lamParts ((split d).baseAt hb)).wraps) :=
  (splitForm_at d hd hb).trans
    (heq_of_eq (classify_fn ((split d).baseAt hb) (base_stopped d hb) (base_tm d hd hb)))

/-- **At an application: the accepted parts of the computed base.** -/
theorem splitForm_app (d : GTy G Δ t U) (hd : tmOK d) {q p : Path s}
    (hb : (split d).base = .app q p) :
    HEq (splitForm d hd) (BaseForm.app (appParts ((split d).baseAt hb))) :=
  splitForm_at d hd hb

/-- **At a `let` of a path: the parts that `splitLet` extracts.** -/
theorem splitForm_letPath (d : GTy G Δ t U) (hd : tmOK d) {p : Path s} {u₀ : Tm (s,x)}
    (hb : (split d).base = .lett (.path p) u₀) :
    HEq (splitForm d hd)
      (BaseForm.letPath (splitLet d hd hb).init (splitLet d hd hb).cont
        (splitLet d hd hb).wraps) :=
  splitForm_at d hd hb

/-- **At a `let` of a function value: the parts that `splitLet` and `lamParts` extract.** -/
theorem splitForm_letFn (d : GTy G Δ t U) (hd : tmOK d) {S : Ty s} {b : Tm (s,x)}
    {u₀ : Tm (s,x)} (hb : (split d).base = .lett (.val (.lam S b)) u₀) :
    HEq (splitForm d hd)
      (BaseForm.letFn (lamParts (splitLet d hd hb).init).body
        (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
        (splitLet d hd hb).wraps) :=
  (splitForm_at d hd hb).trans
    (heq_of_eq (classify_letFn ((split d).baseAt hb) (base_stopped d hb) (base_tm d hd hb)))

end

end ConditionalStep

import StoppedBase.Extract

/-!
# The forms of a certified stopped base (GDOT-57, new)

For a derivation `d₀ : b : T` with `tmOK d₀` at a stopped term `b`, `classify d₀ hs hd` is one
of five forms, each with the actual data of `d₀` (`BaseForm G Δ b T`):

```text
path d h            d : p : T,  h : dclTy d
fn db w             w.app (ty_all_intro db)                              a function value
app P               P.typing,  P the accepted parts of a call           any function typing P.fn
letPath dp du w     w.app (ty_let dp du)                                 a let of a path
letFn db wv du w    w.app (ty_let (wv.app (ty_all_intro db)) du)         a let of a function value
```

* `letFn` keeps **both** lists of comparisons: `w` around the `let`, and `wv` around the
  introduction rule of the initializer.
* `BaseForm.typing`: the derivation that a form makes.  **Reconstruction**
  (`classify_typing`): `(classify d₀ hs hd).typing = d₀`.
* `BaseForm.cert`, `form_tm`: the exact certificate of each form, in its premises.  The
  comparisons are data and carry no condition, except at a path, where the certificate is
  `dclTy` of the whole derivation.
* The classification is by the term and by the three structural extractions: `appParts`
  (accepted), `letParts` and `valView` (`StoppedBase/Extract.lean`).  It does not enter a
  function body or a continuation.
* A literal value and a `let` of a literal value are not forms: they have no certificate
  (`val_lit_not_tm`, `let_lit_not_tm`).  This is used with the hypothesis `tmOK d₀` only; no
  uncertified derivation is classified.

**At the computed base of a certified derivation** (`splitForm d hd`): the form of
`(split d).typing`, with the stopped term from `split_base_stopped` and the certificate from
`split_tm_iff`.  `splitForm_typing`: it reconstructs the computed base.

**The application case is not partitioned.**  It keeps the general function typing `P.fn` at
the domain and codomain of the application rule.  The two accepted conditions on it are
`declCall P.base` (GDOT-48: the declaration of the function variable is that function type;
the function typing need not be the variable rule) and `cmpCall P.base` (GDOT-49: one
comparison of function types above a typing at the declared type).  Neither is settled here,
and they are not disjoint: `ov_both` is a call that meets both.
-/

namespace StoppedBase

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

/-- **The form of a certified stopped base**, with its actual data. -/
inductive BaseForm {s : Sig} (G : Ctx s) (Δ : SCl s) : Tm s → Ty s → Type where
  | path {p : Path s} {T : Ty s} (d : GTy G Δ (.path p) T) : dclTy d → BaseForm G Δ (.path p) T
  | fn {S : Ty s} {b : Tm (s,x)} {B : Ty (s,x)} {T : Ty s} :
      GTy (G.cons S) Δ.lift b B → Wraps G Δ (.all S B) T → BaseForm G Δ (.val (.lam S b)) T
  | app {q p : Path s} {T : Ty s} : AppParts G Δ q p T → BaseForm G Δ (.app q p) T
  | letPath {p : Path s} {u : Tm (s,x)} {T₀ V T : Ty s} :
      GTy G Δ (.path p) T₀ → GTy (G.cons T₀) Δ.lift u V.weaken → Wraps G Δ V T →
      BaseForm G Δ (.lett (.path p) u) T
  | letFn {S : Ty s} {b : Tm (s,x)} {B : Ty (s,x)} {u : Tm (s,x)} {T₁ V T : Ty s} :
      GTy (G.cons S) Δ.lift b B → Wraps G Δ (.all S B) T₁ →
      GTy (G.cons T₁) Δ.lift u V.weaken → Wraps G Δ V T →
      BaseForm G Δ (.lett (.val (.lam S b)) u) T

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- **The derivation that a form makes.** -/
def BaseForm.typing : {b : Tm s} → {T : Ty s} → BaseForm G Δ b T → GTy G Δ b T
  | _, _, .path d _ => d
  | _, _, .fn db w => w.app (.ty_all_intro db)
  | _, _, .app P => P.typing
  | _, _, .letPath dp du w => w.app (.ty_let dp du)
  | _, _, .letFn db wv du w => w.app (.ty_let (wv.app (.ty_all_intro db)) du)

/-- **The certificate of a form, in its premises.** -/
def BaseForm.cert : {b : Tm s} → {T : Ty s} → BaseForm G Δ b T → Prop
  | _, _, .path _ _ => True
  | _, _, .fn db _ => tmOK db
  | _, _, .app P => dclTy P.fn ∧ imgOK P.dom P.arg
  | _, _, .letPath dp du _ => dclTy dp ∧ tmOK du
  | _, _, .letFn db _ du _ => tmOK db ∧ tmOK du

/-- **The exact certificate of the derivation of a form.** -/
theorem form_tm : {b : Tm s} → {T : Ty s} → (f : BaseForm G Δ b T) → (tmOK f.typing ↔ f.cert)
  | _, _, .path d h => ⟨fun _ => trivial, fun _ => (tmOK_path d).mpr h⟩
  | _, _, .fn db w => tmOK_wraps_val w (.ty_all_intro db)
  | _, _, .app P => tmOK_wraps_app P.wraps P.base
  | _, _, .letPath dp du w => let_path_input dp du w
  | _, _, .letFn db wv du w =>
      (let_init_input (wv.app (.ty_all_intro db)) du w).trans
        ⟨fun h => ⟨(tmOK_wraps_val wv (.ty_all_intro db)).mp h.1, h.2⟩,
          fun h => ⟨(tmOK_wraps_val wv (.ty_all_intro db)).mpr h.1, h.2⟩⟩

/-! ## The classification -/

/-- The form of a certified view of a value. -/
def ValView.form : {v : Val s} → {T : Ty s} → (vv : ValView G Δ v T) → tmOK vv.typing →
    BaseForm G Δ (.val v) T
  | _, _, .fn db w, _ => .fn db w
  | _, _, .lit h w, ht => False.elim (lit_not_tm h w ht)

theorem val_form_typing : {v : Val s} → {T : Ty s} → (vv : ValView G Δ v T) →
    (h : tmOK vv.typing) → (vv.form h).typing = vv.typing
  | _, _, .fn _ _, _ => rfl
  | _, _, .lit h w, ht => False.elim (lit_not_tm h w ht)

/-- The form of a `let` whose initializer has a certified view of a value. -/
def ValView.letForm : {v : Val s} → {T₁ : Ty s} → (vv : ValView G Δ v T₁) → tmOK vv.typing →
    {u : Tm (s,x)} → {V T : Ty s} → GTy (G.cons T₁) Δ.lift u V.weaken → Wraps G Δ V T →
    BaseForm G Δ (.lett (.val v) u) T
  | _, _, .fn db wv, _, _, _, _, du, w => .letFn db wv du w
  | _, _, .lit h wv, ht, _, _, _, _, _ => False.elim (lit_not_tm h wv ht)

theorem val_letForm_typing : {v : Val s} → {T₁ : Ty s} → (vv : ValView G Δ v T₁) →
    (h : tmOK vv.typing) → {u : Tm (s,x)} → {V T : Ty s} →
    (du : GTy (G.cons T₁) Δ.lift u V.weaken) → (w : Wraps G Δ V T) →
      (vv.letForm h du w).typing = w.app (.ty_let vv.typing du)
  | _, _, .fn _ _, _, _, _, _, _, _ => rfl
  | _, _, .lit h wv, ht, _, _, _, _, _ => False.elim (lit_not_tm h wv ht)

/-- The form of the parts of a `let` at a stopped term, with a certified initializer. -/
def LetParts.form : {t₀ : Tm s} → {u : Tm (s,x)} → {T : Ty s} → (P : LetParts G Δ t₀ u T) →
    ¬ Follow t₀ → tmOK P.init → BaseForm G Δ (.lett t₀ u) T
  | .path _, _, _, P, _, _ => .letPath P.init P.cont P.wraps
  | .val _, _, _, P, _, hi =>
      (valView P.init).letForm ((congrArg tmOK (valView_typing P.init)).mpr hi) P.cont P.wraps
  | .app _ _, _, _, _, hs, _ => False.elim (hs trivial)
  | .lett _ _, _, _, _, hs, _ => False.elim (hs trivial)

theorem let_form_typing : {t₀ : Tm s} → {u : Tm (s,x)} → {T : Ty s} →
    (P : LetParts G Δ t₀ u T) → (hs : ¬ Follow t₀) → (hi : tmOK P.init) →
      (P.form hs hi).typing = P.typing
  | .path _, _, _, _, _, _ => rfl
  | .val _, _, _, P, _, _ =>
      (val_letForm_typing (valView P.init) _ P.cont P.wraps).trans
        (congrArg (fun z => P.wraps.app (GTy.ty_let z P.cont)) (valView_typing P.init))
  | .app _ _, _, _, _, hs, _ => False.elim (hs trivial)
  | .lett _ _, _, _, _, hs, _ => False.elim (hs trivial)

/-- **The form of a certified derivation at a stopped term.** -/
def classify : {b : Tm s} → {T : Ty s} → (d₀ : GTy G Δ b T) → Stopped b → tmOK d₀ →
    BaseForm G Δ b T
  | .path _, _, d₀, _, hd => .path d₀ ((tmOK_path d₀).mp hd)
  | .val _, _, d₀, _, hd => (valView d₀).form ((congrArg tmOK (valView_typing d₀)).mpr hd)
  | .app _ _, _, d₀, _, _ => .app (appParts d₀)
  | .lett _ _, _, d₀, hs, hd => (letParts d₀ hd).form hs (letParts_tm d₀ hd).1

/-- **Reconstruction**: the form gives back the derivation. -/
theorem classify_typing : {b : Tm s} → {T : Ty s} → (d₀ : GTy G Δ b T) → (hs : Stopped b) →
    (hd : tmOK d₀) → (classify d₀ hs hd).typing = d₀
  | .path _, _, _, _, _ => rfl
  | .val _, _, d₀, _, _ => (val_form_typing (valView d₀) _).trans (valView_typing d₀)
  | .app _ _, _, d₀, _, _ => appParts_typing d₀
  | .lett _ _, _, d₀, hs, hd =>
      (let_form_typing (letParts d₀ hd) hs _).trans (letParts_typing d₀ hd)

/-- The premises of the form are certified. -/
theorem classify_cert {b : Tm s} {T : Ty s} (d₀ : GTy G Δ b T) (hs : Stopped b)
    (hd : tmOK d₀) : (classify d₀ hs hd).cert :=
  (form_tm (classify d₀ hs hd)).mp ((congrArg tmOK (classify_typing d₀ hs hd)).mpr hd)

/-! ## At the computed base of a certified derivation -/

/-- **The form of the computed base of a certified derivation.** -/
def splitForm {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d) :
    BaseForm G Δ (split d).base (split d).T :=
  classify (split d).typing (split_base_stopped d) ((split_tm_iff d).mp hd).1

/-- **It reconstructs the computed base.** -/
theorem splitForm_typing {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d) :
    (splitForm d hd).typing = (split d).typing :=
  classify_typing (split d).typing (split_base_stopped d) ((split_tm_iff d).mp hd).1

/-- Its premises are certified. -/
theorem splitForm_cert {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d) :
    (splitForm d hd).cert :=
  classify_cert (split d).typing (split_base_stopped d) ((split_tm_iff d).mp hd).1

end

/-! ## The two conditions on a call are not disjoint -/

/-- `i f`, the function typing the variable rule at the declared type under one comparison of
function types, both by reflexivity. -/
def ovCall : GTy GI ΔI (.app iI fI) TopFun :=
  .ty_all_elim (S := TopFun) (T := TopFun)
    (.ty_sub (.ty_var i_declared) (.subtyp_all .subtyp_refl .subtyp_refl)) iArg

/-- **One call meets both accepted conditions**: the declaration of the function variable is
the function type of the application rule, and the function typing is one comparison of
function types above a typing at the declared type. -/
theorem ov_both : declCall ovCall ∧ cmpCall ovCall := ⟨i_declared, i_declared⟩

/-- Its function typing is not the variable rule. -/
theorem ov_fn :
    (appParts ovCall).fn
      = .ty_sub (.ty_var i_declared) (.subtyp_all .subtyp_refl .subtyp_refl) := rfl

end StoppedBase

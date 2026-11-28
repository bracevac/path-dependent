import ClassSubst.Boundary

/-!
# A recursive certificate for term typings (GDOT-45, new)

`tmOK d` is a predicate on a derivation `d : GTy G Δ e U` of the accepted outer judgment
(`OpenedAlloc/Rules.lean`, unchanged).  It is a certificate for a stated subset of the
derivations of that judgment.  It is not a typing rule and adds no syntax.

```text
derivation                                   certificate

a typing of a path                           dclTy of that derivation               (tmOK_path)
ty_all_elim d₁ d₂,  d₁ : p : ∀(z : S) T      dclTy d₁   and   imgOK S d₂            (tmOK_app)
ty_all_intro d                               tmOK d,  the body                      (tmOK_lam)
ty_let d₁ d₂                                 tmOK d₁   and   tmOK d₂                (tmOK_let)
ty_sub d c,  the term a path                 dclTy d   and   dclSub c               (tmOK_sub_path)
ty_sub d c,  the term not a path             tmOK d;  c is not read                 (tmOK_sub)
ty_new_intro,  ty_let_tree                   False                        (tmOK_new, tmOK_let_tree)
```

* **A path**: exactly the class `dclTy` of GDOT-43, every case of it: the variable rule, the
  claim rule, field selection and introduction, unfolding and folding, the alias rules with
  their restriction, intersection, and subsumption with the comparison in `dclSub`.  Precision
  is not asked.
* **An application**: the spine class of the typing of the function path, as in `dclApp`, **and
  the row of the domain `S` for the typing of the argument** (`imgOK`, GDOT-44).  `S` is the
  domain in that `ty_all_elim` derivation: the type `∀(z : S) T` that its first premise has.  No
  other typing of the function or of the argument is consulted.
* **A function and an ordinary `let`**: their premises are checked recursively.  The body of a
  function is certified in the context with its parameter, and the body of a `let` in the
  context with its variable.
* **Subsumption at a term that is not a path**: the premise; the comparison is unrestricted,
  as in `dclApp`.
* **Excluded**: the introduction of a literal and the allocation rule with a tree, wherever
  they occur.  A derivation that contains one is not certified.  A certified derivation may use
  paths to objects that are already allocated, and their claims.

So the class has paths, applications, functions and ordinary `let`s, among them the `let` of a
function value.  It does not have every term, and the certificate assumes nothing about a
substituted derivation or a reduct.

**From a certified application to the class of GDOT-43** (`tmOK_dclApp`, `tmOK_app_dclApp`): a
certified typing of an application is in `dclApp`, including under outer subsumption.  The
converse fails: `dclApp` does not read the argument (`TermClass/Boundary.lean`).

**Derivations at equal indices**: `tmOK_gretype`, `tmOK_gtm_cast`, `tmOK_heq`.
-/

namespace TermClass

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl)
open SealSource
open SelfAlloc (IsPath)
open SrcSubst (ClSub)
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore
open PreciseSel
open DeclSub
open ClassSubst

/-- **The recursive certificate of a term typing.** -/
def tmOK : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} → GTy G Δ e U → Prop
  | _, _, _, _, _, .ty_var _ => True
  | _, _, _, _, _, .ty_all_intro d => tmOK d
  | _, _, _, _, _, .ty_all_elim (S := S) d₁ d₂ => dclTy d₁ ∧ imgOK S d₂
  | _, _, _, _, _, .ty_new_intro _ => False
  | _, _, _, _, _, .ty_new_elim d => dclTy d
  | _, _, _, _, _, .ty_rcd_intro d => dclTy d
  | _, _, _, _, _, .ty_let d₁ d₂ => tmOK d₁ ∧ tmOK d₂
  | _, _, _, _, U, .ty_sngl d₁ d₂ => dclTy d₁ ∧ dclTy d₂ ∧ noMuSel U
  | _, _, _, _, _, .ty_path_elim d₁ _ => dclTy d₁
  | _, _, _, _, _, .ty_rec_intro d => dclTy d
  | _, _, _, _, _, .ty_rec_elim d => dclTy d
  | _, _, _, _, _, .ty_and_intro d₁ d₂ => dclTy d₁ ∧ dclTy d₂
  | _, _, _, .path _, _, .ty_sub d c => dclTy d ∧ dclSub c
  | _, _, _, .val _, _, .ty_sub d _ => tmOK d
  | _, _, _, .app _ _, _, .ty_sub d _ => tmOK d
  | _, _, _, .lett _ _, _, .ty_sub d _ => tmOK d
  | _, _, _, _, _, .ty_claim _ => True
  | _, _, _, _, _, .ty_let_tree _ _ _ _ => False

/-! ## The interfaces -/

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- **A typing of a path is certified exactly when it is in `dclTy`.** -/
theorem tmOK_path {p : Path s} {U : Ty s} (d : GTy G Δ (.path p) U) : tmOK d ↔ dclTy d := by
  cases d <;> exact Iff.rfl

/-- **An application**: the spine class of the function typing, and the row of the domain for
the argument typing. -/
theorem tmOK_app {p q : Path s} {S : Ty s} {T : Ty (s,x)} (d₁ : GTy G Δ (.path p) (.all S T))
    (d₂ : GTy G Δ (.path q) S) : tmOK (.ty_all_elim d₁ d₂) ↔ dclTy d₁ ∧ imgOK S d₂ :=
  Iff.rfl

/-- **A function**: its body. -/
theorem tmOK_lam {S : Ty s} {t : Tm (s,x)} {U : Ty (s,x)} (d : GTy (G.cons S) Δ.lift t U) :
    tmOK (.ty_all_intro d) ↔ tmOK d :=
  Iff.rfl

/-- **An ordinary `let`**: its initializer and its body. -/
theorem tmOK_let {t : Tm s} {T U : Ty s} {u : Tm (s,x)} (d₁ : GTy G Δ t T)
    (d₂ : GTy (G.cons T) Δ.lift u U.weaken) : tmOK (.ty_let d₁ d₂) ↔ tmOK d₁ ∧ tmOK d₂ :=
  Iff.rfl

/-- **Subsumption at a path**: the path clause, with the comparison in the class. -/
theorem tmOK_sub_path {p : Path s} {T U : Ty s} (d : GTy G Δ (.path p) T) (c : GSub G Δ T U) :
    tmOK (.ty_sub d c) ↔ dclTy d ∧ dclSub c :=
  Iff.rfl

/-- **Subsumption at a term that is not a path**: the premise.  The comparison is not read. -/
theorem tmOK_sub {e : Tm s} {T U : Ty s} (d : GTy G Δ e T) (c : GSub G Δ T U)
    (he : ¬ IsPath e) : tmOK (.ty_sub d c) ↔ tmOK d := by
  cases e with
  | path _ => exact (he trivial).elim
  | _ => exact Iff.rfl

/-- **The introduction of a literal is excluded.** -/
theorem tmOK_new {T : Ty (s,x)} {ds : Defs (s,x)}
    (d : GDefs (G.consSelf T) Δ.lift (.var .here) ds T) : ¬ tmOK (.ty_new_intro d) :=
  fun h => h

/-- **The allocation rule with a tree is excluded.** -/
theorem tmOK_let_tree {T : Ty (s,x)} {ds : Defs (s,x)} {u : Tm (s,x)} {U : Ty s} (M : STree s)
    (dd : GDefs (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T)
    (dt : TreeTy s.length G Δ T ds M)
    (du : GTy (G.cons (.mu T)) (Δ.cons (claims M.flat)) u U.weaken) :
    ¬ tmOK (.ty_let_tree M dd dt du) :=
  fun h => h

end

/-! ## A certified application is in the class of GDOT-43 -/

/-- **A certified typing of an application is in `dclApp`**, including under outer
subsumption. -/
theorem tmOK_dclApp : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    (d : GTy G Δ e U) → (p q : Path s) → e = .app p q → tmOK d → dclApp d
  | _, _, _, _, _, .ty_var _, _, _, he, _ => nomatch he
  | _, _, _, _, _, .ty_all_intro _, _, _, he, _ => nomatch he
  | _, _, _, _, _, .ty_all_elim _ _, _, _, _, h => h.1
  | _, _, _, _, _, .ty_new_intro _, _, _, he, _ => nomatch he
  | _, _, _, _, _, .ty_new_elim _, _, _, he, _ => nomatch he
  | _, _, _, _, _, .ty_rcd_intro _, _, _, he, _ => nomatch he
  | _, _, _, _, _, .ty_let _ _, _, _, he, _ => nomatch he
  | _, _, _, _, _, .ty_sngl _ _, _, _, he, _ => nomatch he
  | _, _, _, _, _, .ty_path_elim _ _, _, _, he, _ => nomatch he
  | _, _, _, _, _, .ty_rec_intro _, _, _, he, _ => nomatch he
  | _, _, _, _, _, .ty_rec_elim _, _, _, he, _ => nomatch he
  | _, _, _, _, _, .ty_and_intro _ _, _, _, he, _ => nomatch he
  | _, _, _, .path _, _, .ty_sub _ _, _, _, he, _ => nomatch he
  | _, _, _, .val _, _, .ty_sub _ _, _, _, he, _ => nomatch he
  | _, _, _, .app _ _, _, .ty_sub d _, p, q, he, h => tmOK_dclApp d p q he h
  | _, _, _, .lett _ _, _, .ty_sub _ _, _, _, he, _ => nomatch he
  | _, _, _, _, _, .ty_claim _, _, _, he, _ => nomatch he
  | _, _, _, _, _, .ty_let_tree _ _ _ _, _, _, he, _ => nomatch he

/-- **The form for an application.** -/
theorem tmOK_app_dclApp {s : Sig} {G : Ctx s} {Δ : SCl s} {p q : Path s} {U : Ty s}
    (d : GTy G Δ (.app p q) U) (h : tmOK d) : dclApp d :=
  tmOK_dclApp d p q rfl h

/-! ## Derivations at equal indices -/

section
variable {s : Sig} {G G' : Ctx s} {Δ Δ' : SCl s}

theorem tmOK_gretype {u : Tm s} {T U : Ty s} (e : T = U) (d : GTy G Δ u T) :
    tmOK (gretype e d) ↔ tmOK d := by
  subst e
  exact Iff.rfl

theorem tmOK_gtm_cast {u u' : Tm s} {T T' : Ty s} (e₁ : u = u') (e₂ : T = T')
    (d : GTy G Δ u T) : tmOK (gtm_cast e₁ e₂ d) ↔ tmOK d := by
  subst e₁
  subst e₂
  exact Iff.rfl

theorem tmOK_heq {u u' : Tm s} {T T' : Ty s} {d : GTy G Δ u T} {d' : GTy G' Δ' u' T'}
    (hG : G = G') (hΔ : Δ = Δ') (hu : u = u') (hT : T = T') (h : HEq d d') :
    tmOK d ↔ tmOK d' := by
  subst hG
  subst hΔ
  subst hu
  subst hT
  cases h
  exact Iff.rfl

end

end TermClass

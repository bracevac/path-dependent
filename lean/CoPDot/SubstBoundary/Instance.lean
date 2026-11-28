import TermSubst.Candidate

/-!
# The reverse instance: syntax, source derivation, replacement (GDOT-32, new)

The literal of `TermSubst/Checks.lean` (`cand_lit`) with **the type and the parameter annotation
of the method `f` reversed**.  Everything else is kept: the member `C = w.C`, the method `a`, the
bodies, the annotations.

```text
W_q(z,w) = {C : w.C..w.C} ∧ {f : ∀(u : z.g.C) w.C} ∧ {a : ∀(u : ⊤) q.B}

e_rev(q) = ν(z : {g : μ(w. W_q(z,w))}) {
             g = ν(w : W_q(z,w)) { C = w.C;  f = λ(u : z.g.C). u;  a = λ(u : ⊤). u } }
```

* `WrAt q`, `dnr`: the body and the definitions of the stored literal, under the enclosing self
  `z` and its own self `w`; `q` is a path given under the parameter of `a`.  `TrrAt q`, `drrAt q`:
  the body and the definitions of the enclosing literal.
* `dnO`, `WoAt`: the definitions and the type **opened at `z.g`**, written out.
  `rev_opened_defs_eq`, `rev_opened_ty_eq`: the opening equations.  Opened, the method `f` is
  `λ(u : z.g.C). u` at `∀(u : z.g.C) z.g.C`: the identity at `z.g.C`.
  `rev_open_same_defs`, `rev_open_same_ty`: the opened definitions and the opened type are the
  ones of the accepted candidate `cand_lit`.  **The sequent of the opened premise is not the one
  of `cand_lit`**: its context declares the enclosing self at the reversed type.  The derivation
  is written again; it has the same steps, and it does not read that declaration.
* `rev_opened`: **the pDOT derivation of the opened definitions**, under `x : {B : ⊤..⊤}`: `a`
  reads `x` by the pDOT variable rule.  `rev_lit`: **the literal at its precise recursive type,
  by the opened rule**, in every context `G, x : {B : ⊤..⊤}` and every claim environment.
  `rev_lit_opened`: the derivation uses the opened rule.
* `Tr`, `dsr`, `Wr`: the instance at `q := o`, in the context `o : ⊤`.  `rev_substPath`: **the
  term and the type of `rev_lit` after `substPath` at `o` are `ν(z : Tr) dsr` and `μ(z. Tr)`.**
* `rev_replacement`: the replacement `o : {B : ⊤..⊤}` has a derivation in the extended judgment,
  by the claim `o.B : ⊤..⊤`, and none in pDOT (`claim_only_path`, accepted).

Nothing here is about the target sequent.  That is `SubstBoundary/Negative.lean`.
-/

namespace SubstBoundary

open Paths.FCdot (Sig BVar Kind Label Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub)
open SealSource
open RuleAudit (lf)
open SrcWeaken (la)
open SelfAlloc (lg lB Δc)
open TermSubst (lC TB x4 o4 zg TcAt dcn tmOpened claim_only_path)
open TermSubst.Candidate (Go)

variable {s : Sig}

/-! ## The syntax -/

/-- The body of the stored literal, under the enclosing self `z` and its own self `w`, for a path
`q` given under a parameter: `{C : w.C..w.C} ∧ {f : ∀(u : z.g.C) w.C} ∧ {a : ∀(u : ⊤) q.B}`. -/
abbrev WrAt {u : Sig} (q : Path (((u,x),x),x)) : Ty ((u,x),x) :=
  .and
    (.and (.rcd (.typ lC (.sel (.var .here) lC) (.sel (.var .here) lC)))
      (.rcd (.trm lf (.all (.sel ((Path.var (.there .here)).sel lg) lC)
        (.sel (.var (.there .here)) lC)))))
    (.rcd (.trm la (.all .top (.sel q lB))))

/-- `{ C = w.C; f = λ(u : z.g.C). u; a = λ(u : ⊤). u }`. -/
abbrev dnr {u : Sig} : Defs ((u,x),x) :=
  .cons
    (.cons (.cons .nil (.typ lC (.sel (.var .here) lC)))
      (.trm lf (.defv (.lam (.sel ((Path.var (.there .here)).sel lg) lC)
        (.path (.var .here))))))
    (.trm la (.defv (.lam .top (.path (.var .here)))))

/-- `{g : μ(w. W_q)}`, the body of the enclosing literal. -/
abbrev TrrAt {u : Sig} (q : Path (((u,x),x),x)) : Ty (u,x) := .rcd (.trm lg (.mu (WrAt q)))

/-- `{ g = ν(w : W_q) { C = w.C; f = λ(u : z.g.C). u; a = λ(u : ⊤). u } }`. -/
abbrev drrAt {u : Sig} (q : Path (((u,x),x),x)) : Defs (u,x) :=
  .cons .nil (.trm lg (.defv (.new (WrAt q) dnr)))

/-! ## Opened at `z.g` -/

/-- The definitions opened at `z.g`: `{ C = z.g.C; f = λ(u : z.g.C). u; a = λ(u : ⊤). u }`. -/
abbrev dnO {u : Sig} : Defs (u,x) :=
  .cons
    (.cons (.cons .nil (.typ lC (.sel zg lC)))
      (.trm lf (.defv (.lam (.sel zg lC) (.path (.var .here))))))
    (.trm la (.defv (.lam .top (.path (.var .here)))))

/-- The type opened at `z.g`, for a path `q'` given under the parameter:
`{C : z.g.C..z.g.C} ∧ {f : ∀(u : z.g.C) z.g.C} ∧ {a : ∀(u : ⊤) q'.B}`. -/
abbrev WoAt {u : Sig} (q' : Path ((u,x),x)) : Ty (u,x) :=
  .and
    (.and (.rcd (.typ lC (.sel zg lC) (.sel zg lC)))
      (.rcd (.trm lf (.all (.sel zg lC) (.sel ((Path.var (.there .here)).sel lg) lC)))))
    (.rcd (.trm la (.all .top (.sel q' lB))))

/-- **The opening equation for the definitions.** -/
theorem rev_opened_defs_eq {u : Sig} : (dnr (u := u)).substPath zg = dnO := rfl

/-- **The opening equation for the type**, at the removed variable `x` and at `o`: both are the
variable two binders above the parameter after the opening. -/
theorem rev_opened_ty_eq :
    (WrAt (x4 (t := s))).substPath zg = WoAt (.var (.there (.there .here))) ∧
      (WrAt (o4 (t := s))).substPath zg = WoAt (.var (.there (.there .here))) := ⟨rfl, rfl⟩

/-- The opened definitions are the opened definitions of the accepted candidate. -/
theorem rev_open_same_defs {u : Sig} :
    (dnr (u := u)).substPath zg = (dcn (u := u)).substPath zg := rfl

/-- The opened type is the opened type of the accepted candidate. -/
theorem rev_open_same_ty {u : Sig} (q : Path (((u,x),x),x)) :
    (WrAt q).substPath zg = (TcAt q).substPath zg := rfl

/-! ## The source derivation, by the opened rule -/

/-- **The pDOT derivation of the opened definitions**, under `x : {B : ⊤..⊤}`.  `f` is the
identity at `z.g.C`; `a` reads `x` by the pDOT variable rule. -/
def rev_opened (G : Ctx s) :
    DefsTy ((G.cons TB).consSelf (TrrAt x4)) zg
      ((dnr (u := (s,x))).substPath zg) ((WrAt (x4 (t := s))).substPath zg) :=
  .ty_defs_cons
    (.ty_defs_cons (.ty_defs_one .ty_def_typ)
      (.ty_def_all (.ty_all_intro (.ty_var rfl))) rfl)
    (.ty_def_all
      (.ty_all_intro
        (.ty_sub (.ty_var rfl)
          (.subtyp_trans .subtyp_top
            (.subtyp_sel2 (T := .top) (.ty_var (x := .there (.there .here)) rfl))))))
    rfl

/-- **The source derivation**: the literal at its precise recursive type, by the opened rule. -/
def rev_lit (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons TB) Δ (.val (.new (TrrAt x4) (drrAt x4))) (.mu (TrrAt x4)) :=
  .ty_new_intro (.ty_defs_one (.ty_def_new rfl (rev_opened G)))

/-- The source derivation uses the opened rule. -/
theorem rev_lit_opened (G : Ctx s) (Δ : SCl (s,x)) : tmOpened (rev_lit G Δ) = true := rfl

/-! ## The instance at `o` -/

/-- The body of the stored literal at `o`. -/
abbrev Wr : Ty (((([] : Sig),x),x),x) := WrAt (o4 (t := ([] : Sig)))

/-- The body of the enclosing literal at `o`. -/
abbrev Tr : Ty ((([] : Sig),x),x) := TrrAt (o4 (t := ([] : Sig)))

/-- The definitions of the enclosing literal at `o`. -/
abbrev dsr : Defs ((([] : Sig),x),x) := drrAt (o4 (t := ([] : Sig)))

/-- **The substitution equations**: the term and the type of the source derivation, with `o`
for the removed variable. -/
theorem rev_substPath :
    (Tm.val (.new (TrrAt (x4 (t := (([] : Sig),x)))) (drrAt x4))).substPath (.var .here)
        = .val (.new Tr dsr) ∧
      (Ty.mu (TrrAt (x4 (t := (([] : Sig),x))))).substPath (.var .here) = .mu Tr :=
  ⟨rfl, rfl⟩

/-- **The replacement**: `o : {B : ⊤..⊤}` in the extended judgment, by the claim; not in pDOT. -/
theorem rev_replacement :
    Nonempty (STy Go Δc (.path (.var .here)) TB) ∧
      ¬ Nonempty (HasTy Go (.path (.var .here)) TB) := claim_only_path

end SubstBoundary

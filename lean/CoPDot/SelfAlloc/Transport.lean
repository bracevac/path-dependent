import RuleAudit.Packaging

/-!
# From a precise self to an allocation variable (GDOT-27, new)

A theorem about the accepted source judgment.  No rule is added.

**The context change.**  For `G : Ctx s` and `T : Ty (s,x)`, the two contexts

```text
G.consSelf T          the newest variable is a self, declared at the body T
G.cons (.mu T)        the newest variable is declared at the recursive type μ(z. T)
```

have the same scope `(s,x)`; types and paths keep their indices.  The first lookup at the newest
variable gives `T`; the second gives `(μ(z. T))↑`, from which `T` is recovered by unfolding
(`RuleAudit.alloc_open`).  The older entries have the same lookup types.

**Context pairs.**  `Nar G₁ G₂` relates two contexts of one scope that differ in exactly one
entry in that way, at any depth:

* `base G T : Nar (G.consSelf T) (G.cons (.mu T))`;
* `cons n S : Nar (G₁.cons S) (G₂.cons S)`: the same variable binder on both sides;
* `consSelf n V : Nar (G₁.consSelf V) (G₂.consSelf V)`: the same self binder on both sides; `V`
  may mention its self and the older variables.

**The invariant.**  `look n y : Look G₁ G₂ y`: for every variable `y`, either the two contexts
give it the same type, or the second gives it a recursive type `μ(z. B)` whose body opened at `y`
is the type that the first gives it.  The second case is the changed entry, at its depth.  Its
proof under a binder is one fact about the binding operations (`open_there`): weakening a type
that was opened at a variable is opening the weakened body at the weakened variable.

* `look_sty`: so a variable has, in the second context, the type that the first context gives
  it, by ordinary path typing: the variable rule, or the variable rule and unfolding.
* `look_npath`: the same in avoiding mode, **for a variable that the mode may read**.  If the
  variable is avoided there is nothing to transport: no rule reads it in the first context
  either.

**The transport.**  For every pair `Nar G₁ G₂`, with **the same claim environment and the same
avoidance set on both sides**, both arbitrary:

* `tr_npath`, `tr_nsub`: avoiding-mode path typing and subtyping;
* `tr_ty`: ordinary typing **of a path**; `tr_sub`: ordinary subtyping.

By recursion on the derivation.  A variable is read through `look_sty` or `look_npath`.  A claim
is fetched from the unchanged environment.  The function rule extends the pair by `cons`, with
the lifted claims and, in avoiding mode, the lifted avoidance set; the rule for recursive types
extends it by `consSelf`, with the lifted claims and the avoidance set extended by the new self,
as the constructors require.  `tr_ty` is stated for a term with the hypothesis that it is a path
(`IsPath`), so that the recursion is over a derivation with a variable term; the rules for a
function, an application, a literal and a `let` conclude no path, and their cases are absurd.

**The four base statements** are the pair `base G T`: `self_to_alloc_sub`, `self_to_alloc_path`,
`self_to_alloc_nsub`, `self_to_alloc_npath`.  No assumption is made on the claims, on `T` or on
whether the changed variable is avoided.

**The literal rule.**  `pack_self`: a literal `ν(z : T) ds` has the type `μ(z. V)` from its
definitions at the precise body and **a comparison `T <: V` under its precise self**, in ordinary
mode.  It is `RuleAudit.pack_sub` after the transport.  The tree is the empty one.  The premise
about the definitions is kept: nothing here produces it.

**Scope.**  Path typing, ordinary subtyping and the two avoiding-mode judgments.  Not: typing of
other terms, definitions, justification mode, tree checking.  One direction: from the self to the
variable.
-/

namespace SelfAlloc

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RelBounds (open_lift)
open NestedRel (retype)
open RuleAudit (pack_sub)

/-! ## A binding fact -/

/-- **Weakening an opened type**: a body opened at a variable and then weakened is the weakened
body opened at the weakened variable. -/
theorem open_there {t : Sig} (B : Ty (t,x)) (z : BVar t .var) :
    (B.rename (Rename.succ (k := .var)).lift).substPath (.var (.there z))
      = (B.substPath (.var z)).weaken := by
  have h : (PathSubst.ofRename (Rename.succ (k := .var) (s := t)).lift).comp
      (PathSubst.one (Path.var (.there z)))
        = (PathSubst.one (Path.var z)).comp (PathSubst.ofRename (Rename.succ (k := .var))) := by
    apply PathSubst.funext'
    intro y
    cases y with
    | here => rfl
    | there y' => rfl
  rw [Ty.substPath, ← Ty.subst_ofRename, Ty.subst_subst, h, ← Ty.subst_subst,
    Ty.subst_ofRename]
  rfl

/-! ## Context pairs -/

/-- **Two contexts of one scope that differ in one entry**: a self at a body `T` on the left, a
variable at `μ(z. T)` on the right; under the same further binders. -/
inductive Nar : {t : Sig} → Ctx t → Ctx t → Type where
  | base {s : Sig} (G : Ctx s) (T : Ty (s,x)) : Nar (G.consSelf T) (G.cons (.mu T))
  | cons {t : Sig} {G₁ G₂ : Ctx t} (n : Nar G₁ G₂) (S : Ty t) : Nar (G₁.cons S) (G₂.cons S)
  | consSelf {t : Sig} {G₁ G₂ : Ctx t} (n : Nar G₁ G₂) (V : Ty (t,x)) :
      Nar (G₁.consSelf V) (G₂.consSelf V)

/-- What the two contexts of a pair give a variable. -/
inductive Look {t : Sig} (G₁ G₂ : Ctx t) (y : BVar t .var) : Type where
  /-- The same type. -/
  | same : G₁.lookup y = G₂.lookup y → Look G₁ G₂ y
  /-- The changed entry: a recursive type on the right, whose body opened at the variable is the
  type on the left. -/
  | opened (B : Ty (t,x)) : G₂.lookup y = .mu B → B.substPath (.var y) = G₁.lookup y →
      Look G₁ G₂ y

/-- A variable under one more binder, when the two lookups are the weakened older ones. -/
def Look.there {t : Sig} {G₁ G₂ : Ctx t} {z : BVar t .var} {G₁' G₂' : Ctx (t,x)}
    (h₁ : G₁'.lookup (.there z) = (G₁.lookup z).weaken)
    (h₂ : G₂'.lookup (.there z) = (G₂.lookup z).weaken) :
    Look G₁ G₂ z → Look G₁' G₂' (.there z)
  | .same e => .same (by rw [h₁, h₂, e])
  | .opened B hB hs =>
      .opened (B.rename (Rename.succ (k := .var)).lift)
        (by rw [h₂, hB]; rfl)
        (by rw [h₁, open_there, hs])

/-- **The invariant of a pair**, at every variable. -/
def look : {t : Sig} → {G₁ G₂ : Ctx t} → Nar G₁ G₂ → (y : BVar t .var) → Look G₁ G₂ y
  | _, _, _, .base _ T, .here =>
      .opened (T.rename (Rename.succ (k := .var)).lift) rfl (open_lift T)
  | _, _, _, .base _ _, .there _ => .same rfl
  | _, _, _, .cons _ _, .here => .same rfl
  | _, _, _, .cons n _, .there z => (look n z).there rfl rfl
  | _, _, _, .consSelf _ _, .here => .same rfl
  | _, _, _, .consSelf n _, .there z => (look n z).there rfl rfl

/-- A derivation in avoiding mode at an equal type. -/
def nretype {t : Sig} {G : Ctx t} {Δ : SCl t} {a : Av t} {p : Path t} {T U : Ty t} (e : T = U)
    (h : NPath G Δ a p T) : NPath G Δ a p U := e ▸ h

section
variable {t : Sig} {G₁ G₂ : Ctx t}

/-- **A variable in the second context, at its type in the first**: ordinary path typing. -/
def look_sty (n : Nar G₁ G₂) {Δ : SCl t} {y : BVar t .var} {L : Ty t} (h : G₁.lookup y = L) :
    STy G₂ Δ (.path (.var y)) L :=
  match look n y with
  | .same e => .ty_var (e.symm.trans h)
  | .opened _ hB hs => retype (hs.trans h) (.ty_rec_elim (.ty_var hB))

/-- **The same in avoiding mode**, for a variable that may be read. -/
def look_npath (n : Nar G₁ G₂) {Δ : SCl t} {a : Av t} {y : BVar t .var} {L : Ty t}
    (ha : a y = false) (h : G₁.lookup y = L) : NPath G₂ Δ a (.var y) L :=
  match look n y with
  | .same e => .var ha (e.symm.trans h)
  | .opened _ hB hs => nretype (hs.trans h) (.rec_elim (.var ha hB))

end

/-! ## The transport, in avoiding mode -/

mutual
/-- **Avoiding-mode path typing transports along a pair.** -/
def tr_npath : {t : Sig} → {G₁ : Ctx t} → {Δ : SCl t} → {a : Av t} → {p : Path t} → {U : Ty t} →
    NPath G₁ Δ a p U → {G₂ : Ctx t} → Nar G₁ G₂ → NPath G₂ Δ a p U
  | _, _, _, _, _, _, .var ha h, _, n => look_npath n ha h
  | _, _, _, _, _, _, .claim h, _, _ => .claim h
  | _, _, _, _, _, _, .new_elim d, _, n => .new_elim (tr_npath d n)
  | _, _, _, _, _, _, .rcd_intro d, _, n => .rcd_intro (tr_npath d n)
  | _, _, _, _, _, _, .sngl d₁ d₂, _, n => .sngl (tr_npath d₁ n) (tr_npath d₂ n)
  | _, _, _, _, _, _, .path_elim d₁ d₂, _, n => .path_elim (tr_npath d₁ n) (tr_npath d₂ n)
  | _, _, _, _, _, _, .rec_intro d, _, n => .rec_intro (tr_npath d n)
  | _, _, _, _, _, _, .rec_elim d, _, n => .rec_elim (tr_npath d n)
  | _, _, _, _, _, _, .and_intro d₁ d₂, _, n => .and_intro (tr_npath d₁ n) (tr_npath d₂ n)
  | _, _, _, _, _, _, .sub d₁ d₂, _, n => .sub (tr_npath d₁ n) (tr_nsub d₂ n)
/-- **Avoiding-mode subtyping transports along a pair.**  The function rule and the rule for
recursive types extend the pair. -/
def tr_nsub : {t : Sig} → {G₁ : Ctx t} → {Δ : SCl t} → {a : Av t} → {S U : Ty t} →
    NSub G₁ Δ a S U → {G₂ : Ctx t} → Nar G₁ G₂ → NSub G₂ Δ a S U
  | _, _, _, _, _, _, .top, _, _ => .top
  | _, _, _, _, _, _, .bot, _, _ => .bot
  | _, _, _, _, _, _, .refl, _, _ => .refl
  | _, _, _, _, _, _, .trans d₁ d₂, _, n => .trans (tr_nsub d₁ n) (tr_nsub d₂ n)
  | _, _, _, _, _, _, .and11, _, _ => .and11
  | _, _, _, _, _, _, .and12, _, _ => .and12
  | _, _, _, _, _, _, .and2 d₁ d₂, _, n => .and2 (tr_nsub d₁ n) (tr_nsub d₂ n)
  | _, _, _, _, _, _, .fld d, _, n => .fld (tr_nsub d n)
  | _, _, _, _, _, _, .typ d₁ d₂, _, n => .typ (tr_nsub d₁ n) (tr_nsub d₂ n)
  | _, _, _, _, _, _, .sngl_pq dp dq r, _, n => .sngl_pq (tr_npath dp n) (tr_npath dq n) r
  | _, _, _, _, _, _, .sngl_qp dp dq r, _, n => .sngl_qp (tr_npath dp n) (tr_npath dq n) r
  | _, _, _, _, _, _, .sel2 d, _, n => .sel2 (tr_npath d n)
  | _, _, _, _, _, _, .sel1 d, _, n => .sel1 (tr_npath d n)
  | _, _, _, _, _, _, .all d₁ d₂, _, n => .all (tr_nsub d₁ n) (tr_nsub d₂ (.cons n _))
  | _, _, _, _, _, _, .mu d, _, n => .mu (tr_nsub d (.consSelf n _))
end

/-! ## The transport, in ordinary mode -/

/-- A term that is a path. -/
def IsPath {s : Sig} : Tm s → Prop
  | .path _ => True
  | _ => False

mutual
/-- **Ordinary typing of a path transports along a pair.**  The rules that conclude no path
contradict the hypothesis. -/
def tr_ty : {t : Sig} → {G₁ : Ctx t} → {Δ : SCl t} → {e : Tm t} → {U : Ty t} →
    STy G₁ Δ e U → IsPath e → {G₂ : Ctx t} → Nar G₁ G₂ → STy G₂ Δ e U
  | _, _, _, _, _, .ty_var h, _, _, n => look_sty n h
  | _, _, _, _, _, .ty_all_intro _, hp, _, _ => False.elim hp
  | _, _, _, _, _, .ty_all_elim _ _, hp, _, _ => False.elim hp
  | _, _, _, _, _, .ty_new_intro _, hp, _, _ => False.elim hp
  | _, _, _, _, _, .ty_new_elim d, _, _, n => .ty_new_elim (tr_ty d trivial n)
  | _, _, _, _, _, .ty_rcd_intro d, _, _, n => .ty_rcd_intro (tr_ty d trivial n)
  | _, _, _, _, _, .ty_let _ _, hp, _, _ => False.elim hp
  | _, _, _, _, _, .ty_sngl d₁ d₂, _, _, n => .ty_sngl (tr_ty d₁ trivial n) (tr_ty d₂ trivial n)
  | _, _, _, _, _, .ty_path_elim d₁ d₂, _, _, n =>
      .ty_path_elim (tr_ty d₁ trivial n) (tr_ty d₂ trivial n)
  | _, _, _, _, _, .ty_rec_intro d, _, _, n => .ty_rec_intro (tr_ty d trivial n)
  | _, _, _, _, _, .ty_rec_elim d, _, _, n => .ty_rec_elim (tr_ty d trivial n)
  | _, _, _, _, _, .ty_and_intro d₁ d₂, _, _, n =>
      .ty_and_intro (tr_ty d₁ trivial n) (tr_ty d₂ trivial n)
  | _, _, _, _, _, .ty_sub d₁ d₂, hp, _, n => .ty_sub (tr_ty d₁ hp n) (tr_sub d₂ n)
  | _, _, _, _, _, .ty_claim h, _, _, _ => .ty_claim h
  | _, _, _, _, _, .ty_let_tree _ _ _ _, hp, _, _ => False.elim hp
  | _, _, _, _, _, .ty_new_pub _ _ _ _, hp, _, _ => False.elim hp
/-- **Ordinary subtyping transports along a pair.** -/
def tr_sub : {t : Sig} → {G₁ : Ctx t} → {Δ : SCl t} → {S U : Ty t} →
    SSub G₁ Δ S U → {G₂ : Ctx t} → Nar G₁ G₂ → SSub G₂ Δ S U
  | _, _, _, _, _, .subtyp_top, _, _ => .subtyp_top
  | _, _, _, _, _, .subtyp_bot, _, _ => .subtyp_bot
  | _, _, _, _, _, .subtyp_refl, _, _ => .subtyp_refl
  | _, _, _, _, _, .subtyp_trans d₁ d₂, _, n => .subtyp_trans (tr_sub d₁ n) (tr_sub d₂ n)
  | _, _, _, _, _, .subtyp_and11, _, _ => .subtyp_and11
  | _, _, _, _, _, .subtyp_and12, _, _ => .subtyp_and12
  | _, _, _, _, _, .subtyp_and2 d₁ d₂, _, n => .subtyp_and2 (tr_sub d₁ n) (tr_sub d₂ n)
  | _, _, _, _, _, .subtyp_fld d, _, n => .subtyp_fld (tr_sub d n)
  | _, _, _, _, _, .subtyp_typ d₁ d₂, _, n => .subtyp_typ (tr_sub d₁ n) (tr_sub d₂ n)
  | _, _, _, _, _, .subtyp_sngl_pq dp dq r, _, n =>
      .subtyp_sngl_pq (tr_ty dp trivial n) (tr_ty dq trivial n) r
  | _, _, _, _, _, .subtyp_sngl_qp dp dq r, _, n =>
      .subtyp_sngl_qp (tr_ty dp trivial n) (tr_ty dq trivial n) r
  | _, _, _, _, _, .subtyp_sel2 d, _, n => .subtyp_sel2 (tr_ty d trivial n)
  | _, _, _, _, _, .subtyp_sel1 d, _, n => .subtyp_sel1 (tr_ty d trivial n)
  | _, _, _, _, _, .subtyp_all d₁ d₂, _, n => .subtyp_all (tr_sub d₁ n) (tr_sub d₂ (.cons n _))
  | _, _, _, _, _, .subtyp_mu d, _, n => .subtyp_mu (tr_nsub d (.consSelf n _))
end

/-- Ordinary typing of a path, along a pair. -/
def tr_path {t : Sig} {G₁ G₂ : Ctx t} {Δ : SCl t} {p : Path t} {U : Ty t}
    (d : STy G₁ Δ (.path p) U) (n : Nar G₁ G₂) : STy G₂ Δ (.path p) U :=
  tr_ty d trivial n

/-! ## The four base statements -/

section
variable {s : Sig} {G : Ctx s} {T : Ty (s,x)} {Δ : SCl (s,x)}

/-- **Ordinary subtyping**: from the self at `T` to the variable at `μ(z. T)`. -/
def self_to_alloc_sub {S U : Ty (s,x)} (d : SSub (G.consSelf T) Δ S U) :
    SSub (G.cons (.mu T)) Δ S U :=
  tr_sub d (.base G T)

/-- **Ordinary typing of a path.** -/
def self_to_alloc_path {p : Path (s,x)} {U : Ty (s,x)} (d : STy (G.consSelf T) Δ (.path p) U) :
    STy (G.cons (.mu T)) Δ (.path p) U :=
  tr_path d (.base G T)

/-- **Avoiding-mode subtyping**, at any avoidance set. -/
def self_to_alloc_nsub {a : Av (s,x)} {S U : Ty (s,x)} (d : NSub (G.consSelf T) Δ a S U) :
    NSub (G.cons (.mu T)) Δ a S U :=
  tr_nsub d (.base G T)

/-- **Avoiding-mode path typing**, at any avoidance set. -/
def self_to_alloc_npath {a : Av (s,x)} {p : Path (s,x)} {U : Ty (s,x)}
    (d : NPath (G.consSelf T) Δ a p U) : NPath (G.cons (.mu T)) Δ a p U :=
  tr_npath d (.base G T)

end

/-! ## The literal rule -/

/-- **A literal at `μ(z. V)`, from the comparison of its precise body with `V` under its precise
self**, in ordinary mode.  Both premises are under the self.  The definitions premise is kept. -/
def pack_self {s : Sig} {G : Ctx s} {Δ : SCl s} {T V : Ty (s,x)} {ds : Defs (s,x)}
    (hd : SDefs (G.consSelf T) Δ.lift (.var .here) ds T)
    (hs : SSub (G.consSelf T) Δ.lift T V) : STy G Δ (.val (.new T ds)) (.mu V) :=
  pack_sub hd (self_to_alloc_sub hs)

end SelfAlloc

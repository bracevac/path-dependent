import FnCompare.Boundary

/-!
# Finite subsumption wrappers around a typing (GDOT-50, new)

**The representation** (`Wraps`, `Wraps.app`).  `Wraps G Δ T U` is a finite sequence of
comparisons in the context `G` and the claims `Δ`, the first starting at `T`, each next one
starting at the type the previous one ends at, the last ending at `U`:

```text
nil  : Wraps T T
snoc : Wraps T U → (c : U <: V) → Wraps T V
```

`w.app d` puts the subsumption rule with each comparison of `w`, in order, around a typing `d`
at `T`:

```text
nil.app d = d          (snoc w c).app d = ty_sub (w.app d) c
```

* The comparisons are the proof terms themselves, with their types.  Nothing is composed into
  a transitivity proof and no reflexivity is removed.
* `w` does not mention the term.  The same `w` is put around a typing of a call and around a
  typing of its reduct.
* `app_nil`, `app_one`, `app_snoc`: the equations for no wrapper, one wrapper and one more
  wrapper, by unfolding.

**The decomposition of an actual typing of an application** (`appParts`, `AppParts`).  A
typing of `q p` has the application rule or the subsumption rule at its root.  `appParts d`
computes, by structural recursion on `d` (`partsAt`, with the type `PartsAt` of its result by
the term): the domain and result of the application rule under the subsumptions, its two
premises, and the wrappers around it, in their order (`appParts_app`, `appParts_sub`).

* `appParts_typing`: the parts give back the derivation, `(appParts d).typing = d`.
* `appParts_wraps`: the parts of `w.app (ty_all_elim df d₂)` are `df`, `d₂` and `w`.

So every typing of an application of paths is one application rule under finitely many
subsumptions, in exactly one way, and the wrappers are read off the derivation.  These
comparisons are around the whole application; a comparison inside the function typing is part
of `fn`.

**The certificate under wrappers** (`Wraps.dcl`, `tmOK_wraps_iff`).  `w.dcl`: every comparison
of `w` is in the spine class `dclSub`.  For any term `e` and typing `d`:

```text
tmOK (w.app d)  ↔  tmOK d ∧ (IsPath e → w.dcl)
```

by `tmOK_sub_iff` (GDOT-49) at each wrapper.

* **At an application the wrappers are not read** (`tmOK_wraps_app`): `tmOK (w.app d) ↔ tmOK d`.
  The certificate of a wrapped call is the certificate of its base call (`tmOK_appParts`).
  It says nothing about the comparisons around it.
* At a path they are all read.

**The shape of a substituted body** (`isPath_subst`, `isPath_substPath`):
`IsPath (body.substPath p) ↔ IsPath body`.  A statement about the accepted substitution of a
path for the parameter; nothing about reduction.

**The wrappers around a certified typing of a substituted body** (`sub_out_iff`,
`wraps_out_iff`): for `out : body[p/z] : T` with `tmOK out`,

```text
tmOK (ty_sub out c)  ↔  (IsPath body → dclSub c)
tmOK (w.app out)     ↔  (IsPath body → w.dcl)
```

These are generic helpers: they take a certified typing.  The application results of
`SubCall/Calls.lean` instantiate them at the accepted outputs, whose certificates come from the
store.

`wraps_gtm_cast`: wrappers commute with a cast of the term index.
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

/-! ## The representation -/

/-- **A finite sequence of comparisons**, from `T` to `U`, each starting at the type the
previous one ends at. -/
inductive Wraps {s : Sig} (G : Ctx s) (Δ : SCl s) (T : Ty s) : Ty s → Type where
  | nil : Wraps G Δ T T
  | snoc {U V : Ty s} : Wraps G Δ T U → GSub G Δ U V → Wraps G Δ T V

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- **The subsumption rule with each comparison, in order, around a typing.** -/
def Wraps.app {T : Ty s} {e : Tm s} : {U : Ty s} → Wraps G Δ T U → GTy G Δ e T → GTy G Δ e U
  | _, .nil, d => d
  | _, .snoc w c, d => .ty_sub (w.app d) c

/-- **Every comparison is in the spine class.** -/
def Wraps.dcl {T : Ty s} : {U : Ty s} → Wraps G Δ T U → Prop
  | _, .nil => True
  | _, .snoc w c => w.dcl ∧ dclSub c

/-- The number of wrappers. -/
def Wraps.length {T : Ty s} : {U : Ty s} → Wraps G Δ T U → Nat
  | _, .nil => 0
  | _, .snoc w _ => w.length + 1

/-- **No wrapper.** -/
theorem app_nil {T : Ty s} {e : Tm s} (d : GTy G Δ e T) :
    (Wraps.nil : Wraps G Δ T T).app d = d := rfl

/-- **One more wrapper.** -/
theorem app_snoc {T U V : Ty s} {e : Tm s} (w : Wraps G Δ T U) (c : GSub G Δ U V)
    (d : GTy G Δ e T) : (Wraps.snoc w c).app d = .ty_sub (w.app d) c := rfl

/-- **One wrapper**: the subsumption rule with that comparison. -/
theorem app_one {T U : Ty s} {e : Tm s} (c : GSub G Δ T U) (d : GTy G Δ e T) :
    (Wraps.snoc .nil c).app d = .ty_sub d c := rfl

theorem dcl_nil {T : Ty s} : (Wraps.nil : Wraps G Δ T T).dcl := trivial

theorem dcl_snoc {T U V : Ty s} (w : Wraps G Δ T U) (c : GSub G Δ U V) :
    (Wraps.snoc w c).dcl ↔ w.dcl ∧ dclSub c := Iff.rfl

theorem dcl_one {T U : Ty s} (c : GSub G Δ T U) : (Wraps.snoc .nil c).dcl ↔ dclSub c :=
  ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-- Wrappers commute with a cast of the term index. -/
theorem wraps_gtm_cast {u u' : Tm s} {T U : Ty s} (e : u = u') (w : Wraps G Δ T U)
    (d : GTy G Δ u T) : w.app (gtm_cast e rfl d) = gtm_cast e rfl (w.app d) := by
  subst e
  rfl

/-! ## The decomposition of a typing of an application -/

/-- **The parts of a typing of the application `q p` at `U`**: the application rule under its
subsumptions. -/
structure AppParts (G : Ctx s) (Δ : SCl s) (q p : Path s) (U : Ty s) : Type where
  /-- The domain of the function type in the application rule. -/
  dom : Ty s
  /-- Its result type. -/
  res : Ty (s,x)
  /-- The function typing. -/
  fn : GTy G Δ (.path q) (.all dom res)
  /-- The argument typing. -/
  arg : GTy G Δ (.path p) dom
  /-- The subsumptions around the application rule, in their order. -/
  wraps : Wraps G Δ (res.substPath p) U

/-- The application rule of the parts. -/
def AppParts.base {q p : Path s} {U : Ty s} (a : AppParts G Δ q p U) :
    GTy G Δ (.app q p) (a.res.substPath p) :=
  .ty_all_elim a.fn a.arg

/-- The typing that the parts make. -/
def AppParts.typing {q p : Path s} {U : Ty s} (a : AppParts G Δ q p U) :
    GTy G Δ (.app q p) U :=
  a.wraps.app a.base

/-- The type of the parts of a typing, by its term: at an application the parts, at any other
term nothing. -/
def PartsAt (G : Ctx s) (Δ : SCl s) : Tm s → Ty s → Type
  | .app q p, U => AppParts G Δ q p U
  | .path _, _ => PUnit
  | .val _, _ => PUnit
  | .lett _ _, _ => PUnit

end

/-- **The parts of a typing**, by structural recursion on the derivation: the application rule
gives its two premises and no wrapper; the subsumption rule at an application adds its
comparison to the wrappers of its premise. -/
def partsAt : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    GTy G Δ e U → PartsAt G Δ e U
  | _, _, _, _, _, .ty_var _ => PUnit.unit
  | _, _, _, _, _, .ty_all_intro _ => PUnit.unit
  | _, _, _, _, _, .ty_all_elim (S := S) (T := T) df d₂ => AppParts.mk S T df d₂ .nil
  | _, _, _, _, _, .ty_new_intro _ => PUnit.unit
  | _, _, _, _, _, .ty_new_elim _ => PUnit.unit
  | _, _, _, _, _, .ty_rcd_intro _ => PUnit.unit
  | _, _, _, _, _, .ty_let _ _ => PUnit.unit
  | _, _, _, _, _, .ty_sngl _ _ => PUnit.unit
  | _, _, _, _, _, .ty_path_elim _ _ => PUnit.unit
  | _, _, _, _, _, .ty_rec_intro _ => PUnit.unit
  | _, _, _, _, _, .ty_rec_elim _ => PUnit.unit
  | _, _, _, _, _, .ty_and_intro _ _ => PUnit.unit
  | _, _, _, .path _, _, .ty_sub _ _ => PUnit.unit
  | _, _, _, .val _, _, .ty_sub _ _ => PUnit.unit
  | _, G, Δ, .app q p, _, .ty_sub (T := T) d c =>
      AppParts.mk (partsAt d : AppParts G Δ q p T).dom (partsAt d : AppParts G Δ q p T).res
        (partsAt d : AppParts G Δ q p T).fn (partsAt d : AppParts G Δ q p T).arg
        (.snoc (partsAt d : AppParts G Δ q p T).wraps c)
  | _, _, _, .lett _ _, _, .ty_sub _ _ => PUnit.unit
  | _, _, _, _, _, .ty_claim _ => PUnit.unit
  | _, _, _, _, _, .ty_let_tree _ _ _ _ => PUnit.unit

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- **The parts of an actual typing of an application.** -/
def appParts {q p : Path s} {U : Ty s} (d : GTy G Δ (.app q p) U) : AppParts G Δ q p U :=
  partsAt d

/-- At the application rule: its premises, and no wrapper. -/
theorem appParts_app {q p : Path s} {S : Ty s} {T : Ty (s,x)}
    (df : GTy G Δ (.path q) (.all S T)) (d₂ : GTy G Δ (.path p) S) :
    appParts (.ty_all_elim df d₂) = ⟨S, T, df, d₂, .nil⟩ := rfl

/-- At the subsumption rule: the parts of its premise, with one more wrapper. -/
theorem appParts_sub {q p : Path s} {T U : Ty s} (d : GTy G Δ (.app q p) T)
    (c : GSub G Δ T U) :
    appParts (.ty_sub d c)
      = ⟨(appParts d).dom, (appParts d).res, (appParts d).fn, (appParts d).arg,
          .snoc (appParts d).wraps c⟩ := rfl

/-- **The parts give back the derivation.** -/
theorem appParts_typing {q p : Path s} :
    {U : Ty s} → (d : GTy G Δ (.app q p) U) → (appParts d).typing = d
  | _, .ty_all_elim _ _ => rfl
  | _, .ty_sub d c => congrArg (fun z => GTy.ty_sub z c) (appParts_typing d)

/-- **The parts of an application rule under given wrappers are those wrappers.** -/
theorem appParts_wraps {q p : Path s} {S : Ty s} {T : Ty (s,x)}
    (df : GTy G Δ (.path q) (.all S T)) (d₂ : GTy G Δ (.path p) S) :
    {U : Ty s} → (w : Wraps G Δ (T.substPath p) U) →
      appParts (w.app (.ty_all_elim df d₂)) = ⟨S, T, df, d₂, w⟩
  | _, .nil => rfl
  | _, .snoc w c => by
      rw [app_snoc, appParts_sub, appParts_wraps df d₂ w]

/-! ## The certificate under wrappers -/

/-- **The certificate of a typing under wrappers**: the certificate of the typing, and, at a
path, every comparison in the spine class. -/
theorem tmOK_wraps_iff {T : Ty s} {e : Tm s} :
    {U : Ty s} → (w : Wraps G Δ T U) → (d : GTy G Δ e T) →
      (tmOK (w.app d) ↔ tmOK d ∧ (IsPath e → w.dcl))
  | _, .nil, _ => ⟨fun h => ⟨h, fun _ => trivial⟩, fun h => h.1⟩
  | _, .snoc w c, d =>
      ⟨fun h =>
          ⟨((tmOK_wraps_iff w d).mp ((tmOK_sub_iff (w.app d) c).mp h).1).1,
            fun hp =>
              ⟨((tmOK_wraps_iff w d).mp ((tmOK_sub_iff (w.app d) c).mp h).1).2 hp,
                ((tmOK_sub_iff (w.app d) c).mp h).2 hp⟩⟩,
        fun h =>
          (tmOK_sub_iff (w.app d) c).mpr
            ⟨(tmOK_wraps_iff w d).mpr ⟨h.1, fun hp => (h.2 hp).1⟩, fun hp => (h.2 hp).2⟩⟩

/-- **At an application the wrappers are not read.** -/
theorem tmOK_wraps_app {q p : Path s} {T U : Ty s} (w : Wraps G Δ T U)
    (d : GTy G Δ (.app q p) T) : tmOK (w.app d) ↔ tmOK d :=
  ⟨fun h => ((tmOK_wraps_iff w d).mp h).1,
    fun h => (tmOK_wraps_iff w d).mpr ⟨h, fun hp => False.elim hp⟩⟩

/-- **The certificate of a typing of an application is the certificate of its application
rule.** -/
theorem tmOK_appParts {q p : Path s} {U : Ty s} (d : GTy G Δ (.app q p) U) :
    tmOK d ↔ tmOK (appParts d).base := by
  have h : tmOK (appParts d).typing ↔ tmOK (appParts d).base :=
    tmOK_wraps_app (appParts d).wraps (appParts d).base
  rw [appParts_typing d] at h
  exact h

/-! ## The shape of a substituted body -/

/-- **A substitution of paths keeps the form of a term.** -/
theorem isPath_subst {t : Sig} (e : Tm s) (σ : PathSubst s t) : IsPath (e.subst σ) ↔ IsPath e := by
  cases e <;> exact Iff.rfl

/-- **The body with a path for its parameter is a path exactly when the body is.** -/
theorem isPath_substPath (body : Tm (s,x)) (p : Path s) :
    IsPath (body.substPath p) ↔ IsPath body :=
  isPath_subst body (PathSubst.one p)

/-! ## Wrappers around a certified typing of a substituted body -/

/-- **One wrapper around a certified typing of a substituted body**: certified exactly when the
comparison is in the spine class or the body is not a path. -/
theorem sub_out_iff {body : Tm (s,x)} {p : Path s} {T U : Ty s}
    (out : GTy G Δ (body.substPath p) T) (ho : tmOK out) (c : GSub G Δ T U) :
    tmOK (.ty_sub out c) ↔ (IsPath body → dclSub c) :=
  ⟨fun h hb => ((tmOK_sub_iff out c).mp h).2 ((isPath_substPath body p).mpr hb),
    fun h => (tmOK_sub_iff out c).mpr ⟨ho, fun hp => h ((isPath_substPath body p).mp hp)⟩⟩

/-- **Finitely many wrappers around a certified typing of a substituted body.** -/
theorem wraps_out_iff {body : Tm (s,x)} {p : Path s} {T U : Ty s} (w : Wraps G Δ T U)
    (out : GTy G Δ (body.substPath p) T) (ho : tmOK out) :
    tmOK (w.app out) ↔ (IsPath body → w.dcl) :=
  ⟨fun h hb => ((tmOK_wraps_iff w out).mp h).2 ((isPath_substPath body p).mpr hb),
    fun h => (tmOK_wraps_iff w out).mpr ⟨ho, fun hp => h ((isPath_substPath body p).mp hp)⟩⟩

end

end SubCall

import TermClass.Boundary

/-!
# The certified body of a function variable, from its store entry (GDOT-46, new)

The typing of stores `OuterStore.GStoreTy` (GDOT-41, unchanged) is built chronologically, and
its constructor for a function value keeps the derivation of the body:

```text
lam hγ db :  GStoreTy (γ, x ↦ λ(z : S). t)  (G, x : ∀(z : S) U)  Δ↑      db : G, z : S; Δ↑ ⊢G t : U
```

**The predicate on the entries** (`fnOK`): every function entry of the store derivation has a
certified body (`TermClass.tmOK`, GDOT-45).

```text
fnOK nil               =  True
fnOK (lam hγ db)       =  fnOK hγ  ∧  tmOK db
fnOK (new M hγ dd dt)  =  fnOK hγ
```

* A check on the derivations that the store has, at the allocation of each function.  It says
  nothing of a body at another function type, of a canonical form, of a reduct, or of the
  meaning of a function type.
* **It covers the functions that are entries of the store.**  At a literal it checks nothing:
  not the definitions, not a method, not a nested literal.  The premises that `GStoreTy` has for
  a literal are as they were, and the certificate of the older function entries is kept.  A
  function that is reached through a field of a literal is not covered.

**The entry of a function variable, in the current context** (`FnEntry`, `entry`).  For a
variable `x` whose declared type is a function type (`isAll (G.lookup x)`), by recursion on the
store derivation:

```text
entry (lam hγ db) x                  the stored db,  weakened below its parameter past x itself
entry (lam hγ db) (y↑)               entry hγ y,  weakened below its parameter past the new function
entry (new M hγ dd dt) (y↑)          entry hγ y,  weakened below its parameter past the new literal,
                                     with the claims of its tree
entry (new M hγ dd dt) x             impossible: the declared type of x is a recursive type
```

Each weakening is the accepted `gweakenUnder` (GDOT-41, unchanged), at the declared type and the
claims of that allocation.  The record has the parameter type, the body and the result type in
the current scope, the equation for the value of the store (`get`), the equation for the
declared type (`look`), and the derivation (`ty`).  `entry_here`, `entry_there_lam`,
`entry_there_new`: the three computation equations of the derivation.

**The certificate** (`entry_tm`): under `fnOK`, the derivation of the entry is certified, by
`tmOK_gweakenUnder` at each allocation.

**At the declared function type** (`FnBody`, `fnBody`).  From `hx : G.lookup x = ∀(z : S) T`:
a body with `γ.get x = λ(z : S). body` and the derivation of the entry at exactly `S` and `T`.
The parameter type and the result type of the entry are equal to `S` and `T` by the equation
`look` and `hx`; the derivation is moved along these two equations by `bodyCast`, and the
certificate is the same (`tmOK_bodyCast`, `fnBody_tm`).

**The lookup relation** (`lookups_var`, `fnBody_lookup`).  A variable looks up to the value of
the store in one step, and two lookups to values agree (the pinned `Lookups.val_unique`).  So
**any given lookup** of `x` to a function value `λ(z : S₀). body` has `S₀ = S` and the body of
the entry.

Nothing here uses `plain`, `rootTrees` or `jtrees`: no method is inspected and no claim is
interpreted.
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

/-! ## The predicate on the entries -/

/-- **Every function entry of the store derivation has a certified body.** -/
def fnOK : {s : Sig} → {γ : Store s} → {G : Ctx s} → {Δ : SCl s} → GStoreTy γ G Δ → Prop
  | _, _, _, _, .nil => True
  | _, _, _, _, .lam hγ db => fnOK hγ ∧ tmOK db
  | _, _, _, _, .new _ hγ _ _ => fnOK hγ

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

theorem fnOK_nil : fnOK GStoreTy.nil := trivial

/-- **A function entry**: the older entries, and its body. -/
theorem fnOK_lam {S : Ty s} {t : Tm (s,x)} {U : Ty (s,x)} (hγ : GStoreTy γ G Δ)
    (db : GTy (G.cons S) Δ.lift t U) : fnOK (.lam hγ db) ↔ fnOK hγ ∧ tmOK db :=
  Iff.rfl

/-- **A literal entry**: the older entries.  Its definitions are not checked. -/
theorem fnOK_new {T : Ty (s,x)} {ds : Defs (s,x)} (M : STree s) (hγ : GStoreTy γ G Δ)
    (dd : GDefs (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T)
    (dt : TreeTy s.length G Δ T ds M) : fnOK (.new M hγ dd dt) ↔ fnOK hγ :=
  Iff.rfl

end

/-! ## Function types -/

/-- A function type. -/
def isAll {s : Sig} : Ty s → Prop
  | .all _ _ => True
  | _ => False

theorem isAll_rename {s t : Sig} (T : Ty s) (ρ : Rename s t) : isAll (T.rename ρ) ↔ isAll T := by
  cases T <;> exact Iff.rfl

theorem isAll_weaken {s : Sig} (T : Ty s) : isAll T.weaken ↔ isAll T := isAll_rename T _

theorem isAll_of_eq {s : Sig} {W S : Ty s} {T : Ty (s,x)} (h : W = .all S T) : isAll W := by
  subst h
  trivial

/-! ## The entry of a function variable -/

/-- **The entry of a function variable in the current context**: its parameter type, body and
result type, the value of the store, the declared type, and the derivation of the body. -/
structure FnEntry {s : Sig} (γ : Store s) (G : Ctx s) (Δ : SCl s) (x : BVar s .var) : Type where
  S : Ty s
  body : Tm (s,x)
  T : Ty (s,x)
  get : γ.get x = .lam S body
  look : G.lookup x = .all S T
  ty : GTy (G.cons S) Δ.lift body T

/-- **An entry past one more allocation**: the derivation is weakened below its parameter, at
the declared type and the claims of the new variable. -/
def FnEntry.weaken {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {y : BVar s .var}
    (e : FnEntry γ G Δ y) (v : Val s) (W : Ty s)
    (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) :
    FnEntry (γ.cons v) (G.cons W) (Δ.cons N) (.there y) where
  S := e.S.weaken
  body := e.body.rename (Rename.succ (k := .var)).lift
  T := e.T.rename (Rename.succ (k := .var)).lift
  get := by
    show (γ.get y).weaken = _
    rw [e.get]
    rfl
  look := by
    show (G.lookup y).weaken = _
    rw [e.look]
    rfl
  ty := gweakenUnder W N e.ty

/-- **The entry of a variable declared at a function type**, by recursion on the store
derivation. -/
def entry : {s : Sig} → {γ : Store s} → {G : Ctx s} → {Δ : SCl s} → GStoreTy γ G Δ →
    (x : BVar s .var) → isAll (G.lookup x) → FnEntry γ G Δ x
  | _, _, _, _, .lam (S := S) (t := t) (U := U) _ db, .here, _ =>
      { S := S.weaken
        body := t.rename (Rename.succ (k := .var)).lift
        T := U.rename (Rename.succ (k := .var)).lift
        get := rfl
        look := rfl
        ty := gweakenUnder (.all S U) (fun _ _ => none) db }
  | _, _, _, _, .lam (S := S) (t := t) (U := U) hγ _, .there y, h =>
      (entry hγ y ((isAll_weaken _).mp h)).weaken (.lam S t) (.all S U) (fun _ _ => none)
  | _, _, _, _, .new _ _ _ _, .here, h => h.elim
  | _, _, _, _, .new (T := T) (ds := ds) M hγ _ _, .there y, h =>
      (entry hγ y ((isAll_weaken _).mp h)).weaken (.new T ds) (.mu T) (claims M.flat)

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-- **The newest function**: its stored body, weakened below its parameter past its own
variable. -/
theorem entry_here {S : Ty s} {t : Tm (s,x)} {U : Ty (s,x)} (hγ : GStoreTy γ G Δ)
    (db : GTy (G.cons S) Δ.lift t U) (h : isAll ((G.cons (.all S U)).lookup .here)) :
    (entry (.lam hγ db) .here h).ty = gweakenUnder (.all S U) (fun _ _ => none) db := rfl

/-- **An older function, past a later function**: its entry, weakened below its parameter past
the later function. -/
theorem entry_there_lam {S : Ty s} {t : Tm (s,x)} {U : Ty (s,x)} (hγ : GStoreTy γ G Δ)
    (db : GTy (G.cons S) Δ.lift t U) (y : BVar s .var)
    (h : isAll ((G.cons (.all S U)).lookup (.there y))) :
    (entry (.lam hγ db) (.there y) h).ty
      = gweakenUnder (.all S U) (fun _ _ => none) (entry hγ y ((isAll_weaken _).mp h)).ty := rfl

/-- **An older function, past a later literal**: its entry, weakened below its parameter past
the literal, with the claims of the tree of the literal. -/
theorem entry_there_new {T : Ty (s,x)} {ds : Defs (s,x)} (M : STree s) (hγ : GStoreTy γ G Δ)
    (dd : GDefs (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T)
    (dt : TreeTy s.length G Δ T ds M) (y : BVar s .var)
    (h : isAll ((G.cons (.mu T)).lookup (.there y))) :
    (entry (.new M hγ dd dt) (.there y) h).ty
      = gweakenUnder (.mu T) (claims M.flat) (entry hγ y ((isAll_weaken _).mp h)).ty := rfl

end

/-- **The derivation of the entry is certified**, when the function entries of the store are. -/
theorem entry_tm : {s : Sig} → {γ : Store s} → {G : Ctx s} → {Δ : SCl s} →
    (hγ : GStoreTy γ G Δ) → fnOK hγ → (x : BVar s .var) → (h : isAll (G.lookup x)) →
    tmOK (entry hγ x h).ty
  | _, _, _, _, .lam _ db, hf, .here, _ => tmOK_gweakenUnder _ _ db hf.2
  | _, _, _, _, .lam hγ _, hf, .there y, h =>
      tmOK_gweakenUnder _ _ _ (entry_tm hγ hf.1 y ((isAll_weaken _).mp h))
  | _, _, _, _, .new _ _ _ _, _, .here, h => h.elim
  | _, _, _, _, .new _ hγ _ _, hf, .there y, h =>
      tmOK_gweakenUnder _ _ _ (entry_tm hγ hf y ((isAll_weaken _).mp h))

/-! ## At the declared function type -/

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-- **The body of a function variable at its declared type** `∀(z : S) T`. -/
structure FnBody (γ : Store s) (G : Ctx s) (Δ : SCl s) (x : BVar s .var) (S : Ty s)
    (T : Ty (s,x)) : Type where
  body : Tm (s,x)
  get : γ.get x = .lam S body
  ty : GTy (G.cons S) Δ.lift body T

/-- A typing of a body, along an equation of its parameter type and one of its result type. -/
def bodyCast {S S' : Ty s} {T T' : Ty (s,x)} {b : Tm (s,x)} (hS : S = S') (hT : T = T')
    (d : GTy (G.cons S) Δ.lift b T) : GTy (G.cons S') Δ.lift b T' :=
  hS ▸ hT ▸ d

theorem tmOK_bodyCast {S S' : Ty s} {T T' : Ty (s,x)} {b : Tm (s,x)} (hS : S = S')
    (hT : T = T') (d : GTy (G.cons S) Δ.lift b T) : tmOK (bodyCast hS hT d) ↔ tmOK d := by
  subst hS
  subst hT
  exact Iff.rfl

/-- **An entry, at the declared function type of its variable.** -/
def FnEntry.at {x : BVar s .var} (e : FnEntry γ G Δ x) {S : Ty s} {T : Ty (s,x)}
    (hx : G.lookup x = .all S T) : FnBody γ G Δ x S T where
  body := e.body
  get := (Ty.all.inj (e.look.symm.trans hx)).1 ▸ e.get
  ty := bodyCast (Ty.all.inj (e.look.symm.trans hx)).1 (Ty.all.inj (e.look.symm.trans hx)).2 e.ty

/-- **The body of a function variable, from the store derivation.** -/
def fnBody (hγ : GStoreTy γ G Δ) (x : BVar s .var) {S : Ty s} {T : Ty (s,x)}
    (hx : G.lookup x = .all S T) : FnBody γ G Δ x S T :=
  (entry hγ x (isAll_of_eq hx)).at hx

/-- Its derivation is that of the entry, along the two equations. -/
theorem fnBody_ty (hγ : GStoreTy γ G Δ) (x : BVar s .var) {S : Ty s} {T : Ty (s,x)}
    (hx : G.lookup x = .all S T) :
    (fnBody hγ x hx).ty
      = bodyCast (Ty.all.inj ((entry hγ x (isAll_of_eq hx)).look.symm.trans hx)).1
          (Ty.all.inj ((entry hγ x (isAll_of_eq hx)).look.symm.trans hx)).2
          (entry hγ x (isAll_of_eq hx)).ty := rfl

/-- **The body of a function variable is certified**, when the function entries are. -/
theorem fnBody_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T : Ty (s,x)} (hx : G.lookup x = .all S T) : tmOK (fnBody hγ x hx).ty :=
  (tmOK_bodyCast _ _ _).mpr (entry_tm hγ hf x (isAll_of_eq hx))

/-! ## The lookup relation -/

/-- **A variable looks up to the value of the store.** -/
theorem lookups_var {x : BVar s .var} {v : Val s} (hl : Lookups γ (.defp (.var x)) (.defv v)) :
    v = γ.get x :=
  Lookups.val_unique hl (Lookups.single .lookup_var)

/-- **Any lookup of the variable to a function value has the parameter type and the body of the
entry.** -/
theorem fnBody_lookup (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (hx : G.lookup x = .all S T) {S₀ : Ty s} {body : Tm (s,x)}
    (hl : Lookups γ (.defp (.var x)) (.defv (.lam S₀ body))) :
    S₀ = S ∧ body = (fnBody hγ x hx).body := by
  have h := (lookups_var hl).trans (fnBody hγ x hx).get
  exact ⟨(Val.lam.inj h).1, (Val.lam.inj h).2⟩

end

end FnStore

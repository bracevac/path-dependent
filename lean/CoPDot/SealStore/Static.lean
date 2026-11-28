import NestedStore.Subst

/-!
# Sealed literal terms: backing of terms and admissibility (GDOT-5; over the collected table of
a literal tree since GDOT-15)

*Changed for GDOT-20.*  The last component of a sealed literal term is a certificate `Q`, path
evidence for the variable of its allocation.  `ATm.Backed (valS T ds M Q) Ξ` asks that `Q` be
backed by `consTab Ξ (flatTab M.flat)`, the table that backs the definitions; it asked that the
coercion be backed by `Ξ`.  The cases of `valS` in `tmBacked_rename` and `tmBacked_esubst` use the
same extended contracts as the definitions.  `backed_valS_root` and `backed_valS_empty` are stated
for a certificate; `backed_valSc`, `backed_valSc_root`, `backed_valSc_empty` are the forms under
a coercion.  Where the text below writes `valS T ds M c`, read `valS T ds M Q`.

*Changed for GDOT-15.*  A sealed literal term `valS T ds M c` carries the seal metadata `M` of its
whole literal tree (`NestedStore.Meta`, declared in `CoPDotAnn/Terms.lean`).  This file is the
second part of the accepted `SealStore/Static.lean`; the first part, about tables, is
`SealStore/Tables.lean`, and the collection of metadata (`NestedStore/Meta.lean`, `Collect.lean`,
`Subst.lean`) is between the two.  Changed declarations:

* `bound t`: the table a `let` gives its bound variable is now **keyed by a full path**:
  `flatTab M.flat` when `t` is a sealed literal `valS T ds M c`, the collected table of the root
  and of all its directly stored descendants; no entry otherwise.  It was a table by label at
  the variable.
* `ATm.Backed (valS T ds M c) Ξ`: the definitions are backed in `consTab Ξ (flatTab M.flat)`; the
  metadata satisfy the context-free conditions `MetaOk s.length ds M` (the rank at the length of
  the scope, which is the level of the root self; only the root self as evidence; each seal at a
  definition of its own literal; coherence on full keys) and are backed, `MetaBacked Ξ M`; the
  coercion of the value is backed in `Ξ`.  It had the conditions `SealsOk` and the backing of a
  list of root seals.
* `ATm.Backed (lett t u) Ξ`: the body is backed in `consTab Ξ (bound t)`.
* `bound_rename`, `bound_esubst`, the cases of `valS` and `lett` in `tmBacked_rename` and
  `tmBacked_esubst`, and `tmBacked_let_body`.

New: `backed_valS_root`, `backed_valS_empty` (the two accepted special cases), `bound_root`,
`bound_not_literal`.

The typing rule is `TTy.valS` (`CoPDotAnn/Typing.lean`): the literal is typed exactly and the
metadata are typed, `MetaTy J Γ T ds M`, **over the relation `J` of the term**.  Backing has no
relation and no context.  **A term is admissible when it is typed and backed** (`Adm`).

## Backing

`t.Backed Ξ`, by recursion on the syntax.  Evidence and coercions are backed as in
`CoPDotEval/Seals.lean`.  The table changes at binders:

| binder | table for the body |
|---|---|
| `λ(u : S). t`, as a value and as a field | `Ξ.lift`: **the parameter has no seal** |
| the self of an unsealed literal `ν(z : T) ds`, root or nested | `Ξ.lift`: the self has no seal |
| `let x = t in u` | `consTab Ξ (bound t)`: when `t` is **syntactically** a sealed literal, the collected table of its tree, at `x` and at the paths `x.b₁.….b_k` of its nested literals; no entry otherwise |
| the self of a sealed literal `valS T ds M c` | `consTab Ξ (flatTab M.flat)`: the collected table of this literal tree |

The last row is used for the **definitions** `ds` of the root literal.  A nested literal
definition inside `ds` is backed under its own self with that self **unsealed** (the row before):
its definitions reach the claims of the tree through paths from the root self.  This is the
retained definition-backing rule; the nested self has no claim of its own.

An enclosing cast, a function result, an alias and a parameter give their binder no entry: only
`valS` directly under the `let` does (`bound_not_literal`).

## Laws

* `bound_rename`, `bound_esubst`: the collected tables of a renamed or substituted `let`-bound
  term correspond, by the agreement of the collections (`flatTab_rename`, `flatTab_esubst`).
* `tmBacked_rename` and its three companions; `tmBacked_esubst` and its three companions:
  **backing is kept** by a renaming with `SealRen` and by a substitution with `SealSub`.  At a
  sealed literal the conditions are kept by `MetaOk.rename_outer`, `MetaOk.esubst_outer`, with no
  hypothesis on the renaming or substitution, and the backing of the metadata by
  `MetaBacked.rename`, `MetaBacked.esubst`.
* The instances for the operations that occur: `SealSub.one_lift` (accepted: an argument for an
  unsealed parameter, and a path for a `let`-bound variable: `tmBacked_let_body` turns the table
  of such a `let` body into the lifted one), `sealSub_openRoot` (accepted: root opening),
  `sealSub_narrow` (allocation: the new variable under the coercion of its value).
-/

namespace SealStore

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotEval (SealTab MemSeal)
open CoPDotAnn
open NestedStore (flatTab)

/-- **The table a `let` gives its bound variable**, keyed by a full path: the collected table of
the literal tree when the initializer is a sealed literal, no entry otherwise. -/
def bound : ATm s → Path (s,x) → Label → Option (MemSeal (s,x))
  | .valS _ _ M _ => flatTab M.flat
  | .path _ _ => fun _ _ => none
  | .val _ _ => fun _ _ => none
  | .app _ _ _ _ => fun _ _ => none
  | .lett _ _ => fun _ _ => none
  | .cast _ _ => fun _ _ => none

end SealStore

/-! ## Backing of terms -/

namespace CoPDotAnn

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotEval (SealTab MemSeal)
open SealPaths (consTab atRoot)
open SealStore (bound)
open NestedStore (flatTab MetaOk MetaBacked)

mutual
/-- Backing of a term. -/
def ATm.Backed : ATm s → SealTab s → Prop
  | .path _ P, Ξ => P.Backed Ξ
  | .val v c, Ξ => AVal.Backed v Ξ ∧ c.Backed Ξ
  | .app _ P _ Q, Ξ => P.Backed Ξ ∧ Q.Backed Ξ
  -- the bound variable has the collected table of a sealed literal, no entry otherwise
  | .lett t u, Ξ => ATm.Backed t Ξ ∧ ATm.Backed u (consTab Ξ (bound t))
  | .cast t c, Ξ => ATm.Backed t Ξ ∧ c.Backed Ξ
  -- a sealed literal: its definitions see the collected table of its tree at the self; its
  -- metadata satisfy the context-free conditions and are backed
  -- GDOT-20: the certificate is backed by the same table as the definitions
  | .valS _ ds M Q, Ξ =>
      ADefs.Backed ds (consTab Ξ (flatTab M.flat)) ∧ MetaOk s.length ds M ∧ MetaBacked Ξ M ∧
      Q.Backed (consTab Ξ (flatTab M.flat))
/-- Backing of a value.  The self of an unsealed literal and the parameter of a function have no
seal. -/
def AVal.Backed : AVal s → SealTab s → Prop
  | .new _ ds, Ξ => ADefs.Backed ds Ξ.lift
  | .lam _ t, Ξ => ATm.Backed t Ξ.lift
/-- Backing of a definition.  A method body is under its parameter; a nested literal is under its
own self, which has no seal. -/
def ADef.Backed : ADef s → SealTab s → Prop
  | .typ _ _, _ => True
  | .path _ _ Q, Ξ => Q.Backed Ξ
  | .lam _ _ t c, Ξ => ATm.Backed t Ξ.lift ∧ c.Backed Ξ
  | .new _ _ ds P, Ξ => ADefs.Backed ds Ξ.lift ∧ P.Backed Ξ
def ADefs.Backed : ADefs s → SealTab s → Prop
  | .nil, _ => True
  | .cons ds d, Ξ => ADefs.Backed ds Ξ ∧ ADef.Backed d Ξ
end

end CoPDotAnn

namespace SealStore

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval
open CoPDotStore (ESub.openRoot ESub.narrow ESub.narrow_paths)
open SealPaths
open NestedStore

/-! ## The table of a `let`-bound term -/

/-- A root-only sealed literal gives its binder the accepted table at the variable. -/
theorem bound_root (T : Ty (s,x)) (ds : ADefs (s,x)) (ss : List (ASeal (s,x)))
    (Q : PEv (s,x)) : bound (.valS T ds (Meta.root ss) Q) = atRoot (sealTab ss) := by
  show flatTab (Meta.root ss).flat = _
  rw [flat_root]
  exact flatTab_root ss

/-- **Only a syntactically direct sealed literal exposes claims**: a term of any other form, an
enclosing cast included, gives its binder no entry. -/
theorem bound_not_literal {t : ATm s} (h : ∀ T ds M c, t ≠ .valS T ds M c) :
    bound t = fun _ _ => none := by
  cases t with
  | valS T ds M c => exact absurd rfl (h T ds M c)
  | path _ _ => rfl
  | val _ _ => rfl
  | app _ _ _ _ => rfl
  | lett _ _ => rfl
  | cast _ _ => rfl

/-- The collected table of a renamed `let`-bound term corresponds to that of the term. -/
theorem bound_rename {Ξ : SealTab s₁} (t : ATm s₁) (ρ : Rename s₁ s₂) (ht : t.Backed Ξ) :
    ∀ l A m, l.root = .here → bound t l A = some m →
      ∃ m', bound (t.rename ρ) (l.rename (ρ.lift (k := .var))) A = some m' ∧
        m'.L = m.L.rename (ρ.lift (k := .var)) ∧ m'.U = m.U.rename (ρ.lift (k := .var)) := by
  cases t with
  | valS T ds M c => exact flatTab_rename ρ ht.2.1 (Nat.le_refl _)
  | path _ _ => exact fun _ _ _ _ h => nomatch h
  | val _ _ => exact fun _ _ _ _ h => nomatch h
  | app _ _ _ _ => exact fun _ _ _ _ h => nomatch h
  | lett _ _ => exact fun _ _ _ _ h => nomatch h
  | cast _ _ => exact fun _ _ _ _ h => nomatch h

/-- The same under a substitution. -/
theorem bound_esubst {Ξ : SealTab s₁} (t : ATm s₁) (θ : ESub s₁ s₂) (ht : t.Backed Ξ) :
    ∀ l A m, l.root = .here → bound t l A = some m →
      ∃ m', bound (t.esubst θ) (l.subst θ.lift.paths) A = some m' ∧
        m'.L = m.L.subst θ.lift.paths ∧ m'.U = m.U.subst θ.lift.paths := by
  cases t with
  | valS T ds M c => exact flatTab_esubst θ ht.2.1 (Nat.le_refl _)
  | path _ _ => exact fun _ _ _ _ h => nomatch h
  | val _ _ => exact fun _ _ _ _ h => nomatch h
  | app _ _ _ _ => exact fun _ _ _ _ h => nomatch h
  | lett _ _ => exact fun _ _ _ _ h => nomatch h
  | cast _ _ => exact fun _ _ _ _ h => nomatch h

/-! ## Backing is kept by renaming -/

mutual
theorem tmBacked_rename : ∀ {s₁ s₂ : Sig} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    {ρ : Rename s₁ s₂} (t : ATm s₁), SealRen ρ Ξ₁ Ξ₂ → t.Backed Ξ₁ → (t.rename ρ).Backed Ξ₂
  | _, _, _, _, _, .path _ P, hρ, h => backed_rename_ev P hρ h
  | _, _, _, _, _, .val v c, hρ, h => ⟨valBacked_rename v hρ h.1, backed_rename_co c hρ h.2⟩
  | _, _, _, _, _, .app _ P _ Q, hρ, h => ⟨backed_rename_ev P hρ h.1, backed_rename_ev Q hρ h.2⟩
  | _, _, _, _, ρ, .lett t u, hρ, h =>
      ⟨tmBacked_rename t hρ h.1,
        tmBacked_rename u (SealRen.cons hρ (bound_rename t ρ h.1)) h.2⟩
  | _, _, _, _, _, .cast t c, hρ, h => ⟨tmBacked_rename t hρ h.1, backed_rename_co c hρ h.2⟩
  -- GDOT-15: the collected tables correspond (`flatTab_rename`); the conditions and the backing
  -- of the metadata are kept
  -- GDOT-20: the certificate is renamed under the allocation variable, in the same tables
  | _, _, _, _, ρ, .valS _ ds _ Q, hρ, h =>
      ⟨defsBacked_rename ds (SealRen.cons hρ (flatTab_rename ρ h.2.1 (Nat.le_refl _))) h.1,
        h.2.1.rename_outer ρ,
        MetaBacked.rename hρ h.2.1 (Nat.le_refl _) h.2.2.1,
        backed_rename_ev Q (SealRen.cons hρ (flatTab_rename ρ h.2.1 (Nat.le_refl _))) h.2.2.2⟩
theorem valBacked_rename : ∀ {s₁ s₂ : Sig} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    {ρ : Rename s₁ s₂} (v : AVal s₁), SealRen ρ Ξ₁ Ξ₂ → v.Backed Ξ₁ → (v.rename ρ).Backed Ξ₂
  | _, _, _, _, _, .new _ ds, hρ, h => defsBacked_rename ds hρ.lift h
  | _, _, _, _, _, .lam _ t, hρ, h => tmBacked_rename t hρ.lift h
theorem defBacked_rename : ∀ {s₁ s₂ : Sig} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    {ρ : Rename s₁ s₂} (d : ADef s₁), SealRen ρ Ξ₁ Ξ₂ → d.Backed Ξ₁ → (d.rename ρ).Backed Ξ₂
  | _, _, _, _, _, .typ _ _, _, _ => trivial
  | _, _, _, _, _, .path _ _ Q, hρ, h => backed_rename_ev Q hρ h
  | _, _, _, _, _, .lam _ _ t c, hρ, h =>
      ⟨tmBacked_rename t hρ.lift h.1, backed_rename_co c hρ h.2⟩
  | _, _, _, _, _, .new _ _ ds P, hρ, h =>
      ⟨defsBacked_rename ds hρ.lift h.1, backed_rename_ev P hρ h.2⟩
theorem defsBacked_rename : ∀ {s₁ s₂ : Sig} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    {ρ : Rename s₁ s₂} (ds : ADefs s₁), SealRen ρ Ξ₁ Ξ₂ → ds.Backed Ξ₁ → (ds.rename ρ).Backed Ξ₂
  | _, _, _, _, _, .nil, _, _ => trivial
  | _, _, _, _, _, .cons ds d, hρ, h => ⟨defsBacked_rename ds hρ h.1, defBacked_rename d hρ h.2⟩
end

/-! ## Backing is kept by substitution -/

mutual
/-- **Backing of terms under substitution.**  The contract is `SealSub`.  At a `let` and at a
sealed literal the tables are extended by `SealSub.cons`; at the other binders they are lifted.
The conditions on the metadata of a literal are kept with no hypothesis on `θ`. -/
theorem tmBacked_esubst : ∀ {s₁ s₂ : Sig} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    {θ : ESub s₁ s₂} (t : ATm s₁), SealSub θ Ξ₁ Ξ₂ → t.Backed Ξ₁ → (t.esubst θ).Backed Ξ₂
  | _, _, _, _, _, .path _ P, hθ, h => backed_esubst_ev P hθ h
  | _, _, _, _, _, .val v c, hθ, h => ⟨valBacked_esubst v hθ h.1, backed_esubst_co c hθ h.2⟩
  | _, _, _, _, _, .app _ P _ Q, hθ, h => ⟨backed_esubst_ev P hθ h.1, backed_esubst_ev Q hθ h.2⟩
  | _, _, _, _, θ, .lett t u, hθ, h =>
      ⟨tmBacked_esubst t hθ h.1,
        tmBacked_esubst u (SealSub.cons hθ (bound_esubst t θ h.1)) h.2⟩
  | _, _, _, _, _, .cast t c, hθ, h => ⟨tmBacked_esubst t hθ h.1, backed_esubst_co c hθ h.2⟩
  -- GDOT-15: the collected tables correspond (`flatTab_esubst`); the conditions are kept with
  -- no hypothesis on `θ`, the backing of the metadata by `MetaBacked.esubst`
  -- GDOT-20: the certificate is substituted under the allocation variable, in the same tables
  | _, _, _, _, θ, .valS _ ds M Q, hθ, h =>
      ⟨defsBacked_esubst ds (SealSub.cons hθ (flatTab_esubst θ h.2.1 (Nat.le_refl _))) h.1,
        h.2.1.esubst_outer θ,
        MetaBacked.esubst M hθ h.2.1 (Nat.le_refl _) h.2.2.1,
        backed_esubst_ev Q (SealSub.cons hθ (flatTab_esubst θ h.2.1 (Nat.le_refl _))) h.2.2.2⟩
theorem valBacked_esubst : ∀ {s₁ s₂ : Sig} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    {θ : ESub s₁ s₂} (v : AVal s₁), SealSub θ Ξ₁ Ξ₂ → v.Backed Ξ₁ → (v.esubst θ).Backed Ξ₂
  | _, _, _, _, _, .new _ ds, hθ, h => defsBacked_esubst ds hθ.lift h
  | _, _, _, _, _, .lam _ t, hθ, h => tmBacked_esubst t hθ.lift h
theorem defBacked_esubst : ∀ {s₁ s₂ : Sig} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    {θ : ESub s₁ s₂} (d : ADef s₁), SealSub θ Ξ₁ Ξ₂ → d.Backed Ξ₁ → (d.esubst θ).Backed Ξ₂
  | _, _, _, _, _, .typ _ _, _, _ => trivial
  | _, _, _, _, _, .path _ _ Q, hθ, h => backed_esubst_ev Q hθ h
  | _, _, _, _, _, .lam _ _ t c, hθ, h =>
      ⟨tmBacked_esubst t hθ.lift h.1, backed_esubst_co c hθ h.2⟩
  | _, _, _, _, _, .new _ _ ds P, hθ, h =>
      ⟨defsBacked_esubst ds hθ.lift h.1, backed_esubst_ev P hθ h.2⟩
theorem defsBacked_esubst : ∀ {s₁ s₂ : Sig} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    {θ : ESub s₁ s₂} (ds : ADefs s₁), SealSub θ Ξ₁ Ξ₂ → ds.Backed Ξ₁ → (ds.esubst θ).Backed Ξ₂
  | _, _, _, _, _, .nil, _, _ => trivial
  | _, _, _, _, _, .cons ds d, hθ, h => ⟨defsBacked_esubst ds hθ h.1, defBacked_esubst d hθ h.2⟩
end

/-- A definition read at a label of a backed list is backed. -/
theorem defsBacked_get {Ξ : SealTab s} : ∀ {ds : ADefs s} {a : Label} {d : ADef s},
    ds.Backed Ξ → CoPDotStore.ADefs.get? ds a = some d → d.Backed Ξ
  | .nil, _, _, _, h => nomatch h
  | .cons ds d', a, d, hb, h => by
      by_cases hl : CoPDotStore.ADef.label d' = a
      · have h' : (if CoPDotStore.ADef.label d' = a then some d' else CoPDotStore.ADefs.get? ds a)
            = some d := h
        rw [if_pos hl] at h'
        cases h'
        exact hb.2
      · have h' : (if CoPDotStore.ADef.label d' = a then some d' else CoPDotStore.ADefs.get? ds a)
            = some d := h
        rw [if_neg hl] at h'
        exact defsBacked_get hb.1 h'

/-! ## The substitutions that occur -/

/-- **Allocation.**  The new variable under the coercion of its value: its path is itself, so it
keeps its entries, with the same bounds. -/
theorem sealSub_narrow {Ξ : SealTab s} (N : Path (s,x) → Label → Option (MemSeal (s,x)))
    {c : Co s} (hc : c.Backed Ξ) : SealSub (ESub.narrow c) (consTab Ξ N) (consTab Ξ N) where
  anchor := by
    intro l A m hm
    refine ⟨m, ?_, ?_, ?_⟩
    · rw [ESub.narrow_paths, CoPDotAnn.Path.subst_id]
      exact hm
    · rw [ESub.narrow_paths, CoPDotAnn.Ty.subst_id]
    · rw [ESub.narrow_paths, CoPDotAnn.Ty.subst_id]
  img := by
    intro y
    cases y with
    | here => exact ⟨trivial, backed_rename_co c (sealRen_succ_cons Ξ N) hc⟩
    | there y => exact trivial

/-- **Allocation of a sealed literal by a direct `let`** (GDOT-20).  The body was backed by the
table with the entries `N` of the literal at the variable; the certificate is backed by the same
table. -/
theorem sealSub_repl {Ξ : SealTab s} (N : Path (s,x) → Label → Option (MemSeal (s,x)))
    {Q : PEv (s,x)} (hq : Q.path = .var .here) (hQ : Q.Backed (consTab Ξ N)) :
    SealSub (CoPDotStore.ESub.repl Q) (consTab Ξ N) (consTab Ξ N) where
  anchor := by
    intro l A m hm
    refine ⟨m, ?_, ?_, ?_⟩
    · rw [CoPDotStore.ESub.repl_paths hq, CoPDotAnn.Path.subst_id]
      exact hm
    · rw [CoPDotStore.ESub.repl_paths hq, CoPDotAnn.Ty.subst_id]
    · rw [CoPDotStore.ESub.repl_paths hq, CoPDotAnn.Ty.subst_id]
  img := by
    intro y
    cases y with
    | here => exact hQ
    | there y => exact trivial

/-- **Allocation of a sealed literal that arrives at an ordinary frame** (GDOT-20).  The body was
backed by the lifted table: no entry at the variable.  Each of its anchors is an older path, and
its entry is kept, weakened, in the extended table (`consTab_of`).  The certificate is backed by
the extended table. -/
theorem sealSub_repl_lift {Ξ : SealTab s} (N : Path (s,x) → Label → Option (MemSeal (s,x)))
    {Q : PEv (s,x)} (hq : Q.path = .var .here) (hQ : Q.Backed (consTab Ξ N)) :
    SealSub (CoPDotStore.ESub.repl Q) Ξ.lift (consTab Ξ N) where
  anchor := by
    intro l A m hm
    obtain ⟨l₀, m₀, rfl, h₀, rfl⟩ := lift_inv hm
    refine ⟨m₀.rename Rename.succ, ?_, ?_, ?_⟩
    · rw [CoPDotStore.ESub.repl_paths hq, CoPDotAnn.Path.subst_id]
      exact consTab_of N h₀
    · rw [CoPDotStore.ESub.repl_paths hq, CoPDotAnn.Ty.subst_id]
    · rw [CoPDotStore.ESub.repl_paths hq, CoPDotAnn.Ty.subst_id]
  img := by
    intro y
    cases y with
    | here => exact hQ
    | there y => exact trivial

/-- **An argument for an unsealed variable** (application, and a `let` of a path): from the lifted
table.  The parameter had no entry, so nothing is asked of the path of the argument. -/
theorem tmBacked_subst_arg {Ξ : SealTab s} {t : ATm (s,x)} (ht : t.Backed Ξ.lift) {Q : PEv s}
    (hQ : Q.Backed Ξ) : (t.esubst (ESub.one Q)).Backed Ξ :=
  tmBacked_esubst t (SealSub.one_lift Ξ hQ) ht

/-- The body of a `let` of an unsealed term is backed in the lifted table. -/
theorem tmBacked_let_body {Ξ : SealTab s} {t : ATm s} {u : ATm (s,x)}
    (h : (ATm.lett t u).Backed Ξ) (ht : bound t = fun _ _ => none) : u.Backed Ξ.lift := by
  have h' : u.Backed (consTab Ξ (bound t)) := h.2
  rw [ht, consTab_empty] at h'
  exact h'

/-- **Nested opening**: the definitions of a nested literal at their witness. -/
theorem defsBacked_open_nested {Ξ : SealTab s} {ds : ADefs (s,x)} (hds : ds.Backed Ξ.lift)
    {P : PEv s} (hP : P.Backed Ξ) : (ds.esubst (ESub.one P)).Backed Ξ :=
  defsBacked_esubst ds (SealSub.one_lift Ξ hP) hds

/-- **Root opening**: the definitions of a root literal at `unfold x`, in the table they were
checked in.  The self becomes the root, whose entries are the literal's own. -/
theorem defsBacked_open_root {Ξ : SealTab (s,x)} {ds : ADefs (s,x)} (hds : ds.Backed Ξ) :
    (ds.esubst ESub.openRoot).Backed Ξ :=
  defsBacked_esubst ds (sealSub_openRoot Ξ) hds

/-! ## Admissibility: typed and backed -/

/-- **A term is admissible** over a relation, a context and a seal table: it is typed and backed.
Neither alone is the judgment. -/
def Adm (J : PRel s) (Γ : Ctx s) (Ξ : SealTab s) (t : ATm s) (T : Ty s) : Prop :=
  TTy J Γ t T ∧ t.Backed Ξ

/-- **Substitution keeps admissibility**, under the two accepted contracts: `SubTyped` for typing
and `SealSub` for backing. -/
theorem Adm.esubst {θ : ESub s₁ s₂} {J₁ : PRel s₁} {Γ₁ : Ctx s₁} {J₂ : PRel s₂} {Γ₂ : Ctx s₂}
    {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂} (hθ : CoPDotStore.SubTyped θ J₁ Γ₁ J₂ Γ₂)
    (hΞ : SealSub θ Ξ₁ Ξ₂) {t : ATm s₁} {T : Ty s₁} (h : Adm J₁ Γ₁ Ξ₁ t T) :
    Adm J₂ Γ₂ Ξ₂ (t.esubst θ) (T.subst θ.paths) :=
  ⟨h.1.esubst hθ, tmBacked_esubst t hΞ h.2⟩

/-- Renaming keeps admissibility. -/
theorem Adm.rename {ρ : Rename s₁ s₂} {J₁ : PRel s₁} {Γ₁ : Ctx s₁} {J₂ : PRel s₂} {Γ₂ : Ctx s₂}
    {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂} (hρ : CoPDotStore.RenTyped ρ J₁ Γ₁ J₂ Γ₂)
    (hΞ : SealRen ρ Ξ₁ Ξ₂) {t : ATm s₁} {T : Ty s₁} (h : Adm J₁ Γ₁ Ξ₁ t T) :
    Adm J₂ Γ₂ Ξ₂ (t.rename ρ) (T.rename ρ) :=
  ⟨h.1.rename hρ, tmBacked_rename t hΞ h.2⟩

/-- **Argument substitution**, for an application and for a `let` of a path.  The body was
checked with its parameter **unsealed**; the argument is typed and backed evidence, of any
shape. -/
theorem Adm.subst_arg {J : PRel s} (hJ : ∀ p, J p p) {Γ : Ctx s} {Ξ : SealTab s} {S : Ty s}
    {t : ATm (s,x)} {T : Ty (s,x)} (h : Adm J.lift (Γ.cons S) Ξ.lift t T) {Q : PEv s}
    (hQ : PTy J Γ Q S) (hb : Q.Backed Ξ) :
    Adm J Γ Ξ (t.esubst (ESub.one Q)) (T.substPath Q.path) :=
  ⟨h.1.subst_arg hJ hQ, tmBacked_subst_arg h.2 hb⟩

/-! ## The two accepted special cases -/

/-- The context-free conditions of a root literal are those of its root-only metadata. -/
theorem metaOk_root {ds : ADefs (s,x)} {ss : List (ASeal (s,x))} (hok : SealsOk ds ss) :
    MetaOk s.length ds (Meta.root ss) := by
  refine .node hok.defined hok.ranked ?_ ?_ .nil
  · exact fun e he => ⟨onlyRoot_of_selfOnly (hok.selfOnly e he).1,
      onlyRoot_of_selfOnly (hok.selfOnly e he).2⟩
  · intro f g hf hg _ hA
    have hf' : f ∈ (Meta.root ss).flat := hf
    have hg' : g ∈ (Meta.root ss).flat := hg
    rw [flat_root] at hf' hg'
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hf'
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hg'
    exact hok.same_label he₁ he₂ hA

/-- **The root-only special case**: the accepted backing of a sealed root literal, with a list of
seals at the root, is the backing of the term with the root decoration.  (GDOT-20: with a
certificate backed by the table of those seals at the variable.) -/
theorem backed_valS_root {Ξ : SealTab s} {T : Ty (s,x)} {ds : ADefs (s,x)}
    {ss : List (ASeal (s,x))} {Q : PEv (s,x)}
    (hds : ds.Backed (consTab Ξ (atRoot (sealTab ss)))) (hok : SealsOk ds ss)
    (hbk : ∀ e, e ∈ ss → e.c.Backed (consTab Ξ (atRoot (sealTab ss))) ∧
      e.d.Backed (consTab Ξ (atRoot (sealTab ss))))
    (hQ : Q.Backed (consTab Ξ (atRoot (sealTab ss)))) :
    (ATm.valS T ds (Meta.root ss) Q).Backed Ξ := by
  have htab : flatTab (Meta.root ss).flat = atRoot (sealTab ss) := bound_root T ds ss Q
  refine ⟨?_, metaOk_root hok, .node ?_ .nil, ?_⟩
  · show ds.Backed (consTab Ξ (flatTab (Meta.root ss).flat))
    rw [htab]
    exact hds
  · intro e he
    show e.c.Backed (consTab Ξ (flatTab (Meta.root ss).flat)) ∧
      e.d.Backed (consTab Ξ (flatTab (Meta.root ss).flat))
    rw [htab]
    exact hbk e he
  · show Q.Backed (consTab Ξ (flatTab (Meta.root ss).flat))
    rw [htab]
    exact hQ

/-- **Empty metadata**: a literal with no seal, as a sealed literal term, is backed exactly when
its definitions and its certificate are backed with no entry at the variable.  (GDOT-20: stated
for a certificate; the form under a coercion is `backed_valSc_empty`.) -/
theorem backed_valS_empty {Ξ : SealTab s} {T : Ty (s,x)} {ds : ADefs (s,x)} {Q : PEv (s,x)} :
    (ATm.valS T ds Meta.empty Q).Backed Ξ ↔ ds.Backed Ξ.lift ∧ Q.Backed Ξ.lift := by
  have htab : consTab Ξ (flatTab (Meta.empty (s := s)).flat) = Ξ.lift := consTab_empty Ξ
  constructor
  · intro h
    have h₁ : ds.Backed (consTab Ξ (flatTab (Meta.empty (s := s)).flat)) := h.1
    have h₂ : Q.Backed (consTab Ξ (flatTab (Meta.empty (s := s)).flat)) := h.2.2.2
    rw [htab] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · intro h
    have h₁ : ds.Backed Ξ.lift := h.1
    have h₂ : Q.Backed Ξ.lift := h.2
    rw [← htab] at h₁ h₂
    exact ⟨h₁,
      .node (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
        (fun _ _ h => nomatch h) .nil,
      .node (fun _ h => nomatch h) .nil, h₂⟩

/-! ## The sealed literal under a coercion: backing of the derived form (GDOT-20) -/

/-- **Rule compatibility, backing**: the conditions of a sealed literal under a coercion before
GDOT-20 give the backing of the derived form.  The coercion, backed outside the literal, is
backed, weakened, by the table with the entries of the literal at the variable. -/
theorem backed_valSc {Ξ : SealTab s} {T : Ty (s,x)} {ds : ADefs (s,x)} {M : Meta s} {c : Co s}
    (hds : ds.Backed (consTab Ξ (flatTab M.flat))) (hok : MetaOk s.length ds M)
    (hM : MetaBacked Ξ M) (hc : c.Backed Ξ) : (ATm.valSc T ds M c).Backed Ξ :=
  ⟨hds, hok, hM, trivial, backed_rename_co c (sealRen_succ_cons Ξ _) hc⟩

/-- The root-only special case, under a coercion. -/
theorem backed_valSc_root {Ξ : SealTab s} {T : Ty (s,x)} {ds : ADefs (s,x)}
    {ss : List (ASeal (s,x))} {c : Co s}
    (hds : ds.Backed (consTab Ξ (atRoot (sealTab ss)))) (hok : SealsOk ds ss)
    (hbk : ∀ e, e ∈ ss → e.c.Backed (consTab Ξ (atRoot (sealTab ss))) ∧
      e.d.Backed (consTab Ξ (atRoot (sealTab ss)))) (hc : c.Backed Ξ) :
    (ATm.valSc T ds (Meta.root ss) c).Backed Ξ :=
  backed_valS_root hds hok hbk ⟨trivial, backed_rename_co c (sealRen_succ_cons Ξ _) hc⟩

/-- Empty metadata, under a coercion: from the backing of the unsealed value under that
coercion. -/
theorem backed_valSc_empty {Ξ : SealTab s} {T : Ty (s,x)} {ds : ADefs (s,x)} {c : Co s}
    (h : (ATm.val (.new T ds) c).Backed Ξ) : (ATm.valSc T ds Meta.empty c).Backed Ξ :=
  backed_valS_empty.mpr ⟨h.1, trivial, backed_rename_co c (SealRen.succ Ξ) h.2⟩

end SealStore

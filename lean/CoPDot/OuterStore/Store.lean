import OuterStore.Structure

/-!
# A typing of source stores for the outer judgment (GDOT-41, new)

```text
G; Δ ⊢ γ          GStoreTy γ G Δ
```

A relation between a pinned source store (`PDot.Source.Store`, unchanged), a context and a claim
environment of the same scope.  It is **built chronologically from the empty store**, one entry
per allocation, and every entry holds **the premises of the accepted rule that allocates it**:

```text
                                                            G; Δ ⊢ γ      G, x : S; Δ↑ ⊢G t : U
─────────── nil                                             ─────────────────────────────────────────── lam
·; · ⊢ ·                                                     G, f : ∀(x : S) U;  Δ↑  ⊢  γ, f ↦ λ(x : S) t

G; Δ ⊢ γ      M : STree      G, z :ˢ T; Δ, claims(M) ⊢G[z] ds :: T      TreeTy |γ| G Δ T ds M
───────────────────────────────────────────────────────────────────────────────────────────── new
G, y : μ(z. T);  Δ, claims(M)  ⊢  γ, y ↦ ν(z : T) ds
```

* **What it records.**  For a function: the typing of its body under its own parameter
  annotation, in the outer judgment, in the context of its allocation.  For a literal: the
  typing of its definitions under its precise self, with the claims of its tree, and the
  justification of the tree; both are the premises of `GTy.ty_let_tree`.  The context holds the
  **precise** type of every location: `∀(x : S) U` and `μ(z. T)`.
* **Where claims come from.**  Only from `new`: the claims of the checked tree `M` of that
  literal, at the new variable.  `lam` adds none (`Δ↑`).  The tree is justified at the level
  `s.length` of the allocation, as at the rule, and the accepted `TreeTy` keeps that level
  through its children.
* **An ordinary literal** is the case of the empty tree: `STree.empty` gives no claim and fits
  every literal, and `Δ, claims(∅)` is `Δ↑` by computation (`GStoreTy.newPlain`).
* **Nothing about calls is recorded.**  There is no field that asserts the behavior of an
  application, no arbitrary claim, and no typing of a looked-up body.

**Extension from the accepted rules** (`letVal`).  A typing of `let x = v in u` in a typed store
gives a typed store for the extended store and a typing of the continuation in its context:

```text
G; Δ ⊢ γ        G; Δ ⊢G let x = v in u : U
───────────────────────────────────────────────────────────────────── letVal
∃ W N.   G, x : W; Δ, N ⊢ γ, x ↦ v        G, x : W; Δ, N ⊢G u : U↑
```

* The ordinary `let` of a function value (`allocLam`): the typing of the value is inverted to
  the typing of its body and a comparison `∀(x : S) U₀ <: W'` with the type `W'` that the
  continuation was typed at (`valInv`); the store gets the precise type, and the continuation is
  **narrowed** to it.  No new claim.
* The ordinary `let` of a literal (`allocNew`): the same, with the definitions and
  `μ(z. T) <: W'`.  No new claim.
* The allocation rule (`allocTree`): its premises are the entry; the continuation is already at
  the precise type, with the claims of the tree.
* An outer subsumption is carried by weakening the comparison.

`valInv` inverts the typing **of a value** only as far as the rules do: it collects the
subsumptions above the introduction rule into one comparison.  It does not invert a comparison
between two function types.
-/

namespace OuterStore

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl)
open SealSource
open ListIface (empty_fits)
open OpenedRec
open OpenedAlloc
open AllocSubst

/-! ## The relation -/

/-- `G; Δ ⊢ γ`: the store `γ` is typed by `G` with the claims `Δ`.  Built from the empty store by
the premises of the accepted allocation rules. -/
inductive GStoreTy : {s : Sig} → Store s → Ctx s → SCl s → Type where
  | nil : GStoreTy Store.nil Ctx.nil SCl.empty
  /-- A function value: its body under its parameter annotation.  No new claim. -/
  | lam {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {S : Ty s} {t : Tm (s,x)}
      {U : Ty (s,x)} :
      GStoreTy γ G Δ → GTy (G.cons S) Δ.lift t U →
      GStoreTy (γ.cons (.lam S t)) (G.cons (.all S U)) Δ.lift
  /-- A literal with a checked tree: the premises of the allocation rule.  The claims of the
  tree, at the new variable. -/
  | new {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {T : Ty (s,x)} {ds : Defs (s,x)}
      (M : STree s) :
      GStoreTy γ G Δ → GDefs (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T →
      TreeTy s.length G Δ T ds M →
      GStoreTy (γ.cons (.new T ds)) (G.cons (.mu T)) (Δ.cons (claims M.flat))

/-- **An ordinary literal**: the empty tree.  No new claim: `Δ, claims(∅)` is `Δ↑`. -/
def GStoreTy.newPlain {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {T : Ty (s,x)}
    {ds : Defs (s,x)} (hγ : GStoreTy γ G Δ)
    (dd : GDefs (G.consSelf T) Δ.lift (.var .here) ds T) :
    GStoreTy (γ.cons (.new T ds)) (G.cons (.mu T)) Δ.lift :=
  .new STree.empty hγ dd (empty_fits _ _ _ _ _)

/-! ## The typing of a value, as far as the rules invert it -/

/-- What a typing of a term gives when the term is a value: the premise of its introduction rule
and one comparison from its precise type. -/
def ValInv {s : Sig} (G : Ctx s) (Δ : SCl s) : Tm s → Ty s → Type
  | .val (.lam S t), W =>
      Σ U₀ : Ty (s,x), GTy (G.cons S) Δ.lift t U₀ × GSub G Δ (.all S U₀) W
  | .val (.new T ds), W => GDefs (G.consSelf T) Δ.lift (.var .here) ds T × GSub G Δ (.mu T) W
  | _, _ => PUnit

/-- One more subsumption. -/
def ValInv.sub {s : Sig} {G : Ctx s} {Δ : SCl s} {T U : Ty s} :
    {e : Tm s} → ValInv G Δ e T → GSub G Δ T U → ValInv G Δ e U
  | .val (.lam S t), r, c' =>
      let r' : Σ U₀ : Ty (_,x), GTy (G.cons S) Δ.lift t U₀ × GSub G Δ (.all S U₀) T := r
      (⟨r'.1, r'.2.1, .subtyp_trans r'.2.2 c'⟩ :
        Σ U₀ : Ty (_,x), GTy (G.cons S) Δ.lift t U₀ × GSub G Δ (.all S U₀) U)
  | .val (.new T' ds), r, c' =>
      let r' : GDefs (G.consSelf T') Δ.lift (.var .here) ds T' × GSub G Δ (.mu T') T := r
      ((r'.1, .subtyp_trans r'.2 c') :
        GDefs (G.consSelf T') Δ.lift (.var .here) ds T' × GSub G Δ (.mu T') U)
  | .path _, _, _ => PUnit.unit
  | .app _ _, _, _ => PUnit.unit
  | .lett _ _, _, _ => PUnit.unit

/-- **Inversion of the typing of a value**: the introduction rule, and the subsumptions above it
composed. -/
def valInv : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {W : Ty s} →
    GTy G Δ e W → ValInv G Δ e W
  | _, _, _, _, _, .ty_var _ => PUnit.unit
  | _, G, Δ, _, _, .ty_all_intro (S := S) (t := t) (U := U) d =>
      (⟨U, d, .subtyp_refl⟩ :
        Σ U₀ : Ty (_,x), GTy (G.cons S) Δ.lift t U₀ × GSub G Δ (.all S U₀) (.all S U))
  | _, _, _, _, _, .ty_all_elim _ _ => PUnit.unit
  | _, G, Δ, _, _, .ty_new_intro (T := T) (ds := ds) d =>
      ((d, .subtyp_refl) :
        GDefs (G.consSelf T) Δ.lift (.var .here) ds T × GSub G Δ (.mu T) (.mu T))
  | _, _, _, _, _, .ty_new_elim _ => PUnit.unit
  | _, _, _, _, _, .ty_rcd_intro _ => PUnit.unit
  | _, _, _, _, _, .ty_let _ _ => PUnit.unit
  | _, _, _, _, _, .ty_sngl _ _ => PUnit.unit
  | _, _, _, _, _, .ty_path_elim _ _ => PUnit.unit
  | _, _, _, _, _, .ty_rec_intro _ => PUnit.unit
  | _, _, _, _, _, .ty_rec_elim _ => PUnit.unit
  | _, _, _, _, _, .ty_and_intro _ _ => PUnit.unit
  | _, _, _, _, _, .ty_sub d c => (valInv d).sub c
  | _, _, _, _, _, .ty_claim _ => PUnit.unit
  | _, _, _, _, _, .ty_let_tree _ _ _ _ => PUnit.unit

/-! ## Extension by the three ways a value is allocated -/

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-- **Ordinary allocation of a function value.**  The store gets the precise type; the
continuation is narrowed to it.  No new claim. -/
def GStoreTy.allocLam (hγ : GStoreTy γ G Δ) {S : Ty s} {t : Tm (s,x)} {W : Ty s}
    (d : GTy G Δ (.val (.lam S t)) W) {u : Tm (s,x)} {U : Ty (s,x)}
    (du : GTy (G.cons W) Δ.lift u U) :
    Σ U₀ : Ty (s,x), GStoreTy (γ.cons (.lam S t)) (G.cons (.all S U₀)) Δ.lift ×
      GTy (G.cons (.all S U₀)) Δ.lift u U :=
  let r : Σ U₀ : Ty (s,x), GTy (G.cons S) Δ.lift t U₀ × GSub G Δ (.all S U₀) W := valInv d
  ⟨r.1, .lam hγ r.2.1, gnarrow r.2.2 du⟩

/-- **Ordinary allocation of a literal.**  The store gets the precise recursive type; the
continuation is narrowed to it.  No new claim. -/
def GStoreTy.allocNew (hγ : GStoreTy γ G Δ) {T : Ty (s,x)} {ds : Defs (s,x)} {W : Ty s}
    (d : GTy G Δ (.val (.new T ds)) W) {u : Tm (s,x)} {U : Ty (s,x)}
    (du : GTy (G.cons W) Δ.lift u U) :
    GStoreTy (γ.cons (.new T ds)) (G.cons (.mu T)) Δ.lift × GTy (G.cons (.mu T)) Δ.lift u U :=
  let r : GDefs (G.consSelf T) Δ.lift (.var .here) ds T × GSub G Δ (.mu T) W := valInv d
  (hγ.newPlain r.1, gnarrow r.2 du)

/-- **Checked allocation of a literal**: the premises of the allocation rule are the entry.  The
claims of the tree, at the new variable. -/
def GStoreTy.allocTree (hγ : GStoreTy γ G Δ) {T : Ty (s,x)} {ds : Defs (s,x)} (M : STree s)
    (dd : GDefs (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T)
    (dt : TreeTy s.length G Δ T ds M) :
    GStoreTy (γ.cons (.new T ds)) (G.cons (.mu T)) (Δ.cons (claims M.flat)) :=
  .new M hγ dd dt

end

/-! ## The `let` of a value -/

/-- **The extended store and the continuation**: a declaration `W` and claims `N` for the new
variable, the typed store, and the continuation at the weakened type. -/
structure LetVal {s : Sig} (γ : Store s) (G : Ctx s) (Δ : SCl s) (v : Val s) (u : Tm (s,x))
    (U : Ty s) : Type where
  W : Ty s
  N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))
  store : GStoreTy (γ.cons v) (G.cons W) (Δ.cons N)
  cont : GTy (G.cons W) (Δ.cons N) u U.weaken

/-- What a typing of a term gives when the term is the `let` of a value. -/
def LetInv {s : Sig} (γ : Store s) (G : Ctx s) (Δ : SCl s) : Tm s → Ty s → Type
  | .lett (.val v) u, U => LetVal γ G Δ v u U
  | _, _ => PUnit

/-- One more subsumption: the comparison is weakened into the extended context. -/
def LetInv.sub {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {T U : Ty s} :
    {e : Tm s} → LetInv γ G Δ e T → GSub G Δ T U → LetInv γ G Δ e U
  | .lett (.val v) u, r, c =>
      let r' : LetVal γ G Δ v u T := r
      ({ W := r'.W, N := r'.N, store := r'.store,
         cont := .ty_sub r'.cont (gweakenSub r'.W r'.N c) } : LetVal γ G Δ v u U)
  | .lett (.path _) _, _, _ => PUnit.unit
  | .lett (.app _ _) _, _, _ => PUnit.unit
  | .lett (.lett _ _) _, _, _ => PUnit.unit
  | .val _, _, _ => PUnit.unit
  | .path _, _, _ => PUnit.unit
  | .app _ _, _, _ => PUnit.unit

/-- The ordinary `let`, by the initializer. -/
def letOrd {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} (hγ : GStoreTy γ G Δ) {W U : Ty s}
    {u : Tm (s,x)} : (t : Tm s) → GTy G Δ t W → GTy (G.cons W) Δ.lift u U.weaken →
    LetInv γ G Δ (.lett t u) U
  | .val (.lam S t), d, du =>
      let r := hγ.allocLam d du
      ({ W := .all S r.1, N := fun _ _ => none, store := r.2.1, cont := r.2.2 } :
        LetVal γ G Δ (.lam S t) u U)
  | .val (.new T ds), d, du =>
      let r := hγ.allocNew d du
      ({ W := .mu T, N := fun _ _ => none, store := r.1, cont := r.2 } :
        LetVal γ G Δ (.new T ds) u U)
  | .path _, _, _ => PUnit.unit
  | .app _ _, _, _ => PUnit.unit
  | .lett _ _, _, _ => PUnit.unit

/-- **The `let` of a value in a typed store**, by recursion on its derivation: the ordinary
`let`, the allocation rule, and subsumption. -/
def letInv {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} (hγ : GStoreTy γ G Δ) :
    {e : Tm s} → {U : Ty s} → GTy G Δ e U → LetInv γ G Δ e U
  | _, _, .ty_var _ => PUnit.unit
  | _, _, .ty_all_intro _ => PUnit.unit
  | _, _, .ty_all_elim _ _ => PUnit.unit
  | _, _, .ty_new_intro _ => PUnit.unit
  | _, _, .ty_new_elim _ => PUnit.unit
  | _, _, .ty_rcd_intro _ => PUnit.unit
  | _, _, .ty_let d du => letOrd hγ _ d du
  | _, _, .ty_sngl _ _ => PUnit.unit
  | _, _, .ty_path_elim _ _ => PUnit.unit
  | _, _, .ty_rec_intro _ => PUnit.unit
  | _, _, .ty_rec_elim _ => PUnit.unit
  | _, _, .ty_and_intro _ _ => PUnit.unit
  | _, _, .ty_sub d c => (letInv hγ d).sub c
  | _, _, .ty_claim _ => PUnit.unit
  | _, _, .ty_let_tree (T := T) (ds := ds) (u := u) (U := U) M dd dt du =>
      ({ W := .mu T, N := claims M.flat, store := hγ.allocTree M dd dt, cont := du } :
        LetVal γ G Δ (.new T ds) u U)

/-- **Store extension at the `let` of a value**: from a typed store and a typing of
`let x = v in u`, a typed store for `γ, x ↦ v` and a typing of `u` in its context.  This is the
typing side of `Red.red_let_val`. -/
def letVal {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} (hγ : GStoreTy γ G Δ) {v : Val s}
    {u : Tm (s,x)} {U : Ty s} (d : GTy G Δ (.lett (.val v) u) U) : LetVal γ G Δ v u U :=
  letInv hγ d

end OuterStore

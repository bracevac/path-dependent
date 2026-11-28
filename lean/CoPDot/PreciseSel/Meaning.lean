import OuterStore.Instances

/-!
# A meaning of types in a source store, with type selections (GDOT-42, new)

The interpretation `Sem` of GDOT-41 gives every type selection the meaning `True`.  Here a
selection has a meaning in the actual store.

**The member that a selection names** (`MemDef`).  `MemDef γ p A V`: the path `p` steps, in the
pinned lookup, to a literal `ν(z : T) ds`; `ds` defines `A = V₀`; and `V` is `V₀` opened at `p`.

```text
γ ⊢ p ⤳ ν(z : T) ds        ds(A) = {A = V₀}
──────────────────────────────────────────────
MemDef γ p A V₀[z := p]
```

So `p` is a location, the definition is the one the store holds, and the self is opened at the
path where the literal is.  `MemDef` is a function of `γ`, `p`, `A` (`MemDef.unique`), by the
determinism of lookup.

**The meaning** (`Mn`), an inductive predicate.  Its witnesses are finite derivations.

```text
Mn q ⊤                                                      Mn q {A : L..U}
Mn q T,  Mn q U                 ⟹  Mn q (T ∧ U)             LEq q p             ⟹  Mn q p.type
Mn q.a T                        ⟹  Mn q {a : T}             FunCl q S T         ⟹  Mn q (∀(x : S) T)
Mn q T[z := q]                  ⟹  Mn q μ(z. T)
MemDef γ p A V,   Mn q V        ⟹  Mn q p.A                 (the definition of the member)
Δ p A = (L, U),   Mn q L        ⟹  Mn q p.A                 (a claimed lower bound)
```

* **Introduction at a selection**: from the meaning of the definition of the member, opened at
  its location; and from the meaning of the lower bound of a claim at that member.  Nothing
  else.  There is no clause for `⊥`.
* **Elimination** is inversion: a witness of `Mn q p.A` ends in one of the two rules.  From the
  first it has `Mn q V` for the definition.  From the second it has `Mn q L` for a claimed lower
  bound, and to reach the definition from there is the **compatibility** of the claim, proved
  in `PreciseSel/Claims.lean` from the tree that introduced it.
* **A function type** keeps the clause of GDOT-41: every function value that lookup finds at
  `q` has its body typed, in the source judgment, under the visible parameter type at the
  visible result type.
* **A type declaration** is opaque: `Mn q {A : L..U}` always holds.  The class of derivations
  is stated accordingly in `PreciseSel/Canon.lean`.
* **A member defined through itself** (`B = z.B`) has no witness by its definition alone: the
  first rule at `p.B` asks for `Mn q p.B`.  A witness comes from a claim.
  `PreciseSel/Controls.lean` checks both statements.

**The store satisfies its context** (`mn_var`), as in GDOT-41, from `StoreOK`.

**The precise declaration of a location** (`PrecAt`, `prec_decl`).  `PrecAt G p W`: `W` is read
from the context by the variable rule, unfolding of a recursive type, projection of an
intersection, and selection of a field.  In a typed plain store, such a `W` of the form
`{A : S..T}` has `S = T`, and the store defines the member: `MemDef γ p A S`.  The proof follows
the opened definitions of `StoreOK` (`Part`, `Covers`).
-/

namespace PreciseSel

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl LStep Lookups)
open SealSource
open CoPDotStore (src_field)
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore

/-! ## The member that a selection names -/

/-- **The member `A` of the literal at the location `p` is defined as `V`**, opened at `p`. -/
def MemDef {s : Sig} (γ : Store s) (p : Path s) (A : Label) (V : Ty s) : Prop :=
  ∃ (T : Ty (s,x)) (ds : Defs (s,x)) (V₀ : Ty (s,x)),
    LStep γ (.defp p) (.defv (.new T ds)) ∧ ds.get A = some (.typ A V₀) ∧ V = V₀.substPath p

/-- **The definition of a member is unique.** -/
theorem MemDef.unique {s : Sig} {γ : Store s} {p : Path s} {A : Label} {V V' : Ty s} :
    MemDef γ p A V → MemDef γ p A V' → V = V'
  | ⟨_, _, _, h₁, g₁, e₁⟩, ⟨_, _, _, h₂, g₂, e₂⟩ => by
      cases LStep.det h₁ h₂
      rw [g₁] at g₂
      cases g₂
      rw [e₁, e₂]

/-- The member of a literal, read from its opened definitions. -/
theorem src_member {s : Sig} {γ : Store s} {l : Path s} {T : Ty (s,x)} {ds : Defs (s,x)}
    {A : Label} {V : Ty s} (h : LStep γ (.defp l) (.defv (.new T ds)))
    (hg : (ds.substPath l).get A = some (.typ A V)) : MemDef γ l A V := by
  rw [Defs.substPath, CoPDotStore.Defs.get_subst] at hg
  cases hd : ds.get A with
  | none =>
      rw [hd] at hg
      cases hg
  | some d =>
      rw [hd] at hg
      cases d with
      | typ A' V₀ =>
          simp only [Option.map, Def.subst, Option.some.injEq, Def.typ.injEq] at hg
          obtain ⟨rfl, rfl⟩ := hg
          exact ⟨T, ds, V₀, h, hd, rfl⟩
      | trm a r =>
          simp only [Option.map, Def.subst] at hg
          cases hg

/-! ## The meaning -/

/-- **What a path of a type finds in the store**, with type selections by the definitions of
the store and the claimed lower bounds. -/
inductive Mn {s : Sig} (γ : Store s) (G : Ctx s) (Δ : SCl s) : Path s → Ty s → Prop where
  | top {q : Path s} : Mn γ G Δ q .top
  | and {q : Path s} {T U : Ty s} : Mn γ G Δ q T → Mn γ G Δ q U → Mn γ G Δ q (.and T U)
  | fld {q : Path s} {a : Label} {T : Ty s} :
      Mn γ G Δ (q.sel a) T → Mn γ G Δ q (.rcd (.trm a T))
  | typ {q : Path s} {A : Label} {L U : Ty s} : Mn γ G Δ q (.rcd (.typ A L U))
  | sngl {q p : Path s} : LEq γ q p → Mn γ G Δ q (.sngl p)
  | mu {q : Path s} {T : Ty (s,x)} : Mn γ G Δ q (T.substPath q) → Mn γ G Δ q (.mu T)
  | all {q : Path s} {S : Ty s} {T : Ty (s,x)} : FunCl γ G Δ q S T → Mn γ G Δ q (.all S T)
  /-- A selection, from the definition of its member. -/
  | selDef {q p : Path s} {A : Label} {V : Ty s} :
      MemDef γ p A V → Mn γ G Δ q V → Mn γ G Δ q (.sel p A)
  /-- A selection, from a claimed lower bound. -/
  | selClaim {q p : Path s} {A : Label} {L U : Ty s} :
      Δ p A = some (L, U) → Mn γ G Δ q L → Mn γ G Δ q (.sel p A)

/-! ## The definitions of a literal at its location -/

mutual
/-- A definition in opened form, at a location whose field steps as the definition says. -/
theorem mn_def {s : Sig} {G : Ctx s} {Δ : SCl s} (γ : Store s) : {l : Path s} → {d : Def s} →
    {D : Dec s} → DefOK G Δ l d D →
    (∀ r, d = .trm d.label r → LStep γ (.defp (l.sel d.label)) r) → Mn γ G Δ l (.rcd D)
  | _, _, _, .typ, _ => .typ
  | _, _, _, .lam hb, hs =>
      .fld (.all (fun S₀ body hl => by
        have e := lookups_step_val (hs _ rfl) hl
        cases e
        exact hb))
  | _, _, _, .new h, hs =>
      .fld (.mu (mn_defs γ h (fun _ _ hg => src_field (hs _ rfl) hg)))
  | _, _, _, .path, hs => .fld (.sngl (LEq.of_step (hs _ rfl)))
/-- Definitions in opened form, at a location whose fields step as the definitions say. -/
theorem mn_defs {s : Sig} {G : Ctx s} {Δ : SCl s} (γ : Store s) : {l : Path s} →
    {ds : Defs s} → {T : Ty s} → DefsOK G Δ l ds T →
    (∀ a r, ds.get a = some (.trm a r) → LStep γ (.defp (l.sel a)) r) → Mn γ G Δ l T
  | _, _, _, .one (d := d) h, hs =>
      mn_def γ h (fun r e => hs d.label r (by rw [← e]; exact get_last _ d))
  | _, _, _, .cons (ds := ds) (d := d) h₁ h₂ hn, hs =>
      .and (mn_defs γ h₁ (fun a r hg => hs a r (get_older hn hg)))
        (mn_def γ h₂ (fun r e => hs d.label r (by rw [← e]; exact get_last ds d)))
end

/-- **Every variable of a typed plain store satisfies its declared type.** -/
theorem mn_var {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} (h : StoreOK γ G Δ)
    (y : BVar s .var) : Mn γ G Δ (.var y) (G.lookup y) := by
  cases hv : γ.get y with
  | lam S t =>
      obtain ⟨U, hl, hb⟩ := (h y).1 S t hv
      rw [hl]
      refine .all (fun S₀ body hlk => ?_)
      have e := lookups_step_val (LStep.var_of_get hv) hlk
      cases e
      exact hb
  | new T ds =>
      obtain ⟨hl, hd⟩ := (h y).2 T ds hv
      rw [hl]
      exact .mu (mn_defs γ hd (fun _ _ hg => src_field (LStep.var_of_get hv) hg))

/-! ## The precise declaration of a location -/

/-- **A type read from the context** by the variable rule, unfolding, projection of an
intersection and selection of a field. -/
inductive PrecAt {s : Sig} (G : Ctx s) : Path s → Ty s → Prop where
  | var {y : BVar s .var} {W : Ty s} : G.lookup y = W → PrecAt G (.var y) W
  | opn {p : Path s} {T : Ty (s,x)} : PrecAt G p (.mu T) → PrecAt G p (T.substPath p)
  | and1 {p : Path s} {T U : Ty s} : PrecAt G p (.and T U) → PrecAt G p T
  | and2 {p : Path s} {T U : Ty s} : PrecAt G p (.and T U) → PrecAt G p U
  | fld {p : Path s} {a : Label} {T : Ty s} :
      PrecAt G p (.rcd (.trm a T)) → PrecAt G (p.sel a) T

/-- The opened definitions agree with the store at the location: a field steps to its
right-hand side, and a type member is the member of the store. -/
def Covers {s : Sig} (γ : Store s) (p : Path s) (ds : Defs s) : Prop :=
  (∀ a r, ds.get a = some (.trm a r) → LStep γ (.defp (p.sel a)) r) ∧
    (∀ A V, ds.get A = some (.typ A V) → MemDef γ p A V)

/-- The definitions of a literal found at a location, opened there. -/
theorem covers_at {s : Sig} {γ : Store s} {l : Path s} {T : Ty (s,x)} {ds : Defs (s,x)}
    (h : LStep γ (.defp l) (.defv (.new T ds))) : Covers γ l (ds.substPath l) :=
  ⟨fun _ _ hg => src_field h hg, fun _ _ hg => src_member h hg⟩

/-- The single definition of a one-element list is found in every list that ends with it. -/
theorem get_single {s : Sig} {d : Def s} {a : Label} {x : Def s}
    (h : (Defs.cons .nil d).get a = some x) (ds : Defs s) : (Defs.cons ds d).get a = some x := by
  have h' : (if d.label = a then some d else none) = some x := h
  by_cases e : d.label = a
  · rw [if_pos e] at h'
    show (if d.label = a then some d else ds.get a) = some x
    rw [if_pos e]
    exact h'
  · rw [if_neg e] at h'
    cases h'

theorem Covers.older {s : Sig} {γ : Store s} {p : Path s} {ds : Defs s} {d : Def s}
    (h : Covers γ p (.cons ds d)) (hn : ds.hasnt d.label) : Covers γ p ds :=
  ⟨fun a r hg => h.1 a r (get_older hn hg), fun A V hg => h.2 A V (get_older hn hg)⟩

theorem Covers.last {s : Sig} {γ : Store s} {p : Path s} {ds : Defs s} {d : Def s}
    (h : Covers γ p (.cons ds d)) : Covers γ p (.cons .nil d) :=
  ⟨fun a r hg => h.1 a r (get_single hg ds), fun A V hg => h.2 A V (get_single hg ds)⟩

/-- A part of the opened declared type of the location `p`, with its definitions. -/
def Part {s : Sig} (γ : Store s) (G : Ctx s) (Δ : SCl s) (p : Path s) (W : Ty s) : Prop :=
  ∃ ds : Defs s, DefsOK G Δ p ds W ∧ Covers γ p ds

/-- What a precisely read type says of its path, by its form. -/
def PInv {s : Sig} (γ : Store s) (G : Ctx s) (Δ : SCl s) (p : Path s) : Ty s → Prop
  | .mu T => Part γ G Δ p (T.substPath p)
  | .and T U => Part γ G Δ p (.and T U)
  | .rcd D => Part γ G Δ p (.rcd D)
  | _ => True

theorem part_pinv {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {p : Path s} {W : Ty s}
    (h : Part γ G Δ p W) : PInv γ G Δ p W := by
  obtain ⟨ds, hd, hc⟩ := h
  cases hd with
  | one h' => exact ⟨_, .one h', hc⟩
  | cons h₁ h₂ hn => exact ⟨_, .cons h₁ h₂ hn, hc⟩

/-- **A precisely read type is a part of the store's own declaration of its path.** -/
theorem prec_inv {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} (hs : StoreOK γ G Δ)
    {p : Path s} {W : Ty s} (h : PrecAt G p W) : PInv γ G Δ p W := by
  induction h with
  | @var y W hl =>
      subst hl
      cases hv : γ.get y with
      | lam S t =>
          obtain ⟨U, hl', _⟩ := (hs y).1 S t hv
          rw [hl']
          trivial
      | new T ds =>
          obtain ⟨hl', hd⟩ := (hs y).2 T ds hv
          rw [hl']
          exact ⟨_, hd, covers_at (LStep.var_of_get hv)⟩
  | opn _ ih => exact part_pinv ih
  | and1 _ ih =>
      obtain ⟨ds, hd, hc⟩ := ih
      cases hd with
      | cons h₁ h₂ hn => exact part_pinv ⟨_, h₁, hc.older hn⟩
  | and2 _ ih =>
      obtain ⟨ds, hd, hc⟩ := ih
      cases hd with
      | cons h₁ h₂ hn => exact part_pinv ⟨_, .one h₂, hc.last⟩
  | fld _ ih =>
      obtain ⟨ds, hd, hc⟩ := ih
      cases hd with
      | one h' =>
          cases h' with
          | lam _ => trivial
          | new hn' => exact ⟨_, hn', covers_at (hc.1 _ _ (get_last _ _))⟩
          | path => trivial

/-- **The precise declaration of a type member**: its bounds are equal, and the store defines
the member so. -/
theorem prec_decl {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} (hs : StoreOK γ G Δ)
    {p : Path s} {A : Label} {S T : Ty s} (h : PrecAt G p (.rcd (.typ A S T))) :
    S = T ∧ MemDef γ p A S := by
  obtain ⟨ds, hd, hc⟩ := prec_inv hs h
  cases hd with
  | one h' =>
      cases h' with
      | typ => exact ⟨rfl, hc.2 _ _ (get_last _ _)⟩

end PreciseSel

import SealSource.Rules

/-!
# A model of justification mode (GDOT-22, new)

A way to prove that a judgment of justification mode has **no derivation**.  Nothing here changes
a rule: `JPath` and `JSub` are the judgments of `SealSource/Rules.lean`, and the soundness theorem
below is proved for every one of their rules.

**The model.**  Fix a scope `s`, a level `n` and an assignment `ρ`, which gives every type
selection `p.A` a set of paths.  A type is interpreted as a set of paths of `s`:

```text
⟦⊤⟧ = all        ⟦⊥⟧ = ∅        ⟦T ∧ U⟧ = ⟦T⟧ ∩ ⟦U⟧        ⟦p.A⟧ = ρ p A
⟦{a : T}⟧       = { p | p.a ∈ ⟦T⟧ }
⟦{A : S..T}⟧    = { p | ⟦S⟧ ⊆ ρ p A  and, if the root of p is below n, ρ p A ⊆ ⟦T⟧ }
⟦μ(z. T)⟧       = { p | p ∈ ⟦T[z := p]⟧ }
⟦q.type⟧ = ∅     ⟦∀(x : S) T⟧ = all
```

The upper bound of a type member is asked only at a path rooted below `n`, as the rule `J-Sel1`
asks.  A singleton type has no element: in a model no path has a singleton type, so the rules
with a singleton premise hold vacuously.  Function types are not looked into: justification mode
has no rule for them.  `Interp` is defined by recursion on the size of the type; the case of a
recursive type substitutes a path, which does not change the size (`tySize_subst`).

* `Valid n G Δ ρ`: **the two axioms of the mode hold in the model.**  The variable of level `n`,
  the allocation root, is in the interpretation of its declared type; and every claim of `Δ` is
  respected by `ρ`: its lower bound is below the selection, and, at an anchor rooted below `n`,
  the selection is below its upper bound.
* `jpath_sound`, `jsub_sound`: **soundness, for every rule** of `JPath` and `JSub`: under `Valid`,
  a path is in the interpretation of each type it has, and subtyping is inclusion.  The cases are
  all the constructors: root, claim, field elimination and introduction, the two singleton rules,
  recursive types, intersection, subsumption; top, bottom, reflexivity, **transitivity**,
  intersections, fields, type members, **the two singleton replacements**, lower and upper
  bounds, and the suspended injection.
* `no_jsub`: so a subtyping `S <: T` has no derivation when some path is in `⟦S⟧` and not in `⟦T⟧`.

The model is a tool for non-derivability in this mode.  It is not a semantics of the source
language, and it says nothing about the ordinary judgment `STy`.
-/

namespace PublicClaim

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Repl)
open SealSource

/-! ## The size of a type -/

mutual
/-- The number of type and declaration formers. -/
def tySize : Ty s → Nat
  | .top => 1
  | .bot => 1
  | .rcd D => decSize D + 1
  | .and T U => tySize T + tySize U + 1
  | .sel _ _ => 1
  | .mu T => tySize T + 1
  | .all S T => tySize S + tySize T + 1
  | .sngl _ => 1
def decSize : Dec s → Nat
  | .typ _ S U => tySize S + tySize U + 1
  | .trm _ T => tySize T + 1
end

mutual
/-- A path substitution does not change the size. -/
theorem tySize_subst : ∀ {s₁ s₂ : Sig} (T : Ty s₁) (σ : PathSubst s₁ s₂),
    tySize (T.subst σ) = tySize T
  | _, _, .top, _ => rfl
  | _, _, .bot, _ => rfl
  | _, _, .rcd D, σ => by simp only [Ty.subst, tySize, decSize_subst D σ]
  | _, _, .and T U, σ => by simp only [Ty.subst, tySize, tySize_subst T σ, tySize_subst U σ]
  | _, _, .sel _ _, _ => rfl
  | _, _, .mu T, σ => by simp only [Ty.subst, tySize, tySize_subst T σ.lift]
  | _, _, .all S T, σ => by
      simp only [Ty.subst, tySize, tySize_subst S σ, tySize_subst T σ.lift]
  | _, _, .sngl _, _ => rfl
theorem decSize_subst : ∀ {s₁ s₂ : Sig} (D : Dec s₁) (σ : PathSubst s₁ s₂),
    decSize (D.subst σ) = decSize D
  | _, _, .typ _ S U, σ => by simp only [Dec.subst, decSize, tySize_subst S σ, tySize_subst U σ]
  | _, _, .trm _ T, σ => by simp only [Dec.subst, decSize, tySize_subst T σ]
end

theorem tySize_substPath {s : Sig} (T : Ty (s,x)) (p : Path s) :
    tySize (T.substPath p) = tySize T := tySize_subst T _

/-! ## The interpretation -/

/-- An assignment: the set of paths of each type selection. -/
abbrev Asg (s : Sig) : Type := Path s → Label → Path s → Prop

/-- **The interpretation of a type**: a set of paths, at the level `n` and the assignment `ρ`. -/
def Interp {s : Sig} (n : Nat) (ρ : Asg s) : Ty s → Path s → Prop
  | .top, _ => True
  | .bot, _ => False
  | .and T U, p => Interp n ρ T p ∧ Interp n ρ U p
  | .rcd (.trm a T), p => Interp n ρ T (p.sel a)
  | .rcd (.typ A S U), p =>
      (∀ q, Interp n ρ S q → ρ p A q) ∧ (level p.root < n → ∀ q, ρ p A q → Interp n ρ U q)
  | .sel q A, p => ρ q A p
  | .sngl _, _ => False
  | .all _ _, _ => True
  | .mu T, p => Interp n ρ (T.substPath p) p
termination_by T _ => tySize T
decreasing_by
  all_goals simp_wf
  all_goals first
    | (rw [tySize_substPath]; simp only [tySize]; omega)
    | (simp only [tySize, decSize]; omega)

section
variable {s : Sig} {n : Nat} {ρ : Asg s}

theorem interp_top {p : Path s} : Interp n ρ .top p := by rw [Interp]; trivial

theorem interp_bot {p : Path s} : ¬ Interp n ρ .bot p := by rw [Interp]; exact id

theorem interp_and {T U : Ty s} {p : Path s} :
    Interp n ρ (.and T U) p ↔ Interp n ρ T p ∧ Interp n ρ U p := by rw [Interp]

theorem interp_trm {a : Label} {T : Ty s} {p : Path s} :
    Interp n ρ (.rcd (.trm a T)) p ↔ Interp n ρ T (p.sel a) := by rw [Interp]

theorem interp_typ {A : Label} {S U : Ty s} {p : Path s} :
    Interp n ρ (.rcd (.typ A S U)) p ↔
      (∀ q, Interp n ρ S q → ρ p A q) ∧ (level p.root < n → ∀ q, ρ p A q → Interp n ρ U q) := by
  rw [Interp]

theorem interp_sel {q p : Path s} {A : Label} : Interp n ρ (.sel q A) p ↔ ρ q A p := by
  rw [Interp]

theorem interp_sngl {q p : Path s} : ¬ Interp n ρ (.sngl q) p := by rw [Interp]; exact id

theorem interp_all {S : Ty s} {T : Ty (s,x)} {p : Path s} : Interp n ρ (.all S T) p := by
  rw [Interp]; trivial

theorem interp_mu {T : Ty (s,x)} {p : Path s} :
    Interp n ρ (.mu T) p ↔ Interp n ρ (T.substPath p) p := by rw [Interp]

end

/-! ## Validity of a context and a claim environment -/

/-- **The axioms of justification mode hold in the model.** -/
structure Valid {s : Sig} (n : Nat) (G : Ctx s) (Δ : SCl s) (ρ : Asg s) : Prop where
  /-- The allocation root is in the interpretation of its declared type. -/
  root : ∀ y : BVar s .var, level y = n → Interp n ρ (G.lookup y) (.var y)
  /-- Every claim: its lower bound is below the selection; at an anchor rooted below `n`, the
  selection is below its upper bound. -/
  claim : ∀ (l : Path s) (A : Label) (L U : Ty s), Δ l A = some (L, U) →
    (∀ q, Interp n ρ L q → ρ l A q) ∧ (level l.root < n → ∀ q, ρ l A q → Interp n ρ U q)

/-! ## Soundness, for every rule -/

mutual
/-- **Soundness of path typing in justification mode.** -/
theorem jpath_sound {s : Sig} {n : Nat} {G : Ctx s} {Δ : SCl s} {ρ : Asg s}
    (hV : Valid n G Δ ρ) {p : Path s} {T : Ty s} (d : JPath n G Δ p T) : Interp n ρ T p := by
  match d with
  | .root hy h =>
      subst h
      exact hV.root _ hy
  | .claim h hlt => exact interp_typ.mpr (hV.claim _ _ _ _ h)
  | .new_elim d₁ => exact interp_trm.mp (jpath_sound hV d₁)
  | .rcd_intro d₁ => exact interp_trm.mpr (jpath_sound hV d₁)
  | .sngl d₁ _ => exact (interp_sngl (jpath_sound hV d₁)).elim
  | .path_elim d₁ _ => exact (interp_sngl (jpath_sound hV d₁)).elim
  | .rec_intro d₁ => exact interp_mu.mpr (jpath_sound hV d₁)
  | .rec_elim d₁ => exact interp_mu.mp (jpath_sound hV d₁)
  | .and_intro d₁ d₂ => exact interp_and.mpr ⟨jpath_sound hV d₁, jpath_sound hV d₂⟩
  | .sub d₁ d₂ => exact jsub_sound hV d₂ _ (jpath_sound hV d₁)
/-- **Soundness of subtyping in justification mode**: inclusion of interpretations. -/
theorem jsub_sound {s : Sig} {n : Nat} {G : Ctx s} {Δ : SCl s} {ρ : Asg s}
    (hV : Valid n G Δ ρ) {S T : Ty s} (d : JSub n G Δ S T) :
    ∀ q, Interp n ρ S q → Interp n ρ T q := by
  match d with
  | .top => exact fun _ _ => interp_top
  | .bot => exact fun _ h => (interp_bot h).elim
  | .refl => exact fun _ h => h
  | .trans d₁ d₂ => exact fun q h => jsub_sound hV d₂ q (jsub_sound hV d₁ q h)
  | .and11 => exact fun _ h => (interp_and.mp h).1
  | .and12 => exact fun _ h => (interp_and.mp h).2
  | .and2 d₁ d₂ => exact fun q h => interp_and.mpr ⟨jsub_sound hV d₁ q h, jsub_sound hV d₂ q h⟩
  | .fld d₁ => exact fun q h => interp_trm.mpr (jsub_sound hV d₁ _ (interp_trm.mp h))
  | .typ d₁ d₂ =>
      intro q h
      obtain ⟨hlo, hup⟩ := interp_typ.mp h
      exact interp_typ.mpr ⟨fun r hr => hlo r (jsub_sound hV d₁ r hr),
        fun hlt r hr => jsub_sound hV d₂ r (hup hlt r hr)⟩
  | .sngl_pq dp _ _ => exact (interp_sngl (jpath_sound hV dp)).elim
  | .sngl_qp dp _ _ => exact (interp_sngl (jpath_sound hV dp)).elim
  | .sel2 d₁ => exact fun q h => interp_sel.mpr ((interp_typ.mp (jpath_sound hV d₁)).1 q h)
  | .sel1 d₁ hlt =>
      exact fun q h => (interp_typ.mp (jpath_sound hV d₁)).2 hlt q (interp_sel.mp h)
  | .inj h => exact fun q hq => interp_sel.mpr ((hV.claim _ _ _ _ h).1 q hq)
end

/-- **Non-derivability from a model**: no derivation of `S <: T` in justification mode when some
path is in the interpretation of `S` and not in that of `T`. -/
theorem no_jsub {s : Sig} {n : Nat} {G : Ctx s} {Δ : SCl s} {ρ : Asg s} (hV : Valid n G Δ ρ)
    {S T : Ty s} {q : Path s} (hS : Interp n ρ S q) (hT : ¬ Interp n ρ T q) :
    ¬ Nonempty (JSub n G Δ S T) :=
  fun ⟨d⟩ => hT (jsub_sound hV d q hS)

/-- The same for a path typing. -/
theorem no_jpath {s : Sig} {n : Nat} {G : Ctx s} {Δ : SCl s} {ρ : Asg s} (hV : Valid n G Δ ρ)
    {p : Path s} {T : Ty s} (hT : ¬ Interp n ρ T p) : ¬ Nonempty (JPath n G Δ p T) :=
  fun ⟨d⟩ => hT (jpath_sound hV d)

/-! ## Levels -/

/-- A variable is below the length of its scope. -/
theorem level_lt : ∀ {s : Sig} {k : Kind} (y : BVar s k), level y < s.length
  | _, _, .here => Nat.lt_succ_self _
  | _, _, .there y => Nat.lt_succ_of_lt (level_lt y)

/-- The variable whose level is the length of the scope below it is the newest one. -/
theorem level_here_only {s : Sig} {y : BVar (s,x) .var} (h : level y = s.length) : y = .here := by
  cases y with
  | here => rfl
  | there y' => exact absurd h (Nat.ne_of_lt (level_lt y'))

end PublicClaim

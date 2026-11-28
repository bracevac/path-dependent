import SubstBoundary.Sound

/-!
# Soundness of justification mode in a model (GDOT-32, new)

For `JPath` and `JSub` of `SealSource/Rules.lean`, unchanged, in the models of
`SubstBoundary/Model.lean`.  It is what decides the bounds that a fitting interface tree can
declare.

* `JValid n ρ G Δ`: what the mode reads, true in the model.  `root`: the variable of level `n`,
  the allocation root, is in the denotation of its declared type.  `lower`: **every** claim has
  its lower bound below the member, at any anchor, as the rule `J-Inj` uses it.  `upper`: a
  claim **at an anchor rooted below `n`** has the member below its upper bound, as `J-Claim`
  fetches it.  Nothing is asked of the upper bound of a claim at the root or above it, and
  nothing of the other variables of the context.
* `jpath_sound`, `jsub_sound`: **soundness, for every rule** of `JPath` and `JSub`: root, claim,
  fields, the two singleton rules, recursive types, intersection, subsumption; top, bottom,
  reflexivity, transitivity, intersections, fields, type members, the two singleton
  replacements, the two bounds, and the injection.  The level premise of `J-Sel1` is not used.
* `Upper n ρ Δ`: the third condition alone.  `upper_of_satCl`: from a satisfied claim
  environment.  `upper_cons`: **kept under a new variable with any entries**, when the boundary
  is at most the length of the outer scope: the new entries are rooted at the new variable,
  which is not below the boundary.
-/

namespace SubstBoundary

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Repl)
open SealSource

section
variable {M : Model}

/-- **What justification mode reads, true in the model.** -/
structure JValid {s : Sig} (n : Nat) (ρ : Env M s) (G : Ctx s) (Δ : SCl s) : Prop where
  root : ∀ y : BVar s .var, level y = n → den (G.lookup y) ρ (ρ y)
  lower : ∀ (l : Path s) (A : Label) (L U : Ty s), Δ l A = some (L, U) →
    ∀ w, den L ρ w → M.mem (eval ρ l) A w
  upper : ∀ (l : Path s) (A : Label) (L U : Ty s), Δ l A = some (L, U) → level l.root < n →
    ∀ w, M.mem (eval ρ l) A w → den U ρ w

mutual
/-- **Soundness of path typing in justification mode.** -/
theorem jpath_sound {n : Nat} : ∀ {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s} {T : Ty s},
    JPath n G Δ p T → ∀ ρ : Env M s, JValid n ρ G Δ → den T ρ (eval ρ p)
  | _, _, _, _, _, .root hy h, _, hV => h ▸ hV.root _ hy
  | _, _, _, _, _, .claim h hlt, _, hV => ⟨hV.lower _ _ _ _ h, hV.upper _ _ _ _ h hlt⟩
  | _, _, _, _, _, .new_elim d, ρ, hV => jpath_sound d ρ hV
  | _, _, _, _, _, .rcd_intro d, ρ, hV => jpath_sound d ρ hV
  | _, _, _, _, _, .sngl d₁ d₂, ρ, hV => by
      have e : eval ρ _ = eval ρ _ := jpath_sound d₁ ρ hV
      rw [e]
      exact jpath_sound d₂ ρ hV
  | _, _, _, _, _, .path_elim d₁ _, ρ, hV =>
      congrArg (fun v => M.fld v _) (jpath_sound d₁ ρ hV : eval ρ _ = eval ρ _)
  | _, _, _, _, _, .rec_intro d, ρ, hV => (den_substPath _ _ ρ _).mp (jpath_sound d ρ hV)
  | _, _, _, _, _, .rec_elim d, ρ, hV => (den_substPath _ _ ρ _).mpr (jpath_sound d ρ hV)
  | _, _, _, _, _, .and_intro d₁ d₂, ρ, hV => ⟨jpath_sound d₁ ρ hV, jpath_sound d₂ ρ hV⟩
  | _, _, _, _, _, .sub d₁ d₂, ρ, hV => jsub_sound d₂ ρ hV _ (jpath_sound d₁ ρ hV)
/-- **Soundness of subtyping in justification mode.** -/
theorem jsub_sound {n : Nat} : ∀ {s : Sig} {G : Ctx s} {Δ : SCl s} {S U : Ty s},
    JSub n G Δ S U → ∀ ρ : Env M s, JValid n ρ G Δ → ∀ v, den S ρ v → den U ρ v
  | _, _, _, _, _, .top, _, _, _, _ => trivial
  | _, _, _, _, _, .bot, _, _, _, h => nomatch h
  | _, _, _, _, _, .refl, _, _, _, h => h
  | _, _, _, _, _, .trans d₁ d₂, ρ, hV, v, h => jsub_sound d₂ ρ hV v (jsub_sound d₁ ρ hV v h)
  | _, _, _, _, _, .and11, _, _, _, h => h.1
  | _, _, _, _, _, .and12, _, _, _, h => h.2
  | _, _, _, _, _, .and2 d₁ d₂, ρ, hV, v, h => ⟨jsub_sound d₁ ρ hV v h, jsub_sound d₂ ρ hV v h⟩
  | _, _, _, _, _, .fld d, ρ, hV, _, h => jsub_sound d ρ hV _ h
  | _, _, _, _, _, .typ d₁ d₂, ρ, hV, _, h =>
      ⟨fun w hw => h.1 w (jsub_sound d₁ ρ hV w hw), fun w hw => jsub_sound d₂ ρ hV w (h.2 w hw)⟩
  | _, _, _, _, _, .sngl_pq dp _ r, ρ, hV, v, h => (den_repl r ρ (jpath_sound dp ρ hV) v).mp h
  | _, _, _, _, _, .sngl_qp dp _ r, ρ, hV, v, h =>
      (den_repl r ρ (Eq.symm (jpath_sound dp ρ hV)) v).mp h
  | _, _, _, _, _, .sel2 d, ρ, hV, v, h => (jpath_sound d ρ hV).1 v h
  | _, _, _, _, _, .sel1 d _, ρ, hV, v, h => (jpath_sound d ρ hV).2 v h
  | _, _, _, _, _, .inj hc, _, hV, v, h => hV.lower _ _ _ _ hc v h
end

/-! ## Upper bounds of the claims below the boundary -/

/-- A claim at an anchor rooted below `n` has its member below its upper bound. -/
def Upper {s : Sig} (n : Nat) (ρ : Env M s) (Δ : SCl s) : Prop :=
  ∀ (l : Path s) (A : Label) (L U : Ty s), Δ l A = some (L, U) → level l.root < n →
    ∀ w, M.mem (eval ρ l) A w → den U ρ w

theorem upper_of_satCl {s : Sig} {ρ : Env M s} {Δ : SCl s} (h : SatCl ρ Δ) (n : Nat) :
    Upper n ρ Δ := fun l A L U hc _ => (h l A L U hc).2

/-- **Kept under a new variable with any entries**, when the boundary is at most the length of
the outer scope. -/
theorem upper_cons {s : Sig} {n : Nat} {ρ : Env M s} {Δ : SCl s} (h : Upper n ρ Δ)
    (hn : n ≤ s.length) (v : M.V) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) :
    Upper n (econs ρ v) (Δ.cons N) := by
  intro l A L U hc hlt
  cases hu : unweaken l with
  | none =>
      rw [unweaken_none_root l hu] at hlt
      exact absurd hlt (Nat.not_lt.mpr hn)
  | some l₀ =>
      rw [SrcWeaken.cons_at_old Δ N A hu] at hc
      cases hc0 : Δ l₀ A with
      | none => rw [hc0] at hc; cases hc
      | some b =>
          rw [hc0] at hc
          obtain ⟨L₀, U₀⟩ := b
          cases hc
          have hl := unweaken_some l hu
          subst hl
          have hlt' : level l₀.root < n := by
            have e : (l₀.weaken (k := .var)).root = .there l₀.root := Path.root_rename l₀ _
            rw [e] at hlt
            exact hlt
          intro w hw
          rw [eval_weaken] at hw
          exact (den_weaken U₀ ρ v w).mpr (h l₀ A L₀ U₀ hc0 hlt' w hw)

end

end SubstBoundary

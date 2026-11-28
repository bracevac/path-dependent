import PublicClaim.Mode
import ResultSource.Candidate
import RelBounds.Open

/-!
# A tree that needs an older claim in its upper obligation (GDOT-23, new)

A candidate counterexample to rewriting only the **lower** bounds of a tree.  `q` is a path of the
outer scope `s`, `A` a type-member label different from `B`.

```text
literal:      ν(z : {B : ⊤..⊤}) { B = ⊤ }                 in the scope s
tree M0:      B : ⊥..q.A  as ⊤                              one declaration, at the root
obligations:  lower  ⊥ <: ⊤          upper  ⊤ <: q.A        in justification mode, at the level |s|,
              in the context  G, z :ˢ {B : ⊤..⊤}  and the environment  Δ, z.B : ⊥..q.A
```

* `cex_fits`: **with an older claim `q.A : ⊤..U`** in `Δ`, for any `U`, the tree fits, in every
  context: the upper obligation is the suspended injection at the older anchor `q`.
* `cex_upper_claim_free`, `cex_rejected`: **in a claim-free outer environment the upper obligation
  has no derivation, and the tree fits no derivation of `TreeTy`**, in every outer context.  The
  outer context may give `q` any type, an ordinary public member type included: by
  `tree_ctx_irrelevant` it is not an input.  Theorems about every derivation, by the model of
  `PublicClaim/Model.lean`, with `q.A` interpreted as the empty set and every other selection as
  all paths (`ρq`, `valid_q`).
* `cex_lower_rewrite_rejected`: **no change of the lower bound repairs it**: for every type `L`,
  the tree `B : L..q.A as ⊤` fits no derivation claim-free.  Its upper obligation is the same
  sequent.

So a transformation of trees that rewrites lower bounds only does not turn every tree that fits
with an older claim into one that fits without it.

**What this is not.**  It is not a statement about the typing of the literal, or about all trees
for it.  `lit0_src`: the literal is an ordinary literal, typed with no tree.  `cex_top_fits`: the
tree `B : ⊥..⊤` fits everywhere.  `cex_pub`: the interface that `M0` declares is derived as an
ordinary public type, `μ(z. {B : ⊥..q.A})`, from a proof of `⊤ <: q.A` in the environment of the
allocation variable, with no claim at `q`.  The member `B = ⊤` does not mention itself, so its
precise bounds are usable in ordinary mode.
-/

namespace RelBounds.Counter

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open PublicClaim
open RelBounds (open_lift)
open PublicClaim.Control (LB)
open ResultInterface.Source (single)

variable {s : Sig}

/-! ## The literal and the tree -/

/-- `{B : ⊤..⊤}`, under the self. -/
abbrev T0 : Ty (s,x) := .rcd (.typ LB .top .top)

/-- `{ B = ⊤ }`. -/
abbrev ds0 : Defs (s,x) := .cons .nil (.typ LB .top)

abbrev lit0 : Tm s := .val (.new T0 ds0)

/-- The older selection `q.A`, under the self of the literal. -/
abbrev qA (q : Path s) (A : Label) : Ty (s,x) := .sel (q.rename Rename.succ) A

/-- The tree with the lower bound `L`: `B : L..q.A as ⊤`. -/
abbrev M0L (q : Path s) (A : Label) (L : Ty (s,x)) : STree s :=
  .node [⟨LB, .top, L, qA q A⟩] .nil

/-- **The tree**: `B : ⊥..q.A as ⊤`. -/
abbrev M0 (q : Path s) (A : Label) : STree s := M0L q A .bot

/-! ## Claims at weakened paths -/

/-- A weakened path comes from its original. -/
theorem unweaken_succ : ∀ q : Path s, unweaken (q.rename (Rename.succ (k := .var))) = some q
  | .var _ => rfl
  | .sel p a => by
      show (unweaken (p.rename Rename.succ)).map (·.sel a) = some (p.sel a)
      rw [unweaken_succ p]
      rfl

/-- An older claim, under one more variable with any entries of its own. -/
theorem claim_weaken {Δ : SCl s} {q : Path s} {A : Label} {L U : Ty s}
    (h : Δ q A = some (L, U)) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) :
    (Δ.cons N) (q.rename Rename.succ) A = some (L.weaken, U.weaken) := by
  unfold SCl.cons
  rw [unweaken_succ q]
  show (Δ q A).map (fun b => (b.1.weaken, b.2.weaken)) = some (L.weaken, U.weaken)
  rw [h]
  rfl

/-! ## With the older claim -/

/-- **With the claim `q.A : ⊤..U` the tree fits**, in every context. -/
def cex_fits (G : Ctx s) {Δ : SCl s} {q : Path s} {A : Label} {U : Ty s}
    (h : Δ q A = some (.top, U)) : TreeTy s.length G Δ T0 ds0 (M0 q A) :=
  .node (fun e he => by cases List.mem_singleton.mp he; rfl)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
    (single .bot)
    (single (.inj (l := q.rename Rename.succ) (A := A) (L := .top) (U := U.weaken)
      (claim_weaken h _)))
    .nil

/-! ## Without it -/

/-- **The assignment**: `q.A` is the empty set; every other selection is all paths. -/
def ρq (q : Path s) (A : Label) : Asg (s,x) :=
  fun l A' _ => ¬ (l = q.rename Rename.succ ∧ A' = A)

/-- The axioms of justification mode hold in that model, for a claim-free outer environment and
the tree with any lower bound `L`.  The self has the type `{B : ⊤..⊤}`: its selection `z.B` is
all paths, because `B` is not `A`. -/
theorem valid_q {G : Ctx s} {Δ : SCl s} (hΔ : NoClaims Δ) {q : Path s} {A : Label}
    (hAB : A ≠ LB) (L : Ty (s,x)) :
    Valid s.length (G.consSelf T0) (Δ.cons (claims (M0L q A L).flat)) (ρq q A) where
  root := by
    intro y hy
    cases level_here_only hy
    exact interp_typ.mpr ⟨fun _ _ hc => hAB hc.2.symm, fun hlt => absurd hlt (Nat.lt_irrefl _)⟩
  claim := by
    intro l A' L' U' h
    have h' := h
    unfold SCl.cons at h'
    cases hu : unweaken l with
    | some l₀ =>
        rw [hu] at h'
        have h'' : (Δ l₀ A').map (fun b => (b.1.weaken, b.2.weaken)) = some (L', U') := h'
        rw [hΔ l₀ A'] at h''
        cases h''
    | none =>
        rw [hu] at h'
        have h'' : (if (Path.var .here : Path (s,x)) = l ∧ LB = A' then some (L, qA q A)
            else none) = some (L', U') := h'
        by_cases hk : (Path.var .here : Path (s,x)) = l ∧ LB = A'
        · obtain ⟨rfl, rfl⟩ := hk
          exact ⟨fun _ _ hc => hAB hc.2.symm, fun hlt => absurd hlt (Nat.lt_irrefl _)⟩
        · rw [if_neg hk] at h''
          cases h''

/-- **Claim-free, the upper obligation `⊤ <: q.A` has no derivation in justification mode**, at
the level of the self of the literal, with the tree's own claim, whatever its lower bound. -/
theorem cex_upper_claim_free {G : Ctx s} {Δ : SCl s} (hΔ : NoClaims Δ) {q : Path s} {A : Label}
    (hAB : A ≠ LB) (L : Ty (s,x)) :
    ¬ Nonempty (JSub s.length (G.consSelf T0) (Δ.cons (claims (M0L q A L).flat))
      .top (qA q A)) :=
  no_jsub (valid_q hΔ hAB L) (q := .var .here) interp_top
    (fun h => (interp_sel.mp h) ⟨rfl, rfl⟩)

/-- **No change of the lower bound repairs the tree**: claim-free, the tree `B : L..q.A as ⊤`
fits no derivation of `TreeTy`, for every `L` and every outer context. -/
theorem cex_lower_rewrite_rejected {G : Ctx s} {Δ : SCl s} (hΔ : NoClaims Δ) {q : Path s}
    {A : Label} (hAB : A ≠ LB) (L : Ty (s,x)) :
    ¬ Nonempty (TreeTy s.length G Δ T0 ds0 (M0L q A L)) := by
  rintro ⟨d⟩
  cases d with
  | node _ _ _ hup _ =>
      exact cex_upper_claim_free hΔ hAB L ⟨hup _ (List.mem_singleton.mpr rfl)⟩

/-- **The tree itself**, `B : ⊥..q.A`, claim-free. -/
theorem cex_rejected {G : Ctx s} {Δ : SCl s} (hΔ : NoClaims Δ) {q : Path s} {A : Label}
    (hAB : A ≠ LB) : ¬ Nonempty (TreeTy s.length G Δ T0 ds0 (M0 q A)) :=
  cex_lower_rewrite_rejected hΔ hAB .bot

/-! ## What is not refuted -/

/-- The literal is an ordinary literal, with no tree. -/
def lit0_src (G : Ctx s) (Δ : SCl s) : STy G Δ lit0 (.mu T0) :=
  .ty_new_intro (.ty_defs_one .ty_def_typ)

/-- Another tree for it, `B : ⊥..⊤`, fits everywhere. -/
def cex_top_fits (G : Ctx s) (Δ : SCl s) :
    TreeTy s.length G Δ T0 ds0 (.node [⟨LB, .top, .bot, .top⟩] .nil) :=
  .node (fun e he => by cases List.mem_singleton.mp he; rfl)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
    (single .bot) (single .top) .nil

/-- The interface that `M0` declares, as a type: `μ(z. {B : ⊥..q.A})`. -/
abbrev Pub0 (q : Path s) (A : Label) : Ty s := .mu (.rcd (.typ LB .bot (qA q A)))

/-- **That interface as an ordinary public type of the literal**, with no tree and no claim at
`q`: from an ordinary proof of `⊤ <: q.A` in the environment of the allocation variable.  The
precise bounds `⊤..⊤` of `B` are widened to `⊥..q.A`. -/
def cex_pub (G : Ctx s) (Δ : SCl s) (q : Path s) (A : Label)
    (hq : SSub (G.cons (.mu T0)) (Δ.cons (claims (STree.empty (s := s)).flat)) .top
      (.sel (q.rename Rename.succ) A)) :
    STy G Δ lit0 (Pub0 q A) :=
  .ty_new_pub STree.empty (.ty_defs_one .ty_def_typ)
    (.node (fun _ h => nomatch h) List.Pairwise.nil (fun _ h => nomatch h)
      (fun _ h => nomatch h) .nil)
    (.ty_rec_intro
      ((open_lift (.rcd (.typ LB .bot (qA q A)))).symm ▸
        (.ty_sub (.ty_rec_elim (T := .rcd (.typ LB .top .top)) (.ty_var rfl))
          (.subtyp_typ .subtyp_bot hq))))

end RelBounds.Counter

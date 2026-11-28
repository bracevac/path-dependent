import SubstBoundary.Values

/-!
# Every fitting interface tree of the reverse instance (GDOT-32, new)

For the enclosing literal `ν(z : Tr) dsr` of `SubstBoundary/Instance.lean`, in the context
`o : ⊤` with the claim `o.B : ⊤..⊤`: **whatever interface tree fits it, the claims of the tree
are true in the first model at `(o, z)`.**  The tree is arbitrary: nothing is assumed about its
shape, about the number of its children or about the bounds of its declarations, which are
arbitrary types of their scope.  What is used is derived from the premises of `TreeTy` and
`KidsTy`.

**What the definitions force** (from the premises on `get`):

* `drr_get_typ`: the enclosing literal defines no type member.  So the root of a fitting tree
  has no declaration.
* `drr_get_new`: a child of the root is at a field whose definition is a literal: that is the
  stored literal, with its annotation and its definitions.  The tree may have **any number of
  children there**, empty or not; `claims` reads the first declaration at a key.
* `dnr_get_typ`: a declaration of a child is for a type member that the stored literal defines:
  its definition is `w.C`.
* `dnr_get_new`: the stored literal stores no literal.  So a child has no child with a
  declaration (`no_grandkids`).

**What the bounds can be** (from the premises in justification mode):

* The lower bound of a declaration is not restricted here: the rule `J-Inj` justifies any.  In
  the model it holds for any, because the member `C` of `g` is all values.
* The upper bound `U` has a derivation of `w.C <: U` in justification mode, at the boundary of
  the root.  By soundness of that mode (`jvalid_child`, `jsub_sound`), at the environment
  `(o, z, g)`: `U` denotes all values, since `w.C` does.  `jvalid_child`: what the mode reads is
  true there: the root `z` is in its declared type; every lower bound holds; a claim below the
  boundary is at `o`, and is the outer claim.
* `child_full`, `kids_full`, `tree_flat_full`: so every flattened declaration of the tree has an
  upper bound that denotes all values at `(o, z)`.
* `claims_mem`: a claim of a flattened list is one of its declarations.
* `tree_satCl`: **the claim environment `Δ, claims(M)` is satisfied at `(o, z)`**, for every
  fitting tree `M`.

These are statements about one literal and one model.  They do not say what a fitting tree is in
general.
-/

namespace SubstBoundary

open Paths.FCdot (Sig BVar Kind Label Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit (lf)
open SrcWeaken (la)
open SelfAlloc (lg lB Δc)
open TermSubst (lC TB o4 zg)
open TermSubst.Candidate (Go)

/-! ## What the definitions force -/

/-- The enclosing literal defines no type member. -/
theorem drr_get_typ {u : Sig} {q : Path (((u,x),x),x)} {A A' : Label} {V : Ty (u,x)}
    (h : (drrAt q).get A = some (.typ A' V)) : False := by
  simp only [Defs.get, Def.label] at h
  split at h <;> cases h

/-- A literal stored in the enclosing literal is the stored literal. -/
theorem drr_get_new {u : Sig} {q : Path (((u,x),x),x)} {b b' : Label} {T' : Ty ((u,x),x)}
    {ds' : Defs ((u,x),x)} (h : (drrAt q).get b = some (.trm b' (.defv (.new T' ds')))) :
    T' = WrAt q ∧ ds' = dnr := by
  simp only [Defs.get, Def.label] at h
  split at h
  · cases h
    exact ⟨rfl, rfl⟩
  · cases h

/-- A type member that the stored literal defines is `C = w.C`. -/
theorem dnr_get_typ {u : Sig} {A A' : Label} {V : Ty ((u,x),x)}
    (h : (dnr (u := u)).get A = some (.typ A' V)) : V = .sel (.var .here) lC := by
  simp only [Defs.get, Def.label] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
        rfl
      · cases h

/-- The stored literal stores no literal. -/
theorem dnr_get_new {u : Sig} {b b' : Label} {T' : Ty (((u,x),x),x)} {ds' : Defs (((u,x),x),x)}
    (h : (dnr (u := u)).get b = some (.trm b' (.defv (.new T' ds')))) : False := by
  simp only [Defs.get, Def.label] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h <;> cases h

/-- So a child of the root has no child with a declaration. -/
theorem no_grandkids {n : Nat} {u : Sig} {G : Ctx ((u,x),x)} {Δ : SCl ((u,x),x)}
    {p : Path ((u,x),x)} : ∀ {ks : STrees ((u,x),x)}, KidsTy n G Δ (dnr (u := u)) ks →
      ∀ f, f ∈ STrees.flatWith p ks → False
  | _, .nil, _, hf => by cases hf
  | _, .cons _ hb _, _, _ => dnr_get_new hb

/-- **A claim of a flattened list is one of its declarations.** -/
theorem claims_mem {s : Sig} : ∀ (Lst : List (List Label × SDecl (s,x))) (l : Path (s,x))
    (A : Label) (L U : Ty (s,x)), claims Lst l A = some (L, U) →
      ∃ f, f ∈ Lst ∧ f.2.L = L ∧ f.2.U = U
  | [], _, _, _, _, h => nomatch h
  | f :: Lst, l, A, L, U, h => by
      have h' : (if fieldPath (.var .here) f.1 = l ∧ f.2.A = A then some (f.2.L, f.2.U)
          else claims Lst l A) = some (L, U) := h
      split at h'
      · cases h'
        exact ⟨f, List.mem_cons_self .., rfl, rfl⟩
      · obtain ⟨f', hf', h1, h2⟩ := claims_mem Lst l A L U h'
        exact ⟨f', List.mem_cons_of_mem _ hf', h1, h2⟩

/-! ## What the bounds can be -/

/-- The variable of level one in the scope of the stored self is the enclosing self. -/
theorem level_one : ∀ (y : BVar (((([] : Sig),x),x),x) .var), level y = 1 → y = .there .here
  | .here, h => absurd h (by decide)
  | .there .here, _ => rfl
  | .there (.there .here), h => absurd h (by decide)
  | .there (.there (.there y)), _ => nomatch y

/-- **What justification mode reads is true at `(o, z, g)`**, at the boundary of the root, in an
environment with any entries at the self of the stored literal, over a claim environment at
`(o, z)` whose claims below the boundary have true upper bounds. -/
theorem jvalid_child {Δ' : SCl ((([] : Sig),x),x)} (hU : Upper (M := M1) 1 ρ2 Δ')
    (N : Path (((([] : Sig),x),x),x) → Label →
      Option (Ty (((([] : Sig),x),x),x) × Ty (((([] : Sig),x),x),x))) :
    JValid (M := M1) 1 ρt ((Go.consSelf Tr).consSelf Wr) (Δ'.cons N) where
  root := fun y hy => by
    rw [level_one y hy]
    exact (den_weaken Tr ρ2 Vl.g Vl.z).mpr z_ok
  lower := fun l _ _ _ _ _ _ => full_eval full_t l
  upper := upper_cons hU (by decide) Vl.g N

/-- **Every declaration of a fitting tree of the stored literal has an upper bound that denotes
all values**, at `(o, z, g)`. -/
theorem child_full {Δ' : SCl ((([] : Sig),x),x)} (hU : Upper (M := M1) 1 ρ2 Δ') :
    ∀ {M' : STree ((([] : Sig),x),x)}, TreeTy 1 (Go.consSelf Tr) Δ' Wr dnr M' →
      ∀ f, f ∈ M'.flat → ∀ v, den (M := M1) f.2.U ρt v
  | _, .node (I := I) (kids := kids) hget _ _ hup hk, f, hf, v => by
      have hf' : f ∈ I.map (fun e => (([] : List Label), e))
          ++ STrees.flatWith (.var .here) kids := hf
      rcases List.mem_append.mp hf' with h | h
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        have hV := dnr_get_typ (hget e he)
        have hs := jsub_sound (hup e he) ρt (jvalid_child hU _) v
        apply hs
        rw [hV]
        exact full_t .here
      · exact (no_grandkids hk f h).elim

/-- The same for the children of the root, flattened at `(o, z)`. -/
theorem kids_full {Δ' : SCl ((([] : Sig),x),x)} (hU : Upper (M := M1) 1 ρ2 Δ') :
    ∀ {ks : STrees ((([] : Sig),x),x)}, KidsTy 1 (Go.consSelf Tr) Δ' dsr ks →
      ∀ f, f ∈ STrees.flatWith (.var .here) ks → ∀ v, den (M := M1) f.2.U ρ2 v
  | _, .nil, _, hf, _ => by cases hf
  | _, .cons (ks := ks) (b := b) (M := M') hk hb dt, f, hf, v => by
      have hf' : f ∈ STrees.flatWith (.var .here) ks
          ++ (STree.flat M').map (fun f => (b :: f.1, instDecl f.2 ((Path.var .here).sel b))) :=
        hf
      rcases List.mem_append.mp hf' with h | h
      · exact kids_full hU hk f h v
      · obtain ⟨f', hf'', rfl⟩ := List.mem_map.mp h
        obtain ⟨rfl, rfl⟩ := drr_get_new hb
        exact (den_substPath f'.2.U ((Path.var .here).sel b) ρ2 v).mpr
          (child_full hU dt f' hf'' v)

/-- **Every flattened declaration of a fitting tree of the enclosing literal has an upper bound
that denotes all values**, at `(o, z)`. -/
theorem tree_flat_full : ∀ {M : STree (([] : Sig),x)}, TreeTy 1 Go Δc Tr dsr M →
    ∀ f, f ∈ M.flat → ∀ v, den (M := M1) f.2.U ρ2 v
  | _, .node (I := I) (kids := kids) hget _ _ _ hk, f, hf, v => by
      have hf' : f ∈ I.map (fun e => (([] : List Label), e))
          ++ STrees.flatWith (.var .here) kids := hf
      rcases List.mem_append.mp hf' with h | h
      · obtain ⟨e, he, _⟩ := List.mem_map.mp h
        exact (drr_get_typ (hget e he)).elim
      · exact kids_full (upper_cons (upper_of_satCl satCl1 1) (Nat.le_refl 1) Vl.z _) hk f h v

/-- **The claims of every fitting tree are true at `(o, z)`**, with the outer claim. -/
theorem tree_satCl {M : STree (([] : Sig),x)} (dt : TreeTy 1 Go Δc Tr dsr M) :
    SatCl (M := M1) ρ2 (Δc.cons (claims M.flat)) :=
  satCl_cons satCl1 Vl.z _ (fun l A L U h => by
    obtain ⟨f, hf, _, rfl⟩ := claims_mem _ l A L U h
    exact ⟨fun _ _ => full_eval full_2 l, fun v _ => tree_flat_full dt f hf v⟩)

end SubstBoundary

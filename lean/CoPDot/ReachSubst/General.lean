import SubstBoundary.Negative
import PublicClaim.Model

/-!
# The reverse literal in any context: when it has no typing (GDOT-33, new)

The proof of GDOT-32 (`SubstBoundary/Negative.lean`) was for one context, `o : ⊤` with one claim.
Here it is stated **for every scope, context, claim environment and path**: the literal

```text
ν(z : {g : μ(w. W_q)}) { g = ν(w : W_q) { C = w.C;  f = λ(u : z.g.C). u;  a = λ(u : ⊤). u } }
W_q = {C : w.C..w.C} ∧ {f : ∀(u : z.g.C) w.C} ∧ {a : ∀(u : ⊤) q.B}
```

has no typing derivation, at any type, **when two environments exist** (`rev_gen`):

* an environment `ρ` of the first model that satisfies the context and the claim environment and
  gives no variable the value `w`;
* an environment `σ` of the second model that satisfies the context, in which the path of the
  method `a` does not have the value `g`, so that its member `B` is empty.

Nothing of the accepted modules is changed.  The two models, the values, the soundness theorems,
the lemmas on `get` and on `claims`, and the inversion of the typing of a literal are the
accepted ones.  What is new is that the context is a parameter: the facts that GDOT-32 proved at
its three environments are proved at `(ρ, z)`, `(ρ, z, g)` and `(ρ, z, w)` for any `ρ`.

* `z_ok1`, `w_ok1`, `z_ok2g`: the enclosing self and the fresh self are in the denotations of
  their declared types, over any outer environment.
* `level_root`: in a scope with two more variables, the variable whose level is the length of
  the outer scope is the first of the two: the allocation root.
* `jvalid_child_g`: what justification mode reads is true at `(ρ, z, g)`, at the boundary of the
  root.
* `child_full_g`, `kids_full_g`, `tree_flat_full_g`, `tree_satCl_g`: **for every interface tree
  that fits the enclosing literal, the claims of the tree are true at `(ρ, z)`**.
* `no_fresh_g`: the rule under a fresh self has no premise.  `no_opened_g`: the opened rule has
  no premise.  `no_root_defs_g`: the definitions of the enclosing literal have no derivation.
* `rev_gen`: the literal has no typing at any type.

It is a conditional theorem.  It applies to a context when the two environments are given; it
says nothing about a context for which they are not.
-/

namespace ReachSubst

open Paths.FCdot (Sig BVar Kind Label Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub)
open SealSource
open RuleAudit (lf)
open SrcWeaken (la)
open SelfAlloc (lg lB)
open TermSubst (lC TB zg)
open SubstBoundary

variable {s : Sig}

/-! ## The selves, over any outer environment -/

/-- The enclosing self `z` is in the denotation of `{g : μ(w. W_q)}`, in the first model. -/
theorem z_ok1 (q : Path (((s,x),x),x)) (ρ : Env M1 s) :
    den (M := M1) (TrrAt q) (econs ρ Vl.z) Vl.z :=
  ⟨⟨⟨fun _ h => h, fun _ h => h⟩, fun a r _ happ => (no_app1 _ _ a r happ).elim⟩,
    fun a r _ happ => (no_app1 _ _ a r happ).elim⟩

/-- The fresh self `w` is in the denotation of `W_q`, in the first model. -/
theorem w_ok1 (q : Path (((s,x),x),x)) (ρ : Env M1 (s,x)) :
    den (M := M1) (WrAt q) (econs ρ Vl.w) Vl.w :=
  ⟨⟨⟨fun _ h => h, fun _ h => h⟩, fun a r _ happ => (no_app1 _ _ a r happ).elim⟩,
    fun a r _ happ => (no_app1 _ _ a r happ).elim⟩

/-- The enclosing self in the second model. -/
theorem z_ok2g (q : Path (((s,x),x),x)) (σ : Env M2 s) :
    den (M := M2) (TrrAt q) (econs σ Vl.z) Vl.z :=
  ⟨⟨⟨fun _ h => h, fun _ h => h⟩, fun a r _ happ => (no_app2 _ _ a r happ).elim⟩,
    fun a r _ happ => (no_app2 _ _ a r happ).elim⟩

theorem full_z {ρ : Env M1 s} (hρ : Full ρ) : Full (econs ρ Vl.z) :=
  full_econs hρ (v := Vl.z) (by intro h; cases h)

theorem full_zg {ρ : Env M1 s} (hρ : Full ρ) : Full (econs (econs ρ Vl.z) Vl.g) :=
  full_econs (full_z hρ) (v := Vl.g) (by intro h; cases h)

/-! ## Every fitting tree -/

/-- The variable whose level is the length of the outer scope, two binders in: the root. -/
theorem level_root : ∀ (y : BVar ((s,x),x) .var), level y = s.length → y = .there .here
  | .here, h => absurd h (Nat.succ_ne_self s.length)
  | .there .here, _ => rfl
  | .there (.there y), h => absurd h (Nat.ne_of_lt (PublicClaim.level_lt y))

/-- **What justification mode reads is true at `(ρ, z, g)`**, at the boundary of the root. -/
theorem jvalid_child_g {G : Ctx s} (q : Path (((s,x),x),x)) {ρ : Env M1 s} (hρ : Full ρ)
    {Δ' : SCl (s,x)} (hU : Upper (M := M1) s.length (econs ρ Vl.z) Δ')
    (N : Path ((s,x),x) → Label → Option (Ty ((s,x),x) × Ty ((s,x),x))) :
    JValid (M := M1) s.length (econs (econs ρ Vl.z) Vl.g)
      ((G.consSelf (TrrAt q)).consSelf (WrAt q)) (Δ'.cons N) where
  root := fun y hy => by
    rw [level_root y hy]
    exact (den_weaken (TrrAt q) (econs ρ Vl.z) Vl.g Vl.z).mpr (z_ok1 q ρ)
  lower := fun l _ _ _ _ _ _ => full_eval (full_zg hρ) l
  upper := upper_cons hU (Nat.le_succ s.length) Vl.g N

/-- Every declaration of a fitting tree of the stored literal has an upper bound that denotes all
values, at `(ρ, z, g)`. -/
theorem child_full_g {G : Ctx s} {q : Path (((s,x),x),x)} {ρ : Env M1 s} (hρ : Full ρ)
    {Δ' : SCl (s,x)} (hU : Upper (M := M1) s.length (econs ρ Vl.z) Δ') :
    ∀ {M' : STree (s,x)}, TreeTy s.length (G.consSelf (TrrAt q)) Δ' (WrAt q) dnr M' →
      ∀ f, f ∈ M'.flat → ∀ v, den (M := M1) f.2.U (econs (econs ρ Vl.z) Vl.g) v
  | _, .node (I := I) (kids := kids) hget _ _ hup hk, f, hf, v => by
      have hf' : f ∈ I.map (fun e => (([] : List Label), e))
          ++ STrees.flatWith (.var .here) kids := hf
      rcases List.mem_append.mp hf' with h | h
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        have hV := dnr_get_typ (hget e he)
        have hs := jsub_sound (hup e he) (econs (econs ρ Vl.z) Vl.g) (jvalid_child_g q hρ hU _) v
        apply hs
        rw [hV]
        exact full_zg hρ .here
      · exact (no_grandkids hk f h).elim

/-- The same for the children of the root, flattened at `(ρ, z)`. -/
theorem kids_full_g {G : Ctx s} {q : Path (((s,x),x),x)} {ρ : Env M1 s} (hρ : Full ρ)
    {Δ' : SCl (s,x)} (hU : Upper (M := M1) s.length (econs ρ Vl.z) Δ') :
    ∀ {ks : STrees (s,x)}, KidsTy s.length (G.consSelf (TrrAt q)) Δ' (drrAt q) ks →
      ∀ f, f ∈ STrees.flatWith (.var .here) ks → ∀ v, den (M := M1) f.2.U (econs ρ Vl.z) v
  | _, .nil, _, hf, _ => by cases hf
  | _, .cons (ks := ks) (b := b) (M := M') hk hb dt, f, hf, v => by
      have hf' : f ∈ STrees.flatWith (.var .here) ks
          ++ (STree.flat M').map (fun f => (b :: f.1, instDecl f.2 ((Path.var .here).sel b))) :=
        hf
      rcases List.mem_append.mp hf' with h | h
      · exact kids_full_g hρ hU hk f h v
      · obtain ⟨f', hf'', rfl⟩ := List.mem_map.mp h
        obtain ⟨rfl, rfl⟩ := drr_get_new hb
        exact (den_substPath f'.2.U ((Path.var .here).sel b) (econs ρ Vl.z) v).mpr
          (child_full_g hρ hU dt f' hf'' v)

/-- Every flattened declaration of a fitting tree of the enclosing literal has an upper bound
that denotes all values, at `(ρ, z)`. -/
theorem tree_flat_full_g {G : Ctx s} {Δ : SCl s} {q : Path (((s,x),x),x)} {ρ : Env M1 s}
    (hρ : Full ρ) (hΔ : SatCl ρ Δ) :
    ∀ {M : STree s}, TreeTy s.length G Δ (TrrAt q) (drrAt q) M →
      ∀ f, f ∈ M.flat → ∀ v, den (M := M1) f.2.U (econs ρ Vl.z) v
  | _, .node (I := I) (kids := kids) hget _ _ _ hk, f, hf, v => by
      have hf' : f ∈ I.map (fun e => (([] : List Label), e))
          ++ STrees.flatWith (.var .here) kids := hf
      rcases List.mem_append.mp hf' with h | h
      · obtain ⟨e, he, _⟩ := List.mem_map.mp h
        exact (drr_get_typ (hget e he)).elim
      · exact kids_full_g hρ
          (upper_cons (upper_of_satCl hΔ s.length) (Nat.le_refl s.length) Vl.z _) hk f h v

/-- **The claims of every fitting tree are true at `(ρ, z)`**, with the outer claims. -/
theorem tree_satCl_g {G : Ctx s} {Δ : SCl s} {q : Path (((s,x),x),x)} {ρ : Env M1 s}
    (hρ : Full ρ) (hΔ : SatCl ρ Δ) {M : STree s}
    (dt : TreeTy s.length G Δ (TrrAt q) (drrAt q) M) :
    SatCl (M := M1) (econs ρ Vl.z) (Δ.cons (claims M.flat)) :=
  satCl_cons hΔ Vl.z _ (fun l A L U h => by
    obtain ⟨f, hf, _, rfl⟩ := claims_mem _ l A L U h
    exact ⟨fun _ _ => full_eval (full_z hρ) l, fun v _ => tree_flat_full_g hρ hΔ dt f hf v⟩)

/-! ## The two rules for the stored literal -/

/-- **The rule under a fresh self has no premise**, in a claim environment lifted from one that
is true at `(ρ, z)`. -/
theorem no_fresh_g {G : Ctx s} {q : Path (((s,x),x),x)} {ρ : Env M1 s} (hG : Sat ρ G)
    {Δ : SCl (s,x)} (hΔ : SatCl (M := M1) (econs ρ Vl.z) Δ)
    (d : SDefs ((G.consSelf (TrrAt q)).consSelf (WrAt q)) Δ.lift (.var .here) dnr (WrAt q)) :
    False := by
  cases d with
  | ty_defs_cons d₁ _ _ =>
    cases d₁ with
    | ty_defs_cons _ df _ =>
      cases df with
      | ty_def_all t =>
        have h := lam_id_sound (M := M1) Vl.i app_i t _ rfl (econs (econs ρ Vl.z) Vl.w)
          (sat_consSelf (sat_consSelf hG (z_ok1 q ρ)) (w_ok1 q (econs ρ Vl.z)))
          (satCl_lift hΔ Vl.w)
        have h' : Vl.w ≠ Vl.w := h Vl.o Vl.o (fun e => nomatch e) ⟨rfl, rfl⟩
        exact h' rfl

/-- **The opened rule has no premise**, when the path of the method `a`, after the opening, does
not have the value `g` in the second model. -/
theorem no_opened_g {G : Ctx s} {q : Path (((s,x),x),x)} {σ : Env M2 s} (hG : Sat σ G)
    (hq : ∀ a : Vl, eval (econs (econs σ Vl.z) a) (q.subst (PathSubst.one zg).lift) ≠ Vl.g)
    (dp : DefsTy (G.consSelf (TrrAt q)) zg (dnr.substPath zg) ((WrAt q).substPath zg)) :
    False := by
  have d : SDefs (G.consSelf (TrrAt q)) SCl.empty zg dnO
      (WoAt (q.subst (PathSubst.one zg).lift)) := embedDefs dp SCl.empty
  cases d with
  | ty_defs_cons _ da _ =>
    cases da with
    | ty_def_all t =>
      have h := lam_id_sound (M := M2) Vl.i app_i t _ rfl (econs σ Vl.z)
        (sat_consSelf hG (z_ok2g q σ)) (satCl_empty _)
      exact hq Vl.o (h Vl.o Vl.o trivial ⟨rfl, rfl⟩)

/-- The definitions of the enclosing literal have no derivation under its self. -/
theorem no_root_defs_g {G : Ctx s} {q : Path (((s,x),x),x)} {ρ : Env M1 s} (hG : Sat ρ G)
    {σ : Env M2 s} (hG2 : Sat σ G)
    (hq : ∀ a : Vl, eval (econs (econs σ Vl.z) a) (q.subst (PathSubst.one zg).lift) ≠ Vl.g)
    {Δ : SCl (s,x)} (hΔ : SatCl (M := M1) (econs ρ Vl.z) Δ)
    (d : SDefs (G.consSelf (TrrAt q)) Δ (.var .here) (drrAt q) (TrrAt q)) : False := by
  cases d with
  | ty_defs_one dd =>
    cases dd with
    | ty_def_new _ dp => exact no_opened_g hG2 hq dp
    | ty_def_new_fresh _ df => exact no_fresh_g hG hΔ df

/-- **The reverse literal has no typing, at any type**, in a context and claim environment for
which the two environments exist. -/
theorem rev_gen {G : Ctx s} {Δ : SCl s} {q : Path (((s,x),x),x)} {ρ : Env M1 s} (hρ : Full ρ)
    (hG : Sat ρ G) (hΔ : SatCl ρ Δ) {σ : Env M2 s} (hG2 : Sat σ G)
    (hq : ∀ a : Vl, eval (econs (econs σ Vl.z) a) (q.subst (PathSubst.one zg).lift) ≠ Vl.g)
    (T : Ty s) : ¬ Nonempty (STy G Δ (.val (.new (TrrAt q) (drrAt q))) T) := fun ⟨d⟩ => by
  rcases lit_inv d (TrrAt q) (drrAt q) rfl with ⟨⟨dd⟩⟩ | ⟨M, ⟨dd⟩, ⟨dt⟩⟩
  · exact no_root_defs_g hG hG2 hq (satCl_lift hΔ Vl.z) dd
  · exact no_root_defs_g hG hG2 hq (tree_satCl_g hρ hΔ dt) dd

end ReachSubst

import RelBounds.Family
import RelBounds.Instances

/-!
# Relative seal bounds at a directly stored nested literal (GDOT-24, new)

A construction over the accepted source rules.  No rule is added, and no definition of an
accepted project is changed.  `Shape`, `Vof`, `Eof`, `defsOf`, `treeOf`, `lower_fits`,
`defs_typed`, `PubBody`, `PubL` are those of `RelBounds/Family.lean`.

**The family.**  For a shape `F` and **any type `R` of the outer scope `s`**, with `z` the self
of the outer literal and `w` the self of the literal stored at its field `n`:

```text
V(w)      = F(w.B, R)                                     Vof F R↑        : Ty ((s,x),x)
E(w)      = {B : V(w)..V(w)} ∧ {k : ∀(v : w.B) w.B}        Eof F R↑        : Ty ((s,x),x)
wrap F R  = ν(z : {n : μ(w. E(w))}) {                      wrap F R        : Tm s
              n = ν(w : E(w)) { B = V(w); k = λ(v : w.B). v } }
tree      = no declaration at z; at the field n:  B : R..⊤ as V(w)       wtree F R : STree s
```

`R` is weakened once under `z` (`R↑ = R.weaken : Ty (s,x)`) and once more under `w`
(`R↑↑ : Ty ((s,x),x)`).  The nested literal is `litOf F R↑` of GDOT-23, **stored directly** as the
definition of the field `n`: `ndefs F R = { n = ν(w : Eof F R↑) (defsOf F R↑) }`.  Its tree is
`treeOf F R↑`, as the child at `n`.  The labels are `B`, `k` of `RelBounds` and the term label `n`
(`LocSeals.Witness.ln`), distinct from `k`.

* `node_fits`: the root node of GDOT-23, **at any level** `n`.  Its lower obligation is
  `lower_fits`, by recursion on the shape, from the node's own claim: the suspended injection at
  the node's self, reflexivity, `⊤`, intersection.  No rule of justification mode that reads a
  variable or fetches a claim is used, so the level is not used either.
* `wtree_fits`: **the tree fits `wrap F R`, for every shape, every `R`, every outer context and
  every claim environment**, at the level `s.length` of the outer scope, which is the level of
  the outer self `z`.  The child is `node_fits` at that same level.  The nested self `w` has the
  level `s.length + 1` (`nested_self_level`): it is not the allocation root, and nothing reads it.
* `ndefs_typed`: the definitions of the outer literal, in any context and claim environment of
  the scope under `z`, by `ty_def_new_fresh`; the nested literal is typed under its own fresh
  self, which has no claim.  `ndefs_actual` is the instance that the rule `ty_new_pub` asks for.
* `wtree_flat`, `nested_claim`, `claims_only`, `root_no_claim`: the flattened tree has one entry,
  at the fields `[n]`; **the one claim of the tree is at the path `x.n`, label `B`, with the
  bounds `R..⊤`**; there is no claim at `x` itself.  `anchor_decl`: the declaration at the
  anchor, `B : R..⊤ as F(x.n.B, R)`.
* `PubN L = μ(z. {n : μ(w. {B : L..⊤} ∧ {k : ∀(v : w.B) w.B})})`, for a type `L` of the outer
  scope.  `alloc_n_pub`: **the third premise of `ty_new_pub`**: the allocation variable `x`, at
  the precise type, with the claim at `x.n`, has the type `PubN L`, from

  ```text
  hLR : SSub (G, x : μ(z. {n : μ(w. E(w))})) (Δ, claims of the tree at x) L↑ R↑
  ```

  an ordinary subtyping derivation **in the environment of the outer literal's allocation
  variable**.  It is not a derivation in the outer `G; Δ`; no weakening of ordinary subtyping is
  proved or used.  The proof: the claim `x.n.B : R..⊤`, widened to `L..⊤` by the hypothesis; the
  method from the precise type of `x.n`; folding at `x.n`; the field; folding at `x`.
* `wrap_pub`: **`wrap F R` has the ordinary type `PubN L`**, by `ty_new_pub`.
  `wrap_tree_src`: at its precise type.
* `pubn_k`, `pubn_lower`, `client_n`: **a client**: with `o : PubN L` and an argument `q : L`,
  the call `o.n.k(q)` is typed at `o.n.B`, in any claim environment: no claim at `o` or at `o.n`
  is used.  The client has `L <: o.n.B` and the method at `∀(v : o.n.B) o.n.B`.
* `wrap_pub_adm`: a closed instance is admissible, by the accepted elaboration.

**Scope.**  One nested field; one declaration at it; the upper bound `⊤`; the shapes of GDOT-23.
-/

namespace NestedRel

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open CoPDotProbe (PRel Conv)
open CoPDotAnn (ATm)
open CoPDotEval (SealTab)
open SealStore (Adm)
open SealSource
open LocSeals.Witness (ln)
open PublicClaim.Control (LB lk)
open ResultInterface.Source (single)
open RelBounds

/-! ## The node of GDOT-23 at any level -/

/-- **The relative node fits at any level `n`.**  The proof is that of `RelBounds.tree_fits`; the
level does not occur in it. -/
def node_fits {s : Sig} (n : Nat) (f : Shape) (R : Ty s) (G : Ctx s) (Δ : SCl s) :
    TreeTy n G Δ (Eof f R) (defsOf f R) (treeOf f R) :=
  .node (fun e he => by cases List.mem_singleton.mp he; rfl)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
    (single (lower_fits (own_claim Δ f R) f))
    (single .top) .nil

/-- A shape under a path substitution. -/
theorem shape_subst {t u : Sig} (σ : PathSubst t u) (X R : Ty t) :
    (f : Shape) → (f.ty X R).subst σ = f.ty (X.subst σ) (R.subst σ)
  | .self => rfl
  | .rel => rfl
  | .top => rfl
  | .and f g => by
      show Ty.and ((f.ty X R).subst σ) ((g.ty X R).subst σ) = _
      rw [shape_subst σ X R f, shape_subst σ X R g]; rfl

/-- A derivation at an equal type. -/
def retype {t : Sig} {G : Ctx t} {Δ : SCl t} {u : Tm t} {T U : Ty t} (e : T = U)
    (h : STy G Δ u T) : STy G Δ u U := e ▸ h

variable {s : Sig}

/-! ## The family -/

/-- `z.n`, under the outer self; `x.n`, at the allocation variable. -/
abbrev zn : Path (s,x) := (Path.var .here).sel ln

/-- `{n : μ(w. E(w))}`, under the outer self. -/
abbrev NTy (f : Shape) (R : Ty s) : Ty (s,x) := .rcd (.trm ln (.mu (Eof f R.weaken)))

/-- **The nested literal**, under the outer self: the literal of GDOT-23 at `R↑`. -/
abbrev innerVal (f : Shape) (R : Ty s) : Val (s,x) := .new (Eof f R.weaken) (defsOf f R.weaken)

/-- `{ n = ν(w : E(w)) { B = V(w); k = λ(v : w.B). v } }`: the nested literal is the definition
of the field. -/
abbrev ndefs (f : Shape) (R : Ty s) : Defs (s,x) := .cons .nil (.trm ln (.defv (innerVal f R)))

abbrev wrapVal (f : Shape) (R : Ty s) : Val s := .new (NTy f R) (ndefs f R)

/-- **The literal** `wrap F R`. -/
abbrev wrap (f : Shape) (R : Ty s) : Tm s := .val (wrapVal f R)

/-- **The tree**: no declaration at the root; at the field `n`, the relative tree of GDOT-23:
`B : R..⊤ as V(w)`. -/
abbrev wtree (f : Shape) (R : Ty s) : STree s := .node [] (.cons .nil ln (treeOf f R.weaken))

/-- The field `n` holds the nested literal, directly. -/
theorem field_def (f : Shape) (R : Ty s) :
    (ndefs f R).get ln = some (.trm ln (.defv (.new (Eof f R.weaken) (defsOf f R.weaken)))) := rfl

/-- The method of the nested literal has the parameter annotation `w.B`. -/
theorem method_def (f : Shape) (R : Ty s) :
    (defsOf f R.weaken).get lk =
      some (.trm lk (.defv (.lam (.sel (.var .here) LB) (.path (.var .here))))) := rfl

/-! ## The tree fits -/

/-- The level of the outer self is the level of the scope; **the nested self is one above**, so
it is not the allocation root of the tree judgment at `s.length`. -/
theorem nested_self_level :
    level (BVar.here : BVar (s,x) .var) = s.length ∧
      level (BVar.here : BVar ((s,x),x) .var) = s.length + 1 := ⟨rfl, rfl⟩

/-- **The tree fits**, for every shape, outer type, context and claim environment, at the level
of the outer scope throughout. -/
def wtree_fits (f : Shape) (R : Ty s) (G : Ctx s) (Δ : SCl s) :
    TreeTy s.length G Δ (NTy f R) (ndefs f R) (wtree f R) :=
  .node (fun _ h => nomatch h)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (.cons .nil rfl (node_fits s.length f R.weaken _ _))

/-! ## The definitions -/

/-- The precise type of the nested literal has tight bounds. -/
theorem inner_tight {t : Sig} (f : Shape) (R : Ty t) : (Ty.mu (Eof f R)).tight = true := by
  simp [Ty.tight, Dec.tight]

/-- **The definitions of the outer literal are typed**, in any context and claim environment of
the scope under its self.  The nested literal is typed under its own fresh self, with no claim
there (`ty_def_new_fresh`). -/
def ndefs_typed (f : Shape) (R : Ty s) (G : Ctx (s,x)) (Δ : SCl (s,x)) :
    SDefs G Δ (.var .here) (ndefs f R) (NTy f R) :=
  .ty_defs_one (.ty_def_new_fresh (inner_tight f R.weaken) (defs_typed f R.weaken _ _))

/-- The instance that `ty_new_pub` asks for: under the outer self at the precise type, with the
claims of the tree. -/
def ndefs_actual (f : Shape) (R : Ty s) (G : Ctx s) (Δ : SCl s) :
    SDefs (G.consSelf (NTy f R)) (Δ.cons (claims (wtree f R).flat)) (.var .here) (ndefs f R)
      (NTy f R) :=
  ndefs_typed f R _ _

/-! ## Flattening and the claim at the nested anchor -/

/-- **The flattened tree has one entry**, at the fields `[n]`: the declaration of the nested
node, with the nested self replaced by `z.n`. -/
theorem wtree_flat (f : Shape) (R : Ty s) :
    (wtree f R).flat =
      [([ln], instDecl ⟨LB, Vof f R.weaken, R.weaken.weaken, .top⟩ zn)] := rfl

/-- **The declaration at the anchor**: `B : R..⊤ as F(z.n.B, R)`. -/
theorem anchor_decl (f : Shape) (R : Ty s) :
    instDecl ⟨LB, Vof f R.weaken, R.weaken.weaken, .top⟩ (zn (s := s)) =
      ⟨LB, f.ty (.sel zn LB) R.weaken, R.weaken, .top⟩ := by
  show SDecl.mk LB ((f.ty zB R.weaken.weaken).subst (PathSubst.one zn))
      (R.weaken.weaken.substPath zn) .top = _
  rw [shape_subst, Ty.weaken_substPath]
  show SDecl.mk LB (f.ty (.sel zn LB) (R.weaken.weaken.substPath zn)) _ _ = _
  rw [Ty.weaken_substPath]

/-- **The claim of the tree, at the nested anchor**: `x.n.B : R..⊤`. -/
theorem nested_claim (Δ : SCl s) (f : Shape) (R : Ty s) :
    (Δ.cons (claims (wtree f R).flat)) zn LB = some (R.weaken, .top) := by
  show some (R.weaken.weaken.substPath zn, Ty.top) = _
  rw [Ty.weaken_substPath]

/-- **It is the only claim of the tree.** -/
theorem claims_only (f : Shape) (R : Ty s) {l : Path (s,x)} {A : Label}
    {b : Ty (s,x) × Ty (s,x)} (h : claims (wtree f R).flat l A = some b) :
    l = zn ∧ A = LB ∧ b = (R.weaken, .top) := by
  have h' : (if zn = l ∧ LB = A then some (R.weaken.weaken.substPath zn, Ty.top) else none)
      = some b := h
  by_cases hc : zn = l ∧ LB = A
  · rw [if_pos hc, Ty.weaken_substPath] at h'
    exact ⟨hc.1.symm, hc.2.symm, (Option.some.inj h').symm⟩
  · rw [if_neg hc] at h'
    exact nomatch h'

/-- There is no claim at the allocation variable itself. -/
theorem root_no_claim (Δ : SCl s) (f : Shape) (R : Ty s) (A : Label) :
    (Δ.cons (claims (wtree f R).flat)) (.var .here) A = none := by
  cases hb : (Δ.cons (claims (wtree f R).flat)) (.var .here) A with
  | none => rfl
  | some b => exact nomatch (claims_only f R (l := .var .here) hb).1

/-! ## The public type -/

/-- `{n : μ(w. {B : L..⊤} ∧ {k : ∀(v : w.B) w.B})}`, under the outer self. -/
abbrev PubNBody (L : Ty s) : Ty (s,x) := .rcd (.trm ln (PubL L.weaken))

/-- **The public type**: `μ(z. {n : μ(w. {B : L..⊤} ∧ {k : ∀(v : w.B) w.B})})`. -/
abbrev PubN (L : Ty s) : Ty s := .mu (PubNBody L)

/-- `{k : ∀(v : p.B) p.B}`, at a path. -/
abbrev kAt {t : Sig} (p : Path t) : Ty t :=
  .rcd (.trm lk (.all (.sel p LB) (.sel (p.rename Rename.succ) LB)))

theorem kTy_open {t : Sig} (p : Path t) : (kTy (s := t)).substPath p = kAt p := rfl

/-- The public body opened at a path: `{B : L..⊤} ∧ {k : ∀(v : p.B) p.B}`. -/
theorem pubBody_open {t : Sig} (L : Ty t) (p : Path t) :
    (PubBody L).substPath p = .and (.rcd (.typ LB L .top)) (kAt p) := by
  show Ty.and (.rcd (.typ LB (L.weaken.substPath p) .top)) (kAt p) = _
  rw [Ty.weaken_substPath]

/-- The allocation variable at its opened precise type, and its field. -/
def alloc_n (f : Shape) (R : Ty s) (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons (.mu (NTy f R))) Δ (.path zn) (.mu (Eof f R.weaken)) :=
  have h : STy (G.cons (.mu (NTy f R))) Δ (.path (.var .here))
      (((NTy f R).rename (Rename.succ (k := .var)).lift).substPath (.var .here)) :=
    .ty_rec_elim (T := (NTy f R).rename (Rename.succ (k := .var)).lift) (.ty_var rfl)
  .ty_new_elim (retype (open_lift (NTy f R)) h)

/-- `x.n` at `{k : ∀(v : x.n.B) x.n.B}`, from its precise type. -/
def alloc_nk (f : Shape) (R : Ty s) (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons (.mu (NTy f R))) Δ (.path zn) (kAt zn) :=
  have h : STy (G.cons (.mu (NTy f R))) Δ (.path zn)
      (.and ((Ty.rcd (.typ LB (Vof f R.weaken) (Vof f R.weaken))).substPath zn) (kAt zn)) :=
    .ty_rec_elim (T := Eof f R.weaken) (alloc_n f R G Δ)
  .ty_sub h .subtyp_and12

/-- **The third premise**: the allocation variable of the outer literal at the public type, from
`L <: R` in its environment.  The claim `x.n.B : R..⊤` is widened to `L..⊤`. -/
def alloc_n_pub (f : Shape) (R L : Ty s) (G : Ctx s) (Δ : SCl s)
    (hLR : SSub (G.cons (.mu (NTy f R))) (Δ.cons (claims (wtree f R).flat)) L.weaken R.weaken) :
    STy (G.cons (.mu (NTy f R))) (Δ.cons (claims (wtree f R).flat)) (.path (.var .here))
      (PubN L).weaken :=
  have hB : STy (G.cons (.mu (NTy f R))) (Δ.cons (claims (wtree f R).flat)) (.path zn)
      (.rcd (.typ LB L.weaken .top)) :=
    .ty_sub (.ty_claim (L := R.weaken) (U := .top) (nested_claim Δ f R))
      (.subtyp_typ hLR .subtyp_refl)
  have hb : STy (G.cons (.mu (NTy f R))) (Δ.cons (claims (wtree f R).flat)) (.path zn)
      (.and (.rcd (.typ LB L.weaken .top)) (kAt zn)) :=
    .ty_and_intro hB (alloc_nk f R G _)
  have hb' : STy (G.cons (.mu (NTy f R))) (Δ.cons (claims (wtree f R).flat)) (.path zn)
      ((PubBody L.weaken).substPath zn) :=
    retype (pubBody_open L.weaken zn).symm hb
  have hn : STy (G.cons (.mu (NTy f R))) (Δ.cons (claims (wtree f R).flat)) (.path (.var .here))
      (PubNBody L) :=
    .ty_rcd_intro (.ty_rec_intro (T := PubBody L.weaken) hb')
  .ty_rec_intro (T := (PubNBody L).rename (Rename.succ (k := .var)).lift)
    (retype (open_lift (PubNBody L)).symm hn)

/-- **`wrap F R` at the public type `PubN L`**, by `ty_new_pub` with the tree at the nested
field, from an ordinary proof of `L <: R` in the environment of the allocation variable. -/
def wrap_pub (f : Shape) (R L : Ty s) (G : Ctx s) (Δ : SCl s)
    (hLR : SSub (G.cons (.mu (NTy f R))) (Δ.cons (claims (wtree f R).flat)) L.weaken R.weaken) :
    STy G Δ (wrap f R) (PubN L) :=
  .ty_new_pub (wtree f R) (ndefs_actual f R G Δ) (wtree_fits f R G Δ) (alloc_n_pub f R L G Δ hLR)

/-- At its precise type, with the tree: the derived rule of GDOT-18. -/
def wrap_tree_src (f : Shape) (R : Ty s) (G : Ctx s) (Δ : SCl s) :
    STy G Δ (wrap f R) (.mu (NTy f R)) :=
  .ty_new_tree (wtree f R) (ndefs_actual f R G Δ) (wtree_fits f R G Δ)

/-! ## A client of the public type -/

section
variable (L : Ty s) (G : Ctx s) (Δ : SCl (s,x))

/-- The opened public type of a variable declared at `PubN L`. -/
def pubn_open : STy (G.cons (PubN L)) Δ (.path (.var .here)) (PubNBody L) :=
  have h : STy (G.cons (PubN L)) Δ (.path (.var .here))
      (((PubNBody L).rename (Rename.succ (k := .var)).lift).substPath (.var .here)) :=
    .ty_rec_elim (T := (PubNBody L).rename (Rename.succ (k := .var)).lift) (.ty_var rfl)
  retype (open_lift (PubNBody L)) h

/-- `o.n` at `{B : L..⊤} ∧ {k : ∀(v : o.n.B) o.n.B}`. -/
def pubn_body : STy (G.cons (PubN L)) Δ (.path zn) (.and (.rcd (.typ LB L.weaken .top)) (kAt zn)) :=
  have h : STy (G.cons (PubN L)) Δ (.path zn) ((PubBody L.weaken).substPath zn) :=
    .ty_rec_elim (T := PubBody L.weaken) (.ty_new_elim (pubn_open L G Δ))
  retype (pubBody_open L.weaken zn) h

/-- `o.n.k` at `∀(v : o.n.B) o.n.B`. -/
def pubn_k : STy (G.cons (PubN L)) Δ (.path (zn.sel lk))
    (.all (.sel zn LB) (.sel ((Path.var (.there .here)).sel ln) LB)) :=
  .ty_new_elim (.ty_sub (pubn_body L G Δ) .subtyp_and12)

/-- The public lower bound: `L <: o.n.B`. -/
def pubn_lower : SSub (G.cons (PubN L)) Δ L.weaken (.sel zn LB) :=
  .subtyp_sel2 (T := .top) (.ty_sub (pubn_body L G Δ) .subtyp_and11)

/-- **A client**: `o.n.k(q)` for an argument `q : L`, at `o.n.B`, in any claim environment.  The
method parameter is `w.B`. -/
def client_n {q : Path (s,x)} (hq : STy (G.cons (PubN L)) Δ (.path q) L.weaken) :
    STy (G.cons (PubN L)) Δ (.app (zn.sel lk) q) (.sel zn LB) :=
  .ty_all_elim (S := .sel zn LB) (T := .sel ((Path.var (.there .here)).sel ln) LB)
    (pubn_k L G Δ) (.ty_sub hq (pubn_lower L G Δ))

end

/-! ## Admissibility of a closed instance -/

/-- **A closed `wrap F R` at its public type is admissible**, with exact erasure, by the accepted
elaboration. -/
theorem wrap_pub_adm (f : Shape) (R L : Ty ([] : Sig))
    (hLR : SSub (Ctx.nil.cons (.mu (NTy f R))) (SCl.empty.cons (claims (wtree f R).flat))
      L.weaken R.weaken) :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a (PubN L) ∧ a.erase = wrap f R :=
  source_adm (wrap_pub f R L .nil SCl.empty hLR)

end NestedRel

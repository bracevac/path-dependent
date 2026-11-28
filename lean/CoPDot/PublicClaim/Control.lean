import PublicClaim.Model
import ResultSource.Candidate
import ResultSource.Lifted

/-!
# The control: a downstream literal whose member is the older abstract type (GDOT-22, new)

`o` is the newest variable of the scope and stands for the candidate.  The downstream code, the
same term in every environment:

```text
D(z)   = {B : o.n.A..o.n.A} ∧ {k : ∀(v : z.B) z.B}
b      = ν(z : D(z)) { B = o.n.A; k = λ(v : z.B). v }
down   = let b = (that literal) in b.k(o.n)
```

Two producers of `o`, two closed programs:

```text
ret_down    = let g = λ(u : ⊤). cand in let o = g(g) in down       o : Public,        no claim at o.n
direct_down = let o = cand in down                                o : μ(z. {n : …}), claim o.n.A : ⊤..⊤
```

They are different programs with the same downstream code.

**The proposed tree** for `b`: `MB`, the declaration `B : ⊤..⊤ as o.n.A` at the root.  Its lower
obligation in justification mode, at the level of the self of `b`, is `⊤ <: o.n.A`.

* **With the older claim** (`tree_with_claim`): the obligation is the suspended injection at the
  anchor `o.n` (`J-Inj`), and the tree fits.  `down_tree_src`: the downstream code typed with the
  tree; its client uses the claim `b.B : ⊤..⊤`.  `direct_down_src`, for the direct-`let` program.
* **Without it** (`no_lower_claim_free`): **in a claim-free environment the sequent `⊤ <: o.n.A`
  has no derivation in justification mode**, at the level of the self of `b`, in the context
  where that self is declared at `D(z)`, with the tree's own claim.  A theorem about every
  derivation, by the model of `PublicClaim/Model.lean` with `o.n.A` interpreted as the empty set
  and every other selection as all paths (`ρ₀`, `valid_claim_free`).  So
  `tree_rejected_claim_free`: the tree `MB` fits no derivation of `TreeTy` there.

**This is not a separation of programs.**

* `ret_down_src`: **the program with the returned producer is typed, at `⊤`, with no tree for
  `b`.**  The literal `b` is an ordinary literal: its member `B = o.n.A` has the precise bounds
  `o.n.A..o.n.A`, and the client composes them with the public lower bound of `o.n.A`:
  `o.n : ⊤ <: o.n.A <: b.B`, in ordinary mode, where `o : Public` is read as a variable.  The
  method parameter is `z.B`, unchanged.  `ret_down_adm`, `ret_down_safety`, `ret_down_lift`.
* `tree_rel`: a tree that fits without the older claim: `B : o.n.A..⊤`.  Its lower obligation is
  reflexivity.

The local limit is about which evidence a seal justification may use.  The stored candidate has
a seal at `o.n` in both programs; the claim-free environment has no entry for it, and
justification mode does not read the variable `o`.
-/

namespace PublicClaim.Control

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Conf Reds NormForm PathSafe)
open CoPDotProbe (PRel Conv)
open CoPDotAnn (ATm)
open CoPDotEval (SealTab)
open CoPDotMach
open SealStore (Adm)
open SealSource
open LocSeals.Witness (LA lm ln C1 To)
open NestedValues.Interface (S0 S1 S2 g1)
open ResultCore.Candidate (Cp Tp Public SafeAt)
open ResultInterface.Source (Mc cand_defs cand_tree single)
open ResultSource.Candidate (cand fun_src call_src)

abbrev LB : Label := .typ 1
abbrev lk : Label := .trm 2

/-! ## The downstream code -/

/-- `o.n`, with `o` the newest variable; and under one and two more binders. -/
abbrev on1 {s : Sig} : Path (s,x) := (Path.var .here).sel ln
abbrev on2 {s : Sig} : Path ((s,x),x) := (Path.var (.there .here)).sel ln
abbrev on3 {s : Sig} : Path (((s,x),x),x) := (Path.var (.there (.there .here))).sel ln

/-- `{B : q.A..q.A} ∧ {k : ∀(v : z.B) z.B}`, under the self `z`, for the path `q` of `o.n`. -/
abbrev Dof {t : Sig} (q : Path (t,x)) : Ty (t,x) :=
  .and (.rcd (.typ LB (.sel q LA) (.sel q LA)))
    (.rcd (.trm lk (.all (.sel (.var .here) LB) (.sel (.var (.there .here)) LB))))

/-- `D(z)`, under `o` and `z`. -/
abbrev Dz {s : Sig} : Ty ((s,x),x) := Dof on2

/-- `{ B = o.n.A; k = λ(v : z.B). v }`. -/
abbrev bDefs {s : Sig} : Defs ((s,x),x) :=
  .cons (.cons .nil (.typ LB (.sel on2 LA)))
    (.trm lk (.defv (.lam (.sel (.var .here) LB) (.path (.var .here)))))

abbrev blit {s : Sig} : Tm (s,x) := .val (.new Dz bDefs)

/-- `b.k(o.n)`, under `o` and `b`. -/
abbrev client {s : Sig} : Tm ((s,x),x) := .app ((Path.var .here).sel lk) on2

/-- **The downstream code**: `let b = ν(z : D(z)) {…} in b.k(o.n)`. -/
abbrev down {s : Sig} : Tm (s,x) := .lett blit client

/-- **The proposed tree**: `B : ⊤..⊤ as o.n.A`, at the root of `b`. -/
abbrev MB {s : Sig} : STree (s,x) := .node [⟨LB, .sel on2 LA, .top, .top⟩] .nil

/-- A tree with bounds relative to the older type: `B : o.n.A..⊤ as o.n.A`. -/
abbrev MBrel {s : Sig} : STree (s,x) := .node [⟨LB, .sel on2 LA, .sel on2 LA, .top⟩] .nil

/-! ## Typing of the downstream code -/

section
variable {s : Sig}

/-- The definitions of `b`, in any context and claim environment. -/
def b_defs (G : Ctx ((s,x),x)) (Δ : SCl ((s,x),x)) : SDefs G Δ (.var .here) bDefs Dz :=
  .ty_defs_cons (.ty_defs_one .ty_def_typ) (.ty_def_all (.ty_all_intro (.ty_var rfl))) rfl

/-- `b` as an ordinary literal, at its precise type. -/
def blit_src (G : Ctx (s,x)) (Δ : SCl (s,x)) : STy G Δ blit (.mu Dz) :=
  .ty_new_intro (b_defs _ _)

/-- `b.k` at `∀(v : b.B) b.B`, from the precise type of `b`. -/
def bk_src (G : Ctx (s,x)) (Δ : SCl ((s,x),x)) :
    STy (G.cons (.mu Dz)) Δ (.path ((Path.var .here).sel lk))
      (.all (.sel (.var .here) LB) (.sel (.var (.there .here)) LB)) :=
  .ty_new_elim (.ty_sub (.ty_rec_elim (T := Dof on3) (.ty_var rfl)) .subtyp_and12)

/-- `b` at `{B : o.n.A..o.n.A}`, from its precise type. -/
def bB_src (G : Ctx (s,x)) (Δ : SCl ((s,x),x)) :
    STy (G.cons (.mu Dz)) Δ (.path (.var .here)) (.rcd (.typ LB (.sel on2 LA) (.sel on2 LA))) :=
  .ty_sub (.ty_rec_elim (T := Dof on3) (.ty_var rfl)) .subtyp_and11

/-- **The client without a claim at `b`**, from two facts about `o.n` in its context: `o.n` has a
type, and `o.n` has the member `A` with the lower bound `⊤`.  Then
`o.n : ⊤ <: o.n.A <: b.B`. -/
def client_src {G : Ctx (s,x)} {Δ : SCl ((s,x),x)} {T₀ U₀ : Ty ((s,x),x)}
    (hn : STy (G.cons (.mu Dz)) Δ (.path on2) T₀)
    (hf : STy (G.cons (.mu Dz)) Δ (.path on2) (.rcd (.typ LA .top U₀))) :
    STy (G.cons (.mu Dz)) Δ client (.sel (.var .here) LB) :=
  .ty_all_elim (S := .sel (.var .here) LB) (T := .sel (.var (.there .here)) LB) (bk_src G Δ)
    (.ty_sub (.ty_sub (.ty_sub hn .subtyp_top) (.subtyp_sel2 hf)) (.subtyp_sel2 (bB_src G Δ)))

/-- **The downstream code with `b` an ordinary literal**, from the two facts. -/
def down_src {G : Ctx (s,x)} {Δ : SCl (s,x)} {T₀ U₀ : Ty ((s,x),x)}
    (hn : STy (G.cons (.mu Dz)) Δ.lift (.path on2) T₀)
    (hf : STy (G.cons (.mu Dz)) Δ.lift (.path on2) (.rcd (.typ LA .top U₀))) :
    STy G Δ down .top :=
  .ty_let (blit_src G Δ) (.ty_sub (client_src hn hf) .subtyp_top)

end

/-! ## The two facts, with `o : Public` -/

section
variable {s : Sig} (G : Ctx s) (Δ : SCl ((s,x),x))

/-- `o.n` at the public type of the nested object, under one more binder. -/
def on_pub2 (X : Ty (s,x)) : STy ((G.cons Public).cons X) Δ (.path on2) (.mu Cp) :=
  .ty_new_elim (.ty_rec_elim (T := Tp) (.ty_var rfl))

/-- The public member: `o.n : {A : ⊤..⊤}`. -/
def fact_pub (X : Ty (s,x)) :
    STy ((G.cons Public).cons X) Δ (.path on2) (.rcd (.typ LA .top .top)) :=
  .ty_sub (.ty_rec_elim (T := Cp) (on_pub2 G Δ X)) .subtyp_and11

end

/-! ## With the older claim: the proposed tree fits -/

section
variable {s : Sig}

/-- The older claim, under the self of the downstream literal. -/
theorem claim_lift {Δ : SCl (s,x)} (h : Δ on1 LA = some (.top, .top))
    (N : Path ((s,x),x) → Label → Option (Ty ((s,x),x) × Ty ((s,x),x))) :
    (Δ.cons N) on2 LA = some (.top, .top) := by
  show (Δ on1 LA).map (fun b => (b.1.weaken, b.2.weaken)) = some (.top, .top)
  rw [h]
  rfl

/-- **With the claim `o.n.A : ⊤..⊤` the proposed tree fits**: the lower obligation `⊤ <: o.n.A`
is the suspended injection at the older anchor. -/
def tree_with_claim (G : Ctx (s,x)) {Δ : SCl (s,x)} (h : Δ on1 LA = some (.top, .top)) :
    TreeTy (s,x).length G Δ Dz bDefs MB :=
  .node (fun e he => by cases List.mem_singleton.mp he; rfl)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
    (single (.inj (l := on2) (A := LA) (L := .top) (U := .top) (claim_lift h _)))
    (single .top) .nil

/-- **The downstream code with the proposed tree**, when the older claim is there.  The client
uses the claim of `b`: `o.n : ⊤ <: b.B`. -/
def down_tree_src (G : Ctx (s,x)) {Δ : SCl (s,x)} (h : Δ on1 LA = some (.top, .top))
    {T₀ : Ty ((s,x),x)}
    (hn : STy (G.cons (.mu Dz)) (Δ.cons (claims (MB (s := s)).flat)) (.path on2) T₀) :
    STy G Δ down .top :=
  .ty_let_tree (T := Dz) (U := .top) MB (b_defs _ _) (tree_with_claim G h)
    (.ty_sub
      (.ty_all_elim (S := .sel (.var .here) LB) (T := .sel (.var (.there .here)) LB)
        (bk_src G _)
        (.ty_sub (.ty_sub hn .subtyp_top)
          (.subtyp_sel2 (.ty_claim (l := .var .here) (A := LB) (L := .top) (U := .top) rfl))))
      .subtyp_top)

/-- A tree that needs no older claim: `B : o.n.A..⊤`.  Its lower obligation is reflexivity. -/
def tree_rel (G : Ctx (s,x)) (Δ : SCl (s,x)) : TreeTy (s,x).length G Δ Dz bDefs MBrel :=
  .node (fun e he => by cases List.mem_singleton.mp he; rfl)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
    (single .refl) (single .top) .nil

end

/-! ## Without the older claim: the lower obligation has no derivation -/

section
variable {s : Sig}

/-- **The assignment**: `o.n.A` is the empty set; every other selection is all paths. -/
def ρ₀ : Asg ((s,x),x) := fun l A _ => ¬ (l = on2 ∧ A = LA)

/-- **A claim-free outer environment, a literal with one root declaration at the label `B`: the
axioms of justification mode hold in the model**, when the self is in the interpretation of its
declared type.  The tree's own claim is at the self, whose selection is all paths; its upper
bound is not asked, because the self is not below its own level. -/
theorem valid_claim_free {G : Ctx (s,x)} {Δ : SCl (s,x)} (hΔ : NoClaims Δ) {T : Ty ((s,x),x)}
    {V L U : Ty ((s,x),x)} (hroot : Interp (s,x).length ρ₀ T (.var .here)) :
    Valid (s,x).length (G.consSelf T)
      (Δ.cons (claims (STree.flat (.node [⟨LB, V, L, U⟩] .nil)))) ρ₀ where
  root := by
    intro y hy
    cases level_here_only hy
    exact hroot
  claim := by
    intro l A L' U' h
    have h' := h
    unfold SCl.cons at h'
    cases hu : unweaken l with
    | some l₀ =>
        rw [hu] at h'
        have h'' : (Δ l₀ A).map (fun b => (b.1.weaken, b.2.weaken)) = some (L', U') := h'
        rw [hΔ l₀ A] at h''
        cases h''
    | none =>
        rw [hu] at h'
        have h'' : (if (Path.var .here : Path ((s,x),x)) = l ∧ LB = A then some (L, U) else none)
            = some (L', U') := h'
        by_cases hk : (Path.var .here : Path ((s,x),x)) = l ∧ LB = A
        · obtain ⟨rfl, rfl⟩ := hk
          exact ⟨fun _ _ hc => (nomatch hc.1), fun hlt => absurd hlt (Nat.lt_irrefl _)⟩
        · rw [if_neg hk] at h''
          cases h''

/-- The self of `b` is in the interpretation of `D(z)`. -/
theorem Dz_root : Interp (s,x).length ρ₀ (Dz (s := s)) (.var .here) :=
  interp_and.mpr
    ⟨interp_typ.mpr ⟨fun _ _ hc => (nomatch hc.1), fun hlt => absurd hlt (Nat.lt_irrefl _)⟩,
      interp_trm.mpr interp_all⟩

/-- **Claim-free, the lower obligation `⊤ <: o.n.A` has no derivation in justification mode**, at
the level of the self of `b`, in the context of that self, with the tree's own claim.  For every
context of the outer scope and every claim-free environment. -/
theorem no_lower_claim_free {G : Ctx (s,x)} {Δ : SCl (s,x)} (hΔ : NoClaims Δ) :
    ¬ Nonempty (JSub (s,x).length (G.consSelf Dz) (Δ.cons (claims (MB (s := s)).flat))
      .top (.sel on2 LA)) :=
  no_jsub (valid_claim_free hΔ Dz_root) (q := .var .here) interp_top
    (fun h => (interp_sel.mp h) ⟨rfl, rfl⟩)

/-- **So the proposed tree fits no derivation of `TreeTy`** in a claim-free environment. -/
theorem tree_rejected_claim_free {G : Ctx (s,x)} {Δ : SCl (s,x)} (hΔ : NoClaims Δ)
    (d : TreeTy (s,x).length G Δ Dz bDefs MB) : False := by
  cases d with
  | node _ _ hlo _ _ =>
      exact no_lower_claim_free hΔ ⟨hlo _ (List.mem_singleton.mpr rfl)⟩

end

/-! ## The two programs -/

/-- The returned producer: `let g = λ(u : ⊤). cand in let o = g(g) in down`. -/
abbrev ret_down : Tm [] := .lett (.val (.lam .top cand)) (.lett (.app g1 g1) down)

/-- The direct producer: `let o = cand in down`. -/
abbrev direct_down : Tm [] := .lett cand down

/-- The caller's environment in the returned-producer program has no claim. -/
theorem caller_no_claim : NoClaims (SCl.empty.lift.lift : SCl S2) := NoClaims.empty.lift.lift

/-- So the proposed tree is rejected there. -/
theorem ret_tree_rejected :
    ¬ Nonempty (TreeTy S2.length ((Ctx.nil.cons ResultSource.Candidate.Tg).cons Public)
      (SCl.empty.lift.lift : SCl S2) Dz bDefs MB) :=
  fun ⟨d⟩ => tree_rejected_claim_free caller_no_claim d

/-- **The returned-producer program is typed with no tree for `b`**: ordinary typing uses the
public bounds of `o`. -/
def ret_down_src : STy .nil SCl.empty ret_down .top :=
  .ty_let fun_src
    (.ty_let (U := .top) call_src
      (down_src (.ty_sub (on_pub2 _ _ _) .subtyp_top) (fact_pub _ _ _)))

theorem ret_down_typed : Nonempty (STy .nil SCl.empty ret_down .top) := ⟨ret_down_src⟩

theorem ret_down_adm :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = ret_down :=
  source_adm ret_down_src

theorem ret_down_safety {d : Conf} (hd : Reds ⟨[], .nil, ret_down⟩ d) : SafeAt d :=
  source_safety ret_down_src hd

theorem ret_down_lift :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = ret_down ∧
      ∀ {c : Conf}, Reds ⟨[], .nil, ret_down⟩ c →
        ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
          MSteps (Cfg.init a) st ρ ∧ Ok st ((Ty.top).rename ρ) ∧ st.erase = c :=
  source_lift ret_down_src

/-- The claim of the direct `let` at `o.n`. -/
theorem direct_claim : (SCl.empty.cons (claims (Mc (s := S0)).flat)) on1 LA = some (.top, .top) :=
  rfl

/-- **The direct-producer program with the proposed tree for `b`.** -/
def direct_down_src : STy .nil SCl.empty direct_down .top :=
  .ty_let_tree (U := .top) Mc (cand_defs _ _) (cand_tree _ _)
    (down_tree_src _ direct_claim
      (.ty_new_elim (.ty_rec_elim (T := To) (.ty_var rfl))))

theorem direct_down_adm :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = direct_down :=
  source_adm direct_down_src

theorem direct_down_safety {d : Conf} (hd : Reds ⟨[], .nil, direct_down⟩ d) : SafeAt d :=
  source_safety direct_down_src hd

end PublicClaim.Control

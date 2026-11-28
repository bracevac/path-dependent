import PublicClaim.Control

/-!
# A downstream module with a cyclic member built on the older abstract type (GDOT-22, new)

`o` is the newest variable of the scope.  The downstream code, the same term in every
environment:

```text
E(z)   = {B : (z.B ∧ o.n.A)..(z.B ∧ o.n.A)} ∧ {k : ∀(v : z.B) z.B}
e      = ν(z : E(z)) { B = z.B ∧ o.n.A; k = λ(v : z.B). v }
cdown  = let e = (that literal) in e.k(o.n)
```

The member `B` is defined through itself and through the older abstract type `o.n.A`.  Its
precise bounds are cyclic, so the client's `o.n : e.B` asks for a claim about `e.B`: this module
uses the sealing mechanism, and the bounds of its seal involve the older object.

**The intended tree**: `ME`, the declaration `B : ⊤..⊤` at the root.  Its lower obligation in
justification mode is `⊤ <: z.B ∧ o.n.A`.

* **With the older claim** (`treeE_with_claim`): `⊤ <: z.B` by the suspended injection at the
  self, `⊤ <: o.n.A` by the suspended injection at the older anchor.  `cdown_tree_src`,
  `direct_cdown_src`: the direct-`let` program with the intended tree; its client uses the claim
  `e.B : ⊤..⊤`.
* **Without it** (`no_lowerE_claim_free`, `treeE_rejected_claim_free`): in a claim-free
  environment **that obligation has no derivation, and the intended tree fits no derivation of
  `TreeTy`**.  Theorems about every derivation, by the model.

**The same downstream code is typed without the older claim**, in two ways.

* **A tree with a bound relative to the older type** (`treeE_rel`): `B : o.n.A..⊤`.  Its lower
  obligation `o.n.A <: z.B ∧ o.n.A` is the suspended injection at the self and reflexivity; it
  needs nothing about `o`.  The client then composes, in ordinary mode, the public lower bound
  of `o.n.A` with the claim: `o.n : ⊤ <: o.n.A <: e.B` (`client_rel`).  `ret_cdown_src`: **the
  returned-producer program at `⊤`**, claim-free at `o`.
* **The intended interface as an ordinary public type** (`elit_pub`): the literal `e`, by the
  rule `ty_new_pub` with the relative tree, has the type
  `PubE = μ(z. {B : ⊤..⊤} ∧ {k : ∀(v : z.B) z.B})`.  The third premise is an ordinary derivation
  and may read `o : Public`: it widens the claim `{B : o.n.A..⊤}` to `{B : ⊤..⊤}` by
  `⊤ <: o.n.A`.  `ret_cdown_pub_src`: the same program by the ordinary `let`, with `e : PubE` and
  a client that uses only that type (`client_pubE`): no claim at `e` and none at `o.n`.

`ret_cdown_adm`, `ret_cdown_safety`, `ret_cdown_lift`: from the first derivation, by the general
theorems.

**Scope.**  The rejection is of one tree in claim-free environments.  The program is typed.
Whether `cdown` has a derivation with no tree for `e` at all is not determined here.
-/

namespace PublicClaim.Cyclic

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
open PublicClaim.Control (LB lk on1 on2 on3 client ρ₀ valid_claim_free claim_lift on_pub2
  fact_pub caller_no_claim direct_claim)

/-! ## The downstream code -/

/-- `{B : (z.B ∧ q.A)..(z.B ∧ q.A)} ∧ {k : ∀(v : z.B) z.B}`, under the self `z`, for the path
`q` of `o.n`. -/
abbrev Eof {t : Sig} (q : Path (t,x)) : Ty (t,x) :=
  .and (.rcd (.typ LB (.and (.sel (.var .here) LB) (.sel q LA))
      (.and (.sel (.var .here) LB) (.sel q LA))))
    (.rcd (.trm lk (.all (.sel (.var .here) LB) (.sel (.var (.there .here)) LB))))

abbrev Ez {s : Sig} : Ty ((s,x),x) := Eof on2

/-- The definition of `B`: `z.B ∧ o.n.A`. -/
abbrev VB {s : Sig} : Ty ((s,x),x) := .and (.sel (.var .here) LB) (.sel on2 LA)

/-- `{ B = z.B ∧ o.n.A; k = λ(v : z.B). v }`. -/
abbrev eDefs {s : Sig} : Defs ((s,x),x) :=
  .cons (.cons .nil (.typ LB VB))
    (.trm lk (.defv (.lam (.sel (.var .here) LB) (.path (.var .here)))))

abbrev elit {s : Sig} : Tm (s,x) := .val (.new Ez eDefs)

/-- **The downstream code**: `let e = ν(z : E(z)) {…} in e.k(o.n)`.  The client is the client of
the control. -/
abbrev cdown {s : Sig} : Tm (s,x) := .lett elit client

/-- **The intended tree**: `B : ⊤..⊤`. -/
abbrev ME {s : Sig} : STree (s,x) := .node [⟨LB, VB, .top, .top⟩] .nil

/-- **The relative tree**: `B : o.n.A..⊤`. -/
abbrev MErel {s : Sig} : STree (s,x) := .node [⟨LB, VB, .sel on2 LA, .top⟩] .nil

/-- **The intended public interface** of the downstream module:
`μ(z. {B : ⊤..⊤} ∧ {k : ∀(v : z.B) z.B})`. -/
abbrev PubE {t : Sig} : Ty t :=
  .mu (.and (.rcd (.typ LB .top .top))
    (.rcd (.trm lk (.all (.sel (.var .here) LB) (.sel (.var (.there .here)) LB)))))

section
variable {s : Sig}

/-- The definitions of `e`, in any context and claim environment. -/
def e_defs (G : Ctx ((s,x),x)) (Δ : SCl ((s,x),x)) : SDefs G Δ (.var .here) eDefs Ez :=
  .ty_defs_cons (.ty_defs_one .ty_def_typ) (.ty_def_all (.ty_all_intro (.ty_var rfl))) rfl

/-- `e.k` at `∀(v : e.B) e.B`, from the precise type of `e`. -/
def ek_src (G : Ctx (s,x)) (Δ : SCl ((s,x),x)) :
    STy (G.cons (.mu Ez)) Δ (.path ((Path.var .here).sel lk))
      (.all (.sel (.var .here) LB) (.sel (.var (.there .here)) LB)) :=
  .ty_new_elim (.ty_sub (.ty_rec_elim (T := Eof on3) (.ty_var rfl)) .subtyp_and12)

/-! ## With the older claim: the intended tree fits -/

/-- **With the claim `o.n.A : ⊤..⊤` the intended tree fits.** -/
def treeE_with_claim (G : Ctx (s,x)) {Δ : SCl (s,x)} (h : Δ on1 LA = some (.top, .top)) :
    TreeTy (s,x).length G Δ Ez eDefs ME :=
  .node (fun e he => by cases List.mem_singleton.mp he; rfl)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
    (single (.and2 (.inj (l := .var .here) (A := LB) (L := .top) (U := .top) rfl)
      (.inj (l := on2) (A := LA) (L := .top) (U := .top) (claim_lift h _))))
    (single .top) .nil

/-- **The downstream code with the intended tree**, when the older claim is there: the client
uses the claim `e.B : ⊤..⊤`. -/
def cdown_tree_src (G : Ctx (s,x)) {Δ : SCl (s,x)} (h : Δ on1 LA = some (.top, .top))
    {T₀ : Ty ((s,x),x)}
    (hn : STy (G.cons (.mu Ez)) (Δ.cons (claims (ME (s := s)).flat)) (.path on2) T₀) :
    STy G Δ cdown .top :=
  .ty_let_tree (T := Ez) (U := .top) ME (e_defs _ _) (treeE_with_claim G h)
    (.ty_sub
      (.ty_all_elim (S := .sel (.var .here) LB) (T := .sel (.var (.there .here)) LB)
        (ek_src G _)
        (.ty_sub (.ty_sub hn .subtyp_top)
          (.subtyp_sel2 (.ty_claim (l := .var .here) (A := LB) (L := .top) (U := .top) rfl))))
      .subtyp_top)

/-! ## Without the older claim: the intended tree is rejected -/

/-- The self of `e` is in the interpretation of `E(z)`. -/
theorem Ez_root : Interp (s,x).length ρ₀ (Ez (s := s)) (.var .here) :=
  interp_and.mpr
    ⟨interp_typ.mpr ⟨fun _ _ hc => (nomatch hc.1), fun hlt => absurd hlt (Nat.lt_irrefl _)⟩,
      interp_trm.mpr interp_all⟩

/-- **Claim-free, the lower obligation `⊤ <: z.B ∧ o.n.A` has no derivation in justification
mode.** -/
theorem no_lowerE_claim_free {G : Ctx (s,x)} {Δ : SCl (s,x)} (hΔ : NoClaims Δ) :
    ¬ Nonempty (JSub (s,x).length (G.consSelf Ez) (Δ.cons (claims (ME (s := s)).flat))
      .top VB) :=
  no_jsub (valid_claim_free hΔ Ez_root) (q := .var .here) interp_top
    (fun h => (interp_sel.mp (interp_and.mp h).2) ⟨rfl, rfl⟩)

/-- **So the intended tree fits no derivation of `TreeTy`** in a claim-free environment. -/
theorem treeE_rejected_claim_free {G : Ctx (s,x)} {Δ : SCl (s,x)} (hΔ : NoClaims Δ)
    (d : TreeTy (s,x).length G Δ Ez eDefs ME) : False := by
  cases d with
  | node _ _ hlo _ _ =>
      exact no_lowerE_claim_free hΔ ⟨hlo _ (List.mem_singleton.mpr rfl)⟩

/-! ## Without the older claim: a relative tree, and ordinary composition -/

/-- **The relative tree fits, in any environment**: `o.n.A <: z.B` is the suspended injection at
the self, `o.n.A <: o.n.A` is reflexivity. -/
def treeE_rel (G : Ctx (s,x)) (Δ : SCl (s,x)) : TreeTy (s,x).length G Δ Ez eDefs MErel :=
  .node (fun e he => by cases List.mem_singleton.mp he; rfl)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
    (single (.and2 (.inj (l := .var .here) (A := LB) (L := .sel on2 LA) (U := .top) rfl) .refl))
    (single .top) .nil

/-- The claim that the relative tree gives the continuation: `e.B : o.n.A..⊤`. -/
theorem rel_claim (Δ : SCl (s,x)) :
    (Δ.cons (claims (MErel (s := s)).flat)) (.var .here) LB = some (.sel on2 LA, .top) := rfl

/-- **The client with the relative claim**: `o.n : ⊤ <: o.n.A <: e.B`.  The first step is a fact
about `o.n` in ordinary mode; the second is the claim. -/
def client_rel {G : Ctx (s,x)} {Δ : SCl (s,x)} {T₀ U₀ : Ty ((s,x),x)}
    (hn : STy (G.cons (.mu Ez)) (Δ.cons (claims (MErel (s := s)).flat)) (.path on2) T₀)
    (hf : STy (G.cons (.mu Ez)) (Δ.cons (claims (MErel (s := s)).flat)) (.path on2)
      (.rcd (.typ LA .top U₀))) :
    STy (G.cons (.mu Ez)) (Δ.cons (claims (MErel (s := s)).flat)) client
      (.sel (.var .here) LB) :=
  .ty_all_elim (S := .sel (.var .here) LB) (T := .sel (.var (.there .here)) LB) (ek_src G _)
    (.ty_sub (.ty_sub (.ty_sub hn .subtyp_top) (.subtyp_sel2 hf))
      (.subtyp_sel2 (.ty_claim (L := .sel on2 LA) (U := .top) (rel_claim Δ))))

/-- **The downstream code with the relative tree**, from the two facts about `o.n`. -/
def cdown_rel_src {G : Ctx (s,x)} {Δ : SCl (s,x)} {T₀ U₀ : Ty ((s,x),x)}
    (hn : STy (G.cons (.mu Ez)) (Δ.cons (claims (MErel (s := s)).flat)) (.path on2) T₀)
    (hf : STy (G.cons (.mu Ez)) (Δ.cons (claims (MErel (s := s)).flat)) (.path on2)
      (.rcd (.typ LA .top U₀))) :
    STy G Δ cdown .top :=
  .ty_let_tree (T := Ez) (U := .top) MErel (e_defs _ _) (treeE_rel G Δ)
    (.ty_sub (client_rel hn hf) .subtyp_top)

end

/-! ## The intended interface as an ordinary public type -/

section
variable {s : Sig} (G : Ctx s) (Δ : SCl (s,x))

/-- **The downstream literal at its intended interface**, with `o : Public` and no claim about
`o`: by `ty_new_pub` with the relative tree.  The third premise widens the claim
`{B : o.n.A..⊤}` to `{B : ⊤..⊤}` by the public lower bound of `o.n.A`. -/
def elit_pub : STy (G.cons Public) Δ elit PubE :=
  .ty_new_pub MErel (e_defs _ _) (treeE_rel _ Δ)
    (.ty_rec_intro
      (.ty_and_intro
        (.ty_sub (.ty_claim (L := .sel on2 LA) (U := .top) (rel_claim Δ))
          (.subtyp_typ (.subtyp_sel2 (fact_pub G _ _)) .subtyp_refl))
        (.ty_sub (.ty_rec_elim (T := Eof on3) (.ty_var rfl)) .subtyp_and12)))

/-- **A client of the intended interface**: `e.k(o.n)` with `e : PubE`, `o : Public`, in any
claim environment.  `o.n : ⊤ <: e.B` by the public lower bound of `e.B`. -/
def client_pubE (Δ' : SCl ((s,x),x)) :
    STy ((G.cons Public).cons PubE) Δ' client (.sel (.var .here) LB) :=
  .ty_all_elim (S := .sel (.var .here) LB) (T := .sel (.var (.there .here)) LB)
    (.ty_new_elim (.ty_sub (.ty_rec_elim
      (T := .and (.rcd (.typ LB .top .top))
        (.rcd (.trm lk (.all (.sel (.var .here) LB) (.sel (.var (.there .here)) LB)))))
      (.ty_var rfl)) .subtyp_and12))
    (.ty_sub (.ty_sub (on_pub2 G Δ' PubE) .subtyp_top)
      (.subtyp_sel2 (T := .top) (.ty_sub (.ty_rec_elim
        (T := .and (.rcd (.typ LB .top .top))
          (.rcd (.trm lk (.all (.sel (.var .here) LB) (.sel (.var (.there .here)) LB)))))
        (.ty_var rfl)) .subtyp_and11)))

end

/-! ## The programs -/

/-- The returned producer: `let g = λ(u : ⊤). cand in let o = g(g) in cdown`. -/
abbrev ret_cdown : Tm [] := .lett (.val (.lam .top cand)) (.lett (.app g1 g1) cdown)

/-- The direct producer: `let o = cand in cdown`. -/
abbrev direct_cdown : Tm [] := .lett cand cdown

/-- In the returned-producer program the intended tree is rejected. -/
theorem ret_treeE_rejected :
    ¬ Nonempty (TreeTy S2.length ((Ctx.nil.cons ResultSource.Candidate.Tg).cons Public)
      (SCl.empty.lift.lift : SCl S2) Ez eDefs ME) :=
  fun ⟨d⟩ => treeE_rejected_claim_free caller_no_claim d

/-- **The returned-producer program is typed, with the relative tree.** -/
def ret_cdown_src : STy .nil SCl.empty ret_cdown .top :=
  .ty_let fun_src
    (.ty_let (U := .top) call_src
      (cdown_rel_src (.ty_sub (on_pub2 _ _ _) .subtyp_top) (fact_pub _ _ _)))

/-- **The same program by the ordinary `let`, with the downstream module at its intended public
interface.** -/
def ret_cdown_pub_src : STy .nil SCl.empty ret_cdown .top :=
  .ty_let fun_src
    (.ty_let (U := .top) call_src
      (.ty_let (elit_pub _ _) (.ty_sub (client_pubE _ _) .subtyp_top)))

theorem ret_cdown_typed : Nonempty (STy .nil SCl.empty ret_cdown .top) := ⟨ret_cdown_src⟩

theorem ret_cdown_adm :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = ret_cdown :=
  source_adm ret_cdown_src

theorem ret_cdown_safety {d : Conf} (hd : Reds ⟨[], .nil, ret_cdown⟩ d) : SafeAt d :=
  source_safety ret_cdown_src hd

theorem ret_cdown_lift :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = ret_cdown ∧
      ∀ {c : Conf}, Reds ⟨[], .nil, ret_cdown⟩ c →
        ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
          MSteps (Cfg.init a) st ρ ∧ Ok st ((Ty.top).rename ρ) ∧ st.erase = c :=
  source_lift ret_cdown_src

/-- **The direct-producer program with the intended tree.** -/
def direct_cdown_src : STy .nil SCl.empty direct_cdown .top :=
  .ty_let_tree (U := .top) Mc (cand_defs _ _) (cand_tree _ _)
    (cdown_tree_src _ direct_claim
      (.ty_new_elim (.ty_rec_elim (T := To) (.ty_var rfl))))

theorem direct_cdown_adm :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a .top ∧ a.erase = direct_cdown :=
  source_adm direct_cdown_src

theorem direct_cdown_safety {d : Conf} (hd : Reds ⟨[], .nil, direct_cdown⟩ d) : SafeAt d :=
  source_safety direct_cdown_src hd

end PublicClaim.Cyclic

import Coercions.CoPDot.Core.Target
import Coercions.CoPDot.ClaimScope.Model
import Coercions.CoPDot.Core.Review.Absorbed

/-!
# M2: the two walls of justification mode, probed

Justification mode (`JPath`, `JSub`) reads the allocation root only at its declared type, never
a root member's upper bound (`JSub.sel1` needs a root below the level), never a root claim
(`JPath.claim` likewise), and no older variable's type.  Two consequences, each with a checked
obstruction and a checked route around it in ordinary mode.

## Wall 1: a sealed member whose upper bound goes through a sealed sibling

```text
W1 = ν(z : T1) { A = z.A ∧ z.B;  B = z.B ∧ R;  mk = λ(u : ⊤). ν(t : R) { Tag = ⊤ } }
R  = {Tag : ⊤..⊤}
intended tree   A : R..R as z.A ∧ z.B,   B : R..R as z.B ∧ R
fitting tree    A : R..⊤ as z.A ∧ z.B,   B : R..R as z.B ∧ R
interface       μ(z. {A : R..R} ∧ {B : R..R} ∧ {mk : ∀(u : ⊤) z.A})
```

`A` is cyclic; `mk` injects its object into `z.A` through `A`'s claim.

* `w1_rejected` (checked): **the intended tree fits no derivation**.  Its upper obligation
  `z.A ∧ z.B <: R` needs `B`'s upper bound at the root.  The proof uses the model, with every
  `Tag` selection empty and every other selection everything.
* `w1_tree`, `w1_defs` (checked): the fitting tree, and the definitions with its claims.
* `w1_cert`, `w1_pub` (checked): **the intended interface anyway**, by `ty_new_pub`.  The
  certificate rebuilds `x : {A : R..R}` from the precise bounds of `x.A` by `subtyp_typ`: the
  lower bound from both claims, the upper bound `x.A ∧ x.B <: x.B <: R` from `B`'s claim.  That
  is ordinary mode.
* `w1_prog`, `w1_run` (checked): `let x = W1 in x.mk x` at the closed type `R`, through the
  published upper bound, and its two-step execution.

## Wall 2: a cyclic downstream literal with an older upper bound

```text
P2 = let x = ν(z : {A : z.A..z.A} ∧ {f : ∀(a : z.A) z.A}) { A = z.A; f = λ(a : z.A). a }
     in let y = ν(w : {B : w.B..w.B} ∧ {k : ∀(v : w.B) w.B}) { B = w.B; k = λ(v : w.B). v }
     in let r = y.k y in x.f r
x: tree A : ⊤..⊤ as z.A
y: tree B : ⊤..x.A as w.B        (upper obligation w.B <: x.A: by the older claim x.A : ⊤..⊤)
```

* `w2_letTree` (checked): `P2 : ⊤` by `ty_let_tree` twice.  The client passes `r : y.B` to `x.f`
  through the claimed upper bound `x.A`.
* `w2_rejected` (checked): at `SCl.empty.lift`, the environment of an ordinary `let`, **the tree
  of `y` fits no derivation, in every context**: model with `x.A` empty.
* `w2_pub` (checked): **`P2 : ⊤` with no `ty_let_tree`.**  `x` is published at
  `μ(z. {A : ⊤..⊤} ∧ {f : ∀(a : z.A) z.A})`.  `y` takes the tree `B : ⊤..⊤`, and its certificate
  derives the interface `μ(w. {B : ⊤..x.A} ∧ {k : ∀(v : w.B) w.B})` in ordinary mode from `x`'s
  public type.
* `w2_run` (checked): a five-step execution, ending at `y`.

So for both programs, the obstruction is to a tree, not to the program: the certificate of
`ty_new_pub`, in ordinary mode, reaches the interface that the rejected tree would have claimed.
No change to `JSub`, `TreeTy` or `Potential` is proposed.
-/

namespace CoPDot.Sealed.Walls

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs Conf Reds Step Red LStep Lookups NormForm)
open SealSourceW
open CoPDot.CoreReview (STyA SDefsA SSubA)
open CoPDot.ClaimScope (Asg Valid Interp interp_top interp_and interp_typ interp_sel interp_trm
  interp_all no_jsub level_here_only)

/-! ## Claims of a flattened tree -/

theorem claims_mem {s : Sig} : ∀ (L : List (List Label × SDecl (s,x))) (l : Path (s,x))
    (A : Label) (b : Ty (s,x) × Ty (s,x)), claims L l A = some b →
      ∃ f ∈ L, fieldPath (.var .here) f.1 = l ∧ f.2.A = A ∧ b = (f.2.L, f.2.U)
  | [], _, _, _, h => nomatch h
  | f :: L, l, A, b, h => by
      unfold claims at h
      split at h
      · rename_i hc
        exact ⟨f, List.mem_cons_self .., hc.1, hc.2, (Option.some.inj h).symm⟩
      · obtain ⟨g, hg, h₁, h₂, h₃⟩ := claims_mem L l A b h
        exact ⟨g, List.mem_cons_of_mem _ hg, h₁, h₂, h₃⟩

/-- Under an environment with no claim, a claim of `Δ.cons N` is one of `N`. -/
theorem cons_of_none {s : Sig} {Δ : SCl s} (hΔ : ∀ l A, Δ l A = none)
    {N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))} {l : Path (s,x)} {A : Label}
    {b : Ty (s,x) × Ty (s,x)} (h : (Δ.cons N) l A = some b) : N l A = some b := by
  unfold SCl.cons at h
  cases hl : unweaken l with
  | none => simpa [hl] using h
  | some l₀ => simp [hl, hΔ] at h

theorem empty_none {s : Sig} : ∀ (l : Path s) (A : Label), (SCl.empty : SCl s) l A = none :=
  fun _ _ => rfl

theorem lift_none {s : Sig} : ∀ (l : Path (s,x)) (A : Label), (SCl.empty.lift : SCl (s,x)) l A = none := by
  intro l A
  unfold SCl.lift SCl.cons
  cases unweaken l <;> rfl

/-! ## Wall 1 -/

namespace Wall1

abbrev LA : Label := .typ 440
abbrev LB : Label := .typ 441
abbrev LTag : Label := .typ 442
abbrev lmk : Label := .trm 440

/-- `R = {Tag : ⊤..⊤}`. -/
abbrev R {s : Sig} : Ty s := .rcd (.typ LTag .top .top)
abbrev zA {s : Sig} : Ty (s,x) := .sel (.var .here) LA
abbrev zB {s : Sig} : Ty (s,x) := .sel (.var .here) LB
abbrev zA1 {s : Sig} : Ty ((s,x),x) := .sel (.var (.there .here)) LA
abbrev VA {s : Sig} : Ty (s,x) := .and zA zB
abbrev VB {s : Sig} : Ty (s,x) := .and zB R

abbrev TWith {s : Sig} (LA' UA LB' UB : Ty (s,x)) : Ty (s,x) :=
  .and (.and (.rcd (.typ LA LA' UA)) (.rcd (.typ LB LB' UB))) (.rcd (.trm lmk (.all .top zA1)))

abbrev T1 {s : Sig} : Ty (s,x) := TWith VA VA VB VB
abbrev Tpub {s : Sig} : Ty (s,x) := TWith R R R R

abbrev tagDefs {t : Sig} : Defs (t,x) := .cons .nil (.typ LTag .top)
abbrev mkV {s : Sig} : Val (s,x) := .lam .top (.val (.new R tagDefs))
abbrev ds1 : Defs ([],x) := .cons (.cons (.cons .nil (.typ LA VA)) (.typ LB VB)) (.trm lmk (.defv mkV))

abbrev Mint : STree [] := .node [⟨LA, VA, R, R⟩, ⟨LB, VB, R, R⟩] .nil
abbrev Mfit : STree [] := .node [⟨LA, VA, R, .top⟩, ⟨LB, VB, R, R⟩] .nil

/-- The countermodel: every `Tag` selection empty, every other selection everything. -/
def ρ1 : Asg ([],x) := fun _ A _ => A ≠ LTag

theorem valid1 :
    Valid 0 (Ctx.nil.consSelf T1) (SCl.empty.cons (claims Mint.flat)) ρ1 where
  root := by
    intro y hy
    have : y = .here := level_here_only (s := []) hy
    subst this
    show Interp 0 ρ1 T1 (.var .here)
    refine interp_and.mpr ⟨interp_and.mpr ⟨interp_typ.mpr ⟨fun _ _ => by simp [ρ1], fun h => ?_⟩,
      interp_typ.mpr ⟨fun _ _ => by simp [ρ1], fun h => ?_⟩⟩, interp_trm.mpr interp_all⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  claim := by
    intro l A L U h
    obtain ⟨f, hf, hl, hA, hb⟩ := claims_mem _ l A _ (cons_of_none empty_none h)
    simp only [STree.flat, List.map_cons, List.map_nil, STrees.flatWith, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hf
    refine ⟨fun q _ => ?_, fun hlt => ?_⟩
    · rcases hf with rfl | rfl <;> (subst hA; simp [ρ1])
    · rcases hf with rfl | rfl <;> (subst hl; exact absurd hlt (by decide))

/-- **The intended tree fits no derivation**: `z.A ∧ z.B <: R` would need `B`'s upper bound at
the root. -/
theorem w1_rejected : ¬ Nonempty (TreeTy 0 Ctx.nil SCl.empty T1 ds1 Mint) := by
  rintro ⟨d⟩
  cases d with
  | node _ _ _ hup _ =>
      have hd := hup ⟨LA, VA, R, R⟩ (by simp)
      refine no_jsub valid1 (q := .var .here) ?_ ?_ ⟨hd⟩
      · exact interp_and.mpr ⟨interp_sel.mpr (by simp [ρ1]), interp_sel.mpr (by simp [ρ1])⟩
      · intro h
        exact (interp_typ.mp h).1 (.var .here) interp_top rfl

/-- **The fitting tree.** -/
def w1_tree : TreeTy 0 Ctx.nil SCl.empty T1 ds1 Mfit :=
  .node
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> rfl)
    (by decide)
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      by_cases hA : e.A = LA
      · have h : e = ⟨LA, VA, R, .top⟩ := by
          rcases he with rfl | rfl
          · rfl
          · exact absurd hA (by decide)
        subst h; exact .and2 (.inj rfl) (.inj rfl)
      · have h : e = ⟨LB, VB, R, R⟩ := by
          rcases he with rfl | rfl
          · exact absurd rfl hA
          · rfl
        subst h; exact .and2 (.inj rfl) .refl)
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      by_cases hA : e.A = LA
      · have h : e = ⟨LA, VA, R, .top⟩ := by
          rcases he with rfl | rfl
          · rfl
          · exact absurd hA (by decide)
        subst h; exact .top
      · have h : e = ⟨LB, VB, R, R⟩ := by
          rcases he with rfl | rfl
          · exact absurd rfl hA
          · rfl
        subst h; exact .and12)
    .nil

/-- The definitions, with the claims of the fitting tree: `mk`'s object at `R`, into `z.A` by the
lower bound of `A`. -/
def w1_defs : SDefsA (Ctx.nil.consSelf T1) (SCl.empty.cons (claims Mfit.flat)) (.var .here) ds1 T1 :=
  .ty_defs_cons (.ty_defs_cons (.ty_defs_one .ty_def_typ) .ty_def_typ rfl)
    (.ty_def_all (.ty_all_intro
      (.ty_sub (.ty_new_intro (.ty_defs_one .ty_def_typ))
        (.subtyp_trans (.subtyp_mu_elim (T := R)) (.subtyp_sel2 (T := .top) (.ty_claim rfl))))))
    rfl

/-- **The certificate**: `x : {A : R..R}` from the precise bounds of `x.A`, in ordinary mode. -/
def w1_cert : STyA (Ctx.nil.cons (.mu T1)) (SCl.empty.cons (claims Mfit.flat))
    (.path (.var .here)) (Ty.mu Tpub : Ty []).weaken :=
  .ty_rec_intro
    (.ty_and_intro
      (.ty_and_intro
        (.ty_sub (.ty_sub (.ty_rec_elim (T := T1) (.ty_var rfl))
            (.subtyp_trans .subtyp_and11 .subtyp_and11))
          (.subtyp_typ
            (.subtyp_and2 (.subtyp_sel2 (T := .top) (.ty_claim rfl))
              (.subtyp_sel2 (T := R) (.ty_claim rfl)))
            (.subtyp_trans .subtyp_and12 (.subtyp_sel1 (S := R) (.ty_claim rfl)))))
        (.ty_claim rfl))
      (.ty_sub (.ty_rec_elim (T := T1) (.ty_var rfl)) .subtyp_and12))

/-- **The intended interface**, by `ty_new_pub` with the fitting tree. -/
def w1_pub : STyA .nil SCl.empty (.val (.new T1 ds1)) (.mu Tpub) :=
  .ty_new_pub Mfit w1_defs w1_tree w1_cert

abbrev prog : Tm [] := .lett (.val (.new T1 ds1)) (.app ((Path.var .here).sel lmk) (.var .here))

/-- **The client reads the published upper bound**: `x.mk x : x.A <: R`. -/
def w1_prog : STyA .nil SCl.empty prog R :=
  .ty_let w1_pub
    (.ty_sub
      (.ty_all_elim (S := .top) (T := zA1)
        (.ty_new_elim (.ty_sub (.ty_rec_elim (T := Tpub) (.ty_var rfl)) .subtyp_and12))
        (.ty_sub (.ty_var rfl) .subtyp_top))
      (.subtyp_sel1 (S := R)
        (.ty_sub (.ty_rec_elim (T := Tpub) (.ty_var rfl))
          (.subtyp_trans .subtyp_and11 .subtyp_and11))))

theorem w1_run : ∃ γ : PDotU.Store ([],x),
    Reds ⟨[], .nil, prog⟩ ⟨([],x), γ, .val (.new R tagDefs)⟩ :=
  ⟨_, .step ⟨_, .red_let_val⟩
    (.step ⟨_, .red_app (.step (.lookup_sel_v .lookup_var rfl) .refl)⟩ .refl)⟩

end Wall1

/-! ## Wall 2 -/

namespace Wall2

abbrev LA : Label := .typ 450
abbrev LB : Label := .typ 451
abbrev lf : Label := .trm 450
abbrev lk : Label := .trm 451

/-- `{A : z.A..z.A} ∧ {f : ∀(a : z.A) z.A}`, for a label `A` and a field `f`. -/
abbrev Cyc {s : Sig} (A : Label) (f : Label) : Ty (s,x) :=
  .and (.rcd (.typ A (.sel (.var .here) A) (.sel (.var .here) A)))
    (.rcd (.trm f (.all (.sel (.var .here) A) (.sel (.var (.there .here)) A))))

abbrev cycDefs {s : Sig} (A : Label) (f : Label) : Defs (s,x) :=
  .cons (.cons .nil (.typ A (.sel (.var .here) A))) (.trm f (.defv (.lam (.sel (.var .here) A)
    (.path (.var .here)))))

abbrev Tx : Ty ([],x) := Cyc LA lf
abbrev Tw : Ty (([],x),x) := Cyc LB lk

abbrev Mx : STree [] := .node [⟨LA, .sel (.var .here) LA, .top, .top⟩] .nil
/-- `x.A`, under the self `w`. -/
abbrev xA : Ty (([],x),x) := .sel (.var (.there .here)) LA
/-- **The tree of `y`**: `B : ⊤..x.A as w.B`. -/
abbrev My : STree ([],x) := .node [⟨LB, .sel (.var .here) LB, .top, xA⟩] .nil
/-- The tree that fits without the older claim: `B : ⊤..⊤ as w.B`. -/
abbrev My' : STree ([],x) := .node [⟨LB, .sel (.var .here) LB, .top, .top⟩] .nil

/-- `let r = y.k y in x.f r`, under `x`, `y`. -/
abbrev client : Tm (([],x),x) :=
  .lett (.app ((Path.var .here).sel lk) (.var .here))
    (.app ((Path.var (.there (.there .here))).sel lf) (.var .here))

abbrev prog : Tm [] := .lett (.val (.new Tx (cycDefs LA lf)))
  (.lett (.val (.new Tw (cycDefs LB lk))) client)

abbrev Δx : SCl ([],x) := SCl.empty.cons (claims Mx.flat)

def cycDefsTy {s : Sig} (A f : Label) (G : Ctx s) (Δ : SCl (s,x))
    (h : (Defs.cons .nil (.typ A (.sel (.var .here) A)) : Defs (s,x)).hasnt f) :
    SDefsA (G.consSelf (Cyc A f)) Δ (.var .here) (cycDefs A f) (Cyc A f) :=
  .ty_defs_cons (.ty_defs_one .ty_def_typ) (.ty_def_all (.ty_all_intro (.ty_var rfl))) h

def treeX : TreeTy 0 Ctx.nil SCl.empty Tx (cycDefs LA lf) Mx :=
  .node
    (fun e he => by cases List.mem_singleton.mp he; rfl)
    (by decide)
    (fun e he => by cases List.mem_singleton.mp he; exact .inj rfl)
    (fun e he => by cases List.mem_singleton.mp he; exact .top)
    .nil

/-- **The tree of `y` with the older claim**: `w.B <: ⊤ <: x.A`, the second step by the
suspended injection at the older anchor `x`. -/
def treeY (G : Ctx ([],x)) : TreeTy 1 G Δx Tw (cycDefs LB lk) My :=
  .node
    (fun e he => by cases List.mem_singleton.mp he; rfl)
    (by decide)
    (fun e he => by cases List.mem_singleton.mp he; exact .inj rfl)
    (fun e he => by cases List.mem_singleton.mp he; exact .trans .top (.inj rfl))
    .nil

/-- The client with the claims of both trees: `y : y.B` by the lower bound `⊤`, `r : x.A` by the
upper bound `x.A`. -/
def clientA :
    STyA ((Ctx.nil.cons (.mu Tx)).cons (.mu Tw)) (Δx.cons (claims My.flat)) client
      (Ty.top : Ty (([],x),x)) :=
  .ty_let (T := .sel (.var .here) LB)
    (.ty_all_elim (S := .sel (.var .here) LB) (T := .sel (.var (.there .here)) LB)
      (.ty_new_elim (.ty_sub (.ty_rec_elim (.ty_var rfl)) .subtyp_and12))
      (.ty_sub (.ty_var rfl) (.subtyp_trans .subtyp_top (.subtyp_sel2 (T := xA) (.ty_claim rfl)))))
    (.ty_sub
      (.ty_all_elim (S := .sel (.var (.there (.there .here))) LA)
          (T := .sel (.var (.there (.there (.there .here)))) LA)
        (.ty_new_elim (.ty_sub (.ty_rec_elim (.ty_var rfl)) .subtyp_and12))
        (.ty_sub (.ty_var rfl) (.subtyp_sel1 (S := .top) (.ty_claim rfl))))
      .subtyp_top)

/-- **`P2` with `ty_let_tree` twice.** -/
def w2_letTree : STyA .nil SCl.empty prog .top :=
  .ty_let_tree Mx (cycDefsTy LA lf _ _ rfl) treeX
    (.ty_let_tree My (cycDefsTy LB lk _ _ rfl) (treeY _) clientA)

/-- The countermodel: `x.A` empty, every other selection everything. -/
def ρ2 : Asg (([],x),x) := fun p A _ => ¬ (p = .var (.there .here) ∧ A = LA)

theorem valid2 (G : Ctx ([],x)) :
    Valid 1 (G.consSelf Tw) ((SCl.empty.lift : SCl ([],x)).cons (claims My.flat)) ρ2 where
  root := by
    intro y hy
    have : y = .here := level_here_only (s := ([],x)) hy
    subst this
    show Interp 1 ρ2 Tw (.var .here)
    refine interp_and.mpr ⟨interp_typ.mpr ⟨fun _ _ => by simp [ρ2], fun h => ?_⟩,
      interp_trm.mpr interp_all⟩
    exact absurd h (by decide)
  claim := by
    intro l A L U h
    obtain ⟨f, hf, hl, hA, hb⟩ := claims_mem _ l A _ (cons_of_none lift_none h)
    simp only [STree.flat, List.map_cons, List.map_nil, STrees.flatWith, List.append_nil,
      List.mem_singleton] at hf
    subst hf
    refine ⟨fun q _ => ?_, fun hlt => ?_⟩
    · subst hl; simp [ρ2, fieldPath]
    · subst hl; exact absurd hlt (by decide)

/-- **At the environment of an ordinary `let`, the tree of `y` fits no derivation**, in every
context. -/
theorem w2_rejected (G : Ctx ([],x)) :
    ¬ Nonempty (TreeTy 1 G (SCl.empty.lift : SCl ([],x)) Tw (cycDefs LB lk) My) := by
  rintro ⟨d⟩
  cases d with
  | node _ _ _ hup _ =>
      have hd := hup ⟨LB, .sel (.var .here) LB, .top, xA⟩ (List.mem_singleton_self _)
      refine no_jsub (valid2 G) (q := .var .here) (interp_sel.mpr (by simp [ρ2])) ?_ ⟨hd⟩
      intro h
      exact (interp_sel.mp h) ⟨rfl, rfl⟩

/-! ### The same program with no `ty_let_tree` -/

/-- `x`'s interface: `μ(z. {A : ⊤..⊤} ∧ {f : ∀(a : z.A) z.A})`. -/
abbrev Vx : Ty [] :=
  .mu (.and (.rcd (.typ LA .top .top)) (.rcd (.trm lf (.all (.sel (.var .here) LA)
    (.sel (.var (.there .here)) LA)))))

/-- `y`'s interface: `μ(w. {B : ⊤..x.A} ∧ {k : ∀(v : w.B) w.B})`. -/
abbrev Vy : Ty ([],x) :=
  .mu (.and (.rcd (.typ LB .top xA)) (.rcd (.trm lk (.all (.sel (.var .here) LB)
    (.sel (.var (.there .here)) LB)))))

def certX : STyA (Ctx.nil.cons (.mu Tx)) Δx (.path (.var .here)) Vx.weaken :=
  .ty_rec_intro (.ty_and_intro (.ty_claim rfl)
    (.ty_sub (.ty_rec_elim (.ty_var rfl)) .subtyp_and12))

def treeY' (G : Ctx ([],x)) : TreeTy 1 G SCl.empty.lift Tw (cycDefs LB lk) My' :=
  .node
    (fun e he => by cases List.mem_singleton.mp he; rfl)
    (by decide)
    (fun e he => by cases List.mem_singleton.mp he; exact .inj rfl)
    (fun e he => by cases List.mem_singleton.mp he; exact .top)
    .nil

/-- **`y`'s certificate in ordinary mode**: the upper bound `⊤ <: x.A` from `x`'s public type. -/
def certY : STyA ((Ctx.nil.cons Vx).cons (.mu Tw)) ((SCl.empty.lift : SCl ([],x)).cons (claims My'.flat))
    (.path (.var .here)) Vy.weaken :=
  .ty_rec_intro (.ty_and_intro
    (.ty_sub (.ty_claim rfl)
      (.subtyp_typ .subtyp_refl
        (.subtyp_sel2 (T := .top)
          (.ty_sub (.ty_rec_elim (.ty_var rfl)) .subtyp_and11))))
    (.ty_sub (.ty_rec_elim (.ty_var rfl)) .subtyp_and12))

/-- The client through the two interfaces. -/
def clientB :
    STyA ((Ctx.nil.cons Vx).cons Vy) ((SCl.empty.lift : SCl ([],x)).lift) client
      (Ty.top : Ty (([],x),x)) :=
  .ty_let (T := .sel (.var .here) LB)
    (.ty_all_elim (S := .sel (.var .here) LB) (T := .sel (.var (.there .here)) LB)
      (.ty_new_elim (.ty_sub (.ty_rec_elim (.ty_var rfl)) .subtyp_and12))
      (.ty_sub (.ty_var rfl)
        (.subtyp_trans .subtyp_top (.subtyp_sel2 (T := .sel (.var (.there .here)) LA)
          (.ty_sub (.ty_rec_elim (.ty_var rfl)) .subtyp_and11)))))
    (.ty_sub
      (.ty_all_elim (S := .sel (.var (.there (.there .here))) LA)
          (T := .sel (.var (.there (.there (.there .here)))) LA)
        (.ty_new_elim (.ty_sub (.ty_rec_elim (.ty_var rfl)) .subtyp_and12))
        (.ty_sub (.ty_var rfl) (.subtyp_sel1 (S := .top)
          (.ty_sub (.ty_rec_elim (.ty_var rfl)) .subtyp_and11))))
      .subtyp_top)

/-- **`P2` with no `ty_let_tree`**: two ordinary `let`s, both literals by `ty_new_pub`. -/
def w2_pub : STyA .nil SCl.empty prog .top :=
  .ty_let (.ty_new_pub Mx (cycDefsTy LA lf _ _ rfl) treeX certX)
    (.ty_let (.ty_new_pub My' (cycDefsTy LB lk _ _ rfl) (treeY' _) certY) clientB)

/-- **The execution**: both allocations, `y.k y` returns `y`, `x.f y` returns `y`. -/
theorem w2_run : ∃ γ : PDotU.Store (([],x),x), Reds ⟨[], .nil, prog⟩ ⟨(([],x),x), γ, .path (.var .here)⟩ :=
  ⟨_, .step ⟨_, .red_let_val⟩ (.step ⟨_, .red_let_val⟩
    (.step ⟨_, .red_let_tgt (.red_app (.step (.lookup_sel_v .lookup_var rfl) .refl))⟩
    (.step ⟨_, .red_let_path⟩
    (.step ⟨_, .red_app (.step (.lookup_sel_v .lookup_var rfl) .refl)⟩ .refl))))⟩

end Wall2

end CoPDot.Sealed.Walls

import TermWeaken.Derived
import SrcSubst.Checks
import ResultSource.Candidate
import RelBounds.Two
import NestedRel.Factory
import ListIface.Client

/-!
# Weakening of terms, definitions and trees, exercised (GDOT-30, new)

Instances of `TermWeaken/Terms.lean`, `TermWeaken/Trees.lean`, `TermWeaken/PDot.lean` and
`TermWeaken/Derived.lean`.  Every weakened derivation comes from the general theorems.

* **Under a function binder and a `let`, with a literal in the body.**  `hoisted_fun_weak`: the
  accepted function of GDOT-19 whose body is a `let` of the candidate literal with its nested
  tree (`ty_let_tree`).  `make_weak`: the accepted factory of GDOT-24, whose body is a literal at
  a public type (`ty_new_pub`, nested tree).  `hoisted_body`, `hoisted_body_insert`: the body
  itself, with a variable inserted **one binder down**, by the general theorem at the lifted
  renaming.
* **Whole accepted programs.**  `hoisted_weak`, `older_weak`, `alias_weak`, `ret_weak`,
  `two_weak`, `fac_weak`, `list_weak`: the closed source derivations of GDOT-19, 21, 23, 24 and
  25, under a new variable with any claims.
* **Both tree rules with their accepted witnesses.**  `older_weak` (`ty_let_tree`: the tree
  `Mc`, with a continuation that uses the claim of the tree at `y.n`); `cand_pub_weak`,
  `cyc_pub_weak` (`ty_new_pub`: the trees `Mc` and the relative tree of the cyclic literal, with
  the typing of the allocation variable at the public type).
* **A nested tree whose child uses the strict rules.**  New here, because no accepted tree
  derivation fetches a claim or projects an upper bound in justification mode.  `nest_lit`: a
  literal with a stored literal `{B = o.A}` and the tree that declares `B : ⊥..X` at the child,
  for an older variable `o` with the claim `o.A : ⊥..X`.  The types, definitions and trees are
  given for an anchor path (`WnAt`, `ZnAt`, `MwAt`, `MnAt`), at `o` before the insertion (`o3`)
  and one binder further after it (`o4`).  `nest_upper`: the upper obligation
  `o.A <: X` is `JSub.sel1` at `JPath.claim`, both at the older anchor `o`, strictly below the
  boundary (`anchor_below`).  `nest_child_fits`: the child at **the boundary of the root**,
  which is not the length of the child's scope.  `nest_tree_fits`, `nest_lit`, `nest_let`:
  the tree, the literal by `ty_new_tree`, and a `let` by `ty_let_tree` whose continuation
  fetches the claim of the tree at `y.g`.
  `nest_tree_weak`: the tree after the insertion of a variable, at the length of the new outer
  scope.  `nest_child_weak`: the child after the insertion, by `rn_tree` with
  `(LvRen.outer _).lift`: its boundary is the new boundary of the root.  `nest_upper_weak`: the
  upper obligation after the insertion, the anchor still strictly below (`anchor_below_weak`).
  `nest_upper_above`: a variable inserted **above** the selves leaves the boundary where it was
  (`LvRen.succ`).  `nest_lit_weak`, `nest_let_weak`: the two terms under a new variable with
  claims at every path of the new scope; the older claim is kept (`nest_claim_kept`).
* **An older claim fetched by a term, with fresh claims.**  `claim_fun`, `claim_fun_weak`,
  `claim_under_fun`.
* **Both rules for a nested literal.**  New here.  `opened_defs`: a derivation of the pinned
  pDOT judgment for definitions **opened at the path `z.g`**, whose method reads `z.g`.
  `opened_def`: the rule `SDef.ty_def_new` with it.  `fresh_def`: the same definition by
  `SDef.ty_def_new_fresh`, whose method reads the fresh self.  `opened_lit`, `fresh_lit`: the
  enclosing literal.  `opened_def_weak`, `fresh_def_weak`, `opened_lit_weak`, `fresh_lit_weak`,
  `opened_defs_weak`: their weakenings; the first goes through the renaming of the pDOT
  judgment.
* **Two terms applied.**  `idf`, `idf_ty`: `λ(y : S). y`.  `app_lit_lit`: a function literal
  applied to **the cyclic literal typed by `ty_new_pub`**; `app_let_cand`: a `let` receiver
  applied to the candidate literal with its nested tree.  Neither operand is a path; the second
  is weakened as a term.
-/

namespace TermWeaken

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub)
open SealSource
open SrcWeaken
open RuleAudit (lA lf)
open SelfAlloc (lg lB Δc claim_present)
open SrcSubst (older_claim)
open RelBounds.Counter (claim_weaken)
open RelBounds.Narrow (oneClaim oneClaim_at)
open ResultInterface.Source (single Mc cand cand_defs cand_tree cand_cert hoisted_fun hoisted_prog
  hoisted_src older_prog older_src alias_prog alias_src)
open ResultCore.Candidate (Public)
open ResultSource.Candidate (cand_pub ret_src)
open NestedRel.Factory (make MakeTy make_src fac_prog fac_src)
open RelBounds (cyc_pub)
open RelBounds.Two (two_prog two_src)
open PublicClaim.Cyclic (elit PubE)

variable {s : Sig}

/-! ## Under a function binder and a `let`, with a literal in the body -/

/-- The accepted function `λ(u : ⊤). (let x = cand in x)` of GDOT-19, under a new variable.  The
body is a `let` of a literal with the nested tree `Mc`. -/
def hoisted_fun_weak (V : Ty ([] : Sig))
    (N : Path (([] : Sig),x) → Label → Option (Ty (([] : Sig),x) × Ty (([] : Sig),x))) :
    STy (Ctx.nil.cons V) (SCl.empty.cons N)
      (.val (.lam .top (.lett cand (.path (.var .here))))) (.all .top Public) :=
  weaken_tm V N hoisted_fun

/-- The accepted factory `λ(u : Public). wrap(…)` of GDOT-24, under a new variable.  The body is
a literal at a public type, by `ty_new_pub` with a nested tree. -/
def make_weak (G : Ctx s) (Δ : SCl s) (V : Ty s)
    (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) :
    STy (G.cons V) (Δ.cons N) make MakeTy :=
  weaken_tm V N (make_src G Δ)

/-- The body of the function, in any context: a `let` of the candidate, by `ty_let_tree`. -/
def hoisted_body (G : Ctx s) (Δ : SCl s) : STy G Δ (.lett cand (.path (.var .here))) Public :=
  .ty_let_tree (U := Public) Mc (cand_defs _ _) (cand_tree _ _) (cand_cert _ _)

/-- **The insertion one binder down**: a variable is inserted below the newest variable of the
context, by the general theorem at the lifted renaming, with the conditions of GDOT-28 under the
binder. -/
def hoisted_body_insert (G : Ctx s) (Δ : SCl s) (S V : Ty s)
    (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) :
    STy ((G.cons V).cons S.weaken) (Δ.cons N).lift (.lett cand (.path (.var .here))) Public :=
  rn_tm (hoisted_body (G.cons S) Δ.lift) (Rename.succ (k := .var)).lift
    ((CtxRen.succ_cons G V).cons S) (ClRen.succ_cons Δ N).lift

/-! ## Whole accepted programs -/

section
variable (V : Ty ([] : Sig))
  (N : Path (([] : Sig),x) → Label → Option (Ty (([] : Sig),x) × Ty (([] : Sig),x)))

/-- GDOT-19: the literal bound inside a function. -/
def hoisted_weak : STy (Ctx.nil.cons V) (SCl.empty.cons N) hoisted_prog.weaken .top :=
  weaken_tm V N hoisted_src

/-- GDOT-19: a function returns an older sealed object.  `ty_let_tree` at the root, with a
continuation that uses the claim of the tree. -/
def older_weak : STy (Ctx.nil.cons V) (SCl.empty.cons N) older_prog.weaken .top :=
  weaken_tm V N older_src

/-- GDOT-19: through an alias. -/
def alias_weak : STy (Ctx.nil.cons V) (SCl.empty.cons N) alias_prog.weaken .top :=
  weaken_tm V N alias_src

/-- GDOT-21: the returned candidate. -/
def ret_weak :
    STy (Ctx.nil.cons V) (SCl.empty.cons N) NestedValues.Interface.ret_prog.weaken .top :=
  weaken_tm V N ret_src

/-- GDOT-23: the program with two returned objects. -/
def two_weak : STy (Ctx.nil.cons V) (SCl.empty.cons N) two_prog.weaken .top :=
  weaken_tm V N two_src

/-- GDOT-24: the program with the factory. -/
def fac_weak : STy (Ctx.nil.cons V) (SCl.empty.cons N) fac_prog.weaken .top :=
  weaken_tm V N fac_src

/-- GDOT-25: the list module with its client. -/
def list_weak :
    STy (Ctx.nil.cons V) (SCl.empty.cons N) ListIface.prog.weaken ListIface.Elt :=
  weaken_tm V N ListIface.prog_src

end

/-! ## The rule `ty_new_pub` with its accepted witnesses -/

/-- The candidate at `Public`, by `ty_new_pub` with the nested tree `Mc`, under a new
variable. -/
def cand_pub_weak (G : Ctx s) (Δ : SCl s) (V : Ty s)
    (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) :
    STy (G.cons V) (Δ.cons N) cand Public :=
  weaken_tm V N (cand_pub G Δ)

/-- The cyclic literal of GDOT-23 at its interface, by `ty_new_pub` with its relative tree,
under a new variable.  Its member mentions `o.n`, which is now two binders up. -/
def cyc_pub_weak (G : Ctx s) (Δ : SCl (s,x)) (V : Ty (s,x))
    (N : Path ((s,x),x) → Label → Option (Ty ((s,x),x) × Ty ((s,x),x))) :
    STy ((G.cons Public).cons V) (Δ.cons N) (elit (s := s)).weaken PubE :=
  weaken_tm V N (cyc_pub G Δ)

/-! ## A nested tree whose child uses the strict rules -/

/-- `{A : ⊤..⊤}`: the upper bound of the older claim. -/
abbrev XT {t : Sig} : Ty t := .rcd (.typ lA .top .top)

/-- The older variable `o`, under the root self and the child self. -/
abbrev o3 {t : Sig} : Path (((t,x),x),x) := .var (.there (.there .here))

/-- `{B : q.A..q.A}`, the body of the child, for an anchor path `q` of its scope. -/
abbrev WnAt {u : Sig} (q : Path u) : Ty u := .rcd (.typ lB (.sel q lA) (.sel q lA))

/-- `{ B = q.A }`. -/
abbrev wnAt {u : Sig} (q : Path u) : Defs u := .cons .nil (.typ lB (.sel q lA))

/-- `{g : μ(w. {B : q.A..q.A})}`, the body of the root. -/
abbrev ZnAt {u : Sig} (q : Path (u,x)) : Ty u := .rcd (.trm lg (.mu (WnAt q)))

/-- `{ g = ν(w : {B : q.A..q.A}) { B = q.A } }`. -/
abbrev znAt {u : Sig} (q : Path (u,x)) : Defs u :=
  .cons .nil (.trm lg (.defv (.new (WnAt q) (wnAt q))))

/-- The child's tree: `B : ⊥..X as q.A`. -/
abbrev MwAt {u : Sig} (q : Path (u,x)) : STree u := .node [⟨lB, .sel q lA, .bot, XT⟩] .nil

/-- **The tree**: no declaration at the root; at the field `g`, the child's tree. -/
abbrev MnAt {v : Sig} (q : Path ((v,x),x)) : STree v := .node [] (.cons .nil lg (MwAt q))

/-- The instances at the older variable `o`: under `o`, the root self `z` and the child self
`w`. -/
abbrev Wn {t : Sig} : Ty (((t,x),x),x) := WnAt o3
abbrev wn {t : Sig} : Defs (((t,x),x),x) := wnAt o3
abbrev Zn {t : Sig} : Ty ((t,x),x) := ZnAt o3
abbrev zn {t : Sig} : Defs ((t,x),x) := znAt o3
abbrev Mw {t : Sig} : STree ((t,x),x) := MwAt o3
abbrev Mn {t : Sig} : STree (t,x) := MnAt o3

/-- The literal. -/
abbrev nlit {t : Sig} : Tm (t,x) := .val (.new Zn zn)

/-- The older variable `o` after the insertion of a variable above it: one binder further. -/
abbrev o4 {t : Sig} : Path ((((t,x),x),x),x) := .var (.there (.there (.there .here)))

/-- The claim of `o`, under the root self and the child self, whatever the selves claim. -/
theorem nest_claim {Δ : SCl (s,x)} (h : Δ (.var .here) lA = some (.bot, XT))
    (N₁ : Path ((s,x),x) → Label → Option (Ty ((s,x),x) × Ty ((s,x),x)))
    (N₂ : Path (((s,x),x),x) → Label → Option (Ty (((s,x),x),x) × Ty (((s,x),x),x))) :
    ((Δ.cons N₁).cons N₂) o3 lA = some (.bot, XT) :=
  claim_weaken (claim_weaken h N₁) N₂

/-- **The anchor is strictly below the boundary**: `o` is of the outer scope. -/
theorem anchor_below : level (o3 (t := s)).root < (s,x).length := Nat.lt_succ_self _

/-- **The upper obligation of the child, `o.A <: X`**: the claim of `o` is fetched and its upper
bound projected, both at the older anchor.  `JSub.sel1` at `JPath.claim`. -/
def nest_upper (G : Ctx (((s,x),x),x)) {Δ : SCl (s,x)}
    (h : Δ (.var .here) lA = some (.bot, XT))
    (N₁ : Path ((s,x),x) → Label → Option (Ty ((s,x),x) × Ty ((s,x),x)))
    (N₂ : Path (((s,x),x),x) → Label → Option (Ty (((s,x),x),x) × Ty (((s,x),x),x))) :
    JSub (s,x).length G ((Δ.cons N₁).cons N₂) (.sel o3 lA) XT :=
  .sel1 (.claim (nest_claim h N₁ N₂) anchor_below) anchor_below

/-- **The child fits at the boundary of the root.**  The child's scope has two more variables
than the outer scope; the boundary is the length of the outer scope. -/
def nest_child_fits (G : Ctx ((s,x),x)) {Δ : SCl (s,x)}
    (h : Δ (.var .here) lA = some (.bot, XT))
    (N₁ : Path ((s,x),x) → Label → Option (Ty ((s,x),x) × Ty ((s,x),x))) :
    TreeTy (s,x).length G (Δ.cons N₁) Wn wn Mw :=
  .node (fun e he => by cases List.mem_singleton.mp he; rfl)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
    (single .bot) (single (nest_upper _ h N₁ _)) .nil

/-- **The tree fits.** -/
def nest_tree_fits (G : Ctx (s,x)) {Δ : SCl (s,x)} (h : Δ (.var .here) lA = some (.bot, XT)) :
    TreeTy (s,x).length G Δ Zn zn Mn :=
  .node (fun _ h => nomatch h)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (.cons .nil rfl (nest_child_fits _ h _))

/-- The definitions, in any context and claim environment: the stored literal by the rule under
a fresh self. -/
def nest_defs (G : Ctx ((s,x),x)) (Δ : SCl ((s,x),x)) : SDefs G Δ (.var .here) zn Zn :=
  .ty_defs_one (.ty_def_new_fresh rfl (.ty_defs_one .ty_def_typ))

/-- **The literal at its precise type**, by `ty_new_tree`. -/
def nest_lit (G : Ctx (s,x)) {Δ : SCl (s,x)} (h : Δ (.var .here) lA = some (.bot, XT)) :
    STy G Δ nlit (.mu Zn) :=
  .ty_new_tree Mn (nest_defs _ _) (nest_tree_fits G h)

/-- The claim that the tree gives the bound variable, at `y.g`. -/
theorem nest_tree_claim (Δ : SCl (s,x)) :
    (Δ.cons (claims (Mn (t := s)).flat)) ((Path.var .here).sel lg) lB = some (.bot, XT) := rfl

/-- **A `let` of the literal**, by `ty_let_tree`: the continuation fetches the claim of the tree
at `y.g`. -/
def nest_let (G : Ctx (s,x)) {Δ : SCl (s,x)} (h : Δ (.var .here) lA = some (.bot, XT)) :
    STy G Δ (.lett nlit (.path ((Path.var .here).sel lg))) .top :=
  .ty_let_tree (U := .top) Mn (nest_defs _ _) (nest_tree_fits G h)
    (.ty_sub (.ty_claim (nest_tree_claim Δ)) .subtyp_top)

/-- The environment of the example: one claim, `o.A : ⊥..X`. -/
abbrev Δo {t : Sig} : SCl (t,x) := oneClaim (.var .here) lA (.bot, XT)

theorem o_claim : (Δo (t := s)) (.var .here) lA = some (.bot, XT) := oneClaim_at _ _ _

/-- **The older claim is kept** next to claims at every path of the new scope. -/
theorem nest_claim_kept :
    ((Δo (t := s)).cons Nall) (.var (.there .here)) lA = some (.bot, XT) :=
  claim_weaken o_claim Nall

/-- **The tree after the insertion of a variable below its self**, by `rn_tree`: the boundary
is the length of the new outer scope. -/
def nest_tree_weak (G : Ctx (s,x)) (V : Ty (s,x))
    (N : Path ((s,x),x) → Label → Option (Ty ((s,x),x) × Ty ((s,x),x))) :
    TreeTy ((s,x),x).length (G.cons V) (Δo.cons N) (ZnAt o4) (znAt o4) (MnAt o4) :=
  rn_tree (nest_tree_fits G o_claim) (Rename.succ (k := .var)) (CtxRen.succ_cons G V)
    (ClRen.succ_cons Δo N) (LvRen.outer _) (Nat.le_refl _)

/-- **The child after the insertion of a variable below the selves**, by `rn_tree` at the lifted
renaming.  Its boundary is the new boundary of the root, one more than before; the level
condition is `LvRen.outer` lifted under the child's parent.  The anchor is one binder further in
the types, the definitions and the tree. -/
def nest_child_weak (G : Ctx (s,x)) (V : Ty (s,x))
    (N : Path ((s,x),x) → Label → Option (Ty ((s,x),x) × Ty ((s,x),x))) :
    TreeTy ((s,x),x).length ((G.cons V).consSelf (ZnAt o4))
      ((Δo.cons N).cons (claims (MnAt (v := ((s,x),x)) o4).flat))
      (WnAt o4) (wnAt o4) (MwAt o4) :=
  rn_tree (nest_child_fits (G.consSelf Zn) o_claim (claims Mn.flat))
    (Rename.succ (k := .var)).lift
    ((CtxRen.succ_cons G V).consSelf Zn)
    (clRen_cons_tree (ClRen.succ_cons Δo N) Mn)
    ((LvRen.outer (Rename.succ (k := .var))).lift (Nat.lt_succ_self _))
    (Nat.le_succ _)

/-- **The anchor after the insertion is still strictly below the boundary.** -/
theorem anchor_below_weak :
    level ((o3 (t := s)).rename (Rename.succ (k := .var)).lift.lift).root < ((s,x),x).length :=
  ((LvRen.outer (Rename.succ (k := .var))).lift (Nat.lt_succ_self _)).old_root anchor_below

/-- **The upper obligation after the insertion**: `o.A <: X` at the new boundary, with the
claim of `o` fetched at the renamed anchor. -/
def nest_upper_weak (G : Ctx (s,x)) (V : Ty (s,x))
    (N : Path ((s,x),x) → Label → Option (Ty ((s,x),x) × Ty ((s,x),x))) :
    JSub ((s,x),x).length (((G.cons V).consSelf (ZnAt o4)).consSelf (WnAt o4))
      (((Δo.cons N).cons (claims (MnAt (v := ((s,x),x)) o4).flat)).cons
        (claims (MwAt (u := (((s,x),x),x)) o4).flat))
      (.sel o4 lA) XT :=
  rn_jsub (nest_upper ((G.consSelf Zn).consSelf Wn) o_claim (claims Mn.flat) (claims Mw.flat))
    (Rename.succ (k := .var)).lift.lift
    (((CtxRen.succ_cons G V).consSelf Zn).consSelf Wn)
    (clRen_cons_tree (clRen_cons_tree (ClRen.succ_cons Δo N) Mn) Mw)
    ((LvRen.outer (Rename.succ (k := .var))).lift (Nat.lt_succ_self _))

/-- **A variable inserted above the selves leaves the boundary where it was.** -/
def nest_upper_above (G : Ctx (((s,x),x),x)) (V : Ty (((s,x),x),x))
    (N₁ : Path ((s,x),x) → Label → Option (Ty ((s,x),x) × Ty ((s,x),x)))
    (N₂ : Path (((s,x),x),x) → Label → Option (Ty (((s,x),x),x) × Ty (((s,x),x),x)))
    (N₃ : Path ((((s,x),x),x),x) → Label →
      Option (Ty ((((s,x),x),x),x) × Ty ((((s,x),x),x),x))) :
    JSub (s,x).length (G.cons V) (((Δo.cons N₁).cons N₂).cons N₃) (.sel o4 lA) XT :=
  rn_jsub (nest_upper G o_claim N₁ N₂) Rename.succ (CtxRen.succ_cons G V)
    (ClRen.succ_cons _ N₃) (LvRen.succ _)

/-- **The literal under a new variable**, with claims at every path of the new scope.  The
weakened literal and its type have the anchor one binder further. -/
def nest_lit_weak (G : Ctx (s,x)) (V : Ty (s,x)) :
    STy (G.cons V) (Δo.cons Nall) (.val (.new (ZnAt o4) (znAt o4))) (.mu (ZnAt o4)) :=
  weaken_tm V Nall (nest_lit G o_claim)

/-- **The `let` under a new variable.** -/
def nest_let_weak (G : Ctx (s,x)) (V : Ty (s,x)) :
    STy (G.cons V) (Δo.cons Nall)
      (.lett (.val (.new (ZnAt o4) (znAt o4))) (.path ((Path.var .here).sel lg))) .top :=
  weaken_tm V Nall (nest_let G o_claim)

/-! ## An older claim fetched by a term, with fresh claims -/

/-- `λ(u : ⊤). x : ∀(u : ⊤) {B : ⊤..⊤}`: the body is the claim of the older variable `x`. -/
def claim_fun (G : Ctx (s,x)) :
    STy G Δc (.val (.lam .top (.path (.var (.there .here)))))
      (.all .top (.rcd (.typ lB .top .top))) :=
  .ty_all_intro (.ty_claim older_claim)

/-- **The function under a new variable with claims everywhere**: the body fetches the older
claim, now two binders up. -/
def claim_fun_weak (G : Ctx (s,x)) (V : Ty (s,x)) :
    STy (G.cons V) (Δc.cons Nall) (.val (.lam .top (.path (.var (.there (.there .here))))))
      (.all .top (.rcd (.typ lB .top .top))) :=
  weaken_tm V Nall (claim_fun G)

/-- The claim that the weakened body fetches: the older entry, not the fresh one. -/
theorem claim_under_fun :
    ((Δc (s := s)).cons Nall).lift (.var (.there (.there .here))) lB = some (.top, .top) :=
  claim_weaken old_claim_kept (fun _ _ => none)

/-! ## Both rules for a nested literal -/

/-- `{A : ⊤..⊤} ∧ {f : ∀(x : ⊤) w.A}`, under the outer self `z` and the self `w`. -/
abbrev Tin {t : Sig} : Ty ((t,x),x) :=
  .and (.rcd (.typ lA .top .top)) (.rcd (.trm lf (.all .top (.sel (.var (.there .here)) lA))))

/-- `{ A = ⊤; f = λ(x : ⊤). x }`. -/
abbrev dsin {t : Sig} : Defs ((t,x),x) :=
  .cons (.cons .nil (.typ lA .top)) (.trm lf (.defv (.lam .top (.path (.var .here)))))

/-- `{g : μ(w. Tin)}`, under the outer self. -/
abbrev Tout {t : Sig} : Ty (t,x) := .rcd (.trm lg (.mu Tin))

/-- `{ g = ν(w : Tin) dsin }`. -/
abbrev dsout {t : Sig} : Defs (t,x) := .cons .nil (.trm lg (.defv (.new Tin dsin)))

/-- The path of the stored literal, `z.g`. -/
abbrev zg {t : Sig} : Path (t,x) := (Path.var .here).sel lg

/-- In pDOT, under the outer self and the parameter: `z.g : {A : ⊤..⊤}`, from the type of the
outer self, unfolded at `z.g`. -/
def zg_A (G : Ctx s) :
    HasTy ((G.consSelf Tout).cons .top) (.path ((Path.var (.there .here)).sel lg))
      (.rcd (.typ lA .top .top)) :=
  .ty_sub
    (.ty_rec_elim (T := Tin) (.ty_new_elim (.ty_var rfl)))
    .subtyp_and11

/-- **The definitions opened at `z.g`, in the pinned pDOT judgment**: the method has the type
`∀(x : ⊤) z.g.A`, and `⊤ <: z.g.A` is read from the path of the literal. -/
def opened_defs (G : Ctx s) :
    DefsTy (G.consSelf Tout) zg (dsin.substPath zg) (Tin.substPath zg) :=
  .ty_defs_cons (.ty_defs_one .ty_def_typ)
    (.ty_def_all
      (.ty_all_intro
        (.ty_sub (.ty_var rfl) (.subtyp_trans .subtyp_top (.subtyp_sel2 (T := .top) (zg_A G))))))
    rfl

/-- **The stored literal by the opened rule**, `SDef.ty_def_new`, with the pDOT derivation. -/
def opened_def (G : Ctx s) (Δ : SCl (s,x)) :
    SDef (G.consSelf Tout) Δ (.var .here) (.trm lg (.defv (.new Tin dsin))) (.trm lg (.mu Tin)) :=
  .ty_def_new rfl (opened_defs G)

/-- **The same definition by the rule under a fresh self**, `SDef.ty_def_new_fresh`: the method
reads the fresh self. -/
def fresh_def (G : Ctx (s,x)) (Δ : SCl (s,x)) :
    SDef G Δ (.var .here) (.trm lg (.defv (.new Tin dsin))) (.trm lg (.mu Tin)) :=
  .ty_def_new_fresh rfl
    (.ty_defs_cons (.ty_defs_one .ty_def_typ)
      (.ty_def_all
        (.ty_all_intro
          (.ty_sub (.ty_var rfl)
            (.subtyp_trans .subtyp_top
              (.subtyp_sel2 (T := .top)
                (.ty_sub (.ty_var (x := .there .here) rfl) .subtyp_and11))))))
      rfl)

/-- The enclosing literal, with its stored literal typed by the opened rule. -/
def opened_lit (G : Ctx s) (Δ : SCl s) : STy G Δ (.val (.new Tout dsout)) (.mu Tout) :=
  .ty_new_intro (.ty_defs_one (opened_def G Δ.lift))

/-- The enclosing literal, with its stored literal typed under a fresh self. -/
def fresh_lit (G : Ctx s) (Δ : SCl s) : STy G Δ (.val (.new Tout dsout)) (.mu Tout) :=
  .ty_new_intro (.ty_defs_one (fresh_def _ Δ.lift))

/-- **The pDOT derivation under a new variable**, by the renaming of the pinned judgment.  The
path of the literal and the opened type are renamed. -/
def opened_defs_weak (G : Ctx s) (V : Ty (s,x)) :
    DefsTy ((G.consSelf Tout).cons V) ((Path.var (.there .here)).sel lg)
      ((dsin.substPath zg).rename Rename.succ) ((Tin.substPath zg).rename Rename.succ) :=
  prn_defs (opened_defs G) Rename.succ (CtxRen.succ_cons (G.consSelf Tout) V)

/-- **The opened rule under a new variable**: the definition is at the weakened self. -/
def opened_def_weak (G : Ctx s) (Δ : SCl (s,x)) (V : Ty (s,x))
    (N : Path ((s,x),x) → Label → Option (Ty ((s,x),x) × Ty ((s,x),x))) :
    SDef ((G.consSelf Tout).cons V) (Δ.cons N) (.var (.there .here))
      (.trm lg (.defv (.new Tin dsin))) (.trm lg (.mu Tin)) :=
  weaken_def V N (opened_def G Δ)

/-- The rule under a fresh self, under a new variable. -/
def fresh_def_weak (G : Ctx (s,x)) (Δ : SCl (s,x)) (V : Ty (s,x))
    (N : Path ((s,x),x) → Label → Option (Ty ((s,x),x) × Ty ((s,x),x))) :
    SDef (G.cons V) (Δ.cons N) (.var (.there .here))
      (.trm lg (.defv (.new Tin dsin))) (.trm lg (.mu Tin)) :=
  weaken_def V N (fresh_def G Δ)

/-- **The enclosing literal under a new variable**, through the opened rule. -/
def opened_lit_weak (G : Ctx s) (Δ : SCl s) (V : Ty s)
    (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) :
    STy (G.cons V) (Δ.cons N) (.val (.new Tout dsout)) (.mu Tout) :=
  weaken_tm V N (opened_lit G Δ)

/-- The enclosing literal under a new variable, through the rule under a fresh self. -/
def fresh_lit_weak (G : Ctx s) (Δ : SCl s) (V : Ty s)
    (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) :
    STy (G.cons V) (Δ.cons N) (.val (.new Tout dsout)) (.mu Tout) :=
  weaken_tm V N (fresh_lit G Δ)

/-- The enclosing literal under a new self. -/
def opened_lit_weak_self (G : Ctx s) (Δ : SCl s) (W : Ty (s,x))
    (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) :
    STy (G.consSelf W) (Δ.cons N) (.val (.new Tout dsout)) (.mu Tout) :=
  weaken_self_tm W N (opened_lit G Δ)

/-! ## Two terms applied -/

/-- `λ(y : S). y`. -/
abbrev idf {t : Sig} (S : Ty t) : Tm t := .val (.lam S (.path (.var .here)))

/-- `λ(y : S). y : ∀(y : S) S↑`. -/
def idf_ty (G : Ctx s) (Δ : SCl s) (S : Ty s) : STy G Δ (idf S) (.all S S.weaken) :=
  .ty_all_intro (.ty_var rfl)

/-- **A function literal applied to the cyclic literal**:
`let f = λ(y : PubE). y in let x = e↑ in f x : PubE`, for `o : Public`.  Neither operand is a
path.  The second is the literal of GDOT-23, typed by `ty_new_pub` with its relative tree, and
weakened under `f` as a term. -/
def app_lit_lit (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons Public) Δ
      (.lett (idf PubE) (.lett (elit (s := s)).weaken (.app (.var (.there .here)) (.var .here))))
      PubE :=
  app2_let (idf_ty _ _ PubE) (cyc_pub G Δ)

/-- **A `let` receiver applied to the candidate literal**:
`let f = (let g = λ(y : Public). y in g) in let x = cand↑ in f x : Public`.  The second operand
has the nested tree `Mc`. -/
def app_let_cand (G : Ctx s) (Δ : SCl s) :
    STy G Δ
      (.lett (.lett (idf Public) (.path (.var .here)))
        (.lett (cand (s := s)).weaken (.app (.var (.there .here)) (.var .here))))
      Public :=
  app2_let (.ty_let (idf_ty _ _ Public) (.ty_var rfl)) (cand_pub G Δ)

end TermWeaken

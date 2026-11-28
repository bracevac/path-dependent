import TermSubst.Terms
import TermSubst.Sep
import TermWeaken.Checks

/-!
# Substitution in terms, definitions and trees, exercised (GDOT-31, new)

Instances of `TermSubst/Terms.lean`, `TermSubst/Trees.lean`, `TermSubst/PDot.lean` and
`TermSubst/Sep.lean`.  Every substituted derivation comes from the general theorems.  The stated
result types are written out with the substituted paths.

* **A field path in a term that is not a path.**  `idA_subst`: `λ(u : x.A). u` at `x := y.a`:
  the annotation and the type change to `y.a.A`.  `letA_subst`: the same under a `let`.
  `idA_inner_subst`: the removal **one binder down**, by the general theorem at the lifted
  substitution.
* **The strict nested tree of GDOT-30.**  The literal whose child fetches the claim of an older
  `o` and projects its upper bound, with **the anchor `o` removed** at a path `p`.  The claim
  is rooted at the removed variable, so the claim condition is the conditional
  `ClSub.one_cons`, with its hypothesis proved for this pair of environments
  (`anchor_claim`, `anchor_compat`): the target has the claim `p.A : ⊥..X`.  Nothing is exported
  without that hypothesis.  `nest_lit_subst` (`ty_new_pub`), `nest_let_subst` (`ty_let_tree`,
  the continuation fetching the claim of the tree), `nest_lit_field` at the field path `y.a`.
  `nest_child_subst`: the child after the removal, at **the boundary of the root**, which is
  now the length of the shorter outer scope.  `anchor_below_subst`: the root of the substituted
  anchor is strictly below it.
* **`ty_new_pub` with an accepted tree that mentions the removed variable.**  `cyc_pub_subst`:
  the cyclic literal of GDOT-23, whose relative tree has the bound `o.n.A`, at `o := y.a`.
  `cyc_pub_open_free`: its derivation does not use the opened rule.
* **An outer claim fetched by a term.**  `claim_lam`, `claim_lam_subst`: the claim of an older
  `o` is fetched under a parameter whose annotation mentions the removed variable.
* **Both rules for a nested literal, reading the removed variable.**  `xopened_defs`: a pDOT
  derivation for definitions opened at `z.g` whose method reads `x`.  `xopened_def`,
  `xopened_lit`: the opened rule.  `xfresh_def`, `xfresh_lit`: the same literal by the rule
  under a fresh self.
  `xopened_lit_subst`, `xopened_def_subst`: **the opened derivation at `x := y.a`, a path typed
  in pDOT**, by the complete theorem.  `xfresh_lit_claim`: **the derivation under a fresh self
  at `x := o`, a path typed only by a claim**, by the fragment theorem.
* **What the pDOT hypothesis excludes.**  `opened_claim_only`: at `x := o` with `o` typed only
  by a claim, the derivation by the opened rule is outside both theorems: it uses the opened
  rule, and `o` has no pDOT typing (`claim_only_path`).  At this instance the substituted
  sequent **has** a derivation, the one from the other rule.  So the exclusion is of a route,
  not of the sequent.
* **A second instance outside both theorems.**  `cand_lit`: a literal whose stored literal
  is typed by the opened rule, where the type of one method mentions the stored literal both
  through its self and through its path, and another method reads the removed variable.
  `cand_lit_subst`: at a path typed in pDOT, by the complete theorem.  `cand_outside`: at `o`
  typed only by a claim the instance is outside both theorems.  Its substituted sequent has a
  derivation, with an interface tree: `TermSubst/Candidate.lean` (GDOT-31-R1).
* **Opening definitions at a field path.**  `self_defs`: the definitions
  `{ A = ⊤; f = λ(x : ⊤). x }` under the self, the method reading the self.
  `opened_at_field`: at `y.a`, in the extended judgment.  `self_defs_pdot`,
  `opened_from_self`: the same definitions under the self in pDOT, and from them the opened
  rule for the stored literal of an enclosing literal.
-/

namespace TermSubst

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub)
open SealSource
open SrcWeaken (TA Xa la arg_ty cons_at_new)
open SrcSubst (ya Fa older_claim2)
open RuleAudit (lA lf)
open SelfAlloc (lg lB Δc claim_present)
open RelBounds.Narrow (oneClaim oneClaim_at)
open RelBounds (cyc_pub fCyc litOf)
open ResultCore.Candidate (Public)
open PublicClaim.Cyclic (PubE)
open LocSeals.Witness (LA ln)
open TermWeaken (XT o3 WnAt wnAt ZnAt znAt MwAt MnAt Wn wn Zn zn Mw Mn nlit Δo o_claim
  anchor_below nest_child_fits nest_lit nest_let)

variable {s : Sig}

/-! ## A field path in a term that is not a path -/

/-- `λ(u : x.A). u : ∀(u : x.A) x.A`, for `x : {A : ⊤..⊤}`. -/
def idA (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons TA) Δ (.val (.lam (.sel (.var .here) lA) (.path (.var .here))))
      (.all (.sel (.var .here) lA) (.sel (.var (.there .here)) lA)) :=
  .ty_all_intro (.ty_var rfl)

/-- **`λ(u : y.a.A). u : ∀(u : y.a.A) y.a.A`**: the annotation of the function and its type
change with the replacement. -/
def idA_subst (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons Xa) Δ (.val (.lam (.sel ya lA) (.path (.var .here))))
      (.all (.sel ya lA) (.sel ((Path.var (.there .here)).sel la) lA)) :=
  subst_tm (arg_ty G Δ) (idA (G.cons Xa) Δ.lift) rfl

/-- `let v = λ(u : x.A). u in v`. -/
def letA (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons TA) Δ
      (.lett (.val (.lam (.sel (.var .here) lA) (.path (.var .here)))) (.path (.var .here)))
      (.all (.sel (.var .here) lA) (.sel (.var (.there .here)) lA)) :=
  .ty_let (idA G Δ) (.ty_var rfl)

/-- **The same under a `let`.** -/
def letA_subst (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons Xa) Δ
      (.lett (.val (.lam (.sel ya lA) (.path (.var .here)))) (.path (.var .here)))
      (.all (.sel ya lA) (.sel ((Path.var (.there .here)).sel la) lA)) :=
  subst_tm (arg_ty G Δ) (letA (G.cons Xa) Δ.lift) rfl

/-- The function under one more variable: `x` is one binder up. -/
def idA_inner (G : Ctx s) (S : Ty (s,x)) (Δ : SCl ((s,x),x)) :
    STy ((G.cons TA).cons S) Δ
      (.val (.lam (.sel (.var (.there .here)) lA) (.path (.var .here))))
      (.all (.sel (.var (.there .here)) lA) (.sel (.var (.there (.there .here))) lA)) :=
  .ty_all_intro (.ty_var rfl)

/-- **The removal one binder down**: by the general theorem at the lifted substitution; the
declaration of the remaining variable is substituted. -/
def idA_inner_subst (G : Ctx s) (S : Ty ((s,x),x)) (Δ : SCl (s,x)) :
    STy ((G.cons Xa).cons (S.subst (PathSubst.one ya))) Δ.lift
      (.val (.lam (.sel ((Path.var (.there .here)).sel la) lA) (.path (.var .here))))
      (.all (.sel ((Path.var (.there .here)).sel la) lA)
        (.sel ((Path.var (.there (.there .here))).sel la) lA)) :=
  sb_tm_frag (idA_inner (G.cons Xa) S Δ.lift.lift) rfl (PathSubst.one ya).lift
    ((SrcSubst.CtxSub.one_cons (arg_ty G Δ)).cons S) (SrcSubst.ClSub.one Δ ya).lift

/-! ## The strict nested tree, with its anchor removed -/

/-- The source environment: the claim `o.A : ⊥..X` at the variable that is removed. -/
theorem anchor_claim (Δ₀ : SCl s) : (Δ₀.cons Δo) (.var .here) lA = some (.bot, XT) :=
  (cons_at_new Δ₀ Δo lA rfl).trans o_claim

/-- **The claim condition for the removed anchor**: the hypothesis of `ClSub.one_cons`, for the
source claim `o.A : ⊥..X` and a target that has `p.A : ⊥..X`. -/
theorem anchor_compat (p : Path s) :
    ∀ (l : Path (s,x)) (A : Label) (L U : Ty (s,x)), unweaken l = none →
      (Δo (t := s)) l A = some (L, U) →
      (oneClaim p lA (.bot, XT)) (l.subst (PathSubst.one p)) A
        = some (L.substPath p, U.substPath p) := by
  intro l A L U _ h
  have h' : oneClaim (.var .here) lA (.bot, XT) l A = some (L, U) := h
  unfold oneClaim at h'
  by_cases hk : l = .var .here ∧ A = lA
  · rw [if_pos hk] at h'
    obtain ⟨rfl, rfl⟩ := hk
    cases h'
    exact oneClaim_at p lA (.bot, XT)
  · rw [if_neg hk] at h'
    cases h'

/-- **The literal with its anchor at `p`** (`ty_new_pub`): the child's bound is `p.A`, two
binders up.  The target environment has the claim `p.A : ⊥..X`. -/
def nest_lit_subst (G : Ctx s) (V : Ty s) {p : Path s}
    (hp : STy G (oneClaim p lA (.bot, XT)) (.path p) V) :
    STy G (oneClaim p lA (.bot, XT))
      (.val (.new (ZnAt (p.rename Rename.succ |>.rename Rename.succ))
        (znAt (p.rename Rename.succ |>.rename Rename.succ))))
      (.mu (ZnAt (p.rename Rename.succ |>.rename Rename.succ))) :=
  sb_tm_frag (nest_lit (G.cons V) (anchor_claim _)) rfl (PathSubst.one p)
    (SrcSubst.CtxSub.one_cons hp) (SrcSubst.ClSub.one_cons _ Δo p (anchor_compat p))

/-- **A `let` of the literal with its anchor at `p`** (`ty_let_tree`): the continuation fetches
the claim of the substituted tree at `y.g`. -/
def nest_let_subst (G : Ctx s) (V : Ty s) {p : Path s}
    (hp : STy G (oneClaim p lA (.bot, XT)) (.path p) V) :
    STy G (oneClaim p lA (.bot, XT))
      (.lett (.val (.new (ZnAt (p.rename Rename.succ |>.rename Rename.succ))
        (znAt (p.rename Rename.succ |>.rename Rename.succ))))
        (.path ((Path.var .here).sel lg))) .top :=
  sb_tm_frag (nest_let (G.cons V) (anchor_claim _)) rfl (PathSubst.one p)
    (SrcSubst.CtxSub.one_cons hp) (SrcSubst.ClSub.one_cons _ Δo p (anchor_compat p))

/-- **At the field path `y.a`**: the stored literal is `{ B = y.a.A }`. -/
def nest_lit_field (G : Ctx s) :
    STy (G.cons (Fa .top)) (oneClaim ya lA (.bot, XT))
      (.val (.new (ZnAt ((Path.var (.there (.there .here))).sel la))
        (znAt ((Path.var (.there (.there .here))).sel la))))
      (.mu (ZnAt ((Path.var (.there (.there .here))).sel la))) :=
  nest_lit_subst (G.cons (Fa .top)) .top (.ty_new_elim (.ty_var rfl))

/-- **The child after the removal, at the boundary of the root.**  The outer scope is shorter by
one; the boundary is its length; the child's scope is two longer. -/
def nest_child_subst (G : Ctx s) (V : Ty s) (p : Path s) :
    TreeTy s.length (G.consSelf (ZnAt (p.rename Rename.succ |>.rename Rename.succ)))
      ((oneClaim p lA (.bot, XT)).cons
        (claims (MnAt (v := s) (p.rename Rename.succ |>.rename Rename.succ)).flat))
      (WnAt (p.rename Rename.succ |>.rename Rename.succ))
      (wnAt (p.rename Rename.succ |>.rename Rename.succ))
      (MwAt (p.rename Rename.succ |>.rename Rename.succ)) :=
  sb_tree (nest_child_fits ((G.cons V).consSelf Zn) (anchor_claim _) (claims Mn.flat))
    (PathSubst.one p).lift
    (clSub_cons_tree (SrcSubst.ClSub.one_cons _ Δo p (anchor_compat p)) Mn)
    ((LvSub.outer (PathSubst.one p) (G.cons V) G Zn).lift (Nat.lt_succ_self _) Wn)
    (Nat.le_succ _)

/-- **The root of the substituted anchor is strictly below the new boundary.** -/
theorem anchor_below_subst (G : Ctx s) (V : Ty s) (p : Path s) :
    level ((o3 (t := s)).subst (PathSubst.one p).lift.lift).root < s.length :=
  ((LvSub.outer (PathSubst.one p) (G.cons V) G Zn).lift (Nat.lt_succ_self _) Wn).old_root
    anchor_below

/-! ## `ty_new_pub` with an accepted tree that mentions the removed variable -/

/-- A literal typed by `ty_new_pub` uses the opened rule exactly when its definitions do: the
third premise is the typing of a path. -/
theorem new_pub_open {G : Ctx s} {Δ : SCl s} {T : Ty (s,x)} {ds : Defs (s,x)} {V : Ty s}
    (M : STree s) (dd : SDefs (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T)
    (dt : TreeTy s.length G Δ T ds M)
    (dv : STy (G.cons (.mu T)) (Δ.cons (claims M.flat)) (.path (.var .here)) V.weaken) :
    tmOpened (STy.ty_new_pub M dd dt dv) = defsOpened dd := by
  show (defsOpened dd || tmOpened dv) = defsOpened dd
  rw [tmOpened_path dv trivial]
  cases defsOpened dd <;> rfl

/-- The accepted derivation of the cyclic literal does not use the opened rule. -/
theorem cyc_pub_open_free (G : Ctx s) (Δ : SCl (s,x)) : tmOpened (cyc_pub G Δ) = false :=
  (new_pub_open _ _ _ _).trans rfl

/-- **The cyclic literal of GDOT-23 at `o := y.a`**, for `y : {a : Public}`.  Its member, its
relative tree and the typing of its allocation variable have `y.a.n.A` in place of `o.n.A`. -/
def cyc_pub_subst (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons (Fa Public)) Δ (litOf fCyc (.sel (ya.sel ln) LA)) PubE :=
  subst_tm (V := Public) (.ty_new_elim (.ty_var rfl)) (cyc_pub (G.cons (Fa Public)) Δ.lift)
    (cyc_pub_open_free _ _)

/-! ## An outer claim fetched by a term -/

/-- `λ(u : x.A). o : ∀(u : x.A) {B : ⊤..⊤}`: the body is the claim of the older `o`; the
annotation mentions `x`. -/
def claim_lam (G : Ctx (s,x)) :
    STy (G.cons TA) Δc.lift
      (.val (.lam (.sel (.var .here) lA) (.path (.var (.there (.there .here))))))
      (.all (.sel (.var .here) lA) (.rcd (.typ lB .top .top))) :=
  .ty_all_intro (.ty_claim older_claim2)

/-- **At `x := o.a`**: the claim of `o` is fetched under the parameter, in the outer
environment. -/
def claim_lam_subst (G : Ctx s) :
    STy (G.cons Xa) Δc (.val (.lam (.sel ya lA) (.path (.var (.there .here)))))
      (.all (.sel ya lA) (.rcd (.typ lB .top .top))) :=
  subst_tm (arg_ty G Δc) (claim_lam (G.cons Xa)) rfl

/-! ## Both rules for a nested literal, reading the removed variable -/

/-- `{B : ⊤..⊤}`. -/
abbrev TB {t : Sig} : Ty t := .rcd (.typ lB .top .top)

/-- `{f : ∀(u : ⊤) q.B}`, the body of the stored literal, for a path `q` given under the
parameter. -/
abbrev TnAt {u : Sig} (q : Path (u,x)) : Ty u := .rcd (.trm lf (.all .top (.sel q lB)))

/-- `{ f = λ(u : ⊤). u }`. -/
abbrev dnf {u : Sig} : Defs u := .cons .nil (.trm lf (.defv (.lam .top (.path (.var .here)))))

/-- `{g : μ(w. {f : ∀(u : ⊤) q.B})}`, the body of the enclosing literal. -/
abbrev TrAt {u : Sig} (q : Path (((u,x),x),x)) : Ty (u,x) := .rcd (.trm lg (.mu (TnAt q)))

/-- `{ g = ν(w : {f : ∀(u : ⊤) q.B}) { f = λ(u : ⊤). u } }`. -/
abbrev drAt {u : Sig} (q : Path (((u,x),x),x)) : Defs (u,x) :=
  .cons .nil (.trm lg (.defv (.new (TnAt q) dnf)))

/-- The removed variable `x`, under the enclosing self, the self of the stored literal and the
parameter. -/
abbrev x4 {t : Sig} : Path ((((t,x),x),x),x) := .var (.there (.there (.there .here)))

/-- The path of the stored literal, `z.g`. -/
abbrev zg {t : Sig} : Path (t,x) := (Path.var .here).sel lg

/-- **The definitions opened at `z.g`, in pDOT, reading the removed variable**: the method has
the type `∀(u : ⊤) x.B`, and `⊤ <: x.B` is read from `x : {B : ⊤..⊤}` by the pDOT variable
rule. -/
def xopened_defs (G : Ctx s) :
    DefsTy ((G.cons TB).consSelf (TrAt x4)) zg
      ((dnf (u := (((s,x),x),x))).substPath zg) ((TnAt (x4 (t := s))).substPath zg) :=
  .ty_defs_one
    (.ty_def_all
      (.ty_all_intro
        (.ty_sub (.ty_var rfl)
          (.subtyp_trans .subtyp_top
            (.subtyp_sel2 (T := .top) (.ty_var (x := .there (.there .here)) rfl))))))

/-- The stored literal by the opened rule. -/
def xopened_def (G : Ctx s) (Δ : SCl ((s,x),x)) :
    SDef ((G.cons TB).consSelf (TrAt x4)) Δ (.var .here)
      (.trm lg (.defv (.new (TnAt x4) dnf))) (.trm lg (.mu (TnAt x4))) :=
  .ty_def_new rfl (xopened_defs G)

/-- The same definition by the rule under a fresh self: the method reads `x` in the extended
judgment. -/
def xfresh_def (G : Ctx s) (Δ : SCl ((s,x),x)) :
    SDef ((G.cons TB).consSelf (TrAt x4)) Δ (.var .here)
      (.trm lg (.defv (.new (TnAt x4) dnf))) (.trm lg (.mu (TnAt x4))) :=
  .ty_def_new_fresh rfl
    (.ty_defs_one
      (.ty_def_all
        (.ty_all_intro
          (.ty_sub (.ty_var rfl)
            (.subtyp_trans .subtyp_top
              (.subtyp_sel2 (T := .top) (.ty_var (x := .there (.there (.there .here))) rfl)))))))

/-- The enclosing literal, by the opened rule. -/
def xopened_lit (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons TB) Δ (.val (.new (TrAt x4) (drAt x4))) (.mu (TrAt x4)) :=
  .ty_new_intro (.ty_defs_one (xopened_def G Δ.lift))

/-- The enclosing literal, by the rule under a fresh self. -/
def xfresh_lit (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons TB) Δ (.val (.new (TrAt x4) (drAt x4))) (.mu (TrAt x4)) :=
  .ty_new_intro (.ty_defs_one (xfresh_def G Δ.lift))

/-- The replacement `y.a`, under the enclosing self, the stored self and the parameter. -/
abbrev ya4 {t : Sig} : Path ((((t,x),x),x),x) := (Path.var (.there (.there (.there .here)))).sel la

/-- `y.a : {B : ⊤..⊤}` **in pDOT**, for `y : {a : {B : ⊤..⊤}}`. -/
def ya_pdot (G : Ctx s) : HasTy (G.cons (Fa TB)) (.path ya) TB := .ty_new_elim (.ty_var rfl)

/-- **The literal by the opened rule, at `x := y.a`**: by the complete theorem, with the path
typed in pDOT.  The pDOT premise of the opened rule is substituted in pDOT. -/
def xopened_lit_subst (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons (Fa TB)) Δ (.val (.new (TrAt ya4) (drAt ya4))) (.mu (TrAt ya4)) :=
  subst_tm_pdot (ya_pdot G) (xopened_lit (G.cons (Fa TB)) Δ.lift)

/-- **The definition by the opened rule, at `x := y.a`.** -/
def xopened_def_subst (G : Ctx s) (Δ : SCl (s,x)) :
    SDef ((G.cons (Fa TB)).consSelf (TrAt ya4)) Δ.lift (.var .here)
      (.trm lg (.defv (.new (TnAt ya4) dnf))) (.trm lg (.mu (TnAt ya4))) :=
  sb_def_pdot (xopened_def (G.cons (Fa TB)) Δ.lift.lift) (PathSubst.one ya).lift
    ((PCtxSub.one_cons (ya_pdot G)).consSelf (TrAt x4)) (SrcSubst.ClSub.one Δ ya).lift

/-- The replacement `o`, under the three binders. -/
abbrev o4 {t : Sig} : Path ((((t,x),x),x),x) := .var (.there (.there (.there .here)))

/-- **The literal by the rule under a fresh self, at `x := o`, a path typed only by a claim**:
by the fragment theorem.  For `o : ⊤` with the claim `o.B : ⊤..⊤`. -/
def xfresh_lit_claim :
    STy (Ctx.nil.cons (.top : Ty ([] : Sig))) Δc (.val (.new (TrAt o4) (drAt o4)))
      (.mu (TrAt o4)) :=
  subst_tm (V := TB) (.ty_claim claim_present) (xfresh_lit (Ctx.nil.cons .top) Δc.lift) rfl

/-- **What the pDOT hypothesis excludes, and what it does not.**  At `x := o`, `o` typed only
by a claim: the derivation by the opened rule uses the opened rule, so the fragment theorem does
not apply to it; `o` has no pDOT typing at `{B : ⊤..⊤}`, so the complete theorem does not apply
either.  The substituted sequent has a derivation all the same. -/
theorem opened_claim_only :
    tmOpened (xopened_lit (Ctx.nil.cons (.top : Ty ([] : Sig))) Δc.lift) = true ∧
      ¬ Nonempty (HasTy (Ctx.nil.cons (.top : Ty ([] : Sig))) (.path (.var .here)) TB) ∧
      Nonempty (STy (Ctx.nil.cons (.top : Ty ([] : Sig))) Δc
        ((Tm.val (.new (TrAt (x4 (t := (([] : Sig),x)))) (drAt x4))).substPath (.var .here))
        ((Ty.mu (TrAt (x4 (t := (([] : Sig),x))))).substPath (.var .here))) :=
  ⟨rfl, claim_only_path.2, ⟨xfresh_lit_claim⟩⟩

/-! ## A second instance outside both theorems -/

abbrev lC : Label := .typ 2

/-- The body of the stored literal of the candidate, under the enclosing self `z` and its own
self `w`, for a path `q` given under a parameter:
`{C : w.C..w.C} ∧ {f : ∀(u : w.C) z.g.C} ∧ {a : ∀(u : ⊤) q.B}`.  The type of `f` mentions the
literal both through its self and through its path. -/
abbrev TcAt {u : Sig} (q : Path (((u,x),x),x)) : Ty ((u,x),x) :=
  .and
    (.and (.rcd (.typ lC (.sel (.var .here) lC) (.sel (.var .here) lC)))
      (.rcd (.trm lf (.all (.sel (.var .here) lC)
        (.sel ((Path.var (.there (.there .here))).sel lg) lC)))))
    (.rcd (.trm la (.all .top (.sel q lB))))

/-- `{ C = w.C; f = λ(u : w.C). u; a = λ(u : ⊤). u }`. -/
abbrev dcn {u : Sig} : Defs ((u,x),x) :=
  .cons
    (.cons (.cons .nil (.typ lC (.sel (.var .here) lC)))
      (.trm lf (.defv (.lam (.sel (.var .here) lC) (.path (.var .here))))))
    (.trm la (.defv (.lam .top (.path (.var .here)))))

/-- `{g : μ(w. …)}`, the body of the enclosing literal of the candidate. -/
abbrev TcrAt {u : Sig} (q : Path (((u,x),x),x)) : Ty (u,x) := .rcd (.trm lg (.mu (TcAt q)))

/-- `{ g = ν(w : …) { C = w.C; f = λ(u : w.C). u; a = λ(u : ⊤). u } }`. -/
abbrev dcrAt {u : Sig} (q : Path (((u,x),x),x)) : Defs (u,x) :=
  .cons .nil (.trm lg (.defv (.new (TcAt q) dcn)))

/-- **The candidate, by the opened rule.**  Opened at `z.g` the method `f` is the identity at
`z.g.C`, which pDOT types; and `a` reads the removed variable `x` in pDOT. -/
def cand_lit (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons TB) Δ (.val (.new (TcrAt x4) (dcrAt x4))) (.mu (TcrAt x4)) :=
  .ty_new_intro
    (.ty_defs_one
      (.ty_def_new rfl
        (.ty_defs_cons
          (.ty_defs_cons (.ty_defs_one .ty_def_typ)
            (.ty_def_all (.ty_all_intro (.ty_var rfl))) rfl)
          (.ty_def_all
            (.ty_all_intro
              (.ty_sub (.ty_var rfl)
                (.subtyp_trans .subtyp_top
                  (.subtyp_sel2 (T := .top) (.ty_var (x := .there (.there .here)) rfl))))))
          rfl)))

/-- **The candidate at `x := y.a`, a path typed in pDOT**: by the complete theorem. -/
def cand_lit_subst (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons (Fa TB)) Δ (.val (.new (TcrAt ya4) (dcrAt ya4))) (.mu (TcrAt ya4)) :=
  subst_tm_pdot (ya_pdot G) (cand_lit (G.cons (Fa TB)) Δ.lift)

/-- **At `x := o`, `o` typed only by a claim, the candidate is outside both theorems**: its
derivation uses the opened rule, and `o` has no pDOT typing.  This theorem says nothing about
the substituted sequent.  It has a derivation, with an interface tree: `cand_subst_typed` of
`TermSubst/Candidate.lean` (GDOT-31-R1). -/
theorem cand_outside :
    tmOpened (cand_lit (Ctx.nil.cons (.top : Ty ([] : Sig))) Δc.lift) = true ∧
      Nonempty (STy (Ctx.nil.cons (.top : Ty ([] : Sig))) Δc (.path (.var .here)) TB) ∧
      ¬ Nonempty (HasTy (Ctx.nil.cons (.top : Ty ([] : Sig))) (.path (.var .here)) TB) :=
  ⟨rfl, claim_only_path.1, claim_only_path.2⟩

/-! ## Opening definitions at a field path -/

/-- `{A : ⊤..⊤} ∧ {f : ∀(x : ⊤) w.A}`, under the self `w`. -/
abbrev Wm {t : Sig} : Ty (t,x) :=
  .and (.rcd (.typ lA .top .top)) (.rcd (.trm lf (.all .top (.sel (.var (.there .here)) lA))))

/-- `{ A = ⊤; f = λ(x : ⊤). x }`. -/
abbrev dm {t : Sig} : Defs (t,x) :=
  .cons (.cons .nil (.typ lA .top)) (.trm lf (.defv (.lam .top (.path (.var .here)))))

/-- **The definitions under the self**: the method reads the self, `⊤ <: w.A`. -/
def self_defs (G : Ctx s) (Δ : SCl (s,x)) : SDefs (G.consSelf Wm) Δ (.var .here) dm Wm :=
  .ty_defs_cons (.ty_defs_one .ty_def_typ)
    (.ty_def_all
      (.ty_all_intro
        (.ty_sub (.ty_var rfl)
          (.subtyp_trans .subtyp_top
            (.subtyp_sel2 (T := .top)
              (.ty_sub (.ty_var (x := .there .here) rfl) .subtyp_and11))))))
    rfl

/-- **The definitions opened at `y.a`**, for `y : {a : μ(w. …)}`, in the extended judgment: the
method has the type `∀(x : ⊤) y.a.A`. -/
def opened_at_field (G : Ctx s) (Δ : SCl (s,x)) :
    SDefs (G.cons (Fa (.mu Wm))) Δ ya
      (.cons (.cons .nil (.typ lA .top)) (.trm lf (.defv (.lam .top (.path (.var .here))))))
      (.and (.rcd (.typ lA .top .top))
        (.rcd (.trm lf (.all .top (.sel ((Path.var (.there .here)).sel la) lA))))) :=
  open_defs (W := Wm) (.ty_new_elim (.ty_var rfl)) (self_defs (G.cons (Fa (.mu Wm))) Δ.lift)
    rfl

/-- The same definitions under the self, **in pDOT**. -/
def self_defs_pdot (G : Ctx s) : DefsTy (G.consSelf Wm) (.var .here) dm Wm :=
  .ty_defs_cons (.ty_defs_one .ty_def_typ)
    (.ty_def_all
      (.ty_all_intro
        (.ty_sub (.ty_var rfl)
          (.subtyp_trans .subtyp_top
            (.subtyp_sel2 (T := .top)
              (.ty_sub (.ty_var (x := .there .here) rfl) .subtyp_and11))))))
    rfl

/-- **The opened rule from pDOT definitions under the self**: the stored literal
`g = ν(w : …) { A = ⊤; f = λ(x : ⊤). x }` of an enclosing literal, typed by `SDef.ty_def_new`
with the premise obtained by opening at `z.g`. -/
def opened_from_self (G : Ctx s) (Δ : SCl (s,x)) :
    SDef (G.consSelf (.rcd (.trm lg (.mu Wm)))) Δ (.var .here)
      (.trm lg (.defv (.new Wm dm))) (.trm lg (.mu Wm)) :=
  def_new_of_self Δ rfl (.ty_new_elim (.ty_var rfl)) (self_defs_pdot _)

end TermSubst

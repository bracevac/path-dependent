import SrcSubst.Subst
import SrcWeaken.Checks

/-!
# The substitution, exercised (GDOT-29, new)

Instances of `SrcSubst/Subst.lean`.  The stated result types are the substituted types written
out: each is checked by the definitional unfolding of the substitution.

* **A field path for a self, under a function binder.**  `fun_subst`: the accepted `F1 <: F2`
  of GDOT-27, whose codomain reads the self one binder up, at the field path `y.a`; the result
  type mentions `y.a` under the parameter.  `fun_inner_removed`: the removal **one binder down**,
  under the parameter, by the general theorem at the lifted substitution.  `self_inner_removed`:
  the same under a self binder, in ordinary mode.
* **Under a recursive binder.**  `rec_subst`: the accepted `R1 <: R2`, through the rule for
  recursive types, at `y.a`.  `rec_inner_removed`: the avoiding-mode comparison under the inner
  self with the outer self removed one binder down; the inner self stays avoided.
* **A path for a variable.**  `field_dep`: `y.a : y.a.A` from `x : x.A`.  `field_fun`: a
  comparison that reads the variable under a parameter.  `field_self_dep`: `y.a : {f : y.a.A}`
  from path typing under a self.
* **Singleton replacement.**  `sngl_under_subst`, `sngl_across_subst`, `sngl_mu_subst`: the
  three accepted examples of GDOT-28, under a function binder, through it, and through a
  recursive binder in avoiding mode, with the singleton variable `u : x.type` replaced by the
  field path `x.b`, for `x : μ(z. {b : z.type})`.
* **An older claim.**  `older_claim_subst`: a comparison under a self that reads the self and
  fetches the claim `o.B : ⊤..⊤` of an older variable; after the removal the claim is fetched at
  its original path with its original bounds (`older_claim_found`).  No claim is rooted at the
  removed self.
* **Avoiding mode, readable.**  `older_avoided_subst`: the same with **the older variable `o`
  avoided** and the replacement `y.a` typed in that mode, where it reads `y` and not `o`
  (`ya_readable`, `older_modes`).  `mu_field_avoiding`: the derived rule in that mode.
* **Avoiding mode, avoided: no premise on the path.**  `inner_any`, `avoided_any`,
  `avoided_var_any`, `avoided_claim_any`: an avoided self or variable removed at an arbitrary
  path of the scope (`avoided_mention`, `avoided_var_mention`: the comparisons under the binder).
* **The ordinary typing of the replacement is not enough in avoiding mode.**
  `ordinary_replacement_insufficient`: an instance with an ordinary typing of the replacement, a
  derivable source comparison with the variable readable, and a target comparison that has no
  derivation, by the accepted `selfread_avoiding_refuted`.
* **The derived rule.**  `selfread_field`: `y.a : μ(z. T2)` from the context assumption
  `y : {a : μ(z. T1)}` and `T1 <: T2` under the self.  `selfread_inserted`,
  `selfread_field_closed`: the same from the accepted derivation `selfread_premise`, with the
  variable `y` inserted below its self by GDOT-28.  `selfread_path_not_global`: that, together
  with the accepted result that `μ(z. T1) <: μ(z. T2)` has no derivation in the empty context.
  `y` is a context assumption; no literal at `μ(z. T1)` is typed here.
* **A claim at the removed self, with the explicit condition.**  `rekey_compat`,
  `claim_rekeyed`: the comparison of GDOT-27 that fetches a claim at the self, substituted into
  an environment that has that claim at the replacement path.  An instance of the conditional
  theorem, with its claim condition proved for this pair of environments.
-/

namespace SrcSubst

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Repl)
open SealSource
open RuleAudit (T1 T2 lA lf selfread_premise selfread_conclusion_refuted selfread_avoiding_refuted)
open SelfAlloc (F1 F2 fun_premise R1 R2 W1 W2 rec_premise rec_inner lg lB Δc claim_present T3
  claim_premise)
open SrcWeaken
open RelBounds.Narrow (oneClaim oneClaim_at)
open RelBounds.Counter (claim_weaken)

variable {s : Sig}

/-- `{a : T}`. -/
abbrev Fa {t : Sig} (T : Ty t) : Ty t := .rcd (.trm la T)

/-- The field path `y.a` of the newest variable. -/
abbrev ya {t : Sig} : Path (t,x) := (Path.var .here).sel la

/-! ## A field path for a self, under a function binder -/

/-- `{A : ⊤..⊤} ∧ {f : ∀(x : ⊤) ⊤}`: the body `F1`, which does not mention its self, in any
scope. -/
abbrev F1c {t : Sig} : Ty t := .and (.rcd (.typ lA .top .top)) (.rcd (.trm lf (.all .top .top)))

/-- `y.a : F1[y.a]`, for `y : {a : F1}`. -/
def ya_F1 (G : Ctx s) (Δ : SCl (s,x)) : STy (G.cons (Fa F1c)) Δ (.path ya) (F1.substPath ya) :=
  .ty_new_elim (.ty_var rfl)

/-- **`F1 <: {f : ∀(x : ⊤) y.a.A}`**, from the accepted `F1 <: F2` under the self: the self is
read under the parameter and replaced there by the weakened field path. -/
def fun_subst (G : Ctx s) (Δ : SCl (s,x)) :
    SSub (G.cons (Fa F1c)) Δ F1c
      (.rcd (.trm lf (.all .top (.sel ((Path.var (.there .here)).sel la) lA)))) :=
  subst_self_sub (T := F1) (ya_F1 G Δ) (fun_premise (G.cons (Fa F1c)) Δ.lift)

/-- Under the self and the parameter: `⊤ <: z.A`, read from the self one binder up. -/
def fun_inner (G : Ctx s) (Δ : SCl ((s,x),x)) :
    SSub ((G.consSelf F1).cons .top) Δ .top (.sel (.var (.there .here)) lA) :=
  .subtyp_sel2 (T := .top) (.ty_sub (.ty_var (x := .there .here) rfl) .subtyp_and11)

/-- **The removal one binder down**: the self is removed under the parameter, by the
general theorem at the lifted substitution, with the conditions extended under the parameter. -/
def fun_inner_removed (G : Ctx s) (Δ : SCl (s,x)) :
    SSub ((G.cons (Fa F1c)).cons .top) Δ.lift .top
      (.sel ((Path.var (.there .here)).sel la) lA) :=
  sb_sub (fun_inner (G.cons (Fa F1c)) Δ.lift.lift) (PathSubst.one ya).lift
    ((CtxSub.one_self (T := F1) (ya_F1 G Δ)).cons .top) (ClSub.one Δ ya).lift

/-- Under the outer self and one more self `w`: `⊤ <: z.A`, read from the outer self in ordinary
mode. -/
def self_inner (G : Ctx s) (W : Ty ((s,x),x)) (Δ : SCl ((s,x),x)) :
    SSub ((G.consSelf F1).consSelf W) Δ .top (.sel (.var (.there .here)) lA) :=
  .subtyp_sel2 (T := .top) (.ty_sub (.ty_var (x := .there .here) rfl) .subtyp_and11)

/-- **The removal one binder down, under a self binder, in ordinary mode**: the body of the
remaining self is substituted by the lifted substitution. -/
def self_inner_removed (G : Ctx s) (W : Ty (((s,x),x),x)) (Δ : SCl (s,x)) :
    SSub ((G.cons (Fa F1c)).consSelf (W.subst (PathSubst.one ya).lift)) Δ.lift .top
      (.sel ((Path.var (.there .here)).sel la) lA) :=
  sb_sub (self_inner (G.cons (Fa F1c)) W Δ.lift.lift) (PathSubst.one ya).lift
    ((CtxSub.one_self (T := F1) (ya_F1 G Δ)).consSelf W) (ClSub.one Δ ya).lift

/-! ## Under a recursive binder -/

/-- `{A : ⊤..⊤} ∧ {g : μ(w. {f : ∀(x : ⊤) ⊤})}`: the body `R1` in any scope. -/
abbrev R1c {t : Sig} : Ty t :=
  .and (.rcd (.typ lA .top .top)) (.rcd (.trm lg (.mu (.rcd (.trm lf (.all .top .top))))))

/-- `y.a : R1[y.a]`, for `y : {a : R1}`. -/
def ya_R1 (G : Ctx s) (Δ : SCl (s,x)) : STy (G.cons (Fa R1c)) Δ (.path ya) (R1.substPath ya) :=
  .ty_new_elim (.ty_var rfl)

/-- **`R1 <: {g : μ(w. {f : ∀(x : ⊤) y.a.A})}`**, from the accepted `R1 <: R2` under the self,
through the rule for recursive types: the self is read in avoiding mode two binders up. -/
def rec_subst (G : Ctx s) (Δ : SCl (s,x)) :
    SSub (G.cons (Fa R1c)) Δ R1c
      (.rcd (.trm lg (.mu (.rcd (.trm lf
        (.all .top (.sel ((Path.var (.there (.there .here))).sel la) lA))))))) :=
  subst_self_sub (T := R1) (ya_R1 G Δ) (rec_premise (G.cons (Fa R1c)) Δ.lift)

/-- **The removal one binder down, in avoiding mode**: the outer self is removed under the inner
self, which stays avoided.  The replacement is typed in the target mode, with nothing avoided
below the inner self. -/
def rec_inner_removed (G : Ctx s) (Δ : SCl (s,x)) :
    NSub ((G.cons (Fa R1c)).consSelf (.rcd (.trm lf (.all .top .top)))) Δ.lift Av.none.self
      (.rcd (.trm lf (.all .top .top)))
      (.rcd (.trm lf (.all .top (.sel ((Path.var (.there (.there .here))).sel la) lA)))) :=
  sb_nsub
    (perm_nsub (a' := Av.none.lift.self)
      (fun y hy => by
        cases y with
        | here => exact hy
        | there y' => cases y' <;> rfl)
      (rec_inner (G.cons (Fa R1c)) Δ.lift.lift))
    (PathSubst.one ya).lift
    ((NCtxSub.one_self (T := R1) (path_to_npath (ya_R1 G Δ))).consSelf W1)
    (ClSub.one Δ ya).lift

/-! ## A path for a variable -/

/-- `x : x.A`, for `x : {A : ⊤..⊤}`. -/
def var_dep (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons TA) Δ (.path (.var .here)) (.sel (.var .here) lA) :=
  .ty_sub (.ty_var rfl) (.subtyp_trans .subtyp_top (.subtyp_sel2 (T := .top) (.ty_var rfl)))

/-- **`y.a : y.a.A`**, for `y : {a : {A : ⊤..⊤}}`: the type depends on the replacement. -/
def field_dep (G : Ctx s) (Δ : SCl (s,x)) : STy (G.cons Xa) Δ (.path ya) (.sel ya lA) :=
  subst_path (arg_ty G Δ) (var_dep (G.cons Xa) Δ.lift)

/-- `∀(w : ⊤) ⊤ <: ∀(w : ⊤) x.A`, for `x : {A : ⊤..⊤}`: `x` is read under the parameter. -/
def var_fun (G : Ctx s) (Δ : SCl (s,x)) :
    SSub (G.cons TA) Δ (.all .top .top) (.all .top (.sel (.var (.there .here)) lA)) :=
  .subtyp_all .subtyp_refl (.subtyp_sel2 (T := .top) (.ty_var (x := .there .here) rfl))

/-- **`∀(w : ⊤) ⊤ <: ∀(w : ⊤) y.a.A`.** -/
def field_fun (G : Ctx s) (Δ : SCl (s,x)) :
    SSub (G.cons Xa) Δ (.all .top .top)
      (.all .top (.sel ((Path.var (.there .here)).sel la) lA)) :=
  subst_sub (arg_ty G Δ) (var_fun (G.cons Xa) Δ.lift)

/-- `{A : ⊤..⊤} ∧ {f : ⊤}`: the body `T1` in any scope. -/
abbrev T1c {t : Sig} : Ty t := .and (.rcd (.typ lA .top .top)) (.rcd (.trm lf .top))

/-- `y.a : T1[y.a]`, for `y : {a : T1}`. -/
def ya_T1 (G : Ctx s) (Δ : SCl (s,x)) : STy (G.cons (Fa T1c)) Δ (.path ya) (T1.substPath ya) :=
  .ty_new_elim (.ty_var rfl)

/-- `T1 <: T2` under the self at `T1`, in any context: the derivation of the accepted
`selfread_premise`. -/
def selfread_under (G : Ctx s) (Δ : SCl (s,x)) : SSub (G.consSelf T1) Δ T1 T2 :=
  .subtyp_trans .subtyp_and12
    (.subtyp_fld (.subtyp_sel2 (.ty_sub (.ty_var rfl) .subtyp_and11)))

/-- Under the self: `z : {f : z.A}`. -/
def self_dep (G : Ctx s) (Δ : SCl (s,x)) : STy (G.consSelf T1) Δ (.path (.var .here)) T2 :=
  .ty_sub (.ty_var rfl) (selfread_under G Δ)

/-- **`y.a : {f : y.a.A}`**, from path typing under the self. -/
def field_self_dep (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons (Fa T1c)) Δ (.path ya) (.rcd (.trm lf (.sel ya lA))) :=
  subst_self_path (T := T1) (ya_T1 G Δ) (self_dep (G.cons (Fa T1c)) Δ.lift)

/-! ## Singleton replacement -/

abbrev lb : Label := .trm 3

/-- `μ(z. {b : z.type})`. -/
abbrev Xb {t : Sig} : Ty t := .mu (.rcd (.trm lb (.sngl (.var .here))))

/-- `x.b : x.type`, for `x : μ(z. {b : z.type})`. -/
def xb_ty (G : Ctx s) (Δ : SCl (s,x)) :
    STy (G.cons Xb) Δ (.path ((Path.var .here).sel lb)) (.sngl (.var .here)) :=
  .ty_new_elim (.ty_rec_elim (T := .rcd (.trm lb (.sngl (.var .here)))) (.ty_var rfl))

/-- **The singleton rule under a function binder, at `x.b`**:
`∀(w : ⊤) x.b.A <: ∀(w : ⊤) x.A`.  The rule is used under the parameter with the paths `x.b`
and `x`. -/
def sngl_under_subst (G : Ctx s) (Δ : SCl (s,x)) :
    SSub (G.cons Xb) Δ (.all .top (.sel ((Path.var (.there .here)).sel lb) lA))
      (.all .top (.sel (.var (.there .here)) lA)) :=
  subst_sub (xb_ty G Δ) (sngl_under G Xb Δ.lift)

/-- **The replacement through the function binder, at `x.b`.** -/
def sngl_across_subst (G : Ctx s) (Δ : SCl (s,x)) :
    SSub (G.cons Xb) Δ (.all .top (.sel ((Path.var (.there .here)).sel lb) lA))
      (.all .top (.sel (.var (.there .here)) lA)) :=
  subst_sub (xb_ty G Δ) (sngl_across G Xb Δ.lift)

/-- **In avoiding mode, the replacement through a recursive binder, at `x.b`**: the replacement
path is typed in the target mode. -/
def sngl_mu_subst (G : Ctx s) (Δ : SCl (s,x)) :
    NSub (G.cons Xb) Δ Av.none (.mu (.sel ((Path.var (.there .here)).sel lb) lA))
      (.mu (.sel (.var (.there .here)) lA)) :=
  subst_nsub (path_to_npath (xb_ty G Δ))
    (perm_nsub (fun y _ => by cases y <;> rfl) (sngl_mu G Xb Δ.lift))

/-! ## An older claim -/

/-- The claim `o.B : ⊤..⊤` of the variable `o`, under one more binder: at the weakened path,
with its bounds. -/
theorem older_claim : (Δc (s := s)).lift (.var (.there .here)) lB = some (.top, .top) :=
  claim_weaken claim_present (fun _ _ => none)

/-- `{f : z.A ∧ o.B}`, under `o` and the self `z`. -/
abbrev T4 {t : Sig} : Ty ((t,x),x) :=
  .rcd (.trm lf (.and (.sel (.var .here) lA) (.sel (.var (.there .here)) lB)))

/-- **Under the self, with the lifted claims of `o`**: `T1 <: {f : z.A ∧ o.B}`; `⊤ <: z.A` is
read from the self and `⊤ <: o.B` is the claim of `o`.  No claim is rooted at the self. -/
def older_claim_premise (G : Ctx (s,x)) : SSub (G.consSelf T1) Δc.lift T1 T4 :=
  .subtyp_trans .subtyp_and12
    (.subtyp_fld
      (.subtyp_and2 (.subtyp_sel2 (.ty_sub (.ty_var rfl) .subtyp_and11))
        (.subtyp_sel2 (.ty_claim older_claim))))

/-- **After the removal: `T1 <: {f : o.a.A ∧ o.B}`**, in the environment with the claim of
`o`. -/
def older_claim_subst (G : Ctx s) :
    SSub (G.cons (Fa T1c)) Δc T1c
      (.rcd (.trm lf (.and (.sel ya lA) (.sel (.var .here) lB)))) :=
  subst_self_sub (T := T1) (ya_T1 G Δc) (older_claim_premise (G.cons (Fa T1c)))

/-- **The claim is found at its original path with its original bounds**: the claim condition
of the removal, at the claim that the derivation fetches. -/
theorem older_claim_found :
    (Δc (s := s)) ((Path.var (.there .here)).subst (PathSubst.one ya)) lB = some (.top, .top) :=
  ClSub.one Δc ya _ _ _ _ older_claim

/-! ## Avoiding mode, the removed self readable, an older variable avoided -/

/-- The set of the example: under `o` and `y`, the variable `o` is avoided and `y` is not; under
the self, the self is readable. -/
theorem older_modes :
    (Av.none (s := s)).self.lift (.there .here) = true ∧
      (Av.none (s := s)).self.lift .here = false ∧
      (Av.none (s := s)).self.lift.lift .here = false :=
  ⟨rfl, rfl, rfl⟩

/-- The claim of `o` under two more binders. -/
theorem older_claim2 :
    (Δc (s := s)).lift.lift (.var (.there (.there .here))) lB = some (.top, .top) :=
  claim_weaken older_claim (fun _ _ => none)

/-- **The replacement in the target avoiding mode**: `y.a : T1[y.a]` reads `y`, which the mode
may read; `o` is avoided. -/
def ya_readable (G : Ctx s) (O : Ty s) :
    NPath ((G.cons O).cons (Fa T1c)) Δc.lift Av.none.self.lift ya (T1.substPath ya) :=
  .new_elim (.var (x := .here) rfl rfl)

/-- Under `o`, `y` and the self `z`: `T1 <: {f : z.A ∧ o.B}` in avoiding mode with `o` avoided:
the self is read and the claim of `o` is fetched. -/
def older_avoided_premise (G : Ctx s) (O : Ty s) :
    NSub (((G.cons O).cons (Fa T1c)).consSelf T1) Δc.lift.lift Av.none.self.lift.lift T1
      (.rcd (.trm lf (.and (.sel (.var .here) lA) (.sel (.var (.there (.there .here))) lB)))) :=
  .trans .and12
    (.fld (.and2 (.sel2 (.sub (.var (x := .here) rfl rfl) .and11)) (.sel2 (.claim older_claim2))))

/-- **After the removal, with `o` still avoided**: `T1 <: {f : y.a.A ∧ o.B}`. -/
def older_avoided_subst (G : Ctx s) (O : Ty s) :
    NSub ((G.cons O).cons (Fa T1c)) Δc.lift Av.none.self.lift T1c
      (.rcd (.trm lf (.and (.sel ya lA) (.sel (.var (.there .here)) lB)))) :=
  subst_self_nsub (T := T1) (ya_readable G O) (older_avoided_premise G O)

/-! ## Avoiding mode, the removed variable avoided: no premise on the path -/

/-- **An avoided self removed at any path**: the accepted `W1 <: W2`, whose inner self is
avoided, at an arbitrary path of the scope. -/
def inner_any (G : Ctx s) (Δ : SCl (s,x)) (p : Path (s,x)) :
    NSub (G.consSelf R1) Δ Av.none (.rcd (.trm lf (.all .top .top)))
      (.rcd (.trm lf (.all .top (.sel (.var (.there .here)) lA)))) :=
  subst_self_avoided_nsub p (rec_inner G Δ.lift)

/-- `z.A ∧ ⊤ <: z.A ∧ o.B` with the self `z` avoided: the types mention the self; the derivation
fetches the claim of `o` and reads no variable. -/
def avoided_mention (G : Ctx (s,x)) (T : Ty ((s,x),x)) :
    NSub (G.consSelf T) Δc.lift Av.none.self (.and (.sel (.var .here) lA) .top)
      (.and (.sel (.var .here) lA) (.sel (.var (.there .here)) lB)) :=
  .and2 .and11 (.trans .and12 (.sel2 (.claim older_claim)))

/-- **At any path `p`, with no typing of `p`**: `p.A ∧ ⊤ <: p.A ∧ o.B`. -/
def avoided_any (G : Ctx (s,x)) (T : Ty ((s,x),x)) (p : Path (s,x)) :
    NSub G Δc Av.none (.and (.sel p lA) .top) (.and (.sel p lA) (.sel (.var .here) lB)) :=
  subst_self_avoided_nsub p (avoided_mention G T)

/-- The same comparison under a variable binder that is avoided. -/
def avoided_var_mention (G : Ctx (s,x)) (V : Ty (s,x)) :
    NSub (G.cons V) Δc.lift Av.none.self (.and (.sel (.var .here) lA) .top)
      (.and (.sel (.var .here) lA) (.sel (.var (.there .here)) lB)) :=
  .and2 .and11 (.trans .and12 (.sel2 (.claim older_claim)))

/-- **An avoided variable removed at any path `p`, with no typing of `p`.** -/
def avoided_var_any (G : Ctx (s,x)) (V : Ty (s,x)) (p : Path (s,x)) :
    NSub G Δc Av.none (.and (.sel p lA) .top) (.and (.sel p lA) (.sel (.var .here) lB)) :=
  subst_avoided_nsub p (avoided_var_mention G V)

/-- Path typing with the removed variable avoided: the claim of `o`, fetched under the binder,
at its original path after the removal. -/
def avoided_claim_any (G : Ctx (s,x)) (V : Ty (s,x)) (p : Path (s,x)) :
    NPath G Δc Av.none (.var .here) (.rcd (.typ lB .top .top)) :=
  subst_avoided_npath (V := V) (q := .var (.there .here)) p (.claim older_claim)

/-! ## The ordinary typing of the replacement is not enough in avoiding mode -/

/-- **An ordinary typing of the replacement does not give the avoiding-mode statement.**  In the
context `z :ˢ T1` with `z` avoided: the path `z` has the type `T1` in ordinary mode; under a new
readable variable `x : T1` the comparison `T1 <: {f : x.A}` is derivable in avoiding mode; and
its instance at `z`, which is `T1 <: T2`, has no derivation avoiding `z`. -/
theorem ordinary_replacement_insufficient :
    Nonempty (STy (Ctx.nil.consSelf (T1 (t := []))) SCl.empty.lift (.path (.var .here)) T1) ∧
      Nonempty (NSub ((Ctx.nil.consSelf (T1 (t := []))).cons T1) SCl.empty.lift.lift
        Av.none.self.lift (T1 (t := (([] : Sig),x))) T2) ∧
      ¬ Nonempty (NSub (Ctx.nil.consSelf (T1 (t := []))) SCl.empty.lift Av.none.self
        ((T1 (t := (([] : Sig),x))).substPath (.var .here))
        ((T2 (t := (([] : Sig),x))).substPath (.var .here))) :=
  ⟨⟨.ty_var rfl⟩, ⟨.trans .and12 (.fld (.sel2 (.sub (.var (x := .here) rfl rfl) .and11)))⟩,
    selfread_avoiding_refuted⟩

/-! ## The derived rule at a path -/

/-- `{a : μ(z. T1)}`. -/
abbrev Ym {t : Sig} : Ty t := Fa (.mu T1)

/-- `y.a : μ(z. T1)`, for `y : {a : μ(z. T1)}`. -/
def ya_mu (G : Ctx s) (Δ : SCl (s,x)) : STy (G.cons Ym) Δ (.path ya) (.mu T1) :=
  .ty_new_elim (.ty_var rfl)

/-- **`y.a : μ(z. T2)`**, from `y.a : μ(z. T1)` and `T1 <: T2` under the self, by the derived
rule. -/
def selfread_field (G : Ctx s) (Δ : SCl (s,x)) : STy (G.cons Ym) Δ (.path ya) (.mu T2) :=
  mu_path_sub (ya_mu G Δ) (selfread_under (G.cons Ym) Δ.lift)

/-- **The accepted derivation `selfread_premise` with `y` inserted below its self**, by the
insertion of GDOT-28 at the lifted renaming. -/
def selfread_inserted :
    SSub ((Ctx.nil.cons Ym).consSelf T1) SCl.empty.lift.lift
      (T1 (t := (([] : Sig),x))) T2 :=
  rn_sub selfread_premise (Rename.succ (k := .var)).lift
    ((CtxRen.succ_cons Ctx.nil Ym).consSelf T1) (ClRen.succ_cons SCl.empty (fun _ _ => none)).lift

/-- **`y.a : μ(z. T2)` in the context `y : {a : μ(z. T1)}`**, from the accepted derivation. -/
def selfread_field_closed :
    STy (Ctx.nil.cons Ym) SCl.empty.lift (.path ya) (.mu (T2 (t := (([] : Sig),x)))) :=
  mu_path_sub (ya_mu Ctx.nil SCl.empty.lift) selfread_inserted

/-- The path has the type, and the recursive types are still not comparable in the empty
context. -/
theorem selfread_path_not_global :
    Nonempty (STy (Ctx.nil.cons Ym) SCl.empty.lift (.path ya)
        (.mu (T2 (t := (([] : Sig),x))))) ∧
      ¬ Nonempty (SSub .nil SCl.empty (.mu (T1 (t := []))) (.mu T2)) :=
  ⟨⟨selfread_field_closed⟩, selfread_conclusion_refuted⟩

/-- **The derived rule in avoiding mode, with an older variable avoided**: `y.a : μ(z. T2)`. -/
def mu_field_avoiding (G : Ctx s) (O : Ty s) (Δ : SCl ((s,x),x)) :
    NPath ((G.cons O).cons Ym) Δ Av.none.self.lift ya (.mu T2) :=
  mu_npath_sub (T := T1) (.new_elim (.var (x := .here) rfl rfl))
    (.trans .and12 (.fld (.sel2 (.sub (.var (x := .here) rfl rfl) .and11))))

/-! ## A claim at the removed self, with the explicit condition -/

/-- **The claim condition for one pair of environments**: the source has the claim `z.B : ⊤..⊤`
at the removed self, the target has `p.B : ⊤..⊤` at the replacement path. -/
theorem rekey_compat (p : Path s) :
    ClSub (PathSubst.one p) (Δc (s := s)) (oneClaim p lB (.top, .top)) := by
  intro l A L U h
  have h' : oneClaim (.var .here) lB (.top, .top) l A = some (L, U) := h
  unfold oneClaim at h'
  by_cases hk : l = .var .here ∧ A = lB
  · rw [if_pos hk] at h'
    obtain ⟨rfl, rfl⟩ := hk
    cases h'
    exact oneClaim_at p lB (.top, .top)
  · rw [if_neg hk] at h'
    cases h'

/-- **The comparison of GDOT-27 with a claim at the self, at `y.a`**:
`T1 <: {f : y.a.A ∧ y.a.B}`, in the environment with the claim `y.a.B : ⊤..⊤`.  By the
general theorem with the claim condition `rekey_compat`. -/
def claim_rekeyed (G : Ctx s) :
    SSub (G.cons (Fa T1c)) (oneClaim ya lB (.top, .top)) T1c
      (.rcd (.trm lf (.and (.sel ya lA) (.sel ya lB)))) :=
  sb_sub (claim_premise (G.cons (Fa T1c))) (PathSubst.one ya)
    (CtxSub.one_self (T := T1) (ya_T1 G _)) (rekey_compat ya)

end SrcSubst

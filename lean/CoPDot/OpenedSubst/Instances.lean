import OpenedSubst.Subst

/-!
# The call of the closed caller, and nested instances, by substitution (GDOT-38, new)

**The call.**  The context and claims are those of the call in the accepted trace of GDOT-33:
`Gh = o : O, h : ∀(x : {B : ⊤..⊤}) …` and `Δh`, the claim `o.B : ⊤..⊤`.  The function binder `h`
is kept.

* `body_F`: the body of the function, `e_rev(x)`, under its parameter `x : {B : ⊤..⊤}`, with
  the claims lifted, at `μ(z. {g : μ(w. W_x)})`: the inclusion of the accepted derivation
  `rev_lit`.
* `arg_F`: the argument `o` at the parameter type, **by the claim**.
* `red_subst_raw`: **the general theorem `fsubst_tm` applied to them.**
* `red_by_subst`: with the two substitution equations, `reduct_eq` and `reduct_ty_eq`
  (accepted), the exact `reduct` at its precise recursive type.  It is obtained from the
  substitution theorem; the hand-built `red_F` of GDOT-37 is not used.
* `call_F`: the call itself, in the fragment, at the same type.
* `call_subst_F`: **the substitution instance at the call, in the fragment**: the body, the
  argument and the substituted body are typed; the argument has no pDOT typing at the parameter
  type (`arg_not_pdot`, accepted); the reduct has no typing in the accepted source judgment
  (`reached_not_typed`, accepted).  The accepted `reached_subst` has the first two and the
  negation of the third.
* `subst_fragment_and_old`: **one statement, two judgments**: the substitution of a path for a
  variable, with the replacement typed in the judgment itself, holds for the fragment and is
  refuted for the accepted source judgment (`natural_subst_refuted`, GDOT-32).
* `call_and_reduct`: the call and its reduct, at one type, in one context and claim environment.
* `red_subst_elab`: the annotation of the derived typing, by `frag_elab`.

**Nested instances.**  The wrapper of GDOT-37, a literal that stores the stored literal of the
reduct, typed with the opened rule inside the premise of the opened rule.  `WIq`, `dnIq`: the
type and the body of its inner literal after the first opening, for any path `q` in place of
`o`.

* *The parameter inside both opened premises.*  `wrappedX`: the wrapper with the parameter `x`
  where the reduct has `o`.  `wrX_inner`, `wrX_mid`, `wrX_F`: its derivation under
  `x : {B : ⊤..⊤}`; the innermost method reads `x.B` from the declaration of `x`.
  `wr_by_subst`: **`fsubst_tm` at the claim-typed argument**: the wrapper of GDOT-37 at `o`.
  The variable rule that is replaced stands inside two nested opened premises, and it is
  replaced by a derivation that uses the claim.
* *A claim inside both opened premises.*  `wrappedO`: the wrapper at `o`, under a parameter
  that it does not mention.  `wrO_inner`, `wrO_mid`, `wrO_F`: its derivation; the innermost
  method uses the claim for `o.B`, lifted under the parameter.  `wr_by_subst_claim`:
  `fsubst_tm`: the claim is carried by the claim condition to the claim at the substituted
  path.
* `wr_subst_elab`: the annotation of the first, by `frag_elab`.

**What the substitution did, on the derivations.**  The derivations are data, and the
substitution is a function on them; its results are computed.

* `wrX_depth`, `wrO_depth`: both source derivations of the wrapper nest the opened rule twice.
* `subst_depths`: the substituted derivations keep that nesting: 1 for the reduct, 2 for the
  wrapper, in both instances.
* `tyClaims`, `subClaims`, `defClaims`, `defsClaims`: the number of uses of the claim rule in a
  derivation.  `subst_claims`: the body of the function and the wrapper with `x` use none;
  after the substitution of the claim-typed argument the claim is used once.  The wrapper at
  `o` uses it once before and once after.

No separation is claimed for the wrappers.
-/

namespace OpenedSubst

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval (SealTab MemSeal)
open RuleAudit (lf)
open SrcWeaken (la)
open SelfAlloc (lg lB)
open TermSubst (lC zg TB x4)
open SubstBoundary (WrAt dnr TrrAt drrAt rev_lit)
open SealSource
open ReachSubst
open OpenedPilot
open OpenedFragment
open OpenedRec

/-- A fragment derivation at an equal term and an equal type. -/
def ftm_cast {s : Sig} {G : Ctx s} {Δ : SCl s} {u u' : Tm s} {T T' : Ty s} (e₁ : u = u')
    (e₂ : T = T') (h : FTy G Δ u T) : FTy G Δ u' T' := e₁ ▸ e₂ ▸ h

/-! ## The call -/

/-- **The body of the function under its parameter**, in the context of the call. -/
def body_F :
    FTy (Gh.cons TB) Δh.lift
      (.val (.new (TrrAt (x4 (t := ((([] : Sig),x),x)))) (drrAt x4))) (.mu (TrrAt x4)) :=
  incl (rev_lit Gh Δh.lift) trivial

/-- **The argument at the parameter type, by the claim.** -/
def arg_F : FTy Gh Δh (.path (.var (.there .here))) TB := .ty_claim Δh_lookup

/-- **The general substitution theorem, at the body and the argument.** -/
def red_subst_raw :
    FTy Gh Δh
      ((Tm.val (.new (TrrAt (x4 (t := ((([] : Sig),x),x)))) (drrAt x4))).substPath
        (.var (.there .here)))
      ((Ty.mu (TrrAt (x4 (t := ((([] : Sig),x),x))))).substPath (.var (.there .here))) :=
  fsubst_tm arg_F body_F

/-- **The exact reduct at its precise recursive type, from the substitution theorem**, by the
two accepted substitution equations. -/
def red_by_subst : FTy Gh Δh reduct (.mu (TrrAt o5)) :=
  ftm_cast reduct_eq reduct_ty_eq red_subst_raw

/-- The call, in the fragment, at the dependent result type. -/
def call_F : FTy Gh Δh callTm (.mu (TrrAt o5)) :=
  .ty_all_elim (S := TB) (T := .mu (TrrAt x4)) (.ty_var rfl) arg_F

/-- **The substitution instance at the call, in the fragment.**  The body under its parameter,
the argument and the body with the argument for the parameter are typed in the fragment.  The
argument has no pDOT typing at the parameter type, and the reduct has no typing in the accepted
source judgment. -/
theorem call_subst_F :
    Nonempty (FTy (Gh.cons TB) Δh.lift
        (.val (.new (TrrAt (x4 (t := ((([] : Sig),x),x)))) (drrAt x4))) (.mu (TrrAt x4))) ∧
      Nonempty (FTy Gh Δh (.path (.var (.there .here))) TB) ∧
      Nonempty (FTy Gh Δh
        ((Tm.val (.new (TrrAt (x4 (t := ((([] : Sig),x),x)))) (drrAt x4))).substPath
          (.var (.there .here)))
        ((Ty.mu (TrrAt (x4 (t := ((([] : Sig),x),x))))).substPath (.var (.there .here)))) ∧
      ¬ Nonempty (HasTy Gh (.path (.var (.there .here))) TB) ∧
      ∀ T : Ty ((([] : Sig),x),x), ¬ Nonempty (STy Gh Δh reduct T) :=
  ⟨⟨body_F⟩, ⟨arg_F⟩, ⟨red_subst_raw⟩, arg_not_pdot, reached_not_typed⟩

/-- **One statement, two judgments.**  The substitution of a path for a variable, with the
replacement typed in the judgment itself, holds for the fragment; for the accepted source
judgment it is refuted (`natural_subst_refuted`, GDOT-32, accepted). -/
theorem subst_fragment_and_old :
    (∀ {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s} {V : Ty s} {e : Tm (s,x)}
        {U : Ty (s,x)}, FTy G Δ (.path p) V → FTy (G.cons V) Δ.lift e U →
        Nonempty (FTy G Δ (e.substPath p) (U.substPath p))) ∧
      ¬ (∀ {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s} {V : Ty s} {e : Tm (s,x)}
        {U : Ty (s,x)}, STy G Δ (.path p) V → STy (G.cons V) Δ.lift e U →
        Nonempty (STy G Δ (e.substPath p) (U.substPath p))) :=
  ⟨fun hp d => ⟨fsubst_tm hp d⟩, SubstBoundary.natural_subst_refuted⟩

/-- **The call and its reduct**, at one type, in one context and claim environment. -/
theorem call_and_reduct :
    Nonempty (FTy Gh Δh callTm (.mu (TrrAt o5))) ∧ Nonempty (FTy Gh Δh reduct (.mu (TrrAt o5))) :=
  ⟨⟨call_F⟩, ⟨red_by_subst⟩⟩

/-- **The annotation of the derived typing**: typed, with exact erasure, with no sealed literal
term, backed by every table that matches `Δh`. -/
theorem red_subst_elab (J : PRel ((([] : Sig),x),x)) :
    ∃ a : ATm ((([] : Sig),x),x), TTy J Gh a (.mu (TrrAt o5)) ∧ a.erase = reduct ∧ tmNoS a ∧
      ∀ Ξ, Matches Δh Ξ → a.Backed Ξ :=
  frag_elab red_by_subst J

/-! ## The inner literal of the wrapper, for any path -/

/-- The type of the inner literal after the first opening, under the self `z'` of the wrapper
and its own self `w`: `{C : w.C..w.C} ∧ {f : ∀(u : z'.k.g.C) w.C} ∧ {a : ∀(u : ⊤) q.B}`, for a
path `q` given under `z'`, `w` and the parameter. -/
abbrev WIq {u : Sig} (q : Path (((u,x),x),x)) : Ty ((u,x),x) :=
  .and (.and (.rcd (.typ lC (.sel (.var .here) lC) (.sel (.var .here) lC)))
      (.rcd (.trm lf (.all (.sel (((Path.var (.there .here)).sel lk).sel lg) lC)
        (.sel (.var (.there .here)) lC)))))
    (.rcd (.trm la (.all .top (.sel q lB))))

/-- The body of the inner literal after the first opening. -/
abbrev dnIq {u : Sig} : Defs ((u,x),x) :=
  .cons (.cons (.cons .nil (.typ lC (.sel (.var .here) lC)))
      (.trm lf (.defv (.lam (.sel (((Path.var (.there .here)).sel lk).sel lg) lC)
        (.path (.var .here))))))
    (.trm la (.defv (.lam .top (.path (.var .here)))))

/-- At `o`, they are the type and the body of GDOT-37. -/
theorem WIq_at_o :
    WIq (u := ((([] : Sig),x),x)) (.var (.there (.there (.there (.there .here))))) = WI ∧
      dnIq (u := ((([] : Sig),x),x)) = dnI :=
  ⟨rfl, rfl⟩

/-! ## The parameter inside both opened premises -/

/-- The parameter `x`, under the self `z'` of the wrapper, the self `z` of the middle literal,
the self `w` of the inner literal and a method parameter. -/
abbrev x5 {t : Sig} : Path (((((t,x),x),x),x),x) :=
  .var (.there (.there (.there (.there .here))))

/-- **The wrapper with the parameter `x`** where the reduct has `o`, in the scope of `o`, `h`
and `x`. -/
abbrev wrappedX : Tm (((([] : Sig),x),x),x) := .val (.new (Twr x5) (dwr x5))

/-- The first opening, `z := z'.k`. -/
theorem wrX_open1 :
    (TrrAt (x5 (t := ((([] : Sig),x),x)))).substPath zk
        = .rcd (.trm lg (.mu (WIq (.var (.there (.there (.there .here))))))) ∧
      (drrAt (x5 (t := ((([] : Sig),x),x)))).substPath zk
        = .cons .nil (.trm lg (.defv (.new (WIq (.var (.there (.there (.there .here))))) dnIq))) :=
  ⟨rfl, rfl⟩

/-- The definitions of the inner literal, opened at `z'.k.g`, under `x : {B : ⊤..⊤}`: the method
`a` reads `x.B` from the declaration of `x`. -/
def wrX_inner :
    FDefs ((Gh.cons TB).consSelf (Twr x5)) Δh.lift.lift zkg (dnIq.substPath zkg)
      ((WIq (.var (.there (.there (.there .here))))).substPath zkg) :=
  .ty_defs_cons
    (.ty_defs_cons (.ty_defs_one .ty_def_typ)
      (.ty_def_all (.ty_all_intro (.ty_var rfl))) rfl)
    (.ty_def_all
      (.ty_all_intro
        (.ty_sub (.ty_var rfl)
          (.subtyp_trans .subtyp_top
            (.subtyp_sel2 (S := .top) (T := .top) (.ty_var rfl))))))
    rfl

/-- The definitions of the middle literal, opened at `z'.k`: the opened rule, with `wrX_inner`
as its premise. -/
def wrX_mid :
    FDefs ((Gh.cons TB).consSelf (Twr x5)) Δh.lift.lift zk
      ((drrAt (x5 (t := ((([] : Sig),x),x)))).substPath zk)
      ((TrrAt (x5 (t := ((([] : Sig),x),x)))).substPath zk) :=
  .ty_defs_one
    (.ty_def_open (T := WIq (.var (.there (.there (.there .here))))) (ds := dnIq) rfl wrX_inner)

/-- **The wrapper with `x`, under `x : {B : ⊤..⊤}`**: the opened rule, with `wrX_mid` as its
premise. -/
def wrX_F : FTy (Gh.cons TB) Δh.lift wrappedX (.mu (Twr x5)) :=
  .ty_new_intro (.ty_defs_one (.ty_def_open rfl wrX_mid))

/-- The substitution equations: the wrapper with `o` for `x` is the wrapper of GDOT-37. -/
theorem wrX_subst_eq :
    wrappedX.substPath (.var (.there .here)) = wrapped ∧
      (Ty.mu (Twr (x5 (t := ((([] : Sig),x),x))))).substPath (.var (.there .here))
        = .mu (Twr o6) :=
  ⟨rfl, rfl⟩

/-- **The wrapper at `o`, by the substitution theorem**: the replaced variable stands inside two
nested opened premises, and its image is typed by the claim. -/
def wr_by_subst : FTy Gh Δh wrapped (.mu (Twr o6)) :=
  ftm_cast wrX_subst_eq.1 wrX_subst_eq.2 (fsubst_tm arg_F wrX_F)

/-- The annotation of that derived typing. -/
theorem wr_subst_elab (J : PRel ((([] : Sig),x),x)) :
    ∃ a : ATm ((([] : Sig),x),x), TTy J Gh a (.mu (Twr o6)) ∧ a.erase = wrapped ∧ tmNoS a ∧
      ∀ Ξ, Matches Δh Ξ → a.Backed Ξ :=
  frag_elab wr_by_subst J

/-! ## A claim inside both opened premises -/

/-- `o`, under `h`, an unused parameter `x`, the three selves and a method parameter. -/
abbrev o7 {t : Sig} : Path (((((((t,x),x),x),x),x),x),x) :=
  .var (.there (.there (.there (.there (.there (.there .here))))))

/-- **The wrapper at `o`, under a parameter that it does not mention.** -/
abbrev wrappedO : Tm (((([] : Sig),x),x),x) := .val (.new (Twr o7) (dwr o7))

/-- The definitions of the inner literal, opened at `z'.k.g`: the method `a` uses the claim for
`o.B`, lifted under the parameter `x`. -/
def wrO_inner :
    FDefs ((Gh.cons TB).consSelf (Twr o7)) Δh.lift.lift zkg (dnIq.substPath zkg)
      ((WIq (.var (.there (.there (.there (.there (.there .here))))))).substPath zkg) :=
  .ty_defs_cons
    (.ty_defs_cons (.ty_defs_one .ty_def_typ)
      (.ty_def_all (.ty_all_intro (.ty_var rfl))) rfl)
    (.ty_def_all
      (.ty_all_intro
        (.ty_sub (.ty_var rfl)
          (.subtyp_trans .subtyp_top
            (.subtyp_sel2 (T := .top) (.ty_claim (U := .top) rfl))))))
    rfl

/-- The opened rule for the inner literal. -/
def wrO_mid :
    FDefs ((Gh.cons TB).consSelf (Twr o7)) Δh.lift.lift zk
      ((drrAt (o7 (t := ([] : Sig)))).substPath zk) ((TrrAt (o7 (t := ([] : Sig)))).substPath zk) :=
  .ty_defs_one
    (.ty_def_open (T := WIq (.var (.there (.there (.there (.there (.there .here)))))))
      (ds := dnIq) rfl wrO_inner)

/-- **The wrapper at `o` under the unused parameter**: the opened rule, twice, with the claim in
the innermost body. -/
def wrO_F : FTy (Gh.cons TB) Δh.lift wrappedO (.mu (Twr o7)) :=
  .ty_new_intro (.ty_defs_one (.ty_def_open rfl wrO_mid))

/-- The substitution equations: removing the unused parameter gives the wrapper of GDOT-37. -/
theorem wrO_subst_eq :
    wrappedO.substPath (.var (.there .here)) = wrapped ∧
      (Ty.mu (Twr (o7 (t := ([] : Sig))))).substPath (.var (.there .here)) = .mu (Twr o6) :=
  ⟨rfl, rfl⟩

/-- **The wrapper at `o`, by the substitution theorem, from a derivation that uses the claim
inside two nested opened premises**: the claim is carried to the claim at the substituted
path. -/
def wr_by_subst_claim : FTy Gh Δh wrapped (.mu (Twr o6)) :=
  ftm_cast wrO_subst_eq.1 wrO_subst_eq.2 (fsubst_tm arg_F wrO_F)

/-! ## What the substitution did, measured on the derivations -/

mutual
/-- The number of uses of the claim rule in a derivation.  The accepted premise in avoiding mode
of `subtyp_mu` is not looked into. -/
def tyClaims {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} : FTy G Δ t T → Nat
  | .ty_var _ => 0
  | .ty_all_intro d => tyClaims d
  | .ty_all_elim d₁ d₂ => tyClaims d₁ + tyClaims d₂
  | .ty_new_intro d => defsClaims d
  | .ty_new_elim d => tyClaims d
  | .ty_rcd_intro d => tyClaims d
  | .ty_let d₁ d₂ => tyClaims d₁ + tyClaims d₂
  | .ty_sngl d₁ d₂ => tyClaims d₁ + tyClaims d₂
  | .ty_path_elim d₁ d₂ => tyClaims d₁ + tyClaims d₂
  | .ty_rec_intro d => tyClaims d
  | .ty_rec_elim d => tyClaims d
  | .ty_and_intro d₁ d₂ => tyClaims d₁ + tyClaims d₂
  | .ty_sub d c => tyClaims d + subClaims c
  | .ty_claim _ => 1
def subClaims {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} : FSub G Δ S T → Nat
  | .subtyp_top => 0
  | .subtyp_bot => 0
  | .subtyp_refl => 0
  | .subtyp_trans d₁ d₂ => subClaims d₁ + subClaims d₂
  | .subtyp_and11 => 0
  | .subtyp_and12 => 0
  | .subtyp_and2 d₁ d₂ => subClaims d₁ + subClaims d₂
  | .subtyp_fld d => subClaims d
  | .subtyp_typ d₁ d₂ => subClaims d₁ + subClaims d₂
  | .subtyp_sngl_pq dp dq _ => tyClaims dp + tyClaims dq
  | .subtyp_sngl_qp dp dq _ => tyClaims dp + tyClaims dq
  | .subtyp_sel2 d => tyClaims d
  | .subtyp_sel1 d => tyClaims d
  | .subtyp_all d₁ d₂ => subClaims d₁ + subClaims d₂
  | .subtyp_mu _ => 0
def defClaims {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {dd : Def s} {D : Dec s} :
    FDef G Δ r dd D → Nat
  | .ty_def_typ => 0
  | .ty_def_all d => tyClaims d
  | .ty_def_open _ d => defsClaims d
  | .ty_def_path d => tyClaims d
  | .ty_def_new_fresh _ d => defsClaims d
def defsClaims {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s} :
    FDefs G Δ r ds T → Nat
  | .ty_defs_one d => defClaims d
  | .ty_defs_cons d₁ d₂ _ => defsClaims d₁ + defClaims d₂
end

/-- Both source derivations of the wrapper nest the opened rule twice. -/
theorem wrX_depth : tyDepth wrX_F = 2 := rfl

theorem wrO_depth : tyDepth wrO_F = 2 := rfl

/-- **The substituted derivations keep the nesting of the opened rule**: one use for the reduct,
two nested uses for the wrapper, in both instances. -/
theorem subst_depths :
    tyDepth red_by_subst = 1 ∧ tyDepth wr_by_subst = 2 ∧ tyDepth wr_by_subst_claim = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- **The claim, before and after.**  The body of the function and the wrapper with `x` use no
claim; after the substitution of the claim-typed argument the derivation uses the claim once,
where the variable was read.  The wrapper at `o` under the unused parameter uses the claim
once, and so does its substitution. -/
theorem subst_claims :
    tyClaims body_F = 0 ∧ tyClaims red_by_subst = 1 ∧
      tyClaims wrX_F = 0 ∧ tyClaims wr_by_subst = 1 ∧
      tyClaims wrO_F = 1 ∧ tyClaims wr_by_subst_claim = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end OpenedSubst

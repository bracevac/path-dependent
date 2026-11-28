import OpenedRec.Elab

/-!
# The reduct, and a nested use of the opened rule (GDOT-37, new)

**The reduct of the closed caller** (`ReachSubst/Closed.lean`, accepted), in the context and
claim environment of the call: `Gh = o : O, h : …` and `Δh`, the claim `o.B : ⊤..⊤`.

* `red_openedF`: its opened definitions in the fragment.  `f` is the identity at `z.g.C`; `a`
  uses the claim for `o.B` (`ty_claim`).  `red_openedF_incl`: it is the inclusion of the
  accepted derivation `red_opened`.
* `red_F`: **the exact reduct, typed in the fragment at its precise recursive type**: an
  ordinary literal (`ty_new_intro`) whose stored literal is typed by the opened rule.
* `red_F_elab`: its annotation, by the general theorem: typed, with exact erasure, with no
  sealed literal term, backed by every table that matches `Δh`.
* `red_new_and_old`: it is typed in the fragment, and it has no typing in the accepted source
  judgment, at any type, in the same context and claim environment.
* `no_translation_back`: so there is no translation of the derivations of the fragment into the
  accepted judgment that keeps the context, the claims, the term and the type.

**A nested use.**  The stored literal of the reduct, stored in a further object:

```text
wrapped = ν(z' : { k : μ(z. { g : μ(w. W) }) })  { k = ν(z : { g : μ(w. W) }) { g = ν(w : W) dn } }

W  = {C : w.C..w.C} ∧ {f : ∀(u : z.g.C) w.C} ∧ {a : ∀(u : ⊤) o.B}
dn = { C = w.C;  f = λ(u : z.g.C). u;  a = λ(u : ⊤). u }
```

in the scope of `o` and `h`, with the context `Gh` and the claims `Δh`.  The path of the middle
literal is `z'.k`, and that of the inner one is `z'.k.g`.

* `WI`, `dnI`, `wr_open1_ty`, `wr_open1_ds`: the type and the body of the inner literal after
  the first opening, `z := z'.k`, written out.
* `wr_inner`: the definitions of the inner literal, opened at `z'.k.g`, in the fragment, in the
  context `Gh, z'` with the claims `Δh` lifted.  `a` uses the claim for `o.B`.
* `wr_mid`: the definitions of the middle literal, opened at `z'.k`: **the opened rule, with
  `wr_inner` as its premise.**
* `wr_F`: the whole literal: `ty_new_intro`, then **the opened rule, with `wr_mid` as its
  premise.**  So the opened rule is used inside the opened premise of another use.
* `wr_elab`: its annotation, by the same general theorem.

* `tyDepth`, `subDepth`, `defDepth`, `defsDepth`: the greatest number of uses of the opened rule
  nested in one another, in a derivation.  `red_depth`: one, for `red_F`.  `wr_depth`: two, for
  `wr_F`.

* `empty_lift`: the lift of the empty claim environment is empty.  No rule of the fragment adds
  a claim, so a closed derivation with no claim has none at any premise.
-/

namespace OpenedRec

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval (SealTab MemSeal)
open RuleAudit (lf)
open SrcWeaken (la)
open SelfAlloc (lg lB)
open TermSubst (lC zg)
open SubstBoundary (WrAt dnr TrrAt drrAt)
open SealSource
open ReachSubst
open OpenedPilot
open OpenedFragment

/-! ## The reduct -/

/-- **The opened definitions of the reduct, in the fragment.** -/
def red_openedF :
    FDefs (Gh.consSelf (TrrAt o5)) Δh.lift zg (dnr.substPath zg)
      ((WrAt (o5 (t := ([] : Sig)))).substPath zg) :=
  .ty_defs_cons
    (.ty_defs_cons (.ty_defs_one .ty_def_typ)
      (.ty_def_all (.ty_all_intro (.ty_var rfl))) rfl)
    (.ty_def_all
      (.ty_all_intro
        (.ty_sub (.ty_var rfl)
          (.subtyp_trans .subtyp_top
            (.subtyp_sel2 (T := .top) (.ty_claim (U := .top) rfl))))))
    rfl

/-- It is the inclusion of the accepted derivation. -/
theorem red_openedF_incl : inclDefs red_opened red_opened_tf = red_openedF := rfl

/-- **The exact reduct, in the fragment**, at its precise recursive type, over `Gh; Δh`. -/
def red_F : FTy Gh Δh reduct (.mu (TrrAt o5)) :=
  .ty_new_intro (.ty_defs_one (.ty_def_open rfl red_openedF))

/-- **Its annotation, by the general theorem.** -/
theorem red_F_elab (J : PRel ((([] : Sig),x),x)) :
    ∃ a : ATm ((([] : Sig),x),x), TTy J Gh a (.mu (TrrAt o5)) ∧ a.erase = reduct ∧ tmNoS a ∧
      ∀ Ξ, Matches Δh Ξ → a.Backed Ξ :=
  frag_elab red_F J

/-- **Typed in the fragment, and not in the accepted source judgment**, in the same context and
claim environment. -/
theorem red_new_and_old :
    Nonempty (FTy Gh Δh reduct (.mu (TrrAt o5))) ∧
      ∀ T : Ty ((([] : Sig),x),x), ¬ Nonempty (STy Gh Δh reduct T) :=
  ⟨⟨red_F⟩, reached_not_typed⟩

/-- **No translation back**: the derivations of the fragment are not all derivations of the
accepted judgment, at the same context, claims, term and type. -/
theorem no_translation_back :
    ¬ (∀ {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s},
        FTy G Δ t T → Nonempty (STy G Δ t T)) :=
  fun h => reached_not_typed _ (h red_F)

/-! ## A nested use of the opened rule -/

/-- The field of the wrapper. -/
abbrev lk : Label := .trm 3

/-- `o`, under `h`, the self `z'` of the wrapper, the self `z` of the middle literal, the self
`w` of the inner literal and a parameter. -/
abbrev o6 {t : Sig} : Path ((((((t,x),x),x),x),x),x) :=
  .var (.there (.there (.there (.there (.there .here)))))

/-- `{ k : μ(z. { g : μ(w. W) }) }`, under the self `z'` of the wrapper. -/
abbrev Twr {u : Sig} (q : Path ((((u,x),x),x),x)) : Ty (u,x) :=
  .rcd (.trm lk (.mu (TrrAt q)))

/-- `{ k = ν(z : { g : μ(w. W) }) { g = ν(w : W) dn } }`, under `z'`. -/
abbrev dwr {u : Sig} (q : Path ((((u,x),x),x),x)) : Defs (u,x) :=
  .cons .nil (.trm lk (.defv (.new (TrrAt q) (drrAt q))))

/-- **The wrapped literal**, in the scope of `o` and `h`. -/
abbrev wrapped : Tm ((([] : Sig),x),x) := .val (.new (Twr o6) (dwr o6))

/-- The path of the middle literal, `z'.k`. -/
abbrev zk {t : Sig} : Path (t,x) := (Path.var .here).sel lk

/-- The path of the inner literal, `z'.k.g`. -/
abbrev zkg {t : Sig} : Path (t,x) := ((Path.var .here).sel lk).sel lg

/-- The type of the inner literal after the first opening, under `z'` and its self `w`:
`{C : w.C..w.C} ∧ {f : ∀(u : z'.k.g.C) w.C} ∧ {a : ∀(u : ⊤) o.B}`. -/
abbrev WI : Ty ((((([] : Sig),x),x),x),x) :=
  .and (.and (.rcd (.typ lC (.sel (.var .here) lC) (.sel (.var .here) lC)))
      (.rcd (.trm lf (.all (.sel (((Path.var (.there .here)).sel lk).sel lg) lC)
        (.sel (.var (.there .here)) lC)))))
    (.rcd (.trm la (.all .top (.sel (.var (.there (.there (.there (.there .here))))) lB))))

/-- The body of the inner literal after the first opening:
`{ C = w.C;  f = λ(u : z'.k.g.C). u;  a = λ(u : ⊤). u }`. -/
abbrev dnI : Defs ((((([] : Sig),x),x),x),x) :=
  .cons (.cons (.cons .nil (.typ lC (.sel (.var .here) lC)))
      (.trm lf (.defv (.lam (.sel (((Path.var (.there .here)).sel lk).sel lg) lC)
        (.path (.var .here))))))
    (.trm la (.defv (.lam .top (.path (.var .here)))))

/-- The first opening, of the type: `z := z'.k`. -/
theorem wr_open1_ty :
    (TrrAt (o6 (t := ([] : Sig)))).substPath zk = .rcd (.trm lg (.mu WI)) := rfl

/-- The first opening, of the definitions. -/
theorem wr_open1_ds :
    (drrAt (o6 (t := ([] : Sig)))).substPath zk = .cons .nil (.trm lg (.defv (.new WI dnI))) :=
  rfl

/-- **The definitions of the inner literal, opened at `z'.k.g`**, in the context `Gh, z'` with
the claims `Δh` lifted.  `f` is the identity at `z'.k.g.C`; `a` uses the claim for `o.B`. -/
def wr_inner :
    FDefs (Gh.consSelf (Twr o6)) Δh.lift zkg (dnI.substPath zkg) (WI.substPath zkg) :=
  .ty_defs_cons
    (.ty_defs_cons (.ty_defs_one .ty_def_typ)
      (.ty_def_all (.ty_all_intro (.ty_var rfl))) rfl)
    (.ty_def_all
      (.ty_all_intro
        (.ty_sub (.ty_var rfl)
          (.subtyp_trans .subtyp_top
            (.subtyp_sel2 (T := .top) (.ty_claim (U := .top) rfl))))))
    rfl

/-- **The definitions of the middle literal, opened at `z'.k`**: the opened rule for the inner
literal, with `wr_inner` as its premise. -/
def wr_mid :
    FDefs (Gh.consSelf (Twr o6)) Δh.lift zk ((drrAt (o6 (t := ([] : Sig)))).substPath zk)
      ((TrrAt (o6 (t := ([] : Sig)))).substPath zk) :=
  .ty_defs_one (.ty_def_open (T := WI) (ds := dnI) rfl wr_inner)

/-- **The wrapped literal, in the fragment**: the opened rule for the middle literal, with
`wr_mid` as its premise.  The opened rule is used inside the opened premise of another use. -/
def wr_F : FTy Gh Δh wrapped (.mu (Twr o6)) :=
  .ty_new_intro (.ty_defs_one (.ty_def_open rfl wr_mid))

/-- **Its annotation, by the general theorem.** -/
theorem wr_elab (J : PRel ((([] : Sig),x),x)) :
    ∃ a : ATm ((([] : Sig),x),x), TTy J Gh a (.mu (Twr o6)) ∧ a.erase = wrapped ∧ tmNoS a ∧
      ∀ Ξ, Matches Δh Ξ → a.Backed Ξ :=
  frag_elab wr_F J

/-! ## The nesting of the opened rule in a derivation -/

mutual
/-- The greatest number of uses of the opened rule nested in one another. -/
def tyDepth {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} : FTy G Δ t T → Nat
  | .ty_var _ => 0
  | .ty_all_intro d => tyDepth d
  | .ty_all_elim d₁ d₂ => max (tyDepth d₁) (tyDepth d₂)
  | .ty_new_intro d => defsDepth d
  | .ty_new_elim d => tyDepth d
  | .ty_rcd_intro d => tyDepth d
  | .ty_let d₁ d₂ => max (tyDepth d₁) (tyDepth d₂)
  | .ty_sngl d₁ d₂ => max (tyDepth d₁) (tyDepth d₂)
  | .ty_path_elim d₁ d₂ => max (tyDepth d₁) (tyDepth d₂)
  | .ty_rec_intro d => tyDepth d
  | .ty_rec_elim d => tyDepth d
  | .ty_and_intro d₁ d₂ => max (tyDepth d₁) (tyDepth d₂)
  | .ty_sub d c => max (tyDepth d) (subDepth c)
  | .ty_claim _ => 0
def subDepth {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} : FSub G Δ S T → Nat
  | .subtyp_top => 0
  | .subtyp_bot => 0
  | .subtyp_refl => 0
  | .subtyp_trans d₁ d₂ => max (subDepth d₁) (subDepth d₂)
  | .subtyp_and11 => 0
  | .subtyp_and12 => 0
  | .subtyp_and2 d₁ d₂ => max (subDepth d₁) (subDepth d₂)
  | .subtyp_fld d => subDepth d
  | .subtyp_typ d₁ d₂ => max (subDepth d₁) (subDepth d₂)
  | .subtyp_sngl_pq dp dq _ => max (tyDepth dp) (tyDepth dq)
  | .subtyp_sngl_qp dp dq _ => max (tyDepth dp) (tyDepth dq)
  | .subtyp_sel2 d => tyDepth d
  | .subtyp_sel1 d => tyDepth d
  | .subtyp_all d₁ d₂ => max (subDepth d₁) (subDepth d₂)
  | .subtyp_mu _ => 0
def defDepth {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {dd : Def s} {D : Dec s} :
    FDef G Δ r dd D → Nat
  | .ty_def_typ => 0
  | .ty_def_all d => tyDepth d
  | .ty_def_open _ d => defsDepth d + 1
  | .ty_def_path d => tyDepth d
  | .ty_def_new_fresh _ d => defsDepth d
def defsDepth {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s} :
    FDefs G Δ r ds T → Nat
  | .ty_defs_one d => defDepth d
  | .ty_defs_cons d₁ d₂ _ => max (defsDepth d₁) (defDepth d₂)
end

/-- The reduct uses the opened rule once. -/
theorem red_depth : tyDepth red_F = 1 := rfl

/-- **The wrapped literal uses the opened rule inside the premise of the opened rule.** -/
theorem wr_depth : tyDepth wr_F = 2 := rfl

/-! ## Claims in a closed derivation -/

/-- The lift of the empty claim environment is empty. -/
theorem empty_lift {s : Sig} : (SCl.empty : SCl s).lift = SCl.empty := by
  funext l A
  show (match unweaken l with
    | none => none
    | some l₀ => ((SCl.empty : SCl s) l₀ A).map (fun b => (b.1.weaken, b.2.weaken))) = none
  cases unweaken l <;> rfl

end OpenedRec

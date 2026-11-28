import NestedValues.NoClaim
import RuleAudit.Packaging

/-!
# Erased rules with no direct counterpart: exact statements (GDOT-26, new)

Theorems about the accepted source judgment, each quantifying over **every derivation** of the
stated sequent, at the scope stated.  They are of two kinds.

**One is about a term.**  `empty_literal_untyped`: the literal with an empty body has no typing,
at every annotation and every result type, in every context and claim environment.  Nothing here
types that same literal.

**The others are about rules**: definition typing, and three subtyping statements.  Those do not
say that a program has no typing.  `RuleAudit/Packaging.lean` has general statements at a path
and at an allocation variable, with their own premises.

**Definition typing is exact.**  The artifact types a definition with subsumption: abstract
bounds for a type member (`iD_Typ_Abs`), a stored value as a term at any of its types
(`iD_Val`), a path member at a supertype (`iD_Path_Sub`).  Here:

* `def_typ_exact`: a type definition `{A = T}` has only the declaration `{A : T..T}`.
* `def_new_exact`: a stored literal `ν(z : T) ds` has only the declaration at `μ(z. T)`.
* `def_path_exact`: a path member `{a = q}` has only the declaration at `q.type`.
* `def_lam_shape`: a stored function has only declarations at function types.
* `no_empty_defs`: an empty list of definitions has no typing, since no rule concludes one.
* `empty_literal_untyped`: **so the literal with an empty body has no typing as a term**,
  through `ty_new_intro`, `ty_new_pub` and subsumption.  This is a restriction of the syntax of
  the accepted judgment and of its definition rules.  It does not come from a delayed self or
  from a claim, and it is not one of the subtyping counterexamples below.  No replacement for
  the same literal is proved.  The artifact's Figure 2 returns the empty object from
  `newTypeTop`.

**Subtyping between a recursive type and a record type.**  The artifact's `iMu_Sub` and
`iSub_Mu` are `μ(z. T↑) <: T` and `T <: μ(z. T↑)`.

* `mu_not_below_rcd`, `rcd_not_below_mu`: **in the empty context, whatever the claim
  environment, no recursive type is a subtype of a record type, and no record type of a recursive
  type.**  So the two erased rules have no derivation there at any record type
  (`iMu_Sub_erased_refuted`, `iSub_Mu_erased_refuted`), and the erased form of the derived rule
  `iSub_Bind_1` is not admissible (`iSub_Bind_1_erased_not_admissible`).  The proof is a model: a type denotes a
  set of head shapes, and every rule of `SSub` preserves inclusion (`ssub_head`); the rules that
  need a typed path have none in a scope with no variable (`no_path_of_no_var`).

**Subtyping between recursive types, when the comparison of the bodies reads the self.**  The
artifact's `iMu_Sub_Mu` compares the bodies under the self at the first body.  With

```text
T1 = {A : ⊤..⊤} ∧ {f : ⊤}        T2 = {f : z.A}
```

* `selfread_premise`: `T1 <: T2` under `z :ˢ T1`, **in ordinary mode**: `⊤ <: z.A` is read from
  the self.
* `selfread_avoiding_refuted`: that comparison has no derivation in avoiding mode, the premise of
  the accepted `subtyp_mu`.
* `selfread_conclusion_refuted`: **`μ(z. T1) <: μ(z. T2)` has no derivation**, in the empty
  context with no claim.  So the erased `iMu_Sub_Mu`, with an ordinary premise, is not admissible
  in the accepted subtyping (`mu_mu_unrestricted_not_admissible`).  The model: a body denotes a
  set of finite trees of fields, a selection denotes the empty set, and no path is typed in
  avoiding mode when every variable is avoided and there is no claim (`no_npath`, `nsub_sound`,
  `ssub_sound`).
* `selfread_at_path`: the same comparison **at a path**: a variable at `μ(z. T1)` is at
  `μ(z. T2)`, by `mu_sub_at_path`.

The proof scripts of the two benchmarks, as they are written, make comparisons of this kind:
their subsumptions between recursive types select a type member at the self (`rule-audit.md`).
That is an observation about those scripts.  It does not show that every derivation of those
benchmark statements must read the self: only the instance above has a proof that avoiding mode
fails.
-/

namespace RuleAudit

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource

/-! ## Definition typing is exact -/

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s}

/-- **A type definition has only its exact declaration.** -/
theorem def_typ_exact {A : Label} {T : Ty s} {D : Dec s} (d : SDef G Δ r (.typ A T) D) :
    D = .typ A T T := by
  cases d; rfl

/-- **A stored literal has only the declaration at its recursive type.** -/
theorem def_new_exact {b : Label} {T : Ty (s,x)} {ds : Defs (s,x)} {D : Dec s}
    (d : SDef G Δ r (.trm b (.defv (.new T ds))) D) : D = .trm b (.mu T) := by
  cases d <;> rfl

/-- **A path member has only the declaration at the singleton type of its path.** -/
theorem def_path_exact {b : Label} {q : Path s} {D : Dec s}
    (d : SDef G Δ r (.trm b (.defp q)) D) : D = .trm b (.sngl q) := by
  cases d; rfl

/-- A stored function has only declarations at function types. -/
theorem def_lam_shape {b : Label} {T : Ty s} {t : Tm (s,x)} {D : Dec s}
    (d : SDef G Δ r (.trm b (.defv (.lam T t))) D) : ∃ U V, D = .trm b (.all U V) := by
  cases d; exact ⟨_, _, rfl⟩

/-- There is no typing of the empty list of definitions. -/
theorem no_empty_defs {T : Ty s} : ¬ Nonempty (SDefs G Δ r .nil T) := fun ⟨d⟩ => nomatch d

end

/-- **The empty object has no typing.** -/
theorem empty_literal_untyped {s : Sig} {G : Ctx s} {Δ : SCl s} {T : Ty (s,x)} {V : Ty s}
    (d : STy G Δ (.val (.new T .nil)) V) : False := by
  match d with
  | .ty_new_intro d₁ => exact nomatch d₁
  | .ty_new_pub _ d₁ _ _ => exact nomatch d₁
  | .ty_sub d₁ _ => exact empty_literal_untyped d₁

/-! ## No path in a scope with no variable -/

/-- A scope with no term variable has no path. -/
theorem no_path_of_no_var {s : Sig} (hv : BVar s .var → False) : Path s → False
  | .var x => hv x
  | .sel p _ => no_path_of_no_var hv p

/-- The empty scope has no term variable. -/
theorem no_closed_var : BVar ([] : Sig) .var → False := fun x => nomatch x

theorem no_closed_path : Path ([] : Sig) → False := no_path_of_no_var no_closed_var

/-! ## A recursive type and a record type -/

/-- The head of a type. -/
inductive Head where
  | mu
  | rcd
  | all

/-- The heads that a type denotes. -/
def K0 {t : Sig} : Ty t → Head → Prop
  | .top, _ => True
  | .bot, _ => False
  | .rcd _, h => h = .rcd
  | .and T U, h => K0 T h ∧ K0 U h
  | .sel _ _, _ => False
  | .mu _, h => h = .mu
  | .all _ _, h => h = .all
  | .sngl _, _ => False

/-- **Every rule of subtyping preserves the heads**, in a scope with no variable, for any
context and claim environment of it. -/
theorem ssub_head {s : Sig} {G : Ctx s} {Δ : SCl s} {S U : Ty s} (d : SSub G Δ S U)
    (hv : BVar s .var → False) (h : Head) (k : K0 S h) : K0 U h := by
  match d with
  | .subtyp_top => simp only [K0]
  | .subtyp_bot => simp only [K0] at k
  | .subtyp_refl => exact k
  | .subtyp_trans d₁ d₂ => exact ssub_head d₂ hv h (ssub_head d₁ hv h k)
  | .subtyp_and11 => simp only [K0] at k; exact k.1
  | .subtyp_and12 => simp only [K0] at k; exact k.2
  | .subtyp_and2 d₁ d₂ => simp only [K0]; exact ⟨ssub_head d₁ hv h k, ssub_head d₂ hv h k⟩
  | .subtyp_fld _ => simpa only [K0] using k
  | .subtyp_typ _ _ => simpa only [K0] using k
  | .subtyp_sngl_pq (p := p) _ _ _ => exact (no_path_of_no_var hv p).elim
  | .subtyp_sngl_qp (p := p) _ _ _ => exact (no_path_of_no_var hv p).elim
  | .subtyp_sel2 (p := p) _ => exact (no_path_of_no_var hv p).elim
  | .subtyp_sel1 (p := p) _ => exact (no_path_of_no_var hv p).elim
  | .subtyp_all _ _ => simpa only [K0] using k
  | .subtyp_mu _ => simpa only [K0] using k

/-- **No closed recursive type is a subtype of a closed record type**, in the empty context,
whatever the claim environment. -/
theorem mu_not_below_rcd (Δ : SCl ([] : Sig)) (T : Ty (([] : Sig),x)) (D : Dec ([] : Sig)) :
    ¬ Nonempty (SSub .nil Δ (.mu T) (.rcd D)) := fun ⟨d⟩ => by
  have h := ssub_head d no_closed_var .mu (by simp only [K0])
  simp only [K0] at h
  cases h

/-- **No closed record type is a subtype of a closed recursive type**, in the empty context. -/
theorem rcd_not_below_mu (Δ : SCl ([] : Sig)) (D : Dec ([] : Sig)) (T : Ty (([] : Sig),x)) :
    ¬ Nonempty (SSub .nil Δ (.rcd D) (.mu T)) := fun ⟨d⟩ => by
  have h := ssub_head d no_closed_var .rcd (by simp only [K0])
  simp only [K0] at h
  cases h

/-- The erased `iMu_Sub`, at any closed record type: no derivation. -/
theorem iMu_Sub_erased_refuted (D : Dec ([] : Sig)) :
    ¬ Nonempty (SSub .nil SCl.empty (.mu (Ty.rcd D).weaken) (.rcd D)) :=
  mu_not_below_rcd _ _ D

/-- The erased `iSub_Mu`, at any closed record type: no derivation. -/
theorem iSub_Mu_erased_refuted (D : Dec ([] : Sig)) :
    ¬ Nonempty (SSub .nil SCl.empty (.rcd D) (.mu (Ty.rcd D).weaken)) :=
  rcd_not_below_mu _ D _

/-- The erased `iSub_Bind_1`, the artifact's derived rule
`(z :ˢ T1 ⊢ T1 <: T2↑) ⟹ μ(z. T1) <: T2`: **not admissible**.  At `T1 = {D}↑`, `T2 = {D}` the
premise is reflexivity and the conclusion is the erased `iMu_Sub`. -/
theorem iSub_Bind_1_erased_not_admissible (D : Dec ([] : Sig)) :
    Nonempty (SSub (Ctx.nil.consSelf (Ty.rcd D).weaken) SCl.empty.lift (Ty.rcd D).weaken
        (Ty.rcd D).weaken) ∧
      ¬ Nonempty (SSub .nil SCl.empty (.mu (Ty.rcd D).weaken) (.rcd D)) :=
  ⟨⟨.subtyp_refl⟩, iMu_Sub_erased_refuted D⟩

/-! ## Recursive types whose comparison reads the self -/

/-- Finite trees of fields. -/
inductive W where
  | atom : W
  | fld : Label → W → W

mutual
/-- The trees that a type denotes: a field record denotes the trees with that field; a selection
denotes none; a type-member record, a function type and a recursive type denote all. -/
def I1 {t : Sig} : Ty t → W → Prop
  | .top, _ => True
  | .bot, _ => False
  | .rcd D, w => I1D D w
  | .and T U, w => I1 T w ∧ I1 U w
  | .sel _ _, _ => False
  | .mu _, _ => True
  | .all _ _, _ => True
  | .sngl _, _ => False
def I1D {t : Sig} : Dec t → W → Prop
  | .typ _ _ _, _ => True
  | .trm a T, w => ∃ w', w = .fld a w' ∧ I1 T w'
end

/-- **No path is typed in avoiding mode** when every variable is avoided and there is no claim. -/
theorem no_npath {t : Sig} {G : Ctx t} {Δ : SCl t} {a : Av t} {p : Path t} {U : Ty t}
    (d : NPath G Δ a p U) (ha : ∀ y, a y = true) (hc : NoClaims Δ) : False := by
  match d with
  | .var (x := y) h _ =>
      rw [ha y] at h
      exact Bool.noConfusion h
  | .claim h =>
      rw [hc _ _] at h
      cases h
  | .new_elim d₁ => exact no_npath d₁ ha hc
  | .rcd_intro d₁ => exact no_npath d₁ ha hc
  | .sngl d₁ _ => exact no_npath d₁ ha hc
  | .path_elim d₁ _ => exact no_npath d₁ ha hc
  | .rec_intro d₁ => exact no_npath d₁ ha hc
  | .rec_elim d₁ => exact no_npath d₁ ha hc
  | .and_intro d₁ _ => exact no_npath d₁ ha hc
  | .sub d₁ _ => exact no_npath d₁ ha hc

/-- **Every rule of avoiding-mode subtyping preserves the trees**, when every variable is avoided
and there is no claim. -/
theorem nsub_sound {t : Sig} {G : Ctx t} {Δ : SCl t} {a : Av t} {S U : Ty t}
    (d : NSub G Δ a S U) (ha : ∀ y, a y = true) (hc : NoClaims Δ) (w : W) (k : I1 S w) :
    I1 U w := by
  match d with
  | .top => simp only [I1]
  | .bot => simp only [I1] at k
  | .refl => exact k
  | .trans d₁ d₂ => exact nsub_sound d₂ ha hc w (nsub_sound d₁ ha hc w k)
  | .and11 => simp only [I1] at k; exact k.1
  | .and12 => simp only [I1] at k; exact k.2
  | .and2 d₁ d₂ => simp only [I1]; exact ⟨nsub_sound d₁ ha hc w k, nsub_sound d₂ ha hc w k⟩
  | .fld d₁ =>
      simp only [I1, I1D] at k ⊢
      obtain ⟨w', e, k'⟩ := k
      exact ⟨w', e, nsub_sound d₁ ha hc w' k'⟩
  | .typ _ _ => simp only [I1, I1D]
  | .sngl_pq dp _ _ => exact (no_npath dp ha hc).elim
  | .sngl_qp dp _ _ => exact (no_npath dp ha hc).elim
  | .sel2 dp => exact (no_npath dp ha hc).elim
  | .sel1 dp => exact (no_npath dp ha hc).elim
  | .all _ _ => simp only [I1]
  | .mu _ => simp only [I1]

/-- Under the self of a scope with no variable, every variable is avoided. -/
theorem self_all_avoided {s : Sig} (hv : BVar s .var → False) :
    ∀ y : BVar (s,x) .var, (Av.none (s := s)).self y = true
  | .here => rfl
  | .there y => (hv y).elim

/-- The trees that a type denotes at the top: a recursive type denotes the trees of its body. -/
def I0 {t : Sig} : Ty t → W → Prop
  | .top, _ => True
  | .bot, _ => False
  | .rcd _, _ => True
  | .and T U, w => I0 T w ∧ I0 U w
  | .sel _ _, _ => False
  | .mu T, w => I1 T w
  | .all _ _, _ => True
  | .sngl _, _ => False

/-- **Every rule of subtyping preserves the trees**, in a scope with no variable and with no
claim. -/
theorem ssub_sound {s : Sig} {G : Ctx s} {Δ : SCl s} {S U : Ty s} (d : SSub G Δ S U)
    (hv : BVar s .var → False) (hc : NoClaims Δ) (w : W) (k : I0 S w) : I0 U w := by
  match d with
  | .subtyp_top => simp only [I0]
  | .subtyp_bot => simp only [I0] at k
  | .subtyp_refl => exact k
  | .subtyp_trans d₁ d₂ => exact ssub_sound d₂ hv hc w (ssub_sound d₁ hv hc w k)
  | .subtyp_and11 => simp only [I0] at k; exact k.1
  | .subtyp_and12 => simp only [I0] at k; exact k.2
  | .subtyp_and2 d₁ d₂ =>
      simp only [I0]; exact ⟨ssub_sound d₁ hv hc w k, ssub_sound d₂ hv hc w k⟩
  | .subtyp_fld _ => simp only [I0]
  | .subtyp_typ _ _ => simp only [I0]
  | .subtyp_sngl_pq (p := p) _ _ _ => exact (no_path_of_no_var hv p).elim
  | .subtyp_sngl_qp (p := p) _ _ _ => exact (no_path_of_no_var hv p).elim
  | .subtyp_sel2 (p := p) _ => exact (no_path_of_no_var hv p).elim
  | .subtyp_sel1 (p := p) _ => exact (no_path_of_no_var hv p).elim
  | .subtyp_all _ _ => simp only [I0]
  | .subtyp_mu d₁ =>
      simp only [I0] at k ⊢
      exact nsub_sound d₁ (self_all_avoided hv) hc.lift w k

/-- The labels of the instance. -/
abbrev lA : Label := .typ 0
abbrev lf : Label := .trm 0

/-- `{A : ⊤..⊤} ∧ {f : ⊤}`, under the self. -/
abbrev T1 {t : Sig} : Ty (t,x) := .and (.rcd (.typ lA .top .top)) (.rcd (.trm lf .top))

/-- `{f : z.A}`, under the self `z`. -/
abbrev T2 {t : Sig} : Ty (t,x) := .rcd (.trm lf (.sel (.var .here) lA))

/-- **The premise of the erased `iMu_Sub_Mu`, in ordinary mode**: `T1 <: T2` under the self at
`T1`; `⊤ <: z.A` is read from the self. -/
def selfread_premise :
    SSub (Ctx.nil.consSelf (T1 (t := []))) SCl.empty.lift (T1 (t := [])) T2 :=
  .subtyp_trans .subtyp_and12
    (.subtyp_fld (.subtyp_sel2 (.ty_sub (.ty_var rfl) .subtyp_and11)))

/-- That comparison has no derivation in avoiding mode. -/
theorem selfread_avoiding_refuted :
    ¬ Nonempty (NSub (Ctx.nil.consSelf (T1 (t := []))) SCl.empty.lift Av.none.self
      (T1 (t := [])) T2) := fun ⟨d⟩ => by
  have h := nsub_sound d (self_all_avoided no_closed_var) NoClaims.empty.lift (.fld lf .atom)
    (by simp only [I1, I1D]; exact ⟨trivial, .atom, rfl, trivial⟩)
  simp only [I1, I1D] at h
  obtain ⟨_, _, hf⟩ := h
  exact hf

/-- **Its conclusion has no derivation**: `μ(z. T1) <: μ(z. T2)`, in the empty context with no
claim. -/
theorem selfread_conclusion_refuted :
    ¬ Nonempty (SSub .nil SCl.empty (.mu (T1 (t := []))) (.mu T2)) := fun ⟨d⟩ => by
  have h := ssub_sound d no_closed_var NoClaims.empty (.fld lf .atom)
    (by simp only [I0, I1, I1D]; exact ⟨trivial, .atom, rfl, trivial⟩)
  simp only [I0, I1, I1D] at h
  obtain ⟨_, _, hf⟩ := h
  exact hf

/-- **The erased `iMu_Sub_Mu` with an ordinary premise is not admissible** in the accepted
subtyping: at this instance the premise is derivable and the conclusion is not. -/
theorem mu_mu_unrestricted_not_admissible :
    Nonempty (SSub (Ctx.nil.consSelf (T1 (t := []))) SCl.empty.lift (T1 (t := [])) T2) ∧
      ¬ Nonempty (SSub .nil SCl.empty (.mu (T1 (t := []))) (.mu T2)) :=
  ⟨⟨selfread_premise⟩, selfread_conclusion_refuted⟩

/-- **The same comparison at a path**: a variable at `μ(z. T1)` is at `μ(z. T2)`. -/
def selfread_at_path {t : Sig} {G : Ctx t} {Δ : SCl t} {y : BVar t .var}
    (hy : G.lookup y = .mu T1) : STy G Δ (.path (.var y)) (.mu T2) :=
  mu_sub_at_path (T := T1) (U := T2) (.ty_var hy)
    (.subtyp_trans .subtyp_and12
      (.subtyp_fld
        (.subtyp_sel2 (.ty_sub (.ty_rec_elim (T := T1) (.ty_var hy)) .subtyp_and11))))

end RuleAudit

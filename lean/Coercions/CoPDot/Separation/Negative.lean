import Coercions.CoPDot.Separation.PinnedPDot.Bridge.Lift
import Coercions.CoPDot.Separation.Cyclic1

/-!
# The candidate has no pDOT typing (GDOT-11)

`cyc_not_pdot`: `¬ Nonempty (HasTy .nil cyc_prog .top)`, for the pinned pDOT typing `HasTy`.

**The argument.**  Suppose a derivation.  It may give the `let` any type that subsumption allows
and may use any subtyping and path derivation; none of that is inspected.

1. *Annotation and lifting* (accepted, `source_reach`): the derivation has an annotated term,
   and every source execution of the program is the erasure of a machine run from it whose
   configurations satisfy the invariant.  The annotation is whatever the theorem builds.
2. *The source run to the call* (`call_run`): one step, the allocation.  So some machine
   configuration satisfies the invariant and erases to `⟨x ↦ literal, x.m x⟩`.
3. *Administrative steps* (accepted, `admin_progress`): they end, keeping the invariant and the
   erasure, at a configuration that is final or takes a real step.  It is not final: an
   application is not a normal form.
4. *The real step is the field call* (`real_step_impossible`).  An allocation or a `let` of a path
   has a `let` frame, whose erasure is a `let` (`plug_eq_app`).  A root call needs `x.m` to look
   up to a variable, and in this store it looks up to nothing but itself and its closure
   (`lookups_xm`).  So the step is `appFld` at the lambda stored at `x.m`.
5. *The argument is evidence at the stored parameter type* (`appFld_argument`): from the
   invariant at that configuration, by the canonical form of a raw function view and the
   uniqueness of the stored lambda, as in the accepted preservation proof.  Coercions stored at
   the field, wrappers and aliases are accounted for by those accepted lemmas: at the moment of
   the call the head is a bare view, and the argument's type is convertible to the domain of the
   stored lambda.
6. *The stored parameter type is `x.A`* (`LamAt.src`, `lstep_xm`): the stored lambda erases to the
   source lambda, whose annotation is the cyclic selection.  *The store context is `Γ1`*
   (`store_ctx`): the stored literal has its precise type, whatever type the source `let` chose.
7. *No evidence at a selection over `Γ1`* (`no_evidence_at_sel1`).  Contradiction.

`cyc_not_pdot_any`: so no pDOT typing at any type, by `subtyp_top`.  `strict_inclusion`: every
closed pDOT-typed program is typed by the source rules, and one program typed by the source rules
has no pDOT typing.

This is a statement about the pinned pDOT typing rules as vendored.  It uses the accepted
annotation theorem, machine and bridge of the calculus **without seals**; no seal construct
occurs in the negative argument.
-/

namespace SourceSeparation

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Conf Red Reds NormForm HasTy Lookups)
open CoPDotProbe (PRel Conv Head head)
open PinnedPDot.Ann
open PinnedPDot.Eval (Joinable WF Loc LSteps Reaches)
open PinnedPDot.Store (AStore StoreTy LitAt LamAt lsteps_iff_src)
open PinnedPDot.Mach
open PinnedPDot.Bridge
open SealSourceOld

/-! ## The source run to the call -/

/-- The literal of the candidate. -/
abbrev srcLit : Val [] :=
  .new T1 (.cons (.cons .nil (.typ LA zA)) (.trm lm (.defv (.lam zA (.path (.var .here))))))

/-- The store after the allocation. -/
abbrev γ₁ : Store S1 := Store.nil.cons srcLit

/-- The configuration of the call: `x.m x` over that store. -/
abbrev call_cfg : Conf := ⟨S1, γ₁, .app xm x⟩

theorem call_run : Reds ⟨[], .nil, cyc_prog⟩ call_cfg := .step ⟨_, .red_let_val⟩ .refl

/-- The closure that the source store has at `x.m`: `λ(v : x.A). v`. -/
abbrev mLam : Val S1 := .lam xA (.path (.var .here))

/-- One source lookup step from `x.m` reads that closure. -/
theorem lstep_xm {r : Rhs S1} (h : PDot.Source.LStep γ₁ (.defp xm) r) : r = .defv mLam := by
  cases h with
  | lookup_sel_p h' => cases h'
  | lookup_sel_v h' hg =>
      cases h' with
      | lookup_var =>
          have e := Option.some.inj hg
          obtain ⟨_, e⟩ := Def.trm.inj e
          subst e
          rfl

/-- The source lookup of `x.m` reaches itself and its closure, and nothing else. -/
theorem lookups_xm {r : Rhs S1} (h : Lookups γ₁ (.defp xm) r) : r = .defp xm ∨ r = .defv mLam := by
  cases h with
  | refl => exact .inl rfl
  | step h₁ h₂ =>
      have e := lstep_xm h₁
      subst e
      cases h₂ with
      | refl => exact .inr rfl
      | step h₃ _ => cases h₃

/-! ## Erasure of a configuration -/

/-- A term in at least one `let` frame is a `let`. -/
theorem plug_lett {s : Sig} : ∀ (L : List (Tm (s,x))) (t : Tm s) (u : Tm (s,x)),
    ∃ t' u', plug L (.lett t u) = .lett t' u'
  | [], t, u => ⟨t, u, rfl⟩
  | v :: L, t, u => plug_lett L (.lett t u) v

/-- If a term in its frames is an application, there is no frame. -/
theorem plug_eq_app {s : Sig} {L : List (Tm (s,x))} {t : Tm s} {p q : Path s}
    (h : plug L t = .app p q) : L = [] ∧ t = .app p q := by
  cases L with
  | nil => exact ⟨rfl, h⟩
  | cons u L =>
      obtain ⟨t', u', e⟩ := plug_lett L t u
      have h' : plug L (.lett t u) = .app p q := h
      rw [e] at h'
      cases h'

/-- The store and the term of the erasure. -/
theorem erase_inj {s : Sig} {c : Cfg s} {γ : Store s} {t : Tm s} (e : c.erase = ⟨s, γ, t⟩) :
    c.σ.erase = γ ∧ plug (eraseK c.K) c.r.erase = t := by
  have e' : (⟨s, c.σ.erase, plug (eraseK c.K) c.r.erase⟩ : Conf) = ⟨s, γ, t⟩ := e
  cases e'
  exact ⟨rfl, rfl⟩

/-! ## The store context -/

/-- **A typed store that erases to the store of the call has the context `Γ1`**: the literal is
stored at its precise type. -/
theorem store_ctx {σ : AStore S1} {Γ : Ctx S1} (hσ : StoreTy σ Γ) (e : σ.erase = γ₁) : Γ = Γ1 := by
  cases hσ with
  | cons hσ' hv =>
      cases hσ'
      cases hv with
      | lam _ =>
          have e' : Store.cons Store.nil (Val.lam _ _) = γ₁ := e
          obtain ⟨_, e₂⟩ := Store.cons.inj e'
          cases e₂
      | new _ =>
          have e' : Store.cons Store.nil (Val.new _ _) = γ₁ := e
          obtain ⟨_, e₂⟩ := Store.cons.inj e'
          obtain ⟨eT, _⟩ := Val.new.inj e₂
          subst eT
          rfl

/-! ## The argument of a field call -/

/-- **At a field call the argument is evidence at the parameter type of the stored lambda.**
From the invariant alone, by the canonical form of the raw head and the uniqueness of the lambda
at the location reached; the steps are those of the accepted preservation proof for `appFld`. -/
theorem appFld_argument {s : Sig} {σ : AStore s} {K : List (Frame s)} {p p' q l : Path s}
    {Q : PEv s} {S₀ : Ty s} {t : ATm (s,x)} {c : Co s} {A : Ty s}
    (h : Ok ⟨σ, K, .appR p (.ret (.bare p')) q Q⟩ A)
    (hlk : Lookups σ.erase (.defp p) (.defp l)) (hlam : LamAt σ l S₀ t (some c)) :
    ∃ Γ, StoreTy σ Γ ∧ PTy (Joinable Γ) Γ Q S₀ := by
  cases h with
  | intro hσ hr hK =>
      have hΓ := hσ.wf
      cases hr with
      | appR he hp hQ hq =>
          cases he with
          | ret hw =>
              rcases VwTyR.canon_all hΓ hw with
                ⟨p'', l₀, S₁, t₁, c₁, T₀, e, hs, hlam₀, hv, hconv⟩ | ⟨c', d', w', S₁, e, _⟩
              · cases e
                have hp' : _ = _ := hp
                subst hp'
                have hs' := (lsteps_iff_src hσ).2 hlk
                obtain ⟨_, D₀, _, hl₀, _⟩ := hlam₀.typed hσ
                obtain ⟨_, D', _, hl', _⟩ := hlam.typed hσ
                obtain ⟨e₁, _⟩ := Reaches.unique hΓ ⟨hs, hl₀⟩ ⟨hs', hl'⟩
                subst e₁
                obtain ⟨rfl, rfl, _⟩ := hlam₀.unique hlam
                exact ⟨_, hσ, PTy.conv hQ hconv.all_inv.1⟩
              · cases e

/-! ## No real step at the call -/

/-- **A configuration that satisfies the invariant and erases to the call cannot take a real
step.** -/
theorem real_step_impossible {c₁ : Cfg S1} {A : Ty S1} (hok : Ok c₁ A) (he : c₁.erase = call_cfg)
    {s' : Sig} {c₂ : Cfg s'} {ρ : Rename S1 s'} (hr : RStep c₁ c₂ ρ) : False := by
  obtain ⟨eσ, et⟩ := erase_inj he
  cases hr with
  | letVal => exact nomatch (plug_eq_app et).1
  | letPath => exact nomatch (plug_eq_app et).1
  | app hlk hlam =>
      -- a root call: `x.m` would look up to a variable
      obtain ⟨_, ea⟩ := plug_eq_app et
      obtain ⟨ep, _⟩ := Tm.app.inj ea
      subst ep
      have eσ' : _ = γ₁ := eσ
      rw [eσ'] at hlk
      cases hlam with
      | root _ =>
          rcases lookups_xm hlk with e | e
          · exact nomatch (Rhs.defp.inj e)
          · cases e
  | appFld hlk hlam =>
      obtain ⟨_, ea⟩ := plug_eq_app et
      obtain ⟨ep, _⟩ := Tm.app.inj ea
      subst ep
      have eσ' : _ = γ₁ := eσ
      -- the evidence of the argument, at the parameter type of the stored lambda
      obtain ⟨Γ, hσ, hQ⟩ := appFld_argument hok hlk hlam
      -- the stored lambda is the one of the source: its parameter type is `x.A`
      have hsrc := hlam.src hσ
      rw [eσ'] at hlk hsrc
      rcases lookups_xm hlk with e | e
      · have e := Rhs.defp.inj e
        subst e
        have e₂ := lstep_xm hsrc
        obtain ⟨eS, _⟩ := Val.lam.inj (Rhs.defv.inj e₂)
        subst eS
        -- the store is typed at the precise context
        have eΓ := store_ctx hσ eσ'
        subst eΓ
        exact no_evidence_at_sel1 hσ.wf ⟨LA, rfl⟩ hQ
      · cases e

/-! ## The separation -/

/-- **The candidate has no pDOT typing at `⊤`.** -/
theorem cyc_not_pdot : ¬ Nonempty (HasTy .nil cyc_prog .top) := by
  rintro ⟨d⟩
  obtain ⟨a, _, _, hreach⟩ := source_reach d
  obtain ⟨st, ρ, _, hok, hst⟩ := hreach call_run
  obtain ⟨c₁, hs, hok₁, hres⟩ := admin_progress hok
  have he : c₁.erase = call_cfg := (ASteps.erase hs).trans hst
  rcases hres with hf | ⟨s', c₂, ρ', hr⟩
  · -- final: its erasure would be a normal form
    have hn := hf.normForm
    rw [he] at hn
    cases hn
  · exact real_step_impossible hok₁ he hr

/-- **It has no pDOT typing at any type**: a typing at `T` gives one at `⊤` by `subtyp_top`. -/
theorem cyc_not_pdot_any (T : Ty []) : ¬ Nonempty (HasTy .nil cyc_prog T) :=
  fun ⟨d⟩ => cyc_not_pdot ⟨.ty_sub d .subtyp_top⟩

/-- **Strict inclusion of the closed typable programs.**  Every closed program with a pDOT typing
has that typing in the source judgment, at the empty claim environment; and the candidate is
typed by the source judgment and has no pDOT typing at any type. -/
theorem strict_inclusion :
    (∀ (t : Tm []) (T : Ty []), Nonempty (HasTy .nil t T) → Nonempty (STy .nil SCl.empty t T)) ∧
    ∃ t : Tm [], Nonempty (STy .nil SCl.empty t .top) ∧ ∀ T : Ty [], ¬ Nonempty (HasTy .nil t T) :=
  ⟨fun _ _ ⟨d⟩ => embedding d SCl.empty, cyc_prog, cyc_source_typed, cyc_not_pdot_any⟩

end SourceSeparation

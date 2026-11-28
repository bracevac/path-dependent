import CoPDotAnn.Annotation
import CoPDotBridge.Lift
import SealSource.Plain

/-!
# Every pDOT-typed program is covered (GDOT-8)

The accepted annotation theorem (`CoPDotAnn/Annotation.lean`) gives a typed annotation of every
derivation of the pinned pDOT typing.  It is an existence statement and does not say that the
annotation it builds is backed.  This module repeats its recursion with one more conclusion: the
annotation built is **plain** (`SealSource/Plain.lean`: no sealed claim, no suspended injection,
no sealed literal).  A plain annotation is backed by every seal table.

* `pannot`, `pannot_sub`, `pannot_def`, `pannot_defs`: the four statements, by recursion on the
  source derivations, every rule covered: 13, 14, 4 and 2 constructors.  The statements for
  definitions take the index evidence `R` and the coercion `c` from the caller, **with the
  hypotheses that they are plain**; nothing is claimed for arbitrary typed `R` and `c`.
  `ty_def_new` goes through the actual nested reconstruction: the recursive call is at the
  opened body, the stored body is `ADefs.reskelSelf`, and `plain_defs_reskel` carries the
  predicate through it.
* `coverage`: `HasTy Γ t T → ∀ J, ∃ a, TTy J Γ a T ∧ a.erase = t ∧ tmPlain a`.
* `coverage_backed`: the same with `∀ Ξ, a.Backed Ξ`.  **The annotation is chosen before the
  table.**
* `coverage_adm`: a closed pDOT-typed term has an admissible annotation with that erasure.
* `old_source_safety`, `old_source_lift`: so the safety theorem and the execution lifting of
  `CoPDotBridge/Lift.lean` hold of **every closed pDOT-typed program**.

These are coverage results.  They do not say that a program with an admissible annotation has a
pDOT typing, or that any particular one lacks it.

Status: `pannot` … `pannot_defs` follow the text of the accepted `annot` … `annot_defs`, extended
by the conjunct; the rest is new.
-/

namespace SealSource

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl Conf Reds NormForm
  PathSafe)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval (SealTab)
open CoPDotMach
open CoPDotBridge
open SealStore

/-- The plain annotation of a term typing, by the form of the term. -/
def PAnnot {s : Sig} (J : PRel s) (G : Ctx s) : Tm s → Ty s → Prop
  | .path p, T => ∃ P, PTy J G P T ∧ P.path = p ∧ evPlain P
  | .val v, T => ∃ v' V c, VTy J G v' V ∧ CTy J G c V T ∧ v'.erase = v ∧ valPlain v' ∧ coPlain c
  | .app p q, T => ∃ t', TTy J G t' T ∧ t'.erase = .app p q ∧ tmPlain t'
  | .lett t u, T => ∃ t', TTy J G t' T ∧ t'.erase = .lett t u ∧ tmPlain t'

namespace PAnnot

theorem path {s : Sig} {J : PRel s} {G : Ctx s} {T : Ty s} {p : Path s}
    (h : PAnnot J G (.path p) T) : ∃ P, PTy J G P T ∧ P.path = p ∧ evPlain P := h

theorem val {s : Sig} {J : PRel s} {G : Ctx s} {T : Ty s} {v : Val s}
    (h : PAnnot J G (.val v) T) :
    ∃ v' V c, VTy J G v' V ∧ CTy J G c V T ∧ v'.erase = v ∧ valPlain v' ∧ coPlain c := h

/-- Every form gives a plain annotated term. -/
theorem tm {s : Sig} {J : PRel s} {G : Ctx s} {t : Tm s} {T : Ty s} (h : PAnnot J G t T) :
    ∃ t', TTy J G t' T ∧ t'.erase = t ∧ tmPlain t' := by
  cases t with
  | path p =>
      obtain ⟨P, hP, hp, hpl⟩ := h.path
      exact ⟨.path p P, .path hP hp, rfl, hpl⟩
  | val v =>
      obtain ⟨v', V, c, hv, hc, he, hvp, hcp⟩ := h.val
      exact ⟨.val v' c, .val hv hc, by simp only [ATm.erase, he], hvp, hcp⟩
  | app p q => exact h
  | lett t u => exact h

/-- Subsumption by a plain coercion. -/
theorem sub {s : Sig} {J : PRel s} {G : Ctx s} {t : Tm s} {T U : Ty s} {c : Co s}
    (h : PAnnot J G t T) (hc : CTy J G c T U) (hcp : coPlain c) : PAnnot J G t U := by
  cases t with
  | path p =>
      obtain ⟨P, hP, hp, hpl⟩ := h.path
      exact ⟨.cast P c, .cast hP hc, hp, hpl, hcp⟩
  | val v =>
      obtain ⟨v', V, c₀, hv, hc₀, he, hvp, hc₀p⟩ := h.val
      exact ⟨v', V, .seq c₀ c, hv, .seq hc₀ hc, he, hvp, hc₀p, hcp⟩
  | app p q =>
      obtain ⟨t', ht, he, hp⟩ := h.tm
      exact ⟨.cast t' c, .cast ht hc, he, hp, hcp⟩
  | lett t u =>
      obtain ⟨t', ht, he, hp⟩ := h.tm
      exact ⟨.cast t' c, .cast ht hc, he, hp, hcp⟩

end PAnnot

mutual
/-- Plain annotation of a term derivation. -/
theorem pannot {s : Sig} {G : Ctx s} {t : Tm s} {T : Ty s} (d : HasTy G t T) (J : PRel s) :
    PAnnot J G t T := by
  match d with
  | .ty_var h =>
      subst h
      exact ⟨.var _, .var, rfl, trivial⟩
  | .ty_all_intro d₁ =>
      obtain ⟨t', ht, he, hp⟩ := (pannot d₁ J.lift).tm
      exact ⟨.lam _ t', _, .id, .lam ht, .id, by simp only [AVal.erase, he], hp, trivial⟩
  | .ty_all_elim d₁ d₂ =>
      obtain ⟨P, hP, hp, hPp⟩ := (pannot d₁ J).path
      obtain ⟨Q, hQ, hq, hQp⟩ := (pannot d₂ J).path
      exact ⟨.app _ P _ Q, .app hP hp hQ hq, rfl, hPp, hQp⟩
  | .ty_new_intro d₁ =>
      obtain ⟨ds', hds, he, hp⟩ :=
        pannot_defs d₁ J.lift (R := .var .here) (c := .id) .var rfl .id trivial trivial
      exact ⟨.new _ ds', _, .id, .new hds, .id, by simp only [AVal.erase, he], hp, trivial⟩
  | .ty_new_elim d₁ =>
      obtain ⟨P, hP, hp, hPp⟩ := (pannot d₁ J).path
      exact ⟨.sel P _, .sel hP, by simp only [PEv.path, hp], hPp⟩
  | .ty_rcd_intro d₁ =>
      obtain ⟨Q, hQ, hq, hQp⟩ := (pannot d₁ J).path
      exact ⟨.fldI _ _ Q, .fldI hQ hq, rfl, hQp⟩
  | .ty_let d₁ d₂ =>
      obtain ⟨t', ht, het, htp⟩ := (pannot d₁ J).tm
      obtain ⟨u', hu, heu, hup⟩ := (pannot d₂ J.lift).tm
      exact ⟨.lett t' u', .lett ht hu, by simp only [ATm.erase, het, heu], htp, hup⟩
  | .ty_sngl d₁ d₂ =>
      obtain ⟨P, hP, hp, hPp⟩ := (pannot d₁ J).path
      obtain ⟨Q, hQ, hq, hQp⟩ := (pannot d₂ J).path
      exact ⟨.sngl P Q, .sngl hP hQ hq, hp, hPp, hQp⟩
  | .ty_path_elim d₁ d₂ =>
      obtain ⟨P, hP, hp, hPp⟩ := (pannot d₁ J).path
      obtain ⟨Q, hQ, hq, hQp⟩ := (pannot d₂ J).path
      exact ⟨.selS P _ Q, .selS hP hQ hq, by simp only [PEv.path, hp], hPp, hQp⟩
  | .ty_rec_intro d₁ =>
      obtain ⟨P, hP, hp, hPp⟩ := (pannot d₁ J).path
      subst hp
      exact ⟨.fold _ P, .fold hP, rfl, hPp⟩
  | .ty_rec_elim d₁ =>
      obtain ⟨P, hP, hp, hPp⟩ := (pannot d₁ J).path
      subst hp
      exact ⟨.unfold P, .unfold hP, rfl, hPp⟩
  | .ty_and_intro d₁ d₂ =>
      obtain ⟨P, hP, hp, hPp⟩ := (pannot d₁ J).path
      obtain ⟨Q, hQ, hq, hQp⟩ := (pannot d₂ J).path
      exact ⟨.both P Q, .both hP hQ (hq.trans hp.symm), hp, hPp, hQp⟩
  | .ty_sub d₁ s₁ =>
      obtain ⟨c, hc, hcp⟩ := pannot_sub s₁ J
      exact (pannot d₁ J).sub hc hcp
/-- Plain annotation of a subtyping derivation. -/
theorem pannot_sub {s : Sig} {G : Ctx s} {S T : Ty s} (d : Sub G S T) (J : PRel s) :
    ∃ c, CTy J G c S T ∧ coPlain c := by
  match d with
  | .subtyp_top => exact ⟨.top, .top, trivial⟩
  | .subtyp_bot => exact ⟨.bot, .bot, trivial⟩
  | .subtyp_refl => exact ⟨.id, .id, trivial⟩
  | .subtyp_trans d₁ d₂ =>
      obtain ⟨c₁, h₁, p₁⟩ := pannot_sub d₁ J
      obtain ⟨c₂, h₂, p₂⟩ := pannot_sub d₂ J
      exact ⟨.seq c₁ c₂, .seq h₁ h₂, p₁, p₂⟩
  | .subtyp_and11 => exact ⟨.p1, .p1, trivial⟩
  | .subtyp_and12 => exact ⟨.p2, .p2, trivial⟩
  | .subtyp_and2 d₁ d₂ =>
      obtain ⟨c₁, h₁, p₁⟩ := pannot_sub d₁ J
      obtain ⟨c₂, h₂, p₂⟩ := pannot_sub d₂ J
      exact ⟨.pair c₁ c₂, .pair h₁ h₂, p₁, p₂⟩
  | .subtyp_fld d₁ =>
      obtain ⟨c₁, h₁, p₁⟩ := pannot_sub d₁ J
      exact ⟨.fld _ c₁, .fld h₁, p₁⟩
  | .subtyp_typ d₁ d₂ =>
      obtain ⟨c₁, h₁, p₁⟩ := pannot_sub d₁ J
      obtain ⟨c₂, h₂, p₂⟩ := pannot_sub d₂ J
      exact ⟨.typ _ c₁ c₂, .typ h₁ h₂, p₁, p₂⟩
  | .subtyp_sngl_pq dp dq r =>
      obtain ⟨P, hP, hp, hPp⟩ := (pannot dp J).path
      obtain ⟨Q, hQ, hq, hQp⟩ := (pannot dq J).path
      have h := CTy.rp (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨_, h, hPp, hQp⟩
  | .subtyp_sngl_qp dp dq r =>
      obtain ⟨P, hP, hp, hPp⟩ := (pannot dp J).path
      obtain ⟨Q, hQ, hq, hQp⟩ := (pannot dq J).path
      have h := CTy.rq (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨_, h, hPp, hQp⟩
  | .subtyp_sel2 d₁ =>
      obtain ⟨R, hR, hr, hRp⟩ := (pannot d₁ J).path
      subst hr
      exact ⟨.dn R _, .dn hR, hRp⟩
  | .subtyp_sel1 d₁ =>
      obtain ⟨R, hR, hr, hRp⟩ := (pannot d₁ J).path
      subst hr
      exact ⟨.up R _, .up hR, hRp⟩
  | .subtyp_all d₁ d₂ =>
      obtain ⟨c₁, h₁, p₁⟩ := pannot_sub d₁ J
      obtain ⟨c₂, h₂, p₂⟩ := pannot_sub d₂ J.lift
      exact ⟨.all c₁ c₂, .all h₁ h₂, p₁, p₂⟩
/-- Plain annotation of a definition, given **plain** evidence `R` for the index path and a
**plain** coercion from its type into the declaration being defined. -/
theorem pannot_def {s : Sig} {G : Ctx s} {r : Path s} {dd : Def s} {D : Dec s}
    (d : DefTy G r dd D) (J : PRel s) :
    ∀ {R : PEv s} {X : Ty s} {c : Co s}, PTy J G R X → R.path = r → CTy J G c X (.rcd D) →
      evPlain R → coPlain c →
      ∃ d', DTy J G r d' D ∧ d'.erase = dd ∧ defPlain d' := by
  match d with
  | .ty_def_typ =>
      intro R X c _ _ _ _ _
      exact ⟨.typ _ _, .typ, rfl, trivial⟩
  | .ty_def_all d₁ =>
      intro R X c _ _ _ _ _
      obtain ⟨v', V, c₀, hv, hc₀, he, hvp, hc₀p⟩ := (pannot d₁ J).val
      cases v' with
      | new T ds => simp [AVal.erase] at he
      | lam S t' =>
          simp [AVal.erase] at he
          obtain ⟨hS, ht⟩ := he
          subst hS
          cases hv with
          | lam hbody =>
              exact ⟨.lam _ S t' c₀, .lam (.lam hbody) hc₀, by simp only [ADef.erase, ht],
                hvp, hc₀p⟩
  | .ty_def_new (b := b) ht d₁ =>
      intro R X c hR hr hc hRp hcp
      have hP : PTy J G (.sel (.cast R c) b) (.mu _) := .sel (.cast hR hc)
      have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
      have hU := PTy.unfold hP
      rw [hpath] at hU
      -- the opened body, at plain evidence
      obtain ⟨D', hD, he, hDp⟩ :=
        pannot_defs d₁ J hU hpath .id (show evPlain (.unfold (.sel (.cast R c) b)) from ⟨hRp, hcp⟩)
          trivial
      -- the stored body is the nested reconstruction, which keeps the predicate
      exact ⟨_, (DTy.new_of_opened ht hR hr hc hD he).1, (DTy.new_of_opened ht hR hr hc hD he).2,
        plain_defs_reskel D' Rename.succ _ hDp, hRp, hcp⟩
  | .ty_def_path d₁ =>
      intro R X c _ _ _ _ _
      obtain ⟨Q, hQ, hq, hQp⟩ := (pannot d₁ J).path
      exact ⟨.path _ _ Q, .path hQ hq, rfl, hQp⟩
/-- Plain annotation of a definition list. -/
theorem pannot_defs {s : Sig} {G : Ctx s} {r : Path s} {ds : Defs s} {T : Ty s}
    (d : DefsTy G r ds T) (J : PRel s) :
    ∀ {R : PEv s} {X : Ty s} {c : Co s}, PTy J G R X → R.path = r → CTy J G c X T →
      evPlain R → coPlain c →
      ∃ ds', DsTy J G r ds' T ∧ ds'.erase = ds ∧ defsPlain ds' := by
  match d with
  | .ty_defs_one d₁ =>
      intro R X c hR hr hc hRp hcp
      obtain ⟨d', hd, he, hp⟩ := pannot_def d₁ J hR hr hc hRp hcp
      exact ⟨.cons .nil d', .one hd, by simp only [ADefs.erase, he], trivial, hp⟩
  | .ty_defs_cons d₁ d₂ hn =>
      intro R X c hR hr hc hRp hcp
      obtain ⟨ds', hds, hes, hsp⟩ := pannot_defs d₁ J hR hr (.seq hc .p1) hRp ⟨hcp, trivial⟩
      obtain ⟨d', hd, he, hp⟩ := pannot_def d₂ J hR hr (.seq hc .p2) hRp ⟨hcp, trivial⟩
      exact ⟨.cons ds' d', .cons hds hd (by rw [hes, he]; exact hn),
        by simp only [ADefs.erase, hes, he], hsp, hp⟩
end

/-! ## Coverage -/

/-- **Every pDOT typing has a plain annotation**: typed at the same type at every alias relation,
with exact erasure, and with no sealed claim, suspended injection or sealed literal. -/
theorem coverage {s : Sig} {G : Ctx s} {t : Tm s} {T : Ty s} (d : HasTy G t T) (J : PRel s) :
    ∃ a, TTy J G a T ∧ a.erase = t ∧ tmPlain a :=
  (pannot d J).tm

/-- **Every pDOT typing has an annotation backed by every seal table.**  The annotation is chosen
before the table. -/
theorem coverage_backed {s : Sig} {G : Ctx s} {t : Tm s} {T : Ty s} (d : HasTy G t T)
    (J : PRel s) : ∃ a, TTy J G a T ∧ a.erase = t ∧ ∀ Ξ : SealTab s, a.Backed Ξ := by
  obtain ⟨a, ha, he, hp⟩ := coverage d J
  exact ⟨a, ha, he, fun Ξ => plain_tm_backed a Ξ hp⟩

/-- Subtyping, definitions and whole literals, in the same form. -/
theorem coverage_sub {s : Sig} {G : Ctx s} {S T : Ty s} (d : Sub G S T) (J : PRel s) :
    ∃ c, CTy J G c S T ∧ ∀ Ξ : SealTab s, c.Backed Ξ := by
  obtain ⟨c, hc, hp⟩ := pannot_sub d J
  exact ⟨c, hc, fun Ξ => plain_co_backed c Ξ hp⟩

theorem coverage_new {s : Sig} {G : Ctx s} {T : Ty (s,x)} {ds : Defs (s,x)}
    (d : DefsTy (G.consSelf T) (.var .here) ds T) (J : PRel s) :
    ∃ ds', VTy J G (.new T ds') (.mu T) ∧ ds'.erase = ds ∧ ∀ Ξ : SealTab s, (AVal.new T ds').Backed Ξ := by
  obtain ⟨ds', hds, he, hp⟩ :=
    pannot_defs d J.lift (R := .var .here) (c := .id) .var rfl .id trivial trivial
  exact ⟨ds', .new hds, he, fun Ξ => plain_defs_backed ds' Ξ.lift hp⟩

/-- **A closed pDOT-typed term has an admissible annotation** with that erasure. -/
theorem coverage_adm {t : Tm []} {T : Ty []} (d : HasTy .nil t T) :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a T ∧ a.erase = t := by
  obtain ⟨a, ha, he, hb⟩ := coverage_backed d Eq
  exact ⟨a, ⟨ha, hb _⟩, he⟩

/-- **Safety of every closed pDOT-typed program**, by the bridge: every configuration the pinned
reduction reaches is a normal form or steps, and a path in focus has safe lookup. -/
theorem old_source_safety {t : Tm []} {T : Ty []} (d : HasTy .nil t T) {c : Conf}
    (hc : Reds ⟨[], .nil, t⟩ c) :
    (NormForm c.tm ∨ ∃ c', PDot.Source.Step c c') ∧
      (∀ p, c.tm = .path p → PathSafe c.store p) := by
  obtain ⟨a, ha, he⟩ := coverage_adm d
  subst he
  exact admissible_erasure_safety ha hc

/-- **Execution lifting for every closed pDOT-typed program**: one admissible annotation, fixed
before the executions, from which every source execution is lifted. -/
theorem old_source_lift {t : Tm []} {T : Ty []} (d : HasTy .nil t T) :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a T ∧ a.erase = t ∧
      ∀ {c : Conf}, Reds ⟨[], .nil, t⟩ c →
        ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
          MSteps (Cfg.init a) st ρ ∧ Ok st (T.rename ρ) ∧ st.erase = c := by
  obtain ⟨a, ha, he⟩ := coverage_adm d
  subst he
  exact ⟨a, ha, rfl, fun hc => reach_annotated ha hc⟩

end SealSource

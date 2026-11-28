import Coercions.CoPDot.Separation.PinnedPDot.Ann.Typing

/-!
# Typed nested introduction, and annotation of source derivations

**The typed nested rule** (required result 3), `DTy.new_of_opened`.  Given

* the source's tightness of the un-opened `μ(w. T)`,
* evidence `R` for the index path `r` and a coercion `c` from its type into `{b : μ(w. T)}`,
* an annotated body `D` typed at index `r.b` at the opened type `T⟨r.b⟩`, and
* `|D| = k⟨r.b⟩` for the pre-opening source body `k`,

the definition `{b = ν(w : T) (reskel k D) @ sel (cast R c) b}` is typed by `D-New` at
`{b : μ(w. T)}`, and erases to the source definition `{b = ν(w : T) k}`.  The witness is built; it
is not assumed.  The proof is the two reconstruction laws.

**Annotation** (required result 4).  By recursion on actual derivations of the pDOT source
(`Source.HasTy`, `DefTy`, `DefsTy`, `Sub`), every rule covered: 13, 4, 2 and 14 constructors.  No
source rule is omitted, so there is no restriction witness.

* `annot`: a term derivation, by the form of the term (`Annot`): a path gets path evidence with
  that path; a value gets an annotated value at its exact type and a coercion into the derived
  type, through any number of `ty_sub`; an application or a `let` gets an annotated term.
* `annot_sub`: a subtyping derivation gets a coercion.  The replacement rules use the source's
  `Repl.hole` and `Repl.hole_spec`.
* `annot_def`, `annot_defs`: definitions, given evidence `R` for the index path and a coercion `c`
  from its type into the type being defined.  `ty_defs_cons` passes `c ; π₁` and `c ; π₂`;
  `ty_def_new` uses `DTy.new_of_opened` with the recursive call at `unfold (sel (cast R c) b)` and
  `id`; `ty_new_intro` starts at `var z`, `id`.

Each conclusion is typing at the same type and exact erasure.  The statements hold at every alias
relation `J`, since no case uses conversion; `annotation_static` is the instance at equality.
The proofs are existence proofs: they do not define an elaboration function.
-/

namespace PinnedPDot.Ann

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl)
open CoPDotProbe (PRel Conv)

/-! ## The typed nested rule -/

/-- Typed nested introduction: from a typed annotation of the opened premise to `D-New`, with the
stored body built by re-skeletoning and the witness built from the enclosing evidence. -/
theorem DTy.new_of_opened {s : Sig} {J : PRel s} {Γ : Ctx s} {r : Path s} {b : Label}
    {T : Ty (s,x)} {k : Defs (s,x)} {D : ADefs s} {R : PEv s} {X : Ty s} {c : Co s}
    (ht : (Ty.mu T).tight = true)
    (hR : PTy J Γ R X) (hr : R.path = r) (hc : CTy J Γ c X (.rcd (.trm b (.mu T))))
    (hD : DsTy J Γ (r.sel b) D (T.substPath (r.sel b)))
    (he : D.erase = k.substPath (r.sel b)) :
    DTy J Γ r (.new b T (ADefs.reskelSelf k D) (.sel (.cast R c) b)) (.trm b (.mu T)) ∧
    (ADef.new b T (ADefs.reskelSelf k D) (.sel (.cast R c) b)).erase
      = .trm b (.defv (.new T k)) := by
  have hP : PTy J Γ (.sel (.cast R c) b) (.mu T) := .sel (.cast hR hc)
  have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
  have hl := ADefs.reskel_inst (k := k) (D := D) (.sel (.cast R c) b) (by rw [hpath]; exact he)
  refine ⟨.new ht hP hpath ?_, ?_⟩
  · rw [hl.2]
    exact hD
  · simp only [ADef.erase, hl.1]

/-! ## What a term derivation is annotated by -/

/-- The annotation of a term typing, by the form of the term. -/
def Annot {s : Sig} (J : PRel s) (G : Ctx s) : Tm s → Ty s → Prop
  | .path p, T => ∃ P, PTy J G P T ∧ P.path = p
  | .val v, T => ∃ v' V c, VTy J G v' V ∧ CTy J G c V T ∧ v'.erase = v
  | .app p q, T => ∃ t', TTy J G t' T ∧ t'.erase = .app p q
  | .lett t u, T => ∃ t', TTy J G t' T ∧ t'.erase = .lett t u

namespace Annot

theorem mkPath {s : Sig} {J : PRel s} {G : Ctx s} {P : PEv s} {T : Ty s} {p : Path s}
    (h : PTy J G P T) (hp : P.path = p) : Annot J G (.path p) T :=
  Exists.intro P (And.intro h hp)

theorem mkVal {s : Sig} {J : PRel s} {G : Ctx s} {v' : AVal s} {V T : Ty s} {c : Co s}
    {v : Val s} (hv : VTy J G v' V) (hc : CTy J G c V T) (he : v'.erase = v) :
    Annot J G (.val v) T :=
  Exists.intro v' (Exists.intro V (Exists.intro c (And.intro hv (And.intro hc he))))

theorem mkApp {s : Sig} {J : PRel s} {G : Ctx s} {t' : ATm s} {T : Ty s} {p q : Path s}
    (h : TTy J G t' T) (he : t'.erase = .app p q) : Annot J G (.app p q) T :=
  Exists.intro t' (And.intro h he)

theorem mkLett {s : Sig} {J : PRel s} {G : Ctx s} {t' : ATm s} {T : Ty s} {t : Tm s}
    {u : Tm (s,x)} (h : TTy J G t' T) (he : t'.erase = .lett t u) : Annot J G (.lett t u) T :=
  Exists.intro t' (And.intro h he)

theorem path {s : Sig} {J : PRel s} {G : Ctx s} {T : Ty s} {p : Path s}
    (h : Annot J G (.path p) T) : ∃ P, PTy J G P T ∧ P.path = p := h

theorem val {s : Sig} {J : PRel s} {G : Ctx s} {T : Ty s} {v : Val s}
    (h : Annot J G (.val v) T) : ∃ v' V c, VTy J G v' V ∧ CTy J G c V T ∧ v'.erase = v := h

/-- Every form gives an annotated term: a path by `T-Path`, a value by `T-Val`. -/
theorem tm {s : Sig} {J : PRel s} {G : Ctx s} {t : Tm s} {T : Ty s} (h : Annot J G t T) :
    ∃ t', TTy J G t' T ∧ t'.erase = t := by
  cases t with
  | path p =>
      obtain ⟨P, hP, hp⟩ := h.path
      exact ⟨.path p P, .path hP hp, rfl⟩
  | val v =>
      obtain ⟨v', V, c, hv, hc, he⟩ := h.val
      exact ⟨.val v' c, .val hv hc, by simp only [ATm.erase, he]⟩
  | app p q => exact h
  | lett t u => exact h

/-- Subsumption, by the form of the term: a path is cast, a value's coercion is extended, any
other term gets a term cast, which erasure removes. -/
theorem sub {s : Sig} {J : PRel s} {G : Ctx s} {t : Tm s} {T U : Ty s} {c : Co s}
    (h : Annot J G t T) (hc : CTy J G c T U) : Annot J G t U := by
  cases t with
  | path p =>
      obtain ⟨P, hP, hp⟩ := h.path
      exact mkPath (.cast hP hc) hp
  | val v =>
      obtain ⟨v', V, c₀, hv, hc₀, he⟩ := h.val
      exact mkVal hv (.seq hc₀ hc) he
  | app p q =>
      obtain ⟨t', ht, he⟩ := h.tm
      exact mkApp (.cast ht hc) he
  | lett t u =>
      obtain ⟨t', ht, he⟩ := h.tm
      exact mkLett (.cast ht hc) he

end Annot

/-! ## Annotation -/

mutual
/-- Annotation of a term derivation. -/
theorem annot {s : Sig} {G : Ctx s} {t : Tm s} {T : Ty s} (d : HasTy G t T) (J : PRel s) :
    Annot J G t T := by
  match d with
  | .ty_var h =>
      subst h
      exact Annot.mkPath .var rfl
  | .ty_all_intro d₁ =>
      obtain ⟨t', ht, he⟩ := (annot d₁ J.lift).tm
      exact Annot.mkVal (.lam ht) .id (by simp only [AVal.erase, he])
  | .ty_all_elim d₁ d₂ =>
      obtain ⟨P, hP, hp⟩ := (annot d₁ J).path
      obtain ⟨Q, hQ, hq⟩ := (annot d₂ J).path
      exact Annot.mkApp (.app hP hp hQ hq) rfl
  | .ty_new_intro d₁ =>
      obtain ⟨ds', hds, he⟩ := annot_defs d₁ J.lift (R := .var .here) (c := .id) .var rfl .id
      exact Annot.mkVal (.new hds) .id (by simp only [AVal.erase, he])
  | .ty_new_elim d₁ =>
      obtain ⟨P, hP, hp⟩ := (annot d₁ J).path
      exact Annot.mkPath (.sel hP) (by simp only [PEv.path, hp])
  | .ty_rcd_intro d₁ =>
      obtain ⟨Q, hQ, hq⟩ := (annot d₁ J).path
      exact Annot.mkPath (.fldI hQ hq) rfl
  | .ty_let d₁ d₂ =>
      obtain ⟨t', ht, het⟩ := (annot d₁ J).tm
      obtain ⟨u', hu, heu⟩ := (annot d₂ J.lift).tm
      exact Annot.mkLett (.lett ht hu) (by simp only [ATm.erase, het, heu])
  | .ty_sngl d₁ d₂ =>
      obtain ⟨P, hP, hp⟩ := (annot d₁ J).path
      obtain ⟨Q, hQ, hq⟩ := (annot d₂ J).path
      exact Annot.mkPath (.sngl hP hQ hq) hp
  | .ty_path_elim d₁ d₂ =>
      obtain ⟨P, hP, hp⟩ := (annot d₁ J).path
      obtain ⟨Q, hQ, hq⟩ := (annot d₂ J).path
      exact Annot.mkPath (.selS hP hQ hq) (by simp only [PEv.path, hp])
  | .ty_rec_intro d₁ =>
      obtain ⟨P, hP, hp⟩ := (annot d₁ J).path
      subst hp
      exact Annot.mkPath (.fold hP) rfl
  | .ty_rec_elim d₁ =>
      obtain ⟨P, hP, hp⟩ := (annot d₁ J).path
      subst hp
      exact Annot.mkPath (.unfold hP) rfl
  | .ty_and_intro d₁ d₂ =>
      obtain ⟨P, hP, hp⟩ := (annot d₁ J).path
      obtain ⟨Q, hQ, hq⟩ := (annot d₂ J).path
      exact Annot.mkPath (.both hP hQ (hq.trans hp.symm)) hp
  | .ty_sub d₁ s₁ =>
      obtain ⟨c, hc⟩ := annot_sub s₁ J
      exact (annot d₁ J).sub hc
/-- Annotation of a subtyping derivation. -/
theorem annot_sub {s : Sig} {G : Ctx s} {S T : Ty s} (d : Sub G S T) (J : PRel s) :
    ∃ c, CTy J G c S T := by
  match d with
  | .subtyp_top => exact ⟨.top, .top⟩
  | .subtyp_bot => exact ⟨.bot, .bot⟩
  | .subtyp_refl => exact ⟨.id, .id⟩
  | .subtyp_trans d₁ d₂ =>
      obtain ⟨c₁, h₁⟩ := annot_sub d₁ J
      obtain ⟨c₂, h₂⟩ := annot_sub d₂ J
      exact ⟨.seq c₁ c₂, .seq h₁ h₂⟩
  | .subtyp_and11 => exact ⟨.p1, .p1⟩
  | .subtyp_and12 => exact ⟨.p2, .p2⟩
  | .subtyp_and2 d₁ d₂ =>
      obtain ⟨c₁, h₁⟩ := annot_sub d₁ J
      obtain ⟨c₂, h₂⟩ := annot_sub d₂ J
      exact ⟨.pair c₁ c₂, .pair h₁ h₂⟩
  | .subtyp_fld d₁ =>
      obtain ⟨c₁, h₁⟩ := annot_sub d₁ J
      exact ⟨.fld _ c₁, .fld h₁⟩
  | .subtyp_typ d₁ d₂ =>
      obtain ⟨c₁, h₁⟩ := annot_sub d₁ J
      obtain ⟨c₂, h₂⟩ := annot_sub d₂ J
      exact ⟨.typ _ c₁ c₂, .typ h₁ h₂⟩
  | .subtyp_sngl_pq dp dq r =>
      obtain ⟨P, hP, hp⟩ := (annot dp J).path
      obtain ⟨Q, hQ, hq⟩ := (annot dq J).path
      have h := CTy.rp (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨_, h⟩
  | .subtyp_sngl_qp dp dq r =>
      obtain ⟨P, hP, hp⟩ := (annot dp J).path
      obtain ⟨Q, hQ, hq⟩ := (annot dq J).path
      have h := CTy.rq (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨_, h⟩
  | .subtyp_sel2 d₁ =>
      obtain ⟨R, hR, hr⟩ := (annot d₁ J).path
      subst hr
      exact ⟨.dn R _, .dn hR⟩
  | .subtyp_sel1 d₁ =>
      obtain ⟨R, hR, hr⟩ := (annot d₁ J).path
      subst hr
      exact ⟨.up R _, .up hR⟩
  | .subtyp_all d₁ d₂ =>
      obtain ⟨c₁, h₁⟩ := annot_sub d₁ J
      obtain ⟨c₂, h₂⟩ := annot_sub d₂ J.lift
      exact ⟨.all c₁ c₂, .all h₁ h₂⟩
/-- Annotation of a definition, given evidence `R` for the index path and a coercion from its type
into the declaration being defined. -/
theorem annot_def {s : Sig} {G : Ctx s} {r : Path s} {dd : Def s} {D : Dec s}
    (d : DefTy G r dd D) (J : PRel s) :
    ∀ {R : PEv s} {X : Ty s} {c : Co s}, PTy J G R X → R.path = r → CTy J G c X (.rcd D) →
      ∃ d', DTy J G r d' D ∧ d'.erase = dd := by
  match d with
  | .ty_def_typ =>
      intro R X c _ _ _
      exact ⟨.typ _ _, .typ, rfl⟩
  | .ty_def_all d₁ =>
      intro R X c _ _ _
      obtain ⟨v', V, c₀, hv, hc₀, he⟩ := (annot d₁ J).val
      cases v' with
      | new T ds => simp [AVal.erase] at he
      | lam S t' =>
          simp [AVal.erase] at he
          obtain ⟨hS, ht⟩ := he
          subst hS
          cases hv with
          | lam hbody =>
              exact ⟨.lam _ S t' c₀, .lam (.lam hbody) hc₀, by simp only [ADef.erase, ht]⟩
  | .ty_def_new (b := b) ht d₁ =>
      intro R X c hR hr hc
      have hP : PTy J G (.sel (.cast R c) b) (.mu _) := .sel (.cast hR hc)
      have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
      have hU := PTy.unfold hP
      rw [hpath] at hU
      obtain ⟨D', hD, he⟩ := annot_defs d₁ J hU hpath .id
      exact ⟨_, (DTy.new_of_opened ht hR hr hc hD he).1, (DTy.new_of_opened ht hR hr hc hD he).2⟩
  | .ty_def_path d₁ =>
      intro R X c _ _ _
      obtain ⟨Q, hQ, hq⟩ := (annot d₁ J).path
      exact ⟨.path _ _ Q, .path hQ hq, rfl⟩
/-- Annotation of a definition list: `R` and `c` are threaded through the intersection. -/
theorem annot_defs {s : Sig} {G : Ctx s} {r : Path s} {ds : Defs s} {T : Ty s}
    (d : DefsTy G r ds T) (J : PRel s) :
    ∀ {R : PEv s} {X : Ty s} {c : Co s}, PTy J G R X → R.path = r → CTy J G c X T →
      ∃ ds', DsTy J G r ds' T ∧ ds'.erase = ds := by
  match d with
  | .ty_defs_one d₁ =>
      intro R X c hR hr hc
      obtain ⟨d', hd, he⟩ := annot_def d₁ J hR hr hc
      exact ⟨.cons .nil d', .one hd, by simp only [ADefs.erase, he]⟩
  | .ty_defs_cons d₁ d₂ hn =>
      intro R X c hR hr hc
      obtain ⟨ds', hds, hes⟩ := annot_defs d₁ J hR hr (.seq hc .p1)
      obtain ⟨d', hd, he⟩ := annot_def d₂ J hR hr (.seq hc .p2)
      exact ⟨.cons ds' d', .cons hds hd (by rw [hes, he]; exact hn),
        by simp only [ADefs.erase, hes, he]⟩
end

/-! ## The statements, in the forms of `design.md` section 6 -/

/-- Every source typing has an annotated term at the same type, with exact erasure, at every
alias relation. -/
theorem annotation {s : Sig} {G : Ctx s} {t : Tm s} {T : Ty s} (d : HasTy G t T) (J : PRel s) :
    ∃ t', TTy J G t' T ∧ t'.erase = t :=
  (annot d J).tm

/-- The static calculus is the judgment at equality. -/
theorem annotation_static {s : Sig} {G : Ctx s} {t : Tm s} {T : Ty s} (d : HasTy G t T) :
    ∃ t', TTy (Eq : PRel s) G t' T ∧ t'.erase = t :=
  annotation d Eq

theorem annotation_path {s : Sig} {G : Ctx s} {p : Path s} {T : Ty s}
    (d : HasTy G (.path p) T) (J : PRel s) : ∃ P, PTy J G P T ∧ P.path = p :=
  (annot d J).path

/-- A value typing, through any number of `ty_sub`: the exact type of the annotated value and a
coercion from it into the derived type. -/
theorem annotation_val {s : Sig} {G : Ctx s} {v : Val s} {T : Ty s}
    (d : HasTy G (.val v) T) (J : PRel s) :
    ∃ v' V c, VTy J G v' V ∧ CTy J G c V T ∧ v'.erase = v :=
  (annot d J).val

theorem annotation_sub {s : Sig} {G : Ctx s} {S T : Ty s} (d : Sub G S T) (J : PRel s) :
    ∃ c, CTy J G c S T :=
  annot_sub d J

theorem annotation_defs {s : Sig} {G : Ctx s} {r : Path s} {ds : Defs s} {T : Ty s}
    (d : DefsTy G r ds T) (J : PRel s) {R : PEv s} {X : Ty s} {c : Co s}
    (hR : PTy J G R X) (hr : R.path = r) (hc : CTy J G c X T) :
    ∃ ds', DsTy J G r ds' T ∧ ds'.erase = ds :=
  annot_defs d J hR hr hc

/-- A whole literal: the annotated literal is typed exactly at `μ(z. T)`. -/
theorem annotation_new {s : Sig} {G : Ctx s} {T : Ty (s,x)} {ds : Defs (s,x)}
    (d : DefsTy (G.consSelf T) (.var .here) ds T) (J : PRel s) :
    ∃ ds', VTy J G (.new T ds') (.mu T) ∧ ds'.erase = ds := by
  obtain ⟨ds', hds, he⟩ := annot_defs d J.lift (R := .var .here) (c := .id) .var rfl .id
  exact ⟨ds', .new hds, he⟩

end PinnedPDot.Ann

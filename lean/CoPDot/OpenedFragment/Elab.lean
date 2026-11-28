import OpenedFragment.Source

/-!
# Elaboration of the fragment, with no sealed literal term (GDOT-36, new)

For a derivation with no tree introduction (`OpenedFragment/Source.lean`) the elaboration gives
**one annotation** that is typed at the same type, erases exactly, **has no sealed literal
term**, and is backed by every table that matches the claim environment.  The annotation is
chosen before the table.  The four properties are conjuncts of one existential.

The accepted theorems `selab`, `selab_def`, `selab_defs` state existence, and their witnesses
are not exposed; they do not say that the witness has no sealed literal.  So the three
statements are proved again, by the same recursion and with the same constructions.  What is
reused from the accepted files, and why it may be:

* `selab_sub`, for a subtyping premise, and `selab` at a premise that types a **path**: their
  results are a coercion and path evidence.  Neither contains a term, so the property is about
  nothing in them.  They are obtained once and put into the one annotation.
* `pannot_defs`, for the pDOT premise of `ty_def_new`: it states that its annotation is plain,
  and a plain annotation has no sealed literal (`plain_defs_noS`).

New here:

* `noS_tm_esubst` and its three companions: the property is kept by a substitution.
* `plain_tm_noS` and its three companions: a plain annotation has no sealed literal term.
* `NAnnot`: **the contract of a term derivation in the fragment**, a refinement of the accepted
  `BAnnot`.  A value has only the ordinary form, with the annotated value itself and
  `valNoS v'`; a call and a `let` have a term with `tmNoS t'`; a path has evidence, as before.
  `NAnnot.toB`: it gives the accepted contract, with the same witnesses.
* `NAnnot.path`, `NAnnot.val`, `NAnnot.lam`, `NAnnot.tm`, `NAnnot.init`, `NAnnot.sub`: the
  conversions, each for the same annotation.  **An initializer needs no wrapper**: a term with
  no sealed literal gives its `let` no entry (`noS_bound`), so `init` is `tm`.  **Subsumption**
  casts path evidence, composes the coercion of a value, and casts a call or a `let`; none adds
  a sealed literal.
* `fselab`, `fselab_def`, `fselab_defs`: **the strengthened statements.**  `fselab_def` and
  `fselab_defs` keep the parameters of the accepted statements: an arbitrary alias relation `J`,
  typed plain index evidence `R` with its path equation, and a typed plain coercion.
  The cases, as `GDOT-36.md` lists them:
  * ordinary `let`: the initializer by `NAnnot.init`, the continuation under the lifted table;
  * subsumption: `NAnnot.sub` with the coercion of the accepted `selab_sub`;
  * a nested literal by the opened pDOT rule `ty_def_new`: the accepted construction, the
    re-skeleton of the plain annotation, which is plain (`plain_defs_reskel`), so it has no
    sealed literal;
  * a nested literal under a fresh self, `ty_def_new_fresh`: the recursion under the self, and
    the stored body by `openRoot`, a substitution (`noS_defs_esubst`);
  * a claim: the evidence `sld`.  It is evidence, so it is allowed.
  The two tree rules are excluded by the hypothesis.
* `fragment_elab`: the statement for a term, with the four properties.
-/

namespace OpenedFragment

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval (SealTab MemSeal)
open CoPDotStore (ESub.openRoot)
open SealPaths (consTab)
open SealStore
open SealSource
open OpenedPilot

/-! ## The property under a substitution, and for plain annotations -/

mutual
/-- **A substitution keeps the absence of sealed literal terms.** -/
theorem noS_tm_esubst : ∀ {s₁ s₂ : Sig} (t : ATm s₁) (θ : ESub s₁ s₂),
    tmNoS t → tmNoS (t.esubst θ)
  | _, _, .path _ _, _, _ => trivial
  | _, _, .val v _, θ, h => noS_val_esubst v θ h
  | _, _, .app _ _ _ _, _, _ => trivial
  | _, _, .lett t u, θ, h => ⟨noS_tm_esubst t θ h.1, noS_tm_esubst u θ.lift h.2⟩
  | _, _, .cast t _, θ, h => noS_tm_esubst t θ h
  | _, _, .valS _ _ _ _, _, h => h.elim
theorem noS_val_esubst : ∀ {s₁ s₂ : Sig} (v : AVal s₁) (θ : ESub s₁ s₂),
    valNoS v → valNoS (v.esubst θ)
  | _, _, .new _ ds, θ, h => noS_defs_esubst ds θ.lift h
  | _, _, .lam _ t, θ, h => noS_tm_esubst t θ.lift h
theorem noS_def_esubst : ∀ {s₁ s₂ : Sig} (d : ADef s₁) (θ : ESub s₁ s₂),
    defNoS d → defNoS (d.esubst θ)
  | _, _, .typ _ _, _, _ => trivial
  | _, _, .path _ _ _, _, _ => trivial
  | _, _, .lam _ _ t _, θ, h => noS_tm_esubst t θ.lift h
  | _, _, .new _ _ ds _, θ, h => noS_defs_esubst ds θ.lift h
theorem noS_defs_esubst : ∀ {s₁ s₂ : Sig} (ds : ADefs s₁) (θ : ESub s₁ s₂),
    defsNoS ds → defsNoS (ds.esubst θ)
  | _, _, .nil, _, _ => trivial
  | _, _, .cons ds d, θ, h => ⟨noS_defs_esubst ds θ h.1, noS_def_esubst d θ h.2⟩
end

mutual
/-- **A plain annotation has no sealed literal term.** -/
theorem plain_tm_noS : ∀ {s : Sig} (t : ATm s), tmPlain t → tmNoS t
  | _, .path _ _, _ => trivial
  | _, .val v _, h => plain_val_noS v h.1
  | _, .app _ _ _ _, _ => trivial
  | _, .lett t u, h => ⟨plain_tm_noS t h.1, plain_tm_noS u h.2⟩
  | _, .cast t _, h => plain_tm_noS t h.1
  | _, .valS _ _ _ _, h => h.elim
theorem plain_val_noS : ∀ {s : Sig} (v : AVal s), valPlain v → valNoS v
  | _, .new _ ds, h => plain_defs_noS ds h
  | _, .lam _ t, h => plain_tm_noS t h
theorem plain_def_noS : ∀ {s : Sig} (d : ADef s), defPlain d → defNoS d
  | _, .typ _ _, _ => trivial
  | _, .path _ _ _, _ => trivial
  | _, .lam _ _ t _, h => plain_tm_noS t h.1
  | _, .new _ _ ds _, h => plain_defs_noS ds h.1
theorem plain_defs_noS : ∀ {s : Sig} (ds : ADefs s), defsPlain ds → defsNoS ds
  | _, .nil, _ => trivial
  | _, .cons ds d, h => ⟨plain_defs_noS ds h.1, plain_def_noS d h.2⟩
end

/-! ## The contract of a term derivation in the fragment -/

/-- **The annotation of a term typing in the fragment**, by the form of the term.  A value has
the ordinary form only, with the annotated value itself; every term-level witness has no sealed
literal term. -/
def NAnnot {s : Sig} (J : PRel s) (G : Ctx s) (Δ : SCl s) : Tm s → Ty s → Prop
  | .path p, T => ∃ P, PTy J G P T ∧ P.path = p ∧ ∀ Ξ, Matches Δ Ξ → P.Backed Ξ
  | .val v, T =>
      ∃ v' V c, VTy J G v' V ∧ CTy J G c V T ∧ v'.erase = v ∧ valNoS v' ∧
        ∀ Ξ, Matches Δ Ξ → v'.Backed Ξ ∧ c.Backed Ξ
  | .app p q, T =>
      ∃ t', TTy J G t' T ∧ t'.erase = .app p q ∧ tmNoS t' ∧ ∀ Ξ, Matches Δ Ξ → t'.Backed Ξ
  | .lett t u, T =>
      ∃ t', TTy J G t' T ∧ t'.erase = .lett t u ∧ tmNoS t' ∧ ∀ Ξ, Matches Δ Ξ → t'.Backed Ξ

namespace NAnnot

theorem path {s : Sig} {J : PRel s} {G : Ctx s} {Δ : SCl s} {T : Ty s} {p : Path s}
    (h : NAnnot J G Δ (.path p) T) :
    ∃ P, PTy J G P T ∧ P.path = p ∧ ∀ Ξ, Matches Δ Ξ → P.Backed Ξ := h

theorem val {s : Sig} {J : PRel s} {G : Ctx s} {Δ : SCl s} {T : Ty s} {v : Val s}
    (h : NAnnot J G Δ (.val v) T) :
    ∃ v' V c, VTy J G v' V ∧ CTy J G c V T ∧ v'.erase = v ∧ valNoS v' ∧
      ∀ Ξ, Matches Δ Ξ → v'.Backed Ξ ∧ c.Backed Ξ := h

/-- **It gives the accepted contract, with the same witnesses**: at a value, the ordinary
form. -/
theorem toB {s : Sig} {J : PRel s} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s}
    (h : NAnnot J G Δ t T) : BAnnot J G Δ t T := by
  cases t with
  | path p => exact h.path
  | val v =>
      obtain ⟨v', V, c, hv, hc, he, _, hb⟩ := h.val
      exact Or.inl ⟨v', V, c, hv, hc, he, hb⟩
  | app p q =>
      obtain ⟨t', ht, he, _, hb⟩ := h
      exact ⟨t', ht, he, hb⟩
  | lett t u =>
      obtain ⟨t', ht, he, _, hb⟩ := h
      exact ⟨t', ht, he, hb⟩

/-- **The annotated function** of a source function: its typed body, with no sealed literal
term. -/
theorem lam {s : Sig} {J : PRel s} {G : Ctx s} {Δ : SCl s} {T S : Ty s} {t : Tm (s,x)}
    (h : NAnnot J G Δ (.val (.lam S t)) T) :
    ∃ t' V c, VTy J G (.lam S t') V ∧ CTy J G c V T ∧ t'.erase = t ∧ tmNoS t' ∧
      ∀ Ξ, Matches Δ Ξ → (AVal.lam S t').Backed Ξ ∧ c.Backed Ξ := by
  obtain ⟨v', V, c, hv, hc, he, hn, hb⟩ := h.val
  cases v' with
  | new T₁ ds => simp [AVal.erase] at he
  | lam S' t' =>
      simp [AVal.erase] at he
      obtain ⟨hS, ht⟩ := he
      subst hS
      exact ⟨t', V, c, hv, hc, ht, hn, hb⟩

/-- **The annotated term**, in every form: typed, with exact erasure, with no sealed literal
term, backed by every matching table. -/
theorem tm {s : Sig} {J : PRel s} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s}
    (h : NAnnot J G Δ t T) :
    ∃ t', TTy J G t' T ∧ t'.erase = t ∧ tmNoS t' ∧ ∀ Ξ, Matches Δ Ξ → t'.Backed Ξ := by
  cases t with
  | path p =>
      obtain ⟨P, hP, hp, hb⟩ := h.path
      exact ⟨.path p P, .path hP hp, rfl, trivial, hb⟩
  | val v =>
      obtain ⟨v', V, c, hv, hc, he, hn, hb⟩ := h.val
      exact ⟨.val v' c, .val hv hc, by simp only [ATm.erase, he], hn, hb⟩
  | app p q => exact h
  | lett t u => exact h

/-- **The annotation of an initializer**: the annotated term itself.  It has no sealed literal
term, so it gives the variable of its `let` no entry; no wrapper is added. -/
theorem init {s : Sig} {J : PRel s} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s}
    (h : NAnnot J G Δ t T) :
    ∃ t', TTy J G t' T ∧ t'.erase = t ∧ tmNoS t' ∧ (bound t' = fun _ _ => none) ∧
      ∀ Ξ, Matches Δ Ξ → t'.Backed Ξ := by
  obtain ⟨t', ht, he, hn, hb⟩ := h.tm
  exact ⟨t', ht, he, hn, noS_bound t' hn, hb⟩

/-- **Subsumption** by a coercion backed by every matching table. -/
theorem sub {s : Sig} {J : PRel s} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T U : Ty s} {c : Co s}
    (h : NAnnot J G Δ t T) (hc : CTy J G c T U) (hcb : ∀ Ξ, Matches Δ Ξ → c.Backed Ξ) :
    NAnnot J G Δ t U := by
  cases t with
  | path p =>
      obtain ⟨P, hP, hp, hb⟩ := h.path
      exact ⟨.cast P c, .cast hP hc, hp, fun Ξ hΞ => ⟨hb Ξ hΞ, hcb Ξ hΞ⟩⟩
  | val v =>
      obtain ⟨v', V, c₀, hv, hc₀, he, hn, hb⟩ := h.val
      exact ⟨v', V, .seq c₀ c, hv, .seq hc₀ hc, he, hn,
        fun Ξ hΞ => ⟨(hb Ξ hΞ).1, (hb Ξ hΞ).2, hcb Ξ hΞ⟩⟩
  | app p q =>
      obtain ⟨t', ht, he, hn, hb⟩ := h.tm
      exact ⟨.cast t' c, .cast ht hc, he, hn, fun Ξ hΞ => ⟨hb Ξ hΞ, hcb Ξ hΞ⟩⟩
  | lett t u =>
      obtain ⟨t', ht, he, hn, hb⟩ := h.tm
      exact ⟨.cast t' c, .cast ht hc, he, hn, fun Ξ hΞ => ⟨hb Ξ hΞ, hcb Ξ hΞ⟩⟩

end NAnnot

/-! ## The strengthened statements -/

mutual
/-- **Elaboration of a term derivation with no tree introduction.** -/
theorem fselab {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} (d : STy G Δ t T)
    (hd : tyTF d) (J : PRel s) : NAnnot J G Δ t T := by
  match d, hd with
  | .ty_var h, _ =>
      subst h
      exact ⟨.var _, .var, rfl, fun _ _ => trivial⟩
  | .ty_all_intro d₁, hd =>
      obtain ⟨t', ht, he, hn, hb⟩ := (fselab d₁ hd J.lift).tm
      exact ⟨.lam _ t', _, .id, .lam ht, .id, by simp only [AVal.erase, he], hn,
        fun Ξ hΞ => ⟨hb _ hΞ.lift, trivial⟩⟩
  | .ty_all_elim d₁ d₂, _ =>
      -- path evidence, from the accepted theorem: it contains no term
      obtain ⟨P, hP, hp, hPb⟩ := (selab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (selab d₂ J).path
      exact ⟨.app _ P _ Q, .app hP hp hQ hq, rfl, trivial, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_new_intro d₁, hd =>
      obtain ⟨ds', hds, he, hn, hb⟩ :=
        fselab_defs d₁ hd J.lift (R := .var .here) (c := .id) .var rfl .id trivial trivial
      exact ⟨.new _ ds', _, .id, .new hds, .id, by simp only [AVal.erase, he], hn,
        fun Ξ hΞ => ⟨hb _ hΞ.lift, trivial⟩⟩
  | .ty_new_elim d₁, _ => exact (selab (.ty_new_elim d₁) J).path
  | .ty_rcd_intro d₁, _ => exact (selab (.ty_rcd_intro d₁) J).path
  | .ty_let d₁ d₂, hd =>
      -- the initializer has no sealed literal term: no entry for the variable, no wrapper
      obtain ⟨t', ht, het, hnt, hbd, htb⟩ := (fselab d₁ hd.1 J).init
      obtain ⟨u', hu, heu, hnu, hub⟩ := (fselab d₂ hd.2 J.lift).tm
      refine ⟨.lett t' u', .lett ht hu, by simp only [ATm.erase, het, heu], ⟨hnt, hnu⟩, ?_⟩
      intro Ξ hΞ
      refine ⟨htb Ξ hΞ, ?_⟩
      rw [hbd, consTab_empty]
      exact hub _ hΞ.lift
  | .ty_sngl d₁ d₂, _ => exact (selab (.ty_sngl d₁ d₂) J).path
  | .ty_path_elim d₁ d₂, _ => exact (selab (.ty_path_elim d₁ d₂) J).path
  | .ty_rec_intro d₁, _ => exact (selab (.ty_rec_intro d₁) J).path
  | .ty_rec_elim d₁, _ => exact (selab (.ty_rec_elim d₁) J).path
  | .ty_and_intro d₁ d₂, _ => exact (selab (.ty_and_intro d₁ d₂) J).path
  | .ty_sub d₁ s₁, hd =>
      -- the coercion, from the accepted theorem: it contains no term
      obtain ⟨c, hc, hcb⟩ := selab_sub s₁ J
      exact (fselab d₁ hd.1 J).sub hc hcb
  | .ty_claim (l := l) (A := A) (L := L) (U := U) h, _ =>
      -- a claim of the environment, as evidence
      exact ⟨.sld l A L U, .sld, rfl, fun Ξ hΞ => hΞ _ _ _ _ h⟩
  | .ty_let_tree _ _ _ _, hd => exact hd.elim
  | .ty_new_pub _ _ _ _, hd => exact hd.elim
/-- **Elaboration of a definition** whose derivation has no tree introduction, given typed plain
evidence `R` for the index path and a typed plain coercion into the declaration. -/
theorem fselab_def {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {dd : Def s} {D : Dec s}
    (d : SDef G Δ r dd D) (hd : defTF d) (J : PRel s) :
    ∀ {R : PEv s} {X : Ty s} {c : Co s}, PTy J G R X → R.path = r → CTy J G c X (.rcd D) →
      evPlain R → coPlain c →
      ∃ d', DTy J G r d' D ∧ d'.erase = dd ∧ defNoS d' ∧ ∀ Ξ, Matches Δ Ξ → d'.Backed Ξ := by
  match d, hd with
  | .ty_def_typ, _ =>
      intro R X c _ _ _ _ _
      exact ⟨.typ _ _, .typ, rfl, trivial, fun _ _ => trivial⟩
  | .ty_def_all d₁, hd =>
      intro R X c _ _ _ _ _
      obtain ⟨t', V, c₀, hv, hc₀, ht, hn, hb⟩ := (fselab d₁ hd J).lam
      cases hv with
      | lam hbody =>
          exact ⟨.lam _ _ t' c₀, .lam (.lam hbody) hc₀, by simp only [ADef.erase, ht], hn,
            fun Ξ hΞ => hb Ξ hΞ⟩
  | .ty_def_new (b := b) ht d₁, _ =>
      -- the pDOT premise: the accepted construction, the re-skeleton of its plain annotation
      intro R X c hR hr hc hRp hcp
      have hP : PTy J G (.sel (.cast R c) b) (.mu _) := .sel (.cast hR hc)
      have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
      have hU := PTy.unfold hP
      rw [hpath] at hU
      obtain ⟨D', hD, he, hDp⟩ :=
        pannot_defs d₁ J hU hpath .id (show evPlain (.unfold (.sel (.cast R c) b)) from ⟨hRp, hcp⟩)
          trivial
      exact ⟨_, (DTy.new_of_opened ht hR hr hc hD he).1, (DTy.new_of_opened ht hR hr hc hD he).2,
        plain_defs_noS _ (plain_defs_reskel D' Rename.succ _ hDp),
        fun Ξ _ => plain_def_backed _ Ξ ⟨plain_defs_reskel D' Rename.succ _ hDp, hRp, hcp⟩⟩
  | .ty_def_path d₁, _ =>
      intro R X c _ _ _ _ _
      obtain ⟨Q, hQ, hq, hb⟩ := (selab d₁ J).path
      exact ⟨.path _ _ Q, .path hQ hq, rfl, trivial, hb⟩
  | .ty_def_new_fresh (b := b) (T := T) ht d₁, hd =>
      -- the body under its fresh self, by the recursion; the stored body by `openRoot`
      intro R X c hR hr hc hRp hcp
      have hP : PTy J G (.sel (.cast R c) b) (.mu T) := .sel (.cast hR hc)
      have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
      obtain ⟨ds', hds, he, hn, hb⟩ :=
        fselab_defs d₁ hd (fun _ _ => False) (R := .var .here) (c := .id) .var rfl .id trivial
          trivial
      refine ⟨.new b T (ds'.esubst ESub.openRoot) (.sel (.cast R c) b),
        new_fresh ht hP hpath hds, by simp only [ADef.erase, stored_body_erase, he],
        noS_defs_esubst ds' ESub.openRoot hn, ?_⟩
      intro Ξ hΞ
      exact ⟨stored_body_backed (hb _ hΞ.lift), plain_ev_backed _ Ξ ⟨hRp, hcp⟩⟩
/-- **Elaboration of a definition list** whose derivation has no tree introduction. -/
theorem fselab_defs {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s}
    (d : SDefs G Δ r ds T) (hd : defsTF d) (J : PRel s) :
    ∀ {R : PEv s} {X : Ty s} {c : Co s}, PTy J G R X → R.path = r → CTy J G c X T →
      evPlain R → coPlain c →
      ∃ ds', DsTy J G r ds' T ∧ ds'.erase = ds ∧ defsNoS ds' ∧
        ∀ Ξ, Matches Δ Ξ → ds'.Backed Ξ := by
  match d, hd with
  | .ty_defs_one d₁, hd =>
      intro R X c hR hr hc hRp hcp
      obtain ⟨d', hd', he, hn, hb⟩ := fselab_def d₁ hd J hR hr hc hRp hcp
      exact ⟨.cons .nil d', .one hd', by simp only [ADefs.erase, he], ⟨trivial, hn⟩,
        fun Ξ hΞ => ⟨trivial, hb Ξ hΞ⟩⟩
  | .ty_defs_cons d₁ d₂ hne, hd =>
      intro R X c hR hr hc hRp hcp
      obtain ⟨ds', hds, hes, hns, hsb⟩ :=
        fselab_defs d₁ hd.1 J hR hr (.seq hc .p1) hRp ⟨hcp, trivial⟩
      obtain ⟨d', hd', he, hn, hb⟩ := fselab_def d₂ hd.2 J hR hr (.seq hc .p2) hRp ⟨hcp, trivial⟩
      exact ⟨.cons ds' d', .cons hds hd' (by rw [hes, he]; exact hne),
        by simp only [ADefs.erase, hes, he], ⟨hns, hn⟩, fun Ξ hΞ => ⟨hsb Ξ hΞ, hb Ξ hΞ⟩⟩
end

/-- **The statement for a term**: one annotation, typed, with exact erasure, with no sealed
literal term, backed by every table that matches the claim environment. -/
theorem fragment_elab {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s}
    (d : STy G Δ t T) (hd : tyTF d) (J : PRel s) :
    ∃ t', TTy J G t' T ∧ t'.erase = t ∧ tmNoS t' ∧ ∀ Ξ, Matches Δ Ξ → t'.Backed Ξ :=
  (fselab d hd J).tm

end OpenedFragment

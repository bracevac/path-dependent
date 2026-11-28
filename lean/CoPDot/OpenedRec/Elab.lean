import OpenedRec.Closure

/-!
# Elaboration of the recursive fragment into the accepted annotated calculus (GDOT-37, new)

Every derivation of the judgments of `OpenedRec/Rules.lean` has **one annotation** in the
accepted annotated calculus that is typed at the same type, erases exactly, **has no sealed
literal term**, and is backed by every table that matches the claim environment.  The
annotation is chosen before the table.  The contract of a term is `NAnnot` of GDOT-36
(`OpenedFragment/Elab.lean`, accepted), with its conversions.

* `felab`, `felab_sub`, `felab_def`, `felab_defs`: the four statements, by one mutual recursion
  on the derivation.  `felab_def` and `felab_defs` have the parameters of the accepted
  statements: an arbitrary alias relation `J`, typed plain index evidence `R` with the path
  equation `R.path = r`, and a typed plain coercion from its type.

**Paths and subtyping are elaborated directly.**  The new judgments are other types than `STy`
and `SSub`, so the accepted `selab` and `selab_sub` do not apply to their derivations, and no
translation of them into the accepted judgments is used.  The path rules and the subtyping
rules have their own cases here, with the constructions of the accepted proof.  The one premise
that *is* a derivation of an accepted judgment is the premise of `subtyp_mu`, in avoiding mode:
the accepted `nsub` applies to it as it is.

**The opened rule** (`ty_def_open`).  Its premise is a derivation of `FDefs`, so the recursion
gives an annotation `D` of the opened body, at the unfolded witness for `r.b`: typed, with
exact erasure, with no sealed literal term, backed by every matching table.  `D` is not assumed
plain; it may contain claims.  Then:

* `DTy.new_of_opened` (accepted): the stored definition with the body `reskelSelf ds D` is
  typed and erases to the source definition;
* `reskelSelf_backed` (GDOT-35, accepted): that body is backed under its self;
* `noS_reskelSelf` (`OpenedRec/Closure.lean`): that body has no sealed literal term.

So the conclusion has again the four properties, and the rule may be used inside the opened
premise of another use.

**The other cases** are those of GDOT-36: an initializer needs no wrapper (`NAnnot.init`);
subsumption casts or composes (`NAnnot.sub`); the fresh-self rule opens by a substitution
(`noS_defs_esubst`); a claim is the evidence `sld`.

* `frag_elab`: the statement for a term.
* `frag_adm`: **a closed derivation with no claim gives an admissible term** with the given
  erasure.
* `frag_lift`: **execution lifting**: one admissible annotation, fixed before the executions,
  from which every execution of the pinned source reduction is lifted.
* `frag_safety`: **safety** of the pinned source reduction from a closed term typed here.

The three corollaries apply the accepted bridge to the annotation that `frag_adm` gives.  The
accepted `source_adm`, `source_lift` and `source_safety` are about `STy` and are not used.
-/

namespace OpenedRec

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl Conf Reds NormForm
  PathSafe)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval (SealTab MemSeal)
open CoPDotStore (ESub.openRoot)
open CoPDotMach
open CoPDotBridge
open SealPaths (consTab)
open SealStore
open SealSource
open OpenedPilot
open OpenedFragment

mutual
/-- **Elaboration of a term derivation of the fragment.** -/
theorem felab {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} (d : FTy G Δ t T)
    (J : PRel s) : NAnnot J G Δ t T := by
  match d with
  | .ty_var h =>
      subst h
      exact ⟨.var _, .var, rfl, fun _ _ => trivial⟩
  | .ty_all_intro d₁ =>
      obtain ⟨t', ht, he, hn, hb⟩ := (felab d₁ J.lift).tm
      exact ⟨.lam _ t', _, .id, .lam ht, .id, by simp only [AVal.erase, he], hn,
        fun Ξ hΞ => ⟨hb _ hΞ.lift, trivial⟩⟩
  | .ty_all_elim d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (felab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (felab d₂ J).path
      exact ⟨.app _ P _ Q, .app hP hp hQ hq, rfl, trivial, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_new_intro d₁ =>
      obtain ⟨ds', hds, he, hn, hb⟩ :=
        felab_defs d₁ J.lift (R := .var .here) (c := .id) .var rfl .id trivial trivial
      exact ⟨.new _ ds', _, .id, .new hds, .id, by simp only [AVal.erase, he], hn,
        fun Ξ hΞ => ⟨hb _ hΞ.lift, trivial⟩⟩
  | .ty_new_elim d₁ =>
      obtain ⟨P, hP, hp, hb⟩ := (felab d₁ J).path
      exact ⟨.sel P _, .sel hP, by simp only [PEv.path, hp], hb⟩
  | .ty_rcd_intro d₁ =>
      obtain ⟨Q, hQ, hq, hb⟩ := (felab d₁ J).path
      exact ⟨.fldI _ _ Q, .fldI hQ hq, rfl, hb⟩
  | .ty_let d₁ d₂ =>
      -- the initializer has no sealed literal term: no entry for the variable, no wrapper
      obtain ⟨t', ht, het, hnt, hbd, htb⟩ := (felab d₁ J).init
      obtain ⟨u', hu, heu, hnu, hub⟩ := (felab d₂ J.lift).tm
      refine ⟨.lett t' u', .lett ht hu, by simp only [ATm.erase, het, heu], ⟨hnt, hnu⟩, ?_⟩
      intro Ξ hΞ
      refine ⟨htb Ξ hΞ, ?_⟩
      rw [hbd, consTab_empty]
      exact hub _ hΞ.lift
  | .ty_sngl d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (felab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (felab d₂ J).path
      exact ⟨.sngl P Q, .sngl hP hQ hq, hp, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_path_elim d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (felab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (felab d₂ J).path
      exact ⟨.selS P _ Q, .selS hP hQ hq, by simp only [PEv.path, hp],
        fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_rec_intro d₁ =>
      obtain ⟨P, hP, hp, hb⟩ := (felab d₁ J).path
      subst hp
      exact ⟨.fold _ P, .fold hP, rfl, hb⟩
  | .ty_rec_elim d₁ =>
      obtain ⟨P, hP, hp, hb⟩ := (felab d₁ J).path
      subst hp
      exact ⟨.unfold P, .unfold hP, rfl, hb⟩
  | .ty_and_intro d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (felab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (felab d₂ J).path
      exact ⟨.both P Q, .both hP hQ (hq.trans hp.symm), hp, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_sub d₁ s₁ =>
      obtain ⟨c, hc, hcb⟩ := felab_sub s₁ J
      exact (felab d₁ J).sub hc hcb
  | .ty_claim (l := l) (A := A) (L := L) (U := U) h =>
      -- a claim of the environment, as evidence
      exact ⟨.sld l A L U, .sld, rfl, fun Ξ hΞ => hΞ _ _ _ _ h⟩
/-- **Elaboration of a subtyping derivation of the fragment**, directly. -/
theorem felab_sub {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} (d : FSub G Δ S T)
    (J : PRel s) : ∃ c, CTy J G c S T ∧ ∀ Ξ, Matches Δ Ξ → c.Backed Ξ := by
  match d with
  | .subtyp_top => exact ⟨.top, .top, fun _ _ => trivial⟩
  | .subtyp_bot => exact ⟨.bot, .bot, fun _ _ => trivial⟩
  | .subtyp_refl => exact ⟨.id, .id, fun _ _ => trivial⟩
  | .subtyp_trans d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := felab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := felab_sub d₂ J
      exact ⟨.seq c₁ c₂, .seq h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ Ξ hΞ⟩⟩
  | .subtyp_and11 => exact ⟨.p1, .p1, fun _ _ => trivial⟩
  | .subtyp_and12 => exact ⟨.p2, .p2, fun _ _ => trivial⟩
  | .subtyp_and2 d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := felab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := felab_sub d₂ J
      exact ⟨.pair c₁ c₂, .pair h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ Ξ hΞ⟩⟩
  | .subtyp_fld d₁ =>
      obtain ⟨c₁, h₁, b₁⟩ := felab_sub d₁ J
      exact ⟨.fld _ c₁, .fld h₁, b₁⟩
  | .subtyp_typ d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := felab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := felab_sub d₂ J
      exact ⟨.typ _ c₁ c₂, .typ h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ Ξ hΞ⟩⟩
  | .subtyp_sngl_pq dp dq r =>
      obtain ⟨P, hP, hp, hPb⟩ := (felab dp J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (felab dq J).path
      have h := CTy.rp (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨.rp P Q r.hole, h, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .subtyp_sngl_qp dp dq r =>
      obtain ⟨P, hP, hp, hPb⟩ := (felab dp J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (felab dq J).path
      have h := CTy.rq (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨.rq P Q r.hole, h, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .subtyp_sel2 d₁ =>
      obtain ⟨R, hR, hr, hb⟩ := (felab d₁ J).path
      subst hr
      exact ⟨.dn R _, .dn hR, hb⟩
  | .subtyp_sel1 d₁ =>
      obtain ⟨R, hR, hr, hb⟩ := (felab d₁ J).path
      subst hr
      exact ⟨.up R _, .up hR, hb⟩
  | .subtyp_all d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := felab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := felab_sub d₂ J.lift
      exact ⟨.all c₁ c₂, .all h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ _ hΞ.lift⟩⟩
  | .subtyp_mu d₁ =>
      -- the accepted premise in avoiding mode: the accepted theorem applies to it as it is
      obtain ⟨c, hc, av, k⟩ := nsub d₁ J.lift
      exact ⟨.mu c, .mu hc (av .here rfl), fun Ξ hΞ => k _ hΞ.lift⟩
/-- **Elaboration of a definition of the fragment**, given typed plain evidence `R` for the
index path and a typed plain coercion from its type into the declaration. -/
theorem felab_def {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {dd : Def s} {D : Dec s}
    (d : FDef G Δ r dd D) (J : PRel s) :
    ∀ {R : PEv s} {X : Ty s} {c : Co s}, PTy J G R X → R.path = r → CTy J G c X (.rcd D) →
      evPlain R → coPlain c →
      ∃ d', DTy J G r d' D ∧ d'.erase = dd ∧ defNoS d' ∧ ∀ Ξ, Matches Δ Ξ → d'.Backed Ξ := by
  match d with
  | .ty_def_typ =>
      intro R X c _ _ _ _ _
      exact ⟨.typ _ _, .typ, rfl, trivial, fun _ _ => trivial⟩
  | .ty_def_all d₁ =>
      intro R X c _ _ _ _ _
      obtain ⟨t', V, c₀, hv, hc₀, ht, hn, hb⟩ := (felab d₁ J).lam
      cases hv with
      | lam hbody =>
          exact ⟨.lam _ _ t' c₀, .lam (.lam hbody) hc₀, by simp only [ADef.erase, ht], hn,
            fun Ξ hΞ => hb Ξ hΞ⟩
  | .ty_def_open (b := b) (T := T) ht d₁ =>
      -- the opened premise, by the recursion, at the unfolded witness for `r.b`
      intro R X c hR hr hc hRp hcp
      have hP : PTy J G (.sel (.cast R c) b) (.mu T) := .sel (.cast hR hc)
      have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
      have hU := PTy.unfold hP
      rw [hpath] at hU
      obtain ⟨D', hD, he, hn, hb⟩ :=
        felab_defs d₁ J hU hpath .id (show evPlain (.unfold (.sel (.cast R c) b)) from ⟨hRp, hcp⟩)
          trivial
      -- the stored definition, rebuilt over the source body: typed, exact erasure; its body has
      -- no sealed literal term and is backed under its self
      exact ⟨_, (DTy.new_of_opened ht hR hr hc hD he).1, (DTy.new_of_opened ht hR hr hc hD he).2,
        noS_reskelSelf _ D' hn,
        fun Ξ hΞ => ⟨reskelSelf_backed _ D' hn (hb Ξ hΞ), plain_ev_backed _ Ξ ⟨hRp, hcp⟩⟩⟩
  | .ty_def_path d₁ =>
      intro R X c _ _ _ _ _
      obtain ⟨Q, hQ, hq, hb⟩ := (felab d₁ J).path
      exact ⟨.path _ _ Q, .path hQ hq, rfl, trivial, hb⟩
  | .ty_def_new_fresh (b := b) (T := T) ht d₁ =>
      -- the body under its fresh self, by the recursion; the stored body by `openRoot`
      intro R X c hR hr hc hRp hcp
      have hP : PTy J G (.sel (.cast R c) b) (.mu T) := .sel (.cast hR hc)
      have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
      obtain ⟨ds', hds, he, hn, hb⟩ :=
        felab_defs d₁ (fun _ _ => False) (R := .var .here) (c := .id) .var rfl .id trivial trivial
      refine ⟨.new b T (ds'.esubst ESub.openRoot) (.sel (.cast R c) b),
        new_fresh ht hP hpath hds, by simp only [ADef.erase, stored_body_erase, he],
        noS_defs_esubst ds' ESub.openRoot hn, ?_⟩
      intro Ξ hΞ
      exact ⟨stored_body_backed (hb _ hΞ.lift), plain_ev_backed _ Ξ ⟨hRp, hcp⟩⟩
/-- **Elaboration of a definition list of the fragment.** -/
theorem felab_defs {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s}
    (d : FDefs G Δ r ds T) (J : PRel s) :
    ∀ {R : PEv s} {X : Ty s} {c : Co s}, PTy J G R X → R.path = r → CTy J G c X T →
      evPlain R → coPlain c →
      ∃ ds', DsTy J G r ds' T ∧ ds'.erase = ds ∧ defsNoS ds' ∧
        ∀ Ξ, Matches Δ Ξ → ds'.Backed Ξ := by
  match d with
  | .ty_defs_one d₁ =>
      intro R X c hR hr hc hRp hcp
      obtain ⟨d', hd', he, hn, hb⟩ := felab_def d₁ J hR hr hc hRp hcp
      exact ⟨.cons .nil d', .one hd', by simp only [ADefs.erase, he], ⟨trivial, hn⟩,
        fun Ξ hΞ => ⟨trivial, hb Ξ hΞ⟩⟩
  | .ty_defs_cons d₁ d₂ hne =>
      intro R X c hR hr hc hRp hcp
      obtain ⟨ds', hds, hes, hns, hsb⟩ :=
        felab_defs d₁ J hR hr (.seq hc .p1) hRp ⟨hcp, trivial⟩
      obtain ⟨d', hd', he, hn, hb⟩ := felab_def d₂ J hR hr (.seq hc .p2) hRp ⟨hcp, trivial⟩
      exact ⟨.cons ds' d', .cons hds hd' (by rw [hes, he]; exact hne),
        by simp only [ADefs.erase, hes, he], ⟨hns, hn⟩, fun Ξ hΞ => ⟨hsb Ξ hΞ, hb Ξ hΞ⟩⟩
end

/-! ## The statement for a term, and closed terms -/

/-- **One annotation**: typed at the same type at every alias relation, with exact erasure, with
no sealed literal term, backed by every table that matches the claim environment. -/
theorem frag_elab {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} (d : FTy G Δ t T)
    (J : PRel s) :
    ∃ a, TTy J G a T ∧ a.erase = t ∧ tmNoS a ∧ ∀ Ξ, Matches Δ Ξ → a.Backed Ξ :=
  (felab d J).tm

/-- **A closed derivation with no claim gives an admissible term** with the given erasure, with
no sealed literal term. -/
theorem frag_adm {t : Tm []} {T : Ty []} (d : FTy .nil SCl.empty t T) :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a T ∧ a.erase = t ∧ tmNoS a := by
  obtain ⟨a, ha, he, hn, hb⟩ := frag_elab d Eq
  exact ⟨a, ⟨ha, hb _ (Matches.empty _)⟩, he, hn⟩

/-- **Execution lifting**: one admissible annotation, fixed before the executions, from which
every execution of the pinned source reduction is lifted, with exact erasure of the reached
state. -/
theorem frag_lift {t : Tm []} {T : Ty []} (d : FTy .nil SCl.empty t T) :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a T ∧ a.erase = t ∧
      ∀ {c : Conf}, Reds ⟨[], .nil, t⟩ c →
        ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
          MSteps (Cfg.init a) st ρ ∧ Ok st (T.rename ρ) ∧ st.erase = c := by
  obtain ⟨a, ha, he, _⟩ := frag_adm d
  subst he
  exact ⟨a, ha, rfl, fun hc => reach_annotated ha hc⟩

/-- **Safety**: every configuration that the pinned source reduction reaches from a closed term
typed in the fragment is a normal form or steps, and a path in focus has safe lookup. -/
theorem frag_safety {t : Tm []} {T : Ty []} (d : FTy .nil SCl.empty t T) {c : Conf}
    (hc : Reds ⟨[], .nil, t⟩ c) :
    (NormForm c.tm ∨ ∃ c', PDot.Source.Step c c') ∧
      (∀ p, c.tm = .path p → PathSafe c.store p) := by
  obtain ⟨a, ha, he, _⟩ := frag_adm d
  subst he
  exact admissible_erasure_safety ha hc

end OpenedRec

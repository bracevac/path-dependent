import OpenedAlloc.Rules

/-!
# Elaboration of the outer judgment, through the interface with the fragment (GDOT-39, new)

Every derivation of the outer judgments of `OpenedAlloc/Rules.lean` has **one annotation** in
the accepted annotated calculus: typed at the same type at every alias relation, with exact
erasure, backed by every table that matches the claim environment.  The annotation is chosen
before the table.

**The contract of a term is the accepted `BAnnot`** (`SealSource/Elab.lean`), in general: the
annotation of an outer derivation may contain **sealed literal terms**.  The allocation rule
produces one.  No absence of sealed literals is asked of the outer layer.

* `gelab`, `gelab_sub`, `gelab_def`, `gelab_defs`: the four statements, by one mutual recursion.
  `gelab_def` and `gelab_defs` have the parameters of the accepted statements: an arbitrary
  alias relation `J`, typed plain index evidence `R` with `R.path = r`, a typed plain coercion.

**The interface: the opened rule** (`ty_def_open`).  Its premise is a derivation of the frozen
`OpenedRec.FDefs`.  The accepted `OpenedRec.felab_defs` (GDOT-37) gives an annotation of the
opened body that is typed, erases exactly, is backed by every matching table, and **has no
sealed literal term**.  That last property is what the accepted reconstruction needs:
`DTy.new_of_opened` types the stored definition rebuilt over the source body, and
`reskelSelf_backed` (GDOT-35) backs its body under the self.  The annotation that is rebuilt
comes from the fragment; **no annotation of the outer layer is rebuilt**, and no metadata are
changed.

**The allocation rule** (`ty_let_tree`), a general case of the recursion, with the constructions
of the accepted clause:

* the definitions, by the recursion (`gelab_defs`), at the self under `id`, in the claims of
  the tree: annotated definitions `ds'` with `ds'.erase = ds`;
* the accepted `tree_elab` on the tree premise, **at those annotated definitions `ds'` and that
  erasure equation**: metadata `M'` with the shape of the source tree, typed, satisfying the
  context-free conditions against `ds'` — the body that is stored — and backed over every
  matching table;
* the continuation, by the recursion (`gelab`), in the claims of the tree;
* the term `let x = (ν(z : T) ds' sealed M') in u'`;
* backing: for a table `Ξ` that matches `Δ`, the table extended by the table collected from
  `M'` matches the claims extended by the claims of the tree (`matches_tree`, accepted).  **That
  one extended table** backs the definitions and the continuation.

**The other cases.**  An ordinary `let` gives its variable no claim: the initializer is put in
its ordinary form (`BAnnot.init`: a sealed literal goes under an identity cast) and the
continuation is backed under the lifted table.  The fresh-self rule uses the recursion under
the self and the accepted opening substitution (`new_fresh`, `stored_body_erase`,
`stored_body_backed`).  **Paths and subtyping are elaborated directly**, with their own cases;
no outer derivation is translated into another judgment.  The premise of `subtyp_mu` is an
accepted derivation in avoiding mode, and the accepted `nsub` applies to it.

* `galloc_elab`: the statement for a term.
* `galloc_adm`: **a closed derivation with no claim in its environment gives an admissible
  term** with the given erasure.
* `galloc_lift`: **execution lifting**: one admissible annotation, fixed before the executions,
  from which every execution of the pinned source reduction is lifted.
* `galloc_lift_known`: the instance at one given execution.
* `galloc_safety`: **safety** of the pinned source reduction from a closed term typed here.

These closed derivations start with no claim and **may introduce and use claims**, through the
allocation rule and its checked trees.
-/

namespace OpenedAlloc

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
open NestedStore (flatTab)
open SealSource
open OpenedPilot
open OpenedRec

mutual
/-- **Elaboration of a term derivation of the outer judgment.** -/
theorem gelab {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} (d : GTy G Δ t T)
    (J : PRel s) : BAnnot J G Δ t T := by
  match d with
  | .ty_var h =>
      subst h
      exact ⟨.var _, .var, rfl, fun _ _ => trivial⟩
  | .ty_all_intro d₁ =>
      -- the body as it is annotated: a sealed literal stays a sealed literal
      obtain ⟨t', ht, he, hb⟩ := (gelab d₁ J.lift).tm
      exact Or.inl ⟨.lam _ t', _, .id, .lam ht, .id, by simp only [AVal.erase, he],
        fun Ξ hΞ => ⟨hb _ hΞ.lift, trivial⟩⟩
  | .ty_all_elim d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (gelab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (gelab d₂ J).path
      exact ⟨.app _ P _ Q, .app hP hp hQ hq, rfl, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_new_intro d₁ =>
      obtain ⟨ds', hds, he, hb⟩ :=
        gelab_defs d₁ J.lift (R := .var .here) (c := .id) .var rfl .id trivial trivial
      exact Or.inl ⟨.new _ ds', _, .id, .new hds, .id, by simp only [AVal.erase, he],
        fun Ξ hΞ => ⟨hb _ hΞ.lift, trivial⟩⟩
  | .ty_new_elim d₁ =>
      obtain ⟨P, hP, hp, hb⟩ := (gelab d₁ J).path
      exact ⟨.sel P _, .sel hP, by simp only [PEv.path, hp], hb⟩
  | .ty_rcd_intro d₁ =>
      obtain ⟨Q, hQ, hq, hb⟩ := (gelab d₁ J).path
      exact ⟨.fldI _ _ Q, .fldI hQ hq, rfl, hb⟩
  | .ty_let d₁ d₂ =>
      -- the ordinary `let`: the initializer in its ordinary form gives the variable no entry
      obtain ⟨t', ht, het, hbd, htb⟩ := (gelab d₁ J).init
      obtain ⟨u', hu, heu, hub⟩ := (gelab d₂ J.lift).tm
      refine ⟨.lett t' u', .lett ht hu, by simp only [ATm.erase, het, heu], ?_⟩
      intro Ξ hΞ
      refine ⟨htb Ξ hΞ, ?_⟩
      rw [hbd, consTab_empty]
      exact hub _ hΞ.lift
  | .ty_sngl d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (gelab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (gelab d₂ J).path
      exact ⟨.sngl P Q, .sngl hP hQ hq, hp, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_path_elim d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (gelab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (gelab d₂ J).path
      exact ⟨.selS P _ Q, .selS hP hQ hq, by simp only [PEv.path, hp],
        fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_rec_intro d₁ =>
      obtain ⟨P, hP, hp, hb⟩ := (gelab d₁ J).path
      subst hp
      exact ⟨.fold _ P, .fold hP, rfl, hb⟩
  | .ty_rec_elim d₁ =>
      obtain ⟨P, hP, hp, hb⟩ := (gelab d₁ J).path
      subst hp
      exact ⟨.unfold P, .unfold hP, rfl, hb⟩
  | .ty_and_intro d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (gelab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (gelab d₂ J).path
      exact ⟨.both P Q, .both hP hQ (hq.trans hp.symm), hp, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_sub d₁ s₁ =>
      obtain ⟨c, hc, hcb⟩ := gelab_sub s₁ J
      exact (gelab d₁ J).sub hc hcb
  | .ty_claim (l := l) (A := A) (L := L) (U := U) h =>
      exact ⟨.sld l A L U, .sld, rfl, fun Ξ hΞ => hΞ _ _ _ _ h⟩
  | .ty_let_tree (T := T) M dds dtree du =>
      -- the definitions of the root literal, by the recursion, with the claims of the tree
      obtain ⟨ds', hds, he, hdb⟩ :=
        gelab_defs dds J.lift (R := .var .here) (c := .id) .var rfl .id trivial trivial
      -- the metadata of the tree, against the annotated definitions that are stored
      obtain ⟨M', hsh, hMty, hMok, hMb⟩ := tree_elab dtree J ds' he
      -- the continuation, by the recursion, with the claims of the tree under the variable
      obtain ⟨u', hu, heu, hub⟩ := (gelab du J.lift).tm
      refine ⟨.lett (ATm.valSc T ds' M' .id) u', .lett (.valSc (.new hds) hMty .id) hu,
        by simp only [ATm.erase, he, heu], ?_⟩
      intro Ξ hΞ
      -- one extended table: it matches the claims extended by the claims of the source tree
      have hM : Matches (Δ.cons (claims M.flat)) (consTab Ξ (flatTab M'.flat)) := by
        rw [← hsh]
        exact matches_tree hΞ M'
      exact ⟨backed_valSc (hdb _ hM) hMok (hMb Ξ hΞ) trivial, hub _ hM⟩
/-- **Elaboration of a subtyping derivation of the outer judgment**, directly. -/
theorem gelab_sub {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} (d : GSub G Δ S T)
    (J : PRel s) : ∃ c, CTy J G c S T ∧ ∀ Ξ, Matches Δ Ξ → c.Backed Ξ := by
  match d with
  | .subtyp_top => exact ⟨.top, .top, fun _ _ => trivial⟩
  | .subtyp_bot => exact ⟨.bot, .bot, fun _ _ => trivial⟩
  | .subtyp_refl => exact ⟨.id, .id, fun _ _ => trivial⟩
  | .subtyp_trans d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := gelab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := gelab_sub d₂ J
      exact ⟨.seq c₁ c₂, .seq h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ Ξ hΞ⟩⟩
  | .subtyp_and11 => exact ⟨.p1, .p1, fun _ _ => trivial⟩
  | .subtyp_and12 => exact ⟨.p2, .p2, fun _ _ => trivial⟩
  | .subtyp_and2 d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := gelab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := gelab_sub d₂ J
      exact ⟨.pair c₁ c₂, .pair h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ Ξ hΞ⟩⟩
  | .subtyp_fld d₁ =>
      obtain ⟨c₁, h₁, b₁⟩ := gelab_sub d₁ J
      exact ⟨.fld _ c₁, .fld h₁, b₁⟩
  | .subtyp_typ d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := gelab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := gelab_sub d₂ J
      exact ⟨.typ _ c₁ c₂, .typ h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ Ξ hΞ⟩⟩
  | .subtyp_sngl_pq dp dq r =>
      obtain ⟨P, hP, hp, hPb⟩ := (gelab dp J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (gelab dq J).path
      have h := CTy.rp (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨.rp P Q r.hole, h, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .subtyp_sngl_qp dp dq r =>
      obtain ⟨P, hP, hp, hPb⟩ := (gelab dp J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (gelab dq J).path
      have h := CTy.rq (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨.rq P Q r.hole, h, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .subtyp_sel2 d₁ =>
      obtain ⟨R, hR, hr, hb⟩ := (gelab d₁ J).path
      subst hr
      exact ⟨.dn R _, .dn hR, hb⟩
  | .subtyp_sel1 d₁ =>
      obtain ⟨R, hR, hr, hb⟩ := (gelab d₁ J).path
      subst hr
      exact ⟨.up R _, .up hR, hb⟩
  | .subtyp_all d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := gelab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := gelab_sub d₂ J.lift
      exact ⟨.all c₁ c₂, .all h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ _ hΞ.lift⟩⟩
  | .subtyp_mu d₁ =>
      -- the accepted premise in avoiding mode: the accepted theorem applies to it as it is
      obtain ⟨c, hc, av, k⟩ := nsub d₁ J.lift
      exact ⟨.mu c, .mu hc (av .here rfl), fun Ξ hΞ => k _ hΞ.lift⟩
/-- **Elaboration of a definition of the outer judgment**, given typed plain evidence `R` for the
index path and a typed plain coercion from its type into the declaration. -/
theorem gelab_def {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {dd : Def s} {D : Dec s}
    (d : GDef G Δ r dd D) (J : PRel s) :
    ∀ {R : PEv s} {X : Ty s} {c : Co s}, PTy J G R X → R.path = r → CTy J G c X (.rcd D) →
      evPlain R → coPlain c →
      ∃ d', DTy J G r d' D ∧ d'.erase = dd ∧ ∀ Ξ, Matches Δ Ξ → d'.Backed Ξ := by
  match d with
  | .ty_def_typ =>
      intro R X c _ _ _ _ _
      exact ⟨.typ _ _, .typ, rfl, fun _ _ => trivial⟩
  | .ty_def_all d₁ =>
      intro R X c _ _ _ _ _
      obtain ⟨t', V, c₀, hv, hc₀, ht, hb⟩ := (gelab d₁ J).lam
      cases hv with
      | lam hbody =>
          exact ⟨.lam _ _ t' c₀, .lam (.lam hbody) hc₀, by simp only [ADef.erase, ht],
            fun Ξ hΞ => hb Ξ hΞ⟩
  | .ty_def_open (b := b) (T := T) ht d₁ =>
      -- the interface: the opened premise is a derivation of the fragment; its annotation has
      -- no sealed literal term, which is what the reconstruction and its backing ask
      intro R X c hR hr hc hRp hcp
      have hP : PTy J G (.sel (.cast R c) b) (.mu T) := .sel (.cast hR hc)
      have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
      have hU := PTy.unfold hP
      rw [hpath] at hU
      obtain ⟨D', hD, he, hn, hb⟩ :=
        felab_defs d₁ J hU hpath .id (show evPlain (.unfold (.sel (.cast R c) b)) from ⟨hRp, hcp⟩)
          trivial
      exact ⟨_, (DTy.new_of_opened ht hR hr hc hD he).1, (DTy.new_of_opened ht hR hr hc hD he).2,
        fun Ξ hΞ => ⟨reskelSelf_backed _ D' hn (hb Ξ hΞ), plain_ev_backed _ Ξ ⟨hRp, hcp⟩⟩⟩
  | .ty_def_path d₁ =>
      intro R X c _ _ _ _ _
      obtain ⟨Q, hQ, hq, hb⟩ := (gelab d₁ J).path
      exact ⟨.path _ _ Q, .path hQ hq, rfl, hb⟩
  | .ty_def_new_fresh (b := b) (T := T) ht d₁ =>
      -- the body under its fresh self, by the recursion; the stored body by `openRoot`
      intro R X c hR hr hc hRp hcp
      have hP : PTy J G (.sel (.cast R c) b) (.mu T) := .sel (.cast hR hc)
      have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
      obtain ⟨ds', hds, he, hb⟩ :=
        gelab_defs d₁ (fun _ _ => False) (R := .var .here) (c := .id) .var rfl .id trivial trivial
      refine ⟨.new b T (ds'.esubst ESub.openRoot) (.sel (.cast R c) b),
        new_fresh ht hP hpath hds, by simp only [ADef.erase, stored_body_erase, he], ?_⟩
      intro Ξ hΞ
      exact ⟨stored_body_backed (hb _ hΞ.lift), plain_ev_backed _ Ξ ⟨hRp, hcp⟩⟩
/-- **Elaboration of a definition list of the outer judgment.** -/
theorem gelab_defs {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s}
    (d : GDefs G Δ r ds T) (J : PRel s) :
    ∀ {R : PEv s} {X : Ty s} {c : Co s}, PTy J G R X → R.path = r → CTy J G c X T →
      evPlain R → coPlain c →
      ∃ ds', DsTy J G r ds' T ∧ ds'.erase = ds ∧ ∀ Ξ, Matches Δ Ξ → ds'.Backed Ξ := by
  match d with
  | .ty_defs_one d₁ =>
      intro R X c hR hr hc hRp hcp
      obtain ⟨d', hd', he, hb⟩ := gelab_def d₁ J hR hr hc hRp hcp
      exact ⟨.cons .nil d', .one hd', by simp only [ADefs.erase, he],
        fun Ξ hΞ => ⟨trivial, hb Ξ hΞ⟩⟩
  | .ty_defs_cons d₁ d₂ hne =>
      intro R X c hR hr hc hRp hcp
      obtain ⟨ds', hds, hes, hsb⟩ := gelab_defs d₁ J hR hr (.seq hc .p1) hRp ⟨hcp, trivial⟩
      obtain ⟨d', hd', he, hb⟩ := gelab_def d₂ J hR hr (.seq hc .p2) hRp ⟨hcp, trivial⟩
      exact ⟨.cons ds' d', .cons hds hd' (by rw [hes, he]; exact hne),
        by simp only [ADefs.erase, hes, he], fun Ξ hΞ => ⟨hsb Ξ hΞ, hb Ξ hΞ⟩⟩
end

/-! ## The statement for a term, and closed terms -/

/-- **One annotation**: typed at the same type at every alias relation, with exact erasure,
backed by every table that matches the claim environment. -/
theorem galloc_elab {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} (d : GTy G Δ t T)
    (J : PRel s) : ∃ a, TTy J G a T ∧ a.erase = t ∧ ∀ Ξ, Matches Δ Ξ → a.Backed Ξ :=
  (gelab d J).tm

/-- **A closed derivation with no claim in its environment gives an admissible term** with the
given erasure. -/
theorem galloc_adm {t : Tm []} {T : Ty []} (d : GTy .nil SCl.empty t T) :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a T ∧ a.erase = t := by
  obtain ⟨a, ha, he, hb⟩ := galloc_elab d Eq
  exact ⟨a, ⟨ha, hb _ (Matches.empty _)⟩, he⟩

/-- **Execution lifting**: one admissible annotation, fixed before the executions, from which
every execution of the pinned source reduction is lifted, with exact erasure of the reached
state. -/
theorem galloc_lift {t : Tm []} {T : Ty []} (d : GTy .nil SCl.empty t T) :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a T ∧ a.erase = t ∧
      ∀ {c : Conf}, Reds ⟨[], .nil, t⟩ c →
        ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
          MSteps (Cfg.init a) st ρ ∧ Ok st (T.rename ρ) ∧ st.erase = c := by
  obtain ⟨a, ha, he⟩ := galloc_adm d
  subst he
  exact ⟨a, ha, rfl, fun hc => reach_annotated ha hc⟩

/-- The instance at one given source execution. -/
theorem galloc_lift_known {t : Tm []} {T : Ty []} (d : GTy .nil SCl.empty t T) {c : Conf}
    (hc : Reds ⟨[], .nil, t⟩ c) :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a T ∧ a.erase = t ∧
      ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
        MSteps (Cfg.init a) st ρ ∧ Ok st (T.rename ρ) ∧ st.erase = c := by
  obtain ⟨a, ha, he, hl⟩ := galloc_lift d
  exact ⟨a, ha, he, hl hc⟩

/-- **Safety**: every configuration that the pinned source reduction reaches from a closed term
typed in the outer judgment is a normal form or steps, and a path in focus has safe lookup. -/
theorem galloc_safety {t : Tm []} {T : Ty []} (d : GTy .nil SCl.empty t T) {c : Conf}
    (hc : Reds ⟨[], .nil, t⟩ c) :
    (NormForm c.tm ∨ ∃ c', PDot.Source.Step c c') ∧
      (∀ p, c.tm = .path p → PathSafe c.store p) := by
  obtain ⟨a, ha, he⟩ := galloc_adm d
  subst he
  exact admissible_erasure_safety ha hc

end OpenedAlloc

import OpenedPilot.Reskel

/-!
# A pilot rule for a stored literal with an opened source premise (GDOT-35, new)

A local judgment with one rule.  It is **not** a rule of the accepted source judgment, and
nothing here puts its conclusion into `SDef`.

```text
(μ(w. T)).tight        G; Δ ⊢[r.b]  ds[w := r.b] :: T[w := r.b]        (accepted SDefs)
──────────────────────────────────────────────────────────────────────────────────────── P-Opened
G; Δ ⊢ᵖ[r]  { b = ν(w : T) ds }  :  { b : μ(w. T) }
```

The premise is the accepted extended judgment for definitions, at the opened body.  It has no
coercion, evidence, table or run.  The self `w` gets no claim.  The accepted rule
`SDef.ty_def_new` has the pinned pDOT judgment in that place.

* `PDef`: the pilot judgment.
* `Clause`: **the elaboration obligation**, with the parameters of the accepted `selab_def`:
  typed plain evidence `R` for the index path `r`, and a typed plain coercion from its type into
  the declaration.  It asks for an annotated definition that is typed, erases exactly, and is
  backed by every table that matches `Δ`.
* `pilot_stored`: **typing and exact erasure hold in general.**  The opened premise is
  elaborated by the accepted `selab_defs` at the unfolded witness for `r.b`; that gives an
  annotation `D`, typed, with exact erasure, backed by every matching table, chosen before the
  table.  The accepted `DTy.new_of_opened` types the stored definition
  `{ b = ν(w : T) (reskelSelf ds D) @ sel (cast R c) b }` and gives its erasure.  The witness is
  plain, so it is backed.  **What is left is backing of the stored body** `reskelSelf ds D`
  under the self: `ReskelBacked`.
* `pilot_def_of`: the clause for one annotation of the opened premise, **given** that its
  re-skeleton is backed under the self by every matching table.
* `pilot_def_noS`: the clause for an annotation of the opened premise that has no sealed literal
  term, by `reskelSelf_backed`.  The hypothesis is on the annotation.  It is not derived from
  the source premise: the accepted elaboration is an existence proof and does not say that its
  annotation has no sealed literal term.
* `PLit`, `plit_of_clause`: the enclosing literal in the pilot, and its annotation from the
  clause of its definition.
* `pilot_subst`: **the local substitution case.**  From the transported opened premise, which is
  the induction hypothesis stated as a hypothesis, the transported conclusion of the pilot rule:
  by the opening equations `Defs.substPath_subst`, `Ty.substPath_subst` and tightness under a
  substitution.  It is one case.  It is not a substitution theorem for a judgment that contains
  this rule.
-/

namespace OpenedPilot

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval (SealTab MemSeal)
open SealSource

/-- **The pilot judgment**: one rule, with the accepted `SDefs` in its premise. -/
inductive PDef {s : Sig} (G : Ctx s) (Δ : SCl s) (r : Path s) : Def s → Dec s → Type where
  | opened {b : Label} {T : Ty (s,x)} {ds : Defs (s,x)} :
      (Ty.mu T).tight = true →
      SDefs G Δ (r.sel b) (ds.substPath (r.sel b)) (T.substPath (r.sel b)) →
      PDef G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))

/-- **The elaboration obligation of a definition**, as the accepted `selab_def` states it. -/
def Clause {s : Sig} (G : Ctx s) (Δ : SCl s) (r : Path s) (dd : Def s) (D : Dec s) : Prop :=
  ∀ (J : PRel s) {R : PEv s} {X : Ty s} {c : Co s}, PTy J G R X → R.path = r →
    CTy J G c X (.rcd D) → evPlain R → coPlain c →
    ∃ d', DTy J G r d' D ∧ d'.erase = dd ∧ ∀ Ξ, Matches Δ Ξ → d'.Backed Ξ

/-- **The outstanding obligation**: the re-skeleton of an annotation of the opened premise is
backed under the self of the stored literal, by every table that matches `Δ`. -/
def ReskelBacked {s : Sig} (Δ : SCl s) (ds : Defs (s,x)) (D : ADefs s) : Prop :=
  ∀ Ξ, Matches Δ Ξ → (ADefs.reskelSelf ds D).Backed Ξ.lift

/-- **Typing and exact erasure, in general.**  The premise of the pilot rule gives an annotation
`D` of the opened body, typed, with exact erasure, backed by every matching table; and the
stored definition built from `D` by re-skeletoning is typed and erases to the source definition.
It is backed by a table as soon as its stored body is backed under the self. -/
theorem pilot_stored {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {b : Label} {T : Ty (s,x)}
    {ds : Defs (s,x)} (ht : (Ty.mu T).tight = true)
    (d : SDefs G Δ (r.sel b) (ds.substPath (r.sel b)) (T.substPath (r.sel b))) (J : PRel s)
    {R : PEv s} {X : Ty s} {c : Co s} (hR : PTy J G R X) (hr : R.path = r)
    (hc : CTy J G c X (.rcd (.trm b (.mu T)))) (hRp : evPlain R) (hcp : coPlain c) :
    ∃ D : ADefs s,
      DsTy J G (r.sel b) D (T.substPath (r.sel b)) ∧ D.erase = ds.substPath (r.sel b) ∧
      (∀ Ξ, Matches Δ Ξ → D.Backed Ξ) ∧
      DTy J G r (.new b T (ADefs.reskelSelf ds D) (.sel (.cast R c) b)) (.trm b (.mu T)) ∧
      (ADef.new b T (ADefs.reskelSelf ds D) (.sel (.cast R c) b)).erase
        = .trm b (.defv (.new T ds)) ∧
      ∀ Ξ, (ADefs.reskelSelf ds D).Backed Ξ.lift →
        (ADef.new b T (ADefs.reskelSelf ds D) (.sel (.cast R c) b)).Backed Ξ := by
  have hP : PTy J G (.sel (.cast R c) b) (.mu T) := .sel (.cast hR hc)
  have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
  have hU := PTy.unfold hP
  rw [hpath] at hU
  obtain ⟨D, hD, he, hb⟩ :=
    selab_defs d J hU hpath .id (show evPlain (.unfold (.sel (.cast R c) b)) from ⟨hRp, hcp⟩)
      trivial
  exact ⟨D, hD, he, hb, (DTy.new_of_opened ht hR hr hc hD he).1,
    (DTy.new_of_opened ht hR hr hc hD he).2,
    fun Ξ h => ⟨h, plain_ev_backed _ Ξ ⟨hRp, hcp⟩⟩⟩

/-- **The clause for one annotation of the opened premise, given backing of its re-skeleton.** -/
theorem pilot_def_of {s : Sig} {J : PRel s} {G : Ctx s} {Δ : SCl s} {r : Path s} {b : Label}
    {T : Ty (s,x)} {ds : Defs (s,x)} (ht : (Ty.mu T).tight = true) {R : PEv s} {X : Ty s}
    {c : Co s} (hR : PTy J G R X) (hr : R.path = r) (hc : CTy J G c X (.rcd (.trm b (.mu T))))
    (hRp : evPlain R) (hcp : coPlain c) {D : ADefs s}
    (hD : DsTy J G (r.sel b) D (T.substPath (r.sel b))) (he : D.erase = ds.substPath (r.sel b))
    (hb : ReskelBacked Δ ds D) :
    ∃ d', DTy J G r d' (.trm b (.mu T)) ∧ d'.erase = .trm b (.defv (.new T ds)) ∧
      ∀ Ξ, Matches Δ Ξ → d'.Backed Ξ :=
  ⟨_, (DTy.new_of_opened ht hR hr hc hD he).1, (DTy.new_of_opened ht hR hr hc hD he).2,
    fun Ξ hΞ => ⟨hb Ξ hΞ, plain_ev_backed _ Ξ ⟨hRp, hcp⟩⟩⟩

/-- **The clause for an annotation with no sealed literal term.** -/
theorem pilot_def_noS {s : Sig} {J : PRel s} {G : Ctx s} {Δ : SCl s} {r : Path s} {b : Label}
    {T : Ty (s,x)} {ds : Defs (s,x)} (ht : (Ty.mu T).tight = true) {R : PEv s} {X : Ty s}
    {c : Co s} (hR : PTy J G R X) (hr : R.path = r) (hc : CTy J G c X (.rcd (.trm b (.mu T))))
    (hRp : evPlain R) (hcp : coPlain c) {D : ADefs s}
    (hD : DsTy J G (r.sel b) D (T.substPath (r.sel b))) (he : D.erase = ds.substPath (r.sel b))
    (hn : defsNoS D) (hb : ∀ Ξ, Matches Δ Ξ → D.Backed Ξ) :
    ∃ d', DTy J G r d' (.trm b (.mu T)) ∧ d'.erase = .trm b (.defv (.new T ds)) ∧
      ∀ Ξ, Matches Δ Ξ → d'.Backed Ξ :=
  pilot_def_of ht hR hr hc hRp hcp hD he (fun Ξ hΞ => reskelSelf_backed ds D hn (hb Ξ hΞ))

/-- **The local substitution case of the pilot rule.**  `ih` is the induction hypothesis: the
opened premise, transported along `σ`.  The conclusion is the pilot rule for the substituted
definition at the substituted index path. -/
def pilot_subst {s t : Sig} {r : Path s} {b : Label} {T : Ty (s,x)} {ds : Defs (s,x)}
    (σ : PathSubst s t) {G₂ : Ctx t} {Δ₂ : SCl t} (ht : (Ty.mu T).tight = true)
    (ih : SDefs G₂ Δ₂ ((r.sel b).subst σ) ((ds.substPath (r.sel b)).subst σ)
      ((T.substPath (r.sel b)).subst σ)) :
    PDef G₂ Δ₂ (r.subst σ) ((Def.trm b (.defv (.new T ds))).subst σ)
      ((Dec.trm b (.mu T)).subst σ) :=
  .opened (CoPDotStore.tight_mu_subst ht σ)
    ((Defs.substPath_subst ds (r.sel b) σ) ▸ (Ty.substPath_subst T (r.sel b) σ) ▸ ih)

/-! ## The enclosing literal, in the pilot -/

/-- **A literal whose one definition is typed by the pilot rule**, under its fresh self with the
lifted claims: the accepted `ty_new_intro` with `ty_defs_one`, with the pilot judgment for the
definition. -/
inductive PLit {s : Sig} (G : Ctx s) (Δ : SCl s) : Tm s → Ty s → Type where
  | lit {d : Def (s,x)} {D : Dec (s,x)} :
      PDef (G.consSelf (.rcd D)) Δ.lift (.var .here) d D →
      PLit G Δ (.val (.new (.rcd D) (.cons .nil d))) (.mu (.rcd D))

/-- **From the clause of the definition to an annotation of the literal**: typed at the
recursive type, with exact erasure, backed by every table that matches `Δ`.  The definition is
elaborated at the self under `id`, as the accepted clause for `ty_new_intro` does. -/
theorem plit_of_clause {s : Sig} {G : Ctx s} {Δ : SCl s} {d : Def (s,x)} {D : Dec (s,x)}
    (J : PRel s) (h : Clause (G.consSelf (.rcd D)) Δ.lift (.var .here) d D) :
    ∃ a : ATm s, TTy J G a (.mu (.rcd D)) ∧ a.erase = .val (.new (.rcd D) (.cons .nil d)) ∧
      ∀ Ξ, Matches Δ Ξ → a.Backed Ξ := by
  obtain ⟨d', hd, he, hb⟩ := h J.lift (R := .var .here) (c := .id) .var rfl .id trivial trivial
  exact ⟨.val (.new (.rcd D) (.cons .nil d')) .id, .val (.new (.one hd)) .id,
    by simp only [ATm.erase, AVal.erase, ADefs.erase, he],
    fun Ξ hΞ => ⟨⟨trivial, hb _ hΞ.lift⟩, trivial⟩⟩

end OpenedPilot

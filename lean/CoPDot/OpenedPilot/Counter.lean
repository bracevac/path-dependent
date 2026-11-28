import OpenedPilot.Rule

/-!
# Backing of a re-skeleton can fail at a sealed literal (GDOT-35, new)

A stored literal whose method allocates a literal with an interface tree, where the sealed
member of that literal is defined by a type that mentions the self of the stored literal:

```text
k   = { C = ⊤;  f = λ(u : ⊤). let y = ν(v : {A : w.C..w.C}) { A = w.C } in u }        under z, w
T   = {C : ⊤..⊤} ∧ {f : ∀(u : ⊤) ⊤}
tree of y:   A : ⊥..⊤ as (the definition of A)
```

Opened at `z.g` the definition of `A` is `z.g.C`.

* `ctr_src`: **an actual premise of the pilot rule**: the opened definitions `k[z.g]` at
  `T[z.g]` in the accepted extended judgment, in every context and claim environment over the
  scope of `z`.  The `let` is typed by `ty_let_tree` with the tree `Msrc`.  `ctr_pdef`: the
  pilot rule applied to it.
* `ctrD`: the annotation of the opened definitions that the clauses of the accepted elaboration
  give for `ctr_src`: the `let` of the sealed literal in its old form, with metadata `Mctr` of
  the shape of the source tree.  `ctrD_typed`, `ctrD_erase`, `ctrD_backed`: **it is typed at the
  opened type, erases exactly to the opened definitions, and is backed by every table.**
* `ctrStored`, `ctr_reskel_eq`: its re-skeleton over `k`, written out.  The definition of the
  sealed member is the skeleton's, `A = w.C`.  The metadata are copied and renamed: their seal
  records the definition `z.g.C`.
* `ctr_reskel_not_backed`: **the re-skeleton is backed by no table.**  The condition `MetaOk`
  asks the definition that a seal records to be the definition of the literal.
* `reskel_backing_refuted`: so the general lemma, with typing at the opened type, exact erasure
  and backing as hypotheses, is false.
* `shape_forces`, `erase_forces`, `sealed_form_fails`: **every annotation of the `let` of the
  form that the clause for `ty_let_tree` gives** — a sealed literal whose metadata have the
  shape of the source tree and whose definitions erase to the source definitions, with any two
  coercions in the seal, any certificate and any continuation — has a re-skeleton that is
  backed by no table.
* `ctr_src_plain`: the same opened definitions have a second derivation in the accepted
  judgment, with no tree rule.
* `ctrD2`, `ctrD2_typed`, `ctrD2_erase`, `ctrD2_backed`, `ctrD2_noS`, `ctrD2_reskel_backed`,
  `ctr_clause_alt`: **another annotation of the same premise**, with the literal unsealed, is
  typed, erases exactly and is backed, and its re-skeleton is backed; the elaboration obligation
  of the pilot rule holds for this premise through it.

**What this is.**  The obligation that fails is the agreement clause of `MetaOk`, for the stored,
un-opened body: `ADefs.get? ds e.A = some (.typ e.A e.V)`.  It fails for this reconstruction
(`reskelSelf` of the annotation that the clause for `ty_let_tree` builds).

**What this is not.**  It does not show that the pilot rule is unsound, or that its premise
cannot be elaborated: `ctr_clause_alt` elaborates this very premise by another annotation.  It
does not show that a reconstruction that also re-skeletons the metadata would fail.
-/

namespace OpenedPilot

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval (SealTab MemSeal)
open CoPDotStore (ADefs.get?)
open SealPaths (consTab)
open SealStore
open NestedStore (Meta Metas MetaTy MetaOk MetaBacked flatTab)
open NestedStore.Candidate (keyCoh_single)
open RuleAudit (lA lf)
open SelfAlloc (lg)
open TermSubst (lC zg)
open ResultInterface.Source (single)
open SealSource

variable {t : Sig}

/-! ## The stored literal and its premise -/

/-- The type of the stored literal: `{C : ⊤..⊤} ∧ {f : ∀(u : ⊤) ⊤}`. -/
abbrev Tk {u : Sig} : Ty (u,x) :=
  .and (.rcd (.typ lC .top .top)) (.rcd (.trm lf (.all .top .top)))

/-- `w.C`, under the enclosing self, the stored self `w`, the parameter and the self of the
allocated literal. -/
abbrev Vs : Ty (((((t,x),x),x),x)) := .sel (.var (.there (.there .here))) lC

/-- `z.g.C`, under the enclosing self `z`, the parameter and the self of the allocated literal. -/
abbrev Vo : Ty ((((t,x),x),x)) := .sel ((Path.var (.there (.there .here))).sel lg) lC

/-- **The source body of the stored literal**, under `z` and `w`. -/
abbrev dk : Defs ((t,x),x) :=
  .cons (.cons .nil (.typ lC .top))
    (.trm lf (.defv (.lam .top
      (.lett (.val (.new (.rcd (.typ lA Vs Vs)) (.cons .nil (.typ lA Vs))))
        (.path (.var (.there .here)))))))

/-- The body opened at `z.g`. -/
abbrev dkO : Defs (t,x) :=
  .cons (.cons .nil (.typ lC .top))
    (.trm lf (.defv (.lam .top
      (.lett (.val (.new (.rcd (.typ lA Vo Vo)) (.cons .nil (.typ lA Vo))))
        (.path (.var (.there .here)))))))

theorem dk_open : (dk (t := t)).substPath zg = dkO := rfl

theorem Tk_open : (Tk (u := (t,x))).substPath zg = Tk := rfl

/-- The source tree of the allocated literal: `A : ⊥..⊤`, for the member defined as `z.g.C`. -/
abbrev Msrc : STree ((t,x),x) := .node [⟨lA, Vo, .bot, .top⟩] .nil

/-- The tree fits: `⊥ <: z.g.C` and `z.g.C <: ⊤`. -/
def src_tree (G : Ctx ((t,x),x)) (Δ : SCl ((t,x),x)) :
    TreeTy ((t,x),x).length G Δ (.rcd (.typ lA Vo Vo)) (.cons .nil (.typ lA Vo)) Msrc :=
  .node (fun e he => by cases List.mem_singleton.mp he; rfl)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
    (single .bot) (single .top) .nil

/-- **An actual premise of the pilot rule**: the opened definitions in the accepted extended
judgment.  The `let` is typed by `ty_let_tree`. -/
def ctr_src (G : Ctx (t,x)) (Δ : SCl (t,x)) :
    SDefs G Δ zg ((dk (t := t)).substPath zg) ((Tk (u := (t,x))).substPath zg) :=
  .ty_defs_cons (.ty_defs_one .ty_def_typ)
    (.ty_def_all (.ty_all_intro
      (.ty_let_tree (U := .top) Msrc (.ty_defs_one .ty_def_typ) (src_tree _ _) (.ty_var rfl))))
    rfl

/-- The pilot rule, applied. -/
def ctr_pdef (G : Ctx (t,x)) (Δ : SCl (t,x)) :
    PDef G Δ (.var .here) (.trm lg (.defv (.new Tk dk))) (.trm lg (.mu Tk)) :=
  .opened rfl (ctr_src G Δ)

/-! ## The annotation that the clauses give -/

/-- The seal of the allocated literal, with coercions `c`, `d`: its recorded definition is
`z.g.C`. -/
abbrev sealC (c d : Co ((((t,x),x),x))) : ASeal ((((t,x),x),x)) := ⟨lA, Vo, .bot, .top, c, d⟩

/-- Metadata of the shape of the source tree. -/
abbrev McAt (c d : Co ((((t,x),x),x))) : Meta ((t,x),x) := .node [sealC c d] .nil

/-- The metadata that the clauses give: `bot` and `top`. -/
abbrev Mctr : Meta ((t,x),x) := McAt .bot .top

/-- The annotated definitions of the allocated literal. -/
abbrev dsOA : ADefs ((((t,x),x),x)) := .cons .nil (.typ lA Vo)

/-- **The annotation of the opened definitions.** -/
abbrev ctrD : ADefs (t,x) :=
  .cons (.cons .nil (.typ lC .top))
    (.lam lf .top
      (.lett (ATm.valSc (.rcd (.typ lA Vo Vo)) dsOA Mctr .id)
        (.path (.var (.there .here)) (.var (.there .here))))
      .id)

theorem Mctr_shape : shape (Mctr (t := t)) = Msrc := rfl

theorem Mctr_typed (J : PRel ((t,x),x)) (Γ : Ctx ((t,x),x)) :
    MetaTy J Γ (.rcd (.typ lA Vo Vo)) dsOA Mctr :=
  .node (fun e he => by
    cases List.mem_singleton.mp he
    exact ⟨.bot, .top⟩) .nil

theorem Mctr_ok : MetaOk ((t,x),x).length (dsOA (t := t)) Mctr := by
  refine .node ?_ ?_ ?_ (keyCoh_single _) .nil
  · intro e he
    cases List.mem_singleton.mp he
    rfl
  · intro e he
    cases List.mem_singleton.mp he
    exact ⟨trivial, trivial⟩
  · intro e he
    cases List.mem_singleton.mp he
    exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩

theorem Mctr_backed (Ξ : SealTab ((t,x),x)) : MetaBacked Ξ (Mctr (t := t)) :=
  .node (fun e he => by
    cases List.mem_singleton.mp he
    exact ⟨trivial, trivial⟩) .nil

/-- **It is typed at the opened type.** -/
theorem ctrD_typed (J : PRel (t,x)) (G : Ctx (t,x)) :
    DsTy J G zg ctrD ((Tk (u := (t,x))).substPath zg) :=
  .cons (.one .typ)
    (.lam (.lam (.lett (U := .top) (.valSc (.new (.one .typ)) (Mctr_typed _ _) .id)
      (.path .var rfl))) .id) rfl

/-- **It erases exactly to the opened definitions.** -/
theorem ctrD_erase : (ctrD (t := t)).erase = dk.substPath zg := rfl

/-- **It is backed by every table.** -/
theorem ctrD_backed (Ξ : SealTab (t,x)) : (ctrD (t := t)).Backed Ξ :=
  ⟨⟨trivial, trivial⟩,
    ⟨backed_valSc ⟨trivial, trivial⟩ Mctr_ok (Mctr_backed _) trivial, trivial⟩, trivial⟩

/-! ## Its re-skeleton -/

/-- `z.g.C` renamed past the stored self. -/
abbrev VoR : Ty (((((t,x),x),x),x)) :=
  .sel ((Path.var (.there (.there (.there .here)))).sel lg) lC

/-- The copied metadata: the seal records `z.g.C`. -/
abbrev MctrR : Meta (((t,x),x),x) := .node [⟨lA, VoR, .bot, .top, .bot, .top⟩] .nil

/-- **The re-skeleton, written out**: the definition is the skeleton's `A = w.C`; the metadata
are the copied ones. -/
abbrev ctrStored : ADefs ((t,x),x) :=
  .cons (.cons .nil (.typ lC .top))
    (.lam lf .top
      (.lett (ATm.valSc (.rcd (.typ lA Vs Vs)) (.cons .nil (.typ lA Vs)) MctrR .id)
        (.path (.var (.there .here)) (.var (.there .here))))
      .id)

theorem ctr_reskel_eq : ADefs.reskelSelf (dk (t := t)) ctrD = ctrStored := rfl

/-- **The re-skeleton is backed by no table.** -/
theorem ctr_reskel_not_backed (Ξ : SealTab ((t,x),x)) :
    ¬ (ADefs.reskelSelf (dk (t := t)) ctrD).Backed Ξ := by
  intro h
  have hv : (ATm.valSc (.rcd (.typ lA (Vs (t := t)) Vs)) (.cons .nil (.typ lA Vs)) MctrR .id).Backed
      Ξ.lift := h.2.1.1
  have hok := hv.2.1
  cases hok with
  | node hget _ _ _ _ =>
      have e := hget _ (List.mem_singleton.mpr rfl)
      cases e

/-- **The general lemma is false**: typing at the opened type, exact erasure and backing of an
annotation do not give backing of its re-skeleton under the self. -/
theorem reskel_backing_refuted :
    ¬ (∀ {s : Sig} {J : PRel s} {G : Ctx s} {r : Path s} {b : Label} {T : Ty (s,x)}
        {ds : Defs (s,x)} {D : ADefs s}, (Ty.mu T).tight = true →
        DsTy J G (r.sel b) D (T.substPath (r.sel b)) → D.erase = ds.substPath (r.sel b) →
        ∀ Ξ : SealTab s, D.Backed Ξ → (ADefs.reskelSelf ds D).Backed Ξ.lift) := by
  intro h
  exact ctr_reskel_not_backed (t := ([] : Sig)) _
    (h (J := Eq) (G := Ctx.nil.consSelf .top) (r := .var .here) (b := lg) (T := Tk) (ds := dk)
      rfl (ctrD_typed _ _) ctrD_erase SealTab.empty (ctrD_backed _))

/-! ## Every annotation of the form of the clause -/

/-- Metadata with the shape of the source tree are one seal for `A`, recording `z.g.C`, with the
bounds `⊥..⊤`. -/
theorem shape_forces {M' : Meta ((t,x),x)} (h : shape M' = Msrc) : ∃ c d, M' = McAt c d := by
  cases M' with
  | node ss kids =>
      have h' : STree.node (ss.map decl) (shapes kids) = .node [⟨lA, Vo, .bot, .top⟩] .nil := h
      obtain ⟨h1, h2⟩ := STree.node.inj h'
      cases kids with
      | cons _ _ _ => exact nomatch h2
      | nil =>
          cases ss with
          | nil => exact nomatch h1
          | cons e ss' =>
              have h1' : decl e :: ss'.map decl = [⟨lA, Vo, .bot, .top⟩] := h1
              obtain ⟨hd, htl⟩ := List.cons.inj h1'
              cases ss' with
              | cons _ _ => exact nomatch htl
              | nil =>
                  obtain ⟨A, V, L, U, c, d⟩ := e
                  have hd' : (⟨A, V, L, U⟩ : SDecl ((((t,x),x),x))) = ⟨lA, Vo, .bot, .top⟩ := hd
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := SDecl.mk.inj hd'
                  exact ⟨c, d, rfl⟩

/-- Annotated definitions that erase to the source definitions of the allocated literal are
`{ A = z.g.C }`. -/
theorem erase_forces {dsA : ADefs ((((t,x),x),x))}
    (h : dsA.erase = .cons .nil (.typ lA Vo)) : dsA = dsOA := by
  cases dsA with
  | nil => exact nomatch h
  | cons ds0 d0 =>
      have h' : Defs.cons ds0.erase d0.erase = .cons .nil (.typ lA Vo) := h
      obtain ⟨h1, h2⟩ := Defs.cons.inj h'
      cases ds0 with
      | cons _ _ => exact nomatch h1
      | nil =>
          cases d0 with
          | typ A U =>
              have h2' : Def.typ A U = .typ lA Vo := h2
              obtain ⟨rfl, rfl⟩ := Def.typ.inj h2'
              rfl
          | path _ _ _ => exact nomatch h2
          | lam _ _ _ _ => exact nomatch h2
          | new _ _ _ _ => exact nomatch h2

/-- **Every sealed annotation of the `let` with metadata of the source shape fails**: whatever
the two coercions of the seal, the certificate and the continuation, its re-skeleton over the
source `let` is backed by no table. -/
theorem sealed_form_fails {dsA : ADefs ((((t,x),x),x))} {M' : Meta ((t,x),x)}
    (Q : PEv ((((t,x),x),x))) (u' : ATm ((((t,x),x),x)))
    (hsh : shape M' = Msrc) (he : dsA.erase = .cons .nil (.typ lA Vo))
    (Ξ : SealTab (((t,x),x),x)) :
    ¬ ((ATm.lett (.valS (.rcd (.typ lA Vo Vo)) dsA M' Q) u').reskel
        (Rename.succ (k := .var)).lift
        (.lett (.val (.new (.rcd (.typ lA Vs Vs)) (.cons .nil (.typ lA Vs))))
          (.path (.var (.there .here))))).Backed Ξ := by
  obtain ⟨c, d, rfl⟩ := shape_forces hsh
  cases erase_forces he
  intro h
  have hok := h.1.2.1
  cases hok with
  | node hget _ _ _ _ =>
      have e := hget _ (List.mem_singleton.mpr rfl)
      cases e

/-! ## Another derivation and another annotation of the same premise -/

/-- **The same opened definitions have a derivation with no tree rule**: the `let` by `ty_let`
and the allocated literal by `ty_new_intro`.  So the sequent of the premise does not determine
whether its derivation has an interface tree. -/
def ctr_src_plain (G : Ctx (t,x)) (Δ : SCl (t,x)) :
    SDefs G Δ zg ((dk (t := t)).substPath zg) ((Tk (u := (t,x))).substPath zg) :=
  .ty_defs_cons (.ty_defs_one .ty_def_typ)
    (.ty_def_all (.ty_all_intro
      (.ty_let (U := .top) (.ty_new_intro (.ty_defs_one .ty_def_typ)) (.ty_var rfl))))
    rfl

/-- **The same opened definitions with the literal unsealed.** -/
abbrev ctrD2 : ADefs (t,x) :=
  .cons (.cons .nil (.typ lC .top))
    (.lam lf .top
      (.lett (.val (.new (.rcd (.typ lA Vo Vo)) dsOA) .id)
        (.path (.var (.there .here)) (.var (.there .here))))
      .id)

theorem ctrD2_typed (J : PRel (t,x)) (G : Ctx (t,x)) :
    DsTy J G zg ctrD2 ((Tk (u := (t,x))).substPath zg) :=
  .cons (.one .typ)
    (.lam (.lam (.lett (U := .top) (.val (.new (.one .typ)) .id) (.path .var rfl))) .id) rfl

theorem ctrD2_erase : (ctrD2 (t := t)).erase = dk.substPath zg := rfl

theorem ctrD2_backed (Ξ : SealTab (t,x)) : (ctrD2 (t := t)).Backed Ξ :=
  ⟨⟨trivial, trivial⟩, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩

theorem ctrD2_noS : defsNoS (ctrD2 (t := t)) := ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

/-- **Its re-skeleton is backed under the self.** -/
theorem ctrD2_reskel_backed (Ξ : SealTab (t,x)) :
    (ADefs.reskelSelf (dk (t := t)) ctrD2).Backed Ξ.lift :=
  reskelSelf_backed dk ctrD2 ctrD2_noS (ctrD2_backed Ξ)

/-- **The elaboration obligation of the pilot rule holds for this premise**, through the
unsealed annotation: in every context whose index evidence is the enclosing self at a type that
coerces into the declaration. -/
theorem ctr_clause_alt (G : Ctx (t,x)) (Δ : SCl (t,x)) :
    Clause G Δ (.var .here) (.trm lg (.defv (.new Tk dk))) (.trm lg (.mu Tk)) :=
  fun J _ _ _ hR hr hc hRp hcp =>
    pilot_def_noS rfl hR hr hc hRp hcp (ctrD2_typed J G) ctrD2_erase ctrD2_noS
      (fun Ξ _ => ctrD2_backed Ξ)

end OpenedPilot

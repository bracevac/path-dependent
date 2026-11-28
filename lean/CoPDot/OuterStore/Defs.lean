import OuterStore.Store

/-!
# What a typed store gives at each variable, in the current context (GDOT-41, new)

`GStoreTy` holds, for each entry, the premises of its allocation **in the context of that
allocation** and, for a literal, **under its self**.  A call happens later, in a larger context,
and reaches a function through the paths of the store.  This module transports the entries to
the current context and opens the stored literals at their locations.

**The opened form** (`DefOK`, `DefsOK`).  `DefsOK G Δ l ds T`: the definitions `ds`, already
opened at the path `l` of their literal, against the opened type `T`:

```text
{A = V} : {A : V..V}
G, x : U; Δ↑ ⊢G b : V                      ⟹   {m = λ(x : U) b} : {m : ∀(x : U) V}
DefsOK (l.b) ds[l.b] T[l.b]                 ⟹   {b = ν(w : T) ds} : {b : μ(w. T)}
{b = q} : {b : q.type}
```

A stored literal is always in opened form here, at the path where lookup opens it.  A method
holds **the typing of its body under its declared parameter type at its declared result type**.

**The isolated restriction** (`gplainDefs`, `fplainDefs`, `GStoreTy.plain`).  The accepted rule
`ty_def_all` takes a typing of the function value `λ(x : S) b` at the declared type
`∀(x : U) V`, and that typing may end in subsumptions.  The opened form needs the body under `U`
at `V`.  **When the value is typed by its introduction rule alone**, `U` is `S` and the premise
of that rule is the body typing.  `gplainDefs` says exactly this of every method definition of a
derivation, through opened and fresh-self premises, and `GStoreTy.plain` says it of every
literal entry of a store.  It restricts **how a method was typed at its allocation**, not what
it does.  For a method typed through subsumption, the body typing at the declared type is not a
premise of the derivation; to obtain it is to invert a comparison between two function types,
which this project does not prove (`OuterStore/Canon.lean`).  A function value bound by a `let`
has no such condition: `GStoreTy.lam` holds its body typing, and `valInv` moves the subsumptions
above its introduction onto the continuation.

**From the allocation premises to the opened form** (`gconvDefs`, `fconvDefs`): by recursion on
the derivation.  The opened rule is already in opened form.  A premise under a fresh self is
converted under that self and then **substituted at the path of the literal** (`DefsOK.subst`,
from the accepted substitution theorem), the path being typed at the recursive type by the
declaration of the enclosing literal.

**`StoreOK`** (`storeOK`): for every variable of a typed plain store, in the **current** context
and claims: a function has its precise function type and its body typed under its parameter; a
literal has its precise recursive type and its definitions in opened form at the variable.  The
older entries are weakened past every later allocation, with the claims that the allocation adds;
the precise self of a literal becomes its allocation variable.
-/

namespace OuterStore

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl)
open SealSource
open SrcSubst (ClSub)
open TermSubst (hasnt_label_subst)
open RelBounds (open_lift)
open OpenedRec
open OpenedAlloc
open AllocSubst

/-! ## Weakening under a parameter -/

/-- **Weakening of a body under its parameter**, past a variable below the parameter. -/
def gweakenUnder {s : Sig} {G : Ctx s} {Δ : SCl s} (W : Ty s)
    (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) {S : Ty s} {e : Tm (s,x)}
    {U : Ty (s,x)} (d : GTy (G.cons S) Δ.lift e U) :
    GTy ((G.cons W).cons S.weaken) (Δ.cons N).lift
      (e.rename (Rename.succ (k := .var)).lift) (U.rename (Rename.succ (k := .var)).lift) := by
  have h := sb_gty d wkS.lift ((gctx_wk G W (Δ.cons N)).cons S) (clSub_wk Δ N).lift
  rw [ty_wk, PathSubst.lift_ofRename, PDot.Source.Tm.subst_ofRename,
    PDot.Source.Ty.subst_ofRename] at h
  exact h

/-! ## The opened form -/

mutual
/-- A definition of a literal at the path `l`, opened at `l`. -/
inductive DefOK : {s : Sig} → Ctx s → SCl s → Path s → Def s → Dec s → Prop where
  | typ {s : Sig} {G : Ctx s} {Δ : SCl s} {l : Path s} {A : Label} {V : Ty s} :
      DefOK G Δ l (.typ A V) (.typ A V V)
  /-- A method: its body under the declared parameter type, at the declared result type. -/
  | lam {s : Sig} {G : Ctx s} {Δ : SCl s} {l : Path s} {m : Label} {U : Ty s} {b : Tm (s,x)}
      {V : Ty (s,x)} :
      Nonempty (GTy (G.cons U) Δ.lift b V) →
      DefOK G Δ l (.trm m (.defv (.lam U b))) (.trm m (.all U V))
  /-- A stored literal: its definitions opened at its own path. -/
  | new {s : Sig} {G : Ctx s} {Δ : SCl s} {l : Path s} {b : Label} {T : Ty (s,x)}
      {ds : Defs (s,x)} :
      DefsOK G Δ (l.sel b) (ds.substPath (l.sel b)) (T.substPath (l.sel b)) →
      DefOK G Δ l (.trm b (.defv (.new T ds))) (.trm b (.mu T))
  | path {s : Sig} {G : Ctx s} {Δ : SCl s} {l : Path s} {b : Label} {q : Path s} :
      DefOK G Δ l (.trm b (.defp q)) (.trm b (.sngl q))
/-- The definitions of a literal at the path `l`, opened at `l`. -/
inductive DefsOK : {s : Sig} → Ctx s → SCl s → Path s → Defs s → Ty s → Prop where
  | one {s : Sig} {G : Ctx s} {Δ : SCl s} {l : Path s} {d : Def s} {D : Dec s} :
      DefOK G Δ l d D → DefsOK G Δ l (.cons .nil d) (.rcd D)
  | cons {s : Sig} {G : Ctx s} {Δ : SCl s} {l : Path s} {ds : Defs s} {T : Ty s} {d : Def s}
      {D : Dec s} :
      DefsOK G Δ l ds T → DefOK G Δ l d D → ds.hasnt d.label →
      DefsOK G Δ l (.cons ds d) (.and T (.rcd D))
end

/-! ## The opened form along a substitution -/

mutual
/-- **A definition in opened form, along a path substitution.** -/
theorem DefOK.subst {s : Sig} {G₁ : Ctx s} {Δ₁ : SCl s} : {l : Path s} → {d : Def s} →
    {D : Dec s} → DefOK G₁ Δ₁ l d D → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} →
    {Δ₂ : SCl t} → GCtxSub σ G₁ G₂ Δ₂ → ClSub σ Δ₁ Δ₂ →
    DefOK G₂ Δ₂ (l.subst σ) (d.subst σ) (D.subst σ)
  | _, _, _, .typ, _, _, _, _, _, _ => .typ
  | _, _, _, .lam ⟨d⟩, _, σ, _, _, hG, hΔ =>
      .lam ⟨sb_gty d σ.lift (hG.cons _) hΔ.lift⟩
  | _, _, _, .new h, _, σ, _, _, hG, hΔ => by
      have h' := DefsOK.subst h σ hG hΔ
      rw [PDot.Source.Defs.substPath_subst, PDot.Source.Ty.substPath_subst] at h'
      exact .new h'
  | _, _, _, .path, _, _, _, _, _, _ => .path
/-- **Definitions in opened form, along a path substitution.** -/
theorem DefsOK.subst {s : Sig} {G₁ : Ctx s} {Δ₁ : SCl s} : {l : Path s} → {ds : Defs s} →
    {T : Ty s} → DefsOK G₁ Δ₁ l ds T → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} →
    {Δ₂ : SCl t} → GCtxSub σ G₁ G₂ Δ₂ → ClSub σ Δ₁ Δ₂ →
    DefsOK G₂ Δ₂ (l.subst σ) (ds.subst σ) (T.subst σ)
  | _, _, _, .one h, _, σ, _, _, hG, hΔ => .one (DefOK.subst h σ hG hΔ)
  | _, _, _, .cons h₁ h₂ hn, _, σ, _, _, hG, hΔ =>
      .cons (DefsOK.subst h₁ σ hG hΔ) (DefOK.subst h₂ σ hG hΔ) (hasnt_label_subst hn σ)
end

/-! ## Plain method definitions -/

/-- A fragment typing that is the introduction rule of a function value. -/
def fisIntro {s : Sig} {G : Ctx s} {Δ : SCl s} {e : Tm s} {W : Ty s} : FTy G Δ e W → Prop
  | .ty_all_intro _ => True
  | _ => False

/-- An outer typing that is the introduction rule of a function value. -/
def gisIntro {s : Sig} {G : Ctx s} {Δ : SCl s} {e : Tm s} {W : Ty s} : GTy G Δ e W → Prop
  | .ty_all_intro _ => True
  | _ => False

mutual
/-- **Every method of a fragment definition is typed by the introduction rule alone.** -/
def fplainDef : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {r : Path s} → {dd : Def s} →
    {D : Dec s} → FDef G Δ r dd D → Prop
  | _, _, _, _, _, _, .ty_def_typ => True
  | _, _, _, _, _, _, .ty_def_all h => fisIntro h
  | _, _, _, _, _, _, .ty_def_open _ d => fplainDefs d
  | _, _, _, _, _, _, .ty_def_path _ => True
  | _, _, _, _, _, _, .ty_def_new_fresh _ d => fplainDefs d
def fplainDefs : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {r : Path s} → {ds : Defs s} →
    {T : Ty s} → FDefs G Δ r ds T → Prop
  | _, _, _, _, _, _, .ty_defs_one d => fplainDef d
  | _, _, _, _, _, _, .ty_defs_cons d₁ d₂ _ => fplainDefs d₁ ∧ fplainDef d₂
end

mutual
/-- **Every method of an outer definition is typed by the introduction rule alone**, through
its opened premises (in the fragment) and its fresh-self premises. -/
def gplainDef : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {r : Path s} → {dd : Def s} →
    {D : Dec s} → GDef G Δ r dd D → Prop
  | _, _, _, _, _, _, .ty_def_typ => True
  | _, _, _, _, _, _, .ty_def_all h => gisIntro h
  | _, _, _, _, _, _, .ty_def_open _ d => fplainDefs d
  | _, _, _, _, _, _, .ty_def_path _ => True
  | _, _, _, _, _, _, .ty_def_new_fresh _ d => gplainDefs d
def gplainDefs : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {r : Path s} → {ds : Defs s} →
    {T : Ty s} → GDefs G Δ r ds T → Prop
  | _, _, _, _, _, _, .ty_defs_one d => gplainDef d
  | _, _, _, _, _, _, .ty_defs_cons d₁ d₂ _ => gplainDefs d₁ ∧ gplainDef d₂
end

/-- **A typed store whose literal entries have plain method definitions.**  A function entry has
no condition. -/
def GStoreTy.plain : {s : Sig} → {γ : Store s} → {G : Ctx s} → {Δ : SCl s} → GStoreTy γ G Δ →
    Prop
  | _, _, _, _, .nil => True
  | _, _, _, _, .lam h _ => h.plain
  | _, _, _, _, .new _ h dd _ => h.plain ∧ gplainDefs dd

/-! ## From the allocation premises to the opened form -/

/-- The method of a plain fragment definition. -/
theorem fmethod {s : Sig} {G : Ctx s} {Δ : SCl s} {l : Path s} {m : Label} {S U : Ty s}
    {b : Tm (s,x)} {V : Ty (s,x)} (h : FTy G Δ (.val (.lam S b)) (.all U V))
    (hi : fisIntro h) : DefOK G Δ l (.trm m (.defv (.lam S b))) (.trm m (.all U V)) :=
  match h, hi with
  | .ty_all_intro d, _ => .lam ⟨ginc d⟩
  | .ty_sub _ _, hi => hi.elim

/-- The method of a plain outer definition. -/
theorem gmethod {s : Sig} {G : Ctx s} {Δ : SCl s} {l : Path s} {m : Label} {S U : Ty s}
    {b : Tm (s,x)} {V : Ty (s,x)} (h : GTy G Δ (.val (.lam S b)) (.all U V))
    (hi : gisIntro h) : DefOK G Δ l (.trm m (.defv (.lam S b))) (.trm m (.all U V)) :=
  match h, hi with
  | .ty_all_intro d, _ => .lam ⟨d⟩
  | .ty_sub _ _, hi => hi.elim

/-- **A definition list under a fresh self, opened at a path of the recursive type.** -/
theorem DefsOK.openAt {s : Sig} {G : Ctx s} {Δ : SCl s} {T : Ty (s,x)} {ds : Defs (s,x)}
    {p : Path s} (h : DefsOK (G.consSelf T) Δ.lift (.var .here) ds T)
    (hp : GTy G Δ (.path p) (T.substPath p)) :
    DefsOK G Δ p (ds.substPath p) (T.substPath p) :=
  DefsOK.subst h (PathSubst.one p) (GCtxSub.one_self hp) (ClSub.one Δ p)

mutual
/-- **A plain fragment definition, in opened form.**  The path is at the declaration. -/
theorem fconvDef : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {r : Path s} → {dd : Def s} →
    {D : Dec s} → (d : FDef G Δ r dd D) → fplainDef d → GTy G Δ (.path r) (.rcd D) →
    DefOK G Δ r dd D
  | _, _, _, _, _, _, .ty_def_typ, _, _ => .typ
  | _, _, _, _, _, _, .ty_def_all h, hp, _ => fmethod h hp
  | _, _, _, _, _, _, .ty_def_open _ d, hp, hr =>
      .new (fconvDefs d hp (.ty_rec_elim (.ty_new_elim hr)))
  | _, _, _, _, _, _, .ty_def_path _, _, _ => .path
  | _, _, _, _, _, _, .ty_def_new_fresh _ d, hp, hr =>
      .new (DefsOK.openAt (fconvDefs d hp (.ty_var rfl)) (.ty_rec_elim (.ty_new_elim hr)))
/-- **A plain fragment definition list, in opened form.** -/
theorem fconvDefs : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {r : Path s} → {ds : Defs s} →
    {T : Ty s} → (d : FDefs G Δ r ds T) → fplainDefs d → GTy G Δ (.path r) T →
    DefsOK G Δ r ds T
  | _, _, _, _, _, _, .ty_defs_one d, hp, hr => .one (fconvDef d hp hr)
  | _, _, _, _, _, _, .ty_defs_cons d₁ d₂ hn, hp, hr =>
      .cons (fconvDefs d₁ hp.1 (.ty_sub hr .subtyp_and11))
        (fconvDef d₂ hp.2 (.ty_sub hr .subtyp_and12)) hn
end

mutual
/-- **A plain outer definition, in opened form.** -/
theorem gconvDef : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {r : Path s} → {dd : Def s} →
    {D : Dec s} → (d : GDef G Δ r dd D) → gplainDef d → GTy G Δ (.path r) (.rcd D) →
    DefOK G Δ r dd D
  | _, _, _, _, _, _, .ty_def_typ, _, _ => .typ
  | _, _, _, _, _, _, .ty_def_all h, hp, _ => gmethod h hp
  | _, _, _, _, _, _, .ty_def_open _ d, hp, hr =>
      .new (fconvDefs d hp (.ty_rec_elim (.ty_new_elim hr)))
  | _, _, _, _, _, _, .ty_def_path _, _, _ => .path
  | _, _, _, _, _, _, .ty_def_new_fresh _ d, hp, hr =>
      .new (DefsOK.openAt (gconvDefs d hp (.ty_var rfl)) (.ty_rec_elim (.ty_new_elim hr)))
/-- **A plain outer definition list, in opened form.** -/
theorem gconvDefs : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {r : Path s} → {ds : Defs s} →
    {T : Ty s} → (d : GDefs G Δ r ds T) → gplainDefs d → GTy G Δ (.path r) T →
    DefsOK G Δ r ds T
  | _, _, _, _, _, _, .ty_defs_one d, hp, hr => .one (gconvDef d hp hr)
  | _, _, _, _, _, _, .ty_defs_cons d₁ d₂ hn, hp, hr =>
      .cons (gconvDefs d₁ hp.1 (.ty_sub hr .subtyp_and11))
        (gconvDef d₂ hp.2 (.ty_sub hr .subtyp_and12)) hn
end

/-! ## Every variable of a typed store, in the current context -/

/-- **What the current context knows of every variable of the store.**  A function: its precise
function type, and its body under its parameter.  A literal: its precise recursive type, and its
definitions in opened form at the variable. -/
def StoreOK {s : Sig} (γ : Store s) (G : Ctx s) (Δ : SCl s) : Prop :=
  ∀ y : BVar s .var,
    (∀ S t, γ.get y = .lam S t →
      ∃ U, G.lookup y = .all S U ∧ Nonempty (GTy (G.cons S) Δ.lift t U)) ∧
    (∀ T ds, γ.get y = .new T ds →
      G.lookup y = .mu T ∧
        DefsOK G Δ (.var y) (ds.substPath (.var y)) (T.substPath (.var y)))

/-- A definition list renamed under its self and opened at the allocation variable. -/
theorem defs_open_lift {s : Sig} (ds : Defs (s,x)) :
    (ds.rename (Rename.succ (k := .var)).lift).substPath (.var .here) = ds := by
  have h : (PathSubst.ofRename (Rename.succ (k := .var) (s := s)).lift).comp
      (PathSubst.one (Path.var .here)) = PathSubst.ofRename Rename.id := by
    apply PathSubst.funext'
    intro y
    cases y with
    | here => rfl
    | there y' => rfl
  rw [Defs.substPath, ← PDot.Source.Defs.subst_ofRename, PDot.Source.Defs.subst_subst, h,
    PDot.Source.Defs.subst_ofRename, PDot.Source.Defs.rename_id]

/-- One more allocation: the facts of an older variable, weakened. -/
theorem storeOK_there {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} (h : StoreOK γ G Δ)
    (v : Val s) (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    (y : BVar s .var) :
    (∀ S t, (γ.cons v).get (.there y) = .lam S t →
      ∃ U, (G.cons W).lookup (.there y) = .all S U ∧
        Nonempty (GTy ((G.cons W).cons S) (Δ.cons N).lift t U)) ∧
    (∀ T ds, (γ.cons v).get (.there y) = .new T ds →
      (G.cons W).lookup (.there y) = .mu T ∧
        DefsOK (G.cons W) (Δ.cons N) (.var (.there y)) (ds.substPath (.var (.there y)))
          (T.substPath (.var (.there y)))) := by
  constructor
  · intro S t e
    cases hv : γ.get y with
    | new T₀ ds₀ =>
        have e' : (Val.new T₀ ds₀).weaken = .lam S t := by rw [← hv]; exact e
        cases e'
    | lam S₀ t₀ =>
        have e' : (Val.lam S₀ t₀).weaken = .lam S t := by rw [← hv]; exact e
        cases e'
        obtain ⟨U₀, hl, ⟨d⟩⟩ := (h y).1 S₀ t₀ hv
        refine ⟨U₀.rename (Rename.succ (k := .var)).lift, ?_, ⟨gweakenUnder W N d⟩⟩
        show (G.lookup y).weaken = _
        rw [hl]
        rfl
  · intro T ds e
    cases hv : γ.get y with
    | lam S₀ t₀ =>
        have e' : (Val.lam S₀ t₀).weaken = .new T ds := by rw [← hv]; exact e
        cases e'
    | new T₀ ds₀ =>
        have e' : (Val.new T₀ ds₀).weaken = .new T ds := by rw [← hv]; exact e
        cases e'
        obtain ⟨hl, hd⟩ := (h y).2 T₀ ds₀ hv
        refine ⟨?_, ?_⟩
        · show (G.lookup y).weaken = _
          rw [hl]
          rfl
        · have hd' := DefsOK.subst hd wkS (gctx_wk G W (Δ.cons N)) (clSub_wk Δ N)
          rw [PDot.Source.Defs.substPath_subst, PDot.Source.Ty.substPath_subst,
            PathSubst.lift_ofRename, PDot.Source.Defs.subst_ofRename,
            PDot.Source.Ty.subst_ofRename] at hd'
          exact hd'

/-- The newest variable, a function. -/
theorem storeOK_lam {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {S : Ty s} {t : Tm (s,x)}
    {U : Ty (s,x)} (d : GTy (G.cons S) Δ.lift t U) :
    (∀ S' t', (γ.cons (.lam S t)).get .here = .lam S' t' →
      ∃ U', (G.cons (.all S U)).lookup .here = .all S' U' ∧
        Nonempty (GTy ((G.cons (.all S U)).cons S') (Δ.lift).lift t' U')) ∧
    (∀ T' ds', (γ.cons (.lam S t)).get .here = .new T' ds' →
      (G.cons (.all S U)).lookup .here = .mu T' ∧
        DefsOK (G.cons (.all S U)) Δ.lift (.var .here) (ds'.substPath (.var .here))
          (T'.substPath (.var .here))) := by
  constructor
  · intro S' t' e
    have e' : (Val.lam S t).weaken = .lam S' t' := e
    cases e'
    exact ⟨U.rename (Rename.succ (k := .var)).lift, rfl,
      ⟨gweakenUnder (.all S U) (fun _ _ => none) d⟩⟩
  · intro T' ds' e
    have e' : (Val.lam S t).weaken = .new T' ds' := e
    cases e'

/-- The newest variable, a literal with plain methods. -/
theorem storeOK_new {s : Sig} {γ : Store s} {G : Ctx s} {Δ' : SCl (s,x)} {T : Ty (s,x)}
    {ds : Defs (s,x)} (dd : GDefs (G.consSelf T) Δ' (.var .here) ds T) (hp : gplainDefs dd) :
    (∀ S' t', (γ.cons (.new T ds)).get .here = .lam S' t' →
      ∃ U', (G.cons (.mu T)).lookup .here = .all S' U' ∧
        Nonempty (GTy ((G.cons (.mu T)).cons S') Δ'.lift t' U')) ∧
    (∀ T' ds', (γ.cons (.new T ds)).get .here = .new T' ds' →
      (G.cons (.mu T)).lookup .here = .mu T' ∧
        DefsOK (G.cons (.mu T)) Δ' (.var .here) (ds'.substPath (.var .here))
          (T'.substPath (.var .here))) := by
  constructor
  · intro S' t' e
    have e' : (Val.new T ds).weaken = .lam S' t' := e
    cases e'
  · intro T' ds' e
    have e' : (Val.new T ds).weaken = .new T' ds' := e
    cases e'
    refine ⟨rfl, ?_⟩
    have h₁ := gconvDefs dd hp (.ty_var rfl)
    have h₂ := DefsOK.subst h₁ idS (gctx_selfVar G T Δ') (clSub_id Δ')
    rw [defs_id, ty_id] at h₂
    rw [defs_open_lift, open_lift]
    exact h₂

/-- **Every variable of a typed plain store, in the current context and claims.** -/
theorem storeOK : {s : Sig} → {γ : Store s} → {G : Ctx s} → {Δ : SCl s} →
    (hγ : GStoreTy γ G Δ) → hγ.plain → StoreOK γ G Δ
  | _, _, _, _, .nil, _ => fun y => nomatch y
  | _, _, _, _, .lam hγ d, hp => fun y =>
      match y with
      | .here => storeOK_lam d
      | .there y' => storeOK_there (storeOK hγ hp) _ _ _ y'
  | _, _, _, _, .new _ hγ dd _, hp => fun y =>
      match y with
      | .here => storeOK_new dd hp.2
      | .there y' => storeOK_there (storeOK hγ hp.1) _ _ _ y'

end OuterStore

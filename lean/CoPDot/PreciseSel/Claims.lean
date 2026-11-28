import PreciseSel.Meaning

/-!
# Claims are compatible with the definitions they claim about (GDOT-42, new)

A witness of `Mn q p.A` may come from the lower bound `L` of a claim `p.A : L..U`.  The precise
projection `p.A <: V`, for the definition `A = V` of the store, then needs `Mn q V` from
`Mn q L`.  This module derives it **from the tree that introduced the claim**.

**`ClaimOK γ G Δ l A L U`**: the store defines the member `A` at `l` as some `V`
(`MemDef γ l A V`), and

```text
Mn q L  ⟹  Mn q V          (compatibility of the lower bound)
Mn q V  ⟹  Mn q U          (the upper bound)
```

for every path `q`.  Both come from the two justification derivations `L <: V` and `V <: U` of
the node of the tree, which the accepted `TreeTy` holds, by **soundness of justification mode
for `Mn`** (`jsub_sound`).

**Where an older upper bound is used.**  A justification derivation may fetch a claim at a path
rooted **below the allocation** (`JPath.claim`) and project its upper bound (`JSub.sel1`), also
inside the justification of a **lower** bound.  `jsub_sound` takes, as a hypothesis, the upper
half of `ClaimOK` for the claims at such older paths, and uses it exactly at `JSub.sel1`.  At
the **current** allocation the mode has only the lower injection `JSub.inj`, with no test on
the root; it is the rule `Mn.selClaim` and uses no hypothesis.  So the induction is on the
chronology of the store: the claims of an allocation are checked with the upper bounds of the
older claims already established, and never with their own.

**The induction is over all later stores** (`ClaimsOK`, `Ext`).  The meaning quantifies over
the paths of the current store, and a claim is used long after its allocation.  So the
statement proved at an allocation is: *for every later store and claim environment, reached by
a renaming `ρ` under which lookup steps and claims persist (`Ext`), `ClaimOK` holds of the
renamed claim.*  One more allocation composes the renaming (`Ext.older`, from the weakening of
a lookup step, `lstep_weaken`); the current store is the case of the identity (`claims_ok`).
The justification derivations are **not** transported: `jsub_sound` reads them where they are
and interprets their types under `ρ`.

**The supported class, stated.**

* **Root declarations only** (`GStoreTy.rootTrees`): every tree of the store has no child.  A
  claim is then at a variable.  Nested claims are not treated.
* **A class of justification derivations** (`jOK`, `GStoreTy.jtrees`): top, bottom,
  reflexivity, transitivity, intersections, fields, type declarations, the lower injection
  `inj` at any claim, and `sel2` and `sel1` whose path premise is the fetch of a claim
  (`JPath.claim`, at an older root).  **Excluded**: the two singleton replacement rules, and
  `sel2`/`sel1` at a path premise that is not a direct fetch.  **The two premises of a
  comparison of type declarations (`JSub.typ`) are not inspected**: a type declaration is opaque
  in `Mn`, so nothing below that rule is read and nothing there is excluded.  The accepted
  justification mode is unchanged; this is a predicate on its derivations.

**Precise projection** (`mn_sel_elim`): in a store whose claims are all `ClaimOK`, a witness of
`Mn q p.A` gives `Mn q V` for the definition `V` of the member.  **A claimed upper bound**
(`mn_sel_upper`): it gives `Mn q U` for a claim `p.A : L..U`.
-/

namespace PreciseSel

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl LStep Lookups)
open SealSource
open SrcWeaken (ClRen cons_at_old cons_at_new)
open SrcSubst (clRen_id)
open TermWeaken (get_rename)
open SubstBoundary (unweaken_some unweaken_none_root)
open RelBounds (open_lift)
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore

/-! ## Lookup steps in a larger store -/

/-- A right-hand side opened at a path and weakened. -/
theorem rhs_substPath_weaken {s : Sig} (r : Rhs (s,x)) (p : Path s) :
    (r.substPath p).weaken
      = (r.rename (Rename.succ (k := .var)).lift).substPath (p.weaken (k := .var)) := by
  rw [Rhs.weaken, ← PDot.Source.Rhs.subst_ofRename, PDot.Source.Rhs.substPath_subst,
    PathSubst.lift_ofRename, PDot.Source.Rhs.subst_ofRename, Path.subst_ofRename]
  rfl

/-- **A lookup step persists in the store with one more entry**, weakened. -/
theorem lstep_weaken {s : Sig} {γ : Store s} (v : Val s) {r r' : Rhs s} (h : LStep γ r r') :
    LStep (γ.cons v) r.weaken r'.weaken := by
  induction h with
  | lookup_var => exact LStep.lookup_var
  | lookup_sel_p _ ih => exact LStep.lookup_sel_p ih
  | lookup_sel_v _ hg ih =>
      exact LStep.sel_v ih (get_rename hg _) (rhs_substPath_weaken _ _).symm

/-! ## Later stores -/

/-- **A later store and claim environment**, reached by a renaming: lookup steps persist, and
claims are found at the renamed paths with the renamed bounds. -/
structure Ext {s₀ s : Sig} (ρ : Rename s₀ s) (γ₀ : Store s₀) (Δ₀ : SCl s₀) (γ : Store s)
    (Δ : SCl s) : Prop where
  step : ∀ {r r' : Rhs s₀}, LStep γ₀ r r' → LStep γ (r.rename ρ) (r'.rename ρ)
  cl : ClRen ρ Δ₀ Δ

/-- The store itself. -/
theorem Ext.refl {s : Sig} (γ : Store s) (Δ : SCl s) : Ext Rename.id γ Δ γ Δ :=
  ⟨fun h => by
      rw [PDot.Source.Rhs.rename_id, PDot.Source.Rhs.rename_id]
      exact h,
    clRen_id Δ⟩

/-- **Later than a store with one more entry is later than the store.** -/
theorem Ext.older {s₀ s : Sig} {γ₀ : Store s₀} {Δ₀ : SCl s₀} {v : Val s₀}
    {N : Path (s₀,x) → Label → Option (Ty (s₀,x) × Ty (s₀,x))} {ρ : Rename (s₀,x) s}
    {γ : Store s} {Δ : SCl s} (h : Ext ρ (γ₀.cons v) (Δ₀.cons N) γ Δ) :
    Ext ((Rename.succ (k := .var)).comp ρ) γ₀ Δ₀ γ Δ :=
  ⟨fun hs => by
      have h' := h.step (lstep_weaken v hs)
      rw [Rhs.weaken, Rhs.weaken, PDot.Source.Rhs.rename_rename,
        PDot.Source.Rhs.rename_rename] at h'
      exact h',
    fun p A L U hc => by
      have h₂ := h.cl _ _ _ _ (ClRen.succ_cons Δ₀ N p A L U hc)
      rw [Path.rename_comp, PDot.Source.Ty.rename_rename, PDot.Source.Ty.rename_rename] at h₂
      exact h₂⟩

/-- **The definition of a member persists**, renamed. -/
theorem MemDef.ext {s₀ s : Sig} {ρ : Rename s₀ s} {γ₀ : Store s₀} {Δ₀ : SCl s₀} {γ : Store s}
    {Δ : SCl s} (hx : Ext ρ γ₀ Δ₀ γ Δ) {p : Path s₀} {A : Label} {V : Ty s₀} :
    MemDef γ₀ p A V → MemDef γ (p.rename ρ) A (V.rename ρ)
  | ⟨T, ds, V₀, h, hg, e⟩ =>
      ⟨T.rename ρ.lift, ds.rename ρ.lift, V₀.rename ρ.lift, hx.step h, get_rename hg _, by
        rw [e]
        exact CoPDotStore.Ty.substPath_rename V₀ p ρ⟩

/-! ## What a checked claim gives -/

/-- **A claim that fits the store**: the member is defined, its definition has every path that
the lower bound has, and the upper bound has every path that the definition has. -/
def ClaimOK {s : Sig} (γ : Store s) (G : Ctx s) (Δ : SCl s) (l : Path s) (A : Label)
    (L U : Ty s) : Prop :=
  ∃ V : Ty s, MemDef γ l A V ∧ (∀ q, Mn γ G Δ q L → Mn γ G Δ q V) ∧
    (∀ q, Mn γ G Δ q V → Mn γ G Δ q U)

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {p q : Path s} {A : Label}

/-- **Precise projection.**  When every claim at the member fits the store, a witness of the
selection gives a witness of the definition of the member. -/
theorem mn_sel_elim (hcl : ∀ L U, Δ p A = some (L, U) → ClaimOK γ G Δ p A L U) {V : Ty s}
    (hm : MemDef γ p A V) (h : Mn γ G Δ q (.sel p A)) : Mn γ G Δ q V := by
  cases h with
  | selDef hm' h' => exact MemDef.unique hm' hm ▸ h'
  | selClaim hc h' =>
      obtain ⟨V', hm', lo, _⟩ := hcl _ _ hc
      exact MemDef.unique hm' hm ▸ lo q h'

/-- **A claimed upper bound.**  A witness of the selection gives a witness of the upper bound of
a claim that fits the store. -/
theorem mn_sel_upper {L U : Ty s} (hc : Δ p A = some (L, U)) (hok : ClaimOK γ G Δ p A L U)
    (h : Mn γ G Δ q (.sel p A)) : Mn γ G Δ q U := by
  obtain ⟨V, hm, lo, up⟩ := hok
  cases h with
  | selDef hm' h' => exact up q (MemDef.unique hm' hm ▸ h')
  | selClaim hc' h' =>
      rw [hc] at hc'
      cases hc'
      exact up q (lo q h')

end

/-! ## The class of justification derivations -/

/-- A path typing in justification mode that is the fetch of a claim. -/
def jIsClaim {n : Nat} {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s} {W : Ty s} :
    JPath n G Δ p W → Prop
  | .claim _ _ => True
  | _ => False

/-- The fetch of a claim: the claim, and its root below the allocation. -/
theorem jclaim_inv {n : Nat} {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s} {W : Ty s}
    (d : JPath n G Δ p W) (hd : jIsClaim d) (A : Label) (S T : Ty s)
    (e : W = .rcd (.typ A S T)) : Δ p A = some (S, T) ∧ level p.root < n := by
  cases d with
  | claim h hlt =>
      cases e
      exact ⟨h, hlt⟩
  | _ => exact hd.elim

/-- **The supported justification derivations.**  The two singleton replacement rules are
excluded, and a projection or injection through a path typing is admitted when that typing is
the fetch of a claim. -/
def jOK {n : Nat} : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {S U : Ty s} → JSub n G Δ S U → Prop
  | _, _, _, _, _, .top => True
  | _, _, _, _, _, .bot => True
  | _, _, _, _, _, .refl => True
  | _, _, _, _, _, .trans c₁ c₂ => jOK c₁ ∧ jOK c₂
  | _, _, _, _, _, .and11 => True
  | _, _, _, _, _, .and12 => True
  | _, _, _, _, _, .and2 c₁ c₂ => jOK c₁ ∧ jOK c₂
  | _, _, _, _, _, .fld c => jOK c
  | _, _, _, _, _, .typ _ _ => True
  | _, _, _, _, _, .sngl_pq _ _ _ => False
  | _, _, _, _, _, .sngl_qp _ _ _ => False
  | _, _, _, _, _, .sel2 d => jIsClaim d
  | _, _, _, _, _, .sel1 d _ => jIsClaim d
  | _, _, _, _, _, .inj _ => True

section
variable {n : Nat} {s : Sig} {G : Ctx s} {Δ : SCl s}

theorem jOK_trans {S T U : Ty s} {c₁ : JSub n G Δ S T} {c₂ : JSub n G Δ T U} :
    jOK (.trans c₁ c₂) ↔ jOK c₁ ∧ jOK c₂ := by
  rw [jOK]

theorem jOK_and2 {S T U : Ty s} {c₁ : JSub n G Δ S T} {c₂ : JSub n G Δ S U} :
    jOK (.and2 c₁ c₂) ↔ jOK c₁ ∧ jOK c₂ := by
  rw [jOK]

theorem jOK_fld {a : Label} {T U : Ty s} {c : JSub n G Δ T U} :
    jOK (.fld (a := a) c) ↔ jOK c := by
  rw [jOK]

theorem jOK_sngl_pq {p q : Path s} {U T T' : Ty s} {d₁ : JPath n G Δ p (.sngl q)}
    {d₂ : JPath n G Δ q U} {r : Repl p q T T'} : ¬ jOK (.sngl_pq d₁ d₂ r) := by
  rw [jOK]
  exact id

theorem jOK_sngl_qp {p q : Path s} {U T T' : Ty s} {d₁ : JPath n G Δ p (.sngl q)}
    {d₂ : JPath n G Δ q U} {r : Repl q p T T'} : ¬ jOK (.sngl_qp d₁ d₂ r) := by
  rw [jOK]
  exact id

theorem jOK_sel2 {p : Path s} {A : Label} {S T : Ty s}
    {d : JPath n G Δ p (.rcd (.typ A S T))} : jOK (.sel2 d) ↔ jIsClaim d := by
  rw [jOK]

theorem jOK_sel1 {p : Path s} {A : Label} {S T : Ty s}
    {d : JPath n G Δ p (.rcd (.typ A S T))} {h : level p.root < n} :
    jOK (.sel1 d h) ↔ jIsClaim d := by
  rw [jOK]

end

/-- **Soundness of justification mode for the meaning**, in every later store.  The derivation
is read where it is; its types are interpreted under the renaming.  The hypothesis `hold` is the
upper bound of every claim at a path rooted below the allocation; it is used at `sel1` only. -/
theorem jsub_sound {n : Nat} : {s₁ : Sig} → {G₁ : Ctx s₁} → {Δ₁ : SCl s₁} → {S U : Ty s₁} →
    (c : JSub n G₁ Δ₁ S U) → jOK c → {s : Sig} → {ρ : Rename s₁ s} → {γ₁ : Store s₁} →
    {γ : Store s} → {G : Ctx s} → {Δ : SCl s} → Ext ρ γ₁ Δ₁ γ Δ →
    (∀ (l : Path s₁) (A : Label) (L U' : Ty s₁), Δ₁ l A = some (L, U') → level l.root < n →
      ∀ q : Path s, Mn γ G Δ q (.sel (l.rename ρ) A) → Mn γ G Δ q (U'.rename ρ)) →
    ∀ q : Path s, Mn γ G Δ q (S.rename ρ) → Mn γ G Δ q (U.rename ρ)
  | _, _, _, _, _, .top, _, _, _, _, _, _, _, _, _, _, _ => .top
  | _, _, _, _, _, .bot, _, _, _, _, _, _, _, _, _, q, h => by
      have h' : Mn _ _ _ q .bot := h
      cases h'
  | _, _, _, _, _, .refl, _, _, _, _, _, _, _, _, _, _, h => h
  | _, _, _, _, _, .trans c₁ c₂, hc, _, _, _, _, _, _, hx, hold, q, h =>
      jsub_sound c₂ (jOK_trans.mp hc).2 hx hold q
        (jsub_sound c₁ (jOK_trans.mp hc).1 hx hold q h)
  | _, _, _, _, _, .and11, _, _, _, _, _, _, _, _, _, q, h => by
      have h' : Mn _ _ _ q (.and _ _) := h
      cases h' with
      | and h₁ _ => exact h₁
  | _, _, _, _, _, .and12, _, _, _, _, _, _, _, _, _, q, h => by
      have h' : Mn _ _ _ q (.and _ _) := h
      cases h' with
      | and _ h₂ => exact h₂
  | _, _, _, _, _, .and2 c₁ c₂, hc, _, _, _, _, _, _, hx, hold, q, h =>
      .and (jsub_sound c₁ (jOK_and2.mp hc).1 hx hold q h)
        (jsub_sound c₂ (jOK_and2.mp hc).2 hx hold q h)
  | _, _, _, _, _, .fld c, hc, _, _, _, _, _, _, hx, hold, q, h => by
      have h' : Mn _ _ _ q (.rcd (.trm _ _)) := h
      cases h' with
      | fld h₁ => exact .fld (jsub_sound c (jOK_fld.mp hc) hx hold _ h₁)
  | _, _, _, _, _, .typ _ _, _, _, _, _, _, _, _, _, _, _, _ => .typ
  | _, _, _, _, _, .sngl_pq _ _ _, hc, _, _, _, _, _, _, _, _, _, _ => absurd hc jOK_sngl_pq
  | _, _, _, _, _, .sngl_qp _ _ _, hc, _, _, _, _, _, _, _, _, _, _ => absurd hc jOK_sngl_qp
  | _, _, _, _, _, .sel2 d, hc, _, _, _, _, _, _, hx, _, _, h =>
      .selClaim (hx.cl _ _ _ _ (jclaim_inv d (jOK_sel2.mp hc) _ _ _ rfl).1) h
  | _, _, _, _, _, .sel1 d _, hc, _, _, _, _, _, _, _, hold, q, h =>
      hold _ _ _ _ (jclaim_inv d (jOK_sel1.mp hc) _ _ _ rfl).1
        (jclaim_inv d (jOK_sel1.mp hc) _ _ _ rfl).2 q h
  | _, _, _, _, _, .inj hcl, _, _, _, _, _, _, _, hx, _, _, h =>
      .selClaim (hx.cl _ _ _ _ hcl) h

/-! ## Every claim of a store, in every later store -/

/-- **The claims of a store fit every later store.** -/
def ClaimsOK {s₀ : Sig} (γ₀ : Store s₀) (Δ₀ : SCl s₀) : Prop :=
  ∀ {s : Sig} (ρ : Rename s₀ s) (γ : Store s) (G : Ctx s) (Δ : SCl s), Ext ρ γ₀ Δ₀ γ Δ →
    ∀ (l : Path s₀) (A : Label) (L U : Ty s₀), Δ₀ l A = some (L, U) →
      ClaimOK γ G Δ (l.rename ρ) A (L.rename ρ) (U.rename ρ)

/-- An older claim, after one more allocation. -/
theorem claims_old {s₀ : Sig} {γ₀ : Store s₀} {Δ₀ : SCl s₀} (ih : ClaimsOK γ₀ Δ₀) (v : Val s₀)
    (N : Path (s₀,x) → Label → Option (Ty (s₀,x) × Ty (s₀,x))) {s : Sig}
    {ρ : Rename (s₀,x) s} {γ : Store s} {G : Ctx s} {Δ : SCl s}
    (hx : Ext ρ (γ₀.cons v) (Δ₀.cons N) γ Δ) {l : Path (s₀,x)} {l₀ : Path s₀}
    (hu : unweaken l = some l₀) {A : Label} {L U : Ty (s₀,x)}
    (hc : (Δ₀.cons N) l A = some (L, U)) :
    ClaimOK γ G Δ (l.rename ρ) A (L.rename ρ) (U.rename ρ) := by
  rw [cons_at_old Δ₀ N A hu] at hc
  cases h₀ : Δ₀ l₀ A with
  | none =>
      rw [h₀] at hc
      cases hc
  | some b =>
      obtain ⟨L₀, U₀⟩ := b
      rw [h₀] at hc
      have hLU : (L₀.weaken, U₀.weaken) = (L, U) := Option.some.inj hc
      have hL : L₀.weaken = L := congrArg Prod.fst hLU
      have hU : U₀.weaken = U := congrArg Prod.snd hLU
      have hl : l = l₀.weaken (k := .var) := unweaken_some l hu
      have h := ih ((Rename.succ (k := .var)).comp ρ) γ G Δ hx.older l₀ A L₀ U₀ h₀
      rw [← hL, ← hU, hl]
      show ClaimOK γ G Δ ((l₀.rename Rename.succ).rename ρ) A ((L₀.rename Rename.succ).rename ρ)
        ((U₀.rename Rename.succ).rename ρ)
      rw [Path.rename_comp, PDot.Source.Ty.rename_rename, PDot.Source.Ty.rename_rename]
      exact h

/-- **After the allocation of a function**: no new claim. -/
theorem claims_lam {s₀ : Sig} {γ₀ : Store s₀} {Δ₀ : SCl s₀} (ih : ClaimsOK γ₀ Δ₀) (v : Val s₀) :
    ClaimsOK (γ₀.cons v) Δ₀.lift := by
  intro s ρ γ G Δ hx l A L U hc
  cases hu : unweaken l with
  | none =>
      have e : Δ₀.lift l A = none := cons_at_new Δ₀ _ A hu
      rw [e] at hc
      cases hc
  | some l₀ => exact claims_old ih v _ hx hu hc

/-- The claims of a tree without children: a declaration of its root, at the new variable. -/
theorem claims_decls {s : Sig} : ∀ (I : List (SDecl (s,x))) {l : Path (s,x)} {A : Label}
    {L U : Ty (s,x)}, claims (I.map (fun e => (([] : List Label), e))) l A = some (L, U) →
    ∃ e, e ∈ I ∧ l = .var .here ∧ e.A = A ∧ e.L = L ∧ e.U = U
  | [], _, _, _, _, h => nomatch h
  | e :: I, l, A, L, U, h => by
      have h' : (if fieldPath (.var .here) ([] : List Label) = l ∧ e.A = A then some (e.L, e.U)
          else claims (I.map (fun e => (([] : List Label), e))) l A) = some (L, U) := h
      by_cases hc : fieldPath (.var .here) ([] : List Label) = l ∧ e.A = A
      · rw [if_pos hc] at h'
        have hLU : (e.L, e.U) = (L, U) := Option.some.inj h'
        exact ⟨e, List.mem_cons_self, hc.1.symm, hc.2, congrArg Prod.fst hLU,
          congrArg Prod.snd hLU⟩
      · rw [if_neg hc] at h'
        obtain ⟨e', he', r⟩ := claims_decls I h'
        exact ⟨e', List.mem_cons_of_mem _ he', r⟩

theorem claims_root {s : Sig} (I : List (SDecl (s,x))) {l : Path (s,x)} {A : Label}
    {L U : Ty (s,x)} (h : claims (STree.flat (.node I .nil)) l A = some (L, U)) :
    ∃ e, e ∈ I ∧ l = .var .here ∧ e.A = A ∧ e.L = L ∧ e.U = U := by
  have e : STree.flat (.node I .nil) = I.map (fun e => (([] : List Label), e)) := by
    show I.map (fun e => (([] : List Label), e)) ++ [] = _
    exact List.append_nil _
  rw [e] at h
  exact claims_decls I h

/-- **After the allocation of a literal whose tree has root declarations only**, each justified
by supported derivations: the older claims persist, and each new claim fits, by the soundness of
its two justification derivations with the upper bounds of the older claims. -/
theorem claims_new {s₀ : Sig} {γ' : Store s₀} {G' : Ctx s₀} {Δ' : SCl s₀} {T : Ty (s₀,x)}
    {ds : Defs (s₀,x)} {I : List (SDecl (s₀,x))}
    (hget : ∀ e, e ∈ I → ds.get e.A = some (.typ e.A e.V))
    (hlo : ∀ e, e ∈ I →
      JSub s₀.length (G'.consSelf T) (Δ'.cons (claims (STree.flat (.node I .nil)))) e.L e.V)
    (hhi : ∀ e, e ∈ I →
      JSub s₀.length (G'.consSelf T) (Δ'.cons (claims (STree.flat (.node I .nil)))) e.V e.U)
    (jlo : ∀ e he, jOK (hlo e he)) (jhi : ∀ e he, jOK (hhi e he)) (ih : ClaimsOK γ' Δ') :
    ClaimsOK (γ'.cons (.new T ds)) (Δ'.cons (claims (STree.flat (.node I .nil)))) := by
  intro s ρ γ G Δ hx l A L U hc
  cases hu : unweaken l with
  | some l₀ => exact claims_old ih _ _ hx hu hc
  | none =>
      rw [cons_at_new Δ' _ A hu] at hc
      obtain ⟨e, he, hl, hA, hL, hU⟩ := claims_root I hc
      subst hl
      subst hA
      subst hL
      subst hU
      have hold : ∀ (l' : Path (s₀,x)) (A' : Label) (L' U' : Ty (s₀,x)),
          (Δ'.cons (claims (STree.flat (.node I .nil)))) l' A' = some (L', U') →
          level l'.root < s₀.length →
          ∀ q : Path s, Mn γ G Δ q (.sel (l'.rename ρ) A') → Mn γ G Δ q (U'.rename ρ) := by
        intro l' A' L' U' hc' hlt q h
        cases hu' : unweaken l' with
        | none =>
            rw [unweaken_none_root l' hu'] at hlt
            exact absurd hlt (Nat.lt_irrefl _)
        | some l₀' => exact mn_sel_upper (hx.cl _ _ _ _ hc') (claims_old ih _ _ hx hu' hc') h
      exact ⟨e.V.rename ρ,
        MemDef.ext hx
          ⟨T.rename (Rename.succ (k := .var)).lift, ds.rename (Rename.succ (k := .var)).lift,
            e.V.rename (Rename.succ (k := .var)).lift, LStep.lookup_var,
            get_rename (hget e he) _, (open_lift e.V).symm⟩,
        jsub_sound (hlo e he) (jlo e he) hx hold, jsub_sound (hhi e he) (jhi e he) hx hold⟩

/-! ## The conditions on a store, and the theorem -/

/-- A tree with declarations at its root only. -/
def rootTree {s : Sig} : STree s → Prop
  | .node _ .nil => True
  | .node _ (.cons _ _ _) => False

/-- The two justification derivations of every declaration of the root are supported. -/
def treeJ {n : Nat} {s : Sig} {G : Ctx s} {Δ : SCl s} {T : Ty (s,x)} {ds : Defs (s,x)}
    {M : STree s} : TreeTy n G Δ T ds M → Prop
  | .node _ _ hlo hhi _ => (∀ e he, jOK (hlo e he)) ∧ (∀ e he, jOK (hhi e he))

/-- **Every tree of the store has root declarations only.** -/
def _root_.OuterStore.GStoreTy.rootTrees : {s : Sig} → {γ : Store s} → {G : Ctx s} →
    {Δ : SCl s} → GStoreTy γ G Δ → Prop
  | _, _, _, _, .nil => True
  | _, _, _, _, .lam h _ => h.rootTrees
  | _, _, _, _, .new M h _ _ => h.rootTrees ∧ rootTree M

/-- **Every tree of the store is justified by supported derivations.** -/
def _root_.OuterStore.GStoreTy.jtrees : {s : Sig} → {γ : Store s} → {G : Ctx s} →
    {Δ : SCl s} → GStoreTy γ G Δ → Prop
  | _, _, _, _, .nil => True
  | _, _, _, _, .lam h _ => h.jtrees
  | _, _, _, _, .new _ h _ dt => h.jtrees ∧ treeJ dt

/-- **The claims of a typed store fit every later store**, for root declarations justified by
supported derivations.  By recursion on the chronology of the store. -/
theorem claimsOK : {s : Sig} → {γ : Store s} → {G : Ctx s} → {Δ : SCl s} →
    (hγ : GStoreTy γ G Δ) → hγ.rootTrees → hγ.jtrees → ClaimsOK γ Δ
  | _, _, _, _, .nil, _, _ => by
      intro ρ γ G Δ _ l A L U hc
      cases hc
  | _, _, _, _, .lam hγ _, hr, hj => claims_lam (claimsOK hγ hr hj) _
  | _, _, _, _, .new (.node _ .nil) hγ _ (.node hget _ hlo hhi _), hr, hj =>
      claims_new hget hlo hhi hj.2.1 hj.2.2 (claimsOK hγ hr.1 hj.1)
  | _, _, _, _, .new (.node _ (.cons _ _ _)) _ _ _, hr, _ => hr.2.elim

/-- **Every claim of a typed store fits the store**: the member it names is defined there, its
lower bound is compatible with the definition, and its upper bound follows from the
definition. -/
theorem claims_ok {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} (hγ : GStoreTy γ G Δ)
    (hr : hγ.rootTrees) (hj : hγ.jtrees) {l : Path s} {A : Label} {L U : Ty s}
    (hc : Δ l A = some (L, U)) : ClaimOK γ G Δ l A L U := by
  have h := claimsOK hγ hr hj Rename.id γ G Δ (Ext.refl γ Δ) l A L U hc
  rw [Path.rename_id, PDot.Source.Ty.rename_id, PDot.Source.Ty.rename_id] at h
  exact h

end PreciseSel

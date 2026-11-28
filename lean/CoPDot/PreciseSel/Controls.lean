import PreciseSel.Canon

/-!
# The four controls (GDOT-42, new)

Each control is a small typed store with its actual derivations, checked through the general
results of this project: `claims_ok`, `mn_sel_elim`, `mn_sub`, `sel_canon`, `sel_app_typed`.

**1. An exact function member, and the detour** (`detour_body`, `detour_from_store`).  The store
and the derivation `detourCall` of GDOT-41: `f : ∀(x : ⊤) ⊤ <: a.F <: ∀(x : ⊤) ⊤`, by the lower
and the upper projection at the precise declaration of `a`.  The derivation is in the class
with selections.  `sel_canon` recovers the typing of the body of `f` at the function type that
this derivation gives, and `sel_app_typed` types the reduct of this derivation's call.  The
direct derivation is not used.

**2. A member defined through itself, with a claim** (`cyclic_*`).  The store of the closed
caller: `o ↦ ν(z){B = z.B}` with the tree `B : ⊤..⊤`.

* `cyclic_member`: the store defines `o.B` as `o.B`.
* `cyclic_witness`: every path satisfies `o.B`; the witness is one use of the claim rule over
  `Mn q ⊤`.  It is finite.
* `cyclic_compat`: the same statement obtained from the compatibility theorem `claims_ok`, that
  is from the tree's justification `⊤ <: z.B`, which is the lower injection `JSub.inj`.
* `cyclic_unfold`: the precise projection `mn_sel_elim` at `o.B`, whose target is `o.B` again.
* `cyclic_alone`: **the same literal allocated without a tree has no witness at `o.B`**, for any
  path.  By induction on the witness: the definition rule at `o.B` asks for a smaller witness at
  `o.B`, and there is no claim.  So the definition through itself is treated as a least fixed
  point, and it is the checked claim that inhabits the selection.
* `call_sel`, `claimCall_sel`: the original call `h o` and the call whose parameter types are
  compared through the claim, by `sel_app_typed`.  Both are also instances of GDOT-41's
  `app_typed`.

**3. No witness at a member defined as `⊥`** (`bottom_no_witness`, `bottom_followed`).  The
typed store `b ↦ ν(z){A = ⊥}` without a claim, of GDOT-41's `sel1_not_sem`.  No path satisfies
`b.A` in the new meaning.  The comparison `b.A <: ⊥`, which the old interpretation did not
follow, is followed by `mn_sub`.  This is about the meaning; it says nothing of the typing of a
term.

**4. An older upper bound inside a lower justification** (`treeB4`, `older_upper_compat`,
`chain_from_store`).

```text
a ↦ ν(z){A = F}       tree  A : F..F             F = ∀(x : ⊤) ⊤
b ↦ ν(z){B = F}       tree  B : a.A..F           lower justification:  a.A <: F
f ↦ λ(x : ⊤). x
```

The lower justification of the tree of `b` is `loB4`: `JSub.sel1` at `JPath.claim`, the fetch
of the claim of the older `a`.  The stores are built chronologically (`store4a`, `store4b`,
`store4`).  `older_upper_compat` is the compatibility of the claim of `b`, delivered by
`claims_ok` from that supplied justification: every path that satisfies `a.A` satisfies `F`.
`chain_from_store` uses it in a call: `f : F <: a.A <: b.B <: F`, with the two lower
injections through the two claims and the precise projection at `b`.  The witness of `b.B` comes
from the claimed lower bound `a.A`, and the projection to `F` is the compatibility.
-/

namespace PreciseSel

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl LStep Lookups)
open SelfAlloc (lB)
open TermSubst (TB x4)
open SubstBoundary (TrrAt drrAt)
open ResultInterface.Source (single)
open SealSource
open ReachSubst
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore

/-! ## Checking the trees of a store -/

section
variable {n : Nat} {s : Sig} {G : Ctx s} {Δ : SCl s}

theorem jOK_top {T : Ty s} : jOK (JSub.top : JSub n G Δ T .top) := by
  rw [jOK]
  trivial

theorem jOK_refl {T : Ty s} : jOK (JSub.refl : JSub n G Δ T T) := by
  rw [jOK]
  trivial

theorem jOK_inj {l : Path s} {A : Label} {L U : Ty s} {h : Δ l A = some (L, U)} :
    jOK (JSub.inj h : JSub n G Δ L (.sel l A)) := by
  rw [jOK]
  trivial

end

/-- A property of the one derivation of a singleton list of declarations. -/
theorem single_ok {s : Sig} {e₀ : SDecl s} {X : SDecl s → Type} (P : ∀ e, X e → Prop)
    (f : X e₀) (hf : P e₀ f) : ∀ e (he : e ∈ [e₀]), P e (single f e he) := by
  intro e he
  have h : e = e₀ := List.mem_singleton.mp he
  subst h
  exact hf

/-- The empty tree has no justification derivation. -/
theorem empty_j {n : Nat} {s : Sig} (G : Ctx s) (Δ : SCl s) (T : Ty (s,x)) (ds : Defs (s,x)) :
    treeJ (ListIface.empty_fits n G Δ T ds) :=
  ⟨fun _ he => (nomatch he), fun _ he => (nomatch he)⟩

/-! ## 1. An exact function member, and the detour -/

theorem stored_root : stored.rootTrees := ⟨trivial, trivial⟩

theorem stored_j : stored.jtrees := ⟨trivial, empty_j _ _ _ _⟩

/-- The declaration of `a` is read precisely. -/
theorem a_F_prec : precTy a_F := precTy_rec_elim.mpr precTy_var

/-- **The typing of the function path in `detourCall`**: the type of `f` sent into `a.F` and
projected out. -/
def detourFun : GTy Gd Δd (.path df) TopFun :=
  .ty_sub (.ty_var rfl) (.subtyp_trans (.subtyp_sel2 a_F) (.subtyp_sel1 a_F))

theorem detourFun_spine : selTy detourFun := ⟨trivial, Or.inl a_F_prec, Or.inl a_F_prec⟩

theorem detourCall_spine : selApp detourCall := detourFun_spine

/-- **The body of `f`, at the function type that the detour gives it**, from the store. -/
theorem detour_body : Nonempty (GTy (Gd.cons .top) Δd.lift (.path (.var .here)) .top) :=
  sel_canon (storeFacts stored stored_plain stored_root stored_j) detourFun detourFun_spine
    f_lookups

/-- **The reduct of the call `detourCall`, from the store**, at the given derivation. -/
theorem detour_from_store : Nonempty (GTy Gd Δd (.path da) .top) :=
  sel_app_typed stored stored_plain stored_root stored_j detourCall detourCall_spine f_lookups

/-! ## 2. A member defined through itself, with a claim -/

/-- The tree of `vO` is justified by the lower injection and by top. -/
theorem vO_tree_j : treeJ vO_tree :=
  ⟨single_ok (X := fun e => JSub _ _ _ e.L e.V) (fun _ c => jOK c) _ jOK_inj,
    single_ok (X := fun e => JSub _ _ _ e.V e.U) (fun _ c => jOK c) _ jOK_top⟩

theorem store1_root : store1.rootTrees := ⟨trivial, trivial⟩

theorem store1_j : store1.jtrees := ⟨trivial, vO_tree_j⟩

theorem store2_root : store2.rootTrees := store1_root

theorem store2_j : store2.jtrees := store1_j

theorem storek_root : storek.rootTrees := store1_root

theorem storek_j : storek.jtrees := store1_j

/-- **The store defines `o.B` as `o.B`.** -/
theorem cyclic_member :
    MemDef γ1 (.var .here) lB (.sel (.var .here) lB) :=
  ⟨OBody, dO, .sel (.var .here) lB, LStep.lookup_var, rfl, rfl⟩

/-- **Finite evidence at the cyclic member**: the claim rule over `Mn q ⊤`. -/
theorem cyclic_witness (q : Path (([] : Sig),x)) : Mn γ1 Gs Δs q (.sel (.var .here) lB) :=
  .selClaim Δs_lookup .top

/-- **The compatibility of the claim `o.B : ⊤..⊤`**, from its tree: every path that satisfies
the lower bound `⊤` satisfies the definition `o.B`. -/
theorem cyclic_compat (q : Path (([] : Sig),x)) :
    Mn γ1 Gs Δs q .top → Mn γ1 Gs Δs q (.sel (.var .here) lB) := by
  obtain ⟨V, hm, lo, _⟩ := claims_ok store1 store1_root store1_j Δs_lookup
  have e := MemDef.unique hm cyclic_member
  subst e
  exact lo q

/-- **The precise projection at the cyclic member**: its target is the selection again. -/
theorem cyclic_unfold (q : Path (([] : Sig),x)) :
    Mn γ1 Gs Δs q (.sel (.var .here) lB) → Mn γ1 Gs Δs q (.sel (.var .here) lB) :=
  mn_sel_elim (fun _ _ hc => claims_ok store1 store1_root store1_j hc) cyclic_member

/-- The same literal, allocated without a tree. -/
def store1Plain : GStoreTy γ1 Gs SCl.empty.lift := GStoreTy.nil.newPlain (vO_gdefs _ _)

theorem cyclic_alone_aux {q : Path (([] : Sig),x)} {T : Ty (([] : Sig),x)}
    (h : Mn γ1 Gs SCl.empty.lift q T) : T = .sel (.var .here) lB → False := by
  induction h with
  | selDef hm _ ih =>
      intro e
      cases e
      exact ih (MemDef.unique hm cyclic_member)
  | selClaim hc _ _ =>
      intro e
      cases e
      cases hc
  | _ =>
      intro e
      cases e

/-- **Without the claim, the cyclic member has no witness.** -/
theorem cyclic_alone (q : Path (([] : Sig),x)) :
    ¬ Mn γ1 Gs SCl.empty.lift q (.sel (.var .here) lB) :=
  fun h => cyclic_alone_aux h rfl

/-- The original call is in the class with selections. -/
theorem call_sel_spine : selApp call_G := trivial

/-- **The reduct of the original call `h o`**, by the application step with selections. -/
theorem call_sel : Nonempty (GTy Gh Δh reduct (.mu (TrrAt o5))) :=
  sel_app_typed store2 store2_plain store2_root store2_j call_G call_sel_spine h_lookups

/-- **The reduct of the call whose parameter types are compared through the claim**, by the
application step with selections. -/
theorem claimCall_sel : Nonempty (GTy Gk Δh (.path (.var (.there .here))) .top) :=
  sel_app_typed storek storek_plain storek_root storek_j claimCall ⟨trivial, trivial⟩ k_lookups

/-! ## 3. No witness at a member defined as `⊥` -/

theorem storeb_plain : storeb.plain := ⟨trivial, trivial⟩

theorem storeb_root : storeb.rootTrees := ⟨trivial, trivial⟩

theorem storeb_j : storeb.jtrees := ⟨trivial, empty_j _ _ _ _⟩

/-- The store defines `b.A` as `⊥`. -/
theorem bottom_member : MemDef γb (.var .here) mA .bot :=
  ⟨TBotb, .cons .nil (.typ mA .bot), .bot, LStep.lookup_var, rfl, rfl⟩

/-- **No path satisfies `b.A`.** -/
theorem bottom_no_witness (q : Path (([] : Sig),x)) :
    ¬ Mn γb Gb SCl.empty.lift q (.sel (.var .here) mA) := by
  intro h
  cases h with
  | selDef hm h' =>
      have e := MemDef.unique hm bottom_member
      subst e
      cases h'
  | selClaim hc _ => cases hc

/-- The declaration of `b` in `bA_bot` is read precisely. -/
theorem bA_bot_spine : selSub bA_bot := Or.inl (precTy_rec_elim.mpr precTy_var)

/-- **The comparison `b.A <: ⊥` is followed by the meaning**, by the general lemma. -/
theorem bottom_followed (q : Path (([] : Sig),x)) :
    Mn γb Gb SCl.empty.lift q (.sel (.var .here) mA) → Mn γb Gb SCl.empty.lift q .bot :=
  mn_sub bA_bot bA_bot_spine γb (storeFacts storeb storeb_plain storeb_root storeb_j) q

/-! ## 4. An older upper bound inside a lower justification -/

/-- The type member of `a`. -/
abbrev mA4 : Label := .typ 8
/-- The type member of `b`. -/
abbrev mB4 : Label := .typ 9

/-- `{A : F..F}`, with `F = ∀(x : ⊤) ⊤`. -/
abbrev TA4 {t : Sig} : Ty t := .rcd (.typ mA4 TopFun TopFun)
/-- `{A = F}`. -/
abbrev dA4 {t : Sig} : Defs t := .cons .nil (.typ mA4 TopFun)
/-- The tree of `a`: `A : F..F as F`. -/
abbrev IA4 {t : Sig} : STree t := .node [⟨mA4, TopFun, TopFun, TopFun⟩] .nil
/-- `{B : F..F}`. -/
abbrev TB4 {t : Sig} : Ty t := .rcd (.typ mB4 TopFun TopFun)
/-- `{B = F}`. -/
abbrev dB4 {t : Sig} : Defs t := .cons .nil (.typ mB4 TopFun)
/-- The tree of `b`: `B : a.A..F as F`.  Under the self of `b`, `a` is the variable below. -/
abbrev IB4 : STree (([] : Sig),x) :=
  .node [⟨mB4, TopFun, .sel (.var (.there .here)) mA4, TopFun⟩] .nil

/-- `a ↦ ν(z){A = F}`. -/
abbrev γ4a : Store (([] : Sig),x) := Store.nil.cons (.new TA4 dA4)
abbrev G4a : Ctx (([] : Sig),x) := Ctx.nil.cons (.mu TA4)
abbrev Δ4a : SCl (([] : Sig),x) := SCl.empty.cons (claims (IA4 (t := ([] : Sig))).flat)

/-- The tree of `a` fits: both bounds by reflexivity. -/
def treeA4 : TreeTy ([] : Sig).length Ctx.nil SCl.empty TA4 dA4 IA4 :=
  .node (fun e he => by cases List.mem_singleton.mp he; rfl)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
    (single .refl) (single .refl) .nil

/-- **The store after the allocation of `a`.** -/
def store4a : GStoreTy γ4a G4a Δ4a :=
  GStoreTy.nil.allocTree IA4 (.ty_defs_one .ty_def_typ) treeA4

/-- The claim of `a`, under the self of `b`. -/
theorem a_claim_self :
    (Δ4a.cons (claims IB4.flat)) (.var (.there .here)) mA4 = some (TopFun, TopFun) := rfl

/-- **The lower justification of the tree of `b`: `a.A <: F`**, by the upper bound of the claim
of the older `a`: `JSub.sel1` at `JPath.claim`. -/
def loB4 :
    JSub (([] : Sig),x).length (G4a.consSelf TB4) (Δ4a.cons (claims IB4.flat))
      (.sel (.var (.there .here)) mA4) TopFun :=
  .sel1 (.claim a_claim_self (Nat.lt_succ_self 0)) (Nat.lt_succ_self 0)

theorem loB4_ok : jOK loB4 := by
  unfold loB4
  exact jOK_sel1.mpr trivial

/-- The tree of `b` fits, with that lower justification. -/
def treeB4 : TreeTy (([] : Sig),x).length G4a Δ4a TB4 dB4 IB4 :=
  .node (fun e he => by cases List.mem_singleton.mp he; rfl)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
    (single loB4) (single .refl) .nil

/-- `a ↦ …, b ↦ ν(z){B = F}`. -/
abbrev γ4b : Store ((([] : Sig),x),x) := γ4a.cons (.new TB4 dB4)
abbrev G4b : Ctx ((([] : Sig),x),x) := G4a.cons (.mu TB4)
abbrev Δ4b : SCl ((([] : Sig),x),x) := Δ4a.cons (claims IB4.flat)

/-- **The store after the allocation of `b`.** -/
def store4b : GStoreTy γ4b G4b Δ4b := store4a.allocTree IB4 (.ty_defs_one .ty_def_typ) treeB4

/-- `a ↦ …, b ↦ …, f ↦ λ(x : ⊤). x`. -/
abbrev γ4 : Store (((([] : Sig),x),x),x) := γ4b.cons idLam
abbrev G4 : Ctx (((([] : Sig),x),x),x) := G4b.cons TopFun
abbrev Δ4 : SCl (((([] : Sig),x),x),x) := Δ4b.lift

/-- **The store of the control.** -/
def store4 : GStoreTy γ4 G4 Δ4 := .lam store4b (.ty_var rfl)

theorem store4_plain : store4.plain := ⟨⟨trivial, trivial⟩, trivial⟩

theorem store4_root : store4.rootTrees := ⟨⟨trivial, trivial⟩, trivial⟩

theorem treeA4_j : treeJ treeA4 :=
  ⟨single_ok (X := fun e => JSub _ _ _ e.L e.V) (fun _ c => jOK c) _ jOK_refl,
    single_ok (X := fun e => JSub _ _ _ e.V e.U) (fun _ c => jOK c) _ jOK_refl⟩

theorem treeB4_j : treeJ treeB4 :=
  ⟨single_ok (X := fun e => JSub _ _ _ e.L e.V) (fun _ c => jOK c) _ loB4_ok,
    single_ok (X := fun e => JSub _ _ _ e.V e.U) (fun _ c => jOK c) _ jOK_refl⟩

theorem store4_j : store4.jtrees := ⟨⟨trivial, treeA4_j⟩, treeB4_j⟩

/-- `a`, `b`, `f` in the scope of the store. -/
abbrev a4 : Path (((([] : Sig),x),x),x) := .var (.there (.there .here))
abbrev b4 : Path (((([] : Sig),x),x),x) := .var (.there .here)
abbrev f4 : Path (((([] : Sig),x),x),x) := .var .here

/-- The claim of `a`: `a.A : F..F`. -/
theorem a4_claim : Δ4 a4 mA4 = some (TopFun, TopFun) := rfl

/-- The claim of `b`: `b.B : a.A..F`. -/
theorem b4_claim : Δ4 b4 mB4 = some (.sel a4 mA4, TopFun) := rfl

/-- The store defines `b.B` as `F`. -/
theorem b4_member : MemDef γ4 b4 mB4 TopFun := ⟨TB4, dB4, TopFun, LStep.lookup_var, rfl, rfl⟩

/-- **The compatibility of the claim of `b`**, from its supplied lower justification, which
uses the upper bound of the claim of `a`: every path that satisfies `a.A` satisfies `F`. -/
theorem older_upper_compat (q : Path (((([] : Sig),x),x),x)) :
    Mn γ4 G4 Δ4 q (.sel a4 mA4) → Mn γ4 G4 Δ4 q TopFun := by
  obtain ⟨V, hm, lo, _⟩ := claims_ok store4 store4_root store4_j b4_claim
  have e := MemDef.unique hm b4_member
  subst e
  exact lo q

/-- `b : {B : F..F}`, read precisely. -/
def b4_decl : GTy G4 Δ4 (.path b4) TB4 := .ty_rec_elim (T := TB4) (.ty_var rfl)

theorem b4_decl_prec : precTy b4_decl := precTy_rec_elim.mpr precTy_var

/-- **`f : F <: a.A <: b.B <: F`**: the lower injections through the claims of `a` and of `b`,
then the precise projection at `b`. -/
def chainFun : GTy G4 Δ4 (.path f4) TopFun :=
  .ty_sub (.ty_var rfl)
    (.subtyp_trans (.subtyp_sel2 (.ty_claim a4_claim))
      (.subtyp_trans (.subtyp_sel2 (.ty_claim b4_claim)) (.subtyp_sel1 b4_decl)))

theorem chainFun_spine : selTy chainFun :=
  ⟨trivial, Or.inr trivial, Or.inr trivial, Or.inl b4_decl_prec⟩

/-- The call `f a` at that function type. -/
def chainCall : GTy G4 Δ4 (.app f4 a4) .top :=
  .ty_all_elim (S := .top) (T := .top) chainFun (.ty_sub (.ty_var rfl) .subtyp_top)

/-- The lookup of `f`. -/
theorem f4_lookups : Lookups γ4 (.defp f4) (.defv idLam) := Lookups.single .lookup_var

/-- **The reduct of the call through the two type members, from the store.**  The witness of
`b.B` is generated by the claimed lower bound `a.A`; the projection to `F` is
`older_upper_compat`. -/
theorem chain_from_store : Nonempty (GTy G4 Δ4 (.path a4) .top) :=
  sel_app_typed store4 store4_plain store4_root store4_j chainCall chainFun_spine f4_lookups

end PreciseSel

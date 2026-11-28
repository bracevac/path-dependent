import PreciseSel.Controls

/-!
# The bounds of a type member, recovered through declaration subsumption (GDOT-43, new)

GDOT-42 admits the two selection rules when their declaration premise is a precise reading or
the claim rule.  Here the premise may also be obtained from such a derivation by **subsumption
between type declarations**, any finite number of times.

**The class of declaration derivations** (`declOK d`, for `d : G; Δ ⊢G p : {A : S..T}`):

```text
a precise reading                (variable, unfolding, field, projection of an intersection)
the claim rule
d₀ : p : {A : S₁..T₁}  in the class      cL : S₂ <: S₁,  cU : T₁ <: T₂  in the class of comparisons
──────────────────────────────────────────────────────────────────────────────────────────────
ty_sub d₀ (subtyp_typ cL cU)  :  p : {A : S₂..T₂}
```

`declOK` is a predicate on derivations of the accepted `GTy`, defined by recursion on the
derivation; `typOK c` says that a comparison is `subtyp_typ cL cU` with both premises in
`dclSub`.  The four predicates `dclTy`, `dclSub`, `declOK`, `typOK` are one mutual recursion:
a comparison of bounds may itself use a selection whose declaration is obtained this way.

**The two bounds** (`decl_bounds`).  For a declaration derivation in the class, in a store with
the facts of GDOT-42:

```text
Mn q S  ⟹  Mn q p.A                    Mn q p.A  ⟹  Mn q T
```

* At a precise reading (`prec_bounds`): the bounds are the definition of the member; the rules
  are `Mn.selDef` and the precise projection `mn_sel_elim`.
* At the claim rule (`claim_bounds`): `Mn.selClaim` and the claimed upper bound `mn_sel_upper`.
* At a comparison of declarations (`typ_bounds`), **with the variance of the rule**: the lower
  comparison `cL : S₂ <: S₁` goes **before** the lower implication of `d₀`, and the upper
  comparison `cU : T₁ <: T₂` goes **after** its upper implication.

```text
Mn q S₂  ⟹[cL]  Mn q S₁  ⟹[d₀]  Mn q p.A            Mn q p.A  ⟹[d₀]  Mn q T₁  ⟹[cU]  Mn q T₂
```

The implications are a statement about the **derivation**, proved by structural recursion on
it, mutually with `dmn_path` and `dmn_sub`: `decl_bounds` at `ty_sub d₀ c` calls itself at `d₀`
and `typ_bounds` at `c`; `typ_bounds` at `subtyp_typ cL cU` calls `dmn_sub` at `cL` and `cU`;
`dmn_sub` at a selection rule calls `decl_bounds` at its premise.  Every call is at a premise
of the rule at hand.  **`Mn` is unchanged**, and a type declaration stays opaque in it: nothing
is read from a witness of `Mn q {A : S..T}`.

**The class of path typings and comparisons** (`dclTy`, `dclSub`, `dclApp`) is that of GDOT-42
with the two selection rules at `declOK`.  Everything else is the same: `noMuSel` at the alias
rule, `replOK` at the replacement rules, no `subtyp_mu`, arbitrary premises of `subtyp_all`.
`subtyp_typ` as a comparison on the spine is admitted with premises that are not read; its
premises are in the class exactly when it supplies the bounds of a selection, through `typOK`.

**The application step** (`dcl_canon`, `dcl_app_typed`, `dcl_red_app_typed`): as in GDOT-42,
for this class, with the store conditions of GDOT-42 unchanged (`plain`, `rootTrees`,
`jtrees`).
-/

namespace DeclSub

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl ReplDec LStep Lookups)
open SealSource
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore
open PreciseSel

/-! ## The class -/

mutual
/-- **The spine of a path typing is in the class.** -/
def dclTy : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    GTy G Δ e U → Prop
  | _, _, _, _, _, .ty_var _ => True
  | _, _, _, _, _, .ty_all_intro _ => True
  | _, _, _, _, _, .ty_all_elim _ _ => True
  | _, _, _, _, _, .ty_new_intro _ => True
  | _, _, _, _, _, .ty_new_elim d => dclTy d
  | _, _, _, _, _, .ty_rcd_intro d => dclTy d
  | _, _, _, _, _, .ty_let _ _ => True
  | _, _, _, _, U, .ty_sngl d₁ d₂ => dclTy d₁ ∧ dclTy d₂ ∧ noMuSel U
  | _, _, _, _, _, .ty_path_elim d₁ _ => dclTy d₁
  | _, _, _, _, _, .ty_rec_intro d => dclTy d
  | _, _, _, _, _, .ty_rec_elim d => dclTy d
  | _, _, _, _, _, .ty_and_intro d₁ d₂ => dclTy d₁ ∧ dclTy d₂
  | _, _, _, _, _, .ty_sub d c => dclTy d ∧ dclSub c
  | _, _, _, _, _, .ty_claim _ => True
  | _, _, _, _, _, .ty_let_tree _ _ _ _ => True
/-- **The spine of a comparison is in the class**: the two selection rules at a declaration
derivation in the class. -/
def dclSub : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {S U : Ty s} → GSub G Δ S U → Prop
  | _, _, _, _, _, .subtyp_top => True
  | _, _, _, _, _, .subtyp_bot => True
  | _, _, _, _, _, .subtyp_refl => True
  | _, _, _, _, _, .subtyp_trans c₁ c₂ => dclSub c₁ ∧ dclSub c₂
  | _, _, _, _, _, .subtyp_and11 => True
  | _, _, _, _, _, .subtyp_and12 => True
  | _, _, _, _, _, .subtyp_and2 c₁ c₂ => dclSub c₁ ∧ dclSub c₂
  | _, _, _, _, _, .subtyp_fld c => dclSub c
  | _, _, _, _, _, .subtyp_typ _ _ => True
  | _, _, _, _, _, .subtyp_sngl_pq d _ r => dclTy d ∧ replOK r
  | _, _, _, _, _, .subtyp_sngl_qp d _ r => dclTy d ∧ replOK r
  | _, _, _, _, _, .subtyp_sel2 d => declOK d
  | _, _, _, _, _, .subtyp_sel1 d => declOK d
  | _, _, _, _, _, .subtyp_all _ _ => True
  | _, _, _, _, _, .subtyp_mu _ => False
/-- **A declaration derivation in the class**: a precise reading, the claim rule, or one of
these under finitely many subsumptions between type declarations whose bound comparisons are in
the class. -/
def declOK : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {W : Ty s} →
    GTy G Δ e W → Prop
  | _, _, _, _, _, .ty_var _ => True
  | _, _, _, _, _, .ty_all_intro _ => False
  | _, _, _, _, _, .ty_all_elim _ _ => False
  | _, _, _, _, _, .ty_new_intro _ => False
  | _, _, _, _, _, .ty_new_elim d => precTy d
  | _, _, _, _, _, .ty_rcd_intro _ => False
  | _, _, _, _, _, .ty_let _ _ => False
  | _, _, _, _, _, .ty_sngl _ _ => False
  | _, _, _, _, _, .ty_path_elim _ _ => False
  | _, _, _, _, _, .ty_rec_intro _ => False
  | _, _, _, _, _, .ty_rec_elim d => precTy d
  | _, _, _, _, _, .ty_and_intro _ _ => False
  | _, _, _, _, _, .ty_sub d c => (precTy d ∧ isAndProj c) ∨ (declOK d ∧ typOK c)
  | _, _, _, _, _, .ty_claim _ => True
  | _, _, _, _, _, .ty_let_tree _ _ _ _ => False
/-- **A comparison of two type declarations whose two bound comparisons are in the class.** -/
def typOK : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {S U : Ty s} → GSub G Δ S U → Prop
  | _, _, _, _, _, .subtyp_top => False
  | _, _, _, _, _, .subtyp_bot => False
  | _, _, _, _, _, .subtyp_refl => False
  | _, _, _, _, _, .subtyp_trans _ _ => False
  | _, _, _, _, _, .subtyp_and11 => False
  | _, _, _, _, _, .subtyp_and12 => False
  | _, _, _, _, _, .subtyp_and2 _ _ => False
  | _, _, _, _, _, .subtyp_fld _ => False
  | _, _, _, _, _, .subtyp_typ cL cU => dclSub cL ∧ dclSub cU
  | _, _, _, _, _, .subtyp_sngl_pq _ _ _ => False
  | _, _, _, _, _, .subtyp_sngl_qp _ _ _ => False
  | _, _, _, _, _, .subtyp_sel2 _ => False
  | _, _, _, _, _, .subtyp_sel1 _ => False
  | _, _, _, _, _, .subtyp_all _ _ => False
  | _, _, _, _, _, .subtyp_mu _ => False
end

/-- **The spine of a typing of an application**: that of the typing of its function path. -/
def dclApp : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    GTy G Δ e U → Prop
  | _, _, _, _, _, .ty_var _ => False
  | _, _, _, _, _, .ty_all_intro _ => False
  | _, _, _, _, _, .ty_all_elim d _ => dclTy d
  | _, _, _, _, _, .ty_new_intro _ => False
  | _, _, _, _, _, .ty_new_elim _ => False
  | _, _, _, _, _, .ty_rcd_intro _ => False
  | _, _, _, _, _, .ty_let _ _ => False
  | _, _, _, _, _, .ty_sngl _ _ => False
  | _, _, _, _, _, .ty_path_elim _ _ => False
  | _, _, _, _, _, .ty_rec_intro _ => False
  | _, _, _, _, _, .ty_rec_elim _ => False
  | _, _, _, _, _, .ty_and_intro _ _ => False
  | _, _, _, _, _, .ty_sub d _ => dclApp d
  | _, _, _, _, _, .ty_claim _ => False
  | _, _, _, _, _, .ty_let_tree _ _ _ _ => False

/-! ## The two bases -/

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-- **The bounds at a precise reading**: the definition of the member. -/
theorem prec_bounds {e : Tm s} {W : Ty s} (d : GTy G Δ e W) (hd : precTy d)
    (hγ : StoreFacts γ G Δ) (p : Path s) (A : Label) (S T : Ty s) (he : e = .path p)
    (hw : W = .rcd (.typ A S T)) :
    (∀ q, Mn γ G Δ q S → Mn γ G Δ q (.sel p A)) ∧
      (∀ q, Mn γ G Δ q (.sel p A) → Mn γ G Δ q T) := by
  subst hw
  obtain ⟨e', hm⟩ := prec_decl hγ.ok (prec_at d hd p he)
  subst e'
  exact ⟨fun _ h => .selDef hm h,
    fun _ h => mn_sel_elim (fun _ _ hc => hγ.claims _ _ _ _ hc) hm h⟩

/-- The claim rule is the claim rule. -/
theorem gisClaim_claim {l : Path s} {A : Label} {L U : Ty s} (h : Δ l A = some (L, U)) :
    gisClaim (GTy.ty_claim h : GTy G Δ (.path l) (.rcd (.typ A L U))) := trivial

/-- **The bounds at the claim rule**: the claimed bounds. -/
theorem claim_bounds {e : Tm s} {W : Ty s} (d : GTy G Δ e W) (hd : gisClaim d)
    (hγ : StoreFacts γ G Δ) (p : Path s) (A : Label) (S T : Ty s) (he : e = .path p)
    (hw : W = .rcd (.typ A S T)) :
    (∀ q, Mn γ G Δ q S → Mn γ G Δ q (.sel p A)) ∧
      (∀ q, Mn γ G Δ q (.sel p A) → Mn γ G Δ q T) := by
  have hc := gclaim_inv d hd p A S T he hw
  exact ⟨fun _ h => .selClaim hc h, fun _ h => mn_sel_upper hc (hγ.claims _ _ _ _ hc) h⟩

end

/-! ## Paths, comparisons and declarations -/

mutual
/-- **A path satisfies the meaning of every type that a derivation in the class gives it.** -/
theorem dmn_path : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    (d : GTy G Δ e U) → dclTy d → (γ : Store s) → StoreFacts γ G Δ → (q : Path s) →
    e = .path q → Mn γ G Δ q U
  | _, _, _, _, _, .ty_var h, _, _, hγ, _, he => by
      cases he
      exact h ▸ mn_var hγ.ok _
  | _, _, _, _, _, .ty_all_intro _, _, _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_all_elim _ _, _, _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_new_intro _, _, _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_new_elim d, hd, γ, hγ, _, he => by
      cases he
      cases dmn_path d hd γ hγ _ rfl with
      | fld h' => exact h'
  | _, _, _, _, _, .ty_rcd_intro d, hd, γ, hγ, _, he => by
      cases he
      exact .fld (dmn_path d hd γ hγ _ rfl)
  | _, _, _, _, _, .ty_let _ _, _, _, _, _, he => nomatch he
  | _, _, _, _, U, .ty_sngl d₁ d₂, hd, γ, hγ, _, he => by
      cases he
      cases dmn_path d₁ hd.1 γ hγ _ rfl with
      | sngl hl => exact mn_alias U hd.2.2 hl (dmn_path d₂ hd.2.1 γ hγ _ rfl)
  | _, _, _, _, _, .ty_path_elim d₁ _, hd, γ, hγ, _, he => by
      cases he
      cases dmn_path d₁ hd γ hγ _ rfl with
      | sngl hl => exact .sngl (hl.sel _)
  | _, _, _, _, _, .ty_rec_intro d, hd, γ, hγ, _, he => by
      cases he
      exact .mu (dmn_path d hd γ hγ _ rfl)
  | _, _, _, _, _, .ty_rec_elim d, hd, γ, hγ, _, he => by
      cases he
      cases dmn_path d hd γ hγ _ rfl with
      | mu h' => exact h'
  | _, _, _, _, _, .ty_and_intro d₁ d₂, hd, γ, hγ, _, he => by
      cases he
      exact .and (dmn_path d₁ hd.1 γ hγ _ rfl) (dmn_path d₂ hd.2 γ hγ _ rfl)
  | _, _, _, _, _, .ty_sub d c, hd, γ, hγ, q, he =>
      dmn_sub c hd.2 γ hγ q (dmn_path d hd.1 γ hγ q he)
  | _, _, _, _, _, .ty_claim _, _, _, _, _, he => by
      cases he
      exact .typ
  | _, _, _, _, _, .ty_let_tree _ _ _ _, _, _, _, _, he => nomatch he
/-- **A comparison in the class preserves the meaning**, at every path. -/
theorem dmn_sub : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {S U : Ty s} →
    (c : GSub G Δ S U) → dclSub c → (γ : Store s) → StoreFacts γ G Δ → (q : Path s) →
    Mn γ G Δ q S → Mn γ G Δ q U
  | _, _, _, _, _, .subtyp_top, _, _, _, _, _ => .top
  | _, _, _, _, _, .subtyp_bot, _, _, _, _, h => nomatch h
  | _, _, _, _, _, .subtyp_refl, _, _, _, _, h => h
  | _, _, _, _, _, .subtyp_trans c₁ c₂, hc, γ, hγ, q, h =>
      dmn_sub c₂ hc.2 γ hγ q (dmn_sub c₁ hc.1 γ hγ q h)
  | _, _, _, _, _, .subtyp_and11, _, _, _, _, h =>
      match h with
      | .and h₁ _ => h₁
  | _, _, _, _, _, .subtyp_and12, _, _, _, _, h =>
      match h with
      | .and _ h₂ => h₂
  | _, _, _, _, _, .subtyp_and2 c₁ c₂, hc, γ, hγ, q, h =>
      .and (dmn_sub c₁ hc.1 γ hγ q h) (dmn_sub c₂ hc.2 γ hγ q h)
  | _, _, _, _, _, .subtyp_fld c, hc, γ, hγ, _, h =>
      match h with
      | .fld h' => .fld (dmn_sub c hc γ hγ _ h')
  | _, _, _, _, _, .subtyp_typ _ _, _, _, _, _, _ => .typ
  | _, _, _, _, _, .subtyp_sngl_pq d₁ d₂ r, hc, γ, hγ, q, h => by
      cases dmn_path d₁ hc.1 γ hγ _ rfl with
      | sngl hl => exact mn_repl r hc.2 hl (bridge_pq d₁ d₂) q h
  | _, _, _, _, _, .subtyp_sngl_qp d₁ d₂ r, hc, γ, hγ, q, h => by
      cases dmn_path d₁ hc.1 γ hγ _ rfl with
      | sngl hl => exact mn_repl r hc.2 hl.symm (bridge_qp d₁ d₂) q h
  | _, _, _, _, _, .subtyp_sel2 d, hc, γ, hγ, q, h =>
      (decl_bounds d hc γ hγ _ _ _ _ rfl rfl).1 q h
  | _, _, _, _, _, .subtyp_sel1 d, hc, γ, hγ, q, h =>
      (decl_bounds d hc γ hγ _ _ _ _ rfl rfl).2 q h
  | _, _, _, _, _, .subtyp_all c₁ c₂, _, _, _, _, h =>
      match h with
      | .all hf => .all (fun S₀ body hl =>
          match hf S₀ body hl with
          | ⟨db⟩ => ⟨.ty_sub (gnarrow c₁ db) c₂⟩)
  | _, _, _, _, _, .subtyp_mu _, hc, _, _, _, _ => hc.elim
/-- **The two bounds of a type member, from a declaration derivation in the class.**  By
recursion on the derivation: the two bases, and the comparison of declarations. -/
theorem decl_bounds : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {W : Ty s} →
    (d : GTy G Δ e W) → declOK d → (γ : Store s) → StoreFacts γ G Δ → (p : Path s) →
    (A : Label) → (S T : Ty s) → e = .path p → W = .rcd (.typ A S T) →
    (∀ q, Mn γ G Δ q S → Mn γ G Δ q (.sel p A)) ∧
      (∀ q, Mn γ G Δ q (.sel p A) → Mn γ G Δ q T)
  | _, _, _, _, _, .ty_var h, _, _, hγ, p, A, S, T, he, hw =>
      prec_bounds (.ty_var h) precTy_var hγ p A S T he hw
  | _, _, _, _, _, .ty_all_intro _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_all_elim _ _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_new_intro _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_new_elim d, hd, _, hγ, p, A, S, T, he, hw =>
      prec_bounds (.ty_new_elim d) (precTy_new_elim.mpr hd) hγ p A S T he hw
  | _, _, _, _, _, .ty_rcd_intro _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_let _ _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_sngl _ _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_path_elim _ _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_rec_intro _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_rec_elim d, hd, _, hγ, p, A, S, T, he, hw =>
      prec_bounds (.ty_rec_elim d) (precTy_rec_elim.mpr hd) hγ p A S T he hw
  | _, _, _, _, _, .ty_and_intro _ _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_sub d c, hd, γ, hγ, p, A, S, T, he, hw =>
      hd.elim (fun h => prec_bounds (.ty_sub d c) (precTy_sub.mpr h) hγ p A S T he hw)
        (fun h =>
          match typ_bounds c h.2 γ hγ A S T hw with
          | ⟨S₀, T₀, e₀, lo, up⟩ =>
              match decl_bounds d h.1 γ hγ p A S₀ T₀ he e₀ with
              | ⟨lo₀, up₀⟩ => ⟨fun q hq => lo₀ q (lo q hq), fun q hq => up q (up₀ q hq)⟩)
  | _, _, _, _, _, .ty_claim h, _, _, hγ, p, A, S, T, he, hw =>
      claim_bounds (.ty_claim h) (gisClaim_claim h) hγ p A S T he hw
  | _, _, _, _, _, .ty_let_tree _ _ _ _, hd, _, _, _, _, _, _, _, _ => hd.elim
/-- **A comparison of declarations, with its variance**: the smaller declaration has the same
label; what satisfies the new lower bound satisfies the old one, and what satisfies the old
upper bound satisfies the new one. -/
theorem typ_bounds : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {W₀ W : Ty s} →
    (c : GSub G Δ W₀ W) → typOK c → (γ : Store s) → StoreFacts γ G Δ → (A : Label) →
    (S T : Ty s) → W = .rcd (.typ A S T) →
    ∃ S₀ T₀ : Ty s, W₀ = .rcd (.typ A S₀ T₀) ∧ (∀ q, Mn γ G Δ q S → Mn γ G Δ q S₀) ∧
      (∀ q, Mn γ G Δ q T₀ → Mn γ G Δ q T)
  | _, _, _, _, _, .subtyp_top, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_bot, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_refl, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_trans _ _, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_and11, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_and12, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_and2 _ _, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_fld _, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_typ cL cU, hc, γ, hγ, _, _, _, hw => by
      cases hw
      exact ⟨_, _, rfl, fun q h => dmn_sub cL hc.1 γ hγ q h,
        fun q h => dmn_sub cU hc.2 γ hγ q h⟩
  | _, _, _, _, _, .subtyp_sngl_pq _ _ _, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_sngl_qp _ _ _, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_sel2 _, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_sel1 _, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_all _ _, hc, _, _, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_mu _, hc, _, _, _, _, _, _ => hc.elim
end

/-! ## The canonical form and the application step -/

/-- **The canonical form of a function path**, for a derivation in the class. -/
theorem dcl_canon {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} (hf : StoreFacts γ G Δ)
    {q : Path s} {S : Ty s} {T : Ty (s,x)} (d : GTy G Δ (.path q) (.all S T)) (hd : dclTy d)
    {S₀ : Ty s} {body : Tm (s,x)} (hl : Lookups γ (.defp q) (.defv (.lam S₀ body))) :
    Nonempty (GTy (G.cons S) Δ.lift body T) := by
  cases dmn_path d hd γ hf q rfl with
  | all h => exact h S₀ body hl

/-- The application step, by recursion on a derivation of the call in the class. -/
theorem dcl_app_core : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    (d : GTy G Δ e U) → dclApp d → (γ : Store s) → StoreFacts γ G Δ → (q p : Path s) →
    (S₀ : Ty s) → (body : Tm (s,x)) → e = .app q p →
    Lookups γ (.defp q) (.defv (.lam S₀ body)) → Nonempty (GTy G Δ (body.substPath p) U)
  | _, _, _, _, _, .ty_var _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_all_intro _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_all_elim d₁ d₂, hd, γ, hγ, _, _, _, _, he, hl => by
      cases he
      obtain ⟨db⟩ := dcl_canon hγ d₁ hd hl
      exact ⟨gsubst_tm d₂ db⟩
  | _, _, _, _, _, .ty_new_intro _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_new_elim _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_rcd_intro _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_let _ _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_sngl _ _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_path_elim _ _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_rec_intro _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_rec_elim _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_and_intro _ _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_sub d c, hd, γ, hγ, q, p, S₀, body, he, hl =>
      match dcl_app_core d hd γ hγ q p S₀ body he hl with
      | ⟨r⟩ => ⟨.ty_sub r c⟩
  | _, _, _, _, _, .ty_claim _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_let_tree _ _ _ _, hd, _, _, _, _, _, _, _, _ => hd.elim

/-- **The application step, from the store, with declaration subsumption.**

```text
G; Δ ⊢ γ   plain; root declarations; supported justifications
d : G; Δ ⊢G q p : U   spine in the class        γ ⊢ q ⤳* λ(x : S₀) b
──────────────────────────────────────────────────────────────────────
G; Δ ⊢G b[x := p] : U
```
-/
theorem dcl_app_typed {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} (hγ : GStoreTy γ G Δ)
    (hp : hγ.plain) (hr : hγ.rootTrees) (hj : hγ.jtrees) {q p : Path s} {U : Ty s}
    (d : GTy G Δ (.app q p) U) (hd : dclApp d) {S₀ : Ty s} {body : Tm (s,x)}
    (hl : Lookups γ (.defp q) (.defv (.lam S₀ body))) :
    Nonempty (GTy G Δ (body.substPath p) U) :=
  dcl_app_core d hd γ (storeFacts hγ hp hr hj) q p S₀ body rfl hl

/-- **The application step of the pinned reduction**, with declaration subsumption. -/
theorem dcl_red_app_typed {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}
    (hγ : GStoreTy γ G Δ) (hp : hγ.plain) (hr : hγ.rootTrees) (hj : hγ.jtrees) {q p : Path s}
    {U : Ty s} (d : GTy G Δ (.app q p) U) (hd : dclApp d) {c' : PDot.Source.Conf}
    {ρ : Rename s c'.s} (hr' : PDot.Source.Red ⟨s, γ, .app q p⟩ c' ρ) :
    ∃ t' : Tm s, c' = ⟨s, γ, t'⟩ ∧ Nonempty (GTy G Δ t' U) := by
  cases hr' with
  | red_app hl => exact ⟨_, rfl, dcl_app_typed hγ hp hr hj d hd hl⟩

end DeclSub

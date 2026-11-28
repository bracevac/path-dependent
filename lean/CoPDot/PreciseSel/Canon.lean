import PreciseSel.Claims

/-!
# Path typing, subtyping and the application step, with type selections (GDOT-42, new)

The proof of GDOT-41 again, for the meaning `Mn` in which a type selection is interpreted by the
store.  **A typed path satisfies `Mn` at every type that a derivation in the class below gives
it** (`mn_path`, `mn_sub`); hence the canonical form of a function path (`sel_canon`) and the
application step (`sel_app_typed`, `sel_red_app_typed`).

**The class of derivations** (`selTy`, `selSub`, `selApp`), on the spine as in GDOT-41:

* **`subtyp_sel1 d` and `subtyp_sel2 d` are admitted when the declaration premise `d` is**
  - **a precise reading** (`precTy d`): the variable rule, unfolding of a recursive type,
    selection of a field, and subsumption by the projection of an intersection.  Then the two
    bounds are the definition `V` of the member in the store (`prec_decl`), and the rules are
    the introduction `Mn.selDef` and the precise projection `mn_sel_elim`;
  - **or the claim rule** (`gisClaim d`): then the lower rule is `Mn.selClaim` and the upper
    rule is the claimed upper bound `mn_sel_upper`.
  A declaration premise obtained otherwise, for example by subsumption between two type
  declarations, is not admitted.
* **`ty_sngl` at a type without a recursive type and without a selection on its record spine**
  (`noMuSel`).  GDOT-41 asked for no recursive type only; there a selection had the meaning
  `True`.  Here a witness at a selection unfolds a definition, which may be a recursive type,
  and the transport along an alias is not proved through it.
* **The replacement rules** when the replaced occurrence is not in a selection and not under a
  recursive type, on the spine (`replOK`); inside a function type it is arbitrary.
* **`subtyp_mu` is excluded**, as in GDOT-41.
* **A type declaration is opaque**: `subtyp_typ` is admitted and its premises are not on the
  spine.  The premises of `subtyp_all`, the argument of a call and the outer subsumptions of a
  call are arbitrary, as before.

**How this class relates to that of GDOT-41** (`spineTy`, `spineSub`).  It admits upper-bound
projections, which that class excludes.  It is narrower at three places: `subtyp_sel2` is
admitted there for every premise and here for the two kinds above; the alias rule is admitted
there at a selection; the replacement rules are admitted there for every replacement.  **No
inclusion is claimed in either direction**, and both theorems stand.

**The conditions on the store** (`StoreFacts`, `storeFacts`): the facts of every variable
(`StoreOK`, for a plain store) and `ClaimOK` of every claim (for trees with root declarations
only, justified by supported derivations).
-/

namespace PreciseSel

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl ReplDec LStep Lookups)
open SealSource
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore

/-! ## Types without a recursive type or a selection on the record spine -/

mutual
/-- No recursive type and no type selection is reached through intersections and field
declarations. -/
def noMuSel : {s : Sig} → Ty s → Prop
  | _, .top => True
  | _, .bot => True
  | _, .rcd D => noMuSelDec D
  | _, .and T U => noMuSel T ∧ noMuSel U
  | _, .sel _ _ => False
  | _, .mu _ => False
  | _, .all _ _ => True
  | _, .sngl _ => True
def noMuSelDec : {s : Sig} → Dec s → Prop
  | _, .typ _ _ _ => True
  | _, .trm _ T => noMuSel T
end

mutual
/-- **The meaning along an alias**, at such a type. -/
theorem mn_alias : {s : Sig} → (T : Ty s) → noMuSel T → {γ : Store s} → {G : Ctx s} →
    {Δ : SCl s} → {p q : Path s} → LEq γ p q → Mn γ G Δ q T → Mn γ G Δ p T
  | _, .top, _, _, _, _, _, _, _, _ => .top
  | _, .bot, _, _, _, _, _, _, _, h => nomatch h
  | _, .rcd D, hn, _, _, _, _, _, he, h => mn_alias_dec D hn he h
  | _, .and T U, hn, _, _, _, _, _, he, h =>
      match h with
      | .and h₁ h₂ => .and (mn_alias T hn.1 he h₁) (mn_alias U hn.2 he h₂)
  | _, .sel _ _, hn, _, _, _, _, _, _, _ => hn.elim
  | _, .mu _, hn, _, _, _, _, _, _, _ => hn.elim
  | _, .all _ _, _, _, _, _, _, _, he, h =>
      match h with
      | .all hf => .all (fun S₀ body hl => hf S₀ body ((he [] _).mp hl))
  | _, .sngl _, _, _, _, _, _, _, he, h =>
      match h with
      | .sngl hl => .sngl (he.trans hl)
theorem mn_alias_dec : {s : Sig} → (D : Dec s) → noMuSelDec D → {γ : Store s} → {G : Ctx s} →
    {Δ : SCl s} → {p q : Path s} → LEq γ p q → Mn γ G Δ q (.rcd D) → Mn γ G Δ p (.rcd D)
  | _, .typ _ _ _, _, _, _, _, _, _, _, _ => .typ
  | _, .trm a T, hn, _, _, _, _, _, he, h =>
      match h with
      | .fld h' => .fld (mn_alias T hn (he.sel a) h')
end

/-! ## One replacement -/

mutual
/-- **The replaced occurrence is not in a type selection and not under a recursive type**, on
the spine.  Inside a function type and inside a type declaration it is arbitrary. -/
def replOK : {s : Sig} → {p q : Path s} → {T T' : Ty s} → Repl p q T T' → Prop
  | _, _, _, _, _, .rrcd rd => replDecOK rd
  | _, _, _, _, _, .rand1 r => replOK r
  | _, _, _, _, _, .rand2 r => replOK r
  | _, _, _, _, _, .rpath => False
  | _, _, _, _, _, .rbnd _ => False
  | _, _, _, _, _, .rall1 _ => True
  | _, _, _, _, _, .rall2 _ => True
  | _, _, _, _, _, .rsngl => True
def replDecOK : {s : Sig} → {p q : Path s} → {D D' : Dec s} → ReplDec p q D D' → Prop
  | _, _, _, _, _, .rdtyp1 _ => True
  | _, _, _, _, _, .rdtyp2 _ => True
  | _, _, _, _, _, .rdtrm r => replOK r
end

mutual
/-- **The meaning along one replacement** of a path by a lookup-equivalent path. -/
theorem mn_repl : {s : Sig} → {a b : Path s} → {X Y : Ty s} → (r : Repl a b X Y) → replOK r →
    {γ : Store s} → {G : Ctx s} → {Δ : SCl s} → LEq γ a b → Bridge G Δ a b → (q : Path s) →
    Mn γ G Δ q X → Mn γ G Δ q Y
  | _, _, _, _, _, .rrcd rd, hr, _, _, _, he, hb, q, h => mn_replDec rd hr he hb q h
  | _, _, _, _, _, .rand1 r, hr, _, _, _, he, hb, q, h =>
      match h with
      | .and h₁ h₂ => .and (mn_repl r hr he hb q h₁) h₂
  | _, _, _, _, _, .rand2 r, hr, _, _, _, he, hb, q, h =>
      match h with
      | .and h₁ h₂ => .and h₁ (mn_repl r hr he hb q h₂)
  | _, _, _, _, _, .rpath, hr, _, _, _, _, _, _, _ => hr.elim
  | _, _, _, _, _, .rbnd _, hr, _, _, _, _, _, _, _ => hr.elim
  | _, _, _, _, _, .rall1 r, _, _, _, _, _, hb, _, h =>
      match h with
      | .all hf => .all (fun S₀ body hl =>
          match hf S₀ body hl, hb.bwd r with
          | ⟨db⟩, ⟨c⟩ => ⟨gnarrow c db⟩)
  | _, _, _, _, _, .rall2 r, _, _, _, _, _, hb, _, h =>
      match h with
      | .all hf => .all (fun S₀ body hl =>
          match hf S₀ body hl, hb.fwdW _ r with
          | ⟨db⟩, ⟨c⟩ => ⟨.ty_sub db c⟩)
  | _, _, _, _, _, .rsngl, _, _, _, _, he, _, _, h =>
      match h with
      | .sngl hl => .sngl (hl.trans (LEq.ext _ he))
theorem mn_replDec : {s : Sig} → {a b : Path s} → {D D' : Dec s} → (rd : ReplDec a b D D') →
    replDecOK rd → {γ : Store s} → {G : Ctx s} → {Δ : SCl s} → LEq γ a b → Bridge G Δ a b →
    (q : Path s) → Mn γ G Δ q (.rcd D) → Mn γ G Δ q (.rcd D')
  | _, _, _, _, _, .rdtyp1 _, _, _, _, _, _, _, _, _ => .typ
  | _, _, _, _, _, .rdtyp2 _, _, _, _, _, _, _, _, _ => .typ
  | _, _, _, _, _, .rdtrm r, hr, _, _, _, he, hb, _, h =>
      match h with
      | .fld h' => .fld (mn_repl r hr he hb _ h')
end

/-! ## The declaration premise of a selection rule -/

/-- A comparison that is the projection of an intersection. -/
def isAndProj {s : Sig} {G : Ctx s} {Δ : SCl s} {S U : Ty s} : GSub G Δ S U → Prop
  | .subtyp_and11 => True
  | .subtyp_and12 => True
  | _ => False

/-- A typing that is the claim rule. -/
def gisClaim {s : Sig} {G : Ctx s} {Δ : SCl s} {e : Tm s} {W : Ty s} : GTy G Δ e W → Prop
  | .ty_claim _ => True
  | _ => False

/-- **A precise reading of a path**: the variable rule, unfolding, selection of a field, and
subsumption by the projection of an intersection. -/
def precTy : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} → GTy G Δ e U →
    Prop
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
  | _, _, _, _, _, .ty_sub d c => precTy d ∧ isAndProj c
  | _, _, _, _, _, .ty_claim _ => False
  | _, _, _, _, _, .ty_let_tree _ _ _ _ => False

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

theorem precTy_var {y : BVar s .var} {T : Ty s} {h : G.lookup y = T} :
    precTy (.ty_var h : GTy G Δ (.path (.var y)) T) := by
  rw [precTy]
  trivial

theorem precTy_rec_elim {p : Path s} {T : Ty (s,x)} {d : GTy G Δ (.path p) (.mu T)} :
    precTy (.ty_rec_elim d) ↔ precTy d := by
  rw [precTy]

theorem precTy_new_elim {p : Path s} {a : Label} {T : Ty s}
    {d : GTy G Δ (.path p) (.rcd (.trm a T))} : precTy (.ty_new_elim d) ↔ precTy d := by
  rw [precTy]

theorem precTy_sub {e : Tm s} {T U : Ty s} {d : GTy G Δ e T} {c : GSub G Δ T U} :
    precTy (.ty_sub d c) ↔ precTy d ∧ isAndProj c := by
  rw [precTy]

end

/-- The projection of an intersection keeps a precise reading. -/
theorem andProj_prec {s : Sig} {G : Ctx s} {Δ : SCl s} {S U : Ty s} (c : GSub G Δ S U)
    (hc : isAndProj c) {p : Path s} (h : PrecAt G p S) : PrecAt G p U := by
  cases c with
  | subtyp_and11 => exact .and1 h
  | subtyp_and12 => exact .and2 h
  | _ => exact hc.elim

/-- **A precise reading reads the context.** -/
theorem prec_at : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    (d : GTy G Δ e U) → precTy d → (p : Path s) → e = .path p → PrecAt G p U
  | _, _, _, _, _, .ty_var h, _, _, he => by
      cases he
      exact .var h
  | _, _, _, _, _, .ty_all_intro _, hd, _, _ => by rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_all_elim _ _, hd, _, _ => by rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_new_intro _, hd, _, _ => by rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_new_elim d, hd, _, he => by
      rw [precTy] at hd
      cases he
      exact .fld (prec_at d hd _ rfl)
  | _, _, _, _, _, .ty_rcd_intro _, hd, _, _ => by rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_let _ _, hd, _, _ => by rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_sngl _ _, hd, _, _ => by rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_path_elim _ _, hd, _, _ => by rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_rec_intro _, hd, _, _ => by rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_rec_elim d, hd, _, he => by
      rw [precTy] at hd
      cases he
      exact .opn (prec_at d hd _ rfl)
  | _, _, _, _, _, .ty_and_intro _ _, hd, _, _ => by rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_sub d c, hd, p, he => by
      rw [precTy] at hd
      exact andProj_prec c hd.2 (prec_at d hd.1 p he)
  | _, _, _, _, _, .ty_claim _, hd, _, _ => by rw [precTy] at hd; exact hd.elim
  | _, _, _, _, _, .ty_let_tree _ _ _ _, hd, _, _ => by rw [precTy] at hd; exact hd.elim

/-- The claim rule: the claim. -/
theorem gclaim_inv {s : Sig} {G : Ctx s} {Δ : SCl s} {e : Tm s} {W : Ty s} (d : GTy G Δ e W)
    (hd : gisClaim d) (p : Path s) (A : Label) (S T : Ty s) (he : e = .path p)
    (hw : W = .rcd (.typ A S T)) : Δ p A = some (S, T) := by
  cases d with
  | ty_claim h =>
      cases he
      cases hw
      exact h
  | _ => exact hd.elim

/-! ## The class -/

mutual
/-- **The spine of a path typing is in the class.** -/
def selTy : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    GTy G Δ e U → Prop
  | _, _, _, _, _, .ty_var _ => True
  | _, _, _, _, _, .ty_all_intro _ => True
  | _, _, _, _, _, .ty_all_elim _ _ => True
  | _, _, _, _, _, .ty_new_intro _ => True
  | _, _, _, _, _, .ty_new_elim d => selTy d
  | _, _, _, _, _, .ty_rcd_intro d => selTy d
  | _, _, _, _, _, .ty_let _ _ => True
  | _, _, _, _, U, .ty_sngl d₁ d₂ => selTy d₁ ∧ selTy d₂ ∧ noMuSel U
  | _, _, _, _, _, .ty_path_elim d₁ _ => selTy d₁
  | _, _, _, _, _, .ty_rec_intro d => selTy d
  | _, _, _, _, _, .ty_rec_elim d => selTy d
  | _, _, _, _, _, .ty_and_intro d₁ d₂ => selTy d₁ ∧ selTy d₂
  | _, _, _, _, _, .ty_sub d c => selTy d ∧ selSub c
  | _, _, _, _, _, .ty_claim _ => True
  | _, _, _, _, _, .ty_let_tree _ _ _ _ => True
/-- **The spine of a comparison is in the class**: the two selection rules at a precise reading
or at the claim rule. -/
def selSub : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {S U : Ty s} → GSub G Δ S U → Prop
  | _, _, _, _, _, .subtyp_top => True
  | _, _, _, _, _, .subtyp_bot => True
  | _, _, _, _, _, .subtyp_refl => True
  | _, _, _, _, _, .subtyp_trans c₁ c₂ => selSub c₁ ∧ selSub c₂
  | _, _, _, _, _, .subtyp_and11 => True
  | _, _, _, _, _, .subtyp_and12 => True
  | _, _, _, _, _, .subtyp_and2 c₁ c₂ => selSub c₁ ∧ selSub c₂
  | _, _, _, _, _, .subtyp_fld c => selSub c
  | _, _, _, _, _, .subtyp_typ _ _ => True
  | _, _, _, _, _, .subtyp_sngl_pq d _ r => selTy d ∧ replOK r
  | _, _, _, _, _, .subtyp_sngl_qp d _ r => selTy d ∧ replOK r
  | _, _, _, _, _, .subtyp_sel2 d => precTy d ∨ gisClaim d
  | _, _, _, _, _, .subtyp_sel1 d => precTy d ∨ gisClaim d
  | _, _, _, _, _, .subtyp_all _ _ => True
  | _, _, _, _, _, .subtyp_mu _ => False
end

/-- **The spine of a typing of an application**: that of the typing of its function path. -/
def selApp : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    GTy G Δ e U → Prop
  | _, _, _, _, _, .ty_var _ => False
  | _, _, _, _, _, .ty_all_intro _ => False
  | _, _, _, _, _, .ty_all_elim d _ => selTy d
  | _, _, _, _, _, .ty_new_intro _ => False
  | _, _, _, _, _, .ty_new_elim _ => False
  | _, _, _, _, _, .ty_rcd_intro _ => False
  | _, _, _, _, _, .ty_let _ _ => False
  | _, _, _, _, _, .ty_sngl _ _ => False
  | _, _, _, _, _, .ty_path_elim _ _ => False
  | _, _, _, _, _, .ty_rec_intro _ => False
  | _, _, _, _, _, .ty_rec_elim _ => False
  | _, _, _, _, _, .ty_and_intro _ _ => False
  | _, _, _, _, _, .ty_sub d _ => selApp d
  | _, _, _, _, _, .ty_claim _ => False
  | _, _, _, _, _, .ty_let_tree _ _ _ _ => False

/-! ## Paths satisfy the meaning of their types -/

/-- **What the proof uses of a store**: the facts of its variables, and every claim fits. -/
structure StoreFacts {s : Sig} (γ : Store s) (G : Ctx s) (Δ : SCl s) : Prop where
  ok : StoreOK γ G Δ
  claims : ∀ (l : Path s) (A : Label) (L U : Ty s), Δ l A = some (L, U) → ClaimOK γ G Δ l A L U

/-- **From a typed store**: plain methods; trees with root declarations only, justified by
supported derivations. -/
theorem storeFacts {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} (hγ : GStoreTy γ G Δ)
    (hp : hγ.plain) (hr : hγ.rootTrees) (hj : hγ.jtrees) : StoreFacts γ G Δ :=
  ⟨storeOK hγ hp, fun _ _ _ _ hc => claims_ok hγ hr hj hc⟩

mutual
/-- **A path satisfies the meaning of every type that a derivation in the class gives it.** -/
theorem mn_path : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    (d : GTy G Δ e U) → selTy d → (γ : Store s) → StoreFacts γ G Δ → (q : Path s) →
    e = .path q → Mn γ G Δ q U
  | _, _, _, _, _, .ty_var h, _, _, hγ, _, he => by
      cases he
      exact h ▸ mn_var hγ.ok _
  | _, _, _, _, _, .ty_all_intro _, _, _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_all_elim _ _, _, _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_new_intro _, _, _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_new_elim d, hd, γ, hγ, _, he => by
      cases he
      cases mn_path d hd γ hγ _ rfl with
      | fld h' => exact h'
  | _, _, _, _, _, .ty_rcd_intro d, hd, γ, hγ, _, he => by
      cases he
      exact .fld (mn_path d hd γ hγ _ rfl)
  | _, _, _, _, _, .ty_let _ _, _, _, _, _, he => nomatch he
  | _, _, _, _, U, .ty_sngl d₁ d₂, hd, γ, hγ, _, he => by
      cases he
      cases mn_path d₁ hd.1 γ hγ _ rfl with
      | sngl hl => exact mn_alias U hd.2.2 hl (mn_path d₂ hd.2.1 γ hγ _ rfl)
  | _, _, _, _, _, .ty_path_elim d₁ _, hd, γ, hγ, _, he => by
      cases he
      cases mn_path d₁ hd γ hγ _ rfl with
      | sngl hl => exact .sngl (hl.sel _)
  | _, _, _, _, _, .ty_rec_intro d, hd, γ, hγ, _, he => by
      cases he
      exact .mu (mn_path d hd γ hγ _ rfl)
  | _, _, _, _, _, .ty_rec_elim d, hd, γ, hγ, _, he => by
      cases he
      cases mn_path d hd γ hγ _ rfl with
      | mu h' => exact h'
  | _, _, _, _, _, .ty_and_intro d₁ d₂, hd, γ, hγ, _, he => by
      cases he
      exact .and (mn_path d₁ hd.1 γ hγ _ rfl) (mn_path d₂ hd.2 γ hγ _ rfl)
  | _, _, _, _, _, .ty_sub d c, hd, γ, hγ, q, he =>
      mn_sub c hd.2 γ hγ q (mn_path d hd.1 γ hγ q he)
  | _, _, _, _, _, .ty_claim _, _, _, _, _, he => by
      cases he
      exact .typ
  | _, _, _, _, _, .ty_let_tree _ _ _ _, _, _, _, _, he => nomatch he
/-- **A comparison in the class preserves the meaning**, at every path. -/
theorem mn_sub : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {S U : Ty s} →
    (c : GSub G Δ S U) → selSub c → (γ : Store s) → StoreFacts γ G Δ → (q : Path s) →
    Mn γ G Δ q S → Mn γ G Δ q U
  | _, _, _, _, _, .subtyp_top, _, _, _, _, _ => .top
  | _, _, _, _, _, .subtyp_bot, _, _, _, _, h => nomatch h
  | _, _, _, _, _, .subtyp_refl, _, _, _, _, h => h
  | _, _, _, _, _, .subtyp_trans c₁ c₂, hc, γ, hγ, q, h =>
      mn_sub c₂ hc.2 γ hγ q (mn_sub c₁ hc.1 γ hγ q h)
  | _, _, _, _, _, .subtyp_and11, _, _, _, _, h =>
      match h with
      | .and h₁ _ => h₁
  | _, _, _, _, _, .subtyp_and12, _, _, _, _, h =>
      match h with
      | .and _ h₂ => h₂
  | _, _, _, _, _, .subtyp_and2 c₁ c₂, hc, γ, hγ, q, h =>
      .and (mn_sub c₁ hc.1 γ hγ q h) (mn_sub c₂ hc.2 γ hγ q h)
  | _, _, _, _, _, .subtyp_fld c, hc, γ, hγ, _, h =>
      match h with
      | .fld h' => .fld (mn_sub c hc γ hγ _ h')
  | _, _, _, _, _, .subtyp_typ _ _, _, _, _, _, _ => .typ
  | _, _, _, _, _, .subtyp_sngl_pq d₁ d₂ r, hc, γ, hγ, q, h => by
      cases mn_path d₁ hc.1 γ hγ _ rfl with
      | sngl hl => exact mn_repl r hc.2 hl (bridge_pq d₁ d₂) q h
  | _, _, _, _, _, .subtyp_sngl_qp d₁ d₂ r, hc, γ, hγ, q, h => by
      cases mn_path d₁ hc.1 γ hγ _ rfl with
      | sngl hl => exact mn_repl r hc.2 hl.symm (bridge_qp d₁ d₂) q h
  | _, _, _, _, _, .subtyp_sel2 d, hc, _, hγ, _, h => by
      rcases hc with hp | hcl
      · obtain ⟨_, hm⟩ := prec_decl hγ.ok (prec_at d hp _ rfl)
        exact .selDef hm h
      · exact .selClaim (gclaim_inv d hcl _ _ _ _ rfl rfl) h
  | _, _, _, _, _, .subtyp_sel1 d, hc, _, hγ, _, h => by
      rcases hc with hp | hcl
      · obtain ⟨e, hm⟩ := prec_decl hγ.ok (prec_at d hp _ rfl)
        exact e ▸ mn_sel_elim (fun _ _ hc' => hγ.claims _ _ _ _ hc') hm h
      · have hc' := gclaim_inv d hcl _ _ _ _ rfl rfl
        exact mn_sel_upper hc' (hγ.claims _ _ _ _ hc') h
  | _, _, _, _, _, .subtyp_all c₁ c₂, _, _, _, _, h =>
      match h with
      | .all hf => .all (fun S₀ body hl =>
          match hf S₀ body hl with
          | ⟨db⟩ => ⟨.ty_sub (gnarrow c₁ db) c₂⟩)
  | _, _, _, _, _, .subtyp_mu _, hc, _, _, _, _ => hc.elim
end

/-! ## The canonical form and the application step -/

/-- **The canonical form of a function path**, for a derivation in the class with selections:
the body of the function that lookup finds, under the visible parameter type at the visible
result type. -/
theorem sel_canon {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} (hf : StoreFacts γ G Δ)
    {q : Path s} {S : Ty s} {T : Ty (s,x)} (d : GTy G Δ (.path q) (.all S T)) (hd : selTy d)
    {S₀ : Ty s} {body : Tm (s,x)} (hl : Lookups γ (.defp q) (.defv (.lam S₀ body))) :
    Nonempty (GTy (G.cons S) Δ.lift body T) := by
  cases mn_path d hd γ hf q rfl with
  | all h => exact h S₀ body hl

/-- The application step, by recursion on a derivation of the call in the class. -/
theorem sel_app_core : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    (d : GTy G Δ e U) → selApp d → (γ : Store s) → StoreFacts γ G Δ → (q p : Path s) →
    (S₀ : Ty s) → (body : Tm (s,x)) → e = .app q p →
    Lookups γ (.defp q) (.defv (.lam S₀ body)) → Nonempty (GTy G Δ (body.substPath p) U)
  | _, _, _, _, _, .ty_var _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_all_intro _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_all_elim d₁ d₂, hd, γ, hγ, _, _, _, _, he, hl => by
      cases he
      obtain ⟨db⟩ := sel_canon hγ d₁ hd hl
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
      match sel_app_core d hd γ hγ q p S₀ body he hl with
      | ⟨r⟩ => ⟨.ty_sub r c⟩
  | _, _, _, _, _, .ty_claim _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_let_tree _ _ _ _, hd, _, _, _, _, _, _, _, _ => hd.elim

/-- **The application step, from the store, with type selections.**

```text
G; Δ ⊢ γ   plain; root declarations; supported justifications
d : G; Δ ⊢G q p : U   spine in the class with selections        γ ⊢ q ⤳* λ(x : S₀) b
──────────────────────────────────────────────────────────────────────────────────────
G; Δ ⊢G b[x := p] : U
```
-/
theorem sel_app_typed {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} (hγ : GStoreTy γ G Δ)
    (hp : hγ.plain) (hr : hγ.rootTrees) (hj : hγ.jtrees) {q p : Path s} {U : Ty s}
    (d : GTy G Δ (.app q p) U) (hd : selApp d) {S₀ : Ty s} {body : Tm (s,x)}
    (hl : Lookups γ (.defp q) (.defv (.lam S₀ body))) :
    Nonempty (GTy G Δ (body.substPath p) U) :=
  sel_app_core d hd γ (storeFacts hγ hp hr hj) q p S₀ body rfl hl

/-- **The application step of the pinned reduction**, with type selections. -/
theorem sel_red_app_typed {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}
    (hγ : GStoreTy γ G Δ) (hp : hγ.plain) (hr : hγ.rootTrees) (hj : hγ.jtrees) {q p : Path s}
    {U : Ty s} (d : GTy G Δ (.app q p) U) (hd : selApp d) {c' : PDot.Source.Conf}
    {ρ : Rename s c'.s} (hr' : PDot.Source.Red ⟨s, γ, .app q p⟩ c' ρ) :
    ∃ t' : Tm s, c' = ⟨s, γ, t'⟩ ∧ Nonempty (GTy G Δ t' U) := by
  cases hr' with
  | red_app hl => exact ⟨_, rfl, sel_app_typed hγ hp hr hj d hd hl⟩

end PreciseSel

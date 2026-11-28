import OuterStore.Lookup

/-!
# The typing of a looked-up function body, and the application step (GDOT-41, new)

**The target statement** (`GDOT-41.md`, §1):

```text
G; Δ ⊢ γ        G; Δ ⊢G q p : U        γ ⊢ q ⤳* λ(x : S₀) b
──────────────────────────────────────────────────────────────
G; Δ ⊢G b[x := p] : U
```

**What is proved without any condition on the derivation.**

* `app_inv`: a typing of an application, through any number of outer subsumptions, is a typing
  of the function path at a function type, a typing of the argument at its parameter type, and
  a comparison of the instantiated result type with the type of the application.
* `app_of_canon`: **the target statement follows from one statement about the function path
  and the looked-up body**, `CanonAt G Δ q b`: *whenever `q` has a function type `∀(x : S) T`,
  the body `b` is typed under `x : S` at `T`.*  The proof is the inversion and the accepted
  substitution theorem (`gsubst_tm`); it does not look at the store.
* `app_of_canonical`: so the target statement holds for every call of a store that has
  `CanonicalForms γ G Δ`, the canonical statement at every path and every function value that
  lookup finds there.  **`CanonicalForms` for every typed store is the open obligation.**

**What is proved from the store** (`canon`, `app_typed`).  For a typed store with plain method
definitions, the canonical statement holds for **every derivation of the function path whose
spine has**

1. no projection of an upper bound out of a type selection (`subtyp_sel1`),
2. no comparison of two recursive types (`subtyp_mu`),
3. no use of the alias rule `ty_sngl` at a type that has a recursive type on its record spine
   (`noMu`).

The **spine** of a derivation (`spineTy`, `spineSub`) is the part that the interpretation
`Sem` reads: the path rules, `ty_sub`, and under it transitivity, intersections and field
subtyping.  **The premises of the function-subtyping rule are not on the spine**: the two
comparisons of `subtyp_all`, the argument typing of a call, the outer subsumption of a call,
the bounds of a type declaration and the typing behind a lower-bound injection are arbitrary
derivations of the accepted judgments, with upper-bound projections, recursive subtyping and
claims.  So the class has function types obtained by subsumption with a parameter type that is
not the annotation of the stored function, member selection, intersections, unfolding and
folding of recursive types, aliases, and the two singleton replacement rules.

The proof is the usual one for a logical predicate: `sem_path` and `sem_sub` show, by recursion
on the derivation, that a path satisfies the interpretation of each type it is given on the
spine.  At the function-subtyping rule the body is **narrowed** to the smaller parameter type
and subsumed to the larger result type, by the structural lemmas of `OuterStore/Structure.lean`.
At the two replacement rules, `sem_repl` moves the interpretation along one replacement: a
function type by the replacement rule itself in the other direction and under the parameter;
a recursive type by substituting the replacement at the path; a singleton by lookup
equivalence.

**The three exclusions.**  `Sem` interprets a type selection by `True`, and the upper-bound
projection does not preserve that interpretation: `sel1_not_sem` in `OuterStore/Instances.lean`
is a typed store with a derivable comparison `b.A <: ⊥` that it does not follow.  The pDOT proof
treats that rule by another route: tight typing, where a selection is compared only with the
definition of its member, and the passage from general to tight typing through invertible
typing.  That development is not ported here; with claims it would have one more case, for a
claimed bound.  The rule for recursive types has its premise in avoiding mode under a self, and
the alias rule at a recursive type relates the unfolding at one path to the unfolding at an
aliased path; this module does not prove the interpretation closed under either.  **None of the
three is shown to make the application step fail.**  `detour` in `OuterStore/Instances.lean` is
a derivation outside the class whose reduct is typed.
-/

namespace OuterStore

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl ReplDec LStep Lookups)
open SealSource
open OpenedRec
open OpenedAlloc
open AllocSubst

/-! ## Types without a recursive type on the record spine -/

mutual
/-- No recursive type is reached through intersections and field declarations. -/
def noMu : {s : Sig} → Ty s → Prop
  | _, .top => True
  | _, .bot => True
  | _, .rcd D => noMuDec D
  | _, .and T U => noMu T ∧ noMu U
  | _, .sel _ _ => True
  | _, .mu _ => False
  | _, .all _ _ => True
  | _, .sngl _ => True
def noMuDec : {s : Sig} → Dec s → Prop
  | _, .typ _ _ _ => True
  | _, .trm _ T => noMu T
end

mutual
/-- **The interpretation along an alias**, at a type with no recursive type on its spine. -/
theorem sem_alias : {s : Sig} → (T : Ty s) → noMu T → {γ : Store s} → {G : Ctx s} →
    {Δ : SCl s} → {p q : Path s} → LEq γ p q → Sem γ G Δ q T → Sem γ G Δ p T
  | _, .top, _, _, _, _, _, _, _, _ => sem_top
  | _, .bot, _, _, _, _, _, _, _, h => absurd h sem_bot
  | _, .rcd D, hn, _, _, _, _, _, he, h => sem_alias_dec D hn he h
  | _, .and T U, hn, _, _, _, _, _, he, h =>
      sem_and.mpr ⟨sem_alias T hn.1 he (sem_and.mp h).1, sem_alias U hn.2 he (sem_and.mp h).2⟩
  | _, .sel _ _, _, _, _, _, _, _, _, _ => sem_sel
  | _, .mu _, hn, _, _, _, _, _, _, _ => hn.elim
  | _, .all _ _, _, _, _, _, _, _, he, h =>
      sem_all.mpr (fun S₀ body hl => sem_all.mp h S₀ body ((he [] _).mp hl))
  | _, .sngl _, _, _, _, _, _, _, he, h => sem_sngl.mpr (he.trans (sem_sngl.mp h))
theorem sem_alias_dec : {s : Sig} → (D : Dec s) → noMuDec D → {γ : Store s} → {G : Ctx s} →
    {Δ : SCl s} → {p q : Path s} → LEq γ p q → Sem γ G Δ q (.rcd D) → Sem γ G Δ p (.rcd D)
  | _, .typ _ _ _, _, _, _, _, _, _, _, _ => sem_typ
  | _, .trm a T, hn, _, _, _, _, _, he, h =>
      sem_fld.mpr (sem_alias T hn (he.sel a) (sem_fld.mp h))
end

/-! ## One replacement -/

/-- **The comparisons that a replacement of `a` by `b` gives**, in both directions, and forward
under one more variable. -/
structure Bridge {s : Sig} (G : Ctx s) (Δ : SCl s) (a b : Path s) : Prop where
  fwd : ∀ {X Y : Ty s}, Repl a b X Y → Nonempty (GSub G Δ X Y)
  bwd : ∀ {X Y : Ty s}, Repl a b X Y → Nonempty (GSub G Δ Y X)
  fwdW : ∀ (S : Ty s) {X Y : Ty (s,x)}, Repl a.weaken b.weaken X Y →
    Nonempty (GSub (G.cons S) Δ.lift X Y)

/-- From `p : q.type` and a typing of `q`: the replacement of `p` by `q`. -/
theorem bridge_pq {s : Sig} {G : Ctx s} {Δ : SCl s} {p q : Path s} {U : Ty s}
    (d₁ : GTy G Δ (.path p) (.sngl q)) (d₂ : GTy G Δ (.path q) U) : Bridge G Δ p q where
  fwd r := ⟨.subtyp_sngl_pq d₁ d₂ r⟩
  bwd r := ⟨.subtyp_sngl_qp d₁ d₂ r.swap⟩
  fwdW := fun S {_ _} r =>
    ⟨.subtyp_sngl_pq (gweaken S (fun _ _ => none) d₁) (gweaken S (fun _ _ => none) d₂) r⟩

/-- From `p : q.type` and a typing of `q`: the replacement of `q` by `p`. -/
theorem bridge_qp {s : Sig} {G : Ctx s} {Δ : SCl s} {p q : Path s} {U : Ty s}
    (d₁ : GTy G Δ (.path p) (.sngl q)) (d₂ : GTy G Δ (.path q) U) : Bridge G Δ q p where
  fwd r := ⟨.subtyp_sngl_qp d₁ d₂ r⟩
  bwd r := ⟨.subtyp_sngl_pq d₁ d₂ r.swap⟩
  fwdW := fun S {_ _} r =>
    ⟨.subtyp_sngl_qp (gweaken S (fun _ _ => none) d₁) (gweaken S (fun _ _ => none) d₂) r⟩

/-- **The interpretation along one replacement** of a path by a lookup-equivalent path. -/
theorem sem_repl {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {a b : Path s}
    (he : LEq γ a b) (hb : Bridge G Δ a b) : ∀ (n : Nat) {X Y : Ty s}, tySize X ≤ n →
    Repl a b X Y → ∀ q : Path s, Sem γ G Δ q X → Sem γ G Δ q Y
  | 0, X, _, hn, _, _, _ => absurd (Nat.lt_of_lt_of_le (tySize_pos X) hn) (Nat.lt_irrefl 0)
  | n + 1, _, _, hn, r, q, h => by
      cases r with
      | rrcd rd =>
          cases rd with
          | rdtyp1 _ => exact sem_typ
          | rdtyp2 _ => exact sem_typ
          | rdtrm r' =>
              simp only [tySize, decSize] at hn
              exact sem_fld.mpr
                (sem_repl he hb n (Nat.le_of_succ_le (Nat.le_of_succ_le_succ hn)) r' _
                  (sem_fld.mp h))
      | rand1 r' =>
          simp only [tySize] at hn
          exact sem_and.mpr
            ⟨sem_repl he hb n
                (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_succ_le_succ hn)) r' q
                (sem_and.mp h).1,
              (sem_and.mp h).2⟩
      | rand2 r' =>
          simp only [tySize] at hn
          exact sem_and.mpr
            ⟨(sem_and.mp h).1,
              sem_repl he hb n
                (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_succ_le_succ hn)) r' q
                (sem_and.mp h).2⟩
      | rpath => exact sem_sel
      | rbnd r' =>
          simp only [tySize] at hn
          have r'' := Repl.subst r' (PathSubst.one q)
          rw [Path.subst_one, Path.subst_one, Path.weaken_substPath, Path.weaken_substPath]
            at r''
          refine sem_mu.mpr (sem_repl he hb n ?_ r'' q (sem_mu.mp h))
          show tySize (Ty.subst _ _) ≤ n
          rw [tySize_subst]
          exact Nat.le_of_succ_le_succ hn
      | rall1 r' =>
          refine sem_all.mpr (fun S₀ body hl => ?_)
          obtain ⟨db⟩ := sem_all.mp h S₀ body hl
          obtain ⟨c⟩ := hb.bwd r'
          exact ⟨gnarrow c db⟩
      | rall2 r' =>
          refine sem_all.mpr (fun S₀ body hl => ?_)
          obtain ⟨db⟩ := sem_all.mp h S₀ body hl
          obtain ⟨c⟩ := hb.fwdW _ r'
          exact ⟨.ty_sub db c⟩
      | rsngl => exact sem_sngl.mpr ((sem_sngl.mp h).trans (LEq.ext _ he))

/-! ## The spine of a derivation -/

mutual
/-- **The spine of a path typing is in the class.**  Stated on every derivation; a rule that
concludes no path has no condition. -/
def spineTy : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    GTy G Δ e U → Prop
  | _, _, _, _, _, .ty_var _ => True
  | _, _, _, _, _, .ty_all_intro _ => True
  | _, _, _, _, _, .ty_all_elim _ _ => True
  | _, _, _, _, _, .ty_new_intro _ => True
  | _, _, _, _, _, .ty_new_elim d => spineTy d
  | _, _, _, _, _, .ty_rcd_intro d => spineTy d
  | _, _, _, _, _, .ty_let _ _ => True
  -- the alias rule: both premises, and no recursive type on the spine of the type
  | _, _, _, _, U, .ty_sngl d₁ d₂ => spineTy d₁ ∧ spineTy d₂ ∧ noMu U
  | _, _, _, _, _, .ty_path_elim d₁ _ => spineTy d₁
  | _, _, _, _, _, .ty_rec_intro d => spineTy d
  | _, _, _, _, _, .ty_rec_elim d => spineTy d
  | _, _, _, _, _, .ty_and_intro d₁ d₂ => spineTy d₁ ∧ spineTy d₂
  | _, _, _, _, _, .ty_sub d c => spineTy d ∧ spineSub c
  | _, _, _, _, _, .ty_claim _ => True
  | _, _, _, _, _, .ty_let_tree _ _ _ _ => True
/-- **The spine of a comparison is in the class**: no upper-bound projection and no comparison
of recursive types, through transitivity, intersections and fields.  The premises of the
function rule, of a type declaration and of a lower-bound injection have no condition. -/
def spineSub : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {S U : Ty s} → GSub G Δ S U → Prop
  | _, _, _, _, _, .subtyp_top => True
  | _, _, _, _, _, .subtyp_bot => True
  | _, _, _, _, _, .subtyp_refl => True
  | _, _, _, _, _, .subtyp_trans c₁ c₂ => spineSub c₁ ∧ spineSub c₂
  | _, _, _, _, _, .subtyp_and11 => True
  | _, _, _, _, _, .subtyp_and12 => True
  | _, _, _, _, _, .subtyp_and2 c₁ c₂ => spineSub c₁ ∧ spineSub c₂
  | _, _, _, _, _, .subtyp_fld c => spineSub c
  | _, _, _, _, _, .subtyp_typ _ _ => True
  | _, _, _, _, _, .subtyp_sngl_pq d _ _ => spineTy d
  | _, _, _, _, _, .subtyp_sngl_qp d _ _ => spineTy d
  | _, _, _, _, _, .subtyp_sel2 _ => True
  | _, _, _, _, _, .subtyp_sel1 _ => False
  | _, _, _, _, _, .subtyp_all _ _ => True
  | _, _, _, _, _, .subtyp_mu _ => False
end

/-- **The spine of a typing of an application**: the spine of the typing of its function path.
The argument typing and every outer subsumption are arbitrary. -/
def spineApp : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    GTy G Δ e U → Prop
  | _, _, _, _, _, .ty_var _ => False
  | _, _, _, _, _, .ty_all_intro _ => False
  | _, _, _, _, _, .ty_all_elim d _ => spineTy d
  | _, _, _, _, _, .ty_new_intro _ => False
  | _, _, _, _, _, .ty_new_elim _ => False
  | _, _, _, _, _, .ty_rcd_intro _ => False
  | _, _, _, _, _, .ty_let _ _ => False
  | _, _, _, _, _, .ty_sngl _ _ => False
  | _, _, _, _, _, .ty_path_elim _ _ => False
  | _, _, _, _, _, .ty_rec_intro _ => False
  | _, _, _, _, _, .ty_rec_elim _ => False
  | _, _, _, _, _, .ty_and_intro _ _ => False
  | _, _, _, _, _, .ty_sub d _ => spineApp d
  | _, _, _, _, _, .ty_claim _ => False
  | _, _, _, _, _, .ty_let_tree _ _ _ _ => False

/-! ## Paths satisfy the interpretation of their types -/

mutual
/-- **A path satisfies the interpretation of every type that a derivation in the class gives
it.** -/
theorem sem_path : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    (d : GTy G Δ e U) → spineTy d → (γ : Store s) → StoreOK γ G Δ → (q : Path s) →
    e = .path q → Sem γ G Δ q U
  | _, _, _, _, _, .ty_var h, _, _, hγ, _, he => by
      cases he
      exact h ▸ sem_var hγ _
  | _, _, _, _, _, .ty_all_intro _, _, _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_all_elim _ _, _, _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_new_intro _, _, _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_new_elim d, hd, γ, hγ, _, he => by
      cases he
      exact sem_fld.mp (sem_path d hd γ hγ _ rfl)
  | _, _, _, _, _, .ty_rcd_intro d, hd, γ, hγ, _, he => by
      cases he
      exact sem_fld.mpr (sem_path d hd γ hγ _ rfl)
  | _, _, _, _, _, .ty_let _ _, _, _, _, _, he => nomatch he
  | _, _, _, _, U, .ty_sngl d₁ d₂, hd, γ, hγ, _, he => by
      cases he
      exact sem_alias U hd.2.2 (sem_sngl.mp (sem_path d₁ hd.1 γ hγ _ rfl))
        (sem_path d₂ hd.2.1 γ hγ _ rfl)
  | _, _, _, _, _, .ty_path_elim d₁ _, hd, γ, hγ, _, he => by
      cases he
      exact sem_sngl.mpr ((sem_sngl.mp (sem_path d₁ hd γ hγ _ rfl)).sel _)
  | _, _, _, _, _, .ty_rec_intro d, hd, γ, hγ, _, he => by
      cases he
      exact sem_mu.mpr (sem_path d hd γ hγ _ rfl)
  | _, _, _, _, _, .ty_rec_elim d, hd, γ, hγ, _, he => by
      cases he
      exact sem_mu.mp (sem_path d hd γ hγ _ rfl)
  | _, _, _, _, _, .ty_and_intro d₁ d₂, hd, γ, hγ, _, he => by
      cases he
      exact sem_and.mpr ⟨sem_path d₁ hd.1 γ hγ _ rfl, sem_path d₂ hd.2 γ hγ _ rfl⟩
  | _, _, _, _, _, .ty_sub d c, hd, γ, hγ, q, he =>
      sem_sub c hd.2 γ hγ q (sem_path d hd.1 γ hγ q he)
  | _, _, _, _, _, .ty_claim _, _, _, _, _, he => by
      cases he
      exact sem_typ
  | _, _, _, _, _, .ty_let_tree _ _ _ _, _, _, _, _, he => nomatch he
/-- **A comparison in the class preserves the interpretation**, at every path. -/
theorem sem_sub : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {S U : Ty s} →
    (c : GSub G Δ S U) → spineSub c → (γ : Store s) → StoreOK γ G Δ → (q : Path s) →
    Sem γ G Δ q S → Sem γ G Δ q U
  | _, _, _, _, _, .subtyp_top, _, _, _, _, _ => sem_top
  | _, _, _, _, _, .subtyp_bot, _, _, _, _, h => absurd h sem_bot
  | _, _, _, _, _, .subtyp_refl, _, _, _, _, h => h
  | _, _, _, _, _, .subtyp_trans c₁ c₂, hc, γ, hγ, q, h =>
      sem_sub c₂ hc.2 γ hγ q (sem_sub c₁ hc.1 γ hγ q h)
  | _, _, _, _, _, .subtyp_and11, _, _, _, _, h => (sem_and.mp h).1
  | _, _, _, _, _, .subtyp_and12, _, _, _, _, h => (sem_and.mp h).2
  | _, _, _, _, _, .subtyp_and2 c₁ c₂, hc, γ, hγ, q, h =>
      sem_and.mpr ⟨sem_sub c₁ hc.1 γ hγ q h, sem_sub c₂ hc.2 γ hγ q h⟩
  | _, _, _, _, _, .subtyp_fld c, hc, γ, hγ, _, h =>
      sem_fld.mpr (sem_sub c hc γ hγ _ (sem_fld.mp h))
  | _, _, _, _, _, .subtyp_typ _ _, _, _, _, _, _ => sem_typ
  | _, _, _, _, _, .subtyp_sngl_pq d₁ d₂ r, hc, γ, hγ, q, h =>
      sem_repl (sem_sngl.mp (sem_path d₁ hc γ hγ _ rfl)) (bridge_pq d₁ d₂) _ (Nat.le_refl _) r
        q h
  | _, _, _, _, _, .subtyp_sngl_qp d₁ d₂ r, hc, γ, hγ, q, h =>
      sem_repl (sem_sngl.mp (sem_path d₁ hc γ hγ _ rfl)).symm (bridge_qp d₁ d₂) _
        (Nat.le_refl _) r q h
  | _, _, _, _, _, .subtyp_sel2 _, _, _, _, _, _ => sem_sel
  | _, _, _, _, _, .subtyp_sel1 _, hc, _, _, _, _ => hc.elim
  | _, _, _, _, _, .subtyp_all c₁ c₂, _, _, _, _, h =>
      sem_all.mpr (fun S₀ body hl =>
        match sem_all.mp h S₀ body hl with
        | ⟨db⟩ => ⟨.ty_sub (gnarrow c₁ db) c₂⟩)
  | _, _, _, _, _, .subtyp_mu _, hc, _, _, _, _ => hc.elim
end

/-! ## The canonical form of a function path -/

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-- **The canonical form, from the store.**  In a typed store with plain method definitions, a
path with a function type by a derivation in the class, and a function value that the lookup
closure of the call rule finds at it: **the body is typed under the visible parameter type at
the visible result type**, in the context and claims of the call.  The annotation `S₀` of the
stored function is not constrained. -/
theorem canon (hγ : GStoreTy γ G Δ) (hp : hγ.plain) {q : Path s} {S : Ty s} {T : Ty (s,x)}
    (d : GTy G Δ (.path q) (.all S T)) (hd : spineTy d) {S₀ : Ty s} {body : Tm (s,x)}
    (hl : Lookups γ (.defp q) (.defv (.lam S₀ body))) :
    Nonempty (GTy (G.cons S) Δ.lift body T) :=
  sem_all.mp (sem_path d hd γ (storeOK hγ hp) q rfl) S₀ body hl

/-- **The canonical statement for one function path and one body**: whenever the path has a
function type, the body is typed under its parameter type at its result type. -/
def CanonAt (G : Ctx s) (Δ : SCl s) (q : Path s) (body : Tm (s,x)) : Prop :=
  ∀ (S : Ty s) (T : Ty (s,x)), GTy G Δ (.path q) (.all S T) →
    Nonempty (GTy (G.cons S) Δ.lift body T)

/-- **The canonical statement of a store**: at every path, for every function value that
lookup finds there.  For every typed store this is the open obligation. -/
def CanonicalForms (γ : Store s) (G : Ctx s) (Δ : SCl s) : Prop :=
  ∀ (q : Path s) (S₀ : Ty s) (body : Tm (s,x)),
    Lookups γ (.defp q) (.defv (.lam S₀ body)) → CanonAt G Δ q body

end

/-! ## The application step -/

/-- **Inversion of the typing of an application**, through its outer subsumptions. -/
theorem app_inv : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    GTy G Δ e U → ∀ (q p : Path s), e = .app q p →
    ∃ (S : Ty s) (T : Ty (s,x)), Nonempty (GTy G Δ (.path q) (.all S T)) ∧
      Nonempty (GTy G Δ (.path p) S) ∧ Nonempty (GSub G Δ (T.substPath p) U)
  | _, _, _, _, _, .ty_var _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_all_intro _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_all_elim d₁ d₂, _, _, he => by
      cases he
      exact ⟨_, _, ⟨d₁⟩, ⟨d₂⟩, ⟨.subtyp_refl⟩⟩
  | _, _, _, _, _, .ty_new_intro _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_new_elim _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_rcd_intro _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_let _ _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_sngl _ _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_path_elim _ _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_rec_intro _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_rec_elim _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_and_intro _ _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_sub d c, q, p, he =>
      match app_inv d q p he with
      | ⟨S, T, h₁, h₂, ⟨c'⟩⟩ => ⟨S, T, h₁, h₂, ⟨.subtyp_trans c' c⟩⟩
  | _, _, _, _, _, .ty_claim _, _, _, he => nomatch he
  | _, _, _, _, _, .ty_let_tree _ _ _ _, _, _, he => nomatch he

/-- **The application step from the canonical statement**, for any derivation of the call: the
looked-up body, with the argument for its parameter, at the type of the call, in the context and
claims of the call. -/
theorem app_of_canon {s : Sig} {G : Ctx s} {Δ : SCl s} {q p : Path s} {U : Ty s}
    {body : Tm (s,x)} (d : GTy G Δ (.app q p) U) (hc : CanonAt G Δ q body) :
    Nonempty (GTy G Δ (body.substPath p) U) := by
  obtain ⟨S, T, ⟨d₁⟩, ⟨d₂⟩, ⟨c⟩⟩ := app_inv d q p rfl
  obtain ⟨db⟩ := hc S T d₁
  exact ⟨.ty_sub (gsubst_tm d₂ db) c⟩

/-- **The target statement, for a store with the canonical statement.** -/
theorem app_of_canonical {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}
    (hc : CanonicalForms γ G Δ) {q p : Path s} {U : Ty s} (d : GTy G Δ (.app q p) U)
    {S₀ : Ty s} {body : Tm (s,x)} (hl : Lookups γ (.defp q) (.defv (.lam S₀ body))) :
    Nonempty (GTy G Δ (body.substPath p) U) :=
  app_of_canon d (hc q S₀ body hl)

/-- The application step, by recursion on a derivation of the call in the class. -/
theorem app_typed_core : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    (d : GTy G Δ e U) → spineApp d → (γ : Store s) → StoreOK γ G Δ → (q p : Path s) →
    (S₀ : Ty s) → (body : Tm (s,x)) → e = .app q p →
    Lookups γ (.defp q) (.defv (.lam S₀ body)) → Nonempty (GTy G Δ (body.substPath p) U)
  | _, _, _, _, _, .ty_var _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_all_intro _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_all_elim d₁ d₂, hd, γ, hγ, _, _, S₀, body, he, hl => by
      cases he
      obtain ⟨db⟩ := sem_all.mp (sem_path d₁ hd γ hγ _ rfl) S₀ body hl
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
      match app_typed_core d hd γ hγ q p S₀ body he hl with
      | ⟨r⟩ => ⟨.ty_sub r c⟩
  | _, _, _, _, _, .ty_claim _, hd, _, _, _, _, _, _, _, _ => hd.elim
  | _, _, _, _, _, .ty_let_tree _ _ _ _, hd, _, _, _, _, _, _, _, _ => hd.elim

/-- **The application step, from the store.**

```text
G; Δ ⊢ γ  (plain methods)      d : G; Δ ⊢G q p : U  (spine in the class)      γ ⊢ q ⤳* λ(x : S₀) b
─────────────────────────────────────────────────────────────────────────────────────────────────
G; Δ ⊢G b[x := p] : U
```

The body is the one that the lookup closure of `Red.red_app` produces.  The context, the claims,
the argument and the type are those of the call.  No typing of the body or of the reduct is a
hypothesis. -/
theorem app_typed {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} (hγ : GStoreTy γ G Δ)
    (hp : hγ.plain) {q p : Path s} {U : Ty s} (d : GTy G Δ (.app q p) U) (hd : spineApp d)
    {S₀ : Ty s} {body : Tm (s,x)} (hl : Lookups γ (.defp q) (.defv (.lam S₀ body))) :
    Nonempty (GTy G Δ (body.substPath p) U) :=
  app_typed_core d hd γ (storeOK hγ hp) q p S₀ body rfl hl

/-- **The application step of the pinned reduction, from the store.**  A step of `Red` from an
application in a typed plain store, for a derivation of the application in the class: the store
is unchanged and the term of the next configuration has the type of the application, in the
same context and claims. -/
theorem red_app_typed {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} (hγ : GStoreTy γ G Δ)
    (hp : hγ.plain) {q p : Path s} {U : Ty s} (d : GTy G Δ (.app q p) U) (hd : spineApp d)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, .app q p⟩ c' ρ) :
    ∃ t' : Tm s, c' = ⟨s, γ, t'⟩ ∧ Nonempty (GTy G Δ t' U) := by
  cases hr with
  | red_app hl => exact ⟨_, rfl, app_typed hγ hp d hd hl⟩

end OuterStore

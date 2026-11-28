import SealSource.Rules
import SealSource.Coverage
import SealSource.Fresh

/-!
# Elaboration of the source rules into admissible terms (GDOT-8; nested metadata since GDOT-17)

Every derivation of the source judgments of `SealSource/Rules.lean` has an annotation in the
calculus of GDOT-20, where a sealed literal carries a certificate: typed at the same type, with
exact erasure, and backed by every seal table that **matches** the claim environment.  The
annotation is chosen before the table.

*Changed for GDOT-21.*  The target is the calculus of GDOT-20, and the source judgment has the
rule `ty_new_pub` in place of `ty_new_tree`.

* `BAnnot`: the sealed form of a value carries **path evidence `Q` for the allocation variable**,
  typed under that variable at the weakened type of the term, with `Q.path = x`, where it carried
  a coercion.  The ordinary form, and with it `BAnnot.lam`, is unchanged.
* `BAnnot.sub`: subsumption at a sealed literal **casts the certificate** by the weakened
  coercion; the metadata are kept.
* `BAnnot.init`, `ordinary_wrap`: unchanged in statement.  An ordinary initializer has an empty
  `bound`, also when it is a certified literal: the identity cast is outside the literal.
* `selab`, case `ty_new_pub`: the definitions are elaborated with the claims of the tree; the
  metadata come from `tree_elab`; **the certificate is the evidence of the third premise**, a
  path derivation under the allocation variable, elaborated by the same recursion.  The
  definitions and the certificate are backed by one table, the table collected from the
  metadata over any table that matches `Δ` (`matches_tree`).  The definitions, the metadata and
  the certificate are chosen before that table.
* `selab`, case `ty_let_tree`: the literal of a direct `let` is the old form `valSc … id`, the
  sealed literal whose certificate is its allocation variable under the identity.
* `new_pub_annot`, `new_pub_sub_annot`, `new_pub_let_annot`, `new_tree_annot`: what the value rule
  elaborates to, where it stands, under a subsumption and as the initializer of an ordinary
  `let`.

`tree_elab`, the two modes, `Matches` and everything before `BAnnot` is the accepted text of
GDOT-18.  The cases of the other rules are unchanged.

*Changed for GDOT-18.*  The rule `ty_new_tree` is elaborated to a sealed literal term in the
position of the literal.  For that the contract of a value has a second form (`BAnnot`), and the
three uses of the old contract are separated:

* `BAnnot.lam`: the annotation of a source function is an annotated function with its typed
  body.  The definition rule for a function field needs that function itself, not some typed
  term with the same erasure.
* `BAnnot.tm`: the annotated term of any form; for a literal with a tree, the sealed literal.
  Used for the body of a function, a continuation, and the whole term.
* `BAnnot.init`, `ordinary_wrap`: **the annotation of an ordinary initializer has an empty
  `bound`.**  A sealed literal is put under an identity cast, outside the literal.  The ordinary
  `let` is then elaborated as before: its continuation is backed in the lifted table, and the
  bound variable gets no entry.
* `BAnnot.sub`: subsumption at a sealed literal composes the coercion; the metadata are kept.

* `new_tree_annot`, `ordinary_let_annot`: what the value rule and an ordinary `let` elaborate
  to, stated on their own.

(In GDOT-18 the core, `bound` and the machine were unchanged, and `tree_elab` and everything
before `BAnnot` was the accepted text of GDOT-17.)

*Changed for GDOT-17.*  Claims and tables are keyed by a path; justification mode has the level
of one allocation root; the rule `ty_let_tree` is elaborated to a sealed literal term that
carries the metadata of its whole tree.  The cases of the other rules are the accepted ones.

* `unweaken_eq`, `level_eq`, `fieldPath_eq`: the source-side helpers of `Rules.lean` are the
  functions of the core (`strengthen`, `lvl`, `selPath`).
* `Matches Δ Ξ`: every entry of the claim environment is an entry of the table **at the same
  path** with the same bounds.  The coercions of the table are not looked at.  `Matches.cons`,
  `Matches.lift`.
* `jpath`, `jsub`: **justification mode elaborates to restricted evidence.**  The coercion of a
  derivation of `JSub n` is typed, reads only the variable of level `n` as evidence
  (`OnlyRoot n`), is below `n` (`coBelow n`), and is backed by every matching table.  These are
  the conditions of the core on the two coercions of a seal at any node of a tree.
* `npath`, `nsub` (GDOT-10): avoiding mode.
* **The tree.**  `decl`, `shape`: the declarations of metadata.  `flat_shape`: flattening
  commutes with `shape`, so the flattened source tree is the flattened metadata without its
  coercions.  `claims_flatTab`, `matches_tree`: **the claims of the source tree match the table
  collected from the metadata**, at the full paths.  `keyCoh_of_nodup`: no duplicate key gives
  coherence on full keys.  `get_typ_of_erase`, `get_new_of_erase`: a definition found in the
  erasure is found in the annotated definitions, a nested literal with a body whose erasure is
  the source body.
* `shape_esubst`, `matches_subst`, `tree_elab_subst`: **calls.**  `shape` commutes with the
  substitution of the core, so after any substitution of the outer scope the claims of the
  substituted source tree match the table collected from the substituted metadata, and the
  constructed metadata satisfy the accepted substitution theorems of the core, with no hypothesis
  on the substitution.  No source preservation theorem is used or needed: a source derivation
  gives one admissible annotation, and the machine of the core executes it.
* `tree_elab`, `kids_elab`: **a derivation of `TreeTy n` gives metadata**, for any annotated
  definitions `dsA` whose erasure is the source definitions: metadata with the shape of the
  source tree that are typed (`MetaTy`, at every relation `J`), satisfy the context-free
  conditions at `n` (`MetaOk`), and are backed over every matching table (`MetaBacked`).  The
  annotated definitions are a parameter: the stored body of a nested literal, as the fresh-self
  rule adjusts it by `openRoot`, is used as it is, and only its erasure is asked.
* `selab`, `selab_sub`, `selab_def`, `selab_defs`: the four judgments.  `ty_claim` gives the
  claim `sld l A L U`.  `ty_let_tree` gives `let x = valSc T ds' M' id in u'`.  `ty_def_new` uses
  the plain annotation of `SealSource/Coverage.lean`; `ty_def_new_fresh` the recursion under the
  fresh self, with the lifted table.
* `source_adm`, `source_safety`, `source_lift`: by the bridge of GDOT-20 (the files of GDOT-16,
  over the calculus with the certificate).

The existence proofs do not define an elaboration function.
-/

namespace SealSource

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl Conf Reds NormForm
  PathSafe)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval (SealTab MemSeal lvl lvl_lt strengthen)
open CoPDotStore (ESub.openRoot)
open CoPDotMach
open CoPDotBridge
open SealPaths
open SealStore
open NestedStore (Meta Metas MetaTy MetasTy MetaOk MetasOk MetaBacked MetasBacked OnlyRoot KeyCoh
  flatTab instSeal selPath)
open LocSeals (listTab)

/-! ## The source-side helpers are the functions of the core -/

theorem unweaken_eq : ∀ l : Path (s,x), unweaken l = strengthen l
  | .var .here => rfl
  | .var (.there _) => rfl
  | .sel p a => by
      show (unweaken p).map (·.sel a) = (strengthen p).map (·.sel a)
      rw [unweaken_eq p]

theorem level_eq : ∀ {s : Sig} {k : Kind} (y : BVar s k), level y = lvl y
  | _, _, .here => rfl
  | _, _, .there y => level_eq y

theorem fieldPath_eq : ∀ (fs : List Label) (p : Path s), fieldPath p fs = selPath p fs
  | [], _ => rfl
  | b :: fs, p => fieldPath_eq fs (p.sel b)

/-! ## Matching a claim environment with a seal table -/

/-- Every claim is an entry of the table, at the same path, with the same bounds. -/
def Matches {s : Sig} (Δ : SCl s) (Ξ : SealTab s) : Prop :=
  ∀ (l : Path s) (A : Label) (L U : Ty s), Δ l A = some (L, U) →
    ∃ m, Ξ l A = some m ∧ m.L = L ∧ m.U = U

theorem Matches.empty {s : Sig} (Ξ : SealTab s) : Matches SCl.empty Ξ :=
  fun _ _ _ _ h => nomatch h

/-- Extension by entries that match, at the paths rooted at the new variable. -/
theorem Matches.cons {s : Sig} {Δ : SCl s} {Ξ : SealTab s} (h : Matches Δ Ξ)
    {N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))}
    {M : Path (s,x) → Label → Option (MemSeal (s,x))}
    (hN : ∀ l A L U, N l A = some (L, U) → ∃ m, M l A = some m ∧ m.L = L ∧ m.U = U) :
    Matches (Δ.cons N) (consTab Ξ M) := by
  intro l A L U hl
  have hl' : (match unweaken l with
      | none => N l A
      | some l₀ => (Δ l₀ A).map (fun b => (b.1.weaken, b.2.weaken))) = some (L, U) := hl
  show ∃ m, (match strengthen l with
      | none => M l A
      | some l₀ => (Ξ l₀ A).map fun m => m.rename Rename.succ) = some m ∧ m.L = L ∧ m.U = U
  rw [unweaken_eq] at hl'
  cases hs : strengthen l with
  | none =>
      rw [hs] at hl'
      exact hN l A L U hl'
  | some l₀ =>
      rw [hs] at hl'
      have hl'' : (Δ l₀ A).map (fun b => (b.1.weaken, b.2.weaken)) = some (L, U) := hl'
      cases h₀ : Δ l₀ A with
      | none => rw [h₀] at hl''; cases hl''
      | some b =>
          rw [h₀] at hl''
          obtain ⟨m, hm, hL, hU⟩ := h l₀ A b.1 b.2 h₀
          have e : (b.1.weaken, b.2.weaken) = (L, U) := Option.some.inj hl''
          refine ⟨m.rename Rename.succ, ?_, ?_, ?_⟩
          · show (Ξ l₀ A).map (fun m => m.rename Rename.succ) = _
            rw [hm]
            rfl
          · show m.L.rename Rename.succ = L
            rw [hL]
            exact congrArg Prod.fst e
          · show m.U.rename Rename.succ = U
            rw [hU]
            exact congrArg Prod.snd e

/-- Under a variable with no entry. -/
theorem Matches.lift {s : Sig} {Δ : SCl s} {Ξ : SealTab s} (h : Matches Δ Ξ) :
    Matches Δ.lift Ξ.lift := by
  rw [← consTab_empty]
  exact h.cons (fun _ _ _ _ hN => nomatch hN)

/-! ## Justification mode -/

mutual
/-- **A path typing in justification mode** elaborates to evidence that is typed, reads no
variable but the allocation root as evidence, is below the level `n` of that root, and is backed
by every matching table.  (GDOT-17: in any scope, for the level `n`; the accepted statement was
under one self, at the level of that self.) -/
theorem jpath {n : Nat} {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s} {T : Ty s}
    (d : JPath n G Δ p T) (J : PRel s) :
    ∃ P, PTy J G P T ∧ P.path = p ∧ (∀ u : BVar s .var, lvl u ≠ n → P.Avoids u) ∧
      evBelow n P ∧ ∀ Ξ, Matches Δ Ξ → P.Backed Ξ := by
  match d with
  | .root (y := y) hy h =>
      subst h
      -- the one variable that is read has the level of the allocation root
      refine ⟨.var y, .var, rfl, ?_, trivial, fun _ _ => trivial⟩
      intro u hu e
      exact hu (by rw [← e, ← level_eq]; exact hy)
  | .claim (l := l) (A := A) (L := L) (U := U) h hlt =>
      -- a fetch, at an anchor rooted below the allocation boundary
      have hl : lvl l.root < n := by
        rw [← level_eq]
        exact hlt
      exact ⟨.sld l A L U, .sld, rfl, fun _ _ => trivial, hl, fun Ξ hΞ => hΞ _ _ _ _ h⟩
  | .new_elim d₁ =>
      obtain ⟨P, hP, hp, a, b, k⟩ := jpath d₁ J
      exact ⟨.sel P _, .sel hP, by simp only [PEv.path, hp], a, b, k⟩
  | .rcd_intro d₁ =>
      obtain ⟨Q, hQ, hq, a, b, k⟩ := jpath d₁ J
      exact ⟨.fldI _ _ Q, .fldI hQ hq, rfl, a, b, k⟩
  | .sngl d₁ d₂ =>
      obtain ⟨P, hP, hp, a₁, b₁, k₁⟩ := jpath d₁ J
      obtain ⟨Q, hQ, hq, a₂, b₂, k₂⟩ := jpath d₂ J
      exact ⟨.sngl P Q, .sngl hP hQ hq, hp, fun u hu => ⟨a₁ u hu, a₂ u hu⟩, ⟨b₁, b₂⟩,
        fun Ξ h => ⟨k₁ Ξ h, k₂ Ξ h⟩⟩
  | .path_elim d₁ d₂ =>
      obtain ⟨P, hP, hp, a₁, b₁, k₁⟩ := jpath d₁ J
      obtain ⟨Q, hQ, hq, a₂, b₂, k₂⟩ := jpath d₂ J
      exact ⟨.selS P _ Q, .selS hP hQ hq, by simp only [PEv.path, hp], fun u hu => ⟨a₁ u hu, a₂ u hu⟩,
        ⟨b₁, b₂⟩, fun Ξ h => ⟨k₁ Ξ h, k₂ Ξ h⟩⟩
  | .rec_intro d₁ =>
      obtain ⟨P, hP, hp, a, b, k⟩ := jpath d₁ J
      subst hp
      exact ⟨.fold _ P, .fold hP, rfl, a, b, k⟩
  | .rec_elim d₁ =>
      obtain ⟨P, hP, hp, a, b, k⟩ := jpath d₁ J
      subst hp
      exact ⟨.unfold P, .unfold hP, rfl, a, b, k⟩
  | .and_intro d₁ d₂ =>
      obtain ⟨P, hP, hp, a₁, b₁, k₁⟩ := jpath d₁ J
      obtain ⟨Q, hQ, hq, a₂, b₂, k₂⟩ := jpath d₂ J
      exact ⟨.both P Q, .both hP hQ (hq.trans hp.symm), hp, fun u hu => ⟨a₁ u hu, a₂ u hu⟩, ⟨b₁, b₂⟩,
        fun Ξ h => ⟨k₁ Ξ h, k₂ Ξ h⟩⟩
  | .sub d₁ d₂ =>
      obtain ⟨P, hP, hp, a₁, b₁, k₁⟩ := jpath d₁ J
      obtain ⟨c, hc, a₂, b₂, k₂⟩ := jsub d₂ J
      exact ⟨.cast P c, .cast hP hc, hp, fun u hu => ⟨a₁ u hu, a₂ u hu⟩, ⟨b₁, b₂⟩,
        fun Ξ h => ⟨k₁ Ξ h, k₂ Ξ h⟩⟩
/-- **A subtyping in justification mode** elaborates to a coercion that satisfies the conditions
of the core on the two coercions of a seal, at any node of a tree: typed, `OnlyRoot n`, below
the level `n` of the allocation root, and backed by every matching table. -/
theorem jsub {n : Nat} {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s}
    (d : JSub n G Δ S T) (J : PRel s) :
    ∃ c, CTy J G c S T ∧ OnlyRoot n c ∧ coBelow n c ∧ ∀ Ξ, Matches Δ Ξ → c.Backed Ξ := by
  match d with
  | .top => exact ⟨.top, .top, fun _ _ => trivial, trivial, fun _ _ => trivial⟩
  | .bot => exact ⟨.bot, .bot, fun _ _ => trivial, trivial, fun _ _ => trivial⟩
  | .refl => exact ⟨.id, .id, fun _ _ => trivial, trivial, fun _ _ => trivial⟩
  | .trans d₁ d₂ =>
      obtain ⟨c₁, h₁, a₁, b₁, k₁⟩ := jsub d₁ J
      obtain ⟨c₂, h₂, a₂, b₂, k₂⟩ := jsub d₂ J
      exact ⟨.seq c₁ c₂, .seq h₁ h₂, fun u hu => ⟨a₁ u hu, a₂ u hu⟩, ⟨b₁, b₂⟩,
        fun Ξ h => ⟨k₁ Ξ h, k₂ Ξ h⟩⟩
  | .and11 => exact ⟨.p1, .p1, fun _ _ => trivial, trivial, fun _ _ => trivial⟩
  | .and12 => exact ⟨.p2, .p2, fun _ _ => trivial, trivial, fun _ _ => trivial⟩
  | .and2 d₁ d₂ =>
      obtain ⟨c₁, h₁, a₁, b₁, k₁⟩ := jsub d₁ J
      obtain ⟨c₂, h₂, a₂, b₂, k₂⟩ := jsub d₂ J
      exact ⟨.pair c₁ c₂, .pair h₁ h₂, fun u hu => ⟨a₁ u hu, a₂ u hu⟩, ⟨b₁, b₂⟩,
        fun Ξ h => ⟨k₁ Ξ h, k₂ Ξ h⟩⟩
  | .fld d₁ =>
      obtain ⟨c₁, h₁, a₁, b₁, k₁⟩ := jsub d₁ J
      exact ⟨.fld _ c₁, .fld h₁, a₁, b₁, k₁⟩
  | .typ d₁ d₂ =>
      obtain ⟨c₁, h₁, a₁, b₁, k₁⟩ := jsub d₁ J
      obtain ⟨c₂, h₂, a₂, b₂, k₂⟩ := jsub d₂ J
      exact ⟨.typ _ c₁ c₂, .typ h₁ h₂, fun u hu => ⟨a₁ u hu, a₂ u hu⟩, ⟨b₁, b₂⟩,
        fun Ξ h => ⟨k₁ Ξ h, k₂ Ξ h⟩⟩
  | .sngl_pq dp dq r =>
      obtain ⟨P, hP, hp, a₁, b₁, k₁⟩ := jpath dp J
      obtain ⟨Q, hQ, hq, a₂, b₂, k₂⟩ := jpath dq J
      have h := CTy.rp (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨.rp P Q r.hole, h, fun u hu => ⟨a₁ u hu, a₂ u hu⟩, ⟨b₁, b₂⟩, fun Ξ h => ⟨k₁ Ξ h, k₂ Ξ h⟩⟩
  | .sngl_qp dp dq r =>
      obtain ⟨P, hP, hp, a₁, b₁, k₁⟩ := jpath dp J
      obtain ⟨Q, hQ, hq, a₂, b₂, k₂⟩ := jpath dq J
      have h := CTy.rq (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨.rq P Q r.hole, h, fun u hu => ⟨a₁ u hu, a₂ u hu⟩, ⟨b₁, b₂⟩, fun Ξ h => ⟨k₁ Ξ h, k₂ Ξ h⟩⟩
  | .sel2 d₁ =>
      obtain ⟨R, hR, hr, a, b, k⟩ := jpath d₁ J
      subst hr
      exact ⟨.dn R _, .dn hR, a, b, k⟩
  | .sel1 d₁ hlt =>
      obtain ⟨R, hR, hr, a, b, k⟩ := jpath d₁ J
      subst hr
      -- the rank of an upper projection: the root of the path is below the allocation boundary
      have hl : lvl R.path.root < n := by
        rw [← level_eq]
        exact hlt
      exact ⟨.up R _, .up hR, a, ⟨hl, b⟩, k⟩
  | .inj (l := l) (A := A) (L := L) (U := U) h =>
      -- the suspended injection at the anchor of a claim: no evidence, no rank
      refine ⟨.dnS l A L, .dnS, fun _ _ => trivial, trivial, ?_⟩
      intro Ξ hΞ
      obtain ⟨m, hm, hL, _⟩ := hΞ _ _ _ _ h
      exact ⟨m, hm, hL⟩
end

/-! ## Avoiding mode (GDOT-10) -/

mutual
/-- **A path typing in avoiding mode** elaborates to one piece of evidence that is typed, avoids
every variable of the set, and is backed by every matching table. -/
theorem npath {s : Sig} {G : Ctx s} {Δ : SCl s} {a : Av s} {p : Path s} {T : Ty s}
    (d : NPath G Δ a p T) (J : PRel s) :
    ∃ P, PTy J G P T ∧ P.path = p ∧ (∀ y, a y = true → P.Avoids y) ∧
      ∀ Ξ, Matches Δ Ξ → P.Backed Ξ := by
  match d with
  | .var (x := x) ha h =>
      subst h
      refine ⟨.var x, .var, rfl, ?_, fun _ _ => trivial⟩
      -- the variable read is not in the set
      intro y hy e
      subst e
      rw [ha] at hy
      cases hy
  | .claim (l := l) (A := A) (L := L) (U := U) h =>
      exact ⟨.sld l A L U, .sld, rfl, fun _ _ => trivial, fun Ξ hΞ => hΞ _ _ _ _ h⟩
  | .new_elim d₁ =>
      obtain ⟨P, hP, hp, av, k⟩ := npath d₁ J
      exact ⟨.sel P _, .sel hP, by simp only [PEv.path, hp], av, k⟩
  | .rcd_intro d₁ =>
      obtain ⟨Q, hQ, hq, av, k⟩ := npath d₁ J
      exact ⟨.fldI _ _ Q, .fldI hQ hq, rfl, av, k⟩
  | .sngl d₁ d₂ =>
      obtain ⟨P, hP, hp, a₁, k₁⟩ := npath d₁ J
      obtain ⟨Q, hQ, hq, a₂, k₂⟩ := npath d₂ J
      exact ⟨.sngl P Q, .sngl hP hQ hq, hp, fun y hy => ⟨a₁ y hy, a₂ y hy⟩,
        fun Ξ h => ⟨k₁ Ξ h, k₂ Ξ h⟩⟩
  | .path_elim d₁ d₂ =>
      obtain ⟨P, hP, hp, a₁, k₁⟩ := npath d₁ J
      obtain ⟨Q, hQ, hq, a₂, k₂⟩ := npath d₂ J
      exact ⟨.selS P _ Q, .selS hP hQ hq, by simp only [PEv.path, hp],
        fun y hy => ⟨a₁ y hy, a₂ y hy⟩, fun Ξ h => ⟨k₁ Ξ h, k₂ Ξ h⟩⟩
  | .rec_intro d₁ =>
      obtain ⟨P, hP, hp, av, k⟩ := npath d₁ J
      subst hp
      exact ⟨.fold _ P, .fold hP, rfl, av, k⟩
  | .rec_elim d₁ =>
      obtain ⟨P, hP, hp, av, k⟩ := npath d₁ J
      subst hp
      exact ⟨.unfold P, .unfold hP, rfl, av, k⟩
  | .and_intro d₁ d₂ =>
      obtain ⟨P, hP, hp, a₁, k₁⟩ := npath d₁ J
      obtain ⟨Q, hQ, hq, a₂, k₂⟩ := npath d₂ J
      exact ⟨.both P Q, .both hP hQ (hq.trans hp.symm), hp, fun y hy => ⟨a₁ y hy, a₂ y hy⟩,
        fun Ξ h => ⟨k₁ Ξ h, k₂ Ξ h⟩⟩
  | .sub d₁ d₂ =>
      obtain ⟨P, hP, hp, a₁, k₁⟩ := npath d₁ J
      obtain ⟨c, hc, a₂, k₂⟩ := nsub d₂ J
      exact ⟨.cast P c, .cast hP hc, hp, fun y hy => ⟨a₁ y hy, a₂ y hy⟩,
        fun Ξ h => ⟨k₁ Ξ h, k₂ Ξ h⟩⟩
/-- **A subtyping in avoiding mode** elaborates to **one** coercion that is typed, avoids every
variable of the set, and is backed by every matching table. -/
theorem nsub {s : Sig} {G : Ctx s} {Δ : SCl s} {a : Av s} {S T : Ty s}
    (d : NSub G Δ a S T) (J : PRel s) :
    ∃ c, CTy J G c S T ∧ (∀ y, a y = true → c.Avoids y) ∧ ∀ Ξ, Matches Δ Ξ → c.Backed Ξ := by
  match d with
  | .top => exact ⟨.top, .top, fun _ _ => trivial, fun _ _ => trivial⟩
  | .bot => exact ⟨.bot, .bot, fun _ _ => trivial, fun _ _ => trivial⟩
  | .refl => exact ⟨.id, .id, fun _ _ => trivial, fun _ _ => trivial⟩
  | .trans d₁ d₂ =>
      obtain ⟨c₁, h₁, a₁, k₁⟩ := nsub d₁ J
      obtain ⟨c₂, h₂, a₂, k₂⟩ := nsub d₂ J
      exact ⟨.seq c₁ c₂, .seq h₁ h₂, fun y hy => ⟨a₁ y hy, a₂ y hy⟩,
        fun Ξ h => ⟨k₁ Ξ h, k₂ Ξ h⟩⟩
  | .and11 => exact ⟨.p1, .p1, fun _ _ => trivial, fun _ _ => trivial⟩
  | .and12 => exact ⟨.p2, .p2, fun _ _ => trivial, fun _ _ => trivial⟩
  | .and2 d₁ d₂ =>
      obtain ⟨c₁, h₁, a₁, k₁⟩ := nsub d₁ J
      obtain ⟨c₂, h₂, a₂, k₂⟩ := nsub d₂ J
      exact ⟨.pair c₁ c₂, .pair h₁ h₂, fun y hy => ⟨a₁ y hy, a₂ y hy⟩,
        fun Ξ h => ⟨k₁ Ξ h, k₂ Ξ h⟩⟩
  | .fld d₁ =>
      obtain ⟨c₁, h₁, a₁, k₁⟩ := nsub d₁ J
      exact ⟨.fld _ c₁, .fld h₁, a₁, k₁⟩
  | .typ d₁ d₂ =>
      obtain ⟨c₁, h₁, a₁, k₁⟩ := nsub d₁ J
      obtain ⟨c₂, h₂, a₂, k₂⟩ := nsub d₂ J
      exact ⟨.typ _ c₁ c₂, .typ h₁ h₂, fun y hy => ⟨a₁ y hy, a₂ y hy⟩,
        fun Ξ h => ⟨k₁ Ξ h, k₂ Ξ h⟩⟩
  | .sngl_pq dp dq r =>
      obtain ⟨P, hP, hp, a₁, k₁⟩ := npath dp J
      obtain ⟨Q, hQ, hq, a₂, k₂⟩ := npath dq J
      have h := CTy.rp (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨.rp P Q r.hole, h, fun y hy => ⟨a₁ y hy, a₂ y hy⟩, fun Ξ h => ⟨k₁ Ξ h, k₂ Ξ h⟩⟩
  | .sngl_qp dp dq r =>
      obtain ⟨P, hP, hp, a₁, k₁⟩ := npath dp J
      obtain ⟨Q, hQ, hq, a₂, k₂⟩ := npath dq J
      have h := CTy.rq (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨.rq P Q r.hole, h, fun y hy => ⟨a₁ y hy, a₂ y hy⟩, fun Ξ h => ⟨k₁ Ξ h, k₂ Ξ h⟩⟩
  | .sel2 d₁ =>
      obtain ⟨R, hR, hr, av, k⟩ := npath d₁ J
      subst hr
      exact ⟨.dn R _, .dn hR, av, k⟩
  | .sel1 d₁ =>
      obtain ⟨R, hR, hr, av, k⟩ := npath d₁ J
      subst hr
      exact ⟨.up R _, .up hR, av, k⟩
  | .all d₁ d₂ =>
      -- the codomain under the argument: an avoided `y` is `there y` there
      obtain ⟨c₁, h₁, a₁, k₁⟩ := nsub d₁ J
      obtain ⟨c₂, h₂, a₂, k₂⟩ := nsub d₂ J.lift
      exact ⟨.all c₁ c₂, .all h₁ h₂, fun y hy => ⟨a₁ y hy, a₂ (.there y) hy⟩,
        fun Ξ h => ⟨k₁ Ξ h, k₂ _ h.lift⟩⟩
  | .mu d₁ =>
      -- the body avoids its own self (`NoSelf`) and the shifted outer variables
      obtain ⟨c, hc, av, k⟩ := nsub d₁ J.lift
      exact ⟨.mu c, .mu hc (av .here rfl), fun y hy => av (.there y) hy,
        fun Ξ h => k _ h.lift⟩
end

/-! ## Metadata from an interface tree -/

/-- The declaration of a seal: its label, definition and bounds, without the coercions. -/
def decl {s : Sig} (a : ASeal s) : SDecl s := ⟨a.A, a.V, a.L, a.U⟩

mutual
/-- **The source tree of metadata**: the declarations of its seals. -/
def shape : Meta s → STree s
  | .node ss kids => .node (ss.map decl) (shapes kids)
def shapes : Metas t → STrees t
  | .nil => .nil
  | .cons ks b M => .cons (shapes ks) b (shape M)
end

/-- Finite choice: a seal for every declaration. -/
theorem seals_exist {s : Sig} (P : SDecl s → Co s → Co s → Prop) :
    ∀ (I : List (SDecl s)), (∀ e, e ∈ I → ∃ c d, P e c d) →
      ∃ ss : List (ASeal s), ss.map decl = I ∧ ∀ a, a ∈ ss → P (decl a) a.c a.d
  | [], _ => ⟨[], rfl, fun _ h => nomatch h⟩
  | e :: I, h => by
      obtain ⟨c, d, hcd⟩ := h e List.mem_cons_self
      obtain ⟨ss, hss, hall⟩ := seals_exist P I (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
      refine ⟨⟨e.A, e.V, e.L, e.U, c, d⟩ :: ss, by simp only [List.map_cons, hss, decl], ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hcd
      · exact hall a ha'

/-- The declaration of a seal instantiated at a path is the declaration instantiated by the
source path substitution. -/
theorem decl_inst (e : ASeal (t,x)) (q : Path t) : decl (instSeal e q) = instDecl (decl e) q := by
  show (⟨(instSeal e q).A, (instSeal e q).V, (instSeal e q).L, (instSeal e q).U⟩ : SDecl t)
    = ⟨e.A, e.V.substPath q, e.L.substPath q, e.U.substPath q⟩
  rw [NestedStore.instSeal_V, NestedStore.instSeal_L, NestedStore.instSeal_U]
  rfl

mutual
/-- **Flattening commutes with `shape`.** -/
theorem flat_shape : ∀ {s : Sig} (M : Meta s),
    (Meta.flat M).map (fun f => (f.1, decl f.2)) = STree.flat (shape M)
  | _, .node ss kids => by
      show (ss.map (fun e => (([] : List Label), e)) ++ Metas.flatWith (.var .here) kids).map
          (fun f => (f.1, decl f.2))
        = (ss.map decl).map (fun e => (([] : List Label), e))
          ++ STrees.flatWith (.var .here) (shapes kids)
      rw [List.map_append, List.map_map, List.map_map, flatWith_shape kids (.var .here)]
      rfl
theorem flatWith_shape : ∀ {t : Sig} (ks : Metas t) (p : Path t),
    (Metas.flatWith p ks).map (fun f => (f.1, decl f.2)) = STrees.flatWith p (shapes ks)
  | _, .nil, _ => rfl
  | _, .cons ks b M, p => by
      show (Metas.flatWith p ks
          ++ (Meta.flat M).map (fun f => (b :: f.1, instSeal f.2 (p.sel b)))).map
            (fun f => (f.1, decl f.2))
        = STrees.flatWith p (shapes ks)
          ++ (STree.flat (shape M)).map (fun f => (b :: f.1, instDecl f.2 (p.sel b)))
      rw [List.map_append, flatWith_shape ks p, ← flat_shape M, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro f _
      show (b :: f.1, decl (instSeal f.2 (p.sel b))) = (b :: f.1, instDecl (decl f.2) (p.sel b))
      rw [decl_inst]
end

/-- **The claims of a flattened source list are entries of the table collected from the flattened
metadata**, at the same full path and label, with the same bounds. -/
theorem claims_flatTab : ∀ (L : List (List Label × ASeal (s,x))) (l : Path (s,x)) (A : Label)
    (Lo U : Ty (s,x)), claims (L.map (fun f => (f.1, decl f.2))) l A = some (Lo, U) →
      ∃ m, flatTab L l A = some m ∧ m.L = Lo ∧ m.U = U
  | [], _, _, _, _, h => nomatch h
  | f :: L, l, A, Lo, U, h => by
      have h' : (if fieldPath (.var .here) f.1 = l ∧ f.2.A = A then some (f.2.L, f.2.U)
          else claims (L.map (fun f => (f.1, decl f.2))) l A) = some (Lo, U) := h
      show ∃ m, (if selPath (.var .here) f.1 = l ∧ f.2.A = A then some f.2.mem
          else flatTab L l A) = some m ∧ m.L = Lo ∧ m.U = U
      rw [fieldPath_eq] at h'
      by_cases hk : selPath (.var .here) f.1 = l ∧ f.2.A = A
      · rw [if_pos hk] at h'
        rw [if_pos hk]
        have e : (f.2.L, f.2.U) = (Lo, U) := Option.some.inj h'
        exact ⟨f.2.mem, rfl, congrArg Prod.fst e, congrArg Prod.snd e⟩
      · rw [if_neg hk] at h'
        rw [if_neg hk]
        exact claims_flatTab L l A Lo U h'

/-- **The claims of the source tree of metadata match the collected table.**  A table that
matches the environment, extended by the table collected from the metadata, matches the
environment extended by the claims of their source tree. -/
theorem matches_tree {s : Sig} {Δ : SCl s} {Ξ : SealTab s} (h : Matches Δ Ξ) (M' : Meta s) :
    Matches (Δ.cons (claims (STree.flat (shape M')))) (consTab Ξ (flatTab (Meta.flat M'))) := by
  refine h.cons ?_
  intro l A L U hl
  rw [← flat_shape] at hl
  exact claims_flatTab _ l A L U hl

mutual
/-- **`shape` commutes with substitution**: the source tree of substituted metadata is the source
tree under the path part of the substitution. -/
theorem shape_esubst : ∀ {s₁ s₂ : Sig} (M : Meta s₁) (θ : ESub s₁ s₂),
    shape (Meta.esubst θ M) = (shape M).subst θ.paths
  | _, _, .node ss kids, θ => by
      show STree.node ((ss.map (·.esubst θ.lift)).map decl) (shapes (Metas.esubst θ.lift kids))
        = STree.node ((ss.map decl).map (·.subst θ.paths.lift))
          (STrees.subst θ.paths.lift (shapes kids))
      rw [shapes_esubst kids θ.lift, ESub.lift_paths, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro e _
      show decl (e.esubst θ.lift) = (decl e).subst θ.paths.lift
      rw [← ESub.lift_paths]
      rfl
theorem shapes_esubst : ∀ {t₁ t₂ : Sig} (ks : Metas t₁) (θ : ESub t₁ t₂),
    shapes (Metas.esubst θ ks) = (shapes ks).subst θ.paths
  | _, _, .nil, _ => rfl
  | _, _, .cons ks b M, θ => by
      show STrees.cons (shapes (Metas.esubst θ ks)) b (shape (Meta.esubst θ M))
        = STrees.cons ((shapes ks).subst θ.paths) b ((shape M).subst θ.paths)
      rw [shapes_esubst ks θ, shape_esubst M θ]
end

/-- **Static claim matching agrees with the substitution of the core.**  After a substitution of
the outer scope, as a call performs it, the claims of the substituted source tree match the table
collected from the substituted metadata.  No hypothesis on the substitution. -/
theorem matches_subst {s₁ s₂ : Sig} {Δ : SCl s₂} {Ξ : SealTab s₂} (h : Matches Δ Ξ)
    (M' : Meta s₁) (θ : ESub s₁ s₂) :
    Matches (Δ.cons (claims (STree.flat ((shape M').subst θ.paths))))
      (consTab Ξ (flatTab (Meta.flat (Meta.esubst θ M')))) := by
  rw [← shape_esubst]
  exact matches_tree h _

/-- **No duplicate key gives coherence on full keys.** -/
theorem keyCoh_of_nodup : ∀ {L : List (List Label × ASeal t)},
    ((L.map (fun f => (f.1, decl f.2))).map fkey).Nodup → KeyCoh L
  | [], _ => fun _ _ h => nomatch h
  | f :: L, h => by
      have h' : (fkey (f.1, decl f.2) :: (L.map (fun f => (f.1, decl f.2))).map fkey).Nodup := h
      obtain ⟨hf, hL⟩ := List.nodup_cons.mp h'
      have key : ∀ g, g ∈ L → fkey (g.1, decl g.2) ∈ (L.map (fun f => (f.1, decl f.2))).map fkey :=
        fun g hg => List.mem_map_of_mem (List.mem_map_of_mem (f := fun f => (f.1, decl f.2)) hg)
      intro a b ha hb hk hA
      have hkey : fkey (a.1, decl a.2) = fkey (b.1, decl b.2) := by
        show (a.1, a.2.A) = (b.1, b.2.A)
        rw [hk, hA]
      rcases List.mem_cons.mp ha with ea | ea <;> rcases List.mem_cons.mp hb with eb | eb
      · rw [ea, eb]
      · rw [ea] at hkey
        exact absurd (hkey ▸ key b eb) hf
      · rw [eb] at hkey
        exact absurd (hkey ▸ key a ea) hf
      · exact keyCoh_of_nodup hL a b ea eb hk hA

/-- A type-member definition found in the erasure is found in the annotated definitions. -/
theorem get_typ_of_erase {s : Sig} {ds' : ADefs s} {ds : Defs s} (he : ds'.erase = ds)
    {A : Label} {V : Ty s} (h : ds.get A = some (.typ A V)) :
    CoPDotStore.ADefs.get? ds' A = some (.typ A V) := by
  subst he
  rw [CoPDotStore.ADefs.erase_get] at h
  cases h₀ : CoPDotStore.ADefs.get? ds' A with
  | none => rw [h₀] at h; cases h
  | some d' =>
      rw [h₀] at h
      have e : d'.erase = .typ A V := Option.some.inj h
      cases d' with
      | typ A' U' =>
          simp only [ADef.erase, Def.typ.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          rfl
      | path _ _ _ => simp [ADef.erase] at e
      | lam _ _ _ _ => simp [ADef.erase] at e
      | new _ _ _ _ => simp [ADef.erase] at e

/-- **A nested literal found in the erasure is found in the annotated definitions**, with a stored
body whose erasure is the source body.  Nothing else is said of the stored body: it may be the
annotation of a fresh-self derivation adjusted by `openRoot`, or a reconstruction of an opened
one. -/
theorem get_new_of_erase {s : Sig} {ds' : ADefs s} {ds : Defs s} (he : ds'.erase = ds)
    {b : Label} {T : Ty (s,x)} {dn : Defs (s,x)}
    (h : ds.get b = some (.trm b (.defv (.new T dn)))) :
    ∃ (dnA : ADefs (s,x)) (P : PEv s),
      CoPDotStore.ADefs.get? ds' b = some (.new b T dnA P) ∧ dnA.erase = dn := by
  subst he
  rw [CoPDotStore.ADefs.erase_get] at h
  cases h₀ : CoPDotStore.ADefs.get? ds' b with
  | none => rw [h₀] at h; cases h
  | some d' =>
      rw [h₀] at h
      have e : d'.erase = .trm b (.defv (.new T dn)) := Option.some.inj h
      cases d' with
      | typ _ _ => simp [ADef.erase] at e
      | path _ _ _ => simp [ADef.erase] at e
      | lam _ _ _ _ => simp [ADef.erase] at e
      | new a T' dnA P =>
          simp only [ADef.erase, Def.trm.injEq, Rhs.defv.injEq, Val.new.injEq] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          exact ⟨dnA, P, rfl, rfl⟩

mutual
/-- **A derivation of `TreeTy n` gives the metadata of the tree**, against any annotated
definitions whose erasure is the source definitions: with the shape of the source tree, typed at
every relation, satisfying the context-free conditions at the level `n` of the allocation root,
and backed over every table that matches the environment. -/
theorem tree_elab {n : Nat} {s : Sig} {G : Ctx s} {Δ : SCl s} {T : Ty (s,x)} {ds : Defs (s,x)}
    {M : STree s} (d : TreeTy n G Δ T ds M) (J : PRel s) (dsA : ADefs (s,x))
    (he : dsA.erase = ds) :
    ∃ M' : Meta s, shape M' = M ∧ MetaTy J G T dsA M' ∧ MetaOk n dsA M' ∧
      ∀ Ξ, Matches Δ Ξ → MetaBacked Ξ M' := by
  match d with
  | .node (I := I) (kids := kids) hdef hnd hlo hup hk =>
      -- one seal per declaration of this node, from its two derivations in justification mode
      obtain ⟨ss, hss, hgood⟩ := seals_exist
        (fun e c d => CTy J.lift (G.consSelf T) c e.L e.V ∧ CTy J.lift (G.consSelf T) d e.V e.U ∧
          OnlyRoot n c ∧ OnlyRoot n d ∧ coBelow n c ∧ coBelow n d ∧
          ∀ Ξ, Matches (Δ.cons (claims (STree.flat (.node I kids)))) Ξ → c.Backed Ξ ∧ d.Backed Ξ) I
        (fun e he' => by
          obtain ⟨c, hc, sc, rc, bc⟩ := jsub (hlo e he') J.lift
          obtain ⟨d, hd, sd, rd, bd⟩ := jsub (hup e he') J.lift
          exact ⟨c, d, hc, hd, sc, sd, rc, rd, fun Ξ h => ⟨bc Ξ h, bd Ξ h⟩⟩)
      -- the metadata of the children, under the self of this literal
      obtain ⟨ks', hks, hkty, hkok, hkb⟩ := kids_elab hk J.lift dsA he
      have hsh : shape (.node ss ks') = .node I kids := by
        show STree.node (ss.map decl) (shapes ks') = _
        rw [hss, hks]
      -- the table collected from this node matches the claims of this node
      have hM : ∀ Ξ, Matches Δ Ξ →
          Matches (Δ.cons (claims (STree.flat (.node I kids))))
            (consTab Ξ (flatTab (Meta.flat (.node ss ks')))) := by
        intro Ξ hΞ
        rw [← hsh]
        exact matches_tree hΞ _
      refine ⟨.node ss ks', hsh,
        .node (fun a ha => ⟨(hgood a ha).1, (hgood a ha).2.1⟩) hkty,
        .node ?_ (fun a ha => ⟨(hgood a ha).2.2.2.2.1, (hgood a ha).2.2.2.2.2.1⟩)
          (fun a ha => ⟨(hgood a ha).2.2.1, (hgood a ha).2.2.2.1⟩) ?_ hkok,
        fun Ξ hΞ => .node (fun a ha => (hgood a ha).2.2.2.2.2.2 _ (hM Ξ hΞ)) (hkb _ (hM Ξ hΞ))⟩
      · -- each seal names the definition that the stored literal has
        intro a ha
        exact get_typ_of_erase he (hdef (decl a) (hss ▸ List.mem_map_of_mem ha))
      · -- coherence on full keys, from the absence of duplicate keys in the source tree
        apply keyCoh_of_nodup
        rw [flat_shape, hsh]
        exact hnd
theorem kids_elab {n : Nat} {t : Sig} {G : Ctx t} {Δ : SCl t} {ds : Defs t} {ks : STrees t}
    (d : KidsTy n G Δ ds ks) (J : PRel t) (dsA : ADefs t) (he : dsA.erase = ds) :
    ∃ ks' : Metas t, shapes ks' = ks ∧ MetasTy J G dsA ks' ∧ MetasOk n dsA ks' ∧
      ∀ Ξ, Matches Δ Ξ → MetasBacked Ξ ks' := by
  match d with
  | .nil => exact ⟨.nil, rfl, .nil, .nil, fun _ _ => .nil⟩
  | .cons (b := b) dk hget dM =>
      obtain ⟨ks', hks, hkty, hkok, hkb⟩ := kids_elab dk J dsA he
      -- the child is at a field that the stored definitions give a literal; its stored body is
      -- taken as it is
      obtain ⟨dnA, P, hgA, hen⟩ := get_new_of_erase he hget
      obtain ⟨M', hsh, hMty, hMok, hMb⟩ := tree_elab dM J dnA hen
      exact ⟨.cons ks' b M', by show STrees.cons (shapes ks') b (shape M') = _; rw [hks, hsh],
        .cons hkty hgA hMty, .cons hkok hgA hMok, fun Ξ hΞ => .cons (hkb Ξ hΞ) (hMb Ξ hΞ)⟩
end

/-- **The metadata of a source tree under the substitution of a call.**  For the metadata that
`tree_elab` constructs at the allocation root of a literal in a scope `s₁`, and **every**
substitution `θ` of that scope, with no hypothesis on `θ`: the substituted metadata have the
shape of the substituted source tree; they satisfy the context-free conditions at the length of
the new scope; and their flattened list is the substituted flattened list.  The last two are the
accepted theorems of the core. -/
theorem tree_elab_subst {s₁ : Sig} {G : Ctx s₁} {Δ : SCl s₁} {T : Ty (s₁,x)}
    {ds : Defs (s₁,x)} {M : STree s₁} (d : TreeTy s₁.length G Δ T ds M) (J : PRel s₁)
    (dsA : ADefs (s₁,x)) (he : dsA.erase = ds) :
    ∃ M' : Meta s₁, shape M' = M ∧ MetaTy J G T dsA M' ∧
      ∀ {s₂ : Sig} (θ : ESub s₁ s₂),
        shape (Meta.esubst θ M') = M.subst θ.paths ∧
        MetaOk s₂.length (dsA.esubst θ.lift) (Meta.esubst θ M') ∧
        (Meta.esubst θ M').flat = M'.flat.map (fun f => (f.1, f.2.esubst θ.lift)) := by
  obtain ⟨M', hsh, hty, hok, _⟩ := tree_elab d J dsA he
  refine ⟨M', hsh, hty, fun θ => ⟨?_, hok.esubst_outer θ,
    NestedStore.Meta.flat_esubst M' θ hok (Nat.le_refl _)⟩⟩
  rw [shape_esubst, hsh]

/-- A term whose erasure is not a value gives its `let` no entry. -/
theorem bound_none {s : Sig} {t' : ATm s} (h : ∀ v, t'.erase ≠ .val v) :
    bound t' = fun _ _ => none := by
  cases t' with
  | path _ _ => rfl
  | val _ _ => rfl
  | app _ _ _ _ => rfl
  | lett _ _ => rfl
  | cast _ _ => rfl
  | valS T ds M c => exact (h _ rfl).elim

/-! ## The four judgments -/

/-- The backed annotation of a term typing, by the form of the term.

A value has one of two forms (GDOT-18): **an ordinary annotated value** under a coercion, or
**a sealed literal** with its metadata: typed, with exact erasure, backed by every matching
table.  The first form has the annotated value itself, so that the annotated function of a
function definition can be read off (`BAnnot.lam`).

*Changed for GDOT-21.*  The sealed form is `valS T₀ ds' M Q`: in the slot of the coercion it has
**path evidence `Q` for the allocation variable**, typed under that variable, declared at the
precise type `μ T₀`, at the weakened type of the term, with `Q.path = x`. -/
def BAnnot {s : Sig} (J : PRel s) (G : Ctx s) (Δ : SCl s) : Tm s → Ty s → Prop
  | .path p, T => ∃ P, PTy J G P T ∧ P.path = p ∧ ∀ Ξ, Matches Δ Ξ → P.Backed Ξ
  | .val v, T =>
      (∃ v' V c, VTy J G v' V ∧ CTy J G c V T ∧ v'.erase = v ∧
        ∀ Ξ, Matches Δ Ξ → v'.Backed Ξ ∧ c.Backed Ξ) ∨
      (∃ T₀ ds' M Q, VTy J G (.new T₀ ds') (.mu T₀) ∧ MetaTy J G T₀ ds' M ∧
        PTy J.lift (G.cons (.mu T₀)) Q T.weaken ∧ Q.path = .var .here ∧
        (AVal.new T₀ ds').erase = v ∧
        ∀ Ξ, Matches Δ Ξ → (ATm.valS T₀ ds' M Q).Backed Ξ)
  | .app p q, T => ∃ t', TTy J G t' T ∧ t'.erase = .app p q ∧ ∀ Ξ, Matches Δ Ξ → t'.Backed Ξ
  | .lett t u, T => ∃ t', TTy J G t' T ∧ t'.erase = .lett t u ∧ ∀ Ξ, Matches Δ Ξ → t'.Backed Ξ

/-- **The ordinary form of a typed term** (GDOT-18): under an identity cast a term has the same
type and the same erasure, is backed by the same tables, and **gives a `let` no entry**, whatever
the term is.  For a sealed literal the cast is outside the literal: the metadata stay in the
term, and the machine composes the cast into the certificate of the literal (`coValS`) and
allocates the literal with its metadata when it arrives at the frame of the `let`. -/
theorem ordinary_wrap {s : Sig} {J : PRel s} {G : Ctx s} {a : ATm s} {T : Ty s}
    (h : TTy J G a T) :
    TTy J G (.cast a .id) T ∧ (ATm.cast a .id).erase = a.erase ∧
      (bound (.cast a .id) = fun _ _ => none) ∧ ∀ Ξ, a.Backed Ξ → (ATm.cast a .id).Backed Ξ :=
  ⟨.cast h .id, rfl, rfl, fun _ hb => ⟨hb, trivial⟩⟩

namespace BAnnot

theorem path {s : Sig} {J : PRel s} {G : Ctx s} {Δ : SCl s} {T : Ty s} {p : Path s}
    (h : BAnnot J G Δ (.path p) T) :
    ∃ P, PTy J G P T ∧ P.path = p ∧ ∀ Ξ, Matches Δ Ξ → P.Backed Ξ := h

theorem val {s : Sig} {J : PRel s} {G : Ctx s} {Δ : SCl s} {T : Ty s} {v : Val s}
    (h : BAnnot J G Δ (.val v) T) :
    (∃ v' V c, VTy J G v' V ∧ CTy J G c V T ∧ v'.erase = v ∧
        ∀ Ξ, Matches Δ Ξ → v'.Backed Ξ ∧ c.Backed Ξ) ∨
      (∃ T₀ ds' M Q, VTy J G (.new T₀ ds') (.mu T₀) ∧ MetaTy J G T₀ ds' M ∧
        PTy J.lift (G.cons (.mu T₀)) Q T.weaken ∧ Q.path = .var .here ∧
        (AVal.new T₀ ds').erase = v ∧
        ∀ Ξ, Matches Δ Ξ → (ATm.valS T₀ ds' M Q).Backed Ξ) := h

/-- **Extraction of an annotated function** (GDOT-18): the annotation of a source function is an
annotated function under a coercion, with its typed body.  A sealed literal erases to a literal,
so the second form does not occur. -/
theorem lam {s : Sig} {J : PRel s} {G : Ctx s} {Δ : SCl s} {T S : Ty s} {t : Tm (s,x)}
    (h : BAnnot J G Δ (.val (.lam S t)) T) :
    ∃ t' V c, VTy J G (.lam S t') V ∧ CTy J G c V T ∧ t'.erase = t ∧
      ∀ Ξ, Matches Δ Ξ → (AVal.lam S t').Backed Ξ ∧ c.Backed Ξ := by
  rcases h.val with ⟨v', V, c, hv, hc, he, hb⟩ | ⟨T₀, ds', M, Q, _, _, _, _, he, _⟩
  · cases v' with
    | new T₁ ds => simp [AVal.erase] at he
    | lam S' t' =>
        simp [AVal.erase] at he
        obtain ⟨hS, ht⟩ := he
        subst hS
        exact ⟨t', V, c, hv, hc, ht, hb⟩
  · simp [AVal.erase] at he

/-- **Every form gives an annotated term**, typed, with exact erasure, backed by every matching
table.  For a literal with a tree it is the sealed literal itself: its metadata are in the term
wherever the literal stands. -/
theorem tm {s : Sig} {J : PRel s} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s}
    (h : BAnnot J G Δ t T) :
    ∃ t', TTy J G t' T ∧ t'.erase = t ∧ ∀ Ξ, Matches Δ Ξ → t'.Backed Ξ := by
  cases t with
  | path p =>
      obtain ⟨P, hP, hp, hb⟩ := h.path
      exact ⟨.path p P, .path hP hp, rfl, hb⟩
  | val v =>
      rcases h.val with ⟨v', V, c, hv, hc, he, hb⟩ | ⟨T₀, ds', M, Q, hv, hM, hQ, hq, he, hb⟩
      · exact ⟨.val v' c, .val hv hc, by simp only [ATm.erase, he], hb⟩
      · subst he
        exact ⟨.valS T₀ ds' M Q, .valS hv hM hQ hq, by simp only [ATm.erase, AVal.erase], hb⟩
  | app p q => exact h
  | lett t u => exact h

/-- **The annotation of an ordinary initializer** (GDOT-18): typed, with exact erasure, backed by
every matching table, and with **no entry for the variable of a `let`**, at any path.  An
ordinary value, a path, a call and a `let` are as before.  A sealed literal is put under an
identity cast (`ordinary_wrap`): the `let` then does not expose its table, and its metadata are
still in the term. -/
theorem init {s : Sig} {J : PRel s} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s}
    (h : BAnnot J G Δ t T) :
    ∃ t', TTy J G t' T ∧ t'.erase = t ∧ (bound t' = fun _ _ => none) ∧
      ∀ Ξ, Matches Δ Ξ → t'.Backed Ξ := by
  cases t with
  | path p =>
      obtain ⟨P, hP, hp, hb⟩ := h.path
      exact ⟨.path p P, .path hP hp, rfl, rfl, hb⟩
  | val v =>
      rcases h.val with ⟨v', V, c, hv, hc, he, hb⟩ | ⟨T₀, ds', M, Q, hv, hM, hQ, hq, he, hb⟩
      · exact ⟨.val v' c, .val hv hc, by simp only [ATm.erase, he], rfl, hb⟩
      · subst he
        obtain ⟨hty, her, hbd, hbk⟩ := ordinary_wrap (TTy.valS (Q := Q) hv hM hQ hq)
        exact ⟨.cast (.valS T₀ ds' M Q) .id, hty,
          by rw [her]; simp only [ATm.erase, AVal.erase], hbd, fun Ξ hΞ => hbk Ξ (hb Ξ hΞ)⟩
  | app p q =>
      obtain ⟨t', ht, he, hb⟩ := h
      exact ⟨t', ht, he, bound_none (fun v e => by rw [he] at e; cases e), hb⟩
  | lett t u =>
      obtain ⟨t', ht, he, hb⟩ := h
      exact ⟨t', ht, he, bound_none (fun v e => by rw [he] at e; cases e), hb⟩

/-- Subsumption by a coercion backed by every matching table.  At a sealed literal **the
certificate is cast by the weakened coercion** (GDOT-21); the metadata are kept. -/
theorem sub {s : Sig} {J : PRel s} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T U : Ty s} {c : Co s}
    (h : BAnnot J G Δ t T) (hc : CTy J G c T U) (hcb : ∀ Ξ, Matches Δ Ξ → c.Backed Ξ) :
    BAnnot J G Δ t U := by
  cases t with
  | path p =>
      obtain ⟨P, hP, hp, hb⟩ := h.path
      exact ⟨.cast P c, .cast hP hc, hp, fun Ξ hΞ => ⟨hb Ξ hΞ, hcb Ξ hΞ⟩⟩
  | val v =>
      rcases h.val with ⟨v', V, c₀, hv, hc₀, he, hb⟩ | ⟨T₀, ds', M, Q, hv, hM, hQ, hq, he, hb⟩
      · exact Or.inl ⟨v', V, .seq c₀ c, hv, .seq hc₀ hc, he,
          fun Ξ hΞ => ⟨(hb Ξ hΞ).1, (hb Ξ hΞ).2, hcb Ξ hΞ⟩⟩
      · -- the coercion, weakened, is typed under the allocation variable and applied to the
        -- certificate; it is backed by the collected table because it is backed outside
        refine Or.inr ⟨T₀, ds', M, .cast Q c.weaken, hv, hM,
          .cast hQ (hc.weaken (fun _ _ h => h) (.mu T₀)), hq, he, ?_⟩
        intro Ξ hΞ
        have h₀ : (ATm.valS T₀ ds' M Q).Backed Ξ := hb Ξ hΞ
        exact ⟨h₀.1, h₀.2.1, h₀.2.2.1, h₀.2.2.2,
          CoPDotEval.backed_rename_co c (sealRen_succ_cons Ξ _) (hcb Ξ hΞ)⟩
  | app p q =>
      obtain ⟨t', ht, he, hb⟩ := h.tm
      exact ⟨.cast t' c, .cast ht hc, he, fun Ξ hΞ => ⟨hb Ξ hΞ, hcb Ξ hΞ⟩⟩
  | lett t u =>
      obtain ⟨t', ht, he, hb⟩ := h.tm
      exact ⟨.cast t' c, .cast ht hc, he, fun Ξ hΞ => ⟨hb Ξ hΞ, hcb Ξ hΞ⟩⟩

end BAnnot

mutual
/-- Elaboration of a term derivation. -/
theorem selab {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} (d : STy G Δ t T)
    (J : PRel s) : BAnnot J G Δ t T := by
  match d with
  | .ty_var h =>
      subst h
      exact ⟨.var _, .var, rfl, fun _ _ => trivial⟩
  | .ty_all_intro d₁ =>
      -- the body as it is annotated: a sealed literal stays a sealed literal
      obtain ⟨t', ht, he, hb⟩ := (selab d₁ J.lift).tm
      exact Or.inl ⟨.lam _ t', _, .id, .lam ht, .id, by simp only [AVal.erase, he],
        fun Ξ hΞ => ⟨hb _ hΞ.lift, trivial⟩⟩
  | .ty_all_elim d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (selab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (selab d₂ J).path
      exact ⟨.app _ P _ Q, .app hP hp hQ hq, rfl, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_new_intro d₁ =>
      obtain ⟨ds', hds, he, hb⟩ :=
        selab_defs d₁ J.lift (R := .var .here) (c := .id) .var rfl .id trivial trivial
      exact Or.inl ⟨.new _ ds', _, .id, .new hds, .id, by simp only [AVal.erase, he],
        fun Ξ hΞ => ⟨hb _ hΞ.lift, trivial⟩⟩
  | .ty_new_elim d₁ =>
      obtain ⟨P, hP, hp, hb⟩ := (selab d₁ J).path
      exact ⟨.sel P _, .sel hP, by simp only [PEv.path, hp], hb⟩
  | .ty_rcd_intro d₁ =>
      obtain ⟨Q, hQ, hq, hb⟩ := (selab d₁ J).path
      exact ⟨.fldI _ _ Q, .fldI hQ hq, rfl, hb⟩
  | .ty_let d₁ d₂ =>
      -- the initializer in its ordinary form: a sealed literal is under an identity cast
      obtain ⟨t', ht, het, hbd, htb⟩ := (selab d₁ J).init
      obtain ⟨u', hu, heu, hub⟩ := (selab d₂ J.lift).tm
      refine ⟨.lett t' u', .lett ht hu, by simp only [ATm.erase, het, heu], ?_⟩
      intro Ξ hΞ
      refine ⟨htb Ξ hΞ, ?_⟩
      -- the annotated initializer gives the variable no entry, whatever the source initializer is
      rw [hbd, consTab_empty]
      exact hub _ hΞ.lift
  | .ty_sngl d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (selab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (selab d₂ J).path
      exact ⟨.sngl P Q, .sngl hP hQ hq, hp, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_path_elim d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (selab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (selab d₂ J).path
      exact ⟨.selS P _ Q, .selS hP hQ hq, by simp only [PEv.path, hp],
        fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_rec_intro d₁ =>
      obtain ⟨P, hP, hp, hb⟩ := (selab d₁ J).path
      subst hp
      exact ⟨.fold _ P, .fold hP, rfl, hb⟩
  | .ty_rec_elim d₁ =>
      obtain ⟨P, hP, hp, hb⟩ := (selab d₁ J).path
      subst hp
      exact ⟨.unfold P, .unfold hP, rfl, hb⟩
  | .ty_and_intro d₁ d₂ =>
      obtain ⟨P, hP, hp, hPb⟩ := (selab d₁ J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (selab d₂ J).path
      exact ⟨.both P Q, .both hP hQ (hq.trans hp.symm), hp, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .ty_sub d₁ s₁ =>
      obtain ⟨c, hc, hcb⟩ := selab_sub s₁ J
      exact (selab d₁ J).sub hc hcb
  | .ty_claim (l := l) (A := A) (L := L) (U := U) h =>
      -- the use of a permission: a sealed claim at the anchor, backed by every table that matches
      exact ⟨.sld l A L U, .sld, rfl, fun Ξ hΞ => hΞ _ _ _ _ h⟩
  | .ty_let_tree (T := T) M dds dtree du =>
      -- the root literal, at its precise type; its definitions may use the claims of the tree
      obtain ⟨ds', hds, he, hdb⟩ :=
        selab_defs dds J.lift (R := .var .here) (c := .id) .var rfl .id trivial trivial
      -- the metadata of the whole tree, from the source tree and its justification derivations,
      -- against the annotated definitions that are stored
      obtain ⟨M', hsh, hMty, hMok, hMb⟩ := tree_elab dtree J ds' he
      -- the continuation, with the claims of the tree under the bound variable
      obtain ⟨u', hu, heu, hub⟩ := (selab du J.lift).tm
      -- the literal in the old form: its certificate is the allocation variable under `id`
      refine ⟨.lett (ATm.valSc T ds' M' .id) u', .lett (.valSc (.new hds) hMty .id) hu,
        by simp only [ATm.erase, he, heu], ?_⟩
      intro Ξ hΞ
      -- the table extended by the collected table of the metadata matches the environment
      -- extended by the claims of the source tree
      have hM : Matches (Δ.cons (claims M.flat)) (consTab Ξ (flatTab M'.flat)) := by
        rw [← hsh]
        exact matches_tree hΞ M'
      exact ⟨backed_valSc (hdb _ hM) hMok (hMb Ξ hΞ) trivial, hub _ hM⟩
  | .ty_new_pub (T := T) M dds dtree dp =>
      -- GDOT-21: the sealed literal where it stands, with a certificate.  Its definitions with
      -- the claims of the tree, and the metadata against the annotated definitions that are
      -- stored, as at the `let`
      obtain ⟨ds', hds, he, hdb⟩ :=
        selab_defs dds J.lift (R := .var .here) (c := .id) .var rfl .id trivial trivial
      obtain ⟨M', hsh, hMty, hMok, hMb⟩ := tree_elab dtree J ds' he
      -- the certificate: the evidence of the third premise, a path derivation for the allocation
      -- variable at the precise type, with the claims of the tree.  It is chosen here, before
      -- any table
      obtain ⟨Q, hQ, hq, hQb⟩ := (selab dp J.lift).path
      refine Or.inr ⟨T, ds', M', Q, .new hds, hMty, hQ, hq, by simp only [AVal.erase, he], ?_⟩
      intro Ξ hΞ
      -- one table for the definitions and the certificate: the table collected from the
      -- metadata, over the given one; it matches the claims of the source tree
      have hM : Matches (Δ.cons (claims M.flat)) (consTab Ξ (flatTab M'.flat)) := by
        rw [← hsh]
        exact matches_tree hΞ M'
      exact ⟨hdb _ hM, hMok, hMb Ξ hΞ, hQb _ hM⟩
/-- Elaboration of a subtyping derivation. -/
theorem selab_sub {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} (d : SSub G Δ S T)
    (J : PRel s) : ∃ c, CTy J G c S T ∧ ∀ Ξ, Matches Δ Ξ → c.Backed Ξ := by
  match d with
  | .subtyp_top => exact ⟨.top, .top, fun _ _ => trivial⟩
  | .subtyp_bot => exact ⟨.bot, .bot, fun _ _ => trivial⟩
  | .subtyp_refl => exact ⟨.id, .id, fun _ _ => trivial⟩
  | .subtyp_trans d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := selab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := selab_sub d₂ J
      exact ⟨.seq c₁ c₂, .seq h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ Ξ hΞ⟩⟩
  | .subtyp_and11 => exact ⟨.p1, .p1, fun _ _ => trivial⟩
  | .subtyp_and12 => exact ⟨.p2, .p2, fun _ _ => trivial⟩
  | .subtyp_and2 d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := selab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := selab_sub d₂ J
      exact ⟨.pair c₁ c₂, .pair h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ Ξ hΞ⟩⟩
  | .subtyp_fld d₁ =>
      obtain ⟨c₁, h₁, b₁⟩ := selab_sub d₁ J
      exact ⟨.fld _ c₁, .fld h₁, b₁⟩
  | .subtyp_typ d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := selab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := selab_sub d₂ J
      exact ⟨.typ _ c₁ c₂, .typ h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ Ξ hΞ⟩⟩
  | .subtyp_sngl_pq dp dq r =>
      obtain ⟨P, hP, hp, hPb⟩ := (selab dp J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (selab dq J).path
      have h := CTy.rp (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨.rp P Q r.hole, h, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .subtyp_sngl_qp dp dq r =>
      obtain ⟨P, hP, hp, hPb⟩ := (selab dp J).path
      obtain ⟨Q, hQ, hq, hQb⟩ := (selab dq J).path
      have h := CTy.rq (H := r.hole) hP hQ hq
      rw [hp, r.hole_spec.1, r.hole_spec.2] at h
      exact ⟨.rq P Q r.hole, h, fun Ξ hΞ => ⟨hPb Ξ hΞ, hQb Ξ hΞ⟩⟩
  | .subtyp_sel2 d₁ =>
      obtain ⟨R, hR, hr, hb⟩ := (selab d₁ J).path
      subst hr
      exact ⟨.dn R _, .dn hR, hb⟩
  | .subtyp_sel1 d₁ =>
      obtain ⟨R, hR, hr, hb⟩ := (selab d₁ J).path
      subst hr
      exact ⟨.up R _, .up hR, hb⟩
  | .subtyp_all d₁ d₂ =>
      obtain ⟨c₁, h₁, b₁⟩ := selab_sub d₁ J
      obtain ⟨c₂, h₂, b₂⟩ := selab_sub d₂ J.lift
      exact ⟨.all c₁ c₂, .all h₁ h₂, fun Ξ hΞ => ⟨b₁ Ξ hΞ, b₂ _ hΞ.lift⟩⟩
  | .subtyp_mu d₁ =>
      -- GDOT-10: the body in avoiding mode at its self; one coercion, typed, backed, `NoSelf`
      obtain ⟨c, hc, av, k⟩ := nsub d₁ J.lift
      exact ⟨.mu c, .mu hc (av .here rfl), fun Ξ hΞ => k _ hΞ.lift⟩
/-- Elaboration of a definition, given plain evidence `R` for the index path and a plain coercion
from its type into the declaration being defined. -/
theorem selab_def {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {dd : Def s} {D : Dec s}
    (d : SDef G Δ r dd D) (J : PRel s) :
    ∀ {R : PEv s} {X : Ty s} {c : Co s}, PTy J G R X → R.path = r → CTy J G c X (.rcd D) →
      evPlain R → coPlain c →
      ∃ d', DTy J G r d' D ∧ d'.erase = dd ∧ ∀ Ξ, Matches Δ Ξ → d'.Backed Ξ := by
  match d with
  | .ty_def_typ =>
      intro R X c _ _ _ _ _
      exact ⟨.typ _ _, .typ, rfl, fun _ _ => trivial⟩
  | .ty_def_all d₁ =>
      intro R X c _ _ _ _ _
      -- the annotated function itself is needed, with its typed body: `BAnnot.lam`
      obtain ⟨t', V, c₀, hv, hc₀, ht, hb⟩ := (selab d₁ J).lam
      cases hv with
      | lam hbody =>
          exact ⟨.lam _ _ t' c₀, .lam (.lam hbody) hc₀, by simp only [ADef.erase, ht],
            fun Ξ hΞ => hb Ξ hΞ⟩
  | .ty_def_new (b := b) ht d₁ =>
      -- the body of a nested literal is a pDOT derivation: its plain annotation
      intro R X c hR hr hc hRp hcp
      have hP : PTy J G (.sel (.cast R c) b) (.mu _) := .sel (.cast hR hc)
      have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
      have hU := PTy.unfold hP
      rw [hpath] at hU
      obtain ⟨D', hD, he, hDp⟩ :=
        pannot_defs d₁ J hU hpath .id (show evPlain (.unfold (.sel (.cast R c) b)) from ⟨hRp, hcp⟩)
          trivial
      exact ⟨_, (DTy.new_of_opened ht hR hr hc hD he).1, (DTy.new_of_opened ht hR hr hc hD he).2,
        fun Ξ _ => plain_def_backed _ Ξ ⟨plain_defs_reskel D' Rename.succ _ hDp, hRp, hcp⟩⟩
  | .ty_def_path d₁ =>
      intro R X c _ _ _ _ _
      obtain ⟨Q, hQ, hq, hb⟩ := (selab d₁ J).path
      exact ⟨.path _ _ Q, .path hQ hq, rfl, hb⟩
  | .ty_def_new_fresh (b := b) (T := T) ht d₁ =>
      -- GDOT-9: the body under its fresh self, by the recursion, at the empty alias relation
      intro R X c hR hr hc hRp hcp
      have hP : PTy J G (.sel (.cast R c) b) (.mu T) := .sel (.cast hR hc)
      have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
      obtain ⟨ds', hds, he, hb⟩ :=
        selab_defs d₁ (fun _ _ => False) (R := .var .here) (c := .id) .var rfl .id trivial trivial
      -- the stored body is that annotation with its self unfolded; no reconstruction
      refine ⟨.new b T (ds'.esubst ESub.openRoot) (.sel (.cast R c) b),
        new_fresh ht hP hpath hds, by simp only [ADef.erase, stored_body_erase, he], ?_⟩
      intro Ξ hΞ
      -- the body under the lifted table: outer claims kept, no entry for the nested self
      exact ⟨stored_body_backed (hb _ hΞ.lift), plain_ev_backed _ Ξ ⟨hRp, hcp⟩⟩
/-- Elaboration of a definition list. -/
theorem selab_defs {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {ds : Defs s} {T : Ty s}
    (d : SDefs G Δ r ds T) (J : PRel s) :
    ∀ {R : PEv s} {X : Ty s} {c : Co s}, PTy J G R X → R.path = r → CTy J G c X T →
      evPlain R → coPlain c →
      ∃ ds', DsTy J G r ds' T ∧ ds'.erase = ds ∧ ∀ Ξ, Matches Δ Ξ → ds'.Backed Ξ := by
  match d with
  | .ty_defs_one d₁ =>
      intro R X c hR hr hc hRp hcp
      obtain ⟨d', hd, he, hb⟩ := selab_def d₁ J hR hr hc hRp hcp
      exact ⟨.cons .nil d', .one hd, by simp only [ADefs.erase, he],
        fun Ξ hΞ => ⟨trivial, hb Ξ hΞ⟩⟩
  | .ty_defs_cons d₁ d₂ hn =>
      intro R X c hR hr hc hRp hcp
      obtain ⟨ds', hds, hes, hsb⟩ := selab_defs d₁ J hR hr (.seq hc .p1) hRp ⟨hcp, trivial⟩
      obtain ⟨d', hd, he, hb⟩ := selab_def d₂ J hR hr (.seq hc .p2) hRp ⟨hcp, trivial⟩
      exact ⟨.cons ds' d', .cons hds hd (by rw [hes, he]; exact hn),
        by simp only [ADefs.erase, hes, he], fun Ξ hΞ => ⟨hsb Ξ hΞ, hb Ξ hΞ⟩⟩
end

/-! ## What the rules for a literal with a tree elaborate to (GDOT-18; GDOT-21) -/

/-- **The value rule elaborates to a sealed literal with a certificate** (GDOT-21).  The metadata
have the shape of the source tree; the term is typed at the type `V` of the rule, with exact
erasure; and **one table backs the definitions and the certificate**: the table collected from
the metadata, over any table that matches `Δ`.  The definitions, the metadata and the
certificate are chosen before the table. -/
theorem new_pub_annot {s : Sig} {G : Ctx s} {Δ : SCl s} {T : Ty (s,x)} {ds : Defs (s,x)}
    {V : Ty s} (M : STree s)
    (dds : SDefs (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T)
    (dtree : TreeTy s.length G Δ T ds M)
    (dp : STy (G.cons (.mu T)) (Δ.cons (claims M.flat)) (.path (.var .here)) V.weaken)
    (J : PRel s) :
    ∃ (ds' : ADefs (s,x)) (M' : Meta s) (Q : PEv (s,x)), shape M' = M ∧ ds'.erase = ds ∧
      TTy J G (.valS T ds' M' Q) V ∧ Q.path = .var .here ∧
      ∀ Ξ, Matches Δ Ξ →
        ds'.Backed (consTab Ξ (flatTab M'.flat)) ∧ Q.Backed (consTab Ξ (flatTab M'.flat)) ∧
        (ATm.valS T ds' M' Q).Backed Ξ := by
  obtain ⟨ds', hds, he, hdb⟩ :=
    selab_defs dds J.lift (R := .var .here) (c := .id) .var rfl .id trivial trivial
  obtain ⟨M', hsh, hMty, hMok, hMb⟩ := tree_elab dtree J ds' he
  obtain ⟨Q, hQ, hq, hQb⟩ := (selab dp J.lift).path
  refine ⟨ds', M', Q, hsh, he, .valS (.new hds) hMty hQ hq, hq, ?_⟩
  intro Ξ hΞ
  have hM : Matches (Δ.cons (claims M.flat)) (consTab Ξ (flatTab M'.flat)) := by
    rw [← hsh]
    exact matches_tree hΞ M'
  exact ⟨hdb _ hM, hQb _ hM, hdb _ hM, hMok, hMb Ξ hΞ, hQb _ hM⟩

/-- **Subsumption of a certified literal** (GDOT-21): the annotation is still a sealed literal,
with the same metadata; the coercion of the subsumption, weakened, is a cast on its
certificate. -/
theorem new_pub_sub_annot {s : Sig} {G : Ctx s} {Δ : SCl s} {T : Ty (s,x)} {ds : Defs (s,x)}
    {V W : Ty s} (M : STree s)
    (dds : SDefs (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T)
    (dtree : TreeTy s.length G Δ T ds M)
    (dp : STy (G.cons (.mu T)) (Δ.cons (claims M.flat)) (.path (.var .here)) V.weaken)
    (e : SSub G Δ V W) (J : PRel s) :
    ∃ (ds' : ADefs (s,x)) (M' : Meta s) (Q : PEv (s,x)) (c : Co s), shape M' = M ∧
      ds'.erase = ds ∧ TTy J G (.valS T ds' M' (.cast Q c.weaken)) W ∧
      ∀ Ξ, Matches Δ Ξ → (ATm.valS T ds' M' (.cast Q c.weaken)).Backed Ξ := by
  obtain ⟨ds', M', Q, hsh, he, ht, hq, hb⟩ := new_pub_annot M dds dtree dp J
  obtain ⟨c, hc, hcb⟩ := selab_sub e J
  cases ht with
  | valS hv hM hQ _ =>
      refine ⟨ds', M', Q, c, hsh, he,
        .valS hv hM (.cast hQ (hc.weaken (fun _ _ h => h) (.mu T))) hq, ?_⟩
      intro Ξ hΞ
      have h₀ := (hb Ξ hΞ).2.2
      exact ⟨h₀.1, h₀.2.1, h₀.2.2.1, h₀.2.2.2,
        CoPDotEval.backed_rename_co c (sealRen_succ_cons Ξ _) (hcb Ξ hΞ)⟩

/-- **A certified literal as the initializer of an ordinary `let`** (GDOT-21): the annotated
initializer is the sealed literal under an identity cast.  It gives the bound variable **no
entry**; the continuation is backed in the lifted table; the metadata are in the term. -/
theorem new_pub_let_annot {s : Sig} {G : Ctx s} {Δ : SCl s} {T : Ty (s,x)} {ds : Defs (s,x)}
    {V : Ty s} {u : Tm (s,x)} {U : Ty s} (M : STree s)
    (dds : SDefs (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T)
    (dtree : TreeTy s.length G Δ T ds M)
    (dp : STy (G.cons (.mu T)) (Δ.cons (claims M.flat)) (.path (.var .here)) V.weaken)
    (du : STy (G.cons V) Δ.lift u U.weaken) (J : PRel s) :
    ∃ (ds' : ADefs (s,x)) (M' : Meta s) (Q : PEv (s,x)) (u' : ATm (s,x)), shape M' = M ∧
      ds'.erase = ds ∧ u'.erase = u ∧
      TTy J G (.lett (.cast (.valS T ds' M' Q) .id) u') U ∧
      (bound (ATm.cast (.valS T ds' M' Q) .id) = fun _ _ => none) ∧
      ∀ Ξ, Matches Δ Ξ → (ATm.lett (.cast (.valS T ds' M' Q) .id) u').Backed Ξ := by
  obtain ⟨ds', M', Q, hsh, he, ht, _, hb⟩ := new_pub_annot M dds dtree dp J
  obtain ⟨u', hu, heu, hub⟩ := (selab du J.lift).tm
  refine ⟨ds', M', Q, u', hsh, he, heu, .lett (.cast ht .id) hu, rfl, ?_⟩
  intro Ξ hΞ
  refine ⟨⟨(hb Ξ hΞ).2.2, trivial⟩, ?_⟩
  show u'.Backed (consTab Ξ (fun _ _ => none))
  rw [consTab_empty]
  exact hub _ hΞ.lift

/-- **The rule of GDOT-18, derived** (`STy.ty_new_tree`): at the precise type the certificate is
the allocation variable itself. -/
theorem new_tree_annot {s : Sig} {G : Ctx s} {Δ : SCl s} {T : Ty (s,x)} {ds : Defs (s,x)}
    (M : STree s) (dds : SDefs (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T)
    (dtree : TreeTy s.length G Δ T ds M) (J : PRel s) :
    ∃ (ds' : ADefs (s,x)) (M' : Meta s), shape M' = M ∧ ds'.erase = ds ∧
      TTy J G (.valS T ds' M' (.var .here)) (.mu T) ∧
      ∀ Ξ, Matches Δ Ξ → (ATm.valS T ds' M' (.var .here)).Backed Ξ := by
  obtain ⟨ds', hds, he, hdb⟩ :=
    selab_defs dds J.lift (R := .var .here) (c := .id) .var rfl .id trivial trivial
  obtain ⟨M', hsh, hMty, hMok, hMb⟩ := tree_elab dtree J ds' he
  refine ⟨ds', M', hsh, he, .valS (.new hds) hMty .var rfl, ?_⟩
  intro Ξ hΞ
  have hM : Matches (Δ.cons (claims M.flat)) (consTab Ξ (flatTab M'.flat)) := by
    rw [← hsh]
    exact matches_tree hΞ M'
  exact ⟨hdb _ hM, hMok, hMb Ξ hΞ, trivial⟩

/-- **The annotation of an ordinary `let`**, whatever rule typed its initializer: the annotated
initializer gives the bound variable **no entry**, and the annotated continuation is backed in
the lifted table.  When the initializer is a literal typed by the value rule, its annotation is
the sealed literal, with its certificate, under an identity cast (`BAnnot.init`). -/
theorem ordinary_let_annot {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {u : Tm (s,x)}
    {T U : Ty s} (d₁ : STy G Δ t T) (d₂ : STy (G.cons T) Δ.lift u U.weaken) (J : PRel s) :
    ∃ (t' : ATm s) (u' : ATm (s,x)), TTy J G (.lett t' u') U ∧ t'.erase = t ∧ u'.erase = u ∧
      (bound t' = fun _ _ => none) ∧
      ∀ Ξ, Matches Δ Ξ → t'.Backed Ξ ∧ u'.Backed Ξ.lift := by
  obtain ⟨t', ht, het, hbd, htb⟩ := (selab d₁ J).init
  obtain ⟨u', hu, heu, hub⟩ := (selab d₂ J.lift).tm
  exact ⟨t', u', .lett ht hu, het, heu, hbd, fun Ξ hΞ => ⟨htb Ξ hΞ, hub _ hΞ.lift⟩⟩

/-! ## From a source derivation to safety -/

/-- **Sound elaboration**: a derivation has an annotation typed at the same type at every alias
relation, with exact erasure, backed by every table that matches the claim environment.  The
annotation is chosen before the table. -/
theorem elaboration {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} (d : STy G Δ t T)
    (J : PRel s) : ∃ a, TTy J G a T ∧ a.erase = t ∧ ∀ Ξ, Matches Δ Ξ → a.Backed Ξ := by
  exact (selab d J).tm

/-- **A closed source derivation gives an admissible term** with the given erasure. -/
theorem source_adm {t : Tm []} {T : Ty []} (d : STy .nil SCl.empty t T) :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a T ∧ a.erase = t := by
  obtain ⟨a, ha, he, hb⟩ := elaboration d Eq
  exact ⟨a, ⟨ha, hb _ (Matches.empty _)⟩, he⟩

/-- **Safety from a source derivation**: every configuration the pinned reduction reaches from a
closed term typed by the source rules is a normal form or steps, and a path in focus has safe
lookup. -/
theorem source_safety {t : Tm []} {T : Ty []} (d : STy .nil SCl.empty t T) {c : Conf}
    (hc : Reds ⟨[], .nil, t⟩ c) :
    (NormForm c.tm ∨ ∃ c', PDot.Source.Step c c') ∧
      (∀ p, c.tm = .path p → PathSafe c.store p) := by
  obtain ⟨a, ha, he⟩ := source_adm d
  subst he
  exact admissible_erasure_safety ha hc

/-- **Execution lifting from a source derivation**: one admissible annotation, fixed before the
executions, from which every source execution is lifted. -/
theorem source_lift {t : Tm []} {T : Ty []} (d : STy .nil SCl.empty t T) :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a T ∧ a.erase = t ∧
      ∀ {c : Conf}, Reds ⟨[], .nil, t⟩ c →
        ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
          MSteps (Cfg.init a) st ρ ∧ Ok st (T.rename ρ) ∧ st.erase = c := by
  obtain ⟨a, ha, he⟩ := source_adm d
  subst he
  exact ⟨a, ha, rfl, fun hc => reach_annotated ha hc⟩

end SealSource

import Coercions.CoPDot.Core.Rules
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Relation
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Conversion
import Coercions.CoPDot.PDot.ReplU
import Coercions.CoPDot.PDot.TypingU
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Evidence
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Terms
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Reskel
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Occurs
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Typing
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Annotation
import Coercions.CoPDot.Core.Proof.CoPDotEval.Shape
import Coercions.CoPDot.Core.Proof.CoPDotEval.Lookup
import Coercions.CoPDot.Core.Proof.CoPDotEval.Resolution
import Coercions.CoPDot.Core.Proof.CoPDotEval.CoInv
import Coercions.CoPDot.Core.Proof.CoPDotEval.Seals
import Coercions.CoPDot.Core.Proof.CoPDotEval.Views
import Coercions.CoPDot.Core.Proof.CoPDotEval.Canon
import Coercions.CoPDot.Core.Proof.CoPDotEval.Eval
import Coercions.CoPDot.Core.Proof.CoPDotStore.Binding
import Coercions.CoPDot.Core.Proof.CoPDotStore.Renaming
import Coercions.CoPDot.Core.Proof.CoPDotStore.Substitution
import Coercions.CoPDot.Core.Proof.CoPDotStore.Instantiate
import Coercions.CoPDot.Core.Proof.CoPDotEval.Backed
import Coercions.CoPDot.Core.Proof.CoPDotEval.Safety
import Coercions.CoPDot.Core.Proof.CoPDotEval.Measure
import Coercions.CoPDot.Core.Proof.CoPDotEval.Local
import Coercions.CoPDot.Core.Proof.CoPDotEval.Normal
import Coercions.CoPDot.Core.Proof.CoPDotStore.Corollaries
import Coercions.CoPDot.Core.Proof.CoPDotStore.CtxRename
import Coercions.CoPDot.Core.Proof.SealPaths.Rank
import Coercions.CoPDot.Core.Proof.SealPaths.Alloc
import Coercions.CoPDot.Core.Proof.CoPDotStore.Store
import Coercions.CoPDot.Core.Proof.SealStore.Tables
import Coercions.CoPDot.Core.Proof.LocSeals.Finite
import Coercions.CoPDot.Core.Proof.LocSeals.Opening
import Coercions.CoPDot.Core.Proof.NestedStore.Meta
import Coercions.CoPDot.Core.Proof.NestedStore.Collect
import Coercions.CoPDot.Core.Proof.NestedStore.Subst
import Coercions.CoPDot.Core.Proof.SealStore.Static
import Coercions.CoPDot.Core.Proof.CoPDotStore.Open
import Coercions.CoPDot.Core.Proof.CoPDotStore.SourceLookup
import Coercions.CoPDot.Core.Proof.NestedStore.Store
import Coercions.CoPDot.Core.Proof.CoPDotMach.Raw
import Coercions.CoPDot.Core.Proof.CoPDotMach.Runtime
import Coercions.CoPDot.Core.Proof.CoPDotMach.Machine
import Coercions.CoPDot.Core.Proof.CoPDotMach.Erase
import Coercions.CoPDot.Core.Proof.CoPDotMach.Tools
import Coercions.CoPDot.Core.Proof.CoPDotMach.Admin
import Coercions.CoPDot.Core.Proof.CoPDotBridge.Lift
import Coercions.CoPDot.Core.Proof.SealSource.Rules
import Coercions.CoPDot.Core.Proof.SealSource.Plain
import Coercions.CoPDot.Core.Proof.SealSource.Coverage
import Coercions.CoPDot.Core.Proof.SealSource.Fresh

/-! *Ported for GDOT-80-R2* from `OptProof/SealSource/Elab.lean` of the frozen GDOT-80 package (sha256 `d3fe108a8dbe93ce9263a798a8da75580193f401a4a5c458c519acd7c09d337a`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `SealSource.Elab` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/SealSource/Elab.lean` (sha256 `9fc8e7d59983f441bdc019d89db2d43377c7b8c11fb053c8a1428cf4dbeeddfa`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace SealSourceW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl Conf Reds NormForm PathSafe)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW (SealTab MemSeal lvl lvl_lt strengthen)

open CoPDotStoreW (ESub.openRoot)

open CoPDotMachW

open CoPDotBridgeW

open SealPathsW

open SealStoreW

open NestedStoreW (Meta Metas MetaTy MetasTy MetaOk MetasOk MetaBacked MetasBacked OnlyRoot KeyCoh flatTab instSeal selPath)

open LocSealsW (listTab)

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
  | .sngl_refl d₁ =>
      -- **GDOT-80**: a path at its own singleton, by the evidence of the path
      obtain ⟨P, hP, hp, av, k⟩ := npath d₁ J
      subst hp
      exact ⟨.srefl P, .srefl hP, rfl, av, k⟩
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
  -- **GDOT-80-R2**: the elimination reads no variable and fetches nothing
  | .mu_elim => exact ⟨.unmu, .unmu, fun _ _ => trivial, fun _ _ => trivial⟩
  -- **GDOT-80**: the union rules and the singleton rule
  | .or1 => exact ⟨.inl, .inl, fun _ _ => trivial, fun _ _ => trivial⟩
  | .or2 => exact ⟨.inr, .inr, fun _ _ => trivial, fun _ _ => trivial⟩
  | .or_elim d₁ d₂ =>
      obtain ⟨c₁, h₁, a₁, k₁⟩ := nsub d₁ J
      obtain ⟨c₂, h₂, a₂, k₂⟩ := nsub d₂ J
      exact ⟨.case c₁ c₂, .case h₁ h₂, fun y hy => ⟨a₁ y hy, a₂ y hy⟩,
        fun Ξ h => ⟨k₁ Ξ h, k₂ Ξ h⟩⟩
  | .sngl_self dp =>
      obtain ⟨P, hP, hp, av, k⟩ := npath dp J
      subst hp
      exact ⟨.sself P, .sself hP, av, k⟩
end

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
  rw [NestedStoreW.instSeal_V, NestedStoreW.instSeal_L, NestedStoreW.instSeal_U]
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
    CoPDotStoreW.ADefs.get? ds' A = some (.typ A V) := by
  subst he
  rw [CoPDotStoreW.ADefs.erase_get] at h
  cases h₀ : CoPDotStoreW.ADefs.get? ds' A with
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
      CoPDotStoreW.ADefs.get? ds' b = some (.new b T dnA P) ∧ dnA.erase = dn := by
  subst he
  rw [CoPDotStoreW.ADefs.erase_get] at h
  cases h₀ : CoPDotStoreW.ADefs.get? ds' b with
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
          CoPDotEvalW.backed_rename_co c (sealRen_succ_cons Ξ _) (hcb Ξ hΞ)⟩
  | app p q =>
      obtain ⟨t', ht, he, hb⟩ := h.tm
      exact ⟨.cast t' c, .cast ht hc, he, fun Ξ hΞ => ⟨hb Ξ hΞ, hcb Ξ hΞ⟩⟩
  | lett t u =>
      obtain ⟨t', ht, he, hb⟩ := h.tm
      exact ⟨.cast t' c, .cast ht hc, he, fun Ξ hΞ => ⟨hb Ξ hΞ, hcb Ξ hΞ⟩⟩


end BAnnot


end SealSourceW

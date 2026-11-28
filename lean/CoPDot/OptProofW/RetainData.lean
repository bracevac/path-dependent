import OptProof.Embed
import OptWContracts

/-! *Ported for GDOT-80-R2* from `OptProof/RetainData.lean` of the frozen GDOT-80 package (sha256 `13b6b794a9c5d8e6fd70006d3c9f33b546bf5c991efab3c6530df314b71adf64`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# GDOT-80: embedding the claim environments and interface trees; the relations of retention

Written by hand.  The frozen interface trees and claim environments of `SealSource` mapped into the
candidate `SealSourceW`, with the lemmas that the candidate's copies of the functions on them
agree; and the two relations along which retention maps a frozen derivation:

* `CtxRel G₀ G`: every variable has in `G` the embedded type it has in `G₀`, **or** its type in
  `G₀` is `⊤`.  `ofCtx G₀` is related to `G₀`; so is every candidate context in which only the
  variables at `⊤` have other types.
* `ClRel Δ₀ Δ`: every frozen claim is, embedded, a claim of `Δ`.  `ofSCl Δ₀` is related; so is
  every larger candidate environment.
-/

namespace OptWP

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (ofTy ofDec ofTm ofVal ofDef ofDefs ofRhs ofCtx ofTy_weaken ofTy_substPath)

/-! ## The functions on paths and variables agree -/

theorem fieldPath_eq {s : Sig} : ∀ (p : Path s) (fs : List Label),
    SealSourceW.fieldPath p fs = SealSource.fieldPath p fs
  | _, [] => rfl
  | p, b :: fs => by simp only [SealSourceW.fieldPath, SealSource.fieldPath, fieldPath_eq _ fs]

theorem unweaken_eq {s : Sig} : ∀ (l : Path (s,x)), SealSourceW.unweaken l = SealSource.unweaken l
  | .var .here => rfl
  | .var (.there _) => rfl
  | .sel p a => by simp only [SealSourceW.unweaken, SealSource.unweaken, unweaken_eq p]

theorem level_eq : ∀ {s : Sig} {k : Kind} (y : BVar s k), SealSourceW.level y = SealSource.level y
  | _, _, .here => rfl
  | _, _, .there y => by simp only [SealSourceW.level, SealSource.level, level_eq y]

/-! ## Interface declarations and trees -/

/-- A frozen interface declaration, embedded. -/
def ofSDecl {s : Sig} (e : SealSource.SDecl s) : SealSourceW.SDecl s :=
  ⟨e.A, ofTy e.V, ofTy e.L, ofTy e.U⟩

mutual
/-- A frozen interface tree, embedded. -/
def ofSTree : {s : Sig} → SealSource.STree s → SealSourceW.STree s
  | _, .node I kids => .node (I.map ofSDecl) (ofSTrees kids)
def ofSTrees : {t : Sig} → SealSource.STrees t → SealSourceW.STrees t
  | _, .nil => .nil
  | _, .cons ks b M => .cons (ofSTrees ks) b (ofSTree M)
end

/-- A flattened entry, embedded. -/
def ofFlat {s : Sig} (f : List Label × SealSource.SDecl s) : List Label × SealSourceW.SDecl s :=
  (f.1, ofSDecl f.2)

theorem ofSDecl_inst {s : Sig} (e : SealSource.SDecl (s,x)) (p : Path s) :
    ofSDecl (SealSource.instDecl e p) = SealSourceW.instDecl (ofSDecl e) p := by
  simp only [ofSDecl, SealSource.instDecl, SealSourceW.instDecl, ofTy_substPath]

mutual
theorem ofSTree_flat : ∀ {s : Sig} (M : SealSource.STree s),
    (ofSTree M).flat = M.flat.map ofFlat
  | _, .node I kids => by
      simp only [ofSTree, SealSourceW.STree.flat, SealSource.STree.flat, List.map_append,
        List.map_map, ofSTrees_flatWith]
      rfl
theorem ofSTrees_flatWith : ∀ {t : Sig} (p : Path t) (ks : SealSource.STrees t),
    SealSourceW.STrees.flatWith p (ofSTrees ks) = (SealSource.STrees.flatWith p ks).map ofFlat
  | _, _, .nil => rfl
  | _, p, .cons ks b M => by
      simp only [ofSTrees, SealSourceW.STrees.flatWith, SealSource.STrees.flatWith,
        List.map_append, List.map_map, ofSTrees_flatWith p ks, ofSTree_flat M]
      congr 1
      apply List.map_congr_left
      intro f _
      simp only [Function.comp, ofFlat, ofSDecl_inst]
end

theorem claims_map {s : Sig} : ∀ (L : List (List Label × SealSource.SDecl (s,x)))
    (l : Path (s,x)) (A : Label),
    SealSourceW.claims (L.map ofFlat) l A =
      (SealSource.claims L l A).map (fun b => (ofTy b.1, ofTy b.2))
  | [], _, _ => rfl
  | f :: L, l, A => by
      simp only [List.map_cons, SealSourceW.claims, SealSource.claims, ofFlat, ofSDecl,
        fieldPath_eq]
      split <;> simp_all [claims_map L l A]

theorem fkey_map {s : Sig} (L : List (List Label × SealSource.SDecl s)) :
    (L.map ofFlat).map SealSourceW.fkey = L.map SealSource.fkey := by
  simp only [List.map_map]
  rfl

/-! ## The claim relation -/

/-- Every frozen claim, embedded, is a claim of the candidate environment. -/
def ClRel {s : Sig} (Δ₀ : SealSource.SCl s) (Δ : SealSourceW.SCl s) : Prop :=
  ∀ (l : Path s) (A : Label) (L U : PDot.Source.Ty s), Δ₀ l A = some (L, U) →
    Δ l A = some (ofTy L, ofTy U)

theorem ClRel.of {s : Sig} (Δ₀ : SealSource.SCl s) : ClRel Δ₀ (OptW.ofSCl Δ₀) := by
  intro l A L U h
  simp only [OptW.ofSCl, h, Option.map_some]

theorem ClRel.cons {s : Sig} {Δ₀ : SealSource.SCl s} {Δ : SealSourceW.SCl s} (h : ClRel Δ₀ Δ)
    {N₀ : Path (s,x) → Label → Option (PDot.Source.Ty (s,x) × PDot.Source.Ty (s,x))}
    {N : Path (s,x) → Label → Option (PDotU.Ty (s,x) × PDotU.Ty (s,x))}
    (hN : ∀ l A L U, N₀ l A = some (L, U) → N l A = some (ofTy L, ofTy U)) :
    ClRel (Δ₀.cons N₀) (Δ.cons N) := by
  intro l A L U e
  simp only [SealSource.SCl.cons, SealSourceW.SCl.cons, unweaken_eq] at e ⊢
  cases hu : SealSource.unweaken l with
  | none => rw [hu] at e; exact hN l A L U e
  | some l₀ =>
      rw [hu] at e
      simp only at e ⊢
      cases h₀ : Δ₀ l₀ A with
      | none => rw [h₀] at e; cases e
      | some b =>
          rw [h₀] at e
          simp only [Option.map_some, Option.some.injEq] at e
          obtain ⟨L₀, U₀⟩ := b
          rw [h l₀ A L₀ U₀ h₀]
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e ⊢
          obtain ⟨e₁, e₂⟩ := e
          subst e₁; subst e₂
          exact ⟨(ofTy_weaken L₀).symm, (ofTy_weaken U₀).symm⟩

theorem ClRel.lift {s : Sig} {Δ₀ : SealSource.SCl s} {Δ : SealSourceW.SCl s} (h : ClRel Δ₀ Δ) :
    ClRel Δ₀.lift Δ.lift :=
  h.cons (fun _ _ _ _ e => nomatch e)

theorem ClRel.tree {s : Sig} {Δ₀ : SealSource.SCl s} {Δ : SealSourceW.SCl s} (h : ClRel Δ₀ Δ)
    (M : SealSource.STree s) :
    ClRel (Δ₀.cons (SealSource.claims M.flat)) (Δ.cons (SealSourceW.claims (ofSTree M).flat)) := by
  refine h.cons ?_
  intro l A L U e
  rw [ofSTree_flat, claims_map, e]
  rfl

/-! ## The context relation -/

/-- Every variable has in `G` the embedded type it has in `G₀`, or it is at `⊤` in `G₀`. -/
def CtxRel {s : Sig} (G₀ : PDot.Source.Ctx s) (G : PDotU.Ctx s) : Prop :=
  ∀ y : BVar s .var, G.lookup y = ofTy (G₀.lookup y) ∨ G₀.lookup y = .top

theorem CtxRel.of {s : Sig} (G₀ : PDot.Source.Ctx s) : CtxRel G₀ (ofCtx G₀) :=
  fun y => .inl (PDotU.ofCtx_lookup G₀ y)

theorem CtxRel.cons {s : Sig} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (h : CtxRel G₀ G)
    (S : PDot.Source.Ty s) : CtxRel (G₀.cons S) (G.cons (ofTy S)) := by
  intro y
  cases y with
  | here => exact .inl (ofTy_weaken S).symm
  | there y =>
      rcases h y with e | e
      · exact .inl (by
          simp only [PDotU.Ctx.lookup, PDot.Source.Ctx.lookup, e, ofTy_weaken])
      · exact .inr (by simp only [PDot.Source.Ctx.lookup, e]; rfl)

theorem CtxRel.consSelf {s : Sig} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (h : CtxRel G₀ G)
    (T : PDot.Source.Ty (s,x)) : CtxRel (G₀.consSelf T) (G.consSelf (ofTy T)) := by
  intro y
  cases y with
  | here => exact .inl rfl
  | there y =>
      rcases h y with e | e
      · exact .inl (by
          simp only [PDotU.Ctx.lookup, PDot.Source.Ctx.lookup, e, ofTy_weaken])
      · exact .inr (by simp only [PDot.Source.Ctx.lookup, e]; rfl)

/-- The embedded type of a variable, or `⊤` where the frozen context has `⊤`. -/
theorem CtxRel.lookup {s : Sig} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (h : CtxRel G₀ G)
    (y : BVar s .var) (hT : G₀.lookup y ≠ .top) : G.lookup y = ofTy (G₀.lookup y) :=
  (h y).resolve_right hT

end OptWP

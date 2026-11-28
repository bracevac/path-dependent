import OptProofW.RetainData

/-! *Ported for GDOT-80-R2* from `OptProof/Retain.lean` of the frozen GDOT-80 package (sha256 `f471244d43aea0c0bc60d49d6a3362e78b1fe4fc28291bcd5c349bf255052bae`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# GDOT-80: retention of the frozen judgments in the candidate, along the two relations

Written by hand.  Every derivation of a frozen judgment is mapped to a derivation of the
candidate judgment of the same name, at the embedded subject and type, in every candidate context
related by `CtxRel` and every candidate claim environment related by `ClRel`.  A variable whose
frozen type is `⊤` is read at its candidate type and subsumed to `⊤`.

Blocks: replacement; the plain pDOT typing; avoiding mode; justification mode and the tree
typing; the opened fragment; the frozen candidate target of GDOT-78.
-/

namespace OptWP

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (ofTy ofDec ofTm ofVal ofDef ofDefs ofRhs ofCtx ofTy_weaken ofTy_substPath
  ofDefs_substPath ofTy_tight ofDefs_hasnt ofDef_label ofDefs_get)

/-! ## Replacement -/

mutual
def rRepl {s : Sig} {p q : Path s} {T T' : PDot.Source.Ty s} :
    PDot.Source.Repl p q T T' → PDotU.Repl p q (ofTy T) (ofTy T')
  | .rrcd r => .rrcd (rReplDec r)
  | .rand1 r => .rand1 (rRepl r)
  | .rand2 r => .rand2 (rRepl r)
  | .rpath => .rpath
  | .rbnd r => .rbnd (rRepl r)
  | .rall1 r => .rall1 (rRepl r)
  | .rall2 r => .rall2 (rRepl r)
  | .rsngl => .rsngl
def rReplDec {s : Sig} {p q : Path s} {D D' : PDot.Source.Dec s} :
    PDot.Source.ReplDec p q D D' → PDotU.ReplDec p q (ofDec D) (ofDec D')
  | .rdtyp1 r => .rdtyp1 (rRepl r)
  | .rdtyp2 r => .rdtyp2 (rRepl r)
  | .rdtrm r => .rdtrm (rRepl r)
end

/-- A tightness premise, embedded. -/
theorem tight_of {s : Sig} {T : PDot.Source.Ty (s,x)} (h : (PDot.Source.Ty.mu T).tight = true) :
    (PDotU.Ty.mu (ofTy T)).tight = true :=
  (ofTy_tight (.mu T)).trans h

/-- A label-freshness premise, embedded. -/
theorem hasnt_of {s : Sig} {ds : PDot.Source.Defs s} {d : PDot.Source.Def s}
    (h : ds.hasnt d.label) : (ofDefs ds).hasnt (ofDef d).label := by
  rw [ofDef_label]; exact (ofDefs_hasnt ds _).mpr h

/-! ## The plain pDOT typing -/

/-- A variable, at its embedded type or subsumed to `⊤`. -/
def varHas {s : Sig} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (hG : CtxRel G₀ G)
    (y : BVar s .var) : PDotU.HasTy G (.path (.var y)) (ofTy (G₀.lookup y)) :=
  if h : G₀.lookup y = .top then by
    rw [h]; exact .ty_sub (.ty_var rfl) .subtyp_top
  else .ty_var (hG.lookup y h)

mutual
def rHas {s : Sig} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (hG : CtxRel G₀ G)
    {t : PDot.Source.Tm s} {T : PDot.Source.Ty s} :
    PDot.Source.HasTy G₀ t T → PDotU.HasTy G (ofTm t) (ofTy T)
  | .ty_var (x := y) h => by subst h; exact varHas hG y
  | .ty_all_intro (S := S) d => .ty_all_intro (rHas (hG.cons S) d)
  | .ty_all_elim d₁ d₂ => by
      rw [ofTy_substPath]; exact .ty_all_elim (rHas hG d₁) (rHas hG d₂)
  | .ty_new_intro (T := T) d => .ty_new_intro (rDefs (hG.consSelf T) d)
  | .ty_new_elim d => .ty_new_elim (rHas hG d)
  | .ty_rcd_intro d => .ty_rcd_intro (rHas hG d)
  | .ty_let (T := T) d₁ d₂ => by
      have h₂ := rHas (hG.cons T) d₂
      rw [ofTy_weaken] at h₂
      exact .ty_let (rHas hG d₁) h₂
  | .ty_sngl d₁ d₂ => .ty_sngl (rHas hG d₁) (rHas hG d₂)
  | .ty_path_elim d₁ d₂ => .ty_path_elim (rHas hG d₁) (rHas hG d₂)
  | .ty_rec_intro d => by
      have h := rHas hG d
      rw [ofTy_substPath] at h
      exact .ty_rec_intro h
  | .ty_rec_elim d => by
      rw [ofTy_substPath]; exact .ty_rec_elim (rHas hG d)
  | .ty_and_intro d₁ d₂ => .ty_and_intro (rHas hG d₁) (rHas hG d₂)
  | .ty_sub d s₁ => .ty_sub (rHas hG d) (rSub hG s₁)
def rDef {s : Sig} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (hG : CtxRel G₀ G)
    {r : Path s} {d : PDot.Source.Def s} {D : PDot.Source.Dec s} :
    PDot.Source.DefTy G₀ r d D → PDotU.DefTy G r (ofDef d) (ofDec D)
  | .ty_def_typ => .ty_def_typ
  | .ty_def_all d => .ty_def_all (rHas hG d)
  | .ty_def_new ht d => by
      have h := rDefs hG d
      rw [ofDefs_substPath, ofTy_substPath] at h
      exact .ty_def_new (tight_of ht) h
  | .ty_def_path d => .ty_def_path (rHas hG d)
def rDefs {s : Sig} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (hG : CtxRel G₀ G)
    {r : Path s} {ds : PDot.Source.Defs s} {T : PDot.Source.Ty s} :
    PDot.Source.DefsTy G₀ r ds T → PDotU.DefsTy G r (ofDefs ds) (ofTy T)
  | .ty_defs_one d => .ty_defs_one (rDef hG d)
  | .ty_defs_cons d₁ d₂ h => .ty_defs_cons (rDefs hG d₁) (rDef hG d₂) (hasnt_of h)
def rSub {s : Sig} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (hG : CtxRel G₀ G)
    {S T : PDot.Source.Ty s} : PDot.Source.Sub G₀ S T → PDotU.Sub G (ofTy S) (ofTy T)
  | .subtyp_top => .subtyp_top
  | .subtyp_bot => .subtyp_bot
  | .subtyp_refl => .subtyp_refl
  | .subtyp_trans s₁ s₂ => .subtyp_trans (rSub hG s₁) (rSub hG s₂)
  | .subtyp_and11 => .subtyp_and11
  | .subtyp_and12 => .subtyp_and12
  | .subtyp_and2 s₁ s₂ => .subtyp_and2 (rSub hG s₁) (rSub hG s₂)
  | .subtyp_fld s₁ => .subtyp_fld (rSub hG s₁)
  | .subtyp_typ s₁ s₂ => .subtyp_typ (rSub hG s₁) (rSub hG s₂)
  | .subtyp_sngl_pq d₁ d₂ r => .subtyp_sngl_pq (rHas hG d₁) (rHas hG d₂) (rRepl r)
  | .subtyp_sngl_qp d₁ d₂ r => .subtyp_sngl_qp (rHas hG d₁) (rHas hG d₂) (rRepl r)
  | .subtyp_sel2 d => .subtyp_sel2 (rHas hG d)
  | .subtyp_sel1 d => .subtyp_sel1 (rHas hG d)
  | .subtyp_all (S₂ := S₂) s₁ s₂ => .subtyp_all (rSub hG s₁) (rSub (hG.cons S₂) s₂)
end

/-! ## Avoiding mode -/

theorem av_lift {s : Sig} (a : SealSource.Av s) :
    (SealSourceW.Av.lift a : SealSourceW.Av (s,x)) = SealSource.Av.lift a := by
  funext y; cases y <;> rfl

theorem av_self {s : Sig} (a : SealSource.Av s) :
    (SealSourceW.Av.self a : SealSourceW.Av (s,x)) = SealSource.Av.self a := by
  funext y; cases y <;> rfl

theorem av_none {s : Sig} : (SealSourceW.Av.none : SealSourceW.Av s) = SealSource.Av.none := rfl

/-- A variable in avoiding mode. -/
def varN {s : Sig} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (hG : CtxRel G₀ G)
    {Δ : SealSourceW.SCl s} {a : SealSource.Av s} (y : BVar s .var) (ha : a y = false) :
    SealSourceW.NPath G Δ a (.var y) (ofTy (G₀.lookup y)) :=
  if h : G₀.lookup y = .top then by
    rw [h]; exact .sub (.var ha rfl) .top
  else .var ha (hG.lookup y h)

mutual
def rNPath {s : Sig} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (hG : CtxRel G₀ G)
    {Δ₀ : SealSource.SCl s} {Δ : SealSourceW.SCl s} (hΔ : ClRel Δ₀ Δ) {a : SealSource.Av s}
    {p : Path s} {T : PDot.Source.Ty s} :
    SealSource.NPath G₀ Δ₀ a p T → SealSourceW.NPath G Δ a p (ofTy T)
  | .var (x := y) ha h => by subst h; exact varN hG y ha
  | .claim h => .claim (hΔ _ _ _ _ h)
  | .new_elim d => .new_elim (rNPath hG hΔ d)
  | .rcd_intro d => .rcd_intro (rNPath hG hΔ d)
  | .sngl d₁ d₂ => .sngl (rNPath hG hΔ d₁) (rNPath hG hΔ d₂)
  | .path_elim d₁ d₂ => .path_elim (rNPath hG hΔ d₁) (rNPath hG hΔ d₂)
  | .rec_intro d => by
      have h := rNPath hG hΔ d
      rw [ofTy_substPath] at h
      exact .rec_intro h
  | .rec_elim d => by
      rw [ofTy_substPath]; exact .rec_elim (rNPath hG hΔ d)
  | .and_intro d₁ d₂ => .and_intro (rNPath hG hΔ d₁) (rNPath hG hΔ d₂)
  | .sub d s₁ => .sub (rNPath hG hΔ d) (rNSub hG hΔ s₁)
def rNSub {s : Sig} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (hG : CtxRel G₀ G)
    {Δ₀ : SealSource.SCl s} {Δ : SealSourceW.SCl s} (hΔ : ClRel Δ₀ Δ) {a : SealSource.Av s}
    {S T : PDot.Source.Ty s} :
    SealSource.NSub G₀ Δ₀ a S T → SealSourceW.NSub G Δ a (ofTy S) (ofTy T)
  | .top => .top
  | .bot => .bot
  | .refl => .refl
  | .trans s₁ s₂ => .trans (rNSub hG hΔ s₁) (rNSub hG hΔ s₂)
  | .and11 => .and11
  | .and12 => .and12
  | .and2 s₁ s₂ => .and2 (rNSub hG hΔ s₁) (rNSub hG hΔ s₂)
  | .fld s₁ => .fld (rNSub hG hΔ s₁)
  | .typ s₁ s₂ => .typ (rNSub hG hΔ s₁) (rNSub hG hΔ s₂)
  | .sngl_pq d₁ d₂ r => .sngl_pq (rNPath hG hΔ d₁) (rNPath hG hΔ d₂) (rRepl r)
  | .sngl_qp d₁ d₂ r => .sngl_qp (rNPath hG hΔ d₁) (rNPath hG hΔ d₂) (rRepl r)
  | .sel2 d => .sel2 (rNPath hG hΔ d)
  | .sel1 d => .sel1 (rNPath hG hΔ d)
  | .all (S₂ := S₂) s₁ s₂ => by
      have h₂ := rNSub (hG.cons S₂) hΔ.lift s₂
      rw [← av_lift] at h₂
      exact .all (rNSub hG hΔ s₁) h₂
  | .mu (T := T) s₁ => by
      have h₁ := rNSub (hG.consSelf T) hΔ.lift s₁
      rw [← av_self] at h₁
      exact .mu h₁
end

/-! ## Justification mode and the tree typing -/

/-- The allocation root in justification mode. -/
def varJ {s : Sig} {n : Nat} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (hG : CtxRel G₀ G)
    {Δ : SealSourceW.SCl s} (y : BVar s .var) (hl : SealSource.level y = n) :
    SealSourceW.JPath n G Δ (.var y) (ofTy (G₀.lookup y)) :=
  if h : G₀.lookup y = .top then by
    rw [h]; exact .sub (.root ((level_eq y).trans hl) rfl) .top
  else .root ((level_eq y).trans hl) (hG.lookup y h)

mutual
def rJPath {s : Sig} {n : Nat} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (hG : CtxRel G₀ G)
    {Δ₀ : SealSource.SCl s} {Δ : SealSourceW.SCl s} (hΔ : ClRel Δ₀ Δ)
    {p : Path s} {T : PDot.Source.Ty s} :
    SealSource.JPath n G₀ Δ₀ p T → SealSourceW.JPath n G Δ p (ofTy T)
  | .root (y := y) hl h => by subst h; exact varJ hG y hl
  | .claim h hl => .claim (hΔ _ _ _ _ h) (by rw [level_eq]; exact hl)
  | .new_elim d => .new_elim (rJPath hG hΔ d)
  | .rcd_intro d => .rcd_intro (rJPath hG hΔ d)
  | .sngl d₁ d₂ => .sngl (rJPath hG hΔ d₁) (rJPath hG hΔ d₂)
  | .path_elim d₁ d₂ => .path_elim (rJPath hG hΔ d₁) (rJPath hG hΔ d₂)
  | .rec_intro d => by
      have h := rJPath hG hΔ d
      rw [ofTy_substPath] at h
      exact .rec_intro h
  | .rec_elim d => by
      rw [ofTy_substPath]; exact .rec_elim (rJPath hG hΔ d)
  | .and_intro d₁ d₂ => .and_intro (rJPath hG hΔ d₁) (rJPath hG hΔ d₂)
  | .sub d s₁ => .sub (rJPath hG hΔ d) (rJSub hG hΔ s₁)
def rJSub {s : Sig} {n : Nat} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (hG : CtxRel G₀ G)
    {Δ₀ : SealSource.SCl s} {Δ : SealSourceW.SCl s} (hΔ : ClRel Δ₀ Δ)
    {S T : PDot.Source.Ty s} :
    SealSource.JSub n G₀ Δ₀ S T → SealSourceW.JSub n G Δ (ofTy S) (ofTy T)
  | .top => .top
  | .bot => .bot
  | .refl => .refl
  | .trans s₁ s₂ => .trans (rJSub hG hΔ s₁) (rJSub hG hΔ s₂)
  | .and11 => .and11
  | .and12 => .and12
  | .and2 s₁ s₂ => .and2 (rJSub hG hΔ s₁) (rJSub hG hΔ s₂)
  | .fld s₁ => .fld (rJSub hG hΔ s₁)
  | .typ s₁ s₂ => .typ (rJSub hG hΔ s₁) (rJSub hG hΔ s₂)
  | .sngl_pq d₁ d₂ r => .sngl_pq (rJPath hG hΔ d₁) (rJPath hG hΔ d₂) (rRepl r)
  | .sngl_qp d₁ d₂ r => .sngl_qp (rJPath hG hΔ d₁) (rJPath hG hΔ d₂) (rRepl r)
  | .sel2 d => .sel2 (rJPath hG hΔ d)
  | .sel1 d hl => .sel1 (rJPath hG hΔ d) (by rw [level_eq]; exact hl)
  | .inj h => .inj (hΔ _ _ _ _ h)
end

/-- Retention of a family of justification derivations, indexed by the declarations of a node:
the candidate family at the embedded declarations.  By recursion on the list, so that the
membership proofs are only used as propositions. -/
def rDecls {s : Sig} (P₀ : SealSource.SDecl s → Type) (P : SealSourceW.SDecl s → Type)
    (f : ∀ e, P₀ e → P (ofSDecl e)) :
    ∀ (I : List (SealSource.SDecl s)), (∀ e, e ∈ I → P₀ e) →
      ∀ e', e' ∈ I.map ofSDecl → P e'
  | [], _, _, h => absurd h List.not_mem_nil
  | e :: I, g, e', h =>
      if he : e'.A = e.A ∧ e'.V = ofTy e.V ∧ e'.L = ofTy e.L ∧ e'.U = ofTy e.U then
        have h' : e' = ofSDecl e := by
          obtain ⟨A, V, L, U⟩ := e'
          obtain ⟨h₁, h₂, h₃, h₄⟩ := he
          simp only at h₁ h₂ h₃ h₄
          subst h₁ h₂ h₃ h₄
          rfl
        h' ▸ f e (g e List.mem_cons_self)
      else
        rDecls P₀ P f I (fun e₀ h₀ => g e₀ (List.mem_cons_of_mem _ h₀)) e' (by
          rcases List.mem_cons.mp h with h₁ | h₁
          · exact absurd (by subst h₁; exact ⟨rfl, rfl, rfl, rfl⟩) he
          · exact h₁)

mutual
def rTree {n : Nat} : {s : Sig} → {G₀ : PDot.Source.Ctx s} → {G : PDotU.Ctx s} →
    CtxRel G₀ G → {Δ₀ : SealSource.SCl s} → {Δ : SealSourceW.SCl s} → ClRel Δ₀ Δ →
    {T : PDot.Source.Ty (s,x)} → {ds : PDot.Source.Defs (s,x)} → {M : SealSource.STree s} →
    SealSource.TreeTy n G₀ Δ₀ T ds M → SealSourceW.TreeTy n G Δ (ofTy T) (ofDefs ds) (ofSTree M)
  | _, _, _, hG, _, _, hΔ, T, ds, _, .node (I := I) (kids := kids) hget hnd hL hU hk => by
      have hG' := hG.consSelf T
      have hΔ' := hΔ.tree (.node I kids)
      refine .node ?_ ?_ ?_ ?_ ?_
      · intro e' he'
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
        show (ofDefs ds).get e.A = some (.typ e.A (ofTy e.V))
        rw [ofDefs_get, hget e he]
        rfl
      · have h := hnd
        rw [← fkey_map, ← ofSTree_flat] at h
        exact h
      · exact rDecls _ _ (fun e d => rJSub hG' hΔ' d) I hL
      · exact rDecls _ _ (fun e d => rJSub hG' hΔ' d) I hU
      · exact rKids hG' hΔ' hk
def rKids {n : Nat} : {t : Sig} → {G₀ : PDot.Source.Ctx t} → {G : PDotU.Ctx t} →
    CtxRel G₀ G → {Δ₀ : SealSource.SCl t} → {Δ : SealSourceW.SCl t} → ClRel Δ₀ Δ →
    {ds : PDot.Source.Defs t} → {ks : SealSource.STrees t} →
    SealSource.KidsTy n G₀ Δ₀ ds ks → SealSourceW.KidsTy n G Δ (ofDefs ds) (ofSTrees ks)
  | _, _, _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, hG, _, _, hΔ, ds, _, .cons hks hget htree =>
      .cons (rKids hG hΔ hks) (by rw [ofDefs_get, hget]; rfl) (rTree hG hΔ htree)
end

/-! ## The opened fragment -/

/-- A variable in the opened fragment. -/
def varF {s : Sig} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (hG : CtxRel G₀ G)
    {Δ : SealSourceW.SCl s} (y : BVar s .var) :
    OpenedRecW.FTy G Δ (.path (.var y)) (ofTy (G₀.lookup y)) :=
  if h : G₀.lookup y = .top then by
    rw [h]; exact .ty_sub (.ty_var rfl) .subtyp_top
  else .ty_var (hG.lookup y h)

mutual
def rFTy {s : Sig} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (hG : CtxRel G₀ G)
    {Δ₀ : SealSource.SCl s} {Δ : SealSourceW.SCl s} (hΔ : ClRel Δ₀ Δ)
    {t : PDot.Source.Tm s} {T : PDot.Source.Ty s} :
    OpenedRec.FTy G₀ Δ₀ t T → OpenedRecW.FTy G Δ (ofTm t) (ofTy T)
  | .ty_var (x := y) h => by subst h; exact varF hG y
  | .ty_all_intro (S := S) d => .ty_all_intro (rFTy (hG.cons S) hΔ.lift d)
  | .ty_all_elim d₁ d₂ => by
      rw [ofTy_substPath]; exact .ty_all_elim (rFTy hG hΔ d₁) (rFTy hG hΔ d₂)
  | .ty_new_intro (T := T) d => .ty_new_intro (rFDefs (hG.consSelf T) hΔ.lift d)
  | .ty_new_elim d => .ty_new_elim (rFTy hG hΔ d)
  | .ty_rcd_intro d => .ty_rcd_intro (rFTy hG hΔ d)
  | .ty_let (T := T) d₁ d₂ => by
      have h₂ := rFTy (hG.cons T) hΔ.lift d₂
      rw [ofTy_weaken] at h₂
      exact .ty_let (rFTy hG hΔ d₁) h₂
  | .ty_sngl d₁ d₂ => .ty_sngl (rFTy hG hΔ d₁) (rFTy hG hΔ d₂)
  | .ty_path_elim d₁ d₂ => .ty_path_elim (rFTy hG hΔ d₁) (rFTy hG hΔ d₂)
  | .ty_rec_intro d => by
      have h := rFTy hG hΔ d
      rw [ofTy_substPath] at h
      exact .ty_rec_intro h
  | .ty_rec_elim d => by
      rw [ofTy_substPath]; exact .ty_rec_elim (rFTy hG hΔ d)
  | .ty_and_intro d₁ d₂ => .ty_and_intro (rFTy hG hΔ d₁) (rFTy hG hΔ d₂)
  | .ty_sub d s₁ => .ty_sub (rFTy hG hΔ d) (rFSub hG hΔ s₁)
  | .ty_claim h => .ty_claim (hΔ _ _ _ _ h)
def rFDef {s : Sig} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (hG : CtxRel G₀ G)
    {Δ₀ : SealSource.SCl s} {Δ : SealSourceW.SCl s} (hΔ : ClRel Δ₀ Δ)
    {r : Path s} {d : PDot.Source.Def s} {D : PDot.Source.Dec s} :
    OpenedRec.FDef G₀ Δ₀ r d D → OpenedRecW.FDef G Δ r (ofDef d) (ofDec D)
  | .ty_def_typ => .ty_def_typ
  | .ty_def_all d => .ty_def_all (rFTy hG hΔ d)
  | .ty_def_open ht d => by
      have h := rFDefs hG hΔ d
      rw [ofDefs_substPath, ofTy_substPath] at h
      exact .ty_def_open (tight_of ht) h
  | .ty_def_path d => .ty_def_path (rFTy hG hΔ d)
  | .ty_def_new_fresh (T := T) ht d => .ty_def_new_fresh (tight_of ht) (rFDefs (hG.consSelf T) hΔ.lift d)
def rFDefs {s : Sig} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (hG : CtxRel G₀ G)
    {Δ₀ : SealSource.SCl s} {Δ : SealSourceW.SCl s} (hΔ : ClRel Δ₀ Δ)
    {r : Path s} {ds : PDot.Source.Defs s} {T : PDot.Source.Ty s} :
    OpenedRec.FDefs G₀ Δ₀ r ds T → OpenedRecW.FDefs G Δ r (ofDefs ds) (ofTy T)
  | .ty_defs_one d => .ty_defs_one (rFDef hG hΔ d)
  | .ty_defs_cons d₁ d₂ h => .ty_defs_cons (rFDefs hG hΔ d₁) (rFDef hG hΔ d₂) (hasnt_of h)
def rFSub {s : Sig} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (hG : CtxRel G₀ G)
    {Δ₀ : SealSource.SCl s} {Δ : SealSourceW.SCl s} (hΔ : ClRel Δ₀ Δ)
    {S T : PDot.Source.Ty s} : OpenedRec.FSub G₀ Δ₀ S T → OpenedRecW.FSub G Δ (ofTy S) (ofTy T)
  | .subtyp_top => .subtyp_top
  | .subtyp_bot => .subtyp_bot
  | .subtyp_refl => .subtyp_refl
  | .subtyp_trans s₁ s₂ => .subtyp_trans (rFSub hG hΔ s₁) (rFSub hG hΔ s₂)
  | .subtyp_and11 => .subtyp_and11
  | .subtyp_and12 => .subtyp_and12
  | .subtyp_and2 s₁ s₂ => .subtyp_and2 (rFSub hG hΔ s₁) (rFSub hG hΔ s₂)
  | .subtyp_fld s₁ => .subtyp_fld (rFSub hG hΔ s₁)
  | .subtyp_typ s₁ s₂ => .subtyp_typ (rFSub hG hΔ s₁) (rFSub hG hΔ s₂)
  | .subtyp_sngl_pq d₁ d₂ r => .subtyp_sngl_pq (rFTy hG hΔ d₁) (rFTy hG hΔ d₂) (rRepl r)
  | .subtyp_sngl_qp d₁ d₂ r => .subtyp_sngl_qp (rFTy hG hΔ d₁) (rFTy hG hΔ d₂) (rRepl r)
  | .subtyp_sel2 d => .subtyp_sel2 (rFTy hG hΔ d)
  | .subtyp_sel1 d => .subtyp_sel1 (rFTy hG hΔ d)
  | .subtyp_all (S₂ := S₂) s₁ s₂ => .subtyp_all (rFSub hG hΔ s₁) (rFSub (hG.cons S₂) hΔ.lift s₂)
  | .subtyp_mu (T := T) s₁ => by
      have h₁ := rNSub (hG.consSelf T) hΔ.lift s₁
      rw [← av_self, ← av_none] at h₁
      exact .subtyp_mu h₁
end

/-! ## The frozen candidate target of GDOT-78 -/

/-- A variable in the target. -/
def varS {s : Sig} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (hG : CtxRel G₀ G)
    {Δ : SealSourceW.SCl s} (y : BVar s .var) :
    OptW.STyw G Δ (.path (.var y)) (ofTy (G₀.lookup y)) :=
  if h : G₀.lookup y = .top then by
    rw [h]; exact .ty_sub (.ty_var rfl) .subtyp_top
  else .ty_var (hG.lookup y h)

mutual
def rSTy {s : Sig} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (hG : CtxRel G₀ G)
    {Δ₀ : SealSource.SCl s} {Δ : SealSourceW.SCl s} (hΔ : ClRel Δ₀ Δ)
    {t : PDot.Source.Tm s} {T : PDot.Source.Ty s} :
    EmptyC.STye G₀ Δ₀ t T → OptW.STyw G Δ (ofTm t) (ofTy T)
  | .ty_var (x := y) h => by subst h; exact varS hG y
  | .ty_all_intro (S := S) d => .ty_all_intro (rSTy (hG.cons S) hΔ.lift d)
  | .ty_all_elim d₁ d₂ => by
      rw [ofTy_substPath]; exact .ty_all_elim (rSTy hG hΔ d₁) (rSTy hG hΔ d₂)
  | .ty_new_intro (T := T) d => .ty_new_intro (rSDefs (hG.consSelf T) hΔ.lift d)
  | .ty_new_elim d => .ty_new_elim (rSTy hG hΔ d)
  | .ty_rcd_intro d => .ty_rcd_intro (rSTy hG hΔ d)
  | .ty_let (T := T) d₁ d₂ => by
      have h₂ := rSTy (hG.cons T) hΔ.lift d₂
      rw [ofTy_weaken] at h₂
      exact .ty_let (rSTy hG hΔ d₁) h₂
  | .ty_sngl d₁ d₂ => .ty_sngl (rSTy hG hΔ d₁) (rSTy hG hΔ d₂)
  | .ty_path_elim d₁ d₂ => .ty_path_elim (rSTy hG hΔ d₁) (rSTy hG hΔ d₂)
  | .ty_rec_intro d => by
      have h := rSTy hG hΔ d
      rw [ofTy_substPath] at h
      exact .ty_rec_intro h
  | .ty_rec_elim d => by
      rw [ofTy_substPath]; exact .ty_rec_elim (rSTy hG hΔ d)
  | .ty_and_intro d₁ d₂ => .ty_and_intro (rSTy hG hΔ d₁) (rSTy hG hΔ d₂)
  | .ty_sub d s₁ => .ty_sub (rSTy hG hΔ d) (rSSub hG hΔ s₁)
  | .ty_claim h => .ty_claim (hΔ _ _ _ _ h)
  | .ty_let_tree (T := T) M dds dtree du => by
      have h₃ := rSTy (hG.cons (.mu T)) (hΔ.tree M) du
      rw [ofTy_weaken] at h₃
      exact .ty_let_tree (ofSTree M) (rSDefs (hG.consSelf T) (hΔ.tree M) dds)
        (rTree hG hΔ dtree) h₃
  | .ty_new_pub (T := T) M dds dtree dp => by
      have h₃ := rSTy (hG.cons (.mu T)) (hΔ.tree M) dp
      rw [ofTy_weaken] at h₃
      exact .ty_new_pub (ofSTree M) (rSDefs (hG.consSelf T) (hΔ.tree M) dds)
        (rTree hG hΔ dtree) h₃
def rSDef {s : Sig} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (hG : CtxRel G₀ G)
    {Δ₀ : SealSource.SCl s} {Δ : SealSourceW.SCl s} (hΔ : ClRel Δ₀ Δ)
    {r : Path s} {d : PDot.Source.Def s} {D : PDot.Source.Dec s} :
    EmptyC.SDefe G₀ Δ₀ r d D → OptW.SDefw G Δ r (ofDef d) (ofDec D)
  | .ty_def_typ => .ty_def_typ
  | .ty_def_all d => .ty_def_all (rSTy hG hΔ d)
  | .ty_def_new ht d => by
      have h := rDefs hG d
      rw [ofDefs_substPath, ofTy_substPath] at h
      exact .ty_def_new (tight_of ht) h
  | .ty_def_path d => .ty_def_path (rSTy hG hΔ d)
  | .ty_def_new_fresh (T := T) ht d =>
      .ty_def_new_fresh (tight_of ht) (rSDefs (hG.consSelf T) hΔ.lift d)
  | .ty_def_open ht d => by
      have h := rFDefs hG hΔ d
      rw [ofDefs_substPath, ofTy_substPath] at h
      exact .ty_def_open (tight_of ht) h
def rSDefs {s : Sig} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (hG : CtxRel G₀ G)
    {Δ₀ : SealSource.SCl s} {Δ : SealSourceW.SCl s} (hΔ : ClRel Δ₀ Δ)
    {r : Path s} {ds : PDot.Source.Defs s} {T : PDot.Source.Ty s} :
    EmptyC.SDefse G₀ Δ₀ r ds T → OptW.SDefsw G Δ r (ofDefs ds) (ofTy T)
  | .ty_defs_nil => .ty_defs_nil
  | .ty_defs_one d => .ty_defs_one (rSDef hG hΔ d)
  | .ty_defs_cons d₁ d₂ h => .ty_defs_cons (rSDefs hG hΔ d₁) (rSDef hG hΔ d₂) (hasnt_of h)
def rSSub {s : Sig} {G₀ : PDot.Source.Ctx s} {G : PDotU.Ctx s} (hG : CtxRel G₀ G)
    {Δ₀ : SealSource.SCl s} {Δ : SealSourceW.SCl s} (hΔ : ClRel Δ₀ Δ)
    {S T : PDot.Source.Ty s} : EmptyC.SSube G₀ Δ₀ S T → OptW.SSubw G Δ (ofTy S) (ofTy T)
  | .subtyp_top => .subtyp_top
  | .subtyp_bot => .subtyp_bot
  | .subtyp_refl => .subtyp_refl
  | .subtyp_trans s₁ s₂ => .subtyp_trans (rSSub hG hΔ s₁) (rSSub hG hΔ s₂)
  | .subtyp_and11 => .subtyp_and11
  | .subtyp_and12 => .subtyp_and12
  | .subtyp_and2 s₁ s₂ => .subtyp_and2 (rSSub hG hΔ s₁) (rSSub hG hΔ s₂)
  | .subtyp_fld s₁ => .subtyp_fld (rSSub hG hΔ s₁)
  | .subtyp_typ s₁ s₂ => .subtyp_typ (rSSub hG hΔ s₁) (rSSub hG hΔ s₂)
  | .subtyp_sngl_pq d₁ d₂ r => .subtyp_sngl_pq (rSTy hG hΔ d₁) (rSTy hG hΔ d₂) (rRepl r)
  | .subtyp_sngl_qp d₁ d₂ r => .subtyp_sngl_qp (rSTy hG hΔ d₁) (rSTy hG hΔ d₂) (rRepl r)
  | .subtyp_sel2 d => .subtyp_sel2 (rSTy hG hΔ d)
  | .subtyp_sel1 d => .subtyp_sel1 (rSTy hG hΔ d)
  | .subtyp_all (S₂ := S₂) s₁ s₂ => .subtyp_all (rSSub hG hΔ s₁) (rSSub (hG.cons S₂) hΔ.lift s₂)
  | .subtyp_mu (T := T) s₁ => by
      have h₁ := rNSub (hG.consSelf T) hΔ.lift s₁
      rw [← av_self, ← av_none] at h₁
      exact .subtyp_mu h₁
end

end OptWP

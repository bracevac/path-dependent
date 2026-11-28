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

/-! *Ported for GDOT-80-R2* from `OptProof/NestedStore/Collect.lean` of the frozen GDOT-80 package (sha256 `b5baa5316f574f2e80ac9bb42ee926ca0efc6dbbf5671b18195485499b87781a`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `NestedStore.Collect` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/NestedStore/Collect.lean` (sha256 `f9593f5f6a676fa74db5f9ee5fe9cdbd79145ab8221c40a7a95e79de750068f7`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace NestedStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW

open SealPathsW

open SealStoreW

open LocSealsW


theorem selPath_depth (p : Path s) : ∀ fs : List Label, (selPath p fs).depth = p.depth + fs.length
  | [] => rfl
  | b :: fs => by
      show (selPath (p.sel b) fs).depth = p.depth + (fs.length + 1)
      rw [selPath_depth (p.sel b) fs]
      show p.depth + 1 + fs.length = _
      omega


theorem selPath_inj_aux : ∀ (fs gs : List Label) (p q : Path s), fs.length = gs.length →
    selPath p fs = selPath q gs → p = q ∧ fs = gs
  | [], [], _, _, _, h => ⟨h, rfl⟩
  | [], _ :: _, _, _, hl, _ => nomatch hl
  | _ :: _, [], _, _, hl, _ => nomatch hl
  | b :: fs, c :: gs, p, q, hl, h => by
      obtain ⟨hpq, hfg⟩ := selPath_inj_aux fs gs (p.sel b) (q.sel c) (Nat.succ.inj hl) h
      injection hpq with h₁ h₂
      exact ⟨h₁, by rw [h₂, hfg]⟩


/-- Different lists of fields from one path lead to different paths. -/
theorem selPath_inj {p : Path s} {fs gs : List Label} (h : selPath p fs = selPath p gs) :
    fs = gs := by
  have hd := congrArg Path.depth h
  rw [selPath_depth, selPath_depth] at hd
  exact (selPath_inj_aux fs gs p p (by omega) h).2


theorem selPath_subst (σ : PathSubst s₁ s₂) (p : Path s₁) :
    ∀ fs : List Label, (selPath p fs).subst σ = selPath (p.subst σ) fs
  | [] => rfl
  | b :: fs => selPath_subst σ (p.sel b) fs


/-- **Every entry of the table comes from a flattened seal.** -/
theorem flatTab_mem {L : List (List Label × ASeal (s,x))} {l : Path (s,x)} {A : Label}
    {m : MemSeal (s,x)} (h : flatTab L l A = some m) :
    ∃ f, f ∈ L ∧ selPath (.var .here) f.1 = l ∧ f.2.A = A ∧ f.2.mem = m := by
  obtain ⟨e, he, h₁, h₂, h₃⟩ := listTab_mem h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
  exact ⟨f, hf, h₁, h₂, h₃⟩


/-- Some entry is found at the key of every entry of a list. -/
theorem listTab_some_of_mem : ∀ {es : List (Entry t)} {e : Entry t}, e ∈ es →
    ∃ m, listTab es e.l e.A = some m
  | e' :: es, e, h => by
      by_cases hk : e'.l = e.l ∧ e'.A = e.A
      · refine ⟨e'.m, ?_⟩
        show (if e'.l = e.l ∧ e'.A = e.A then some e'.m else listTab es e.l e.A) = _
        rw [if_pos hk]
      · rcases List.mem_cons.mp h with rfl | h'
        · exact absurd ⟨rfl, rfl⟩ hk
        · obtain ⟨m, hm⟩ := listTab_some_of_mem h'
          refine ⟨m, ?_⟩
          show (if e'.l = e.l ∧ e'.A = e.A then some e'.m else listTab es e.l e.A) = _
          rw [if_neg hk]
          exact hm


/-- **Every flattened seal is found at its anchor and label, with its opened data**, when the
list is coherent on full keys. -/
theorem flatTab_of {L : List (List Label × ASeal (s,x))} (hc : KeyCoh L)
    {f : List Label × ASeal (s,x)} (hf : f ∈ L) :
    flatTab L (selPath (.var .here) f.1) f.2.A = some f.2.mem := by
  obtain ⟨m, hm⟩ := listTab_some_of_mem (List.mem_map_of_mem (f := entryOf) hf)
  have hm' : flatTab L (selPath (.var .here) f.1) f.2.A = some m := hm
  obtain ⟨g, hg, h₁, h₂, h₃⟩ := flatTab_mem hm'
  have e := hc g f hg hf (selPath_inj h₁) h₂
  rw [hm', ← h₃, e]


/-- The two coercions of a seal are backed. -/
def SealBacked (Ξ : SealTab t) (e : ASeal t) : Prop := e.c.Backed Ξ ∧ e.d.Backed Ξ


mutual
/-- **The flattened seals are backed by the table of the root.** -/
theorem MetaBacked.flat_backed {n : Nat} : ∀ {s : Sig} (M : Meta s) {Ξ : SealTab s}
    {ds : ADefs (s,x)}, MetaBacked Ξ M → MetaOk n ds M → n ≤ s.length →
      ∀ f, f ∈ M.flat → SealBacked (consTab Ξ (flatTab M.flat)) f.2
  | _, .node ss kids, Ξ, _, hb, h, hn, f, hf => by
      cases hb with
      | node hss hkb =>
          cases h with
          | node _ _ _ hcoh hks =>
              rcases List.mem_append.mp hf with hf' | hf'
              · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf'
                exact hss e he
              · refine MetasBacked.flat_backed kids (.var .here) hkb hks (Nat.lt_succ_of_le hn)
                  ?_ f hf'
                -- every flattened seal of the nested literals has its entry in the table of the
                -- root, at its anchor: agreement, by coherence
                intro g hg
                have hgL : g ∈ Meta.flat (.node ss kids) := List.mem_append.mpr (.inr hg)
                refine ⟨g.2.mem, ?_, rfl, rfl⟩
                rw [consTab_new Ξ _ (selPath_root (.var .here) g.1) g.2.A]
                exact flatTab_of hcoh hgL
/-- The same for the nested literals of a literal whose self is at `p`: each of their flattened
seals is backed by a table `Ξ` that has, at the anchor of every one of them, an entry with its
bounds. -/
theorem MetasBacked.flat_backed {n : Nat} : ∀ {t : Sig} (ks : Metas t) (p : Path t)
    {Ξ : SealTab t} {ds : ADefs t}, MetasBacked Ξ ks → MetasOk n ds ks → n < t.length →
      (∀ g, g ∈ Metas.flatWith p ks →
        ∃ m', Ξ (selPath p g.1) g.2.A = some m' ∧ m'.L = g.2.L ∧ m'.U = g.2.U) →
      ∀ f, f ∈ Metas.flatWith p ks → SealBacked Ξ f.2
  | _, .nil, _, _, _, _, _, _, _, _, hf => nomatch hf
  | _, .cons ks b M, p, Ξ, _, hb, h, hn, hloc, f, hf => by
      cases hb with
      | cons hkb hMb =>
          cases h with
          | cons hks _ hM =>
              rcases List.mem_append.mp hf with hf' | hf'
              · exact MetasBacked.flat_backed ks p hkb hks hn
                  (fun g hg => hloc g (List.mem_append.mpr (.inl hg))) f hf'
              · obtain ⟨f', hf'', rfl⟩ := List.mem_map.mp hf'
                obtain ⟨hc, hd⟩ := MetaBacked.flat_backed M hMb hM (Nat.le_of_lt hn) f' hf''
                -- the anchor-preserving contract of the instantiation `[self := p.b]`
                have hN : ∀ l A m, l.root = .here → flatTab M.flat l A = some m →
                    ∃ m', Ξ (l.subst (ESub.one (ofPath (p.sel b))).paths) A = some m' ∧
                      m'.L = m.L.subst (ESub.one (ofPath (p.sel b))).paths ∧
                      m'.U = m.U.subst (ESub.one (ofPath (p.sel b))).paths := by
                  intro l A m _ hm
                  obtain ⟨g, hg, rfl, rfl, rfl⟩ := flatTab_mem hm
                  have hgk : (b :: g.1, instSeal g.2 (p.sel b))
                      ∈ Metas.flatWith p (.cons ks b M) :=
                    List.mem_append.mpr (.inr (List.mem_map_of_mem
                      (f := fun f => (b :: f.1, instSeal f.2 (p.sel b))) hg))
                  obtain ⟨m', hm', eL, eU⟩ := hloc _ hgk
                  refine ⟨m', ?_, eL, eU⟩
                  rw [one_ofPath_paths, selPath_subst]
                  exact hm'
                exact ⟨backed_open_at Ξ (ofPath_backed Ξ _) hN hc,
                  backed_open_at Ξ (ofPath_backed Ξ _) hN hd⟩
end

end NestedStoreW

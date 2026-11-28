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

/-! *Ported for GDOT-80-R2* from `OptProof/NestedStore/Meta.lean` of the frozen GDOT-80 package (sha256 `ce2111e3d844a754592793996e864b6926b254c9e49163b21653c5bc44e6ffda`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `NestedStore.Meta` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/NestedStore/Meta.lean` (sha256 `3cdb85d8b041d4655311fed91377192a57c1743e03afd0015eb9e64b5660371b`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace NestedStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW

open CoPDotStoreW (ADefs.get?)

open SealPathsW

open SealStoreW

open LocSealsW


theorem selPath_root (p : Path s) : ∀ fs : List Label, (selPath p fs).root = p.root
  | [] => rfl
  | b :: fs => selPath_root (p.sel b) fs


/-- The flattened list of admissible metadata is coherent on full keys. -/
theorem MetaOk.keyCoh {n : Nat} {ds : ADefs (s,x)} {M : Meta s} (h : MetaOk n ds M) :
    KeyCoh M.flat := by
  cases h with
  | node _ _ _ hc _ => exact hc


theorem evBelow_ofPath (n : Nat) : ∀ p : Path s, evBelow n (ofPath p)
  | .var _ => trivial
  | .sel p _ => evBelow_ofPath n p


theorem instSeal_L (e : ASeal (t,x)) (q : Path t) : (instSeal e q).L = e.L.substPath q := by
  show e.L.subst (ESub.one (ofPath q)).paths = _
  rw [one_ofPath_paths]
  rfl


theorem instSeal_U (e : ASeal (t,x)) (q : Path t) : (instSeal e q).U = e.U.substPath q := by
  show e.U.subst (ESub.one (ofPath q)).paths = _
  rw [one_ofPath_paths]
  rfl


theorem instSeal_V (e : ASeal (t,x)) (q : Path t) : (instSeal e q).V = e.V.substPath q := by
  show e.V.subst (ESub.one (ofPath q)).paths = _
  rw [one_ofPath_paths]
  rfl


/-- The rank is kept when the bound is not above the level of the instantiated self. -/
theorem inst_below {n : Nat} (hn : n ≤ t.length) {c : Co (t,x)} (h : coBelow n c) (q : Path t) :
    coBelow n (c.inst q) :=
  below_open_at hn (evBelow_ofPath n q) h


/-- The restriction on evidence is kept when the instantiated self is above the level `n`: it is
not evidence, so nothing of the path is inserted. -/
theorem inst_onlyRoot {n : Nat} (hn : n < t.length) {c : Co (t,x)} (h : OnlyRoot n c)
    (q : Path t) : OnlyRoot n (c.inst q) := by
  intro z' hz'
  refine coAvoids_esubst_occ c (ESub.one (ofPath q)) z' ?_
  intro y
  cases y with
  | here => exact .inl (h .here (Nat.ne_of_gt hn))
  | there u =>
      by_cases hu : u = z'
      · subst hu
        exact .inl (h (.there u) hz')
      · exact .inr hu


/-- The self of a nested literal is not evidence in its seals. -/
theorem noSelf_of_onlyRoot {n : Nat} (hn : n < t.length) {c : Co (t,x)} (h : OnlyRoot n c) :
    NoSelf c :=
  h .here (Nat.ne_of_gt hn)


/-- The four facts about the two coercions of a flattened seal. -/
def FlatOk (n : Nat) (e : ASeal t) : Prop :=
  (coBelow n e.c ∧ coBelow n e.d) ∧ (OnlyRoot n e.c ∧ OnlyRoot n e.d)


mutual
/-- **The rank and the restriction on evidence survive the flattening**, at every depth. -/
theorem MetaOk.flat_ok {n : Nat} : ∀ {s : Sig} (M : Meta s) {ds : ADefs (s,x)},
    MetaOk n ds M → n ≤ s.length → ∀ f, f ∈ M.flat → FlatOk n f.2
  | _, .node ss kids, _, h, hn, f, hf => by
      cases h with
      | node _ hrk hev _ hks =>
          rcases List.mem_append.mp hf with hf | hf
          · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
            exact ⟨hrk e he, hev e he⟩
          · exact MetasOk.flat_ok kids (.var .here) hks (Nat.lt_succ_of_le hn) f hf
theorem MetasOk.flat_ok {n : Nat} : ∀ {t : Sig} (ks : Metas t) (p : Path t) {ds : ADefs t},
    MetasOk n ds ks → n < t.length → ∀ f, f ∈ Metas.flatWith p ks → FlatOk n f.2
  | _, .nil, _, _, _, _, _, hf => nomatch hf
  | _, .cons ks b M, p, _, h, hn, f, hf => by
      cases h with
      | cons hks _ hM =>
          rcases List.mem_append.mp hf with hf | hf
          · exact MetasOk.flat_ok ks p hks hn f hf
          · obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
            obtain ⟨⟨hc, hd⟩, hec, hed⟩ := MetaOk.flat_ok M hM (Nat.le_of_lt hn) f' hf'
            exact ⟨⟨inst_below (Nat.le_of_lt hn) hc _, inst_below (Nat.le_of_lt hn) hd _⟩,
              inst_onlyRoot hn hec _, inst_onlyRoot hn hed _⟩
end

/-- The two typings of a seal against the definition it records. -/
def SealTyped (J : PRel t) (Γ : Ctx t) (e : ASeal t) : Prop :=
  CTy J Γ e.c e.L e.V ∧ CTy J Γ e.d e.V e.U


mutual
/-- **Every flattened seal is typed under the root self.**  The self of a nested literal is
instantiated at its path by the accepted instantiation lemma, which asks nothing of the path. -/
theorem MetaTy.flat_typed {n : Nat} : ∀ {s : Sig} (M : Meta s) {J : PRel s} {Γ : Ctx s}
    {T : Ty (s,x)} {ds : ADefs (s,x)}, MetaTy J Γ T ds M → MetaOk n ds M → n ≤ s.length →
      ∀ f, f ∈ M.flat → SealTyped J.lift (Γ.consSelf T) f.2
  | _, .node ss kids, _, _, _, _, ht, h, hn, f, hf => by
      cases ht with
      | node hss hkt =>
          cases h with
          | node _ _ _ _ hks =>
              rcases List.mem_append.mp hf with hf | hf
              · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
                exact hss e he
              · exact MetasTy.flat_typed kids (.var .here) hkt hks (Nat.lt_succ_of_le hn)
                  (fun q => .refl q) f hf
theorem MetasTy.flat_typed {n : Nat} : ∀ {t : Sig} (ks : Metas t) (p : Path t) {J : PRel t}
    {Γ : Ctx t} {ds : ADefs t}, MetasTy J Γ ds ks → MetasOk n ds ks → n < t.length →
      (∀ q, J q q) → ∀ f, f ∈ Metas.flatWith p ks → SealTyped J Γ f.2
  | _, .nil, _, _, _, _, _, _, _, _, _, hf => nomatch hf
  | _, .cons ks b M, p, _, _, _, ht, h, hn, hJ, f, hf => by
      cases ht with
      | cons hkt hg hMt =>
          cases h with
          | cons hks hg' hM =>
              rcases List.mem_append.mp hf with hf | hf
              · exact MetasTy.flat_typed ks p hkt hks hn hJ f hf
              · obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
                rw [hg] at hg'
                cases hg'
                obtain ⟨hc, hd⟩ := MetaTy.flat_typed M hMt hM (Nat.le_of_lt hn) f' hf'
                obtain ⟨_, hec, hed⟩ := MetaOk.flat_ok M hM (Nat.le_of_lt hn) f' hf'
                have h₁ := CoPDotStoreW.CTy.inst hJ (noSelf_of_onlyRoot hn hec) hc (p.sel b)
                have h₂ := CoPDotStoreW.CTy.inst hJ (noSelf_of_onlyRoot hn hed) hd (p.sel b)
                refine ⟨?_, ?_⟩
                · show CTy _ _ (f'.2.c.inst (p.sel b)) (instSeal f'.2 (p.sel b)).L
                    (instSeal f'.2 (p.sel b)).V
                  rw [instSeal_L, instSeal_V]
                  exact h₁
                · show CTy _ _ (f'.2.d.inst (p.sel b)) (instSeal f'.2 (p.sel b)).V
                    (instSeal f'.2 (p.sel b)).U
                  rw [instSeal_V, instSeal_U]
                  exact h₂
end

end NestedStoreW

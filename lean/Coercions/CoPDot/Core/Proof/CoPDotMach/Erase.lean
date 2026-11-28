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
import Coercions.CoPDot.Core.Proof.NestedStore.Collect
import Coercions.CoPDot.Core.Proof.NestedStore.Subst
import Coercions.CoPDot.Core.Proof.SealStore.Static
import Coercions.CoPDot.Core.Proof.CoPDotStore.Open
import Coercions.CoPDot.Core.Proof.CoPDotStore.SourceLookup
import Coercions.CoPDot.Core.Proof.NestedStore.Store
import Coercions.CoPDot.Core.Proof.CoPDotMach.Raw
import Coercions.CoPDot.Core.Proof.CoPDotMach.Runtime
import Coercions.CoPDot.Core.Proof.CoPDotMach.Machine

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotMach/Erase.lean` of the frozen GDOT-80 package (sha256 `353332985946f8bda177205d288a52d1b44ff5d36208e577b9e9625fc1207585`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotMach.Erase` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe5/CoPDotMach/Erase.lean` (sha256 `2de4d693cf9d7e095f28fb8a79cedab03e921ce1902ddd0df141968b3dcb1538`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotMachW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Store Lookups Conf Red)

open CoPDotAnnW

open CoPDotEvalW

open CoPDotStoreW (AStore StoreTy LitAt LamAt)

open SealStoreW

open NestedStoreW


theorem eraseK_weakenK : ∀ (K : List (Frame s)),
    eraseK (weakenK K) = (eraseK K).map (·.rename (Rename.succ (k := .var)).lift)
  | [] => rfl
  | .lett u :: K => by
      simp only [weakenK, List.map, Frame.rename, eraseK, ATm.erase_rename]
      exact congrArg _ (eraseK_weakenK K)
  | .co c :: K => by
      simp only [weakenK, List.map, Frame.rename, eraseK]
      exact eraseK_weakenK K


theorem map_rename_id : ∀ (L : List (Tm (s,x))),
    L.map (·.rename (Rename.id (s := s)).lift) = L
  | [] => rfl
  | u :: L => by
      show u.rename (Rename.id (s := s)).lift :: L.map (·.rename (Rename.id (s := s)).lift)
        = u :: L
      rw [map_rename_id L, Rename.lift_id, PDotU.Tm.rename_id]


/-- Reduction under frames: one `red_let_tgt` per frame. -/
theorem plug_red {s s' : Sig} {γ : Store s} {γ' : Store s'} {ρ : Rename s s'} :
    ∀ (L : List (Tm (s,x))) {t : Tm s} {t' : Tm s'}, Red ⟨s, γ, t⟩ ⟨s', γ', t'⟩ ρ →
      Red ⟨s, γ, plug L t⟩ ⟨s', γ', plug (L.map (·.rename ρ.lift)) t'⟩ ρ
  | [], _, _, h => h
  | u :: L, _, _, h => plug_red L (.red_let_tgt (t := u) h)


/-- A source step between two configurations, with the terms replaced by equal ones. -/
theorem red_tm {s s' : Sig} {γ : Store s} {γ' : Store s'} {ρ : Rename s s'} {t t₁ : Tm s}
    {t' t₁' : Tm s'} (h : Red ⟨s, γ, t⟩ ⟨s', γ', t'⟩ ρ) (e : t₁ = t) (e' : t₁' = t') :
    Red ⟨s, γ, t₁⟩ ⟨s', γ', t₁'⟩ ρ := by
  subst e
  subst e'
  exact h


/-- The erasure of an instantiated body. -/
theorem erase_one (t : ATm (s,x)) (Q : PEv s) :
    (t.esubst (ESub.one Q)).erase = t.erase.substPath Q.path := by
  rw [ATm.erase_esubst, ESub.one_paths]
  rfl


/-- The erasure of a narrowed body. -/
theorem erase_narrow (u : ATm (s,x)) (c : Co s) :
    (u.esubst (CoPDotStoreW.ESub.narrow c)).erase = u.erase := by
  rw [ATm.erase_esubst, CoPDotStoreW.ESub.narrow_paths, PDotU.Tm.subst_ofRename,
    PDotU.Tm.rename_id]


/-- An administrative step keeps the erasure. -/
theorem AStep.erase {s : Sig} {c c' : Cfg s} (h : AStep c c') : c'.erase = c.erase := by
  cases h <;> simp only [Cfg.erase, Run.erase, eraseK, plug, ATm.erase]


/-- Allocation of an unsealed value erases to `red_let_val`.  No hypothesis. -/
theorem RStep.erase_letVal {s : Sig} {σ : NStore s} {K : List (Frame s)} {u : ATm (s,x)}
    {v : AVal s} {c : Co s} :
    Red (Cfg.erase ⟨σ, .lett u :: K, .tm (.val v c)⟩)
      (Cfg.erase ⟨σ.cons v Meta.empty, weakenK K, .tm (u.esubst (CoPDotStoreW.ESub.narrow c))⟩)
      Rename.succ := by
  have h := plug_red (γ := σ.plain.erase) (eraseK K)
    (Red.red_let_val (γ := σ.plain.erase) (v := v.erase) (t := u.erase))
  refine red_tm h ?_ ?_
  · simp only [Run.erase, eraseK, plug, ATm.erase]
  · simp only [Run.erase, eraseK_weakenK, erase_narrow]


/-- **Allocation of a sealed literal at a frame erases to `red_let_val`.**  The seals are not in
the source: the literal erases to the literal without them, and the store to the source store
extended by it.  (GDOT-20: the body with its variable replaced by the certificate erases to the
body, because the certificate is evidence for the variable: its path is the variable.) -/
theorem RStep.erase_letValS {s : Sig} {σ : NStore s} {K : List (Frame s)} {u : ATm (s,x)}
    {T : Ty (s,x)} {ds : ADefs (s,x)} {M : Meta s} {Q : PEv (s,x)} (hq : Q.path = .var .here) :
    Red (Cfg.erase ⟨σ, .lett u :: K, .tm (.valS T ds M Q)⟩)
      (Cfg.erase ⟨σ.cons (.new T ds) M, weakenK K,
        .tm (u.esubst (CoPDotStoreW.ESub.repl Q))⟩)
      Rename.succ := by
  have h := plug_red (γ := σ.plain.erase) (eraseK K)
    (Red.red_let_val (γ := σ.plain.erase) (v := (AVal.new T ds).erase) (t := u.erase))
  refine red_tm h ?_ ?_
  · simp only [Run.erase, eraseK, plug, ATm.erase, AVal.erase]
  · simp only [Run.erase, eraseK_weakenK, erase_repl u hq]


/-- **The direct `let` of a sealed literal erases to `red_let_val`**, in one step. -/
theorem RStep.erase_letS {s : Sig} {σ : NStore s} {K : List (Frame s)} {u : ATm (s,x)}
    {T : Ty (s,x)} {ds : ADefs (s,x)} {M : Meta s} {Q : PEv (s,x)} (hq : Q.path = .var .here) :
    Red (Cfg.erase ⟨σ, K, .tm (.lett (.valS T ds M Q) u)⟩)
      (Cfg.erase ⟨σ.cons (.new T ds) M, weakenK K,
        .tm (u.esubst (CoPDotStoreW.ESub.repl Q))⟩)
      Rename.succ := by
  have h := plug_red (γ := σ.plain.erase) (eraseK K)
    (Red.red_let_val (γ := σ.plain.erase) (v := (AVal.new T ds).erase) (t := u.erase))
  refine red_tm h ?_ ?_
  · simp only [Run.erase, ATm.erase, AVal.erase]
  · simp only [Run.erase, eraseK_weakenK, erase_repl u hq]


/-- A real step of a configuration that satisfies the invariant erases to one source step, with
the same renaming of the store. -/
theorem RStep.erase {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {ρ : Rename s s'} {A : Ty s}
    (h : Ok c A) (hs : RStep c c' ρ) : Red c.erase c'.erase ρ := by
  cases hs with
  | letVal => exact RStep.erase_letVal
  | letValS =>
      -- GDOT-20: the subject of the certificate is the variable, from the typing of the term
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | tm ht => exact RStep.erase_letValS (valS_inv ht).2.2.2
  | letS =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | tm ht =>
              cases ht with
              | lett ht₁ _ => exact RStep.erase_letS (valS_inv ht₁).2.2.2
  | @letPath σ K u p P =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | tm ht =>
              cases ht with
              | path hP hp =>
                  have h := plug_red (γ := σ.plain.erase) (eraseK K)
                    (Red.red_let_path (γ := σ.plain.erase) (p := p) (t := u.erase))
                  rw [map_rename_id] at h
                  refine red_tm h ?_ ?_
                  · simp only [Run.erase, eraseK, plug, ATm.erase]
                  · simp only [Run.erase, erase_one, hp]
  | @app σ K p p' q l Q S t hlk hlam =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | app he hp hQ hq =>
              have hl : Lookups σ.plain.erase (.defp p) (.defv (.lam S t.erase)) :=
                hlk.trans (.single (hlam.src hσ.plain))
              have h := plug_red (γ := σ.plain.erase) (eraseK K) (Red.red_app (p := q) hl)
              rw [map_rename_id] at h
              refine red_tm h ?_ ?_
              · simp only [Run.erase]
              · simp only [Run.erase, erase_one, hq]
  | @appFld σ K p p' q l Q S t c hlk hlam =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | appR he hp hQ hq =>
              have hl : Lookups σ.plain.erase (.defp p) (.defv (.lam S t.erase)) :=
                hlk.trans (.single (hlam.src hσ.plain))
              have h := plug_red (γ := σ.plain.erase) (eraseK K) (Red.red_app (p := q) hl)
              rw [map_rename_id] at h
              refine red_tm h ?_ ?_
              · simp only [Run.erase]
              · simp only [Run.erase, erase_one, hq]


end CoPDotMachW

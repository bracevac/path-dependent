import OpenedPilot.Counter

/-!
# Re-skeletoning at a sealed literal: what is kept and what is left (GDOT-35, new)

Backing of a sealed literal term `valS T ds M Q` has four parts: its definitions are backed by
the collected table of its tree; the metadata satisfy the context-free conditions `MetaOk`;
the metadata are backed; the certificate is backed.  `MetaOk` has five clauses: the agreement of
each seal with a definition of the literal, the rank of the two coercions, the restriction of
their evidence to the root self, coherence on full keys, and the conditions of the nested
metadata at the literals that the definitions give.

* `MetaAgree`: the two clauses of `MetaOk` that mention the definitions: the agreement of the
  seals of the root, and the conditions of the nested metadata.
* `metaOk_iff_agree`: **the other three clauses do not mention the definitions**: for metadata
  that satisfy `MetaOk` with some definitions, `MetaOk` with other definitions is `MetaAgree`
  with them.
* `valS_reskel_backed_iff`: **at a sealed literal over a literal skeleton.**  For a backed
  sealed literal and any renaming of tables, the re-skeleton is backed exactly when its
  re-skeletoned definitions are backed by the collected table of the copied metadata and the
  copied metadata agree with them.  Kept, by the accepted lemmas: the anchors of the collected
  table under the binder (`flatTab_rename`, `SealRen.cons`), the rank conditions, the
  restriction on evidence and coherence (`MetaOk.rename_outer`), the backing of the metadata
  (`MetaBacked.rename`) and of the certificate (`backed_rename_ev`).
* `valS_reskel_backed_noS_iff`: when the definitions of the sealed literal have no sealed
  literal term, the re-skeleton is backed exactly when the copied metadata agree with the
  re-skeletoned definitions.
* `ctr_sealed_iff`, `ctr_exact`: **the counterexample, by this statement.**  The stored sealed
  literal of `OpenedPilot/Counter.lean` is backed exactly when its copied metadata agree with
  its definitions; the nested clause holds; the definition of the sealed member is `A = w.C`;
  the seal records `z.g.C`; the two differ.

These are statements about the accepted reconstruction.  No reconstruction is defined here.
-/

namespace OpenedPilot

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open CoPDotAnn
open CoPDotEval (SealTab MemSeal SealRen backed_rename_ev)
open CoPDotStore (ADefs.get?)
open SealPaths (consTab)
open SealStore
open NestedStore (Meta Metas MetaOk MetasOk MetaBacked flatTab flatTab_rename)
open RuleAudit (lA)

/-- **The clauses of `MetaOk` that mention the definitions**: each seal of the root is at a
definition of the literal, and the nested metadata satisfy their conditions at the literals
that the definitions give. -/
def MetaAgree (n : Nat) {s : Sig} (ds : ADefs (s,x)) : Meta s → Prop
  | .node ss kids =>
      (∀ e, e ∈ ss → ADefs.get? ds e.A = some (.typ e.A e.V)) ∧ MetasOk n ds kids

/-- **The other clauses do not mention the definitions.** -/
theorem metaOk_iff_agree {n : Nat} {s : Sig} {ds₀ ds : ADefs (s,x)} {M : Meta s}
    (h : MetaOk n ds₀ M) : MetaOk n ds M ↔ MetaAgree n ds M := by
  cases h with
  | node _ h2 h3 h4 _ =>
      constructor
      · intro h'
        cases h' with
        | node a _ _ _ k => exact ⟨a, k⟩
      · intro h'
        exact .node h'.1 h2 h3 h4 h'.2

/-- **Re-skeletoning at a sealed literal.**  The re-skeleton of a backed sealed literal over a
literal skeleton is backed exactly when its re-skeletoned definitions are backed and the copied
metadata agree with them. -/
theorem valS_reskel_backed_iff {s₁ s₂ : Sig} {Ξ₂ : SealTab s₂} {Ξ₁ : SealTab s₁}
    {T : Ty (s₂,x)} {ds : ADefs (s₂,x)} {M : Meta s₂} {Q : PEv (s₂,x)} (ρ : Rename s₂ s₁)
    (T₀ : Ty (s₁,x)) (ds₀ : Defs (s₁,x)) (hρ : SealRen ρ Ξ₂ Ξ₁)
    (h : (ATm.valS T ds M Q).Backed Ξ₂) :
    ((ATm.valS T ds M Q).reskel ρ (.val (.new T₀ ds₀))).Backed Ξ₁ ↔
      (ds.reskel ρ.lift ds₀).Backed (consTab Ξ₁ (flatTab (Meta.rename ρ M).flat)) ∧
        MetaAgree s₁.length (ds.reskel ρ.lift ds₀) (Meta.rename ρ M) := by
  have hok : MetaOk s₁.length (ds.rename ρ.lift) (Meta.rename ρ M) := h.2.1.rename_outer ρ
  have hmb : MetaBacked Ξ₁ (Meta.rename ρ M) :=
    MetaBacked.rename hρ h.2.1 (Nat.le_refl _) h.2.2.1
  have hq : (Q.rename ρ.lift).Backed (consTab Ξ₁ (flatTab (Meta.rename ρ M).flat)) :=
    backed_rename_ev Q (SealRen.cons hρ (flatTab_rename ρ h.2.1 (Nat.le_refl _))) h.2.2.2
  show (ATm.valS T₀ (ds.reskel ρ.lift ds₀) (Meta.rename ρ M) (Q.rename ρ.lift)).Backed Ξ₁ ↔ _
  constructor
  · intro hb
    exact ⟨hb.1, (metaOk_iff_agree hok).mp hb.2.1⟩
  · intro hb
    exact ⟨hb.1, (metaOk_iff_agree hok).mpr hb.2, hmb, hq⟩

/-- **With no sealed literal term inside its definitions**, the re-skeleton of a backed sealed
literal is backed exactly when the copied metadata agree with the re-skeletoned definitions. -/
theorem valS_reskel_backed_noS_iff {s₁ s₂ : Sig} {Ξ₂ : SealTab s₂} {Ξ₁ : SealTab s₁}
    {T : Ty (s₂,x)} {ds : ADefs (s₂,x)} {M : Meta s₂} {Q : PEv (s₂,x)} (ρ : Rename s₂ s₁)
    (T₀ : Ty (s₁,x)) (ds₀ : Defs (s₁,x)) (hρ : SealRen ρ Ξ₂ Ξ₁) (hn : defsNoS ds)
    (h : (ATm.valS T ds M Q).Backed Ξ₂) :
    ((ATm.valS T ds M Q).reskel ρ (.val (.new T₀ ds₀))).Backed Ξ₁ ↔
      MetaAgree s₁.length (ds.reskel ρ.lift ds₀) (Meta.rename ρ M) := by
  rw [valS_reskel_backed_iff ρ T₀ ds₀ hρ h]
  exact ⟨fun hb => hb.2, fun hb =>
    ⟨defs_reskel_backed ds ρ.lift ds₀
      (SealRen.cons hρ (flatTab_rename ρ h.2.1 (Nat.le_refl _))) hn h.1, hb⟩⟩

/-! ## The counterexample, by this statement -/

variable {t : Sig}

/-- **The stored sealed literal of the counterexample is backed exactly when its copied metadata
agree with its definitions.** -/
theorem ctr_sealed_iff (Ξ : SealTab (((t,x),x),x)) :
    (ATm.valSc (.rcd (.typ lA (Vs (t := t)) Vs)) (.cons .nil (.typ lA Vs)) MctrR .id).Backed Ξ ↔
      MetaAgree (((t,x),x),x).length (ADefs.cons .nil (.typ lA (Vs (t := t)))) MctrR :=
  have hn : defsNoS (dsOA (t := t)) := ⟨trivial, trivial⟩
  have hd : (dsOA (t := t)).Backed
      (consTab (SealTab.empty (s := ((t,x),x))) (flatTab (Mctr (t := t)).flat)) :=
    ⟨trivial, trivial⟩
  valS_reskel_backed_noS_iff (Ξ₂ := SealTab.empty) (T := .rcd (.typ lA Vo Vo))
    (ds := dsOA (t := t)) (M := Mctr) (Q := .cast (.var .here) Co.id.weaken)
    (Rename.succ (k := .var)).lift (.rcd (.typ lA Vs Vs)) (.cons .nil (.typ lA Vs))
    (fun _ _ _ hm => nomatch hm) hn
    (backed_valSc (c := .id) hd Mctr_ok (Mctr_backed _) trivial)

/-- **The exact failing clause.**  The nested clause holds; the definition of the sealed member
in the stored literal is `A = w.C`; the copied seal records `z.g.C`; so the agreement fails. -/
theorem ctr_exact :
    MetasOk (((t,x),x),x).length (ADefs.cons .nil (.typ lA (Vs (t := t)))) .nil ∧
      ADefs.get? (ADefs.cons .nil (.typ lA (Vs (t := t)))) lA = some (.typ lA Vs) ∧
      Vs (t := t) ≠ VoR ∧
      ¬ MetaAgree (((t,x),x),x).length (ADefs.cons .nil (.typ lA (Vs (t := t)))) MctrR := by
  refine ⟨.nil, rfl, (fun h => nomatch h), ?_⟩
  intro h
  have e := h.1 _ (List.mem_singleton.mpr rfl)
  cases e

end OpenedPilot

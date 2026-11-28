import CoPDotAnn.Reskel
import SealStore.Static

/-!
# Annotations without seals (GDOT-8, new)

`Plain` holds of evidence, coercions and annotated terms, values and definitions that contain

* no sealed claim `sld`,
* no suspended injection `dnS`, and
* no sealed literal `valS`,

anywhere: in stored field coercions, in the bodies of methods and of nested literals, under every
binder.  It is a syntactic predicate; it mentions no seal table.

* `plain_ev_rename` … `plain_defs_rename`: renaming keeps it.
* `plain_tm_reskel` … `plain_defs_reskel`: **re-skeletoning keeps it**, for every skeleton and
  every embedding, with no hypothesis relating the annotation to the skeleton.  The reconstruction
  copies evidence and takes the rest from the source skeleton, which has neither claims nor seals.
* `plain_ev_backed` … `plain_defs_backed`: **a plain annotation is backed by every seal table.**
  It reads no entry.

The converse fails by design: backing does not imply `Plain`, and typing implies neither.
-/

namespace SealSource

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open CoPDotAnn
open CoPDotEval (SealTab)

mutual
/-- Path evidence without sealed claims and suspended injections. -/
def evPlain : PEv s → Prop
  | .var _ => True
  | .sel P _ => evPlain P
  | .fldI _ _ Q => evPlain Q
  | .sngl P Q => evPlain P ∧ evPlain Q
  | .selS P _ Q => evPlain P ∧ evPlain Q
  | .fold _ P => evPlain P
  | .unfold P => evPlain P
  | .both P Q => evPlain P ∧ evPlain Q
  | .cast P c => evPlain P ∧ coPlain c
  | .sld _ _ _ _ => False
/-- Coercions without sealed claims and suspended injections. -/
def coPlain : Co s → Prop
  | .id => True
  | .top => True
  | .bot => True
  | .seq c d => coPlain c ∧ coPlain d
  | .p1 => True
  | .p2 => True
  | .pair c d => coPlain c ∧ coPlain d
  | .fld _ c => coPlain c
  | .typ _ c d => coPlain c ∧ coPlain d
  | .all c d => coPlain c ∧ coPlain d
  | .dn R _ => evPlain R
  | .up R _ => evPlain R
  | .rp P Q _ => evPlain P ∧ evPlain Q
  | .rq P Q _ => evPlain P ∧ evPlain Q
  | .mu c => coPlain c
  | .dnS _ _ _ => False
end

mutual
/-- Terms without sealed literals, whose evidence is plain. -/
def tmPlain : ATm s → Prop
  | .path _ P => evPlain P
  | .val v c => valPlain v ∧ coPlain c
  | .app _ P _ Q => evPlain P ∧ evPlain Q
  | .lett t u => tmPlain t ∧ tmPlain u
  | .cast t c => tmPlain t ∧ coPlain c
  | .valS _ _ _ _ => False
def valPlain : AVal s → Prop
  | .new _ ds => defsPlain ds
  | .lam _ t => tmPlain t
def defPlain : ADef s → Prop
  | .typ _ _ => True
  | .path _ _ Q => evPlain Q
  | .lam _ _ t c => tmPlain t ∧ coPlain c
  | .new _ _ ds P => defsPlain ds ∧ evPlain P
def defsPlain : ADefs s → Prop
  | .nil => True
  | .cons ds d => defsPlain ds ∧ defPlain d
end

/-! ## Renaming -/

mutual
theorem plain_ev_rename : ∀ {s₁ s₂ : Sig} (P : PEv s₁) (ρ : Rename s₁ s₂),
    evPlain P → evPlain (P.rename ρ)
  | _, _, .var _, _, _ => trivial
  | _, _, .sel P _, ρ, h => plain_ev_rename P ρ h
  | _, _, .fldI _ _ Q, ρ, h => plain_ev_rename Q ρ h
  | _, _, .sngl P Q, ρ, h => ⟨plain_ev_rename P ρ h.1, plain_ev_rename Q ρ h.2⟩
  | _, _, .selS P _ Q, ρ, h => ⟨plain_ev_rename P ρ h.1, plain_ev_rename Q ρ h.2⟩
  | _, _, .fold _ P, ρ, h => plain_ev_rename P ρ h
  | _, _, .unfold P, ρ, h => plain_ev_rename P ρ h
  | _, _, .both P Q, ρ, h => ⟨plain_ev_rename P ρ h.1, plain_ev_rename Q ρ h.2⟩
  | _, _, .cast P c, ρ, h => ⟨plain_ev_rename P ρ h.1, plain_co_rename c ρ h.2⟩
  | _, _, .sld _ _ _ _, _, h => h.elim
theorem plain_co_rename : ∀ {s₁ s₂ : Sig} (c : Co s₁) (ρ : Rename s₁ s₂),
    coPlain c → coPlain (c.rename ρ)
  | _, _, .id, _, _ => trivial
  | _, _, .top, _, _ => trivial
  | _, _, .bot, _, _ => trivial
  | _, _, .seq c d, ρ, h => ⟨plain_co_rename c ρ h.1, plain_co_rename d ρ h.2⟩
  | _, _, .p1, _, _ => trivial
  | _, _, .p2, _, _ => trivial
  | _, _, .pair c d, ρ, h => ⟨plain_co_rename c ρ h.1, plain_co_rename d ρ h.2⟩
  | _, _, .fld _ c, ρ, h => plain_co_rename c ρ h
  | _, _, .typ _ c d, ρ, h => ⟨plain_co_rename c ρ h.1, plain_co_rename d ρ h.2⟩
  | _, _, .all c d, ρ, h => ⟨plain_co_rename c ρ h.1, plain_co_rename d ρ.lift h.2⟩
  | _, _, .dn R _, ρ, h => plain_ev_rename R ρ h
  | _, _, .up R _, ρ, h => plain_ev_rename R ρ h
  | _, _, .rp P Q _, ρ, h => ⟨plain_ev_rename P ρ h.1, plain_ev_rename Q ρ h.2⟩
  | _, _, .rq P Q _, ρ, h => ⟨plain_ev_rename P ρ h.1, plain_ev_rename Q ρ h.2⟩
  | _, _, .mu c, ρ, h => plain_co_rename c ρ.lift h
  | _, _, .dnS _ _ _, _, h => h.elim
end

mutual
theorem plain_tm_rename : ∀ {s₁ s₂ : Sig} (t : ATm s₁) (ρ : Rename s₁ s₂),
    tmPlain t → tmPlain (t.rename ρ)
  | _, _, .path _ P, ρ, h => plain_ev_rename P ρ h
  | _, _, .val v c, ρ, h => ⟨plain_val_rename v ρ h.1, plain_co_rename c ρ h.2⟩
  | _, _, .app _ P _ Q, ρ, h => ⟨plain_ev_rename P ρ h.1, plain_ev_rename Q ρ h.2⟩
  | _, _, .lett t u, ρ, h => ⟨plain_tm_rename t ρ h.1, plain_tm_rename u ρ.lift h.2⟩
  | _, _, .cast t c, ρ, h => ⟨plain_tm_rename t ρ h.1, plain_co_rename c ρ h.2⟩
  | _, _, .valS _ _ _ _, _, h => h.elim
theorem plain_val_rename : ∀ {s₁ s₂ : Sig} (v : AVal s₁) (ρ : Rename s₁ s₂),
    valPlain v → valPlain (v.rename ρ)
  | _, _, .new _ ds, ρ, h => plain_defs_rename ds ρ.lift h
  | _, _, .lam _ t, ρ, h => plain_tm_rename t ρ.lift h
theorem plain_def_rename : ∀ {s₁ s₂ : Sig} (d : ADef s₁) (ρ : Rename s₁ s₂),
    defPlain d → defPlain (d.rename ρ)
  | _, _, .typ _ _, _, _ => trivial
  | _, _, .path _ _ Q, ρ, h => plain_ev_rename Q ρ h
  | _, _, .lam _ _ t c, ρ, h => ⟨plain_tm_rename t ρ.lift h.1, plain_co_rename c ρ h.2⟩
  | _, _, .new _ _ ds P, ρ, h => ⟨plain_defs_rename ds ρ.lift h.1, plain_ev_rename P ρ h.2⟩
theorem plain_defs_rename : ∀ {s₁ s₂ : Sig} (ds : ADefs s₁) (ρ : Rename s₁ s₂),
    defsPlain ds → defsPlain (ds.rename ρ)
  | _, _, .nil, _, _ => trivial
  | _, _, .cons ds d, ρ, h => ⟨plain_defs_rename ds ρ h.1, plain_def_rename d ρ h.2⟩
end

/-! ## Re-skeletoning -/

mutual
/-- **Re-skeletoning keeps `Plain`**, over every skeleton. -/
theorem plain_tm_reskel : ∀ {s₁ s₂ : Sig} (t : ATm s₂) (ρ : Rename s₂ s₁) (k : Tm s₁),
    tmPlain t → tmPlain (t.reskel ρ k)
  | _, _, .path _ P, ρ, k, h => by
      cases k <;> exact plain_ev_rename P ρ h
  | _, _, .val v c, ρ, k, h => by
      cases k with
      | val v₀ => exact ⟨plain_val_reskel v ρ v₀ h.1, plain_co_rename c ρ h.2⟩
      | path _ => exact ⟨plain_val_rename v ρ h.1, plain_co_rename c ρ h.2⟩
      | app _ _ => exact ⟨plain_val_rename v ρ h.1, plain_co_rename c ρ h.2⟩
      | lett _ _ => exact ⟨plain_val_rename v ρ h.1, plain_co_rename c ρ h.2⟩
  | _, _, .app _ P _ Q, ρ, k, h => by
      cases k <;> exact ⟨plain_ev_rename P ρ h.1, plain_ev_rename Q ρ h.2⟩
  | _, _, .lett t u, ρ, k, h => by
      cases k with
      | lett t₀ u₀ => exact ⟨plain_tm_reskel t ρ t₀ h.1, plain_tm_reskel u ρ.lift u₀ h.2⟩
      | path _ => exact ⟨plain_tm_rename t ρ h.1, plain_tm_rename u ρ.lift h.2⟩
      | val _ => exact ⟨plain_tm_rename t ρ h.1, plain_tm_rename u ρ.lift h.2⟩
      | app _ _ => exact ⟨plain_tm_rename t ρ h.1, plain_tm_rename u ρ.lift h.2⟩
  | _, _, .cast t c, ρ, k, h => ⟨plain_tm_reskel t ρ k h.1, plain_co_rename c ρ h.2⟩
  | _, _, .valS _ _ _ _, _, _, h => h.elim
theorem plain_val_reskel : ∀ {s₁ s₂ : Sig} (v : AVal s₂) (ρ : Rename s₂ s₁) (k : Val s₁),
    valPlain v → valPlain (v.reskel ρ k)
  | _, _, .new _ ds, ρ, k, h => by
      cases k with
      | new T₀ ds₀ => exact plain_defs_reskel ds ρ.lift ds₀ h
      | lam _ _ => exact plain_defs_rename ds ρ.lift h
  | _, _, .lam _ t, ρ, k, h => by
      cases k with
      | lam S₀ t₀ => exact plain_tm_reskel t ρ.lift t₀ h
      | new _ _ => exact plain_tm_rename t ρ.lift h
theorem plain_def_reskel : ∀ {s₁ s₂ : Sig} (d : ADef s₂) (ρ : Rename s₂ s₁) (k : Def s₁),
    defPlain d → defPlain (d.reskel ρ k)
  | _, _, .typ _ _, _, k, _ => by
      cases k with
      | typ _ _ => exact trivial
      | trm _ _ => exact trivial
  | _, _, .path _ _ Q, ρ, k, h => by
      cases k with
      | typ _ _ => exact plain_ev_rename Q ρ h
      | trm _ r =>
          cases r with
          | defp _ => exact plain_ev_rename Q ρ h
          | defv _ => exact plain_ev_rename Q ρ h
  | _, _, .lam _ _ t c, ρ, k, h => by
      cases k with
      | typ _ _ => exact ⟨plain_tm_rename t ρ.lift h.1, plain_co_rename c ρ h.2⟩
      | trm _ r =>
          cases r with
          | defp _ => exact ⟨plain_tm_rename t ρ.lift h.1, plain_co_rename c ρ h.2⟩
          | defv v₀ =>
              cases v₀ with
              | lam S₀ t₀ => exact ⟨plain_tm_reskel t ρ.lift t₀ h.1, plain_co_rename c ρ h.2⟩
              | new _ _ => exact ⟨plain_tm_rename t ρ.lift h.1, plain_co_rename c ρ h.2⟩
  | _, _, .new _ _ ds P, ρ, k, h => by
      cases k with
      | typ _ _ => exact ⟨plain_defs_rename ds ρ.lift h.1, plain_ev_rename P ρ h.2⟩
      | trm _ r =>
          cases r with
          | defp _ => exact ⟨plain_defs_rename ds ρ.lift h.1, plain_ev_rename P ρ h.2⟩
          | defv v₀ =>
              cases v₀ with
              | new T₀ ds₀ => exact ⟨plain_defs_reskel ds ρ.lift ds₀ h.1, plain_ev_rename P ρ h.2⟩
              | lam _ _ => exact ⟨plain_defs_rename ds ρ.lift h.1, plain_ev_rename P ρ h.2⟩
theorem plain_defs_reskel : ∀ {s₁ s₂ : Sig} (ds : ADefs s₂) (ρ : Rename s₂ s₁) (k : Defs s₁),
    defsPlain ds → defsPlain (ds.reskel ρ k)
  | _, _, .nil, _, _, _ => by
      simp only [ADefs.reskel]
      exact trivial
  | _, _, .cons ds d, ρ, k, h => by
      cases k with
      | cons ds₀ d₀ => exact ⟨plain_defs_reskel ds ρ ds₀ h.1, plain_def_reskel d ρ d₀ h.2⟩
      | nil => exact ⟨plain_defs_rename ds ρ h.1, plain_def_rename d ρ h.2⟩
end

/-! ## Backing by every table -/

mutual
theorem plain_ev_backed : ∀ {s : Sig} (P : PEv s) (Ξ : SealTab s), evPlain P → P.Backed Ξ
  | _, .var _, _, _ => trivial
  | _, .sel P _, Ξ, h => plain_ev_backed P Ξ h
  | _, .fldI _ _ Q, Ξ, h => plain_ev_backed Q Ξ h
  | _, .sngl P Q, Ξ, h => ⟨plain_ev_backed P Ξ h.1, plain_ev_backed Q Ξ h.2⟩
  | _, .selS P _ Q, Ξ, h => ⟨plain_ev_backed P Ξ h.1, plain_ev_backed Q Ξ h.2⟩
  | _, .fold _ P, Ξ, h => plain_ev_backed P Ξ h
  | _, .unfold P, Ξ, h => plain_ev_backed P Ξ h
  | _, .both P Q, Ξ, h => ⟨plain_ev_backed P Ξ h.1, plain_ev_backed Q Ξ h.2⟩
  | _, .cast P c, Ξ, h => ⟨plain_ev_backed P Ξ h.1, plain_co_backed c Ξ h.2⟩
  | _, .sld _ _ _ _, _, h => h.elim
theorem plain_co_backed : ∀ {s : Sig} (c : Co s) (Ξ : SealTab s), coPlain c → c.Backed Ξ
  | _, .id, _, _ => trivial
  | _, .top, _, _ => trivial
  | _, .bot, _, _ => trivial
  | _, .seq c d, Ξ, h => ⟨plain_co_backed c Ξ h.1, plain_co_backed d Ξ h.2⟩
  | _, .p1, _, _ => trivial
  | _, .p2, _, _ => trivial
  | _, .pair c d, Ξ, h => ⟨plain_co_backed c Ξ h.1, plain_co_backed d Ξ h.2⟩
  | _, .fld _ c, Ξ, h => plain_co_backed c Ξ h
  | _, .typ _ c d, Ξ, h => ⟨plain_co_backed c Ξ h.1, plain_co_backed d Ξ h.2⟩
  | _, .all c d, Ξ, h => ⟨plain_co_backed c Ξ h.1, plain_co_backed d Ξ.lift h.2⟩
  | _, .dn R _, Ξ, h => plain_ev_backed R Ξ h
  | _, .up R _, Ξ, h => plain_ev_backed R Ξ h
  | _, .rp P Q _, Ξ, h => ⟨plain_ev_backed P Ξ h.1, plain_ev_backed Q Ξ h.2⟩
  | _, .rq P Q _, Ξ, h => ⟨plain_ev_backed P Ξ h.1, plain_ev_backed Q Ξ h.2⟩
  | _, .mu c, Ξ, h => plain_co_backed c Ξ.lift h
  | _, .dnS _ _ _, _, h => h.elim
end

mutual
/-- **A plain term is backed by every seal table.** -/
theorem plain_tm_backed : ∀ {s : Sig} (t : ATm s) (Ξ : SealTab s), tmPlain t → t.Backed Ξ
  | _, .path _ P, Ξ, h => plain_ev_backed P Ξ h
  | _, .val v c, Ξ, h => ⟨plain_val_backed v Ξ h.1, plain_co_backed c Ξ h.2⟩
  | _, .app _ P _ Q, Ξ, h => ⟨plain_ev_backed P Ξ h.1, plain_ev_backed Q Ξ h.2⟩
  | _, .lett t u, Ξ, h => ⟨plain_tm_backed t Ξ h.1, plain_tm_backed u _ h.2⟩
  | _, .cast t c, Ξ, h => ⟨plain_tm_backed t Ξ h.1, plain_co_backed c Ξ h.2⟩
  | _, .valS _ _ _ _, _, h => h.elim
theorem plain_val_backed : ∀ {s : Sig} (v : AVal s) (Ξ : SealTab s), valPlain v → v.Backed Ξ
  | _, .new _ ds, Ξ, h => plain_defs_backed ds Ξ.lift h
  | _, .lam _ t, Ξ, h => plain_tm_backed t Ξ.lift h
theorem plain_def_backed : ∀ {s : Sig} (d : ADef s) (Ξ : SealTab s), defPlain d → d.Backed Ξ
  | _, .typ _ _, _, _ => trivial
  | _, .path _ _ Q, Ξ, h => plain_ev_backed Q Ξ h
  | _, .lam _ _ t c, Ξ, h => ⟨plain_tm_backed t Ξ.lift h.1, plain_co_backed c Ξ h.2⟩
  | _, .new _ _ ds P, Ξ, h => ⟨plain_defs_backed ds Ξ.lift h.1, plain_ev_backed P Ξ h.2⟩
theorem plain_defs_backed : ∀ {s : Sig} (ds : ADefs s) (Ξ : SealTab s), defsPlain ds → ds.Backed Ξ
  | _, .nil, _, _ => trivial
  | _, .cons ds d, Ξ, h => ⟨plain_defs_backed ds Ξ h.1, plain_def_backed d Ξ h.2⟩
end

end SealSource

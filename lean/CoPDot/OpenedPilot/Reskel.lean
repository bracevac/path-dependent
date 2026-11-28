import ReachElab.Run

/-!
# Re-skeletoning and backing (GDOT-35, new)

`ADefs.reskel` (`CoPDotAnn/Reskel.lean`, accepted) rebuilds an annotation over a source
skeleton: the source-visible parts (types, paths, the definitions of type members) come from the
skeleton, and the evidence, the coercions and the metadata of sealed literals are those of the
annotation, renamed.  The accepted clause for the opened rule of a stored literal uses it at a
plain annotation, which is backed by every table.  Here the question is backing in general.

**A positive lemma, for annotations with no sealed literal term.**

* `tmNoS`, `valNoS`, `defNoS`, `defsNoS`: no subterm is a sealed literal `valS`.  Sealed claims
  as evidence (`sld`) and suspended injections (`dnS`) are allowed anywhere.
* `tm_reskel_backed`, `val_reskel_backed`, `def_reskel_backed`, `defs_reskel_backed`:
  **re-skeletoning keeps backing**, along any renaming of tables, over every skeleton, for such
  an annotation.  Evidence and coercions are renamed, and backing of renamed evidence is the
  accepted `backed_rename_ev`, `backed_rename_co`; a `let` of a term that is not a sealed literal
  gives its variable no entry before and after; where the skeleton does not match, the
  re-skeleton is the renaming and the accepted `tmBacked_rename` applies.
* `reskelSelf_backed`: the instance for the stored body of a nested literal: from backing by a
  table to backing under the self, by the lifted table.

**What it does not cover**: an annotation with a sealed literal term.  There the re-skeleton
takes the definitions of the literal from the skeleton and copies the metadata; the condition
`MetaOk` relates the two.  `OpenedPilot/Counter.lean` shows that it can fail.
-/

namespace OpenedPilot

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open CoPDotAnn
open CoPDotEval (SealTab MemSeal SealRen backed_rename_ev backed_rename_co)
open SealPaths (consTab)
open SealStore

/-! ## No sealed literal term -/

mutual
/-- No subterm is a sealed literal. -/
def tmNoS : ATm s → Prop
  | .path _ _ => True
  | .val v _ => valNoS v
  | .app _ _ _ _ => True
  | .lett t u => tmNoS t ∧ tmNoS u
  | .cast t _ => tmNoS t
  | .valS _ _ _ _ => False
def valNoS : AVal s → Prop
  | .new _ ds => defsNoS ds
  | .lam _ t => tmNoS t
def defNoS : ADef s → Prop
  | .typ _ _ => True
  | .path _ _ _ => True
  | .lam _ _ t _ => tmNoS t
  | .new _ _ ds _ => defsNoS ds
def defsNoS : ADefs s → Prop
  | .nil => True
  | .cons ds d => defsNoS ds ∧ defNoS d
end

/-- Such a term gives the variable of a `let` no entry. -/
theorem noS_bound : ∀ {s : Sig} (t : ATm s), tmNoS t → bound t = fun _ _ => none
  | _, .path _ _, _ => rfl
  | _, .val _ _, _ => rfl
  | _, .app _ _ _ _, _ => rfl
  | _, .lett _ _, _ => rfl
  | _, .cast _ _, _ => rfl
  | _, .valS _ _ _ _, h => h.elim

/-- So does its re-skeleton, over every skeleton. -/
theorem noS_reskel_bound : ∀ {s₁ s₂ : Sig} (t : ATm s₂) (ρ : Rename s₂ s₁) (k : Tm s₁),
    tmNoS t → bound (t.reskel ρ k) = fun _ _ => none
  | _, _, .path _ _, _, k, _ => by cases k <;> rfl
  | _, _, .val _ _, _, k, _ => by cases k <;> rfl
  | _, _, .app _ _ _ _, _, k, _ => by cases k <;> rfl
  | _, _, .lett _ _, _, k, _ => by cases k <;> rfl
  | _, _, .cast _ _, _, _, _ => rfl
  | _, _, .valS _ _ _ _, _, _, h => h.elim

/-! ## Re-skeletoning keeps backing -/

mutual
/-- **Re-skeletoning keeps backing**, for a term with no sealed literal. -/
theorem tm_reskel_backed : ∀ {s₁ s₂ : Sig} {Ξ₂ : SealTab s₂} {Ξ₁ : SealTab s₁} (t : ATm s₂)
    (ρ : Rename s₂ s₁) (k : Tm s₁), SealRen ρ Ξ₂ Ξ₁ → tmNoS t → t.Backed Ξ₂ →
      (t.reskel ρ k).Backed Ξ₁
  | _, _, _, _, .path _ P, _, k, hρ, _, h => by
      cases k <;> exact backed_rename_ev P hρ h
  | _, _, _, _, .val v c, ρ, k, hρ, hn, h => by
      cases k with
      | val v₀ => exact ⟨val_reskel_backed v ρ v₀ hρ hn h.1, backed_rename_co c hρ h.2⟩
      | path _ => exact tmBacked_rename (.val v c) hρ h
      | app _ _ => exact tmBacked_rename (.val v c) hρ h
      | lett _ _ => exact tmBacked_rename (.val v c) hρ h
  | _, _, _, _, .app _ P _ Q, _, k, hρ, _, h => by
      cases k <;> exact ⟨backed_rename_ev P hρ h.1, backed_rename_ev Q hρ h.2⟩
  | _, _, _, _, .lett t u, ρ, k, hρ, hn, h => by
      cases k with
      | lett t₀ u₀ =>
          refine ⟨tm_reskel_backed t ρ t₀ hρ hn.1 h.1, ?_⟩
          have hu := h.2
          rw [noS_bound t hn.1, consTab_empty] at hu
          rw [noS_reskel_bound t ρ t₀ hn.1, consTab_empty]
          exact tm_reskel_backed u ρ.lift u₀ hρ.lift hn.2 hu
      | path _ => exact tmBacked_rename (.lett t u) hρ h
      | val _ => exact tmBacked_rename (.lett t u) hρ h
      | app _ _ => exact tmBacked_rename (.lett t u) hρ h
  | _, _, _, _, .cast t c, ρ, k, hρ, hn, h =>
      ⟨tm_reskel_backed t ρ k hρ hn h.1, backed_rename_co c hρ h.2⟩
  | _, _, _, _, .valS _ _ _ _, _, _, _, hn, _ => hn.elim
theorem val_reskel_backed : ∀ {s₁ s₂ : Sig} {Ξ₂ : SealTab s₂} {Ξ₁ : SealTab s₁} (v : AVal s₂)
    (ρ : Rename s₂ s₁) (k : Val s₁), SealRen ρ Ξ₂ Ξ₁ → valNoS v → v.Backed Ξ₂ →
      (v.reskel ρ k).Backed Ξ₁
  | _, _, _, _, .new T ds, ρ, k, hρ, hn, h => by
      cases k with
      | new T₀ ds₀ => exact defs_reskel_backed ds ρ.lift ds₀ hρ.lift hn h
      | lam _ _ => exact valBacked_rename (.new T ds) hρ h
  | _, _, _, _, .lam S t, ρ, k, hρ, hn, h => by
      cases k with
      | lam S₀ t₀ => exact tm_reskel_backed t ρ.lift t₀ hρ.lift hn h
      | new _ _ => exact valBacked_rename (.lam S t) hρ h
theorem def_reskel_backed : ∀ {s₁ s₂ : Sig} {Ξ₂ : SealTab s₂} {Ξ₁ : SealTab s₁} (d : ADef s₂)
    (ρ : Rename s₂ s₁) (k : Def s₁), SealRen ρ Ξ₂ Ξ₁ → defNoS d → d.Backed Ξ₂ →
      (d.reskel ρ k).Backed Ξ₁
  | _, _, _, _, .typ _ _, _, k, _, _, _ => by
      cases k with
      | typ _ _ => exact trivial
      | trm _ _ => exact trivial
  | _, _, _, _, .path a q Q, ρ, k, hρ, _, h => by
      cases k with
      | typ _ _ => exact backed_rename_ev Q hρ h
      | trm _ r =>
          cases r with
          | defp _ => exact backed_rename_ev Q hρ h
          | defv _ => exact backed_rename_ev Q hρ h
  | _, _, _, _, .lam a S t c, ρ, k, hρ, hn, h => by
      cases k with
      | typ _ _ => exact defBacked_rename (.lam a S t c) hρ h
      | trm _ r =>
          cases r with
          | defp _ => exact defBacked_rename (.lam a S t c) hρ h
          | defv v₀ =>
              cases v₀ with
              | lam S₀ t₀ =>
                  exact ⟨tm_reskel_backed t ρ.lift t₀ hρ.lift hn h.1, backed_rename_co c hρ h.2⟩
              | new _ _ => exact defBacked_rename (.lam a S t c) hρ h
  | _, _, _, _, .new a T ds P, ρ, k, hρ, hn, h => by
      cases k with
      | typ _ _ => exact defBacked_rename (.new a T ds P) hρ h
      | trm _ r =>
          cases r with
          | defp _ => exact defBacked_rename (.new a T ds P) hρ h
          | defv v₀ =>
              cases v₀ with
              | new T₀ ds₀ =>
                  exact ⟨defs_reskel_backed ds ρ.lift ds₀ hρ.lift hn h.1,
                    backed_rename_ev P hρ h.2⟩
              | lam _ _ => exact defBacked_rename (.new a T ds P) hρ h
theorem defs_reskel_backed : ∀ {s₁ s₂ : Sig} {Ξ₂ : SealTab s₂} {Ξ₁ : SealTab s₁} (ds : ADefs s₂)
    (ρ : Rename s₂ s₁) (k : Defs s₁), SealRen ρ Ξ₂ Ξ₁ → defsNoS ds → ds.Backed Ξ₂ →
      (ds.reskel ρ k).Backed Ξ₁
  | _, _, _, _, .nil, _, _, _, _, _ => by
      simp only [ADefs.reskel]
      exact trivial
  | _, _, _, _, .cons ds d, ρ, k, hρ, hn, h => by
      cases k with
      | cons ds₀ d₀ =>
          exact ⟨defs_reskel_backed ds ρ ds₀ hρ hn.1 h.1, def_reskel_backed d ρ d₀ hρ hn.2 h.2⟩
      | nil => exact defsBacked_rename (.cons ds d) hρ h
end

/-- **The stored body of a nested literal**: the re-skeleton of an annotation with no sealed
literal term, backed by a table, is backed under the self of the stored literal. -/
theorem reskelSelf_backed {s : Sig} (k : Defs (s,x)) (D : ADefs s) {Ξ : SealTab s}
    (hn : defsNoS D) (h : D.Backed Ξ) : (ADefs.reskelSelf k D).Backed Ξ.lift :=
  defs_reskel_backed D Rename.succ k (SealRen.succ Ξ) hn h

end OpenedPilot

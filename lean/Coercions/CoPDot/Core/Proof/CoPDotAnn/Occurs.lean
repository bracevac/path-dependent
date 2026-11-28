import Coercions.CoPDot.Core.Rules
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Relation
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Conversion
import Coercions.CoPDot.PDot.ReplU
import Coercions.CoPDot.PDot.TypingU
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Evidence

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotAnn/Occurs.lean` of the frozen GDOT-80 package (sha256 `7466b47151f3c87aec1a367242e4ea6036ea1d378ff14e62f1a23600beee7ebc`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotAnn.Occurs` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe2/CoPDotAnn/Occurs.lean` (sha256 `c61ed0dec5cf38acd8e4cb4e7433000f82ec8862d7902da9104b3c9c56cf8727`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotAnnW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

theorem lift_ne {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {z : BVar s₁ .var} {z' : BVar s₂ .var}
    (h : ∀ y, y ≠ z → ρ.var y ≠ z') :
    ∀ y : BVar (s₁,x) .var, y ≠ .there z → ρ.lift.var y ≠ .there z' := by
  intro y hy
  cases y with
  | here => exact fun e => nomatch e
  | there y =>
      intro e
      have e' : ρ.var y = z' := by injection e
      exact h y (fun e₀ => hy (by rw [e₀])) e'


theorem lift_fresh {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {z' : BVar s₂ .var}
    (h : ∀ y, ρ.var y ≠ z') : ∀ y : BVar (s₁,x) .var, ρ.lift.var y ≠ .there z' := by
  intro y
  cases y with
  | here => exact fun e => nomatch e
  | there y =>
      intro e
      have e' : ρ.var y = z' := by injection e
      exact h y e'


mutual
/-- Renaming: if `ρ` sends no other variable to `z'`, evidence that avoids `z` is renamed to
evidence that avoids `z'`. -/
theorem PEv.avoids_rename : ∀ {s₁ s₂ : Sig} (P : PEv s₁) (ρ : Rename s₁ s₂)
    (z : BVar s₁ .var) (z' : BVar s₂ .var), (∀ y, y ≠ z → ρ.var y ≠ z') → P.Avoids z →
    (P.rename ρ).Avoids z'
  | _, _, .var y, _, _, _, hρ, h => hρ y h
  | _, _, .sel P _, ρ, z, z', hρ, h => PEv.avoids_rename P ρ z z' hρ h
  | _, _, .fldI _ _ Q, ρ, z, z', hρ, h => PEv.avoids_rename Q ρ z z' hρ h
  | _, _, .sngl P Q, ρ, z, z', hρ, h =>
      ⟨PEv.avoids_rename P ρ z z' hρ h.1, PEv.avoids_rename Q ρ z z' hρ h.2⟩
  | _, _, .selS P _ Q, ρ, z, z', hρ, h =>
      ⟨PEv.avoids_rename P ρ z z' hρ h.1, PEv.avoids_rename Q ρ z z' hρ h.2⟩
  | _, _, .fold _ P, ρ, z, z', hρ, h => PEv.avoids_rename P ρ z z' hρ h
  | _, _, .unfold P, ρ, z, z', hρ, h => PEv.avoids_rename P ρ z z' hρ h
  | _, _, .srefl P, ρ, z, z', hρ, h => PEv.avoids_rename P ρ z z' hρ h
  | _, _, .both P Q, ρ, z, z', hρ, h =>
      ⟨PEv.avoids_rename P ρ z z' hρ h.1, PEv.avoids_rename Q ρ z z' hρ h.2⟩
  | _, _, .cast P c, ρ, z, z', hρ, h =>
      ⟨PEv.avoids_rename P ρ z z' hρ h.1, Co.avoids_rename c ρ z z' hρ h.2⟩
  | _, _, .sld _ _ _ _, _, _, _, _, _ => trivial
theorem Co.avoids_rename : ∀ {s₁ s₂ : Sig} (c : Co s₁) (ρ : Rename s₁ s₂)
    (z : BVar s₁ .var) (z' : BVar s₂ .var), (∀ y, y ≠ z → ρ.var y ≠ z') → c.Avoids z →
    (c.rename ρ).Avoids z'
  | _, _, .id, _, _, _, _, _ => trivial
  | _, _, .top, _, _, _, _, _ => trivial
  | _, _, .bot, _, _, _, _, _ => trivial
  | _, _, .seq c d, ρ, z, z', hρ, h =>
      ⟨Co.avoids_rename c ρ z z' hρ h.1, Co.avoids_rename d ρ z z' hρ h.2⟩
  | _, _, .case c d, ρ, z, z', hρ, h =>
      ⟨Co.avoids_rename c ρ z z' hρ h.1, Co.avoids_rename d ρ z z' hρ h.2⟩
  | _, _, .p1, _, _, _, _, _ => trivial
  | _, _, .unmu, _, _, _, _, _ => trivial  -- **GDOT-80-R2**
  | _, _, .inl, _, _, _, _, _ => trivial
  | _, _, .p2, _, _, _, _, _ => trivial
  | _, _, .inr, _, _, _, _, _ => trivial
  | _, _, .pair c d, ρ, z, z', hρ, h =>
      ⟨Co.avoids_rename c ρ z z' hρ h.1, Co.avoids_rename d ρ z z' hρ h.2⟩
  | _, _, .fld _ c, ρ, z, z', hρ, h => Co.avoids_rename c ρ z z' hρ h
  | _, _, .typ _ c d, ρ, z, z', hρ, h =>
      ⟨Co.avoids_rename c ρ z z' hρ h.1, Co.avoids_rename d ρ z z' hρ h.2⟩
  | _, _, .all c d, ρ, z, z', hρ, h =>
      ⟨Co.avoids_rename c ρ z z' hρ h.1,
        Co.avoids_rename d ρ.lift (.there z) (.there z') (lift_ne hρ) h.2⟩
  | _, _, .dn R _, ρ, z, z', hρ, h => PEv.avoids_rename R ρ z z' hρ h
  | _, _, .sself R, ρ, z, z', hρ, h => PEv.avoids_rename R ρ z z' hρ h
  | _, _, .up R _, ρ, z, z', hρ, h => PEv.avoids_rename R ρ z z' hρ h
  | _, _, .rp P Q _, ρ, z, z', hρ, h =>
      ⟨PEv.avoids_rename P ρ z z' hρ h.1, PEv.avoids_rename Q ρ z z' hρ h.2⟩
  | _, _, .rq P Q _, ρ, z, z', hρ, h =>
      ⟨PEv.avoids_rename P ρ z z' hρ h.1, PEv.avoids_rename Q ρ z z' hρ h.2⟩
  | _, _, .mu c, ρ, z, z', hρ, h =>
      Co.avoids_rename c ρ.lift (.there z) (.there z') (lift_ne hρ) h
  | _, _, .dnS _ _ _, _, _, _, _, _ => trivial
end

mutual
/-- A variable outside the range of a renaming does not occur in the renamed evidence. -/
theorem PEv.avoids_fresh : ∀ {s₁ s₂ : Sig} (P : PEv s₁) (ρ : Rename s₁ s₂)
    (z' : BVar s₂ .var), (∀ y, ρ.var y ≠ z') → (P.rename ρ).Avoids z'
  | _, _, .var y, _, _, hρ => hρ y
  | _, _, .sel P _, ρ, z', hρ => PEv.avoids_fresh P ρ z' hρ
  | _, _, .fldI _ _ Q, ρ, z', hρ => PEv.avoids_fresh Q ρ z' hρ
  | _, _, .sngl P Q, ρ, z', hρ => ⟨PEv.avoids_fresh P ρ z' hρ, PEv.avoids_fresh Q ρ z' hρ⟩
  | _, _, .selS P _ Q, ρ, z', hρ => ⟨PEv.avoids_fresh P ρ z' hρ, PEv.avoids_fresh Q ρ z' hρ⟩
  | _, _, .fold _ P, ρ, z', hρ => PEv.avoids_fresh P ρ z' hρ
  | _, _, .unfold P, ρ, z', hρ => PEv.avoids_fresh P ρ z' hρ
  | _, _, .srefl P, ρ, z', hρ => PEv.avoids_fresh P ρ z' hρ
  | _, _, .both P Q, ρ, z', hρ => ⟨PEv.avoids_fresh P ρ z' hρ, PEv.avoids_fresh Q ρ z' hρ⟩
  | _, _, .cast P c, ρ, z', hρ => ⟨PEv.avoids_fresh P ρ z' hρ, Co.avoids_fresh c ρ z' hρ⟩
  | _, _, .sld _ _ _ _, _, _, _ => trivial
theorem Co.avoids_fresh : ∀ {s₁ s₂ : Sig} (c : Co s₁) (ρ : Rename s₁ s₂)
    (z' : BVar s₂ .var), (∀ y, ρ.var y ≠ z') → (c.rename ρ).Avoids z'
  | _, _, .id, _, _, _ => trivial
  | _, _, .top, _, _, _ => trivial
  | _, _, .bot, _, _, _ => trivial
  | _, _, .seq c d, ρ, z', hρ => ⟨Co.avoids_fresh c ρ z' hρ, Co.avoids_fresh d ρ z' hρ⟩
  | _, _, .case c d, ρ, z', hρ => ⟨Co.avoids_fresh c ρ z' hρ, Co.avoids_fresh d ρ z' hρ⟩
  | _, _, .p1, _, _, _ => trivial
  | _, _, .unmu, _, _, _ => trivial  -- **GDOT-80-R2**
  | _, _, .inl, _, _, _ => trivial
  | _, _, .p2, _, _, _ => trivial
  | _, _, .inr, _, _, _ => trivial
  | _, _, .pair c d, ρ, z', hρ => ⟨Co.avoids_fresh c ρ z' hρ, Co.avoids_fresh d ρ z' hρ⟩
  | _, _, .fld _ c, ρ, z', hρ => Co.avoids_fresh c ρ z' hρ
  | _, _, .typ _ c d, ρ, z', hρ => ⟨Co.avoids_fresh c ρ z' hρ, Co.avoids_fresh d ρ z' hρ⟩
  | _, _, .all c d, ρ, z', hρ =>
      ⟨Co.avoids_fresh c ρ z' hρ, Co.avoids_fresh d ρ.lift (.there z') (lift_fresh hρ)⟩
  | _, _, .dn R _, ρ, z', hρ => PEv.avoids_fresh R ρ z' hρ
  | _, _, .sself R, ρ, z', hρ => PEv.avoids_fresh R ρ z' hρ
  | _, _, .up R _, ρ, z', hρ => PEv.avoids_fresh R ρ z' hρ
  | _, _, .rp P Q _, ρ, z', hρ => ⟨PEv.avoids_fresh P ρ z' hρ, PEv.avoids_fresh Q ρ z' hρ⟩
  | _, _, .rq P Q _, ρ, z', hρ => ⟨PEv.avoids_fresh P ρ z' hρ, PEv.avoids_fresh Q ρ z' hρ⟩
  | _, _, .mu c, ρ, z', hρ => Co.avoids_fresh c ρ.lift (.there z') (lift_fresh hρ)
  | _, _, .dnS _ _ _, _, _, _ => trivial
end

/-- Weakened evidence does not read the new variable. -/
theorem PEv.weaken_avoids {s : Sig} (P : PEv s) : P.weaken.Avoids .here :=
  PEv.avoids_fresh P Rename.succ .here (fun _ e => nomatch e)


/-- `NoSelf` is preserved by a lifted renaming. -/
theorem noSelf_rename_lift {s₁ s₂ : Sig} {c : Co (s₁,x)} (ρ : Rename s₁ s₂) (h : NoSelf c) :
    NoSelf (c.rename ρ.lift) :=
  Co.avoids_rename c ρ.lift .here .here
    (fun y hy => by
      cases y with
      | here => exact absurd rfl hy
      | there y => exact fun e => nomatch e)
    h


theorem lift_avoids {s₁ s₂ : Sig} {θ : ESub s₁ s₂} {z : BVar s₁ .var} {z' : BVar s₂ .var}
    (h : ∀ y, y ≠ z → (θ.var y).Avoids z') :
    ∀ y : BVar (s₁,x) .var, y ≠ .there z → (θ.lift.var y).Avoids (.there z') := by
  intro y hy
  cases y with
  | here => exact fun e => nomatch e
  | there y =>
      exact PEv.avoids_rename (θ.var y) Rename.succ z' (.there z')
        (fun y' hy' e => hy' (by injection e))
        (h y (fun e₀ => hy (by rw [e₀])))


mutual
/-- Substitution: if the image of every other variable avoids `z'`, evidence that avoids `z` is
sent to evidence that avoids `z'`. -/
theorem PEv.avoids_esubst : ∀ {s₁ s₂ : Sig} (P : PEv s₁) (θ : ESub s₁ s₂)
    (z : BVar s₁ .var) (z' : BVar s₂ .var), (∀ y, y ≠ z → (θ.var y).Avoids z') → P.Avoids z →
    (P.esubst θ).Avoids z'
  | _, _, .var y, _, _, _, hθ, h => hθ y h
  | _, _, .sel P _, θ, z, z', hθ, h => PEv.avoids_esubst P θ z z' hθ h
  | _, _, .fldI _ _ Q, θ, z, z', hθ, h => PEv.avoids_esubst Q θ z z' hθ h
  | _, _, .sngl P Q, θ, z, z', hθ, h =>
      ⟨PEv.avoids_esubst P θ z z' hθ h.1, PEv.avoids_esubst Q θ z z' hθ h.2⟩
  | _, _, .selS P _ Q, θ, z, z', hθ, h =>
      ⟨PEv.avoids_esubst P θ z z' hθ h.1, PEv.avoids_esubst Q θ z z' hθ h.2⟩
  | _, _, .fold _ P, θ, z, z', hθ, h => PEv.avoids_esubst P θ z z' hθ h
  | _, _, .unfold P, θ, z, z', hθ, h => PEv.avoids_esubst P θ z z' hθ h
  | _, _, .srefl P, θ, z, z', hθ, h => PEv.avoids_esubst P θ z z' hθ h
  | _, _, .both P Q, θ, z, z', hθ, h =>
      ⟨PEv.avoids_esubst P θ z z' hθ h.1, PEv.avoids_esubst Q θ z z' hθ h.2⟩
  | _, _, .cast P c, θ, z, z', hθ, h =>
      ⟨PEv.avoids_esubst P θ z z' hθ h.1, Co.avoids_esubst c θ z z' hθ h.2⟩
  | _, _, .sld _ _ _ _, _, _, _, _, _ => trivial
theorem Co.avoids_esubst : ∀ {s₁ s₂ : Sig} (c : Co s₁) (θ : ESub s₁ s₂)
    (z : BVar s₁ .var) (z' : BVar s₂ .var), (∀ y, y ≠ z → (θ.var y).Avoids z') → c.Avoids z →
    (c.esubst θ).Avoids z'
  | _, _, .id, _, _, _, _, _ => trivial
  | _, _, .top, _, _, _, _, _ => trivial
  | _, _, .bot, _, _, _, _, _ => trivial
  | _, _, .seq c d, θ, z, z', hθ, h =>
      ⟨Co.avoids_esubst c θ z z' hθ h.1, Co.avoids_esubst d θ z z' hθ h.2⟩
  | _, _, .case c d, θ, z, z', hθ, h =>
      ⟨Co.avoids_esubst c θ z z' hθ h.1, Co.avoids_esubst d θ z z' hθ h.2⟩
  | _, _, .p1, _, _, _, _, _ => trivial
  | _, _, .unmu, _, _, _, _, _ => trivial  -- **GDOT-80-R2**
  | _, _, .inl, _, _, _, _, _ => trivial
  | _, _, .p2, _, _, _, _, _ => trivial
  | _, _, .inr, _, _, _, _, _ => trivial
  | _, _, .pair c d, θ, z, z', hθ, h =>
      ⟨Co.avoids_esubst c θ z z' hθ h.1, Co.avoids_esubst d θ z z' hθ h.2⟩
  | _, _, .fld _ c, θ, z, z', hθ, h => Co.avoids_esubst c θ z z' hθ h
  | _, _, .typ _ c d, θ, z, z', hθ, h =>
      ⟨Co.avoids_esubst c θ z z' hθ h.1, Co.avoids_esubst d θ z z' hθ h.2⟩
  | _, _, .all c d, θ, z, z', hθ, h =>
      ⟨Co.avoids_esubst c θ z z' hθ h.1,
        Co.avoids_esubst d θ.lift (.there z) (.there z') (lift_avoids hθ) h.2⟩
  | _, _, .dn R _, θ, z, z', hθ, h => PEv.avoids_esubst R θ z z' hθ h
  | _, _, .sself R, θ, z, z', hθ, h => PEv.avoids_esubst R θ z z' hθ h
  | _, _, .up R _, θ, z, z', hθ, h => PEv.avoids_esubst R θ z z' hθ h
  | _, _, .rp P Q _, θ, z, z', hθ, h =>
      ⟨PEv.avoids_esubst P θ z z' hθ h.1, PEv.avoids_esubst Q θ z z' hθ h.2⟩
  | _, _, .rq P Q _, θ, z, z', hθ, h =>
      ⟨PEv.avoids_esubst P θ z z' hθ h.1, PEv.avoids_esubst Q θ z z' hθ h.2⟩
  | _, _, .mu c, θ, z, z', hθ, h =>
      Co.avoids_esubst c θ.lift (.there z) (.there z') (lift_avoids hθ) h
  | _, _, .dnS _ _ _, _, _, _, _, _ => trivial
end

/-- `NoSelf` is preserved by a lifted substitution. -/
theorem noSelf_esubst_lift {s₁ s₂ : Sig} {c : Co (s₁,x)} (θ : ESub s₁ s₂) (h : NoSelf c) :
    NoSelf (c.esubst θ.lift) :=
  Co.avoids_esubst c θ.lift .here .here
    (fun y hy => by
      cases y with
      | here => exact absurd rfl hy
      | there y => exact PEv.weaken_avoids (θ.var y))
    h


theorem lift_agree {s₁ s₂ : Sig} {θ θ' : ESub s₁ s₂} {z : BVar s₁ .var}
    (h : ∀ y, y ≠ z → θ.var y = θ'.var y) :
    ∀ y : BVar (s₁,x) .var, y ≠ .there z → θ.lift.var y = θ'.lift.var y := by
  intro y hy
  cases y with
  | here => rfl
  | there y =>
      show (θ.var y).weaken = (θ'.var y).weaken
      rw [h y (fun e₀ => hy (by rw [e₀]))]


mutual
/-- Two substitutions that agree on every variable but `z` and induce the same path substitution
act alike on evidence that avoids `z`. -/
theorem PEv.esubst_congr : ∀ {s₁ s₂ : Sig} (P : PEv s₁) (θ θ' : ESub s₁ s₂)
    (z : BVar s₁ .var), (∀ y, y ≠ z → θ.var y = θ'.var y) → θ.paths = θ'.paths → P.Avoids z →
    P.esubst θ = P.esubst θ'
  | _, _, .var y, _, _, _, hv, _, h => hv y h
  | _, _, .sel P _, θ, θ', z, hv, hp, h => by
      simp only [PEv.esubst, PEv.esubst_congr P θ θ' z hv hp h]
  | _, _, .fldI _ _ Q, θ, θ', z, hv, hp, h => by
      simp only [PEv.esubst, hp, PEv.esubst_congr Q θ θ' z hv hp h]
  | _, _, .sngl P Q, θ, θ', z, hv, hp, h => by
      simp only [PEv.esubst, PEv.esubst_congr P θ θ' z hv hp h.1,
        PEv.esubst_congr Q θ θ' z hv hp h.2]
  | _, _, .selS P _ Q, θ, θ', z, hv, hp, h => by
      simp only [PEv.esubst, PEv.esubst_congr P θ θ' z hv hp h.1,
        PEv.esubst_congr Q θ θ' z hv hp h.2]
  | _, _, .fold _ P, θ, θ', z, hv, hp, h => by
      simp only [PEv.esubst, hp, PEv.esubst_congr P θ θ' z hv hp h]
  | _, _, .unfold P, θ, θ', z, hv, hp, h => by
      simp only [PEv.esubst, PEv.esubst_congr P θ θ' z hv hp h]
  | _, _, .srefl P, θ, θ', z, hv, hp, h => by
      simp only [PEv.esubst, PEv.esubst_congr P θ θ' z hv hp h]
  | _, _, .both P Q, θ, θ', z, hv, hp, h => by
      simp only [PEv.esubst, PEv.esubst_congr P θ θ' z hv hp h.1,
        PEv.esubst_congr Q θ θ' z hv hp h.2]
  | _, _, .cast P c, θ, θ', z, hv, hp, h => by
      simp only [PEv.esubst, PEv.esubst_congr P θ θ' z hv hp h.1,
        Co.esubst_congr c θ θ' z hv hp h.2]
  | _, _, .sld _ _ _ _, θ, θ', _, _, hp, _ => by simp only [PEv.esubst, hp]
theorem Co.esubst_congr : ∀ {s₁ s₂ : Sig} (c : Co s₁) (θ θ' : ESub s₁ s₂)
    (z : BVar s₁ .var), (∀ y, y ≠ z → θ.var y = θ'.var y) → θ.paths = θ'.paths → c.Avoids z →
    c.esubst θ = c.esubst θ'
  | _, _, .id, _, _, _, _, _, _ => rfl
  | _, _, .top, _, _, _, _, _, _ => rfl
  | _, _, .bot, _, _, _, _, _, _ => rfl
  | _, _, .seq c d, θ, θ', z, hv, hp, h => by
      simp only [Co.esubst, Co.esubst_congr c θ θ' z hv hp h.1,
        Co.esubst_congr d θ θ' z hv hp h.2]
  | _, _, .case c d, θ, θ', z, hv, hp, h => by
      simp only [Co.esubst, Co.esubst_congr c θ θ' z hv hp h.1,
        Co.esubst_congr d θ θ' z hv hp h.2]
  | _, _, .p1, _, _, _, _, _, _ => rfl
  | _, _, .unmu, _, _, _, _, _, _ => rfl  -- **GDOT-80-R2**
  | _, _, .inl, _, _, _, _, _, _ => rfl
  | _, _, .p2, _, _, _, _, _, _ => rfl
  | _, _, .inr, _, _, _, _, _, _ => rfl
  | _, _, .pair c d, θ, θ', z, hv, hp, h => by
      simp only [Co.esubst, Co.esubst_congr c θ θ' z hv hp h.1,
        Co.esubst_congr d θ θ' z hv hp h.2]
  | _, _, .fld _ c, θ, θ', z, hv, hp, h => by
      simp only [Co.esubst, Co.esubst_congr c θ θ' z hv hp h]
  | _, _, .typ _ c d, θ, θ', z, hv, hp, h => by
      simp only [Co.esubst, Co.esubst_congr c θ θ' z hv hp h.1,
        Co.esubst_congr d θ θ' z hv hp h.2]
  | _, _, .all c d, θ, θ', z, hv, hp, h => by
      have hp' : θ.lift.paths = θ'.lift.paths := by rw [ESub.lift_paths, ESub.lift_paths, hp]
      simp only [Co.esubst, Co.esubst_congr c θ θ' z hv hp h.1,
        Co.esubst_congr d θ.lift θ'.lift (.there z) (lift_agree hv) hp' h.2]
  | _, _, .dn R _, θ, θ', z, hv, hp, h => by
      simp only [Co.esubst, PEv.esubst_congr R θ θ' z hv hp h]
  | _, _, .sself R, θ, θ', z, hv, hp, h => by
      simp only [Co.esubst, PEv.esubst_congr R θ θ' z hv hp h]
  | _, _, .up R _, θ, θ', z, hv, hp, h => by
      simp only [Co.esubst, PEv.esubst_congr R θ θ' z hv hp h]
  | _, _, .rp P Q _, θ, θ', z, hv, hp, h => by
      simp only [Co.esubst, hp, PEv.esubst_congr P θ θ' z hv hp h.1,
        PEv.esubst_congr Q θ θ' z hv hp h.2]
  | _, _, .rq P Q _, θ, θ', z, hv, hp, h => by
      simp only [Co.esubst, hp, PEv.esubst_congr P θ θ' z hv hp h.1,
        PEv.esubst_congr Q θ θ' z hv hp h.2]
  | _, _, .mu c, θ, θ', z, hv, hp, h => by
      have hp' : θ.lift.paths = θ'.lift.paths := by rw [ESub.lift_paths, ESub.lift_paths, hp]
      simp only [Co.esubst, Co.esubst_congr c θ.lift θ'.lift (.there z) (lift_agree hv) hp' h]
  | _, _, .dnS _ _ _, θ, θ', _, _, hp, _ => by simp only [Co.esubst, hp]
end

theorem ofPath_path : ∀ {s : Sig} (p : Path s), (ofPath p).path = p
  | _, .var _ => rfl
  | _, .sel p a => by simp only [ofPath, PEv.path, ofPath_path p]


/-- The path substitution of an instantiation is the substitution of the path. -/
theorem one_ofPath_paths {s : Sig} (l : Path s) :
    (ESub.one (ofPath l)).paths = PathSubst.one l := by
  rw [ESub.one_paths, ofPath_path]


/-- **Instantiation commutes with a substitution of the other variables**: instantiating at `l`
and then substituting is substituting under the binder and then instantiating at the substituted
path.  The two sides substitute different evidence for the self; they agree because the body does
not read it. -/
theorem Co.inst_esubst {s₁ s₂ : Sig} {c : Co (s₁,x)} (hc : NoSelf c) (l : Path s₁)
    (θ : ESub s₁ s₂) : (c.inst l).esubst θ = (c.esubst θ.lift).inst (l.subst θ.paths) := by
  show (c.esubst (ESub.one (ofPath l))).esubst θ
    = (c.esubst θ.lift).esubst (ESub.one (ofPath (l.subst θ.paths)))
  rw [Co.esubst_esubst, Co.esubst_esubst]
  refine Co.esubst_congr c _ _ .here ?_ ?_ hc
  · intro y hy
    cases y with
    | here => exact absurd rfl hy
    | there y => exact (PEv.weaken_inst (θ.var y) _).symm
  · apply PathSubst.funext'
    intro y
    cases y with
    | here =>
        show ((ofPath l).esubst θ).path = (ofPath (l.subst θ.paths)).path
        rw [PEv.path_esubst, ofPath_path, ofPath_path]
    | there y =>
        show (θ.var y).path = ((θ.var y).weaken.esubst (ESub.one _)).path
        rw [PEv.weaken_inst]



-- **GDOT-80**: the two decidability instances of the accepted file are not ported; they are
-- outside the proof closure, and so is `decAvoids`.


end CoPDotAnnW

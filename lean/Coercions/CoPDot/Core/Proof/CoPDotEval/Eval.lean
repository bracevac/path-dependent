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

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotEval/Eval.lean` of the frozen GDOT-80 package (sha256 `cfab2a38e41bde42d0f07ec872edc457acc275ef50e081d07839bf00cdc3aafe`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotEval.Eval` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe3/CoPDotEval/Eval.lean` (sha256 `fa84a4fa695f248f40ecf18aade17745208ccb27e22055eacff8e42ea681f640`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotEvalW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv Head)

open CoPDotAnnW (PEv Co PTy CTy)

theorem compile_path : ∀ (P : PEv s), (compile P).path = P.path
  | .var _ => rfl
  | .sel P _ => by simp only [compile, St.path, PEv.path, compile_path P]
  | .fldI _ _ _ => rfl
  | .sngl P _ => by simp only [compile, St.path, PEv.path, compile_path P]
  | .selS P _ _ => by simp only [compile, St.path, PEv.path, compile_path P]
  | .fold _ P => by simp only [compile, St.path, PEv.path, compile_path P]
  | .unfold P => by simp only [compile, St.path, PEv.path, compile_path P]
  | .srefl P => by simp only [compile, St.path, PEv.path, compile_path P]
  | .both P _ => by simp only [compile, St.path, PEv.path, compile_path P]
  | .cast P _ => by simp only [compile, St.path, PEv.path, compile_path P]
  | .sld _ _ _ _ => rfl


mutual
theorem evSize_rename : ∀ {s₁ s₂ : Sig} (P : PEv s₁) (ρ : Rename s₁ s₂),
    evSize (P.rename ρ) = evSize P
  | _, _, .var _, _ => rfl
  | _, _, .sel P _, ρ => by simp only [PEv.rename, evSize, evSize_rename P ρ]
  | _, _, .fldI _ _ Q, ρ => by simp only [PEv.rename, evSize, evSize_rename Q ρ]
  | _, _, .sngl P Q, ρ => by simp only [PEv.rename, evSize, evSize_rename P ρ, evSize_rename Q ρ]
  | _, _, .selS P _ Q, ρ => by
      simp only [PEv.rename, evSize, evSize_rename P ρ, evSize_rename Q ρ]
  | _, _, .fold _ P, ρ => by simp only [PEv.rename, evSize, evSize_rename P ρ]
  | _, _, .unfold P, ρ => by simp only [PEv.rename, evSize, evSize_rename P ρ]
  | _, _, .srefl P, ρ => by simp only [PEv.rename, evSize, evSize_rename P ρ]
  | _, _, .both P Q, ρ => by simp only [PEv.rename, evSize, evSize_rename P ρ, evSize_rename Q ρ]
  | _, _, .cast P c, ρ => by simp only [PEv.rename, evSize, evSize_rename P ρ, coSize_rename c ρ]
  | _, _, .sld _ _ _ _, _ => rfl
theorem coSize_rename : ∀ {s₁ s₂ : Sig} (c : Co s₁) (ρ : Rename s₁ s₂),
    coSize (c.rename ρ) = coSize c
  | _, _, .id, _ => rfl
  | _, _, .top, _ => rfl
  | _, _, .bot, _ => rfl
  | _, _, .seq c d, ρ => by simp only [Co.rename, coSize, coSize_rename c ρ, coSize_rename d ρ]
  | _, _, .case c d, ρ => by simp only [Co.rename, coSize, coSize_rename c ρ, coSize_rename d ρ]
  | _, _, .p1, _ => rfl
  | _, _, .unmu, _ => rfl  -- **GDOT-80-R2**
  | _, _, .inl, _ => rfl
  | _, _, .p2, _ => rfl
  | _, _, .inr, _ => rfl
  | _, _, .pair c d, ρ => by simp only [Co.rename, coSize, coSize_rename c ρ, coSize_rename d ρ]
  | _, _, .fld _ c, ρ => by simp only [Co.rename, coSize, coSize_rename c ρ]
  | _, _, .typ _ c d, ρ => by simp only [Co.rename, coSize, coSize_rename c ρ, coSize_rename d ρ]
  | _, _, .all c d, ρ => by
      simp only [Co.rename, coSize, coSize_rename c ρ, coSize_rename d ρ.lift]
  | _, _, .dn R _, ρ => by simp only [Co.rename, coSize, evSize_rename R ρ]
  | _, _, .sself R, ρ => by simp only [Co.rename, coSize, evSize_rename R ρ]
  | _, _, .up R _, ρ => by simp only [Co.rename, coSize, evSize_rename R ρ]
  | _, _, .rp P _ _, ρ => by simp only [Co.rename, coSize, evSize_rename P ρ]
  | _, _, .rq P _ _, ρ => by simp only [Co.rename, coSize, evSize_rename P ρ]
  | _, _, .mu c, ρ => by simp only [Co.rename, coSize, coSize_rename c ρ.lift]
  | _, _, .dnS _ _ _, _ => rfl
end

theorem lift_small {s₁ s₂ : Sig} {θ : CoPDotAnnW.ESub s₁ s₂} {z : BVar s₁ .var}
    (h : ∀ y, y ≠ z → evSize (θ.var y) = 0) :
    ∀ y : BVar (s₁,x) .var, y ≠ .there z → evSize (θ.lift.var y) = 0 := by
  intro y hy
  cases y with
  | here => rfl
  | there y =>
      show evSize ((θ.var y).rename Rename.succ) = 0
      rw [evSize_rename]
      exact h y (fun e₀ => hy (by rw [e₀]))


mutual
/-- A substitution that sends every variable but `z` to evidence of size `0` preserves the size
of evidence that avoids `z`. -/
theorem evSize_esubst : ∀ {s₁ s₂ : Sig} (P : PEv s₁) (θ : CoPDotAnnW.ESub s₁ s₂)
    (z : BVar s₁ .var), (∀ y, y ≠ z → evSize (θ.var y) = 0) → P.Avoids z →
    evSize (P.esubst θ) = evSize P
  | _, _, .var y, _, _, hθ, h => hθ y h
  | _, _, .sel P _, θ, z, hθ, h => by simp only [PEv.esubst, evSize, evSize_esubst P θ z hθ h]
  | _, _, .fldI _ _ Q, θ, z, hθ, h => by simp only [PEv.esubst, evSize, evSize_esubst Q θ z hθ h]
  | _, _, .sngl P Q, θ, z, hθ, h => by
      simp only [PEv.esubst, evSize, evSize_esubst P θ z hθ h.1, evSize_esubst Q θ z hθ h.2]
  | _, _, .selS P _ Q, θ, z, hθ, h => by
      simp only [PEv.esubst, evSize, evSize_esubst P θ z hθ h.1, evSize_esubst Q θ z hθ h.2]
  | _, _, .fold _ P, θ, z, hθ, h => by simp only [PEv.esubst, evSize, evSize_esubst P θ z hθ h]
  | _, _, .unfold P, θ, z, hθ, h => by simp only [PEv.esubst, evSize, evSize_esubst P θ z hθ h]
  | _, _, .srefl P, θ, z, hθ, h => by simp only [PEv.esubst, evSize, evSize_esubst P θ z hθ h]
  | _, _, .both P Q, θ, z, hθ, h => by
      simp only [PEv.esubst, evSize, evSize_esubst P θ z hθ h.1, evSize_esubst Q θ z hθ h.2]
  | _, _, .cast P c, θ, z, hθ, h => by
      simp only [PEv.esubst, evSize, evSize_esubst P θ z hθ h.1, coSize_esubst c θ z hθ h.2]
  | _, _, .sld _ _ _ _, _, _, _, _ => rfl
theorem coSize_esubst : ∀ {s₁ s₂ : Sig} (c : Co s₁) (θ : CoPDotAnnW.ESub s₁ s₂)
    (z : BVar s₁ .var), (∀ y, y ≠ z → evSize (θ.var y) = 0) → c.Avoids z →
    coSize (c.esubst θ) = coSize c
  | _, _, .id, _, _, _, _ => rfl
  | _, _, .top, _, _, _, _ => rfl
  | _, _, .bot, _, _, _, _ => rfl
  | _, _, .seq c d, θ, z, hθ, h => by
      simp only [Co.esubst, coSize, coSize_esubst c θ z hθ h.1, coSize_esubst d θ z hθ h.2]
  | _, _, .case c d, θ, z, hθ, h => by
      simp only [Co.esubst, coSize, coSize_esubst c θ z hθ h.1, coSize_esubst d θ z hθ h.2]
  | _, _, .p1, _, _, _, _ => rfl
  | _, _, .unmu, _, _, _, _ => rfl  -- **GDOT-80-R2**
  | _, _, .inl, _, _, _, _ => rfl
  | _, _, .p2, _, _, _, _ => rfl
  | _, _, .inr, _, _, _, _ => rfl
  | _, _, .pair c d, θ, z, hθ, h => by
      simp only [Co.esubst, coSize, coSize_esubst c θ z hθ h.1, coSize_esubst d θ z hθ h.2]
  | _, _, .fld _ c, θ, z, hθ, h => by simp only [Co.esubst, coSize, coSize_esubst c θ z hθ h]
  | _, _, .typ _ c d, θ, z, hθ, h => by
      simp only [Co.esubst, coSize, coSize_esubst c θ z hθ h.1, coSize_esubst d θ z hθ h.2]
  | _, _, .all c d, θ, z, hθ, h => by
      simp only [Co.esubst, coSize, coSize_esubst c θ z hθ h.1,
        coSize_esubst d θ.lift (.there z) (lift_small hθ) h.2]
  | _, _, .dn R _, θ, z, hθ, h => by simp only [Co.esubst, coSize, evSize_esubst R θ z hθ h]
  | _, _, .sself R, θ, z, hθ, h => by simp only [Co.esubst, coSize, evSize_esubst R θ z hθ h]
  | _, _, .up R _, θ, z, hθ, h => by simp only [Co.esubst, coSize, evSize_esubst R θ z hθ h]
  | _, _, .rp P _ _, θ, z, hθ, h => by simp only [Co.esubst, coSize, evSize_esubst P θ z hθ h.1]
  | _, _, .rq P _ _, θ, z, hθ, h => by simp only [Co.esubst, coSize, evSize_esubst P θ z hθ h.1]
  | _, _, .mu c, θ, z, hθ, h => by
      simp only [Co.esubst, coSize, coSize_esubst c θ.lift (.there z) (lift_small hθ) h]
  | _, _, .dnS _ _ _, _, _, _, _ => rfl
end

/-- Under `NoSelf`, path instantiation preserves the size of a coercion. -/
theorem coSize_inst {s : Sig} {c : Co (s,x)} (hc : CoPDotAnnW.NoSelf c) (l : Path s) :
    coSize (c.inst l) = coSize c :=
  coSize_esubst c _ .here
    (fun y hy => by
      cases y with
      | here => exact absurd rfl hy
      | there y => rfl)
    hc


theorem View.weight_repath : ∀ (w : View s) (p : Path s), (w.repath p).weight = w.weight
  | .bare _, _ => rfl
  | .wrap _ w, p => by simp only [View.repath, View.weight, View.weight_repath w p]
  | .both w₁ w₂, p => by
      simp only [View.repath, View.weight, View.weight_repath w₁ p, View.weight_repath w₂ p]
  | .fldI _ _ w, p => by simp only [View.repath, View.weight, View.weight_repath w _]
  | .inj _ _ w, p => by simp only [View.repath, View.weight, View.weight_repath w p]


theorem compile_m : ∀ (P : PEv s), (compile P).m = evSize P
  | .var _ => rfl
  | .sel P _ => by simp only [compile, St.m, evSize, compile_m P]
  | .fldI _ _ Q => by simp only [compile, St.m, evSize, compile_m Q]
  | .sngl P Q => by simp only [compile, St.m, evSize, compile_m P, compile_m Q]
  | .selS P _ Q => by simp only [compile, St.m, evSize, compile_m P, compile_m Q]
  | .fold _ P => by simp only [compile, St.m, evSize, compile_m P]
  | .unfold P => by simp only [compile, St.m, evSize, compile_m P]
  | .srefl P => by simp only [compile, St.m, evSize, compile_m P]
  | .both P Q => by simp only [compile, St.m, evSize, compile_m P, compile_m Q]
  | .cast P _ => by simp only [compile, St.m, evSize, compile_m P]
  | .sld _ _ _ _ => rfl


/-- State typing is closed under conversion. -/
theorem EvTy.conv {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} (hΓ : WF Γ) {e : St s} {T' T : Ty s}
    (h : EvTy Γ Ξ e T') (hc : Conv (Joinable Γ) T' T) : EvTy Γ Ξ e T := by
  have hJ := Joinable.admissible hΓ
  cases h with
  | ret hw => exact .ret (hw.conv hΓ (Conv.symm hJ hc))
  | sel he h₀ => exact .sel he (Conv.trans hJ h₀ hc)
  | fldI he hp h₀ => exact .fldI he hp (Conv.trans hJ h₀ hc)
  | sngl he hf hq h₀ => exact .sngl he hf hq (Conv.trans hJ h₀ hc)
  | selS he hf hq h₀ => exact .selS he hf hq (Conv.trans hJ h₀ hc)
  | fold he h₀ => exact .fold he (Conv.trans hJ h₀ hc)
  | unfold he h₀ => exact .unfold he (Conv.trans hJ h₀ hc)
  | srefl he h₀ => exact .srefl he (Conv.trans hJ h₀ hc)
  | both he hf hp h₀ => exact .both he hf hp (Conv.trans hJ h₀ hc)
  | app he h₀ => exact .app he (.conv h₀ (Conv.refl hJ _) hc)
  | dn he hf h₀ => exact .dn he hf (Conv.trans hJ h₀ hc)
  | up he hf h₀ => exact .up he hf (Conv.trans hJ h₀ hc)
  | rp he hf h₀ => exact .rp he hf (Conv.trans hJ h₀ hc)
  | rq he hf h₀ => exact .rq he hf (Conv.trans hJ h₀ hc)
  | sld hm h₀ => exact .sld hm (Conv.trans hJ h₀ hc)


/-- Typed and **backed** path evidence compiles to a typed state, at the same type.  By recursion
on the typing of the evidence; the relation is a variable of the recursion and is joinability
throughout.  The case of a sealed claim is where backing is used: it gives the seal whose bounds
the claim carries. -/
theorem compile_typed_aux {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} (hΓ : WF Γ) {J : PRel s}
    {P : PEv s} {T : Ty s} (h : PTy J Γ P T) (hJeq : J = Joinable Γ) (hb : P.Backed Ξ) :
    EvTy Γ Ξ (compile P) T := by
  have hJ := Joinable.admissible hΓ
  match h with
  | .var => exact .ret (.loc (.refl _) (.var _) (ResStar.rfl' hΓ _))
  | .sel hP => exact .sel (compile_typed_aux hΓ hP hJeq hb) (Conv.refl hJ _)
  | .fldI hQ hq =>
      exact .fldI (compile_typed_aux hΓ hQ hJeq hb) (by rw [compile_path]; exact hq)
        (Conv.refl hJ _)
  | .sngl hP hQ hq =>
      exact .sngl (compile_typed_aux hΓ hP hJeq hb.1) (compile_typed_aux hΓ hQ hJeq hb.2)
        (by rw [compile_path]; exact hq) (Conv.refl hJ _)
  | .selS hP hQ hq =>
      exact .selS (compile_typed_aux hΓ hP hJeq hb.1) (compile_typed_aux hΓ hQ hJeq hb.2)
        (by rw [compile_path]; exact hq) (Conv.refl hJ _)
  | .fold hP =>
      exact .fold (by rw [compile_path]; exact compile_typed_aux hΓ hP hJeq hb) (Conv.refl hJ _)
  | .unfold hP =>
      exact .unfold (compile_typed_aux hΓ hP hJeq hb) (by rw [compile_path]; exact Conv.refl hJ _)
  | .srefl hP =>
      exact .srefl (compile_typed_aux hΓ hP hJeq hb) (by rw [compile_path]; exact Conv.refl hJ _)
  | .both hP hQ hq =>
      exact .both (compile_typed_aux hΓ hP hJeq hb.1) (compile_typed_aux hΓ hQ hJeq hb.2)
        (by rw [compile_path, compile_path]; exact hq) (Conv.refl hJ _)
  | .cast hP hc => exact .app (compile_typed_aux hΓ hP hJeq hb.1) (hJeq ▸ hc)
  | .conv hP hc => exact (compile_typed_aux hΓ hP hJeq hb).conv hΓ (hJeq ▸ hc)
  | .sld =>
      obtain ⟨m, hm, eL, eU⟩ := hb
      subst eL; subst eU
      exact .sld hm (Conv.refl hJ _)


theorem compile_typed {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} (hΓ : WF Γ) {P : PEv s} {T : Ty s}
    (h : PTy (Joinable Γ) Γ P T) (hb : P.Backed Ξ) : EvTy Γ Ξ (compile P) T :=
  compile_typed_aux hΓ h rfl hb


end CoPDotEvalW

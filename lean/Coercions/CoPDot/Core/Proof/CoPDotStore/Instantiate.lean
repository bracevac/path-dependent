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
import Coercions.CoPDot.Core.Proof.CoPDotStore.Binding
import Coercions.CoPDot.Core.Proof.CoPDotStore.Renaming
import Coercions.CoPDot.Core.Proof.CoPDotStore.Substitution

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotStore/Instantiate.lean` of the frozen GDOT-80 package (sha256 `4dca09da4f83667ce49ccffef849547936150b27e3ed03134ab91e14f7efac97`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotStore.Instantiate` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe4/CoPDotStore/Instantiate.lean` (sha256 `af96034733462dce9e6d8b6dfcd5fa004382ed303e59d466cdc4969b126bf830`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW


/-- The contract of an evidence substitution, with (S1) asked of every variable but `z`. -/
structure SubTypedExcept {s₁ s₂ : Sig} (θ : ESub s₁ s₂) (z : BVar s₁ .var) (J₁ : PRel s₁)
    (Γ₁ : Ctx s₁) (J₂ : PRel s₂) (Γ₂ : Ctx s₂) : Prop where
  /-- (S1), except at `z` -/
  var : ∀ y : BVar s₁ .var, y ≠ z → PTy J₂ Γ₂ (θ.var y) ((Γ₁.lookup y).subst θ.paths)
  /-- (S2), in full -/
  rel : ∀ p q, J₁ p q → J₂ (p.subst θ.paths) (q.subst θ.paths)


/-- The restricted contract under an ordinary binder: the distinguished variable is shifted. -/
theorem SubTypedExcept.lift {s₁ s₂ : Sig} {θ : ESub s₁ s₂} {z : BVar s₁ .var} {J₁ : PRel s₁}
    {Γ₁ : Ctx s₁} {J₂ : PRel s₂} {Γ₂ : Ctx s₂} (h : SubTypedExcept θ z J₁ Γ₁ J₂ Γ₂)
    (S : Ty s₁) :
    SubTypedExcept θ.lift (.there z) J₁.lift (Γ₁.cons S) J₂.lift
      (Γ₂.cons (S.subst θ.paths)) where
  var := by
    intro y hy
    cases y with
    | here =>
        show PTy J₂.lift (Γ₂.cons (S.subst θ.paths)) (.var .here) (S.weaken.subst θ.lift.paths)
        rw [ESub.lift_paths, Ty.weaken_subst_lift]
        exact .var
    | there y =>
        show PTy J₂.lift (Γ₂.cons (S.subst θ.paths)) (θ.var y).weaken
          ((Γ₁.lookup y).weaken.subst θ.lift.paths)
        rw [ESub.lift_paths, Ty.weaken_subst_lift]
        exact (h.var y (fun e => hy (by rw [e]))).weaken (fun _ _ h => h) _
  rel := by
    rw [ESub.lift_paths]
    exact PRel.lift_subst h.rel


/-- The restricted contract under a **self** binder, for the body of `mu`: the distinguished
variable is shifted, and the new self is typed by `P-Var` at its own declared type. -/
theorem SubTypedExcept.liftSelf {s₁ s₂ : Sig} {θ : ESub s₁ s₂} {z : BVar s₁ .var}
    {J₁ : PRel s₁} {Γ₁ : Ctx s₁} {J₂ : PRel s₂} {Γ₂ : Ctx s₂}
    (h : SubTypedExcept θ z J₁ Γ₁ J₂ Γ₂) (T : Ty (s₁,x)) :
    SubTypedExcept θ.lift (.there z) J₁.lift (Γ₁.consSelf T) J₂.lift
      (Γ₂.consSelf (T.subst θ.paths.lift)) where
  var := by
    intro y hy
    cases y with
    | here =>
        show PTy J₂.lift (Γ₂.consSelf (T.subst θ.paths.lift)) (.var .here) (T.subst θ.lift.paths)
        rw [ESub.lift_paths]
        exact .var
    | there y =>
        show PTy J₂.lift (Γ₂.consSelf (T.subst θ.paths.lift)) (θ.var y).weaken
          ((Γ₁.lookup y).weaken.subst θ.lift.paths)
        rw [ESub.lift_paths, Ty.weaken_subst_lift]
        exact (h.var y (fun e => hy (by rw [e]))).rename
          (RenTyped.succSelf (fun _ _ h => h) _ _)
  rel := by
    rw [ESub.lift_paths]
    exact PRel.lift_subst h.rel


mutual
/-- Path evidence that avoids `z`, under the restricted contract. -/
theorem PTy.esubstExcept {s₁ s₂ : Sig} {θ : ESub s₁ s₂} {z : BVar s₁ .var} {J₁ : PRel s₁}
    {Γ₁ : Ctx s₁} {J₂ : PRel s₂} {Γ₂ : Ctx s₂} (hθ : SubTypedExcept θ z J₁ Γ₁ J₂ Γ₂)
    {P : PEv s₁} {T : Ty s₁} (h : PTy J₁ Γ₁ P T) :
    P.Avoids z → PTy J₂ Γ₂ (P.esubst θ) (T.subst θ.paths) := by
  match h with
  | .var => exact fun hz => hθ.var _ hz
  | .sel hP => exact fun hz => .sel (PTy.esubstExcept hθ hP hz)
  | .fldI hQ hq =>
      exact fun hz => .fldI (PTy.esubstExcept hθ hQ hz) (by rw [PEv.path_esubst, hq]; rfl)
  | .sngl hP hQ hq =>
      exact fun hz => .sngl (PTy.esubstExcept hθ hP hz.1) (PTy.esubstExcept hθ hQ hz.2)
        (by rw [PEv.path_esubst, hq])
  | .selS hP hQ hq =>
      exact fun hz => .selS (PTy.esubstExcept hθ hP hz.1) (PTy.esubstExcept hθ hQ hz.2)
        (by rw [PEv.path_esubst, hq]; rfl)
  | .fold hP =>
      intro hz
      have h' := PTy.esubstExcept hθ hP hz
      rw [Ty.substPath_subst, ← PEv.path_esubst] at h'
      exact .fold h'
  | .unfold hP =>
      intro hz
      have h' := PTy.unfold (PTy.esubstExcept hθ hP hz)
      rw [PEv.path_esubst] at h'
      rw [Ty.substPath_subst]
      exact h'
  | .srefl hP =>
      intro hz
      have h' := PTy.srefl (PTy.esubstExcept hθ hP hz)
      rw [PEv.path_esubst] at h'
      exact h'
  | .both hP hQ hq =>
      exact fun hz => .both (PTy.esubstExcept hθ hP hz.1) (PTy.esubstExcept hθ hQ hz.2)
        (by rw [PEv.path_esubst, PEv.path_esubst, hq])
  | .cast hP hc =>
      exact fun hz => .cast (PTy.esubstExcept hθ hP hz.1) (CTy.esubstExcept hθ hc hz.2)
  | .conv hP hc =>
      exact fun hz => .conv (PTy.esubstExcept hθ hP hz) (hc.subst θ.paths hθ.rel)
  | .sld => exact fun _ => .sld
/-- Coercions that avoid `z`, under the restricted contract. -/
theorem CTy.esubstExcept {s₁ s₂ : Sig} {θ : ESub s₁ s₂} {z : BVar s₁ .var} {J₁ : PRel s₁}
    {Γ₁ : Ctx s₁} {J₂ : PRel s₂} {Γ₂ : Ctx s₂} (hθ : SubTypedExcept θ z J₁ Γ₁ J₂ Γ₂)
    {c : Co s₁} {S T : Ty s₁} (h : CTy J₁ Γ₁ c S T) :
    c.Avoids z → CTy J₂ Γ₂ (c.esubst θ) (S.subst θ.paths) (T.subst θ.paths) := by
  match h with
  | .id => exact fun _ => .id
  | .top => exact fun _ => .top
  | .bot => exact fun _ => .bot
  | .seq hc hd =>
      exact fun hz => .seq (CTy.esubstExcept hθ hc hz.1) (CTy.esubstExcept hθ hd hz.2)
  | .case hc hd =>
      exact fun hz => .case (CTy.esubstExcept hθ hc hz.1) (CTy.esubstExcept hθ hd hz.2)
  | .p1 => exact fun _ => .p1
  -- **GDOT-80-R2**: the elimination
  | .unmu => exact fun _ => by
                show CTy _ _ .unmu (Ty.mu (Ty.subst _ θ.paths.lift)) _
                rw [Ty.weaken_subst_lift]; exact .unmu
  | .inl => exact fun _ => .inl
  | .p2 => exact fun _ => .p2
  | .inr => exact fun _ => .inr
  | .pair hc hd =>
      exact fun hz => .pair (CTy.esubstExcept hθ hc hz.1) (CTy.esubstExcept hθ hd hz.2)
  | .fld hc => exact fun hz => .fld (CTy.esubstExcept hθ hc hz)
  | .typ hc hd =>
      exact fun hz => .typ (CTy.esubstExcept hθ hc hz.1) (CTy.esubstExcept hθ hd hz.2)
  | .all hc hd =>
      -- the codomain is typed under the new binder, where the distinguished variable is `there z`
      intro hz
      have hd' := CTy.esubstExcept (hθ.lift _) hd hz.2
      rw [ESub.lift_paths] at hd'
      exact .all (CTy.esubstExcept hθ hc hz.1) hd'
  | .dn hR =>
      intro hz
      have h' := CTy.dn (PTy.esubstExcept hθ hR hz)
      rw [PEv.path_esubst] at h'
      exact h'
  | .sself hR =>
      intro hz
      have h' := CTy.sself (PTy.esubstExcept hθ hR hz)
      rw [PEv.path_esubst] at h'
      exact h'
  | .up hR =>
      intro hz
      have h' := CTy.up (PTy.esubstExcept hθ hR hz)
      rw [PEv.path_esubst] at h'
      exact h'
  | .rp (H := H) hP hQ hq =>
      intro hz
      have h' := CTy.rp (H := H.subst θ.paths.lift) (PTy.esubstExcept hθ hP hz.1)
        (PTy.esubstExcept hθ hQ hz.2) (by rw [PEv.path_esubst, hq])
      rw [PEv.path_esubst] at h'
      rw [Ty.substPath_subst, Ty.substPath_subst]
      exact h'
  | .rq (H := H) hP hQ hq =>
      intro hz
      have h' := CTy.rq (H := H.subst θ.paths.lift) (PTy.esubstExcept hθ hP hz.1)
        (PTy.esubstExcept hθ hQ hz.2) (by rw [PEv.path_esubst, hq])
      rw [PEv.path_esubst] at h'
      rw [Ty.substPath_subst, Ty.substPath_subst]
      exact h'
  | .mu hc hn =>
      -- the body is typed under its own self binder, where the distinguished variable is
      -- `there z`; the body's `NoSelf` is preserved by the lifted substitution
      intro hz
      have hc' := CTy.esubstExcept (hθ.liftSelf _) hc hz
      rw [ESub.lift_paths] at hc'
      exact .mu hc' (noSelf_esubst_lift θ hn)
  | .conv hc hS hT =>
      exact fun hz => .conv (CTy.esubstExcept hθ hc hz) (hS.subst θ.paths hθ.rel)
        (hT.subst θ.paths hθ.rel)
  | .dnS => exact fun _ => .dnS
end

/-- `[z := Q]` satisfies the restricted contract from `(J↑; Γ, z :ˢ X)` to `(J; Γ)`, for a
reflexive `J` and **any** evidence `Q`: no typing of `Q` is asked. -/
theorem SubTypedExcept.one {s : Sig} {J : PRel s} (hJ : ∀ p, J p p) (Γ : Ctx s) (X : Ty (s,x))
    (Q : PEv s) : SubTypedExcept (ESub.one Q) .here J.lift (Γ.consSelf X) J Γ where
  var := by
    intro y hy
    cases y with
    | here => exact absurd rfl hy
    | there y =>
        show PTy J Γ (.var y) ((Γ.lookup y).weaken.subst (ESub.one Q).paths)
        rw [ESub.one_paths]
        have e : (Γ.lookup y).weaken.subst (PathSubst.one Q.path) = Γ.lookup y :=
          PDotU.Ty.weaken_substPath _ Q.path
        rw [e]
        exact .var
  rel := by
    rw [ESub.one_paths]
    intro a b hab
    cases hab with
    | refl => exact hJ _
    | weaken h =>
        rw [Path.subst_one, Path.subst_one, Path.weaken_substPath, Path.weaken_substPath]
        exact h


/-- **Instantiation of a coercion at an arbitrary path.**  `J` reflexive, `Γ` arbitrary, `X`,
`T₁`, `T₂` may mention the self; the path `l` is any path. -/
theorem CTy.inst {s : Sig} {J : PRel s} (hJ : ∀ p, J p p) {Γ : Ctx s} {X T₁ T₂ : Ty (s,x)}
    {c : Co (s,x)} (hc : NoSelf c) (h : CTy J.lift (Γ.consSelf X) c T₁ T₂) (l : Path s) :
    CTy J Γ (c.inst l) (T₁.substPath l) (T₂.substPath l) := by
  have h' := CTy.esubstExcept (SubTypedExcept.one hJ Γ X (ofPath l)) h hc
  rw [one_ofPath_paths] at h'
  exact h'


end CoPDotStoreW

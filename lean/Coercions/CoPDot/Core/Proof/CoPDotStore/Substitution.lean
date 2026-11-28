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

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotStore/Substitution.lean` of the frozen GDOT-80 package (sha256 `44e9b4e7d20680ee7cc2ccdf948e138259b7eb493f20bad27c96aefc09ce64d9`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotStore.Substitution` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe4/CoPDotStore/Substitution.lean` (sha256 `ebc0976be5595a53128d8044d2829ed501932d3e446f2cbac79c3e8592861fbe`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW


/-- Weakening past a self binder, into a relation that contains the lift. -/
theorem RenTyped.succSelf {s : Sig} {J : PRel s} {J' : PRel (s,x)}
    (hJ : ∀ p q, J.lift p q → J' p q) (Γ : Ctx s) (T : Ty (s,x)) :
    RenTyped Rename.succ J Γ J' (Γ.consSelf T) where
  var := fun _ => rfl
  rel := fun _ _ h => hJ _ _ (.weaken h)


/-- The contract of an evidence substitution from `(J₁; Γ₁)` to `(J₂; Γ₂)`. -/
structure SubTyped {s₁ s₂ : Sig} (θ : ESub s₁ s₂) (J₁ : PRel s₁) (Γ₁ : Ctx s₁)
    (J₂ : PRel s₂) (Γ₂ : Ctx s₂) : Prop where
  /-- (S1) -/
  var : ∀ y : BVar s₁ .var, PTy J₂ Γ₂ (θ.var y) ((Γ₁.lookup y).subst θ.paths)
  /-- (S2) -/
  rel : ∀ p q, J₁ p q → J₂ (p.subst θ.paths) (q.subst θ.paths)


namespace SubTyped


/-- The contract under an ordinary binder. -/
theorem lift {s₁ s₂ : Sig} {θ : ESub s₁ s₂} {J₁ : PRel s₁} {Γ₁ : Ctx s₁} {J₂ : PRel s₂}
    {Γ₂ : Ctx s₂} (h : SubTyped θ J₁ Γ₁ J₂ Γ₂) (S : Ty s₁) :
    SubTyped θ.lift J₁.lift (Γ₁.cons S) J₂.lift (Γ₂.cons (S.subst θ.paths)) where
  var := by
    intro y
    cases y with
    | here =>
        show PTy J₂.lift (Γ₂.cons (S.subst θ.paths)) (.var .here) (S.weaken.subst θ.lift.paths)
        rw [ESub.lift_paths, Ty.weaken_subst_lift]
        exact .var
    | there y =>
        show PTy J₂.lift (Γ₂.cons (S.subst θ.paths)) (θ.var y).weaken
          ((Γ₁.lookup y).weaken.subst θ.lift.paths)
        rw [ESub.lift_paths, Ty.weaken_subst_lift]
        exact (h.var y).weaken (fun _ _ h => h) _
  rel := by
    rw [ESub.lift_paths]
    exact PRel.lift_subst h.rel


/-- The contract under a self binder. -/
theorem liftSelf {s₁ s₂ : Sig} {θ : ESub s₁ s₂} {J₁ : PRel s₁} {Γ₁ : Ctx s₁} {J₂ : PRel s₂}
    {Γ₂ : Ctx s₂} (h : SubTyped θ J₁ Γ₁ J₂ Γ₂) (T : Ty (s₁,x)) :
    SubTyped θ.lift J₁.lift (Γ₁.consSelf T) J₂.lift (Γ₂.consSelf (T.subst θ.paths.lift)) where
  var := by
    intro y
    cases y with
    | here =>
        show PTy J₂.lift (Γ₂.consSelf (T.subst θ.paths.lift)) (.var .here) (T.subst θ.lift.paths)
        rw [ESub.lift_paths]
        exact .var
    | there y =>
        show PTy J₂.lift (Γ₂.consSelf (T.subst θ.paths.lift)) (θ.var y).weaken
          ((Γ₁.lookup y).weaken.subst θ.lift.paths)
        rw [ESub.lift_paths, Ty.weaken_subst_lift]
        exact (h.var y).rename (RenTyped.succSelf (fun _ _ h => h) _ _)
  rel := by
    rw [ESub.lift_paths]
    exact PRel.lift_subst h.rel


end SubTyped


mutual
theorem _root_.CoPDotAnnW.PTy.esubst {s₁ s₂ : Sig} {θ : ESub s₁ s₂} {J₁ : PRel s₁} {Γ₁ : Ctx s₁}
    {J₂ : PRel s₂} {Γ₂ : Ctx s₂} (hθ : SubTyped θ J₁ Γ₁ J₂ Γ₂) {P : PEv s₁} {T : Ty s₁}
    (h : PTy J₁ Γ₁ P T) : PTy J₂ Γ₂ (P.esubst θ) (T.subst θ.paths) := by
  match h with
  | .var => exact hθ.var _
  | .sel hP => exact .sel (hP.esubst hθ)
  | .fldI hQ hq => exact .fldI (hQ.esubst hθ) (by rw [PEv.path_esubst, hq]; rfl)
  | .sngl hP hQ hq => exact .sngl (hP.esubst hθ) (hQ.esubst hθ) (by rw [PEv.path_esubst, hq])
  | .selS hP hQ hq =>
      exact .selS (hP.esubst hθ) (hQ.esubst hθ) (by rw [PEv.path_esubst, hq]; rfl)
  | .fold hP =>
      have h' := hP.esubst hθ
      rw [Ty.substPath_subst, ← PEv.path_esubst] at h'
      exact .fold h'
  | .unfold hP =>
      have h' := PTy.unfold (hP.esubst hθ)
      rw [PEv.path_esubst] at h'
      rw [Ty.substPath_subst]
      exact h'
  | .srefl hP =>
      have h' := PTy.srefl (hP.esubst hθ)
      rw [PEv.path_esubst] at h'
      exact h'
  | .both hP hQ hq =>
      exact .both (hP.esubst hθ) (hQ.esubst hθ) (by rw [PEv.path_esubst, PEv.path_esubst, hq])
  | .cast hP hc => exact .cast (hP.esubst hθ) (hc.esubst hθ)
  | .conv hP hc => exact .conv (hP.esubst hθ) (hc.subst θ.paths hθ.rel)
  | .sld => exact .sld
theorem _root_.CoPDotAnnW.CTy.esubst {s₁ s₂ : Sig} {θ : ESub s₁ s₂} {J₁ : PRel s₁} {Γ₁ : Ctx s₁}
    {J₂ : PRel s₂} {Γ₂ : Ctx s₂} (hθ : SubTyped θ J₁ Γ₁ J₂ Γ₂) {c : Co s₁} {S T : Ty s₁}
    (h : CTy J₁ Γ₁ c S T) : CTy J₂ Γ₂ (c.esubst θ) (S.subst θ.paths) (T.subst θ.paths) := by
  match h with
  | .id => exact .id
  | .top => exact .top
  | .bot => exact .bot
  | .seq hc hd => exact .seq (hc.esubst hθ) (hd.esubst hθ)
  | .case hc hd => exact .case (hc.esubst hθ) (hd.esubst hθ)
  | .p1 => exact .p1
  | .unmu =>  -- **GDOT-80-R2**
      show CTy _ _ .unmu (Ty.mu (Ty.subst _ θ.paths.lift)) _
      rw [Ty.weaken_subst_lift]; exact .unmu
  | .inl => exact .inl
  | .p2 => exact .p2
  | .inr => exact .inr
  | .pair hc hd => exact .pair (hc.esubst hθ) (hd.esubst hθ)
  | .fld hc => exact .fld (hc.esubst hθ)
  | .typ hc hd => exact .typ (hc.esubst hθ) (hd.esubst hθ)
  | .all hc hd =>
      have hd' := hd.esubst (hθ.lift _)
      rw [ESub.lift_paths] at hd'
      exact .all (hc.esubst hθ) hd'
  | .dn hR =>
      have h' := CTy.dn (hR.esubst hθ)
      rw [PEv.path_esubst] at h'
      exact h'
  | .sself hR =>
      have h' := CTy.sself (hR.esubst hθ)
      rw [PEv.path_esubst] at h'
      exact h'
  | .up hR =>
      have h' := CTy.up (hR.esubst hθ)
      rw [PEv.path_esubst] at h'
      exact h'
  | .rp (H := H) hP hQ hq =>
      have h' := CTy.rp (H := H.subst θ.paths.lift) (hP.esubst hθ) (hQ.esubst hθ)
        (by rw [PEv.path_esubst, hq])
      rw [PEv.path_esubst] at h'
      rw [Ty.substPath_subst, Ty.substPath_subst]
      exact h'
  | .rq (H := H) hP hQ hq =>
      have h' := CTy.rq (H := H.subst θ.paths.lift) (hP.esubst hθ) (hQ.esubst hθ)
        (by rw [PEv.path_esubst, hq])
      rw [PEv.path_esubst] at h'
      rw [Ty.substPath_subst, Ty.substPath_subst]
      exact h'
  | .mu hc hn =>
      -- the body, under the self binder; `NoSelf` is preserved by the lifted substitution
      have hc' := hc.esubst (hθ.liftSelf _)
      rw [ESub.lift_paths] at hc'
      exact .mu hc' (noSelf_esubst_lift θ hn)
  | .conv hc hS hT =>
      exact .conv (hc.esubst hθ) (hS.subst θ.paths hθ.rel) (hT.subst θ.paths hθ.rel)
  | .dnS => exact .dnS
end

mutual
/-- **Typing of metadata under a typed substitution.** -/
theorem _root_.NestedStoreW.MetaTy.esubst : ∀ {s₁ s₂ : Sig} (M : NestedStoreW.Meta s₁)
    {J₁ : PRel s₁} {Γ₁ : Ctx s₁} {J₂ : PRel s₂} {Γ₂ : Ctx s₂} {T : Ty (s₁,x)}
    {ds : ADefs (s₁,x)} {θ : ESub s₁ s₂}, SubTyped θ J₁ Γ₁ J₂ Γ₂ →
      NestedStoreW.MetaTy J₁ Γ₁ T ds M →
      NestedStoreW.MetaTy J₂ Γ₂ (T.subst θ.paths.lift) (ds.esubst θ.lift)
        (NestedStoreW.Meta.esubst θ M)
  | _, _, .node ss kids, _, _, _, _, T, _, θ, hθ, h => by
      cases h with
      | node hss hks =>
          refine .node ?_ (NestedStoreW.MetasTy.esubst kids (hθ.liftSelf T) hks)
          intro e' he'
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
          exact ⟨(hss e he).1.esubst (hθ.liftSelf T), (hss e he).2.esubst (hθ.liftSelf T)⟩
theorem _root_.NestedStoreW.MetasTy.esubst : ∀ {t₁ t₂ : Sig} (ks : NestedStoreW.Metas t₁)
    {J₁ : PRel t₁} {Γ₁ : Ctx t₁} {J₂ : PRel t₂} {Γ₂ : Ctx t₂} {ds : ADefs t₁} {θ : ESub t₁ t₂},
    SubTyped θ J₁ Γ₁ J₂ Γ₂ → NestedStoreW.MetasTy J₁ Γ₁ ds ks →
      NestedStoreW.MetasTy J₂ Γ₂ (ds.esubst θ) (NestedStoreW.Metas.esubst θ ks)
  | _, _, .nil, _, _, _, _, _, _, _, _ => .nil
  | _, _, .cons ks b M, _, _, _, _, ds, θ, hθ, h => by
      cases h with
      | @cons _ _ _ _ _ _ _ T' ds' P hks hg hM =>
          refine .cons (T' := T'.subst θ.paths.lift) (ds' := ds'.esubst θ.lift) (P := P.esubst θ)
            (NestedStoreW.MetasTy.esubst ks hθ hks) ?_ (NestedStoreW.MetaTy.esubst M hθ hM)
          rw [ADefs.get?_esubst, hg]
          rfl
end

mutual
theorem _root_.CoPDotAnnW.TTy.esubst {s₁ s₂ : Sig} {θ : ESub s₁ s₂} {J₁ : PRel s₁} {Γ₁ : Ctx s₁}
    {J₂ : PRel s₂} {Γ₂ : Ctx s₂} (hθ : SubTyped θ J₁ Γ₁ J₂ Γ₂) {t : ATm s₁} {T : Ty s₁}
    (h : TTy J₁ Γ₁ t T) : TTy J₂ Γ₂ (t.esubst θ) (T.subst θ.paths) := by
  match h with
  | .path hP hp => exact .path (hP.esubst hθ) (by rw [PEv.path_esubst, hp])
  | .app hP hp hQ hq =>
      have h' := TTy.app (hP.esubst hθ) (by rw [PEv.path_esubst, hp]) (hQ.esubst hθ)
        (by rw [PEv.path_esubst, hq])
      rw [Ty.substPath_subst]
      exact h'
  | .lett ht hu =>
      have hu' := hu.esubst (hθ.lift _)
      rw [ESub.lift_paths, Ty.weaken_subst_lift] at hu'
      exact .lett (ht.esubst hθ) hu'
  | .val hv hc => exact .val (hv.esubst hθ) (hc.esubst hθ)
  | .cast ht hc => exact .cast (ht.esubst hθ) (hc.esubst hθ)
  | .valS (T := T) hv hM hQ hq =>
      -- GDOT-15: the metadata are substituted under the self binders of their tree
      -- GDOT-20: the certificate is substituted under the allocation variable
      have hQ' := hQ.esubst (hθ.lift (.mu T))
      rw [ESub.lift_paths, Ty.weaken_subst_lift] at hQ'
      exact .valS (hv.esubst hθ) (NestedStoreW.MetaTy.esubst _ hθ hM) hQ'
        (by rw [PEv.path_esubst, hq]; rfl)
theorem _root_.CoPDotAnnW.VTy.esubst {s₁ s₂ : Sig} {θ : ESub s₁ s₂} {J₁ : PRel s₁} {Γ₁ : Ctx s₁}
    {J₂ : PRel s₂} {Γ₂ : Ctx s₂} (hθ : SubTyped θ J₁ Γ₁ J₂ Γ₂) {v : AVal s₁} {T : Ty s₁}
    (h : VTy J₁ Γ₁ v T) : VTy J₂ Γ₂ (v.esubst θ) (T.subst θ.paths) := by
  match h with
  | .lam ht =>
      have ht' := ht.esubst (hθ.lift _)
      rw [ESub.lift_paths] at ht'
      exact .lam ht'
  | .new hds =>
      have hds' := hds.esubst (hθ.liftSelf _)
      rw [ESub.lift_paths] at hds'
      exact .new hds'
theorem _root_.CoPDotAnnW.DTy.esubst {s₁ s₂ : Sig} {θ : ESub s₁ s₂} {J₁ : PRel s₁} {Γ₁ : Ctx s₁}
    {J₂ : PRel s₂} {Γ₂ : Ctx s₂} (hθ : SubTyped θ J₁ Γ₁ J₂ Γ₂) {r : Path s₁} {d : ADef s₁}
    {D : Dec s₁} (h : DTy J₁ Γ₁ r d D) :
    DTy J₂ Γ₂ (r.subst θ.paths) (d.esubst θ) (D.subst θ.paths) := by
  match h with
  | .typ => exact .typ
  | .lam hv hc => exact .lam (hv.esubst hθ) (hc.esubst hθ)
  | .new ht hP hp hds =>
      -- the typed opened premise, substituted, is the opening of the substituted stored body
      have hds' := hds.esubst hθ
      rw [ADefs.esubst_one_esubst, Ty.substPath_subst] at hds'
      exact .new (tight_mu_subst ht _) (hP.esubst hθ) (by rw [PEv.path_esubst, hp]; rfl) hds'
  | .path hQ hq => exact .path (hQ.esubst hθ) (by rw [PEv.path_esubst, hq])
theorem _root_.CoPDotAnnW.DsTy.esubst {s₁ s₂ : Sig} {θ : ESub s₁ s₂} {J₁ : PRel s₁}
    {Γ₁ : Ctx s₁} {J₂ : PRel s₂} {Γ₂ : Ctx s₂} (hθ : SubTyped θ J₁ Γ₁ J₂ Γ₂) {r : Path s₁}
    {ds : ADefs s₁} {T : Ty s₁} (h : DsTy J₁ Γ₁ r ds T) :
    DsTy J₂ Γ₂ (r.subst θ.paths) (ds.esubst θ) (T.subst θ.paths) := by
  match h with
  | .nil => exact .nil
  | .one hd => exact .one (hd.esubst hθ)
  | .cons hds hd hn =>
      refine .cons (hds.esubst hθ) (hd.esubst hθ) ?_
      rw [ADefs.erase_esubst, ADef.erase_esubst, Def.label_subst]
      exact Defs.hasnt_subst hn _
end

end CoPDotStoreW

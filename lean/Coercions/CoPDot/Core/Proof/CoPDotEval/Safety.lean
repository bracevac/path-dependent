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

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotEval/Safety.lean` of the frozen GDOT-80 package (sha256 `7cf67c9df1302a55fd79c56d6849bea00b11d8dd79c5cec187d1e35b1304541f`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotEval.Safety` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe3/CoPDotEval/Safety.lean` (sha256 `3aa8778c5cddd3de76c098ea37984b922f3375f3044f9d20fe39cf585aed901b`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotEvalW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv Head)

open CoPDotAnnW (PEv Co PTy CTy)

/-- Preservation, with the subject path. -/
theorem Step.preservation {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} (hΓ : WF Γ) (hI : SealInv Γ Ξ)
    {e e' : St s} (hs : Step Γ Ξ e e') :
    ∀ {T : Ty s}, EvTy Γ Ξ e T → e.Backed Ξ → EvTy Γ Ξ e' T ∧ e'.path = e.path := by
  have hJ := Joinable.admissible hΓ
  induction hs with
  | sel_c _ ih =>
      intro T h hb
      cases h with
      | sel he hc =>
          obtain ⟨he', hp⟩ := ih he hb
          exact ⟨.sel he' hc, by simp only [St.path, hp]⟩
  | fldI_c _ ih =>
      intro T h hb
      cases h with
      | fldI he hpath hc =>
          obtain ⟨he', hp⟩ := ih he hb
          exact ⟨.fldI he' (hp.trans hpath) hc, rfl⟩
  | sngl_l _ ih =>
      intro T h hb
      cases h with
      | sngl he hf hq hc =>
          obtain ⟨he', hp⟩ := ih he hb.1
          exact ⟨.sngl he' hf hq hc, hp⟩
  | sngl_r _ ih =>
      intro T h hb
      cases h with
      | sngl he hf hq hc =>
          obtain ⟨hf', hp⟩ := ih hf hb.2
          exact ⟨.sngl he hf' (hp.trans hq) hc, rfl⟩
  | selS_l _ ih =>
      intro T h hb
      cases h with
      | selS he hf hq hc =>
          obtain ⟨he', hp⟩ := ih he hb.1
          exact ⟨.selS he' hf hq hc, by simp only [St.path, hp]⟩
  | selS_r _ ih =>
      intro T h hb
      cases h with
      | selS he hf hq hc =>
          obtain ⟨hf', hp⟩ := ih hf hb.2
          exact ⟨.selS he hf' (hp.trans hq) hc, rfl⟩
  | fold_c _ ih =>
      intro T h hb
      cases h with
      | fold he hc =>
          obtain ⟨he', hp⟩ := ih he hb
          exact ⟨.fold (by rw [hp]; exact he') hc, hp⟩
  | unfold_c _ ih =>
      intro T h hb
      cases h with
      | unfold he hc =>
          obtain ⟨he', hp⟩ := ih he hb
          exact ⟨.unfold he' (by rw [hp]; exact hc), hp⟩
  | both_l _ ih =>
      intro T h hb
      cases h with
      | both he hf hfe hc =>
          obtain ⟨he', hp⟩ := ih he hb.1
          exact ⟨.both he' hf (hfe.trans hp.symm) hc, hp⟩
  | both_r _ ih =>
      intro T h hb
      cases h with
      | both he hf hfe hc =>
          obtain ⟨hf', hp⟩ := ih hf hb.2
          exact ⟨.both he hf' (hp.trans hfe) hc, rfl⟩
  | app_c _ ih =>
      intro T h hb
      cases h with
      | app he hc =>
          obtain ⟨he', hp⟩ := ih he hb.1
          exact ⟨.app he' hc, hp⟩
  | dn_l _ ih =>
      intro T h hb
      cases h with
      | dn he hf hc =>
          obtain ⟨he', hp⟩ := ih he hb.1
          exact ⟨.dn he' hf hc, hp⟩
  | dn_r _ ih =>
      intro T h hb
      cases h with
      | dn he hf hc =>
          obtain ⟨hf', hp⟩ := ih hf hb.2
          exact ⟨.dn he hf' (by rw [hp]; exact hc), rfl⟩
  | up_l _ ih =>
      intro T h hb
      cases h with
      | up he hf hc =>
          obtain ⟨he', hp⟩ := ih he hb.1
          exact ⟨.up he' hf hc, hp⟩
  | up_r _ ih =>
      intro T h hb
      cases h with
      | up he hf hc =>
          obtain ⟨hf', hp⟩ := ih hf hb.2
          exact ⟨.up (by rw [hp]; exact he) hf' hc, rfl⟩
  | rp_l _ ih =>
      intro T h hb
      cases h with
      | rp he hf hc =>
          obtain ⟨he', hp⟩ := ih he hb.1
          exact ⟨.rp he' hf hc, hp⟩
  | rp_r _ ih =>
      intro T h hb
      cases h with
      | rp he hf hc =>
          obtain ⟨hf', hp⟩ := ih hf hb.2
          exact ⟨.rp (by rw [hp]; exact he) hf' hc, rfl⟩
  | rq_l _ ih =>
      intro T h hb
      cases h with
      | rq he hf hc =>
          obtain ⟨he', hp⟩ := ih he hb.1
          exact ⟨.rq he' hf hc, hp⟩
  | rq_r _ ih =>
      intro T h hb
      cases h with
      | rq he hf hc =>
          obtain ⟨hf', hp⟩ := ih hf hb.2
          exact ⟨.rq he hf' (by rw [hp]; exact hc), rfl⟩
  | sel_bare =>
      intro T h hb
      cases h with
      | sel he hc =>
          cases he with
          | ret hw =>
              rcases VwTy.canon_fld hΓ hw with
                ⟨p', l, R, X, e, hs, hl, hcomp, hX⟩ | ⟨c, w', S₀, e, _, _⟩ |
                ⟨p', w', T', e, _, _, _⟩
              · cases e
                have hTX : Conv (Joinable Γ) T X := Conv.trans hJ (Conv.symm hJ hc) hX
                rcases hl.field hΓ hcomp with ⟨q, eX, hstep⟩ | ⟨_, hloc⟩
                · -- the field is a path field: the selection is an alias of its target
                  subst eX
                  exact ⟨.ret (.sngl (.refl hTX)
                    (Joinable.of_steps ((hs.sel _).trans (.single hstep)))
                    (.sel (Reaches.live hΓ _ ⟨hs, hl⟩) (Reaches.fieldOK hΓ ⟨hs, hl⟩ hcomp))),
                    rfl⟩
                · -- the field holds a value: the selection reaches its location
                  exact ⟨.ret (.loc (hs.sel _) hloc (.refl hTX)), rfl⟩
              · cases e
              · cases e
  | sel_fld =>
      intro T h hb
      cases h with
      | sel he hc =>
          cases he with
          | ret hw =>
              rcases VwTy.canon_fld hΓ hw with
                ⟨p', l, R, X, e, _, _, _, _⟩ | ⟨c', w', S₀, e, hw', hc'⟩ |
                ⟨p', w', T', e, _, _, _⟩
              · cases e
              · cases e
                exact ⟨.app (.sel (.ret hw') (Conv.refl hJ _)) (.conv hc' (Conv.refl hJ _) hc),
                  rfl⟩
              · cases e
  | sel_fldI _ =>
      intro T h hb
      cases h with
      | sel he hc =>
          cases he with
          | ret hw =>
              rcases VwTy.canon_fld hΓ hw with
                ⟨p', l, R, X, e, _, _, _, _⟩ | ⟨c', w', S₀, e, _, _⟩ |
                ⟨p', w', T', e, hw', he', hT'⟩
              · cases e
              · cases e
              · cases e
                exact ⟨.ret (hw'.conv hΓ (Conv.trans hJ (Conv.symm hJ hc) hT')), he'⟩
  | fldI_ret =>
      intro T h hb
      cases h with
      | fldI he hpath hc =>
          cases he with
          | ret hw => exact ⟨.ret (.fldI hw hpath (.refl (Conv.symm hJ hc))), rfl⟩
  | sngl_ret =>
      intro T h hb
      cases h with
      | sngl he hf hq hc =>
          cases he with
          | ret hw₁ =>
              cases hf with
              | ret hw₂ =>
                  obtain ⟨p', e, hj, hlive⟩ := VwTy.canon_sngl hΓ hw₁
                  cases e
                  subst hq
                  exact ⟨.ret ((hw₂.repath hΓ _ hj hlive).conv hΓ (Conv.symm hJ hc)),
                    View.repath_path _ _⟩
  | selS_ret =>
      intro T h hb
      cases h with
      | selS he hf hq hc =>
          cases he with
          | ret hw₁ =>
              cases hf with
              | ret hw₂ =>
                  obtain ⟨p', e, hj, hlive⟩ := VwTy.canon_sngl hΓ hw₁
                  cases e
                  have hl₂ := VwTy.live hΓ hw₂
                  have hq' := hq
                  simp only [St.path] at hq'
                  rw [hq'] at hl₂
                  exact ⟨.ret (.sngl (.refl (Conv.symm hJ hc)) (hJ.sel _ hj)
                    (.sel hlive (FieldOK.of_join hΓ hj hl₂.sel_inv.2))), rfl⟩
  | fold_ret =>
      intro T h hb
      cases h with
      | fold he hc =>
          cases he with
          | ret hw => exact ⟨.ret ((hw.back hΓ .mu).conv hΓ (Conv.symm hJ hc)), rfl⟩
  | unfold_ret =>
      intro T h hb
      cases h with
      | unfold he hc =>
          cases he with
          | ret hw => exact ⟨.ret ((hw.fwd_mu hΓ).conv hΓ (Conv.symm hJ hc)), rfl⟩
  | both_ret =>
      intro T h hb
      cases h with
      | both he hf hfe hc =>
          cases he with
          | ret hw₁ =>
              cases hf with
              | ret hw₂ => exact ⟨.ret (.both hw₁ hw₂ hfe (.refl (Conv.symm hJ hc))), rfl⟩
  | app_id =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw => exact ⟨.ret (hw.conv hΓ (Conv.symm hJ (inv_id hJ hc))), rfl⟩
  | app_unmu =>  -- **GDOT-80-R2**
      -- **GDOT-80-R2**: the view is kept; a view at `μ(z. X↑)` is a view at `X` (`VwTy.unmu`)
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨X, hS, hT⟩ := inv_unmu hJ hc
              exact ⟨.ret ((VwTy.unmu hΓ (hw.conv hΓ (Conv.symm hJ hS))).conv hΓ
                (Conv.symm hJ hT)), rfl⟩
  | app_top =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              exact ⟨.ret (.top hw (.refl (Conv.symm hJ (inv_top hJ hc)))), rfl⟩
  | app_seq =>
      intro T h hb
      cases h with
      | app he hc =>
          obtain ⟨M, h₁, h₂⟩ := inv_seq hJ hc
          exact ⟨.app (.app he h₁) h₂, rfl⟩
  | app_p1_pair =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨T', U', hS, hT⟩ := inv_p1 hJ hc
              rcases VwTy.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS)) with
                ⟨p', e, _, _⟩ | ⟨c', d', w', S', e, hw', hc₁, _⟩ | ⟨w₁, w₂, e, _, _, _⟩
              · cases e
              · cases e
                exact ⟨.app (.ret hw') (.conv hc₁ (Conv.refl hJ _) hT), rfl⟩
              · cases e
  | app_p2_pair =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨T', U', hS, hT⟩ := inv_p2 hJ hc
              rcases VwTy.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS)) with
                ⟨p', e, _, _⟩ | ⟨c', d', w', S', e, hw', _, hc₂⟩ | ⟨w₁, w₂, e, _, _, _⟩
              · cases e
              · cases e
                exact ⟨.app (.ret hw') (.conv hc₂ (Conv.refl hJ _) hT), rfl⟩
              · cases e
  | app_p1_both =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨T', U', hS, hT⟩ := inv_p1 hJ hc
              rcases VwTy.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS)) with
                ⟨p', e, _, _⟩ | ⟨c', d', w', S', e, _, _, _⟩ | ⟨w₁, w₂, e, h₁, _, _⟩
              · cases e
              · cases e
              · cases e
                exact ⟨.ret (h₁.conv hΓ (Conv.symm hJ hT)), rfl⟩
  | app_p2_both _ =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨T', U', hS, hT⟩ := inv_p2 hJ hc
              rcases VwTy.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS)) with
                ⟨p', e, _, _⟩ | ⟨c', d', w', S', e, _, _, _⟩ | ⟨w₁, w₂, e, _, h₂, hpe⟩
              · cases e
              · cases e
              · cases e
                exact ⟨.ret (h₂.conv hΓ (Conv.symm hJ hT)), hpe⟩
  | app_p1_bare =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨T', U', hS, hT⟩ := inv_p1 hJ hc
              rcases VwTy.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS)) with
                ⟨p', e, h₁, _⟩ | ⟨c', d', w', S', e, _, _, _⟩ | ⟨w₁, w₂, e, _, _, _⟩
              · cases e
                exact ⟨.ret (h₁.conv hΓ (Conv.symm hJ hT)), rfl⟩
              · cases e
              · cases e
  | app_p2_bare =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨T', U', hS, hT⟩ := inv_p2 hJ hc
              rcases VwTy.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS)) with
                ⟨p', e, _, h₂⟩ | ⟨c', d', w', S', e, _, _, _⟩ | ⟨w₁, w₂, e, _, _, _⟩
              · cases e
                exact ⟨.ret (h₂.conv hΓ (Conv.symm hJ hT)), rfl⟩
              · cases e
              · cases e
  | app_pair =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw => exact ⟨.ret (.wrap hw hc (ResStar.rfl' hΓ _)), rfl⟩
  | app_fld =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw => exact ⟨.ret (.wrap hw hc (ResStar.rfl' hΓ _)), rfl⟩
  | app_typ =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw => exact ⟨.ret (.wrap hw hc (ResStar.rfl' hΓ _)), rfl⟩
  | app_all =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw => exact ⟨.ret (.wrap hw hc (ResStar.rfl' hΓ _)), rfl⟩
  | app_dn =>
      intro T h hb
      cases h with
      | app he hc =>
          obtain ⟨S₀, T₀, hR, hS, hT⟩ := inv_dn hJ hc
          exact ⟨.dn (he.conv hΓ hS) (compile_typed hΓ hR hb.2) (by rw [compile_path]; exact hT),
            rfl⟩
  | app_up =>
      intro T h hb
      cases h with
      | app he hc =>
          obtain ⟨S₀, T₀, hR, hS, hT⟩ := inv_up hJ hc
          exact ⟨.up (by rw [compile_path]; exact he.conv hΓ hS) (compile_typed hΓ hR hb.2) hT,
            rfl⟩
  | dn_typ =>
      intro T h hb
      cases h with
      | dn he hf hc =>
          cases hf with
          | ret hw₂ =>
              rcases VwTy.canon_typ hΓ hw₂ with
                ⟨p', l, R, V, e, _, _, _, _, _⟩ | ⟨c', d', w'', S₁, T₁, e, hw'', hc₁, _⟩
              · cases e
              · cases e
                exact ⟨.dn (.app he hc₁) (.ret hw'') hc, rfl⟩
  | dn_bare =>
      intro T h hb
      cases h with
      | dn he hf hc =>
          cases he with
          | ret hw =>
              cases hf with
              | ret hw₂ =>
                  rcases VwTy.canon_typ hΓ hw₂ with
                    ⟨p', l, R, V, e, hs, hl, hcomp, hS, _⟩ | ⟨c', d', w'', S₁, T₁, e, _, _, _⟩
                  · cases e
                    -- the lower bound converts to the member's definition, which `r.A` resolves to
                    exact ⟨.ret (((hw.conv hΓ (Conv.symm hJ hS)).back hΓ (.sel hs hl hcomp)).conv hΓ
                      (Conv.symm hJ hc)), rfl⟩
                  · cases e
  | up_typ =>
      intro T h hb
      cases h with
      | up he hf hc =>
          cases hf with
          | ret hw₂ =>
              rcases VwTy.canon_typ hΓ hw₂ with
                ⟨p', l, R, V, e, _, _, _, _, _⟩ | ⟨c', d', w'', S₁, T₁, e, hw'', _, hc₂⟩
              · cases e
              · cases e
                exact ⟨.app (.up he (.ret hw'') (Conv.refl hJ _)) (.conv hc₂ (Conv.refl hJ _) hc),
                  rfl⟩
  | up_bare hn =>
      intro T h hb
      cases h with
      | up he hf hc =>
          cases he with
          | ret hw =>
              cases hf with
              | ret hw₂ =>
                  rcases VwTy.canon_typ hΓ hw₂ with
                    ⟨p', l, R, V, e, hs, hl, hcomp, _, hU⟩ | ⟨c', d', w'', S₁, T₁, e, _, _, _⟩
                  · cases e
                    -- `r.A` resolves to the member's definition, which converts to the upper
                    -- bound.  The subject is not a suspension at `A`, so the resolution is a
                    -- retyping (`VwTy.fwd'`)
                    rcases hw.fwd' hΓ (.sel hs hl hcomp) with hw' | ⟨y, A', w₀, e', hcv⟩
                    · exact ⟨.ret (hw'.conv hΓ (Conv.trans hJ (Conv.symm hJ hc) hU)), rfl⟩
                    · obtain ⟨eA, _⟩ := hcv.sel_inv
                      subst eA
                      exact absurd e' (hn y w₀)
                  · cases e
  | app_rp =>
      intro T h hb
      cases h with
      | app he hc =>
          obtain ⟨q, U, hP, _, _, hS, hT⟩ := inv_rp hJ hc
          exact ⟨.rp (by rw [compile_path]; exact he.conv hΓ hS) (compile_typed hΓ hP hb.2.1) hT,
            rfl⟩
  | app_rq =>
      intro T h hb
      cases h with
      | app he hc =>
          obtain ⟨q, U, hP, _, _, hS, hT⟩ := inv_rq hJ hc
          exact ⟨.rq (he.conv hΓ hS) (compile_typed hΓ hP hb.2.1) (by rw [compile_path]; exact hT),
            rfl⟩
  | @app_mu w c hn =>
      intro T h hb
      cases h with
      | app he hc =>
          -- Inversion under conversion: the source is `μ T₁` and the target `μ T₂` up to
          -- conversion, and the body is typed under the self at `T₁`, at the lifted lookup
          -- relation.  The view at `μ T₁` is a view at `T₁⟨w.path⟩`; the body, instantiated at
          -- that path by the instantiation lemma, is a coercion at the lookup relation itself.
          obtain ⟨T₁, T₂, hS, hT, _, hbody⟩ := inv_mu hJ hc
          have hu : EvTy Γ Ξ (.unfold (.ret w)) (T₁.substPath w.path) :=
            .unfold (he.conv hΓ hS) (Conv.refl hJ _)
          exact ⟨.fold (.app hu (CoPDotStoreW.CTy.inst hJ.refl hn hbody w.path)) hT, rfl⟩
  | rp_ret =>
      intro T h hb
      cases h with
      | rp he hf hc =>
          cases he with
          | ret hw =>
              cases hf with
              | ret hw' =>
                  obtain ⟨p', e, hj, _⟩ := VwTy.canon_sngl hΓ hw'
                  cases e
                  -- the two instances of the hole are convertible, by alias soundness
                  exact ⟨.ret (hw.conv hΓ (Conv.symm hJ
                    (Conv.trans hJ (Conv.open hJ (Conv.refl_lift _) hj) hc))), rfl⟩
  | rq_ret =>
      intro T h hb
      cases h with
      | rq he hf hc =>
          cases he with
          | ret hw =>
              cases hf with
              | ret hw' =>
                  obtain ⟨p', e, hj, _⟩ := VwTy.canon_sngl hΓ hw'
                  cases e
                  exact ⟨.ret (hw.conv hΓ (Conv.trans hJ (Conv.symm hJ hc)
                    (Conv.open hJ (Conv.refl_lift _) hj))), rfl⟩
  | @up_force l₀ A w₀ r m hs hm =>
      -- **Forcing.**  The path of the evidence leads to the anchor `l₀`, which the invariant
      -- says is a literal location; lookup reaches one location (`Reaches.unique`), so the
      -- location of the evidence is `l₀` and the member's definition is the one the seal was
      -- typed against.  The payload is a view at the claimed lower bound (`inj_inv`); the lower
      -- coercion of the seal takes it to the definition, which converts to the upper bound of
      -- the evidence.  (GDOT-13: the anchor was a root variable, a location with no premise.)
      intro T h hb
      cases h with
      | up he hf hc =>
          cases he with
          | ret hw =>
              cases hf with
              | ret hw₂ =>
                  rcases VwTy.canon_typ hΓ hw₂ with
                    ⟨p', l, R, V, e, hs', hl, hcomp, _, hU⟩ | ⟨c', d', w'', S₁, T₁, e, _, _, _⟩
                  · cases e
                    obtain ⟨R', V', hloc₀, hcomp', hcL, _⟩ := hI.typed l₀ A m hm
                    obtain ⟨el, eD⟩ := Reaches.unique hΓ ⟨hs', hl⟩ ⟨hs, hloc₀⟩
                    subst el
                    obtain ⟨m', hm', hw₀⟩ := VwTy.inj_inv hw rfl
                    rw [hm] at hm'
                    cases hm'
                    cases eD
                    have eV := Comp.unique (hl.shape_at hΓ) hcomp hcomp' rfl
                    cases eV
                    exact ⟨.app (.ret hw₀)
                      (.conv hcL (Conv.refl hJ _) (Conv.trans hJ (Conv.symm hJ hU) hc)), rfl⟩
                  · cases e
  | @up_skip l₀ A w₀ r l hs hloc hne =>
      obtain ⟨D, hl⟩ := hloc
      -- **Skipping.**  The path of the evidence leads to a location other than the anchor `l₀`.
      -- If the type of the subject were the selection `l₀.A`, that path would be joinable with
      -- `l₀`, which is a location by the invariant, and would lead to `l₀`.  So the resolution is
      -- a retyping.
      intro T h hb
      cases h with
      | up he hf hc =>
          cases he with
          | ret hw =>
              cases hf with
              | ret hw₂ =>
                  rcases VwTy.canon_typ hΓ hw₂ with
                    ⟨p', l', R, V, e, hs', hl', hcomp, _, hU⟩ | ⟨c', d', w'', S₁, T₁, e, _, _, _⟩
                  · cases e
                    rcases hw.fwd' hΓ (.sel hs' hl' hcomp) with hw' | ⟨l₁, A', w₀', e', hcv⟩
                    · exact ⟨.ret (hw'.conv hΓ (Conv.trans hJ (Conv.symm hJ hc) hU)), rfl⟩
                    · injection e' with e₁ e₂ e₃
                      subst e₁
                      obtain ⟨_, hj⟩ := hcv.sel_inv
                      obtain ⟨m, hm, _⟩ := VwTy.inj_inv hw rfl
                      obtain ⟨R₀, V₀, hloc₀, _, _, _⟩ := hI.typed _ _ m hm
                      have hu := Reaches.unique hΓ
                        (Reaches.of_join hΓ hj ⟨.refl _, hloc₀⟩) ⟨hs, hl⟩
                      exact absurd hu.1.symm hne
                  · cases e
  | @app_dnS w l₀ A L =>
      -- the injection is suspended: the view becomes the payload, at the claimed lower bound
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨hS, hT⟩ := inv_dnS hJ hc
              obtain ⟨m, hm, eL⟩ := hb.2
              subst eL
              exact ⟨.ret (.inj hm (hw.conv hΓ (Conv.symm hJ hS)) (.refl (Conv.symm hJ hT))), rfl⟩
  | @sld l₀ A m hm =>
      -- the fetched seal: the anchor at the component `{A : V..V}`, under the wrapper of the seal
      intro T h hb
      cases h with
      | sld hm' hc =>
          rw [hm] at hm'
          cases hm'
          obtain ⟨R, V, hloc₀, hcomp, hcL, hcU⟩ := hI.typed l₀ A m hm
          have hbare : VwTy Γ Ξ (.bare l₀) (.rcd (.typ A V V)) :=
            .comp (.refl _) hloc₀ hcomp (ResStar.rfl' hΓ _)
          exact ⟨.ret (.wrap hbare (.typ hcL hcU) (.refl (Conv.symm hJ hc))), rfl⟩

  -- **GDOT-80**: the new steps
  | srefl_c _ ih =>
      intro T h hb
      cases h with
      | srefl he hc =>
          obtain ⟨he', hp⟩ := ih he hb
          exact ⟨.srefl he' (by rw [hp]; exact hc), hp⟩
  | srefl_ret =>
      intro T h hb
      cases h with
      | srefl he hc =>
          cases he with
          | ret hw =>
              exact ⟨.ret (.sngl (.refl (Conv.symm hJ hc)) (hJ.refl _) (VwTy.live hΓ hw)), rfl⟩
  | app_inl =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw => exact ⟨.ret (.wrap hw hc (ResStar.rfl' hΓ _)), rfl⟩
  | app_inr =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw => exact ⟨.ret (.wrap hw hc (ResStar.rfl' hΓ _)), rfl⟩
  | app_case_inl =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨T₁, U₁, hS, hc₁, _⟩ := inv_case hJ hc
              rcases VwTy.canon_or hΓ (hw.conv hΓ (Conv.symm hJ hS)) with
                ⟨w', e, hw'⟩ | ⟨w', e, _⟩
              · cases e
                exact ⟨.app (.ret hw') hc₁, rfl⟩
              · cases e
  | app_case_inr =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨T₁, U₁, hS, _, hc₂⟩ := inv_case hJ hc
              rcases VwTy.canon_or hΓ (hw.conv hΓ (Conv.symm hJ hS)) with
                ⟨w', e, _⟩ | ⟨w', e, hw'⟩
              · cases e
              · cases e
                exact ⟨.app (.ret hw') hc₂, rfl⟩
  | app_sself =>
      intro T h hb
      cases h with
      | app he hc =>
          obtain ⟨T₀, hS, hP, hT⟩ := inv_sself hJ hc
          exact ⟨.sngl (he.conv hΓ hS) (compile_typed hΓ hP hb.2) (compile_path _) hT, rfl⟩

/-- **Progress.**  A typed and backed state is a view or steps.  At a projection through bare
evidence the rule is chosen from where the path of the evidence leads, which typing provides:
`up_force` when it leads to the anchor of the subject's label, `up_skip` when it leads to another
location, `up_bare` when the subject is not a suspension at that label.  The choice uses decidable
equality of labels and of paths, and nothing else.  (GDOT-13: the anchor is compared as a whole
path; a shared root or an equal label does not make two anchors equal.) -/
theorem EvTy.progress {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} (hΓ : WF Γ) {e : St s} {T : Ty s}
    (h : EvTy Γ Ξ e T) : e.Backed Ξ → (∃ w, e = .ret w) ∨ ∃ e', Step Γ Ξ e e' := by
  have hJ := Joinable.admissible hΓ
  induction h with
  | ret _ => exact fun _ => .inl ⟨_, rfl⟩
  | sel he _ ih =>
      intro hb
      rcases ih hb with ⟨w, e⟩ | ⟨e', hs⟩
      · subst e
        cases he with
        | ret hw =>
            rcases VwTy.canon_fld hΓ hw with
              ⟨p, l, R, X, e, _⟩ | ⟨c, w', S₀, e, _⟩ | ⟨p, w', T', e, _, he', _⟩
            · subst e; exact .inr ⟨_, .sel_bare⟩
            · subst e; exact .inr ⟨_, .sel_fld⟩
            · subst e; exact .inr ⟨_, .sel_fldI he'⟩
      · exact .inr ⟨_, .sel_c hs⟩
  | fldI _ _ _ ih =>
      intro hb
      rcases ih hb with ⟨w, e⟩ | ⟨e', hs⟩
      · subst e; exact .inr ⟨_, .fldI_ret⟩
      · exact .inr ⟨_, .fldI_c hs⟩
  | sngl he _ _ _ ih₁ ih₂ =>
      intro hb
      rcases ih₁ hb.1 with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases ih₂ hb.2 with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂
          cases he with
          | ret hw =>
              obtain ⟨p, e, _, _⟩ := VwTy.canon_sngl hΓ hw
              subst e
              exact .inr ⟨_, .sngl_ret⟩
        · exact .inr ⟨_, .sngl_r hs⟩
      · exact .inr ⟨_, .sngl_l hs⟩
  | selS he _ _ _ ih₁ ih₂ =>
      intro hb
      rcases ih₁ hb.1 with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases ih₂ hb.2 with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂
          cases he with
          | ret hw =>
              obtain ⟨p, e, _, _⟩ := VwTy.canon_sngl hΓ hw
              subst e
              exact .inr ⟨_, .selS_ret⟩
        · exact .inr ⟨_, .selS_r hs⟩
      · exact .inr ⟨_, .selS_l hs⟩
  | fold _ _ ih =>
      intro hb
      rcases ih hb with ⟨w, e⟩ | ⟨e', hs⟩
      · subst e; exact .inr ⟨_, .fold_ret⟩
      · exact .inr ⟨_, .fold_c hs⟩
  | unfold _ _ ih =>
      intro hb
      rcases ih hb with ⟨w, e⟩ | ⟨e', hs⟩
      · subst e; exact .inr ⟨_, .unfold_ret⟩
      · exact .inr ⟨_, .unfold_c hs⟩
  | srefl _ _ ih =>
      -- **GDOT-80**
      intro hb
      rcases ih hb with ⟨w, e⟩ | ⟨e', hs⟩
      · subst e; exact .inr ⟨_, .srefl_ret⟩
      · exact .inr ⟨_, .srefl_c hs⟩
  | both _ _ _ _ ih₁ ih₂ =>
      intro hb
      rcases ih₁ hb.1 with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases ih₂ hb.2 with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂; exact .inr ⟨_, .both_ret⟩
        · exact .inr ⟨_, .both_r hs⟩
      · exact .inr ⟨_, .both_l hs⟩
  | @app e c S T he hc ih =>
      intro hb
      rcases ih hb.1 with ⟨w, e⟩ | ⟨e', hs⟩
      · subst e
        cases he with
        | ret hw =>
            cases c with
            | id => exact .inr ⟨_, .app_id⟩
            | top => exact .inr ⟨_, .app_top⟩
            | bot =>
                -- a view at `⊥` does not exist
                exact (VwTy.no_bot hΓ (hw.conv hΓ (Conv.symm hJ (inv_bot hJ hc)))).elim
            | seq c d => exact .inr ⟨_, .app_seq⟩
            | case c d =>
                -- **GDOT-80**: a view at a union is an injection (`VwTy.canon_or`)
                obtain ⟨T', U', hS, _, _⟩ := inv_case hJ hc
                rcases VwTy.canon_or hΓ (hw.conv hΓ (Conv.symm hJ hS)) with
                  ⟨w', e, _⟩ | ⟨w', e, _⟩
                · subst e; exact .inr ⟨_, .app_case_inl⟩
                · subst e; exact .inr ⟨_, .app_case_inr⟩
            | p1 =>
                obtain ⟨T', U', hS, _⟩ := inv_p1 hJ hc
                rcases VwTy.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS)) with
                  ⟨p, e, _⟩ | ⟨c, d, w', S', e, _⟩ | ⟨w₁, w₂, e, _⟩
                · subst e; exact .inr ⟨_, .app_p1_bare⟩
                · subst e; exact .inr ⟨_, .app_p1_pair⟩
                · subst e; exact .inr ⟨_, .app_p1_both⟩
            | unmu => exact .inr ⟨_, .app_unmu⟩  -- **GDOT-80-R2**: the step has no premise
            | inl => exact .inr ⟨_, .app_inl⟩  -- **GDOT-80**
            | p2 =>
                obtain ⟨T', U', hS, _⟩ := inv_p2 hJ hc
                rcases VwTy.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS)) with
                  ⟨p, e, _⟩ | ⟨c, d, w', S', e, _⟩ | ⟨w₁, w₂, e, _, _, hpe⟩
                · subst e; exact .inr ⟨_, .app_p2_bare⟩
                · subst e; exact .inr ⟨_, .app_p2_pair⟩
                · subst e; exact .inr ⟨_, .app_p2_both hpe⟩
            | inr => exact .inr ⟨_, .app_inr⟩  -- **GDOT-80**
            | pair c d => exact .inr ⟨_, .app_pair⟩
            | fld a c => exact .inr ⟨_, .app_fld⟩
            | typ A c d => exact .inr ⟨_, .app_typ⟩
            | all c d => exact .inr ⟨_, .app_all⟩
            | dn R A => exact .inr ⟨_, .app_dn⟩
            | sself R => exact .inr ⟨_, .app_sself⟩  -- **GDOT-80**
            | up R A => exact .inr ⟨_, .app_up⟩
            | rp P Q H => exact .inr ⟨_, .app_rp⟩
            | rq P Q H => exact .inr ⟨_, .app_rq⟩
            | mu c =>
                -- the typing of `mu c` gives `NoSelf c`, the premise of the step
                obtain ⟨_, _, _, _, hn, _⟩ := inv_mu hJ hc
                exact .inr ⟨_, .app_mu hn⟩
            | dnS p A L =>
                -- the injection is suspended at the path it names; the step has no premise
                -- (GDOT-13).  Backing, that the path is a sealed anchor, is used by preservation.
                exact .inr ⟨_, .app_dnS⟩
      · exact .inr ⟨_, .app_c hs⟩
  | dn _ hf _ ih₁ ih₂ =>
      intro hb
      rcases ih₁ hb.1 with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases ih₂ hb.2 with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂
          cases hf with
          | ret hw₂ =>
              rcases VwTy.canon_typ hΓ hw₂ with ⟨p, l, R, V, e, _⟩ | ⟨c, d, w', S₁, T₁, e, _⟩
              · subst e; exact .inr ⟨_, .dn_bare⟩
              · subst e; exact .inr ⟨_, .dn_typ⟩
        · exact .inr ⟨_, .dn_r hs⟩
      · exact .inr ⟨_, .dn_l hs⟩
  | @up e f A S₀ T₀ T he hf _ ih₁ ih₂ =>
      intro hb
      rcases ih₁ hb.1 with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases ih₂ hb.2 with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂
          cases hf with
          | ret hw₂ =>
              rcases VwTy.canon_typ hΓ hw₂ with
                ⟨p, l, R, V, e, hs, hl, _⟩ | ⟨c, d, w', S₁, T₁, e, _⟩
              · subst e
                -- bare evidence: its path leads to the location `l`
                cases w₁ with
                | inj l₀ A' w₀ =>
                    by_cases hA : A' = A
                    · subst hA
                      by_cases hl' : l = l₀
                      · subst hl'
                        cases he with
                        | ret hw =>
                            obtain ⟨m, hm, _⟩ := VwTy.inj_inv hw rfl
                            exact .inr ⟨_, .up_force hs hm⟩
                      · exact .inr ⟨_, .up_skip hs ⟨_, hl⟩ hl'⟩
                    · exact .inr ⟨_, .up_bare (fun _ _ e => by
                        injection e with _ e₂ _
                        exact hA e₂)⟩
                | bare _ => exact .inr ⟨_, .up_bare (fun _ _ e => nomatch e)⟩
                | wrap _ _ => exact .inr ⟨_, .up_bare (fun _ _ e => nomatch e)⟩
                | both _ _ => exact .inr ⟨_, .up_bare (fun _ _ e => nomatch e)⟩
                | fldI _ _ _ => exact .inr ⟨_, .up_bare (fun _ _ e => nomatch e)⟩
              · subst e; exact .inr ⟨_, .up_typ⟩
        · exact .inr ⟨_, .up_r hs⟩
      · exact .inr ⟨_, .up_l hs⟩
  | rp _ _ _ ih₁ ih₂ =>
      intro hb
      rcases ih₁ hb.1 with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases ih₂ hb.2 with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂; exact .inr ⟨_, .rp_ret⟩
        · exact .inr ⟨_, .rp_r hs⟩
      · exact .inr ⟨_, .rp_l hs⟩
  | rq _ _ _ ih₁ ih₂ =>
      intro hb
      rcases ih₁ hb.1 with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases ih₂ hb.2 with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂; exact .inr ⟨_, .rq_ret⟩
        · exact .inr ⟨_, .rq_r hs⟩
      · exact .inr ⟨_, .rq_l hs⟩
  | sld hm _ => exact fun _ => .inr ⟨_, .sld hm⟩


end CoPDotEvalW

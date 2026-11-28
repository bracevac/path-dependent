import Coercions.CoPDot.Separation.PinnedPDot.Eval.Eval

/-!
# Evaluator safety, and lookup safety

Required result 4, under the shape condition `WF Γ` and nothing else:

* `Step.preservation`: a step of a typed state gives a state typed at the same type, with the same
  subject path;
* `EvTy.progress`: a typed state is a view or takes a step;
* `EvTy.eval`: a typed state reaches, in finitely many steps, a view typed at its type with its
  subject path (by the measure of `Eval.lean`, which needs no typing);
* `eval_evidence`: so does the compiled state of typed path evidence.

Consequences for typed path evidence: `evidence_live` (its path is live), `alias_sound` (evidence
at `q.type` has a path that joins `q`), `evidence_fun_loc` (evidence at a function type has a path
whose lookup ends at a location declared at a function type), `evidence_not_bot`, and
`no_top_le_bot` (no coercion from `⊤` to `⊥` is typed over a context with a variable).

Required result 5: `TargetsTyped Γ` says that the target of every path field of every location has
typed evidence in `Γ`.  It is a hypothesis; a typed store would supply it and that is not shown
here.  Under it, `Live.step` (liveness is kept by a lookup step) and `lookup_safe` (the lookup of a
live path never stops at a path that is neither a location nor able to step).  Nothing says that a
lookup ends.
-/

namespace PinnedPDot.Eval

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv Head)
open PinnedPDot.Ann (PEv Co PTy CTy)

/-- Preservation, with the subject path. -/
theorem Step.preservation {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {e e' : St s} (hs : Step e e') :
    ∀ {T : Ty s}, EvTy Γ e T → EvTy Γ e' T ∧ e'.path = e.path := by
  have hJ := Joinable.admissible hΓ
  induction hs with
  | sel_c _ ih =>
      intro T h
      cases h with
      | sel he hc =>
          obtain ⟨he', hp⟩ := ih he
          exact ⟨.sel he' hc, by simp only [St.path, hp]⟩
  | fldI_c _ ih =>
      intro T h
      cases h with
      | fldI he hpath hc =>
          obtain ⟨he', hp⟩ := ih he
          exact ⟨.fldI he' (hp.trans hpath) hc, rfl⟩
  | sngl_l _ ih =>
      intro T h
      cases h with
      | sngl he hf hq hc =>
          obtain ⟨he', hp⟩ := ih he
          exact ⟨.sngl he' hf hq hc, hp⟩
  | sngl_r _ ih =>
      intro T h
      cases h with
      | sngl he hf hq hc =>
          obtain ⟨hf', hp⟩ := ih hf
          exact ⟨.sngl he hf' (hp.trans hq) hc, rfl⟩
  | selS_l _ ih =>
      intro T h
      cases h with
      | selS he hf hq hc =>
          obtain ⟨he', hp⟩ := ih he
          exact ⟨.selS he' hf hq hc, by simp only [St.path, hp]⟩
  | selS_r _ ih =>
      intro T h
      cases h with
      | selS he hf hq hc =>
          obtain ⟨hf', hp⟩ := ih hf
          exact ⟨.selS he hf' (hp.trans hq) hc, rfl⟩
  | fold_c _ ih =>
      intro T h
      cases h with
      | fold he hc =>
          obtain ⟨he', hp⟩ := ih he
          exact ⟨.fold (by rw [hp]; exact he') hc, hp⟩
  | unfold_c _ ih =>
      intro T h
      cases h with
      | unfold he hc =>
          obtain ⟨he', hp⟩ := ih he
          exact ⟨.unfold he' (by rw [hp]; exact hc), hp⟩
  | both_l _ ih =>
      intro T h
      cases h with
      | both he hf hfe hc =>
          obtain ⟨he', hp⟩ := ih he
          exact ⟨.both he' hf (hfe.trans hp.symm) hc, hp⟩
  | both_r _ ih =>
      intro T h
      cases h with
      | both he hf hfe hc =>
          obtain ⟨hf', hp⟩ := ih hf
          exact ⟨.both he hf' (hp.trans hfe) hc, rfl⟩
  | app_c _ ih =>
      intro T h
      cases h with
      | app he hc =>
          obtain ⟨he', hp⟩ := ih he
          exact ⟨.app he' hc, hp⟩
  | dn_l _ ih =>
      intro T h
      cases h with
      | dn he hf hc =>
          obtain ⟨he', hp⟩ := ih he
          exact ⟨.dn he' hf hc, hp⟩
  | dn_r _ ih =>
      intro T h
      cases h with
      | dn he hf hc =>
          obtain ⟨hf', hp⟩ := ih hf
          exact ⟨.dn he hf' (by rw [hp]; exact hc), rfl⟩
  | up_l _ ih =>
      intro T h
      cases h with
      | up he hf hc =>
          obtain ⟨he', hp⟩ := ih he
          exact ⟨.up he' hf hc, hp⟩
  | up_r _ ih =>
      intro T h
      cases h with
      | up he hf hc =>
          obtain ⟨hf', hp⟩ := ih hf
          exact ⟨.up (by rw [hp]; exact he) hf' hc, rfl⟩
  | rp_l _ ih =>
      intro T h
      cases h with
      | rp he hf hc =>
          obtain ⟨he', hp⟩ := ih he
          exact ⟨.rp he' hf hc, hp⟩
  | rp_r _ ih =>
      intro T h
      cases h with
      | rp he hf hc =>
          obtain ⟨hf', hp⟩ := ih hf
          exact ⟨.rp (by rw [hp]; exact he) hf' hc, rfl⟩
  | rq_l _ ih =>
      intro T h
      cases h with
      | rq he hf hc =>
          obtain ⟨he', hp⟩ := ih he
          exact ⟨.rq he' hf hc, hp⟩
  | rq_r _ ih =>
      intro T h
      cases h with
      | rq he hf hc =>
          obtain ⟨hf', hp⟩ := ih hf
          exact ⟨.rq he hf' (by rw [hp]; exact hc), rfl⟩
  | sel_bare =>
      intro T h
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
      intro T h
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
  | sel_fldI =>
      intro T h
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
      intro T h
      cases h with
      | fldI he hpath hc =>
          cases he with
          | ret hw => exact ⟨.ret (.fldI hw hpath (.refl (Conv.symm hJ hc))), rfl⟩
  | sngl_ret =>
      intro T h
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
      intro T h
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
      intro T h
      cases h with
      | fold he hc =>
          cases he with
          | ret hw => exact ⟨.ret ((hw.back hΓ .mu).conv hΓ (Conv.symm hJ hc)), rfl⟩
  | unfold_ret =>
      intro T h
      cases h with
      | unfold he hc =>
          cases he with
          | ret hw => exact ⟨.ret ((hw.fwd hΓ .mu).conv hΓ (Conv.symm hJ hc)), rfl⟩
  | both_ret =>
      intro T h
      cases h with
      | both he hf hfe hc =>
          cases he with
          | ret hw₁ =>
              cases hf with
              | ret hw₂ => exact ⟨.ret (.both hw₁ hw₂ hfe (.refl (Conv.symm hJ hc))), rfl⟩
  | app_id =>
      intro T h
      cases h with
      | app he hc =>
          cases he with
          | ret hw => exact ⟨.ret (hw.conv hΓ (Conv.symm hJ (inv_id hJ hc))), rfl⟩
  | app_top =>
      intro T h
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              exact ⟨.ret (.top (.refl (Conv.symm hJ (inv_top hJ hc))) (hw.live hΓ) hw.ok), rfl⟩
  | app_seq =>
      intro T h
      cases h with
      | app he hc =>
          obtain ⟨M, h₁, h₂⟩ := inv_seq hJ hc
          exact ⟨.app (.app he h₁) h₂, rfl⟩
  | app_p1_pair =>
      intro T h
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
      intro T h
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
      intro T h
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
  | app_p2_both =>
      intro T h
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
      intro T h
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
      intro T h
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
      intro T h
      cases h with
      | app he hc =>
          cases he with
          | ret hw => exact ⟨.ret (.wrap hw hc (ResStar.rfl' hΓ _)), rfl⟩
  | app_fld =>
      intro T h
      cases h with
      | app he hc =>
          cases he with
          | ret hw => exact ⟨.ret (.wrap hw hc (ResStar.rfl' hΓ _)), rfl⟩
  | app_typ =>
      intro T h
      cases h with
      | app he hc =>
          cases he with
          | ret hw => exact ⟨.ret (.wrap hw hc (ResStar.rfl' hΓ _)), rfl⟩
  | app_all =>
      intro T h
      cases h with
      | app he hc =>
          cases he with
          | ret hw => exact ⟨.ret (.wrap hw hc (ResStar.rfl' hΓ _)), rfl⟩
  | app_dn =>
      intro T h
      cases h with
      | app he hc =>
          obtain ⟨S₀, T₀, hR, hS, hT⟩ := inv_dn hJ hc
          exact ⟨.dn (he.conv hΓ hS) (compile_typed hΓ hR) (by rw [compile_path]; exact hT),
            rfl⟩
  | app_up =>
      intro T h
      cases h with
      | app he hc =>
          obtain ⟨S₀, T₀, hR, hS, hT⟩ := inv_up hJ hc
          exact ⟨.up (by rw [compile_path]; exact he.conv hΓ hS) (compile_typed hΓ hR) hT, rfl⟩
  | dn_typ =>
      intro T h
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
      intro T h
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
      intro T h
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
  | up_bare =>
      intro T h
      cases h with
      | up he hf hc =>
          cases he with
          | ret hw =>
              cases hf with
              | ret hw₂ =>
                  rcases VwTy.canon_typ hΓ hw₂ with
                    ⟨p', l, R, V, e, hs, hl, hcomp, _, hU⟩ | ⟨c', d', w'', S₁, T₁, e, _, _, _⟩
                  · cases e
                    -- `r.A` resolves to the member's definition, which converts to the upper bound
                    exact ⟨.ret ((hw.fwd hΓ (.sel hs hl hcomp)).conv hΓ
                      (Conv.trans hJ (Conv.symm hJ hc) hU)), rfl⟩
                  · cases e
  | app_rp =>
      intro T h
      cases h with
      | app he hc =>
          obtain ⟨q, U, hP, _, _, hS, hT⟩ := inv_rp hJ hc
          exact ⟨.rp (by rw [compile_path]; exact he.conv hΓ hS) (compile_typed hΓ hP) hT, rfl⟩
  | app_rq =>
      intro T h
      cases h with
      | app he hc =>
          obtain ⟨q, U, hP, _, _, hS, hT⟩ := inv_rq hJ hc
          exact ⟨.rq (he.conv hΓ hS) (compile_typed hΓ hP) (by rw [compile_path]; exact hT), rfl⟩
  | rp_ret =>
      intro T h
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
      intro T h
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

/-- Progress. -/
theorem EvTy.progress {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {e : St s} {T : Ty s}
    (h : EvTy Γ e T) : (∃ w, e = .ret w) ∨ ∃ e', Step e e' := by
  have hJ := Joinable.admissible hΓ
  induction h with
  | ret _ => exact .inl ⟨_, rfl⟩
  | sel he _ ih =>
      rcases ih with ⟨w, e⟩ | ⟨e', hs⟩
      · subst e
        cases he with
        | ret hw =>
            rcases VwTy.canon_fld hΓ hw with
              ⟨p, l, R, X, e, _⟩ | ⟨c, w', S₀, e, _⟩ | ⟨p, w', T', e, _⟩
            · subst e; exact .inr ⟨_, .sel_bare⟩
            · subst e; exact .inr ⟨_, .sel_fld⟩
            · subst e; exact .inr ⟨_, .sel_fldI⟩
      · exact .inr ⟨_, .sel_c hs⟩
  | fldI _ _ _ ih =>
      rcases ih with ⟨w, e⟩ | ⟨e', hs⟩
      · subst e; exact .inr ⟨_, .fldI_ret⟩
      · exact .inr ⟨_, .fldI_c hs⟩
  | sngl he _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases ih₂ with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂
          cases he with
          | ret hw =>
              obtain ⟨p, e, _, _⟩ := VwTy.canon_sngl hΓ hw
              subst e
              exact .inr ⟨_, .sngl_ret⟩
        · exact .inr ⟨_, .sngl_r hs⟩
      · exact .inr ⟨_, .sngl_l hs⟩
  | selS he _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases ih₂ with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂
          cases he with
          | ret hw =>
              obtain ⟨p, e, _, _⟩ := VwTy.canon_sngl hΓ hw
              subst e
              exact .inr ⟨_, .selS_ret⟩
        · exact .inr ⟨_, .selS_r hs⟩
      · exact .inr ⟨_, .selS_l hs⟩
  | fold _ _ ih =>
      rcases ih with ⟨w, e⟩ | ⟨e', hs⟩
      · subst e; exact .inr ⟨_, .fold_ret⟩
      · exact .inr ⟨_, .fold_c hs⟩
  | unfold _ _ ih =>
      rcases ih with ⟨w, e⟩ | ⟨e', hs⟩
      · subst e; exact .inr ⟨_, .unfold_ret⟩
      · exact .inr ⟨_, .unfold_c hs⟩
  | both _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases ih₂ with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂; exact .inr ⟨_, .both_ret⟩
        · exact .inr ⟨_, .both_r hs⟩
      · exact .inr ⟨_, .both_l hs⟩
  | @app e c S T he hc ih =>
      rcases ih with ⟨w, e⟩ | ⟨e', hs⟩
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
            | p1 =>
                obtain ⟨T', U', hS, _⟩ := inv_p1 hJ hc
                rcases VwTy.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS)) with
                  ⟨p, e, _⟩ | ⟨c, d, w', S', e, _⟩ | ⟨w₁, w₂, e, _⟩
                · subst e; exact .inr ⟨_, .app_p1_bare⟩
                · subst e; exact .inr ⟨_, .app_p1_pair⟩
                · subst e; exact .inr ⟨_, .app_p1_both⟩
            | p2 =>
                obtain ⟨T', U', hS, _⟩ := inv_p2 hJ hc
                rcases VwTy.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS)) with
                  ⟨p, e, _⟩ | ⟨c, d, w', S', e, _⟩ | ⟨w₁, w₂, e, _⟩
                · subst e; exact .inr ⟨_, .app_p2_bare⟩
                · subst e; exact .inr ⟨_, .app_p2_pair⟩
                · subst e; exact .inr ⟨_, .app_p2_both⟩
            | pair c d => exact .inr ⟨_, .app_pair⟩
            | fld a c => exact .inr ⟨_, .app_fld⟩
            | typ A c d => exact .inr ⟨_, .app_typ⟩
            | all c d => exact .inr ⟨_, .app_all⟩
            | dn R A => exact .inr ⟨_, .app_dn⟩
            | up R A => exact .inr ⟨_, .app_up⟩
            | rp P Q H => exact .inr ⟨_, .app_rp⟩
            | rq P Q H => exact .inr ⟨_, .app_rq⟩
      · exact .inr ⟨_, .app_c hs⟩
  | dn _ hf _ ih₁ ih₂ =>
      rcases ih₁ with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases ih₂ with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂
          cases hf with
          | ret hw₂ =>
              rcases VwTy.canon_typ hΓ hw₂ with ⟨p, l, R, V, e, _⟩ | ⟨c, d, w', S₁, T₁, e, _⟩
              · subst e; exact .inr ⟨_, .dn_bare⟩
              · subst e; exact .inr ⟨_, .dn_typ⟩
        · exact .inr ⟨_, .dn_r hs⟩
      · exact .inr ⟨_, .dn_l hs⟩
  | up _ hf _ ih₁ ih₂ =>
      rcases ih₁ with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases ih₂ with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂
          cases hf with
          | ret hw₂ =>
              rcases VwTy.canon_typ hΓ hw₂ with ⟨p, l, R, V, e, _⟩ | ⟨c, d, w', S₁, T₁, e, _⟩
              · subst e; exact .inr ⟨_, .up_bare⟩
              · subst e; exact .inr ⟨_, .up_typ⟩
        · exact .inr ⟨_, .up_r hs⟩
      · exact .inr ⟨_, .up_l hs⟩
  | rp _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases ih₂ with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂; exact .inr ⟨_, .rp_ret⟩
        · exact .inr ⟨_, .rp_r hs⟩
      · exact .inr ⟨_, .rp_l hs⟩
  | rq _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases ih₂ with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂; exact .inr ⟨_, .rq_ret⟩
        · exact .inr ⟨_, .rq_r hs⟩
      · exact .inr ⟨_, .rq_l hs⟩

theorem EvTy.eval_aux {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) (n : Nat) :
    ∀ {e : St s} {T : Ty s}, e.m ≤ n → EvTy Γ e T →
      ∃ w, Steps e (.ret w) ∧ VwTy Γ w T ∧ w.path = e.path := by
  induction n with
  | zero =>
      intro e T hn h
      rcases h.progress hΓ with ⟨w, e'⟩ | ⟨e', hs⟩
      · subst e'
        cases h with
        | ret hw => exact ⟨w, .refl _, hw, rfl⟩
      · exact absurd (Nat.lt_of_lt_of_le hs.measure_lt hn) (Nat.not_lt_zero _)
  | succ n ih =>
      intro e T hn h
      rcases h.progress hΓ with ⟨w, e'⟩ | ⟨e', hs⟩
      · subst e'
        cases h with
        | ret hw => exact ⟨w, .refl _, hw, rfl⟩
      · obtain ⟨h', hp⟩ := hs.preservation hΓ h
        have hlt := hs.measure_lt
        obtain ⟨w, hsteps, hw, hpw⟩ := ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hn)) h'
        exact ⟨w, .step hs hsteps, hw, hpw.trans hp⟩

/-- A typed state evaluates, in finitely many steps, to a view at its type and subject. -/
theorem EvTy.eval {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {e : St s} {T : Ty s} (h : EvTy Γ e T) :
    ∃ w, Steps e (.ret w) ∧ VwTy Γ w T ∧ w.path = e.path :=
  EvTy.eval_aux hΓ e.m (Nat.le_refl _) h

/-- Typed path evidence evaluates, in finitely many steps, to a view at its type and at its
original path. -/
theorem eval_evidence {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {P : PEv s} {T : Ty s}
    (h : PTy (Joinable Γ) Γ P T) :
    ∃ w, Steps (compile P) (.ret w) ∧ VwTy Γ w T ∧ w.path = P.path := by
  obtain ⟨w, hs, hw, hp⟩ := (compile_typed hΓ h).eval hΓ
  exact ⟨w, hs, hw, hp.trans (compile_path P)⟩

/-! ## Consequences for typed path evidence -/

/-- The path of typed evidence is live. -/
theorem evidence_live {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {P : PEv s} {T : Ty s}
    (h : PTy (Joinable Γ) Γ P T) : Live Γ P.path := by
  obtain ⟨w, _, hw, hp⟩ := eval_evidence hΓ h
  rw [← hp]
  exact hw.live hΓ

/-- Alias soundness: evidence at `q.type` has a path whose lookup meets that of `q`. -/
theorem alias_sound {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {P : PEv s} {q : Path s}
    (h : PTy (Joinable Γ) Γ P (.sngl q)) : Joinable Γ P.path q := by
  obtain ⟨w, _, hw, hp⟩ := eval_evidence hΓ h
  obtain ⟨p, e, hj, _⟩ := VwTy.canon_sngl hΓ hw
  subst e
  rw [← hp]
  exact hj

/-- Evidence at a function type has a path whose lookup ends at a location declared at a function
type. -/
theorem evidence_fun_loc {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {P : PEv s} {S : Ty s}
    {U : Ty (s,x)} (h : PTy (Joinable Γ) Γ P (.all S U)) :
    ∃ (l : Path s) (D : Ty s), LSteps Γ P.path l ∧ Loc Γ l D ∧ CoPDotProbe.head D = .all := by
  obtain ⟨w, _, hw, hp⟩ := eval_evidence hΓ h
  rw [← hp]
  exact VwTy.fun_loc hΓ hw

/-- No path evidence has the type `⊥`.  With `P-Cast` this is: no coercion is typed from the type
of typed path evidence to `⊥`. -/
theorem evidence_not_bot {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {P : PEv s} :
    ¬ PTy (Joinable Γ) Γ P .bot := by
  intro h
  obtain ⟨w, _, hw, _⟩ := eval_evidence hΓ h
  exact VwTy.no_bot hΓ hw

/-- Consistency of coercion typing over a context that satisfies the shape condition and has a
variable: no coercion is typed from `⊤` to `⊥`.  A variable cast by `top` and then by such a
coercion would be path evidence at `⊥`. -/
theorem no_top_le_bot {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) (y : BVar s .var) {c : Co s} :
    ¬ CTy (Joinable Γ) Γ c .top .bot :=
  fun hc => evidence_not_bot hΓ (.cast (.cast (.var (y := y)) .top) hc)

/-! ## Lookup safety -/

/-- The target of every path field of every location has typed evidence in the context. -/
def TargetsTyped {s : Sig} (Γ : Ctx s) : Prop :=
  ∀ (l : Path s) (T : Ty (s,x)) (a : Label) (q : Path s), Loc Γ l (.mu T) →
    Comp (.trm a (.sngl q)) (T.substPath l) →
    ∃ (Q : PEv s) (U : Ty s), PTy (Joinable Γ) Γ Q U ∧ Q.path = q

/-- Liveness is kept by a lookup step, when the targets of path fields have typed evidence. -/
theorem Live.step {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) (ht : TargetsTyped Γ) {p p' : Path s}
    (hs : LStep Γ p p') : Live Γ p → Live Γ p' := by
  induction hs with
  | alias hl hc =>
      intro _
      obtain ⟨Q, U, hQ, hq⟩ := ht _ _ _ _ hl hc
      rw [← hq]
      exact evidence_live hΓ hQ
  | pre a hs ih =>
      intro h
      obtain ⟨hp, hf⟩ := h.sel_inv
      exact .sel (ih hp) (hf.of_step hs)

theorem Live.steps_live {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) (ht : TargetsTyped Γ) {p p' : Path s}
    (hs : LSteps Γ p p') : Live Γ p → Live Γ p' := by
  induction hs with
  | refl => exact id
  | step h _ ih => exact fun hl => ih (Live.step hΓ ht h hl)

/-- Lookup safety: from a live path, every path the lookup passes is a location or steps on.  The
lookup may go on for ever. -/
theorem lookup_safe {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) (ht : TargetsTyped Γ) {p p' : Path s}
    (hp : Live Γ p) (hs : LSteps Γ p p') : (∃ D, Loc Γ p' D) ∨ ∃ p'', LStep Γ p' p'' :=
  (Live.steps_live hΓ ht hs hp).steps hΓ

/-- Lookup safety for the path of typed evidence. -/
theorem evidence_lookup_safe {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) (ht : TargetsTyped Γ) {P : PEv s}
    {T : Ty s} (h : PTy (Joinable Γ) Γ P T) {p' : Path s} (hs : LSteps Γ P.path p') :
    (∃ D, Loc Γ p' D) ∨ ∃ p'', LStep Γ p' p'' :=
  lookup_safe hΓ ht (evidence_live hΓ h) hs

end PinnedPDot.Eval

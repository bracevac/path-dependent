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

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotMach/Machine.lean` of the frozen GDOT-80 package (sha256 `bf4c021f2dcaca1e97e2b31423b5b343e795653630852b7c8903c0971a9632bd`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotMach.Machine` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe5/CoPDotMach/Machine.lean` (sha256 `8991783275464ed0102cb28ac079f77ecc6e684a2aaf393a814b7914d3a5b602`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotMachW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Lookups)

open CoPDotProbeW (PRel Conv Head)

open CoPDotAnnW

open CoPDotEvalW

open CoPDotStoreW (AStore StoreTy LitAt LamAt FieldCo RenTyped lsteps_iff_src ESub.narrow ESub.narrow_paths ESub.repl)

open SealPathsW

open SealStoreW

open NestedStoreW


/-- A `let` of an unsealed term gives its variable no entry, at any path. -/
theorem unsealed_bound : ∀ {t : ATm s}, Unsealed t → bound t = fun _ _ => none
  | .valS _ _ _ _, h => h.elim
  | .path _ _, _ => rfl
  | .val _ _, _ => rfl
  | .app _ _ _ _, _ => rfl
  | .lett _ _, _ => rfl
  | .cast _ _, _ => rfl


/-- A continuation accepts any type convertible to the one it expects. -/
theorem KTy.conv {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {K : List (Frame s)} {T T' A : Ty s}
    (hc : Conv (Joinable Γ) T' T) (h : KTy Γ K T A) : KTy Γ K T' A := by
  have hJ := Joinable.admissible hΓ
  cases h with
  | nil h₀ => exact .nil (Conv.trans hJ hc h₀)
  | lett h₀ hu hK => exact .lett (Conv.trans hJ hc h₀) hu hK
  | co hco hK => exact .co (.conv hco hc (Conv.refl hJ _)) hK


/-- A continuation weakened past an allocation is typed in the extended context, at its
joinability, from the weakened type to the weakened answer type. -/
theorem KTy.weaken {s : Sig} {Γ : Ctx s} (V : Ty s) {K : List (Frame s)} {T A : Ty s}
    (h : KTy Γ K T A) : KTy (Γ.cons V) (weakenK K) T.weaken A.weaken := by
  have hrel : ∀ p q : Path s, Joinable Γ p q →
      Joinable (Γ.cons V) (p.rename Rename.succ) (q.rename Rename.succ) :=
    fun _ _ h => CoPDotStoreW.Joinable.weaken V h
  induction h with
  | nil h₀ => exact .nil (h₀.rename Rename.succ hrel)
  | lett h₀ hu _ ih =>
      have hu' := hu.rename ((RenTyped.succ (CoPDotStoreW.Joinable.lift_le Γ V) Γ V).lift _)
      rw [CoPDotStoreW.Ty.weaken_rename_lift] at hu'
      exact .lett (h₀.rename Rename.succ hrel) hu' ih
  | co hc _ ih => exact .co (hc.weaken (CoPDotStoreW.Joinable.lift_le Γ V) V) ih


/-- **A continuation weakened past an allocation stays backed**, whatever entries the new root
and its nested literals carry: the pending bodies and coercions name older roots only, and their
entries are weakened with them. -/
theorem KBacked.weaken {Ξ : SealTab s} (N : Path (s,x) → Label → Option (MemSeal (s,x))) :
    ∀ {K : List (Frame s)}, KBacked Ξ K → KBacked (consTab Ξ N) (weakenK K)
  | [], _ => trivial
  | .lett u :: _, h =>
      ⟨tmBacked_rename u (SealRen.lift (sealRen_succ_cons Ξ N)) h.1, KBacked.weaken N h.2⟩
  | .co c :: _, h => ⟨backed_rename_co c (sealRen_succ_cons Ξ N) h.1, KBacked.weaken N h.2⟩


/-- **The store provides more than the continuation expects.**  A body checked with its binder
unsealed, narrowed by the coercion of the value, is backed in the table extended with whatever
entries the allocated literal tree carries, at its root and at its nested literals.  The frame
expected the lifted table; each of its anchors is an older path, and its entry is kept, weakened,
in the collected table (`consTab_of`).  This is about tables only; the typing of the coercion is
not used. -/
theorem sealSub_narrow_lift {Ξ : SealTab s} (N : Path (s,x) → Label → Option (MemSeal (s,x)))
    {c : Co s} (hc : c.Backed Ξ) : SealSub (ESub.narrow c) Ξ.lift (consTab Ξ N) where
  anchor := by
    intro l A m hm
    obtain ⟨l₀, m₀, rfl, h₀, rfl⟩ := lift_inv hm
    refine ⟨m₀.rename Rename.succ, ?_, ?_, ?_⟩
    · rw [ESub.narrow_paths, CoPDotAnnW.Path.subst_id]
      exact consTab_of N h₀
    · rw [ESub.narrow_paths, CoPDotAnnW.Ty.subst_id]
    · rw [ESub.narrow_paths, CoPDotAnnW.Ty.subst_id]
  img := by
    intro y
    cases y with
    | here => exact ⟨trivial, backed_rename_co c (sealRen_succ_cons Ξ N) hc⟩
    | there y => exact trivial


/-- A beta step: the body of a lambda typed at `∀(S₀) T₀` and backed with its parameter
unsealed, applied to typed and backed argument evidence, against a continuation that expects the
codomain at the argument. -/
theorem beta_ok {s : Sig} {σ : NStore s} {Γ : Ctx s} (hσ : NStoreTy σ Γ) {K : List (Frame s)}
    {S S₀ : Ty s} {U T₀ : Ty (s,x)} {t : ATm (s,x)} {Q : PEv s} {q : Path s} {A : Ty s}
    (hv : VTy (Joinable Γ) Γ (.lam S₀ t) (.all S₀ T₀))
    (hconv : Conv (Joinable Γ) (.all S U) (.all S₀ T₀)) (hQ : PTy (Joinable Γ) Γ Q S)
    (hq : Q.path = q) (hK : KTy Γ K (U.substPath q) A) (htb : t.Backed σ.seals.lift)
    (hQb : Q.Backed σ.seals) (hKb : KBacked σ.seals K) :
    Ok ⟨σ, K, .tm (t.esubst (ESub.one Q))⟩ A := by
  have hΓ := hσ.plain.wf
  have hJ := Joinable.admissible hΓ
  obtain ⟨hS, hU⟩ := hconv.all_inv
  obtain ⟨T₁, e, ht⟩ := hv.lam_inv
  cases e
  have ht' := ht.subst_arg hJ.refl (PTy.conv hQ hS)
  refine .intro hσ (.tm ht') (tmBacked_subst_arg htb hQb) (hK.conv hΓ ?_) hKb
  rw [hq]
  exact Conv.open hJ (Conv.symm hJ.lift hU) (hJ.refl q)


/-- **Administrative steps keep the invariant**, at the same answer type. -/
theorem AStep.preservation {s : Sig} {c c' : Cfg s} {A : Ty s} (h : Ok c A) (hs : AStep c c') :
    Ok c' A := by
  cases hs with
  | lett hns =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hJ := Joinable.admissible hσ.plain.wf
          cases hr with
          | tm ht =>
              cases ht with
              | lett ht' hu =>
                  -- the frame's body: the bound term is not a sealed literal, so the binder
                  -- was given no seal
                  exact .intro hσ (.tm ht') hrb.1 (.lett (Conv.refl hJ _) hu hK)
                    ⟨tmBacked_let_body hrb (unsealed_bound hns), hKb⟩
  | cast =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | tm ht =>
              cases ht with
              | cast ht' hc => exact .intro hσ (.tm ht') hrb.1 (.co hc hK) ⟨hrb.2, hKb⟩
  | coPath =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | tm ht =>
              cases ht with
              | path hP hp =>
                  cases hK with
                  | co hc hK' =>
                      exact .intro hσ (.tm (.path (.cast hP hc) hp)) ⟨hrb, hKb.1⟩ hK' hKb.2
  | coVal =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | tm ht =>
              cases ht with
              | val hv hc =>
                  cases hK with
                  | co hd hK' =>
                      exact .intro hσ (.tm (.val hv (.seq hc hd))) ⟨hrb.1, hrb.2, hKb.1⟩ hK'
                        hKb.2
  | coValS =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | tm ht =>
              cases ht with
              | valS hv hM hQ hq =>
                  cases hK with
                  | co hd hK' =>
                      -- the metadata, their typing and their conditions are untouched; the
                      -- pending coercion, weakened, is typed and backed under the allocation
                      -- variable
                      exact .intro hσ
                        (.tm (.valS hv hM (.cast hQ (hd.weaken (fun _ _ h => h) _)) hq))
                        ⟨hrb.1, hrb.2.1, hrb.2.2.1, hrb.2.2.2,
                          backed_rename_co _ (sealRen_succ_cons _ _) hKb.1⟩ hK' hKb.2
  | focus =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | tm ht =>
              cases ht with
              | app hP hp hQ hq =>
                  exact .intro hσ
                    (.app (compile_typed hσ.plain.wf hP hrb.1) (by rw [compile_path]; exact hp)
                      hQ hq)
                    ⟨compile_backed _ hrb.1, hrb.2⟩ hK hKb
  | ev hstep =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hI := hσ.sealedR.inv
          have hstep' := (SStep.iff_step hσ).1 hstep
          cases hr with
          | app he hp hQ hq =>
              obtain ⟨he', hpe⟩ := Step.preservation hσ.plain.wf hI hstep' he hrb.1
              exact .intro hσ (.app he' (hpe.trans hp) hQ hq)
                ⟨Step.backed hI hstep' hrb.1, hrb.2⟩ hK hKb
  | evR hstep =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hI := hσ.sealedR.inv
          have hstep' := (SStep.iff_step hσ).1 hstep
          cases hr with
          | appR he hp hQ hq =>
              obtain ⟨he', hpe⟩ := Step.preservation_raw hσ.plain.wf hI hstep' he hrb.1
              exact .intro hσ (.appR he' (hpe.trans hp) hQ hq)
                ⟨Step.backed hI hstep' hrb.1, hrb.2⟩ hK hKb
  | peel =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hΓ := hσ.plain.wf
          have hJ := Joinable.admissible hΓ
          cases hr with
          | app he hp hQ hq =>
              cases he with
              | ret hw =>
                  rcases VwTy.canon_all hΓ hw with
                    ⟨p', l, D, e, _⟩ | ⟨c', d', w', S₁, e, hw', hc⟩
                  · cases e
                  · cases e
                    obtain ⟨S₂, T₂, hS, hcc, hd⟩ := hc.inv_all_gen hJ
                    have hd' := hd.subst_arg hJ.refl hQ
                    rw [hq] at hd'
                    -- backing: the argument is cast by the domain coercion of the wrapper, and
                    -- its codomain coercion is instantiated at the backed argument
                    exact .intro hσ
                      (.app (.ret (hw'.conv hΓ (Conv.symm hJ hS))) hp (.cast hQ hcc) hq)
                      ⟨hrb.1.2, hrb.2, hrb.1.1.1⟩
                      (.co hd' hK)
                      ⟨backed_esubst_co _ (SealSub.one_lift _ hrb.2) hrb.1.1.2, hKb⟩
  | peelR =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hΓ := hσ.plain.wf
          have hJ := Joinable.admissible hΓ
          cases hr with
          | appR he hp hQ hq =>
              cases he with
              | ret hw =>
                  rcases VwTyR.canon_all hΓ hw with
                    ⟨p', l, S₀, t, c₀, T₀, e, _⟩ | ⟨c', d', w', S₁, e, hw', hc⟩
                  · cases e
                  · cases e
                    obtain ⟨S₂, T₂, hS, hcc, hd⟩ := hc.inv_all_gen hJ
                    have hd' := hd.subst_arg hJ.refl hQ
                    rw [hq] at hd'
                    exact .intro hσ
                      (.appR (.ret (hw'.conv hΓ (Conv.symm hJ hS))) hp (.cast hQ hcc) hq)
                      ⟨hrb.1.2, hrb.2, hrb.1.1.1⟩
                      (.co hd' hK)
                      ⟨backed_esubst_co _ (SealSub.one_lift _ hrb.2) hrb.1.1.2, hKb⟩
  | opn hlk hlam =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hΓ := hσ.plain.wf
          have hJ := Joinable.admissible hΓ
          cases hr with
          | app he hp hQ hq =>
              cases he with
              | ret hw =>
                  rcases VwTy.canon_all hΓ hw with
                    ⟨p'', l₀, D, e, hs, hl, hconv⟩ | ⟨c', d', w', S₁, e, _⟩
                  · cases e
                    -- the view's path is the source path of the application
                    have hp' : _ = _ := hp
                    subst hp'
                    have hs' := (lsteps_iff_src hσ.plain).2 hlk
                    obtain ⟨T₀, D', hv, hl', hco⟩ := hlam.typed hσ.plain
                    obtain ⟨e₁, e₂⟩ := Reaches.unique hΓ ⟨hs, hl⟩ ⟨hs', hl'⟩
                    subst e₁
                    subst e₂
                    cases hco with
                    | some hcc =>
                        -- the raw closure at its own type, under the fetched coercion; the
                        -- coercion is backed because the stored field is (`LamAt.backed`)
                        exact .intro hσ
                          (.appR (.app (.ret (.raw hs' hlam hv (ResStar.rfl' hΓ _)))
                            (.conv hcc (Conv.refl hJ _) (Conv.symm hJ hconv))) rfl hQ hq)
                          ⟨⟨trivial, (LamAt.backed hσ hlam).2 _ rfl⟩, hrb.2⟩ hK hKb
                  · cases e


/-- **Real steps keep the invariant**; the answer type is renamed with the store. -/
theorem RStep.preservation {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {ρ : Rename s s'} {A : Ty s}
    (h : Ok c A) (hs : RStep c c' ρ) : Ok c' (A.rename ρ) := by
  cases hs with
  | letVal =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hJ := Joinable.admissible hσ.plain.wf
          cases hr with
          | tm ht =>
              cases ht with
              | val hv hc =>
                  cases hK with
                  | lett h₀ hu hK' =>
                      -- the store grows by the value at its exact type, without seals; the
                      -- body is narrowed through the coercion; the rest is weakened
                      have hc' := CTy.conv hc (Conv.refl hJ _) h₀
                      exact .intro (.cons hσ hv (entryOk_unsealed hrb.1))
                        (.tm (hu.narrow (CoPDotStoreW.Joinable.lift_le _ _) hc'))
                        (tmBacked_esubst _ (sealSub_narrow_lift _ hrb.2) hKb.1)
                        (hK'.weaken _) (hKb.2.weaken _)
  | letValS =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hJ := Joinable.admissible hσ.plain.wf
          cases hr with
          | tm ht =>
              obtain ⟨hv, hM, hQ, hq⟩ := valS_inv ht
              cases hK with
              | lett h₀ hu hK' =>
                  -- the store entry is derived from the admissible literal term
                  -- (`alloc_term`): it keeps the metadata of the whole tree, and its own
                  -- definitions and seal coercions are backed by the table collected from
                  -- them.  The frame's body was backed with the binder unsealed; it gets the
                  -- certificate of the literal for its variable and is transported to the
                  -- extended table (`alloc_frame`).  The frame may expect a type convertible
                  -- to the type of the certificate: the conversion is weakened and applied
                  -- to the certificate
                  have ht' : TTy (Joinable _) _ (.valS _ _ _ _) _ :=
                    .valS hv hM (.conv hQ h₀.weaken) hq
                  obtain ⟨hσ', hu', hub'⟩ := hσ.alloc_frame ht' hrb hu hKb.1
                  exact .intro hσ' (.tm hu') hub' (hK'.weaken _) (hKb.2.weaken _)
  | letS =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | tm ht =>
              -- the direct `let`: the body was backed with the collected table of the literal
              -- tree at the binder
              obtain ⟨hσ', hu', hub'⟩ := hσ.alloc_let ht hrb
              exact .intro hσ' (.tm hu') hub' (hK.weaken _) (hKb.weaken _)
  | letPath =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hJ := Joinable.admissible hσ.plain.wf
          cases hr with
          | tm ht =>
              cases ht with
              | path hP hp =>
                  cases hK with
                  | lett h₀ hu hK' =>
                      have hu' := hu.subst_arg hJ.refl (PTy.conv hP h₀)
                      rw [Ty.weaken_substPath] at hu'
                      rw [Ty.rename_id]
                      exact .intro hσ (.tm hu') (tmBacked_subst_arg hKb.1 hrb) hK' hKb.2
  | app hlk hlam =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hΓ := hσ.plain.wf
          cases hr with
          | app he hp hQ hq =>
              cases he with
              | ret hw =>
                  rcases VwTy.canon_all hΓ hw with
                    ⟨p'', l₀, D, e, hs, hl, hconv⟩ | ⟨c', d', w', S₁, e, _⟩
                  · cases e
                    have hp' : _ = _ := hp
                    subst hp'
                    have hs' := (lsteps_iff_src hσ.plain).2 hlk
                    obtain ⟨T₀, D', hv, hl', hco⟩ := hlam.typed hσ.plain
                    obtain ⟨e₁, e₂⟩ := Reaches.unique hΓ ⟨hs, hl⟩ ⟨hs', hl'⟩
                    subst e₁
                    subst e₂
                    cases hco with
                    | none =>
                        rw [Ty.rename_id]
                        exact beta_ok hσ hv hconv hQ hq hK (LamAt.backed hσ hlam).1 hrb.2 hKb
                  · cases e
  | appFld hlk hlam =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hΓ := hσ.plain.wf
          cases hr with
          | appR he hp hQ hq =>
              cases he with
              | ret hw =>
                  rcases VwTyR.canon_all hΓ hw with
                    ⟨p'', l₀, S₁, t₁, c₁, T₀, e, hs, hlam₀, hv, hconv⟩ | ⟨c', d', w', S₁, e, _⟩
                  · cases e
                    have hp' : _ = _ := hp
                    subst hp'
                    have hs' := (lsteps_iff_src hσ.plain).2 hlk
                    obtain ⟨_, D₀, _, hl₀, _⟩ := hlam₀.typed hσ.plain
                    obtain ⟨_, D', _, hl', _⟩ := hlam.typed hσ.plain
                    obtain ⟨e₁, _⟩ := Reaches.unique hΓ ⟨hs, hl₀⟩ ⟨hs', hl'⟩
                    subst e₁
                    obtain ⟨rfl, rfl, _⟩ := hlam₀.unique hlam
                    rw [Ty.rename_id]
                    exact beta_ok hσ hv hconv hQ hq hK (LamAt.backed hσ hlam).1 hrb.2 hKb
                  · cases e


/-- Every machine step keeps the invariant. -/
theorem MStep.preservation {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {ρ : Rename s s'} {A : Ty s}
    (h : Ok c A) (hs : MStep c c' ρ) : Ok c' (A.rename ρ) := by
  cases hs with
  | adm ha =>
      rw [Ty.rename_id]
      exact ha.preservation h
  | real hr => exact hr.preservation h


/-- **A configuration that satisfies the invariant is final or takes a step.** -/
theorem Ok.progress {s : Sig} {c : Cfg s} {A : Ty s} (h : Ok c A) :
    Final c ∨ ∃ (s' : Sig) (c' : Cfg s') (ρ : Rename s s'), MStep c c' ρ := by
  cases h with
  | intro hσ hr hrb hK hKb =>
      have hΓ := hσ.plain.wf
      cases hr with
      | @tm t T ht =>
          cases t with
          | path p P =>
              cases hK with
              | nil _ => exact .inl .path
              | lett _ _ _ => exact .inr ⟨_, _, _, .real .letPath⟩
              | co _ _ => exact .inr ⟨_, _, _, .adm .coPath⟩
          | val v c =>
              cases hK with
              | nil _ => exact .inl .val
              | lett _ _ _ => exact .inr ⟨_, _, _, .real .letVal⟩
              | co _ _ => exact .inr ⟨_, _, _, .adm .coVal⟩
          | valS T' ds M c =>
              cases hK with
              | nil _ => exact .inl .valS
              | lett _ _ _ => exact .inr ⟨_, _, _, .real .letValS⟩
              | co _ _ => exact .inr ⟨_, _, _, .adm .coValS⟩
          | app p P q Q => exact .inr ⟨_, _, _, .adm .focus⟩
          | lett t u =>
              -- a direct `let` of a sealed literal allocates; any other `let` is focused
              cases t with
              | valS T' ds M c => exact .inr ⟨_, _, _, .real .letS⟩
              | path _ _ => exact .inr ⟨_, _, _, .adm (.lett trivial)⟩
              | val _ _ => exact .inr ⟨_, _, _, .adm (.lett trivial)⟩
              | app _ _ _ _ => exact .inr ⟨_, _, _, .adm (.lett trivial)⟩
              | lett _ _ => exact .inr ⟨_, _, _, .adm (.lett trivial)⟩
              | cast _ _ => exact .inr ⟨_, _, _, .adm (.lett trivial)⟩
          | cast t c => exact .inr ⟨_, _, _, .adm .cast⟩
      | app he hp hQ hq =>
          rcases he.progress hΓ hrb.1 with ⟨w, e⟩ | ⟨e', hstep⟩
          · subst e
            cases he with
            | ret hw =>
                rcases VwTy.canon_all hΓ hw with
                  ⟨p', l, D, e, hs, hl, hconv⟩ | ⟨c', d', w', S₁, e, _⟩
                · subst e
                  have hp' : _ = _ := hp
                  subst hp'
                  -- the declared type of the location is a function type: a lambda is stored
                  obtain ⟨S', U', e, _⟩ := hconv.all_left
                  subst e
                  obtain ⟨S₀, t, oc, hlam⟩ := hl.lam hσ.plain
                  have hlk := hs.src hσ.plain
                  cases oc with
                  | none => exact .inr ⟨_, _, _, .real (.app hlk hlam)⟩
                  | some c => exact .inr ⟨_, _, _, .adm (.opn hlk hlam)⟩
                · subst e
                  exact .inr ⟨_, _, _, .adm .peel⟩
          · -- the evidence step of the typed head is a runtime step of the store
            exact .inr ⟨_, _, _, .adm (.ev ((SStep.iff_step hσ).2 hstep))⟩
      | appR he hp hQ hq =>
          rcases he.progress hΓ hrb.1 with ⟨w, e⟩ | ⟨e', hstep⟩
          · subst e
            cases he with
            | ret hw =>
                rcases VwTyR.canon_all hΓ hw with
                  ⟨p', l, S₀, t, c₀, T₀, e, hs, hlam, _⟩ | ⟨c', d', w', S₁, e, _⟩
                · subst e
                  have hp' : _ = _ := hp
                  subst hp'
                  exact .inr ⟨_, _, _, .real (.appFld (hs.src hσ.plain) hlam)⟩
                · subst e
                  exact .inr ⟨_, _, _, .adm .peelR⟩
          · exact .inr ⟨_, _, _, .adm (.evR ((SStep.iff_step hσ).2 hstep))⟩


/-- **Every closed admissible term**, at the relation "equality" and the empty seal table, starts
in a configuration that satisfies the invariant at its type. -/
theorem Ok.init {t : ATm []} {A : Ty []} (h : Adm (Eq : PRel []) .nil SealTab.empty t A) :
    Ok (Cfg.init t) A := by
  have hσ : NStoreTy NStore.nil Ctx.nil := .nil
  have hJ := Joinable.admissible hσ.plain.wf
  refine .intro hσ (.tm (h.1.mono ?_)) h.2 (.nil (Conv.refl hJ A)) trivial
  intro p q e
  subst e
  exact hJ.refl p


end CoPDotMachW

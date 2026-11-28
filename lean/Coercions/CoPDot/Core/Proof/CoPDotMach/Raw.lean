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

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotMach/Raw.lean` of the frozen GDOT-80 package (sha256 `268ca57aa8431986d00e17996a150e142211c7f3e53558a3a107ef08763cdccb`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotMach.Raw` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe5/CoPDotMach/Raw.lean` (sha256 `5151efdbedf29eb52f53bc891c083908d76598f157eaefc957f90870cf804f56`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotMachW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv Head)

open CoPDotAnnW

open CoPDotEvalW

open CoPDotStoreW (AStore StoreTy LitAt LamAt FieldCo)

section


variable {s : Sig} {σ : AStore s} {Γ : Ctx s} {Ξ : SealTab s} (hΓ : WF Γ)

include hΓ


theorem VwTyR.pre {w : View s} {T T' : Ty s} (h : VwTyR σ Γ Ξ w T)
    (hr : ResStar Γ w.path T' T) : VwTyR σ Γ Ξ w T' := by
  cases h with
  | raw hs hlam hv h₀ => exact .raw hs hlam hv (hr.trans hΓ h₀)
  | top hw h₀ => exact .top hw (hr.trans hΓ h₀)
  | wrap hw hc h₀ => exact .wrap hw hc (hr.trans hΓ h₀)
  | inj hm hw h₀ => exact .inj hm hw (hr.trans hΓ h₀)


/-- Raw view typing is closed under conversion. -/
theorem VwTyR.conv {w : View s} {T T' : Ty s} (h : VwTyR σ Γ Ξ w T)
    (hc : Conv (Joinable Γ) T' T) : VwTyR σ Γ Ξ w T' :=
  h.pre hΓ (.refl hc)


theorem VwTyR.back {w : View s} {T M : Ty s} (h : VwTyR σ Γ Ξ w M)
    (hr : Res Γ w.path T M) : VwTyR σ Γ Ξ w T :=
  h.pre hΓ (ResStar.cons hΓ hr (ResStar.rfl' hΓ M))


/-- **Forward resolution, with suspensions.**  The accepted `VwTyR.fwd` said: a raw view at `T`
is a raw view at `M` when `T ▷ M`.  With suspensions that is false.  What is true: the view is a
raw view at `M`, **or** it is a suspension labelled `(l, A)` and `T` is convertible to the
selection `l.A` at its anchor.  In the second case the evaluator forces (`up_force`). -/
theorem VwTyR.fwd' {w : View s} {T M : Ty s} (h : VwTyR σ Γ Ξ w T)
    (hr : Res Γ w.path T M) :
    VwTyR σ Γ Ξ w M ∨ ∃ (l : Path s) (A : Label) (w₀ : View s), w = .inj l A w₀ ∧
      Conv (Joinable Γ) T (.sel l A) := by
  have hJ := Joinable.admissible hΓ
  cases h with
  | raw hs hlam hv h₀ =>
      rcases h₀.inv hΓ hr with hc | h'
      · exact (hr.not_conv_normal hc
          ⟨by simp [CoPDotProbeW.head], by simp [CoPDotProbeW.head]⟩).elim
      · exact .inl (.raw hs hlam hv h')
  | top hw h₀ =>
      rcases h₀.inv hΓ hr with hc | h'
      · exact (hr.not_conv_normal hc
          ⟨by simp [CoPDotProbeW.head], by simp [CoPDotProbeW.head]⟩).elim
      · exact .inl (.top hw h')
  | wrap hw hc₀ h₀ =>
      rcases h₀.inv hΓ hr with hc | h'
      · exact (hr.not_conv_normal hc (Wrap.target_normal hJ _ hc₀)).elim
      · exact .inl (.wrap hw hc₀ h')
  | inj hm hw h₀ =>
      rcases h₀.inv hΓ hr with hc | h'
      · exact .inr ⟨_, _, _, rfl, hc⟩
      · exact .inl (.inj hm hw h')


/-- The unfolding of a recursive type always retypes a raw view: a recursive type is not
convertible to a selection. -/
theorem VwTyR.fwd_mu {w : View s} {T₀ : Ty (s,x)} (h : VwTyR σ Γ Ξ w (.mu T₀)) :
    VwTyR σ Γ Ξ w (T₀.substPath w.path) := by
  rcases h.fwd' hΓ .mu with h' | ⟨_, _, _, _, hc⟩
  · exact h'
  · exact absurd hc.head_eq (by simp [CoPDotProbeW.head])


/-- **GDOT-80-R2**: a raw view at `μ(z. T↑)` is a raw view at `T`. -/
theorem VwTyR.unmu {w : View s} {T : Ty s} (h : VwTyR σ Γ Ξ w (.mu T.weaken)) :
    VwTyR σ Γ Ξ w T := by
  have h' := h.fwd_mu hΓ
  rwa [PDotU.Ty.weaken_substPath] at h'


/-- **GDOT-80-R2**: a returned raw state at `μ(z. T↑)` is at `T`; the raw-phase view account of
`unmu` (`UnmuViewRawW`). -/
theorem EvTyR.unmu {w : View s} {T : Ty s} (h : EvTyR σ Γ Ξ (.ret w) (.mu T.weaken)) :
    EvTyR σ Γ Ξ (.ret w) T := by
  cases h with
  | ret hw => exact .ret (VwTyR.unmu hΓ hw)  -- **GDOT-80-R2**


omit hΓ in

/-- **The payload of a raw suspension is raw-typed at the claimed lower bound of its seal**, at
whatever type the suspension itself is viewed, `⊤` included. -/
theorem VwTyR.inj_inv {l : Path s} {A : Label} {w₀ : View s} :
    ∀ {w : View s} {T : Ty s}, VwTyR σ Γ Ξ w T → w = .inj l A w₀ →
      ∃ m, Ξ l A = some m ∧ VwTyR σ Γ Ξ w₀ m.L := by
  intro w T h
  induction h with
  | raw _ _ _ _ => intro e; cases e
  | top _ _ ih => exact ih
  | wrap _ _ _ _ => intro e; cases e
  | inj hm hw _ _ =>
      intro e
      injection e with e₁ e₂ e₃
      subst e₁; subst e₂; subst e₃
      exact ⟨_, hm, hw⟩


/-- No raw view has the type `⊥`. -/
theorem VwTyR.no_bot {w : View s} : ¬ VwTyR σ Γ Ξ w .bot := by
  intro h
  have hJ := Joinable.admissible hΓ
  have hn : ∀ {p : Path s} {X : Ty s}, ResStar Γ p .bot X → Conv (Joinable Γ) .bot X :=
    fun hr => hr.normal (by simp [CoPDotProbeW.head]) (by simp [CoPDotProbeW.head])
  cases h with
  | raw _ _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | top _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | inj _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | wrap _ hc h₀ =>
      have e := (hn h₀).head_eq
      rcases Wrap.head_cases hJ _ hc with h | ⟨A, h⟩ | ⟨a, h⟩ | h | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbeW.head])


/-- **GDOT-80**: no raw view has a singleton type: the raw rules conclude at a type that resolves
to a function type, `⊤`, the target of a wrapper's coercion or a selection. -/
theorem VwTyR.no_sngl {w : View s} {q : Path s} : ¬ VwTyR σ Γ Ξ w (.sngl q) := by
  intro h
  have hJ := Joinable.admissible hΓ
  have hn : ∀ {p : Path s} {X : Ty s}, ResStar Γ p (.sngl q) X → Conv (Joinable Γ) (.sngl q) X :=
    fun hr => hr.normal (by simp [CoPDotProbeW.head]) (by simp [CoPDotProbeW.head])
  cases h with
  | raw _ _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | top _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | inj _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | wrap _ hc h₀ =>
      have e := (hn h₀).head_eq
      rcases Wrap.head_cases hJ _ hc with h | ⟨A, h⟩ | ⟨a, h⟩ | h | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbeW.head])


/-- A raw view at an intersection is a pair wrapper. -/
theorem VwTyR.canon_and {w : View s} {T₁ T₂ : Ty s} (h : VwTyR σ Γ Ξ w (.and T₁ T₂)) :
    ∃ (c d : Co s) (w' : View s) (S : Ty s), w = .wrap (.pair c d) w' ∧ VwTyR σ Γ Ξ w' S ∧
      CTy (Joinable Γ) Γ c S T₁ ∧ CTy (Joinable Γ) Γ d S T₂ := by
  have hJ := Joinable.admissible hΓ
  have hn : ∀ {p : Path s} {X : Ty s}, ResStar Γ p (.and T₁ T₂) X →
      Conv (Joinable Γ) (.and T₁ T₂) X :=
    fun hr => hr.normal (by simp [CoPDotProbeW.head]) (by simp [CoPDotProbeW.head])
  cases h with
  | raw _ _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | top _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | inj _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | @wrap k w' S N _ hw hc h₀ =>
      have hcN := hn h₀
      cases k with
      | inl =>
          -- **GDOT-80**: a union wrapper has a union target
          obtain ⟨T', U', _, hN⟩ := inv_inl hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | inr =>
          obtain ⟨T', U', _, hN⟩ := inv_inr hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | pair c d =>
          obtain ⟨T, U, hN, hc₁, hc₂⟩ := inv_pair hJ hc
          obtain ⟨hT, hU⟩ : Conv (Joinable Γ) T₁ T ∧ Conv (Joinable Γ) T₂ U := by
            obtain ⟨C₁, C₂, e, h₁, h₂⟩ := (Conv.trans hJ hcN (Conv.symm hJ hN)).and_left
            cases e
            exact ⟨h₁, h₂⟩
          exact ⟨c, d, w', S, rfl, hw, .conv hc₁ (Conv.refl hJ _) (Conv.symm hJ hT),
            .conv hc₂ (Conv.refl hJ _) (Conv.symm hJ hU)⟩
      | fld b c =>
          obtain ⟨T₁', U₁, _, hN, _⟩ := inv_fld hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | typ A c d =>
          obtain ⟨S₁, S₂, T₁', T₂', _, hN, _, _⟩ := inv_typ hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | all c d =>
          obtain ⟨S₁, S₂, T₁', T₂', _, hN⟩ := inv_all hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])


/-- **GDOT-80**: a raw view at a union is an injection of a raw view at one side. -/
theorem VwTyR.canon_or {w : View s} {T U : Ty s} (h : VwTyR σ Γ Ξ w (.or T U)) :
    (∃ w' : View s, w = .wrap .inl w' ∧ VwTyR σ Γ Ξ w' T) ∨
      (∃ w' : View s, w = .wrap .inr w' ∧ VwTyR σ Γ Ξ w' U) := by
  have hJ := Joinable.admissible hΓ
  have hn : ∀ {p : Path s} {X : Ty s}, ResStar Γ p (.or T U) X →
      Conv (Joinable Γ) (.or T U) X :=
    fun hr => hr.normal (by simp [CoPDotProbeW.head]) (by simp [CoPDotProbeW.head])
  cases h with
  | raw _ _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | top _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | inj _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | @wrap k w' S N _ hw hc h₀ =>
      have hcN := hn h₀
      cases k with
      | inl =>
          obtain ⟨T', U', hS, hN⟩ := inv_inl hJ hc
          obtain ⟨C₁, C₂, e, h₁, _⟩ := (Conv.trans hJ hcN (Conv.symm hJ hN)).or_left
          cases e
          exact .inl ⟨w', rfl, hw.conv hΓ (Conv.trans hJ h₁ (Conv.symm hJ hS))⟩
      | inr =>
          obtain ⟨T', U', hS, hN⟩ := inv_inr hJ hc
          obtain ⟨C₁, C₂, e, _, h₂⟩ := (Conv.trans hJ hcN (Conv.symm hJ hN)).or_left
          cases e
          exact .inr ⟨w', rfl, hw.conv hΓ (Conv.trans hJ h₂ (Conv.symm hJ hS))⟩
      | pair c d =>
          obtain ⟨T₁', U₁, hN, _, _⟩ := inv_pair hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | fld b c =>
          obtain ⟨T₁', U₁, _, hN, _⟩ := inv_fld hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | typ A c d =>
          obtain ⟨S₁, S₂, T₁', T₂', _, hN, _, _⟩ := inv_typ hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | all c d =>
          obtain ⟨S₁, S₂, T₁', T₂', _, hN⟩ := inv_all hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])


/-- A raw view at a function type is the raw closure, at a type convertible to the lambda's own
type, or an `all` wrapper. -/
theorem VwTyR.canon_all {w : View s} {S : Ty s} {U : Ty (s,x)} (h : VwTyR σ Γ Ξ w (.all S U)) :
    (∃ (p l : Path s) (S₀ : Ty s) (t : ATm (s,x)) (c : Co s) (T₀ : Ty (s,x)), w = .bare p ∧
        LSteps Γ p l ∧ LamAt σ l S₀ t (some c) ∧
        VTy (Joinable Γ) Γ (.lam S₀ t) (.all S₀ T₀) ∧
        Conv (Joinable Γ) (.all S U) (.all S₀ T₀)) ∨
    (∃ (c : Co s) (d : Co (s,x)) (w' : View s) (S₁ : Ty s), w = .wrap (.all c d) w' ∧
        VwTyR σ Γ Ξ w' S₁ ∧ CTy (Joinable Γ) Γ (.all c d) S₁ (.all S U)) := by
  have hJ := Joinable.admissible hΓ
  have hn : ∀ {p : Path s} {X : Ty s}, ResStar Γ p (.all S U) X →
      Conv (Joinable Γ) (.all S U) X :=
    fun hr => hr.normal (by simp [CoPDotProbeW.head]) (by simp [CoPDotProbeW.head])
  cases h with
  | raw hs hlam hv h₀ => exact .inl ⟨_, _, _, _, _, _, rfl, hs, hlam, hv, hn h₀⟩
  | top _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | inj _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbeW.head])
  | @wrap k w' S₀ N _ hw hc h₀ =>
      have hcN := hn h₀
      cases k with
      | inl =>
          -- **GDOT-80**: a union wrapper has a union target
          obtain ⟨T', U', _, hN⟩ := inv_inl hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | inr =>
          obtain ⟨T', U', _, hN⟩ := inv_inr hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | all c d =>
          exact .inr ⟨c, d, w', S₀, rfl, hw, .conv hc (Conv.refl hJ _) (Conv.symm hJ hcN)⟩
      | pair c d =>
          obtain ⟨T, U', hN, _, _⟩ := inv_pair hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | fld b c =>
          obtain ⟨T₁, U₁, _, hN, _⟩ := inv_fld hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])
      | typ A c d =>
          obtain ⟨S₁, S₂, T₁, T₂, _, hN, _, _⟩ := inv_typ hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbeW.head])


/-- Raw state typing is closed under conversion. -/
theorem EvTyR.conv {e : St s} {T' T : Ty s} (h : EvTyR σ Γ Ξ e T')
    (hc : Conv (Joinable Γ) T' T) : EvTyR σ Γ Ξ e T := by
  have hJ := Joinable.admissible hΓ
  cases h with
  | ret hw => exact .ret (hw.conv hΓ (Conv.symm hJ hc))
  | app he h₀ => exact .app he (.conv h₀ (Conv.refl hJ _) hc)
  | dn he hf h₀ => exact .dn he hf (Conv.trans hJ h₀ hc)
  | up he hf h₀ => exact .up he hf (Conv.trans hJ h₀ hc)
  | rp he hf h₀ => exact .rp he hf (Conv.trans hJ h₀ hc)
  | rq he hf h₀ => exact .rq he hf (Conv.trans hJ h₀ hc)
  | fold he h₀ => exact .fold he (Conv.trans hJ h₀ hc)
  | unfold he h₀ => exact .unfold he (Conv.trans hJ h₀ hc)


/-- **Every step of the evaluator keeps raw typing and the subject path**, for a backed state,
over a table whose seals are typed and backed.  The evidence positions step by the ordinary
preservation. -/
theorem Step.preservation_raw (hI : SealInv Γ Ξ) {e e' : St s} (hs : Step Γ Ξ e e') :
    ∀ {T : Ty s}, EvTyR σ Γ Ξ e T → e.Backed Ξ → EvTyR σ Γ Ξ e' T ∧ e'.path = e.path := by
  have hJ := Joinable.admissible hΓ
  induction hs with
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
  | dn_r hs' _ =>
      intro T h hb
      cases h with
      | dn he hf hc =>
          obtain ⟨hf', hp⟩ := Step.preservation hΓ hI hs' hf hb.2
          exact ⟨.dn he hf' (by rw [hp]; exact hc), rfl⟩
  | up_l _ ih =>
      intro T h hb
      cases h with
      | up he hf hc =>
          obtain ⟨he', hp⟩ := ih he hb.1
          exact ⟨.up he' hf hc, hp⟩
  | up_r hs' _ =>
      intro T h hb
      cases h with
      | up he hf hc =>
          obtain ⟨hf', hp⟩ := Step.preservation hΓ hI hs' hf hb.2
          exact ⟨.up (by rw [hp]; exact he) hf' hc, rfl⟩
  | rp_l _ ih =>
      intro T h hb
      cases h with
      | rp he hf hc =>
          obtain ⟨he', hp⟩ := ih he hb.1
          exact ⟨.rp he' hf hc, hp⟩
  | rp_r hs' _ =>
      intro T h hb
      cases h with
      | rp he hf hc =>
          obtain ⟨hf', hp⟩ := Step.preservation hΓ hI hs' hf hb.2
          exact ⟨.rp (by rw [hp]; exact he) hf' hc, rfl⟩
  | rq_l _ ih =>
      intro T h hb
      cases h with
      | rq he hf hc =>
          obtain ⟨he', hp⟩ := ih he hb.1
          exact ⟨.rq he' hf hc, hp⟩
  | rq_r hs' _ =>
      intro T h hb
      cases h with
      | rq he hf hc =>
          obtain ⟨hf', hp⟩ := Step.preservation hΓ hI hs' hf hb.2
          exact ⟨.rq he hf' (by rw [hp]; exact hc), rfl⟩
  | app_id =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw => exact ⟨.ret (hw.conv hΓ (Conv.symm hJ (inv_id hJ hc))), rfl⟩
  | app_top =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw => exact ⟨.ret (.top hw (.refl (Conv.symm hJ (inv_top hJ hc)))), rfl⟩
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
              obtain ⟨c', d', w', S', e, hw', hc₁, _⟩ :=
                VwTyR.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS))
              cases e
              exact ⟨.app (.ret hw') (.conv hc₁ (Conv.refl hJ _) hT), rfl⟩
  | app_p2_pair =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨T', U', hS, hT⟩ := inv_p2 hJ hc
              obtain ⟨c', d', w', S', e, hw', _, hc₂⟩ :=
                VwTyR.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS))
              cases e
              exact ⟨.app (.ret hw') (.conv hc₂ (Conv.refl hJ _) hT), rfl⟩
  | app_p1_both =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨T', U', hS, _⟩ := inv_p1 hJ hc
              obtain ⟨c', d', w', S', e, _⟩ := VwTyR.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS))
              cases e
  | app_p2_both =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨T', U', hS, _⟩ := inv_p2 hJ hc
              obtain ⟨c', d', w', S', e, _⟩ := VwTyR.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS))
              cases e
  | app_p1_bare =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨T', U', hS, _⟩ := inv_p1 hJ hc
              obtain ⟨c', d', w', S', e, _⟩ := VwTyR.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS))
              cases e
  | app_p2_bare =>
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨T', U', hS, _⟩ := inv_p2 hJ hc
              obtain ⟨c', d', w', S', e, _⟩ := VwTyR.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS))
              cases e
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
          exact ⟨.up (by rw [compile_path]; exact he.conv hΓ hS) (compile_typed hΓ hR hb.2) hT, rfl⟩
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
                    exact ⟨.ret (((hw.conv hΓ (Conv.symm hJ hS)).back hΓ
                      (.sel hs hl hcomp)).conv hΓ (Conv.symm hJ hc)), rfl⟩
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
                exact ⟨.app (.up he (.ret hw'') (Conv.refl hJ _))
                  (.conv hc₂ (Conv.refl hJ _) hc), rfl⟩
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
                    -- the subject is not a suspension at `A`: the resolution is a retyping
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
          exact ⟨.rp (by rw [compile_path]; exact he.conv hΓ hS) (compile_typed hΓ hP hb.2.1) hT, rfl⟩
  | app_rq =>
      intro T h hb
      cases h with
      | app he hc =>
          obtain ⟨q, U, hP, _, _, hS, hT⟩ := inv_rq hJ hc
          exact ⟨.rq (he.conv hΓ hS) (compile_typed hΓ hP hb.2.1) (by rw [compile_path]; exact hT), rfl⟩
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
  | @app_mu w c hn =>
      -- as in the ordinary phase: inversion under conversion, unfold the raw subject at its
      -- path, run the body instantiated at that path, fold
      intro T h hb
      cases h with
      | app he hc =>
          obtain ⟨T₁, T₂, hS, hT, _, hbody⟩ := inv_mu hJ hc
          have hu : EvTyR σ Γ Ξ (.unfold (.ret w)) (T₁.substPath w.path) :=
            .unfold (he.conv hΓ hS) (Conv.refl hJ _)
          exact ⟨.fold (.app hu (CoPDotStoreW.CTy.inst hJ.refl hn hbody w.path)) hT, rfl⟩
  | @up_force l₀ A w₀ r m hs hm =>
      -- **Forcing a raw suspension.**  The evidence leads to the anchor `l₀`, a literal location
      -- by the invariant; the payload is a raw view at the claimed lower bound; the lower
      -- coercion of the seal of that anchor takes it to the definition, which converts to the
      -- upper bound of the evidence.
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
                    obtain ⟨m', hm', hw₀⟩ := VwTyR.inj_inv hw rfl
                    rw [hm] at hm'
                    cases hm'
                    cases eD
                    have eV := Comp.unique (hl.shape_at hΓ) hcomp hcomp' rfl
                    cases eV
                    exact ⟨.app (.ret hw₀)
                      (.conv hcL (Conv.refl hJ _) (Conv.trans hJ (Conv.symm hJ hU) hc)), rfl⟩
                  · cases e
  | @up_skip l₀ A w₀ r l hs hloc hne =>
      -- **Skipping.**  The evidence leads to a location other than the anchor: a retyping
      obtain ⟨D, hl⟩ := hloc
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
                      obtain ⟨m, hm, _⟩ := VwTyR.inj_inv hw rfl
                      obtain ⟨R₀, V₀, hloc₀, _, _, _⟩ := hI.typed _ _ m hm
                      have hu := Reaches.unique hΓ
                        (Reaches.of_join hΓ hj ⟨.refl _, hloc₀⟩) ⟨hs, hl⟩
                      exact absurd hu.1.symm hne
                  · cases e
  | @app_dnS w l₀ A L =>
      -- a raw view is suspended: it becomes the payload, at the claimed lower bound
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨hS, hT⟩ := inv_dnS hJ hc
              obtain ⟨m, hm, eL⟩ := hb.2
              subst eL
              exact ⟨.ret (.inj hm (hw.conv hΓ (Conv.symm hJ hS)) (.refl (Conv.symm hJ hT))), rfl⟩
  -- **GDOT-80**: the new steps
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
              rcases VwTyR.canon_or hΓ (hw.conv hΓ (Conv.symm hJ hS)) with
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
              rcases VwTyR.canon_or hΓ (hw.conv hΓ (Conv.symm hJ hS)) with
                ⟨w', e, _⟩ | ⟨w', e, hw'⟩
              · cases e
              · cases e
                exact ⟨.app (.ret hw') hc₂, rfl⟩
  | app_sself =>
      -- a raw view is never at a singleton
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨T₀, hS, _, _⟩ := inv_sself hJ hc
              exact (VwTyR.no_sngl hΓ (hw.conv hΓ (Conv.symm hJ hS))).elim
  | app_unmu =>  -- **GDOT-80-R2**
      -- **GDOT-80-R2**: the view is kept (`VwTyR.unmu`)
      intro T h hb
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨X, hS, hT⟩ := inv_unmu hJ hc
              exact ⟨.ret ((VwTyR.unmu hΓ (hw.conv hΓ (Conv.symm hJ hS))).conv hΓ
                (Conv.symm hJ hT)), rfl⟩
  | _ =>
      intro T h hb
      cases h


/-- Progress in the raw phase, for a backed state. -/
theorem EvTyR.progress {e : St s} {T : Ty s} (h : EvTyR σ Γ Ξ e T) :
    e.Backed Ξ → (∃ w, e = .ret w) ∨ ∃ e', Step Γ Ξ e e' := by
  have hJ := Joinable.admissible hΓ
  induction h with
  | ret _ => exact fun _ => .inl ⟨_, rfl⟩
  | @app e c S T he hc ih =>
      intro hb
      rcases ih hb.1 with ⟨w, e⟩ | ⟨e', hs⟩
      · subst e
        cases he with
        | ret hw =>
            cases c with
            | id => exact .inr ⟨_, .app_id⟩
            | top => exact .inr ⟨_, .app_top⟩
            | bot => exact (VwTyR.no_bot hΓ (hw.conv hΓ (Conv.symm hJ (inv_bot hJ hc)))).elim
            | seq c d => exact .inr ⟨_, .app_seq⟩
            | case c d =>
                -- **GDOT-80**
                obtain ⟨T', U', hS, _, _⟩ := inv_case hJ hc
                rcases VwTyR.canon_or hΓ (hw.conv hΓ (Conv.symm hJ hS)) with
                  ⟨w', e, _⟩ | ⟨w', e, _⟩
                · subst e; exact .inr ⟨_, .app_case_inl⟩
                · subst e; exact .inr ⟨_, .app_case_inr⟩
            | p1 =>
                obtain ⟨T', U', hS, _⟩ := inv_p1 hJ hc
                obtain ⟨c, d, w', S', e, _⟩ := VwTyR.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS))
                subst e
                exact .inr ⟨_, .app_p1_pair⟩
            | unmu => exact .inr ⟨_, .app_unmu⟩  -- **GDOT-80-R2**: the step has no premise
            | inl => exact .inr ⟨_, .app_inl⟩  -- **GDOT-80**
            | p2 =>
                obtain ⟨T', U', hS, _⟩ := inv_p2 hJ hc
                obtain ⟨c, d, w', S', e, _⟩ := VwTyR.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS))
                subst e
                exact .inr ⟨_, .app_p2_pair⟩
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
                obtain ⟨_, _, _, _, hn, _⟩ := inv_mu hJ hc
                exact .inr ⟨_, .app_mu hn⟩
            | dnS p A L =>
                -- the suspension step asks nothing of the anchor
                exact .inr ⟨_, .app_dnS⟩
      · exact .inr ⟨_, .app_c hs⟩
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
  | dn _ hf _ ih =>
      intro hb
      rcases ih hb.1 with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases hf.progress hΓ hb.2 with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂
          cases hf with
          | ret hw₂ =>
              rcases VwTy.canon_typ hΓ hw₂ with ⟨p, l, R, V, e, _⟩ | ⟨c, d, w', S₁, T₁, e, _⟩
              · subst e; exact .inr ⟨_, .dn_bare⟩
              · subst e; exact .inr ⟨_, .dn_typ⟩
        · exact .inr ⟨_, .dn_r hs⟩
      · exact .inr ⟨_, .dn_l hs⟩
  | @up e f A S₀ T₀ T he hf _ ih =>
      intro hb
      rcases ih hb.1 with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases hf.progress hΓ hb.2 with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂
          cases hf with
          | ret hw₂ =>
              rcases VwTy.canon_typ hΓ hw₂ with
                ⟨p, l, R, V, e, hs, hl, _⟩ | ⟨c, d, w', S₁, T₁, e, _⟩
              · subst e
                -- bare evidence: its path leads to the location `l`.  Which of the three
                -- projections applies is decided by the subject and by that location
                cases w₁ with
                | inj l₀ A' w₀ =>
                    by_cases hA : A' = A
                    · subst hA
                      by_cases hl' : l = l₀
                      · subst hl'
                        cases he with
                        | ret hw =>
                            obtain ⟨m, hm, _⟩ := VwTyR.inj_inv hw rfl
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
  | rp _ hf _ ih =>
      intro hb
      rcases ih hb.1 with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases hf.progress hΓ hb.2 with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂; exact .inr ⟨_, .rp_ret⟩
        · exact .inr ⟨_, .rp_r hs⟩
      · exact .inr ⟨_, .rp_l hs⟩
  | rq _ hf _ ih =>
      intro hb
      rcases ih hb.1 with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases hf.progress hΓ hb.2 with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂; exact .inr ⟨_, .rq_ret⟩
        · exact .inr ⟨_, .rq_r hs⟩
      · exact .inr ⟨_, .rq_l hs⟩


end


end CoPDotMachW

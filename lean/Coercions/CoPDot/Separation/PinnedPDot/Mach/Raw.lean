import Coercions.CoPDot.Separation.PinnedPDot.Store.SourceLookup

/-!
# The raw phase of the evaluator

The evaluator of probe 3 is used as it is: the same views, the same states, the same `Step`.
What is new is a second reading of a view, used after a function field has been opened.

In the **ordinary** phase a bare view `⟨p⟩` whose lookup ends at a function field stands for that
field at its declared type; this is `VwTy` of probe 3.  In the **raw** phase the same bare view
stands for the stored lambda at its **own** function type, before the field's stored coercion.
This is the raw field closure of the design.  The phase is not a mark on the view.  It is carried
by the state that holds the view: the application state of the machine (`Machine.lean`) and, for
typing, the judgment used.  So no view constructor is added, ordinary evaluation is literally the
accepted evaluator, and a raw closure cannot occur inside an ordinary state.

* `VwTyR σ Γ w T`, raw view typing: `raw` (the base: the subject's lookup ends at a lambda
  **field** read from the store by `LamAt … (some c)`, the lambda is typed exactly at its own
  type, and `T` resolves to that type), `top`, `wrap`.  There is no rule for `both` or `fldI`, and
  no base rule for a root lambda: a root lambda has no stored coercion and is never raw.
* `RawBase σ Γ w`: `w` is wrappers over a bare path whose lookup ends at a lambda field.
  `VwTyR.base`: every raw-typed view has this shape, so the raw closure stays in subject position.
* `EvTyR σ Γ e T`, raw state typing: `ret`, `app`, `dn`, `up`, `rp`, `rq`.  The subject position
  is raw; the evidence positions (the second state of `dn`, `up`, `rp`, `rq`) are typed by the
  ordinary `EvTy`.  No other state former is raw-typed.  `RawSt` is the shape this gives a state
  (`EvTyR.shape`).
* Lemmas as for ordinary views: `VwTyR.pre`, `conv`, `back`, `fwd`; canonical forms
  `VwTyR.no_bot`, `canon_and` (only a pair wrapper), `canon_all` (the raw closure at a type
  convertible to its own type, or an `all` wrapper); transport `VwTyR.repath`.
* `Step.preservation_raw`: every step of the evaluator keeps raw typing and the subject path.
  `EvTyR.progress`.  The measure of probe 3, `Step.measure_lt`, has no typing hypothesis and
  applies unchanged.

Hypotheses.  Preservation, progress and the canonical forms need `WF Γ` only: the store occurs in
the rules through the reading `LamAt` and is carried, not inspected.  `RawBase.live` and transport
need a typed store, to know that the place where the lambda was read is a context location.
-/

namespace PinnedPDot.Mach

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv Head)
open PinnedPDot.Ann
open PinnedPDot.Eval
open PinnedPDot.Store (AStore StoreTy LitAt LamAt FieldCo)

/-! ## Raw typing -/

/-- Wrappers over a bare path whose lookup ends at a lambda field. -/
inductive RawBase {s : Sig} (σ : AStore s) (Γ : Ctx s) : View s → Prop where
  | bare {p l : Path s} {S : Ty s} {t : ATm (s,x)} {c : Co s} :
      LSteps Γ p l → LamAt σ l S t (some c) → RawBase σ Γ (.bare p)
  | wrap {k : Wrap s} {w : View s} : RawBase σ Γ w → RawBase σ Γ (.wrap k w)

/-- `σ; Γ ⊨° w : T`, typing of a view read in the raw phase. -/
inductive VwTyR {s : Sig} (σ : AStore s) (Γ : Ctx s) : View s → Ty s → Prop where
  /-- V-Raw: the lambda field that the subject reaches, at the lambda's own type. -/
  | raw {p l : Path s} {S : Ty s} {t : ATm (s,x)} {c : Co s} {T₀ : Ty (s,x)} {T : Ty s} :
      LSteps Γ p l → LamAt σ l S t (some c) → VTy (Joinable Γ) Γ (.lam S t) (.all S T₀) →
      ResStar Γ p T (.all S T₀) → VwTyR σ Γ (.bare p) T
  /-- V-Top, for a view of raw shape. -/
  | top {w : View s} {T : Ty s} : ResStar Γ w.path T .top → RawBase σ Γ w → VwTyR σ Γ w T
  /-- V-Wrap. -/
  | wrap {k : Wrap s} {w : View s} {S N T : Ty s} :
      VwTyR σ Γ w S → CTy (Joinable Γ) Γ k.co S N → ResStar Γ w.path T N →
      VwTyR σ Γ (.wrap k w) T

/-- `σ; Γ ⊨° e : T`, typing of a state whose subject position is raw. -/
inductive EvTyR {s : Sig} (σ : AStore s) (Γ : Ctx s) : St s → Ty s → Prop where
  | ret {w : View s} {T : Ty s} : VwTyR σ Γ w T → EvTyR σ Γ (.ret w) T
  | app {e : St s} {c : Co s} {S T : Ty s} :
      EvTyR σ Γ e S → CTy (Joinable Γ) Γ c S T → EvTyR σ Γ (.app e c) T
  | dn {e f : St s} {A : Label} {S₀ T₀ T : Ty s} :
      EvTyR σ Γ e S₀ → EvTy Γ f (.rcd (.typ A S₀ T₀)) → Conv (Joinable Γ) (.sel f.path A) T →
      EvTyR σ Γ (.dn e A f) T
  | up {e f : St s} {A : Label} {S₀ T₀ T : Ty s} :
      EvTyR σ Γ e (.sel f.path A) → EvTy Γ f (.rcd (.typ A S₀ T₀)) → Conv (Joinable Γ) T₀ T →
      EvTyR σ Γ (.up e A f) T
  | rp {e f : St s} {q : Path s} {H : Ty (s,x)} {T : Ty s} :
      EvTyR σ Γ e (H.substPath f.path) → EvTy Γ f (.sngl q) →
      Conv (Joinable Γ) (H.substPath q) T → EvTyR σ Γ (.rp e f) T
  | rq {e f : St s} {q : Path s} {H : Ty (s,x)} {T : Ty s} :
      EvTyR σ Γ e (H.substPath q) → EvTy Γ f (.sngl q) →
      Conv (Joinable Γ) (H.substPath f.path) T → EvTyR σ Γ (.rq e f) T

/-! ## The shape of a raw view -/

theorem VwTyR.base {s : Sig} {σ : AStore s} {Γ : Ctx s} {w : View s} {T : Ty s}
    (h : VwTyR σ Γ w T) : RawBase σ Γ w := by
  induction h with
  | raw hs hlam _ _ => exact .bare hs hlam
  | top _ hb => exact hb
  | wrap _ _ _ ih => exact .wrap ih

theorem RawBase.ok {s : Sig} {σ : AStore s} {Γ : Ctx s} {w : View s} (h : RawBase σ Γ w) :
    w.Ok := by
  induction h with
  | bare _ _ => exact .bare
  | wrap _ ih => exact .wrap ih

/-- The subject of a raw view is live, over a typed store. -/
theorem RawBase.live {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {w : View s}
    (h : RawBase σ Γ w) : Live Γ w.path := by
  induction h with
  | bare hs hlam =>
      obtain ⟨_, D, _, hl, _⟩ := hlam.typed hσ
      exact Reaches.live hσ.wf _ ⟨hs, hl⟩
  | wrap _ ih => exact ih

/-- Transport of a raw shape to a joinable subject. -/
theorem RawBase.repath {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {w : View s}
    (h : RawBase σ Γ w) : ∀ p : Path s, Joinable Γ p w.path → RawBase σ Γ (w.repath p) := by
  induction h with
  | bare hs hlam =>
      intro p hj
      obtain ⟨_, D, _, hl, _⟩ := hlam.typed hσ
      exact .bare (Reaches.of_join hσ.wf hj ⟨hs, hl⟩).1 hlam
  | wrap _ ih =>
      intro p hj
      exact .wrap (ih p hj)

/-- The shape of a state in the raw phase: the raw closure is in subject position, under
coercion applications and the bounds and replacement formers.  This is the predicate `Raw e` of
the design, with the lookup condition of `RawBase` at its base. -/
inductive RawSt {s : Sig} (σ : AStore s) (Γ : Ctx s) : St s → Prop where
  | ret {w : View s} : RawBase σ Γ w → RawSt σ Γ (.ret w)
  | app {e : St s} {c : Co s} : RawSt σ Γ e → RawSt σ Γ (.app e c)
  | dn {e f : St s} {A : Label} : RawSt σ Γ e → RawSt σ Γ (.dn e A f)
  | up {e f : St s} {A : Label} : RawSt σ Γ e → RawSt σ Γ (.up e A f)
  | rp {e f : St s} : RawSt σ Γ e → RawSt σ Γ (.rp e f)
  | rq {e f : St s} : RawSt σ Γ e → RawSt σ Γ (.rq e f)

/-- A raw-typed state has the raw shape. -/
theorem EvTyR.shape {s : Sig} {σ : AStore s} {Γ : Ctx s} {e : St s} {T : Ty s}
    (h : EvTyR σ Γ e T) : RawSt σ Γ e := by
  induction h with
  | ret hw => exact .ret hw.base
  | app _ _ ih => exact .app ih
  | dn _ _ _ ih => exact .dn ih
  | up _ _ _ ih => exact .up ih
  | rp _ _ _ ih => exact .rp ih
  | rq _ _ _ ih => exact .rq ih

/-! ## Moving the type -/

section

variable {s : Sig} {σ : AStore s} {Γ : Ctx s} (hΓ : WF Γ)
include hΓ

theorem VwTyR.pre {w : View s} {T T' : Ty s} (h : VwTyR σ Γ w T)
    (hr : ResStar Γ w.path T' T) : VwTyR σ Γ w T' := by
  cases h with
  | raw hs hlam hv h₀ => exact .raw hs hlam hv (hr.trans hΓ h₀)
  | top h₀ hb => exact .top (hr.trans hΓ h₀) hb
  | wrap hw hc h₀ => exact .wrap hw hc (hr.trans hΓ h₀)

/-- Raw view typing is closed under conversion. -/
theorem VwTyR.conv {w : View s} {T T' : Ty s} (h : VwTyR σ Γ w T)
    (hc : Conv (Joinable Γ) T' T) : VwTyR σ Γ w T' :=
  h.pre hΓ (.refl hc)

theorem VwTyR.back {w : View s} {T M : Ty s} (h : VwTyR σ Γ w M)
    (hr : Res Γ w.path T M) : VwTyR σ Γ w T :=
  h.pre hΓ (ResStar.cons hΓ hr (ResStar.rfl' hΓ M))

theorem VwTyR.fwd {w : View s} {T M : Ty s} (h : VwTyR σ Γ w T)
    (hr : Res Γ w.path T M) : VwTyR σ Γ w M := by
  have hJ := Joinable.admissible hΓ
  cases h with
  | raw hs hlam hv h₀ =>
      rcases h₀.inv hΓ hr with hc | h'
      · exact (hr.not_conv_normal hc
          ⟨by simp [CoPDotProbe.head], by simp [CoPDotProbe.head]⟩).elim
      · exact .raw hs hlam hv h'
  | top h₀ hb =>
      rcases h₀.inv hΓ hr with hc | h'
      · exact (hr.not_conv_normal hc
          ⟨by simp [CoPDotProbe.head], by simp [CoPDotProbe.head]⟩).elim
      · exact .top h' hb
  | wrap hw hc₀ h₀ =>
      rcases h₀.inv hΓ hr with hc | h'
      · exact (hr.not_conv_normal hc (Wrap.target_normal hJ _ hc₀)).elim
      · exact .wrap hw hc₀ h'

/-! ## Canonical forms -/

/-- No raw view has the type `⊥`. -/
theorem VwTyR.no_bot {w : View s} : ¬ VwTyR σ Γ w .bot := by
  intro h
  have hJ := Joinable.admissible hΓ
  have hn : ∀ {p : Path s} {X : Ty s}, ResStar Γ p .bot X → Conv (Joinable Γ) .bot X :=
    fun hr => hr.normal (by simp [CoPDotProbe.head]) (by simp [CoPDotProbe.head])
  cases h with
  | raw _ _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | top h₀ _ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | wrap _ hc h₀ =>
      have e := (hn h₀).head_eq
      rcases Wrap.head_cases hJ _ hc with h | ⟨A, h⟩ | ⟨a, h⟩ | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbe.head])

/-- A raw view at an intersection is a pair wrapper. -/
theorem VwTyR.canon_and {w : View s} {T₁ T₂ : Ty s} (h : VwTyR σ Γ w (.and T₁ T₂)) :
    ∃ (c d : Co s) (w' : View s) (S : Ty s), w = .wrap (.pair c d) w' ∧ VwTyR σ Γ w' S ∧
      CTy (Joinable Γ) Γ c S T₁ ∧ CTy (Joinable Γ) Γ d S T₂ := by
  have hJ := Joinable.admissible hΓ
  have hn : ∀ {p : Path s} {X : Ty s}, ResStar Γ p (.and T₁ T₂) X →
      Conv (Joinable Γ) (.and T₁ T₂) X :=
    fun hr => hr.normal (by simp [CoPDotProbe.head]) (by simp [CoPDotProbe.head])
  cases h with
  | raw _ _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | top h₀ _ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | @wrap k w' S N _ hw hc h₀ =>
      have hcN := hn h₀
      cases k with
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
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbe.head])
      | typ A c d =>
          obtain ⟨S₁, S₂, T₁', T₂', _, hN, _, _⟩ := inv_typ hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbe.head])
      | all c d =>
          obtain ⟨S₁, S₂, T₁', T₂', _, hN⟩ := inv_all hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbe.head])

/-- A raw view at a function type is the raw closure, at a type convertible to the lambda's own
type, or an `all` wrapper. -/
theorem VwTyR.canon_all {w : View s} {S : Ty s} {U : Ty (s,x)} (h : VwTyR σ Γ w (.all S U)) :
    (∃ (p l : Path s) (S₀ : Ty s) (t : ATm (s,x)) (c : Co s) (T₀ : Ty (s,x)), w = .bare p ∧
        LSteps Γ p l ∧ LamAt σ l S₀ t (some c) ∧
        VTy (Joinable Γ) Γ (.lam S₀ t) (.all S₀ T₀) ∧
        Conv (Joinable Γ) (.all S U) (.all S₀ T₀)) ∨
    (∃ (c : Co s) (d : Co (s,x)) (w' : View s) (S₁ : Ty s), w = .wrap (.all c d) w' ∧
        VwTyR σ Γ w' S₁ ∧ CTy (Joinable Γ) Γ (.all c d) S₁ (.all S U)) := by
  have hJ := Joinable.admissible hΓ
  have hn : ∀ {p : Path s} {X : Ty s}, ResStar Γ p (.all S U) X →
      Conv (Joinable Γ) (.all S U) X :=
    fun hr => hr.normal (by simp [CoPDotProbe.head]) (by simp [CoPDotProbe.head])
  cases h with
  | raw hs hlam hv h₀ => exact .inl ⟨_, _, _, _, _, _, rfl, hs, hlam, hv, hn h₀⟩
  | top h₀ _ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | @wrap k w' S₀ N _ hw hc h₀ =>
      have hcN := hn h₀
      cases k with
      | all c d =>
          exact .inr ⟨c, d, w', S₀, rfl, hw, .conv hc (Conv.refl hJ _) (Conv.symm hJ hcN)⟩
      | pair c d =>
          obtain ⟨T, U', hN, _, _⟩ := inv_pair hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbe.head])
      | fld b c =>
          obtain ⟨T₁, U₁, _, hN, _⟩ := inv_fld hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbe.head])
      | typ A c d =>
          obtain ⟨S₁, S₂, T₁, T₂, _, hN, _, _⟩ := inv_typ hJ hc
          exact head_ne_elim (hcN.head_eq.trans hN.head_eq.symm) (by simp [CoPDotProbe.head])

/-! ## States -/

/-- Raw state typing is closed under conversion. -/
theorem EvTyR.conv {e : St s} {T' T : Ty s} (h : EvTyR σ Γ e T')
    (hc : Conv (Joinable Γ) T' T) : EvTyR σ Γ e T := by
  have hJ := Joinable.admissible hΓ
  cases h with
  | ret hw => exact .ret (hw.conv hΓ (Conv.symm hJ hc))
  | app he h₀ => exact .app he (.conv h₀ (Conv.refl hJ _) hc)
  | dn he hf h₀ => exact .dn he hf (Conv.trans hJ h₀ hc)
  | up he hf h₀ => exact .up he hf (Conv.trans hJ h₀ hc)
  | rp he hf h₀ => exact .rp he hf (Conv.trans hJ h₀ hc)
  | rq he hf h₀ => exact .rq he hf (Conv.trans hJ h₀ hc)

/-- Every step of the evaluator keeps raw typing and the subject path.  The evidence positions
step by the ordinary preservation of probe 3. -/
theorem Step.preservation_raw {e e' : St s} (hs : Step e e') :
    ∀ {T : Ty s}, EvTyR σ Γ e T → EvTyR σ Γ e' T ∧ e'.path = e.path := by
  have hJ := Joinable.admissible hΓ
  induction hs with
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
  | dn_r hs' _ =>
      intro T h
      cases h with
      | dn he hf hc =>
          obtain ⟨hf', hp⟩ := Step.preservation hΓ hs' hf
          exact ⟨.dn he hf' (by rw [hp]; exact hc), rfl⟩
  | up_l _ ih =>
      intro T h
      cases h with
      | up he hf hc =>
          obtain ⟨he', hp⟩ := ih he
          exact ⟨.up he' hf hc, hp⟩
  | up_r hs' _ =>
      intro T h
      cases h with
      | up he hf hc =>
          obtain ⟨hf', hp⟩ := Step.preservation hΓ hs' hf
          exact ⟨.up (by rw [hp]; exact he) hf' hc, rfl⟩
  | rp_l _ ih =>
      intro T h
      cases h with
      | rp he hf hc =>
          obtain ⟨he', hp⟩ := ih he
          exact ⟨.rp he' hf hc, hp⟩
  | rp_r hs' _ =>
      intro T h
      cases h with
      | rp he hf hc =>
          obtain ⟨hf', hp⟩ := Step.preservation hΓ hs' hf
          exact ⟨.rp (by rw [hp]; exact he) hf' hc, rfl⟩
  | rq_l _ ih =>
      intro T h
      cases h with
      | rq he hf hc =>
          obtain ⟨he', hp⟩ := ih he
          exact ⟨.rq he' hf hc, hp⟩
  | rq_r hs' _ =>
      intro T h
      cases h with
      | rq he hf hc =>
          obtain ⟨hf', hp⟩ := Step.preservation hΓ hs' hf
          exact ⟨.rq he hf' (by rw [hp]; exact hc), rfl⟩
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
          | ret hw => exact ⟨.ret (.top (.refl (Conv.symm hJ (inv_top hJ hc))) hw.base), rfl⟩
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
              obtain ⟨c', d', w', S', e, hw', hc₁, _⟩ :=
                VwTyR.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS))
              cases e
              exact ⟨.app (.ret hw') (.conv hc₁ (Conv.refl hJ _) hT), rfl⟩
  | app_p2_pair =>
      intro T h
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
      intro T h
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨T', U', hS, _⟩ := inv_p1 hJ hc
              obtain ⟨c', d', w', S', e, _⟩ := VwTyR.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS))
              cases e
  | app_p2_both =>
      intro T h
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨T', U', hS, _⟩ := inv_p2 hJ hc
              obtain ⟨c', d', w', S', e, _⟩ := VwTyR.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS))
              cases e
  | app_p1_bare =>
      intro T h
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨T', U', hS, _⟩ := inv_p1 hJ hc
              obtain ⟨c', d', w', S', e, _⟩ := VwTyR.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS))
              cases e
  | app_p2_bare =>
      intro T h
      cases h with
      | app he hc =>
          cases he with
          | ret hw =>
              obtain ⟨T', U', hS, _⟩ := inv_p2 hJ hc
              obtain ⟨c', d', w', S', e, _⟩ := VwTyR.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS))
              cases e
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
                    exact ⟨.ret (((hw.conv hΓ (Conv.symm hJ hS)).back hΓ
                      (.sel hs hl hcomp)).conv hΓ (Conv.symm hJ hc)), rfl⟩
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
                exact ⟨.app (.up he (.ret hw'') (Conv.refl hJ _))
                  (.conv hc₂ (Conv.refl hJ _) hc), rfl⟩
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
  | _ =>
      intro T h
      cases h

/-- Progress in the raw phase. -/
theorem EvTyR.progress {e : St s} {T : Ty s} (h : EvTyR σ Γ e T) :
    (∃ w, e = .ret w) ∨ ∃ e', Step e e' := by
  have hJ := Joinable.admissible hΓ
  induction h with
  | ret _ => exact .inl ⟨_, rfl⟩
  | @app e c S T he hc ih =>
      rcases ih with ⟨w, e⟩ | ⟨e', hs⟩
      · subst e
        cases he with
        | ret hw =>
            cases c with
            | id => exact .inr ⟨_, .app_id⟩
            | top => exact .inr ⟨_, .app_top⟩
            | bot => exact (VwTyR.no_bot hΓ (hw.conv hΓ (Conv.symm hJ (inv_bot hJ hc)))).elim
            | seq c d => exact .inr ⟨_, .app_seq⟩
            | p1 =>
                obtain ⟨T', U', hS, _⟩ := inv_p1 hJ hc
                obtain ⟨c, d, w', S', e, _⟩ := VwTyR.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS))
                subst e
                exact .inr ⟨_, .app_p1_pair⟩
            | p2 =>
                obtain ⟨T', U', hS, _⟩ := inv_p2 hJ hc
                obtain ⟨c, d, w', S', e, _⟩ := VwTyR.canon_and hΓ (hw.conv hΓ (Conv.symm hJ hS))
                subst e
                exact .inr ⟨_, .app_p2_pair⟩
            | pair c d => exact .inr ⟨_, .app_pair⟩
            | fld a c => exact .inr ⟨_, .app_fld⟩
            | typ A c d => exact .inr ⟨_, .app_typ⟩
            | all c d => exact .inr ⟨_, .app_all⟩
            | dn R A => exact .inr ⟨_, .app_dn⟩
            | up R A => exact .inr ⟨_, .app_up⟩
            | rp P Q H => exact .inr ⟨_, .app_rp⟩
            | rq P Q H => exact .inr ⟨_, .app_rq⟩
      · exact .inr ⟨_, .app_c hs⟩
  | dn _ hf _ ih =>
      rcases ih with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases hf.progress hΓ with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂
          cases hf with
          | ret hw₂ =>
              rcases VwTy.canon_typ hΓ hw₂ with ⟨p, l, R, V, e, _⟩ | ⟨c, d, w', S₁, T₁, e, _⟩
              · subst e; exact .inr ⟨_, .dn_bare⟩
              · subst e; exact .inr ⟨_, .dn_typ⟩
        · exact .inr ⟨_, .dn_r hs⟩
      · exact .inr ⟨_, .dn_l hs⟩
  | up _ hf _ ih =>
      rcases ih with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases hf.progress hΓ with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂
          cases hf with
          | ret hw₂ =>
              rcases VwTy.canon_typ hΓ hw₂ with ⟨p, l, R, V, e, _⟩ | ⟨c, d, w', S₁, T₁, e, _⟩
              · subst e; exact .inr ⟨_, .up_bare⟩
              · subst e; exact .inr ⟨_, .up_typ⟩
        · exact .inr ⟨_, .up_r hs⟩
      · exact .inr ⟨_, .up_l hs⟩
  | rp _ hf _ ih =>
      rcases ih with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases hf.progress hΓ with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂; exact .inr ⟨_, .rp_ret⟩
        · exact .inr ⟨_, .rp_r hs⟩
      · exact .inr ⟨_, .rp_l hs⟩
  | rq _ hf _ ih =>
      rcases ih with ⟨w₁, e₁⟩ | ⟨e', hs⟩
      · rcases hf.progress hΓ with ⟨w₂, e₂⟩ | ⟨f', hs⟩
        · subst e₁; subst e₂; exact .inr ⟨_, .rq_ret⟩
        · exact .inr ⟨_, .rq_r hs⟩
      · exact .inr ⟨_, .rq_l hs⟩

end

/-! ## Transport -/

/-- Transport of a raw-typed view to a joinable subject, over a typed store. -/
theorem VwTyR.repath {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {w : View s}
    {T : Ty s} (h : VwTyR σ Γ w T) :
    ∀ p : Path s, Joinable Γ p w.path → VwTyR σ Γ (w.repath p) T := by
  have hΓ := hσ.wf
  have hJ := Joinable.admissible hΓ
  induction h with
  | raw hs hlam hv h₀ =>
      intro p hj
      obtain ⟨_, D, _, hl, _⟩ := hlam.typed hσ
      exact .raw (Reaches.of_join hΓ hj ⟨hs, hl⟩).1 hlam hv (h₀.join hΓ (hJ.symm hj))
  | top h₀ hb =>
      intro p hj
      refine .top ?_ (hb.repath hσ p hj)
      rw [View.repath_path]
      exact h₀.join hΓ (hJ.symm hj)
  | wrap _ hc h₀ ih =>
      intro p hj
      refine .wrap (ih p hj) hc ?_
      rw [View.repath_path]
      exact h₀.join hΓ (hJ.symm hj)

end PinnedPDot.Mach

import NestedStore.Store

/-!
# The raw phase of the evaluator, with suspensions (GDOT-6; anchors at full paths since GDOT-15)

*Changed for GDOT-15.*  The anchor of a suspension is a **path**, the location of a sealed
literal, root or nested, as in the evidence layer since GDOT-13.  Changed declarations:
`RawBase.inj`, `VwTyR.inj` (the seal is read at `Ξ l A` and the type resolves to the selection
`l.A`), `VwTyR.fwd'`, `VwTyR.inj_inv`, and in `Step.preservation_raw` and `EvTyR.progress` the
three projections:

* `up_bare`: unchanged.  Its side condition excludes a suspension at the label, at any anchor;
* `up_force`: the anchor is a literal location by the invariant (`SealInv.typed`), not by being a
  variable; lookup reaches one location (`Reaches.unique`), so the location of the evidence is
  the anchor, and the definition of the member there is the one the seal was typed against;
* `up_skip`: if the type of the subject were the selection at the anchor, the path of the
  evidence would be joinable with the anchor, which is a location by the invariant, and would
  lead to it;
* progress decides between the two by comparing the reached location with the whole anchor.

`app_dnS` needs no fact about the anchor.  Everything else is the accepted file.

Extended copy of the accepted `mu-core/probe5/CoPDotMach/Raw.lean`.  The raw phase is the accepted
one: a second reading of a view, used after a function field has been opened, in which a bare
view whose lookup ends at a function field stands for the stored lambda at its **own** function
type, before the field's stored coercion.  The phase is carried by the state that holds the view,
not by a mark on the view.

What changes with seals.  The judgments take the seal table `Ξ`.

* `RawBase` has the shape of a suspension over a raw payload.
* `VwTyR σ Γ Ξ w T`:
  - `top` asks a raw-**typed** view (the accepted rule asked the raw shape only).  A suspension's
    payload has to stay typed when the suspension is viewed at `⊤`;
  - `inj`: a raw view injected into `l.A` and suspended.  The payload is raw-typed at the claimed
    lower bound of the seal of `(l, A)`, and the type resolves to the selection `l.A`.
* The accepted `VwTyR.fwd` is false with suspensions, as `VwTy.fwd` is.  Its replacements:
  - `VwTyR.fwd'`: a resolution step either retypes the same raw view, or the view is a suspension
    labelled `(l, A)` and the type is convertible to the selection `l.A` at its anchor;
  - `VwTyR.fwd_mu`: the unfolding of a recursive type always retypes;
  - `VwTyR.inj_inv`: the payload of a raw suspension is raw-typed at the lower bound of its seal,
    whatever outer type the suspension is viewed at.
* `EvTyR σ Γ Ξ e T`: the subject position is raw, the evidence positions are typed by the
  ordinary `EvTy Γ Ξ`.  A sealed claim `sld` is evidence and is never raw.
* `Step.preservation_raw`, under `WF Γ` and `SealInv Γ Ξ`, for a raw-typed **and backed** state:
  every step keeps raw typing and the subject path.  The three projections are separate cases:
  `up_bare` (its side condition excludes a suspension at the label; a retyping by `fwd'`),
  `up_skip` (a retyping: the evidence does not lead to the anchor) and `up_force` (the lower
  coercion of the seal is applied to the raw payload).  `app_dnS` suspends a raw view.
  Backing is kept by the accepted `Step.backed`, which does not depend on the phase.
* `EvTyR.progress`, for a raw-typed and backed state.

Hypotheses.  The canonical forms need `WF Γ` only.  Preservation needs `WF Γ` and `SealInv Γ Ξ`
(the typing of the seal that `up_force` uses); the store occurs through the reading `LamAt` and is
carried, not inspected.  `RawBase.live` and transport need a typed store.
-/

namespace CoPDotMach

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv Head)
open CoPDotAnn
open CoPDotEval
open CoPDotStore (AStore StoreTy LitAt LamAt FieldCo)

/-! ## Raw typing -/

/-- Wrappers over a bare path whose lookup ends at a lambda field. -/
inductive RawBase {s : Sig} (σ : AStore s) (Γ : Ctx s) : View s → Prop where
  | bare {p l : Path s} {S : Ty s} {t : ATm (s,x)} {c : Co s} :
      LSteps Γ p l → LamAt σ l S t (some c) → RawBase σ Γ (.bare p)
  | wrap {k : Wrap s} {w : View s} : RawBase σ Γ w → RawBase σ Γ (.wrap k w)
  /-- GDOT-6: a suspension over a raw payload. -/
  | inj {l : Path s} {A : Label} {w : View s} : RawBase σ Γ w → RawBase σ Γ (.inj l A w)

/-- `σ; Γ ⊨° w : T`, typing of a view read in the raw phase. -/
inductive VwTyR {s : Sig} (σ : AStore s) (Γ : Ctx s) (Ξ : SealTab s) : View s → Ty s → Prop where
  /-- V-Raw: the lambda field that the subject reaches, at the lambda's own type. -/
  | raw {p l : Path s} {S : Ty s} {t : ATm (s,x)} {c : Co s} {T₀ : Ty (s,x)} {T : Ty s} :
      LSteps Γ p l → LamAt σ l S t (some c) → VTy (Joinable Γ) Γ (.lam S t) (.all S T₀) →
      ResStar Γ p T (.all S T₀) → VwTyR σ Γ Ξ (.bare p) T
  /-- V-Top, for a raw-**typed** view (GDOT-6). -/
  | top {w : View s} {S T : Ty s} : VwTyR σ Γ Ξ w S → ResStar Γ w.path T .top → VwTyR σ Γ Ξ w T
  /-- V-Wrap. -/
  | wrap {k : Wrap s} {w : View s} {S N T : Ty s} :
      VwTyR σ Γ Ξ w S → CTy (Joinable Γ) Γ k.co S N → ResStar Γ w.path T N →
      VwTyR σ Γ Ξ (.wrap k w) T
  /-- V-Inj (GDOT-6; GDOT-15): a raw view injected into `l.A` and suspended, for an anchor `l` at
  any path.  The payload is raw-typed at the claimed lower bound of the seal of `(l, A)`. -/
  | inj {l : Path s} {A : Label} {w : View s} {m : MemSeal s} {T : Ty s} :
      Ξ l A = some m → VwTyR σ Γ Ξ w m.L → ResStar Γ w.path T (.sel l A) →
      VwTyR σ Γ Ξ (.inj l A w) T

/-- `σ; Γ ⊨° e : T`, typing of a state whose subject position is raw. -/
inductive EvTyR {s : Sig} (σ : AStore s) (Γ : Ctx s) (Ξ : SealTab s) : St s → Ty s → Prop where
  | ret {w : View s} {T : Ty s} : VwTyR σ Γ Ξ w T → EvTyR σ Γ Ξ (.ret w) T
  | app {e : St s} {c : Co s} {S T : Ty s} :
      EvTyR σ Γ Ξ e S → CTy (Joinable Γ) Γ c S T → EvTyR σ Γ Ξ (.app e c) T
  | dn {e f : St s} {A : Label} {S₀ T₀ T : Ty s} :
      EvTyR σ Γ Ξ e S₀ → EvTy Γ Ξ f (.rcd (.typ A S₀ T₀)) → Conv (Joinable Γ) (.sel f.path A) T →
      EvTyR σ Γ Ξ (.dn e A f) T
  | up {e f : St s} {A : Label} {S₀ T₀ T : Ty s} :
      EvTyR σ Γ Ξ e (.sel f.path A) → EvTy Γ Ξ f (.rcd (.typ A S₀ T₀)) → Conv (Joinable Γ) T₀ T →
      EvTyR σ Γ Ξ (.up e A f) T
  | rp {e f : St s} {q : Path s} {H : Ty (s,x)} {T : Ty s} :
      EvTyR σ Γ Ξ e (H.substPath f.path) → EvTy Γ Ξ f (.sngl q) →
      Conv (Joinable Γ) (H.substPath q) T → EvTyR σ Γ Ξ (.rp e f) T
  | rq {e f : St s} {q : Path s} {H : Ty (s,x)} {T : Ty s} :
      EvTyR σ Γ Ξ e (H.substPath q) → EvTy Γ Ξ f (.sngl q) →
      Conv (Joinable Γ) (H.substPath f.path) T → EvTyR σ Γ Ξ (.rq e f) T
  /-- Folding a raw subject (probe 9).  The step for `mu` runs its body between an unfolding and
  a folding of the subject, so the raw phase needs both formers.  The rules are those of ordinary
  state typing with the subject position raw. -/
  | fold {e : St s} {T₀ : Ty (s,x)} {T : Ty s} :
      EvTyR σ Γ Ξ e (T₀.substPath e.path) → Conv (Joinable Γ) (.mu T₀) T → EvTyR σ Γ Ξ (.fold e) T
  /-- Unfolding a raw subject (probe 9). -/
  | unfold {e : St s} {T₀ : Ty (s,x)} {T : Ty s} :
      EvTyR σ Γ Ξ e (.mu T₀) → Conv (Joinable Γ) (T₀.substPath e.path) T →
      EvTyR σ Γ Ξ (.unfold e) T

/-! ## The shape of a raw view -/

theorem VwTyR.base {s : Sig} {σ : AStore s} {Γ : Ctx s} {Ξ : SealTab s} {w : View s} {T : Ty s}
    (h : VwTyR σ Γ Ξ w T) : RawBase σ Γ w := by
  induction h with
  | raw hs hlam _ _ => exact .bare hs hlam
  | top _ _ ih => exact ih
  | wrap _ _ _ ih => exact .wrap ih
  | inj _ _ _ ih => exact .inj ih

theorem RawBase.ok {s : Sig} {σ : AStore s} {Γ : Ctx s} {w : View s} (h : RawBase σ Γ w) :
    w.Ok := by
  induction h with
  | bare _ _ => exact .bare
  | wrap _ ih => exact .wrap ih
  | inj _ ih => exact .inj ih

/-- The subject of a raw view is live, over a typed store. -/
theorem RawBase.live {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {w : View s}
    (h : RawBase σ Γ w) : Live Γ w.path := by
  induction h with
  | bare hs hlam =>
      obtain ⟨_, D, _, hl, _⟩ := hlam.typed hσ
      exact Reaches.live hσ.wf _ ⟨hs, hl⟩
  | wrap _ ih => exact ih
  | inj _ ih => exact ih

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
  | inj _ ih =>
      intro p hj
      exact .inj (ih p hj)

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
  | fold {e : St s} : RawSt σ Γ e → RawSt σ Γ (.fold e)
  | unfold {e : St s} : RawSt σ Γ e → RawSt σ Γ (.unfold e)

/-- A raw-typed state has the raw shape. -/
theorem EvTyR.shape {s : Sig} {σ : AStore s} {Γ : Ctx s} {Ξ : SealTab s} {e : St s} {T : Ty s}
    (h : EvTyR σ Γ Ξ e T) : RawSt σ Γ e := by
  induction h with
  | ret hw => exact .ret hw.base
  | app _ _ ih => exact .app ih
  | dn _ _ _ ih => exact .dn ih
  | up _ _ _ ih => exact .up ih
  | rp _ _ _ ih => exact .rp ih
  | rq _ _ _ ih => exact .rq ih
  | fold _ _ ih => exact .fold ih
  | unfold _ _ ih => exact .unfold ih

/-! ## Moving the type -/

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
          ⟨by simp [CoPDotProbe.head], by simp [CoPDotProbe.head]⟩).elim
      · exact .inl (.raw hs hlam hv h')
  | top hw h₀ =>
      rcases h₀.inv hΓ hr with hc | h'
      · exact (hr.not_conv_normal hc
          ⟨by simp [CoPDotProbe.head], by simp [CoPDotProbe.head]⟩).elim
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
  · exact absurd hc.head_eq (by simp [CoPDotProbe.head])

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

/-! ## Canonical forms -/

/-- No raw view has the type `⊥`. -/
theorem VwTyR.no_bot {w : View s} : ¬ VwTyR σ Γ Ξ w .bot := by
  intro h
  have hJ := Joinable.admissible hΓ
  have hn : ∀ {p : Path s} {X : Ty s}, ResStar Γ p .bot X → Conv (Joinable Γ) .bot X :=
    fun hr => hr.normal (by simp [CoPDotProbe.head]) (by simp [CoPDotProbe.head])
  cases h with
  | raw _ _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | top _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | inj _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | wrap _ hc h₀ =>
      have e := (hn h₀).head_eq
      rcases Wrap.head_cases hJ _ hc with h | ⟨A, h⟩ | ⟨a, h⟩ | h <;>
        exact head_ne_elim (e.trans h) (by simp [CoPDotProbe.head])

/-- A raw view at an intersection is a pair wrapper. -/
theorem VwTyR.canon_and {w : View s} {T₁ T₂ : Ty s} (h : VwTyR σ Γ Ξ w (.and T₁ T₂)) :
    ∃ (c d : Co s) (w' : View s) (S : Ty s), w = .wrap (.pair c d) w' ∧ VwTyR σ Γ Ξ w' S ∧
      CTy (Joinable Γ) Γ c S T₁ ∧ CTy (Joinable Γ) Γ d S T₂ := by
  have hJ := Joinable.admissible hΓ
  have hn : ∀ {p : Path s} {X : Ty s}, ResStar Γ p (.and T₁ T₂) X →
      Conv (Joinable Γ) (.and T₁ T₂) X :=
    fun hr => hr.normal (by simp [CoPDotProbe.head]) (by simp [CoPDotProbe.head])
  cases h with
  | raw _ _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | top _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | inj _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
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
    fun hr => hr.normal (by simp [CoPDotProbe.head]) (by simp [CoPDotProbe.head])
  cases h with
  | raw hs hlam hv h₀ => exact .inl ⟨_, _, _, _, _, _, rfl, hs, hlam, hv, hn h₀⟩
  | top _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
  | inj _ _ h₀ => exact head_ne_elim (hn h₀).head_eq (by simp [CoPDotProbe.head])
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
          exact ⟨.fold (.app hu (CoPDotStore.CTy.inst hJ.refl hn hbody w.path)) hT, rfl⟩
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

/-! ## Transport -/

/-- Transport of a raw-typed view to a joinable subject, over a typed store. -/
theorem VwTyR.repath {s : Sig} {σ : AStore s} {Γ : Ctx s} {Ξ : SealTab s} (hσ : StoreTy σ Γ)
    {w : View s}
    {T : Ty s} (h : VwTyR σ Γ Ξ w T) :
    ∀ p : Path s, Joinable Γ p w.path → VwTyR σ Γ Ξ (w.repath p) T := by
  have hΓ := hσ.wf
  have hJ := Joinable.admissible hΓ
  induction h with
  | raw hs hlam hv h₀ =>
      intro p hj
      obtain ⟨_, D, _, hl, _⟩ := hlam.typed hσ
      exact .raw (Reaches.of_join hΓ hj ⟨hs, hl⟩).1 hlam hv (h₀.join hΓ (hJ.symm hj))
  | top _ h₀ ih =>
      intro p hj
      refine .top (ih p hj) ?_
      rw [View.repath_path]
      exact h₀.join hΓ (hJ.symm hj)
  | wrap _ hc h₀ ih =>
      intro p hj
      refine .wrap (ih p hj) hc ?_
      rw [View.repath_path]
      exact h₀.join hΓ (hJ.symm hj)
  | inj hm _ h₀ ih =>
      -- the label of the suspension is kept; only the subject is transported
      intro p hj
      refine .inj hm (ih p hj) ?_
      rw [View.repath_path]
      exact h₀.join hΓ (hJ.symm hj)

end CoPDotMach

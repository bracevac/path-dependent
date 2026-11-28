import CoPDotMach.Erase

/-!
# Tools for the machine traces (GDOT-6; over stores with nested seal metadata since GDOT-15)

Extended copy of the accepted `probes/guarded-recursive/probe5/CoPDotMach/Tools.lean`.
*Changed for GDOT-15:* the store is `NestedStore.NStore` in `SSteps`, `ASteps.ev`, `ASteps.evR`;
new: `SSteps.trans`, `SSteps.map`, the combinators for runs of evidence (`SSteps.cast`, `seq`,
`unfold`, `sel`, `p1`, `p2`, `id`, `sngl`, `rq`, `inj_force`), `init_erase` and `run_erase` (forward erasure of a run from a closed admissible term, with the
erasure of the initial configuration spelled out) and `run_safe` (the reached configuration
satisfies the invariant and is final or steps).

* `ASteps`: zero or more administrative steps, with `ASteps.preservation`, `ASteps.trans`.
* `SSteps σ`: zero or more runtime evidence steps of a sealed store; `ASteps.ev`, `ASteps.evR`: a
  sequence of them at the head is a sequence of administrative steps, in either phase.
* `Reach c c'`: some sequence of machine steps from `c` to `c'`, the renaming forgotten; with
  `Reach.adm`, `Reach.real`, `Reach.trans`, `Reach.asteps`.
* `MSteps.erase`, `Reach.erase`: a machine run from a configuration that satisfies the invariant
  erases to a source run `PDot.Source.Reds`.  This is the forward correspondence for a sequence;
  it is `MStep.erase` repeated and says nothing about lifting a source run.
* `Reach.ok`: the reached configuration satisfies the invariant at some answer type.
-/

namespace CoPDotMach

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Store Lookups Conf Red Reds)
open CoPDotAnn
open CoPDotEval
open CoPDotStore (AStore StoreTy LitAt LamAt)
open SealStore
open NestedStore

/-- Zero or more administrative steps.  (In the accepted development this definition is in the
administrative-termination module, which is not ported.) -/
inductive ASteps {s : Sig} : Cfg s → Cfg s → Prop where
  | refl {c : Cfg s} : ASteps c c
  | step {c c' c'' : Cfg s} : AStep c c' → ASteps c' c'' → ASteps c c''

theorem ASteps.preservation {s : Sig} {c c' : Cfg s} {A : Ty s} (hs : ASteps c c')
    (h : Ok c A) : Ok c' A := by
  induction hs with
  | refl => exact h
  | step h₁ _ ih => exact ih (h₁.preservation h)

/-- Zero or more **runtime** evidence steps of a store with metadata. -/
inductive SSteps {s : Sig} (σ : NStore s) : St s → St s → Prop where
  | refl {e : St s} : SSteps σ e e
  | step {e e' e'' : St s} : SStep σ e e' → SSteps σ e' e'' → SSteps σ e e''

theorem ASteps.trans {s : Sig} {c c' c'' : Cfg s} (h₁ : ASteps c c') (h₂ : ASteps c' c'') :
    ASteps c c'' := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact .step h (ih h₂)

/-- Sequences of runtime evidence steps compose (GDOT-15). -/
theorem SSteps.trans {s : Sig} {σ : NStore s} {e e' e'' : St s} (h₁ : SSteps σ e e')
    (h₂ : SSteps σ e' e'') : SSteps σ e e'' := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact .step h (ih h₂)

/-- A sequence of runtime evidence steps under a context that every step passes through
(GDOT-15). -/
theorem SSteps.map {s : Sig} {σ : NStore s} (f : St s → St s)
    (hf : ∀ e e', SStep σ e e' → SStep σ (f e) (f e')) {e e' : St s} (h : SSteps σ e e') :
    SSteps σ (f e) (f e') := by
  induction h with
  | refl => exact .refl
  | step h _ ih => exact .step (hf _ _ h) ih

/-! ### Combinators for runs of evidence (GDOT-15)

Each says how the run of a compound piece of evidence or of a compound coercion is put together
from the runs of its parts.  They are used to state the traces of the connected examples; they
are sequences of the rules of `StepK` and add nothing to the semantics. -/

/-- A cast: the evidence, then the coercion. -/
theorem SSteps.cast {s : Sig} {σ : NStore s} {P : PEv s} {c : Co s} {w w' : View s}
    (h₁ : SSteps σ (compile P) (.ret w)) (h₂ : SSteps σ (.app (.ret w) c) (.ret w')) :
    SSteps σ (compile (.cast P c)) (.ret w') :=
  (h₁.map (fun e => .app e c) (fun _ _ h => .app_c h)).trans h₂

/-- A composition: the first coercion, then the second. -/
theorem SSteps.seq {s : Sig} {σ : NStore s} {c d : Co s} {w w' w'' : View s}
    (h₁ : SSteps σ (.app (.ret w) c) (.ret w')) (h₂ : SSteps σ (.app (.ret w') d) (.ret w'')) :
    SSteps σ (.app (.ret w) (.seq c d)) (.ret w'') :=
  .step .app_seq ((h₁.map (fun e => .app e d) (fun _ _ h => .app_c h)).trans h₂)

/-- An unfolding keeps the view. -/
theorem SSteps.unfold {s : Sig} {σ : NStore s} {P : PEv s} {w : View s}
    (h : SSteps σ (compile P) (.ret w)) : SSteps σ (compile (.unfold P)) (.ret w) :=
  (h.map (fun e => .unfold e) (fun _ _ h => .unfold_c h)).trans (.step .unfold_ret .refl)

/-- A selection at a bare view. -/
theorem SSteps.sel {s : Sig} {σ : NStore s} {P : PEv s} {p : Path s} {a : Label}
    (h : SSteps σ (compile P) (.ret (.bare p))) :
    SSteps σ (compile (.sel P a)) (.ret (.bare (p.sel a))) :=
  (h.map (fun e => .sel e a) (fun _ _ h => .sel_c h)).trans (.step .sel_bare .refl)

/-- The first and the second projection of a bare view, and the identity. -/
theorem SSteps.p1 {s : Sig} {σ : NStore s} {p : Path s} :
    SSteps σ (.app (.ret (.bare p)) .p1) (.ret (.bare p)) := .step .app_p1_bare .refl
theorem SSteps.p2 {s : Sig} {σ : NStore s} {p : Path s} :
    SSteps σ (.app (.ret (.bare p)) .p2) (.ret (.bare p)) := .step .app_p2_bare .refl
theorem SSteps.id {s : Sig} {σ : NStore s} {w : View s} :
    SSteps σ (.app (.ret w) .id) (.ret w) := .step .app_id .refl

/-- Evidence at a singleton type, transported to the path of its first part. -/
theorem SSteps.sngl {s : Sig} {σ : NStore s} {P Q : PEv s} {p : Path s} {w : View s}
    (h₁ : SSteps σ (compile P) (.ret (.bare p))) (h₂ : SSteps σ (compile Q) (.ret w)) :
    SSteps σ (compile (.sngl P Q)) (.ret (w.repath p)) :=
  (h₁.map (fun e => .sngl e (compile Q)) (fun _ _ h => .sngl_l h)).trans <|
    (h₂.map (fun e => .sngl (.ret (.bare p)) e) (fun _ _ h => .sngl_r h)).trans <|
    .step .sngl_ret .refl

/-- The replacement coercion of a singleton keeps the view; its evidence is evaluated. -/
theorem SSteps.rq {s : Sig} {σ : NStore s} {P Q : PEv s} {H : Ty (s,x)} {w w' : View s}
    (h : SSteps σ (compile P) (.ret w')) :
    SSteps σ (.app (.ret w) (.rq P Q H)) (.ret w) :=
  .step .app_rq <|
    (h.map (fun e => .rq (.ret w) e) (fun _ _ h => .rq_r h)).trans (.step .rq_ret .refl)

/-- **Inject at an anchor and project through bare evidence that leads to it**: the view is
suspended at the anchor `(l, A)`; the evidence of the projection evaluates to a bare view whose
path the store looks up to `l`; the suspension is forced by the lower justification of the seal
**read from the collected table at `l`**. -/
theorem SSteps.inj_force {s : Sig} {σ : NStore s} {l r : Path s} {A : Label} {L : Ty s}
    {R : PEv s} {w w' : View s} {m : MemSeal s}
    (hR : SSteps σ (compile R) (.ret (.bare r)))
    (hl : Lookups σ.plain.erase (.defp r) (.defp l)) (hm : σ.seals l A = some m)
    (hc : SSteps σ (.app (.ret w) m.c) (.ret w')) :
    SSteps σ (.app (.ret w) (.seq (.dnS l A L) (.up R A))) (.ret w') :=
  SSteps.seq (.step .app_dnS .refl) <|
    .step .app_up <|
    (hR.map (fun e => .up (.ret (.inj l A w)) A e) (fun _ _ h => .up_r h)).trans <|
    .step (SStep.force hl hm) hc

/-- Evaluator steps of the head, in the ordinary phase. -/
theorem ASteps.ev {s : Sig} {σ : NStore s} {K : List (Frame s)} {p q : Path s} {Q : PEv s}
    {e e' : St s} (h : SSteps σ e e') : ASteps ⟨σ, K, .app p e q Q⟩ ⟨σ, K, .app p e' q Q⟩ := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.ev hs) ih

/-- Evaluator steps of the head, in the raw phase. -/
theorem ASteps.evR {s : Sig} {σ : NStore s} {K : List (Frame s)} {p q : Path s} {Q : PEv s}
    {e e' : St s} (h : SSteps σ e e') : ASteps ⟨σ, K, .appR p e q Q⟩ ⟨σ, K, .appR p e' q Q⟩ := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.evR hs) ih

/-- Reachability by machine steps. -/
def Reach {s s' : Sig} (c : Cfg s) (c' : Cfg s') : Prop := ∃ ρ : Rename s s', MSteps c c' ρ

theorem Reach.refl {s : Sig} (c : Cfg s) : Reach c c := ⟨_, .refl⟩

theorem Reach.trans {s s' s'' : Sig} {c : Cfg s} {c' : Cfg s'} {c'' : Cfg s''}
    (h₁ : Reach c c') (h₂ : Reach c' c'') : Reach c c'' := by
  obtain ⟨ρ, h₁⟩ := h₁
  induction h₁ with
  | refl => exact h₂
  | step h _ ih =>
      obtain ⟨ρ₀, h₀⟩ := ih h₂
      exact ⟨_, .step h h₀⟩

theorem Reach.adm {s : Sig} {c c' : Cfg s} (h : AStep c c') : Reach c c' :=
  ⟨_, .step (.adm h) .refl⟩

theorem Reach.real {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {ρ : Rename s s'} (h : RStep c c' ρ) :
    Reach c c' :=
  ⟨_, .step (.real h) .refl⟩

theorem Reach.asteps {s : Sig} {c c' : Cfg s} (h : ASteps c c') : Reach c c' := by
  induction h with
  | refl => exact Reach.refl _
  | step h _ ih => exact (Reach.adm h).trans ih

/-- A machine run erases to a source run. -/
theorem MSteps.erase {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {ρ : Rename s s'}
    (hs : MSteps c c' ρ) : ∀ {A : Ty s}, Ok c A → Reds c.erase c'.erase := by
  induction hs with
  | refl => exact fun _ => .refl
  | step h₁ _ ih =>
      intro A h
      rcases h₁.erase h with e | hr
      · rw [← e]
        exact ih (h₁.preservation h)
      · exact .step ⟨_, hr⟩ (ih (h₁.preservation h))

theorem Reach.erase {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {A : Ty s} (h : Ok c A)
    (hs : Reach c c') : Reds c.erase c'.erase := by
  obtain ⟨ρ, hs⟩ := hs
  exact hs.erase h

theorem Reach.ok {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {A : Ty s} (h : Ok c A)
    (hs : Reach c c') : ∃ A' : Ty s', Ok c' A' := by
  obtain ⟨ρ, hs⟩ := hs
  exact ⟨_, hs.preservation h⟩

/-! ## Runs from a closed admissible term (GDOT-15) -/

/-- The initial configuration of a closed term erases to the term over the empty source store. -/
theorem init_erase (t : ATm []) : (Cfg.init t).erase = ⟨[], .nil, t.erase⟩ := rfl

/-- **Forward erasure of runs.**  Every machine run from a closed admissible term erases to a
source run from the erased term over the empty store.  This is one direction, for machine runs:
no source run is lifted, and it is not source safety. -/
theorem run_erase {t : ATm []} {A : Ty []} (h : Adm (Eq : CoPDotProbe.PRel []) .nil SealTab.empty t A)
    {s : Sig} {c : Cfg s} (hs : Reach (Cfg.init t) c) :
    Reds ⟨[], .nil, t.erase⟩ c.erase :=
  Reach.erase (Ok.init h) hs

/-- **Reachability safety**, by reachability: every configuration reached from a closed
admissible term satisfies the invariant at some answer type, and is final or takes a step. -/
theorem run_safe {t : ATm []} {A : Ty []} (h : Adm (Eq : CoPDotProbe.PRel []) .nil SealTab.empty t A)
    {s : Sig} {c : Cfg s} (hs : Reach (Cfg.init t) c) :
    (∃ A' : Ty s, Ok c A') ∧
      (Final c ∨ ∃ (s' : Sig) (c' : Cfg s') (ρ' : Rename s s'), MStep c c' ρ') := by
  obtain ⟨A', hok⟩ := Reach.ok (Ok.init h) hs
  exact ⟨⟨A', hok⟩, hok.progress⟩

end CoPDotMach

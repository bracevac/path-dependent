import NestedStore.Store

/-!
# The runtime evidence step: lookup facts read from the concrete store (GDOT-6; over nested
stores and path anchors since GDOT-15)

*Changed for GDOT-15.*  The store is the store with metadata of GDOT-14 (`NestedStore.NStore`):
`SStep σ` reads the lookup facts from the erasure of the underlying store `σ.plain` and the seals
from **the table collected from the metadata of the stored literal trees**, `σ.seals`.  The
anchor of a suspension in `SStep.force` and `SStep.skip` is a path, the location of a literal,
root or nested.  `Lk.ofStore` and `Lk.ofStore_eq` are unchanged.

Since GDOT-4 two rules of the evaluator ask where a path leads: `up_force` (the path of the
evidence leads to the anchor of the suspension) and `up_skip` (it leads to another location).  In
the evidence layer these questions are asked of a typing context.  A machine cannot ask a typing
context: its steps must be determined by the configuration.

The step relation `StepK` (`CoPDotEval/Eval.lean`) takes the lookup facts as a parameter.

* `Lk.ofStore σ`: the lookup facts of a concrete store, read from **its erasure by the source's
  own lookup**: `p` leads to `q` when the source looks `p` up to `q` in finitely many steps, and
  `l` is a location when the source looks `l` up to a value in one step.  No context and no
  typing occurs.
* `SStep σ`: the runtime evidence step of a sealed store: `StepK` at `Lk.ofStore σ.plain` and at
  the seal table read from the store, `σ.seals`.
* **Agreement.**  `Lk.ofStore_eq`: over a typed store the lookup facts of the store are those of
  its context, by the accepted correspondence (`lsteps_iff_src`, `loc_iff_src`).
  `SStep.iff_step`: so the runtime step is the step of the evidence layer at the store's context
  and table.  The context is the one the store is typed at: it is fixed by the store typing, not
  chosen by the operational semantics.

Lookup may be cyclic; nothing here says that it ends.
-/

namespace CoPDotMach

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Lookups)
open CoPDotAnn
open CoPDotEval
open CoPDotStore (AStore StoreTy lsteps_iff_src loc_iff_src)
open SealStore
open NestedStore

/-- The lookup facts of a concrete store, by the source's lookup in its erasure. -/
def _root_.CoPDotEval.Lk.ofStore (σ : AStore s) : Lk s where
  steps := fun p q => Lookups σ.erase (.defp p) (.defp q)
  loc := fun l => ∃ v', PDot.Source.LStep σ.erase (.defp l) (.defv v')

/-- **Agreement of the lookup facts.**  Over a typed store they are those of its context. -/
theorem _root_.CoPDotEval.Lk.ofStore_eq {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) :
    Lk.ofStore σ = Lk.ofCtx Γ := by
  have h₁ : (Lk.ofStore σ).steps = (Lk.ofCtx Γ).steps := by
    funext p q
    exact propext (lsteps_iff_src hσ).symm
  have h₂ : (Lk.ofStore σ).loc = (Lk.ofCtx Γ).loc := by
    funext l
    exact propext (loc_iff_src hσ).symm
  show Lk.mk (Lk.ofStore σ).steps (Lk.ofStore σ).loc = Lk.mk (Lk.ofCtx Γ).steps (Lk.ofCtx Γ).loc
  rw [h₁, h₂]

/-- **The runtime evidence step** of a sealed store: lookup facts and seals are read from the
store. -/
abbrev SStep (σ : NStore s) : St s → St s → Prop := StepK (Lk.ofStore σ.plain) σ.seals

/-- **The runtime step is the step of the evidence layer**, at the context the store is typed
at and at the table read from the store. -/
theorem SStep.iff_step {σ : NStore s} {Γ : Ctx s} (hσ : NStoreTy σ Γ) {e e' : St s} :
    SStep σ e e' ↔ Step Γ σ.seals e e' := by
  show StepK (Lk.ofStore σ.plain) σ.seals e e' ↔ StepK (Lk.ofCtx Γ) σ.seals e e'
  rw [Lk.ofStore_eq hσ.plain]

/-- The two rules that read the store, spelled out.  **Force**: the path of the evidence is looked
up, in the store, to the anchor `l` of the suspension, and the collected table has a seal of the
member at `l`. -/
theorem SStep.force {σ : NStore s} {l : Path s} {A : Label} {w₀ : View s} {r : Path s}
    {m : MemSeal s} (hl : Lookups σ.plain.erase (.defp r) (.defp l))
    (hm : σ.seals l A = some m) :
    SStep σ (.up (.ret (.inj l A w₀)) A (.ret (.bare r))) (.app (.ret w₀) m.c) :=
  .up_force hl hm

/-- **Skip**: the path of the evidence is looked up to a location `l'`, a path the store looks up
to a value, that is not the anchor. -/
theorem SStep.skip {σ : NStore s} {l : Path s} {A : Label} {w₀ : View s} {r l' : Path s}
    {v' : PDot.Source.Val s} (hl : Lookups σ.plain.erase (.defp r) (.defp l'))
    (hv : PDot.Source.LStep σ.plain.erase (.defp l') (.defv v')) (hne : l' ≠ l) :
    SStep σ (.up (.ret (.inj l A w₀)) A (.ret (.bare r))) (.ret (.inj l A w₀)) :=
  .up_skip hl ⟨v', hv⟩ hne

end CoPDotMach

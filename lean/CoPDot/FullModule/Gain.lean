import FullModule.Witness

/-!
# The contracts at the derivations, and the general contracts applied (GDOT-76)

**Generated.**  From `fig2ClosedAt` to the end, this file is section 4 of the reviewed query
file `notes-gdot/figure2-query/Fig2Contracts.lean`, unchanged.

* The contract types of `FullModule/Contracts.lean` are inhabited: Q1 to Q4, at the source of
  the query and at any source.
* The sources are typed by the transcribed gDOT rules (`D_fig2_forget`, `innerD0_forget`,
  `D_diag_forget`) and have no `skip`.
* **The frozen record `CovOpenProof.contracts` is applied**: `fig2_gain`, `diag_gain` (typing
  in the extended target, translation relation, readback, image safety, as four separate
  fields); `fig2_open_typed`, the abstract interface `μ(p. IP0)` in the extended target in
  **every context of the pinned syntax for `o`** and every claim environment;
  `diag_open_typed`.
-/

namespace Fig2C

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovAnd
open CovOpen
open Coverage.Instances (ctxStrip_refl)
open Fig2Q.Module
open Fig2Q.Figure2

def fig2ClosedAt : Fig2ClosedAt := ⟨D_fig2, D_fig2_img⟩
def fig2Closed : Fig2Closed := fig2ClosedAt.toIn

def fig2OpenAt : Fig2OpenAt := fun Γo => ⟨innerD0 Γo _ _, innerD0_img Γo _ _⟩
def fig2Open : Fig2Open := fun Γo => ⟨gInnerF, .mu gIP0, innerD0 Γo _ _, innerD0_img Γo _ _, gIP0_erase⟩

def diagClosedAt : DiagClosedAt := ⟨D_diag, D_diag_img⟩
def diagClosed : DiagClosed := diagClosedAt.toIn

def diagOpenAt : DiagOpenAt := fun Γo => ⟨innerD Γo _ _, innerD_img Γo _ _⟩
def diagOpen : DiagOpen := fun Γo => (diagOpenAt Γo).toIn

/-- **The sources are typed by the transcribed gDOT rules**: the frozen forgetting map, at the
same term and type.  For the open interface: in every gDOT context for `o`, at `μ(p. IP0)` with
its laters. -/
def D_fig2_forget : GTypo .nil gProgF .top := D_fig2.forget
def innerD0_forget (Γo : GCtx So) : GTypo Γo gInnerF (.mu gIP0) :=
  (innerD0 Γo Av.none GCl.empty).forget
def D_diag_forget : GTypo .nil gProg .top := D_diag.forget

/-- No `skip` in the two sources: the source with `skip` deleted is the source. -/
theorem gProgF_noskip : gProgF.eraseSkip = gProgF := rfl
theorem gProg_noskip : gProg.eraseSkip = gProg := rfl

/-- **The full adaptation, closed**: typed by the extended target at `⊤` in every claim
environment, related to its source, read back, and safe. -/
def fig2_gain : ClosedGain progFS .top gProgF := fig2Closed.gain CovOpenProof.contracts

/-- **The diagnostic program, closed.** -/
def diag_gain : ClosedGain progS .top gProg := diagClosed.gain CovOpenProof.contracts

/-- Every context of the pinned syntax for `o` is the erasure of a gDOT context. -/
def ctxOf : (G : Ctx So) → { Γo : GCtx So // Γo.erase = G }
  | .cons .nil X => ⟨GCtx.nil.cons (embed X), by simp only [GCtx.erase, erase_embed]⟩
  | .consSelf .nil X => ⟨GCtx.nil.consSelf (embed X), by simp only [GCtx.erase, erase_embed]⟩

/-- **The abstract interface of the full adaptation, in the extended target, in every context
of the pinned syntax for `o`** and every claim environment: the context and the result type of
the pinned `inner_typed`, at the erasure of its subject. -/
def fig2_open_typed (G : Ctx So) (Δ : SCl So) : STyo G Δ innerFS (.mu IP0) := by
  have h := (fig2Open (ctxOf G).1).typed CovOpenProof.contracts.c1 Δ
  rw [(ctxOf G).2] at h
  exact h

/-- **The diagnostic program under `o`, in every context of the pinned syntax for `o`**, at
`⊤`. -/
def diag_open_typed (G : Ctx So) (Δ : SCl So) : STyo G Δ innerS .top := by
  have h := (diagOpen (ctxOf G).1).typed CovOpenProof.contracts.c1 Δ
  rw [(ctxOf G).2] at h
  exact h

end Fig2C

import Coverage.Recovery
import SealSource.Elab

/-!
# The coverage contracts, as closed types (GDOT-67, new)

**Statements only.  None of these types is inhabited here, and nothing in this project proves
one of them.**  Each is a closed declaration of the statement of `coverage-contract.md` 3.3 and
3.4, in the sort of what it promises: `C1`, `C1g` and the five mode contracts are in `Type`,
since they promise typing derivations of the `Type`-valued accepted judgments; `C2`, `C2R`,
`R1`, `R2`, `R2₀`, `C3` are propositions.  No contract is replaced by `Nonempty` of a
derivation, by an existential image, or by an assumption.

| contract | statement |
|---|---|
| `C1` | every top-level `F1` derivation of `Γ ⊢ e : T` has `STy Γ° Δ ⟦D⟧ T°`, for every `Δ` |
| `C1g` | every `F1` derivation at `(u, Θ)`, under `Inv Γ u Θ G Δ`, has `STy G Δ ⟦D⟧ T°` |
| `C1gOP`, `C1gOS` | class O under `Inv`: `STy G Δ (.path p) T°`; `SSub G Δ T₁° T₂°` |
| `C1gNP`, `C1gNS` | class N under `InvN`: `NPath G Δ a p T°`; `NSub G Δ a T₁° T₂°` |
| `C1gJ` | class J under `Θ ≤ Δ`, for every `G`: `JSub n G Δ T₁° T₂°` |
| `C2` | `eraseSkip e ⇝ ⟦D⟧`, for every `F1` derivation |
| `C2R` | its consequence with `R2`: `back ⟦D⟧ ≈ (eraseSkip e)↓` |
| `R1` | every term with no `skip` is related to some term |
| `R2` | recovery: `e ⇝ t` gives `back t ≈ e↓` |
| `R2₀` | for `e` with no later inside a type definition: `e ⇝ t` gives `back t ≈ e` |
| `C3` | for a top-level derivation of a closed term: `SafeImage ⟦D⟧ T°`, the conclusions of the accepted `source_safety` and `source_lift` |

`C3` is **safety of the image** under the pinned store reduction.  It is not a statement about
the gDOT reduction of `e`.  `SafeImage` names the two accepted conclusions, and
`safeImage_of_sty` checks that they are what `source_safety` and `source_lift` give for a closed
`STy` derivation; that lemma is about the accepted judgment and proves no contract.

The plus classes O⁺ and N⁺ have no clause of their own in the contract: a derivation in O⁺ is
used at a path or at an object, inside the cases of `C1gOP`, `C1gNP` and of the object rules.
-/

namespace Coverage

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Conf Reds NormForm PathSafe)
open CoPDotProbe (PRel)
open CoPDotAnn
open CoPDotEval (SealTab)
open CoPDotMach
open CoPDotBridge
open SealPaths
open SealStore
open SealSource
open RuleAudit

/-! ## Typing -/

/-- **C1, typing.**  The image of a top-level `F1` derivation is typed by the unchanged
`SealSource.STy`, in the erased context, at the erased type, in every claim environment. -/
def C1 : Type :=
  {s : Sig} → (Γ : GCtx s) → (e : GTm s) → (T : GTy s) → (D : F1top Γ e T) → (Δ : SCl s) →
    STy Γ.erase Δ D.img T.erase

/-- **C1g, the form proved by induction**: at any unreadable set and anchors, in any target
context and claims related to the gDOT context by `Inv`. -/
def C1g : Type :=
  {s : Sig} → (Γ : GCtx s) → (u : Av s) → (Θ : GCl s) → (e : GTm s) → (T : GTy s) →
    (D : F1 Γ u Θ e T) → (G : Ctx s) → (Δ : SCl s) → Inv Γ u Θ G Δ → STy G Δ D.img T.erase

/-- C1g, class O, path typing. -/
def C1gOP : Type :=
  {s : Sig} → (Γ : GCtx s) → (u : Av s) → (Θ : GCl s) → (p : Path s) → (T : GTy s) →
    (i : Nat) → OP Γ u Θ p T i → (G : Ctx s) → (Δ : SCl s) → Inv Γ u Θ G Δ →
    STy G Δ (.path p) T.erase

/-- C1g, class O, subtyping. -/
def C1gOS : Type :=
  {s : Sig} → (Γ : GCtx s) → (u : Av s) → (Θ : GCl s) → (i : Nat) → (T₁ T₂ : GTy s) →
    OS Γ u Θ i T₁ T₂ → (G : Ctx s) → (Δ : SCl s) → Inv Γ u Θ G Δ → SSub G Δ T₁.erase T₂.erase

/-- C1g, class N, path typing: in the target avoiding mode at the same set. -/
def C1gNP : Type :=
  {s : Sig} → (Γ : GCtx s) → (u a : Av s) → (Θ : GCl s) → (p : Path s) → (T : GTy s) →
    (i : Nat) → NP Γ u a Θ p T i → (G : Ctx s) → (Δ : SCl s) → InvN Γ u a Θ G Δ →
    NPath G Δ a p T.erase

/-- C1g, class N, subtyping. -/
def C1gNS : Type :=
  {s : Sig} → (Γ : GCtx s) → (u a : Av s) → (Θ : GCl s) → (i : Nat) → (T₁ T₂ : GTy s) →
    NS Γ u a Θ i T₁ T₂ → (G : Ctx s) → (Δ : SCl s) → InvN Γ u a Θ G Δ →
    NSub G Δ a T₁.erase T₂.erase

/-- C1g, class J: in justification mode at the same level, in every target context, when the
anchors are claims. -/
def C1gJ : Type :=
  {s : Sig} → (n : Nat) → (Θ : GCl s) → (Γ : GCtx s) → (i : Nat) → (T₁ T₂ : GTy s) →
    JS n Θ Γ i T₁ T₂ → (G : Ctx s) → (Δ : SCl s) → AnchLe Θ Δ → JSub n G Δ T₁.erase T₂.erase

/-! ## The image is the given program -/

/-- **C2.**  The image is related by `⇝` to the source with its `skip` deleted. -/
def C2 : Prop :=
  ∀ {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (e : GTm s) (T : GTy s)
    (D : F1 Γ u Θ e T), Tr e.eraseSkip D.img

/-- C2 with recovery: the readback of the image is the observable source, up to `≈`. -/
def C2R : Prop :=
  ∀ {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (e : GTm s) (T : GTy s)
    (D : F1 Γ u Θ e T), Eqv (back D.img) e.eraseSkip.down

/-- **R1.**  Every term with no `skip` is related to some term. -/
def R1 : Prop := ∀ {s : Sig} (e : GTm s), e.noSkip = true → ∃ t : Tm s, Tr e t

/-- **R2, recovery.**  The readback of a related term is the source with the laters of its type
definitions erased, up to `≈`. -/
def R2 : Prop := ∀ {s : Sig} (e : GTm s) (t : Tm s), Tr e t → Eqv (back t) e.down

/-- **R2₀.**  For a source with no later inside a type-definition body, the readback is the
source, up to `≈`. -/
def R2₀ : Prop :=
  ∀ {s : Sig} (e : GTm s) (t : Tm s), e.plainDefs = true → Tr e t → Eqv (back t) e

/-! ## Closed safety of the image -/

/-- The conclusions of the accepted `source_safety` and `source_lift`, for a closed term `t` of
the pinned syntax and a type `T`: every configuration that the pinned source reduction reaches
from `t` is a normal form or steps, and a path in focus has safe lookup; and one admissible
annotation of `t`, fixed before the executions, lifts every one of them. -/
def SafeImage (t : Tm []) (T : Ty []) : Prop :=
  (∀ {c : Conf}, Reds ⟨[], .nil, t⟩ c →
    (NormForm c.tm ∨ ∃ c', PDot.Source.Step c c') ∧
      (∀ p, c.tm = .path p → PathSafe c.store p)) ∧
  (∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a T ∧ a.erase = t ∧
    ∀ {c : Conf}, Reds ⟨[], .nil, t⟩ c →
      ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
        MSteps (Cfg.init a) st ρ ∧ Ok st (T.rename ρ) ∧ st.erase = c)

/-- `SafeImage` is what the two accepted theorems conclude from a closed `STy` derivation.  A
fact about the accepted judgment: it mentions no gDOT derivation and proves no contract. -/
theorem safeImage_of_sty {t : Tm []} {T : Ty []} (d : STy .nil SCl.empty t T) : SafeImage t T :=
  ⟨fun hc => source_safety d hc, source_lift d⟩

/-- **C3, closed safety of the image.**  For a top-level derivation of a closed term, the image
has `SafeImage` at the erased type.  A statement about the pinned reduction of `⟦D⟧`, not about
the gDOT reduction of `e`. -/
def C3 : Prop := ∀ (e : GTm []) (T : GTy []) (D : F1top .nil e T), SafeImage D.img T.erase

end Coverage

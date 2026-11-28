import Coverage.Contracts
import ReachSubst.Closed
import Bench.ListWitness
import CovAnd.Include

/-!
# The contracts of the extended fragment, as closed types (GDOT-70, new)

**Statements.  The general coverage contracts, the list witness and the caller boundary are not
inhabited in this module, and nothing here proves one of them.**  Each is a closed declaration,
in the sort of what it promises.  No contract is an axiom, a hypothesis of another contract or a
`Nonempty` of a derivation.

| obligation of GDOT-70 | type | status in this project |
|---|---|---|
| old-fragment inclusion | `Inclusion` | inhabited by structural maps: `inclusion` (`CovAnd/Instances.lean`) |
| source fidelity | `SourceFidelity` | inhabited by the forgetting maps: `sourceFidelity` |
| general coverage, typing | `C1a`, `C1ga`, `C1gOPa`, `C1gOSa` | **unproved** |
| general coverage, classes N and J | `C1gNPa`, `C1gNSa`, `C1gJa` | the frozen types; the accepted inhabitants |
| the image is the given program | `C2a`, `C2Ra` | **unproved** |
| syntax only | `R1a`, `R2a`, `R2₀a` | the frozen types; the accepted proofs |
| closed safety of the image | `C3a` | **unproved** |
| exact list witness | `ListWitness` | inhabited by one derivation: `listWitness` (`CovAnd/Instances.lean`) |
| list consequences | `ListTyped`, `ListTr`, `ListBack`, `ListSafe` | **unproved**; maps from the general contracts are given |
| caller boundary | `CallerBoundary` | **unproved** |

**What changes against `Coverage/Contracts.lean`.**  In `C1`, `C1g`, `C1gOP`, `C1gOS`, `C2`,
`C2R`, `C3` the marked family and its image are replaced by those of the extended fragment:
`F1` by `F1a`, `F1top` by `F1atop`, `OP` by `OPa`, `OS` by `OSa`, `F1.img` by `F1a.img`.  Every
binder, the invariant `Inv`, the target judgments, the erasure, `Tr`, `Eqv`, `back` and
`SafeImage` are those of the frozen module.  The contracts of classes N and J and the three
syntax-only contracts mention none of the changed families: their types are the frozen types.

The plus class O⁺ has, as before, no clause of its own: a derivation of `OSpa` is used at a
path or at an object, inside the cases of `C1gOPa` and of the object rules.  The added rule
`OSpa.and` is such a derivation.
-/

namespace CovAnd

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage

/-! ## Old-fragment inclusion -/

/-- **Inclusion of the frozen fragment.**  A transport of every derivation of the five frozen
families that the extension replaces, at the same indices and with no premise; the image of a
transported term derivation is the image of the given one; the precise declarations and the
definitions of a transported object are those of the given one. -/
structure Inclusion : Type where
  op : {s : Sig} → {Γ : GCtx s} → {u : Av s} → {Θ : GCl s} → {p : Path s} → {T : GTy s} →
    {i : Nat} → OP Γ u Θ p T i → OPa Γ u Θ p T i
  os : {s : Sig} → {Γ : GCtx s} → {u : Av s} → {Θ : GCl s} → {i : Nat} → {T₁ T₂ : GTy s} →
    OS Γ u Θ i T₁ T₂ → OSa Γ u Θ i T₁ T₂
  osp : {s : Sig} → {Γ : GCtx s} → {u : Av s} → {Θ : GCl s} → {i : Nat} → {T₁ T₂ : GTy s} →
    OSp Γ u Θ i T₁ T₂ → OSpa Γ u Θ i T₁ T₂
  f1 : {s : Sig} → {Γ : GCtx s} → {u : Av s} → {Θ : GCl s} → {e : GTm s} → {T : GTy s} →
    F1 Γ u Θ e T → F1a Γ u Θ e T
  mems : {t : Sig} → {n : Nat} → {Γ : GCtx t} → {ud ub : Av t} → {ΘO ΘJ : GCl t} →
    {ds : GDms t} → {T : GTy t} → {I : List (GDecl t)} → {ks : GTrees t} →
    Mems n Γ ud ub ΘO ΘJ ds T I ks → Memsa n Γ ud ub ΘO ΘJ ds T I ks
  img : ∀ {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s}
    (D : F1 Γ u Θ e T), (f1 D).img = D.img
  decs : ∀ {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} (m : Mems n Γ ud ub ΘO ΘJ ds T I ks),
    (mems m).decs = m.decs
  defs : ∀ {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} (m : Mems n Γ ud ub ΘO ΘJ ds T I ks),
    (mems m).defs = m.defs

/-! ## Source fidelity -/

/-- **Source fidelity.**  Every derivation of the five new families gives a derivation of the
transcribed gDOT judgment of the same sequent, at the same indices. -/
structure SourceFidelity : Type where
  op : {s : Sig} → {Γ : GCtx s} → {u : Av s} → {Θ : GCl s} → {p : Path s} → {T : GTy s} →
    {i : Nat} → OPa Γ u Θ p T i → GPath Γ p T i
  os : {s : Sig} → {Γ : GCtx s} → {u : Av s} → {Θ : GCl s} → {i : Nat} → {T₁ T₂ : GTy s} →
    OSa Γ u Θ i T₁ T₂ → GSub Γ i T₁ T₂
  osp : {s : Sig} → {Γ : GCtx s} → {u : Av s} → {Θ : GCl s} → {i : Nat} → {T₁ T₂ : GTy s} →
    OSpa Γ u Θ i T₁ T₂ → GSub Γ i T₁ T₂
  f1 : {s : Sig} → {Γ : GCtx s} → {u : Av s} → {Θ : GCl s} → {e : GTm s} → {T : GTy s} →
    F1a Γ u Θ e T → GTyp Γ e T
  mems : {t : Sig} → {n : Nat} → {Γ : GCtx t} → {ud ub : Av t} → {ΘO ΘJ : GCl t} →
    {ds : GDms t} → {T : GTy t} → {I : List (GDecl t)} → {ks : GTrees t} →
    Memsa n Γ ud ub ΘO ΘJ ds T I ks → GDmsTy Γ ds T

/-! ## Typing -/

/-- **C1 for the extended fragment.**  The image of a top-level derivation is typed by the
unchanged `SealSource.STy`, in the erased context, at the erased type, in every claim
environment. -/
def C1a : Type :=
  {s : Sig} → (Γ : GCtx s) → (e : GTm s) → (T : GTy s) → (D : F1atop Γ e T) → (Δ : SCl s) →
    STy Γ.erase Δ D.img T.erase

/-- **C1g for the extended fragment**: at any unreadable set and anchors, in any target context
and claims related to the gDOT context by the frozen `Inv`. -/
def C1ga : Type :=
  {s : Sig} → (Γ : GCtx s) → (u : Av s) → (Θ : GCl s) → (e : GTm s) → (T : GTy s) →
    (D : F1a Γ u Θ e T) → (G : Ctx s) → (Δ : SCl s) → Inv Γ u Θ G Δ → STy G Δ D.img T.erase

/-- C1g, class O of the extended fragment, path typing. -/
def C1gOPa : Type :=
  {s : Sig} → (Γ : GCtx s) → (u : Av s) → (Θ : GCl s) → (p : Path s) → (T : GTy s) →
    (i : Nat) → OPa Γ u Θ p T i → (G : Ctx s) → (Δ : SCl s) → Inv Γ u Θ G Δ →
    STy G Δ (.path p) T.erase

/-- C1g, class O of the extended fragment, subtyping. -/
def C1gOSa : Type :=
  {s : Sig} → (Γ : GCtx s) → (u : Av s) → (Θ : GCl s) → (i : Nat) → (T₁ T₂ : GTy s) →
    OSa Γ u Θ i T₁ T₂ → (G : Ctx s) → (Δ : SCl s) → Inv Γ u Θ G Δ → SSub G Δ T₁.erase T₂.erase

/-- C1g, class N, path typing: the frozen type.  Class N is not changed. -/
abbrev C1gNPa : Type := Coverage.C1gNP

/-- C1g, class N, subtyping: the frozen type. -/
abbrev C1gNSa : Type := Coverage.C1gNS

/-- C1g, class J: the frozen type.  Class J is not changed. -/
abbrev C1gJa : Type := Coverage.C1gJ

/-! ## The image is the given program -/

/-- **C2 for the extended fragment.**  The image is related by `⇝` to the source with its `skip`
deleted. -/
def C2a : Prop :=
  ∀ {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (e : GTm s) (T : GTy s)
    (D : F1a Γ u Θ e T), Tr e.eraseSkip D.img

/-- C2 with recovery, for the extended fragment: the readback of the image is the observable
source, up to `≈`. -/
def C2Ra : Prop :=
  ∀ {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (e : GTm s) (T : GTy s)
    (D : F1a Γ u Θ e T), Eqv (back D.img) e.eraseSkip.down

/-- R1: the frozen type.  It mentions no marked family. -/
abbrev R1a : Prop := Coverage.R1

/-- R2: the frozen type. -/
abbrev R2a : Prop := Coverage.R2

/-- R2₀: the frozen type. -/
abbrev R2₀a : Prop := Coverage.R2₀

/-! ## Closed safety of the image -/

/-- **C3 for the extended fragment.**  For a top-level derivation of a closed term, the image
has the frozen `SafeImage` at the erased type. -/
def C3a : Prop := ∀ (e : GTm []) (T : GTy []) (D : F1atop .nil e T), SafeImage D.img T.erase

/-! ## The list client -/

/-- **The exact list witness.**  A top-level derivation of the extended fragment of the gDOT
term `Bench.LW.progE` at the type `Bench.LW.R0`, both fixed in GDOT-69, whose image is the
accepted list client and whose type erases to its accepted result type.  It has no hypothesis:
the two judgments `Bench.LW.CellHyp` and `Bench.LW.NilHyp` do not occur. -/
structure ListWitness : Type where
  derivation : F1atop GCtx.nil Bench.LW.progE Bench.LW.R0
  image_eq : derivation.img = ListIface.prog
  result_eq : (Bench.LW.R0 : GTy []).erase = ListIface.Elt

/-- The list client is typed by the unchanged target judgment at its exact result type, in
every claim environment. -/
def ListTyped : Type := (Δ : SCl []) → STy Ctx.nil Δ ListIface.prog ListIface.Elt

/-- The list client is related by `⇝` to its gDOT term with the `skip` deleted. -/
def ListTr : Prop := Tr Bench.LW.progE.eraseSkip ListIface.prog

/-- Recovery for the list client: the readback of the program is the gDOT term with its `skip`
deleted and the laters of its type definitions erased, up to `≈`.  The term has laters inside
type definitions (`progE_not_plain`), so the form without erasure is not stated. -/
def ListBack : Prop := Eqv (back ListIface.prog) Bench.LW.progE.eraseSkip.down

/-- The list client has the frozen `SafeImage` at its exact result type. -/
def ListSafe : Prop := SafeImage ListIface.prog ListIface.Elt

/-- The gDOT term of the list client has a later inside a type definition: `R2₀` does not
apply to it. -/
theorem progE_not_plain : (Bench.LW.progE.eraseSkip).plainDefs = false := rfl

/-! ### From the general contracts and the witness

Complete maps.  They prove no contract: each takes an inhabitant of a general contract and a
list witness. -/

/-- `ListTyped` from `C1a` and a witness. -/
def listTyped (c1 : C1a) (w : ListWitness) : ListTyped := fun Δ =>
  w.image_eq ▸ c1 GCtx.nil _ _ w.derivation Δ

/-- `ListTr` from `C2a` and a witness. -/
theorem listTr (c2 : C2a) (w : ListWitness) : ListTr := by
  show Tr Bench.LW.progE.eraseSkip ListIface.prog
  rw [← w.image_eq]
  exact c2 _ _ _ _ _ w.derivation

/-- `ListBack` from `C2Ra` and a witness. -/
theorem listBack (c2r : C2Ra) (w : ListWitness) : ListBack := by
  show Eqv (back ListIface.prog) Bench.LW.progE.eraseSkip.down
  rw [← w.image_eq]
  exact c2r _ _ _ _ _ w.derivation

/-- `ListSafe` from `C3a` and a witness. -/
theorem listSafe (c3 : C3a) (w : ListWitness) : ListSafe := by
  show SafeImage ListIface.prog ListIface.Elt
  rw [← w.image_eq]
  exact c3 _ _ w.derivation

/-! ## The caller -/

/-- **The caller boundary for the extended fragment**: no top-level derivation of the extended
fragment, of any gDOT term at any gDOT type, has the opened-body caller as image.  Unproved.
The accepted `Bench.Caller.caller_not_image` is about the frozen fragment and does not give
this. -/
def CallerBoundary : Prop :=
  ∀ (e : GTm []) (T : GTy []) (D : F1atop GCtx.nil e T), D.img ≠ ReachSubst.P

end CovAnd

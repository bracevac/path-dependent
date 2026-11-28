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

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotEval/Seals.lean` of the frozen GDOT-80 package (sha256 `c7075e5f95ce467361ad3d14ef5bab503aade9b41d1130a8f792a86f5414ca41`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotEval.Seals` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe3/CoPDotEval/Seals.lean` (sha256 `b85f00a9e7d9c5df4fcbb026b15b71c56858e2970be47a71669a7d6e5809e6d6`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotEvalW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotAnnW (PEv Co)

theorem strengthen_weaken : ∀ l : Path s, strengthen (l.rename (Rename.succ (k := .var))) = some l
  | .var _ => rfl
  | .sel p a => by
      show (strengthen (p.rename Rename.succ)).map (·.sel a) = _
      rw [strengthen_weaken p]
      rfl


theorem strengthen_some : ∀ {l : Path (s,x)} {l₀ : Path s}, strengthen l = some l₀ →
    l = l₀.rename (Rename.succ (k := .var))
  | .var .here, _, h => nomatch h
  | .var (.there _), _, h => by
      cases h
      rfl
  | .sel p a, l₀, h => by
      have h' : (strengthen p).map (·.sel a) = some l₀ := h
      cases hp : strengthen p with
      | none => rw [hp] at h'; cases h'
      | some p₀ =>
          rw [hp] at h'
          cases h'
          show Path.sel p a = Path.sel (p₀.rename Rename.succ) a
          rw [strengthen_some hp]


/-- A path has no strengthening exactly when its root is the bound variable. -/
theorem strengthen_none : ∀ {l : Path (s,x)}, strengthen l = none ↔ l.root = .here
  | .var .here => ⟨fun _ => rfl, fun _ => rfl⟩
  | .var (.there _) => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .sel p a => by
      have ih := strengthen_none (l := p)
      constructor
      · intro h
        have h' : (strengthen p).map (·.sel a) = none := h
        cases hp : strengthen p with
        | none => exact ih.mp hp
        | some p₀ => rw [hp] at h'; cases h'
      · intro h
        show (strengthen p).map (·.sel a) = none
        rw [ih.mpr h]
        rfl


end CoPDotEvalW


namespace CoPDotAnnW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotEvalW (SealTab MemSeal)

end CoPDotAnnW

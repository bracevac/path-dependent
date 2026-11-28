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

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotAnn/Annotation.lean` of the frozen GDOT-80 package (sha256 `24b6f185158406715a24c80292bb4c96773c13c22f50e70a2d72a346c5cdd6c8`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotAnn.Annotation` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe2/CoPDotAnn/Annotation.lean` (sha256 `ff9bd19e0fe33b745afa37b9c99506c64f29aa5fda641abe0140ae0bbad22044`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotAnnW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl)

open CoPDotProbeW (PRel Conv)

/-- Typed nested introduction: from a typed annotation of the opened premise to `D-New`, with the
stored body built by re-skeletoning and the witness built from the enclosing evidence. -/
theorem DTy.new_of_opened {s : Sig} {J : PRel s} {Γ : Ctx s} {r : Path s} {b : Label}
    {T : Ty (s,x)} {k : Defs (s,x)} {D : ADefs s} {R : PEv s} {X : Ty s} {c : Co s}
    (ht : (Ty.mu T).tight = true)
    (hR : PTy J Γ R X) (hr : R.path = r) (hc : CTy J Γ c X (.rcd (.trm b (.mu T))))
    (hD : DsTy J Γ (r.sel b) D (T.substPath (r.sel b)))
    (he : D.erase = k.substPath (r.sel b)) :
    DTy J Γ r (.new b T (ADefs.reskelSelf k D) (.sel (.cast R c) b)) (.trm b (.mu T)) ∧
    (ADef.new b T (ADefs.reskelSelf k D) (.sel (.cast R c) b)).erase
      = .trm b (.defv (.new T k)) := by
  have hP : PTy J Γ (.sel (.cast R c) b) (.mu T) := .sel (.cast hR hc)
  have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
  have hl := ADefs.reskel_inst (k := k) (D := D) (.sel (.cast R c) b) (by rw [hpath]; exact he)
  refine ⟨.new ht hP hpath ?_, ?_⟩
  · rw [hl.2]
    exact hD
  · simp only [ADef.erase, hl.1]


namespace Annot


end Annot


end CoPDotAnnW

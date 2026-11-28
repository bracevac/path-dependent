import SealSource.Elab

/-!
# A given source execution, lifted from a source-derived annotation (GDOT-21, new)

`lift_known`: for a closed source derivation and **one given source execution** of its term,
there is an admissible annotation with that erasure, given by the elaboration of the derivation,
and a machine run from it to a configuration that satisfies the invariant and erases to the end
of the execution.  It is `source_lift` at one execution.

The annotation is the one of `source_lift`: it does not depend on the execution.  Nothing
identifies it with a hand-written annotation of the same program.
-/

namespace ResultSource

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Tm Conf Reds)
open CoPDotProbe (PRel)
open CoPDotAnn
open CoPDotEval (SealTab)
open CoPDotMach
open SealStore (Adm)
open SealSource

theorem lift_known {t : Tm []} {T : Ty []} (d : STy .nil SCl.empty t T) {c : Conf}
    (hc : Reds ⟨[], .nil, t⟩ c) :
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a T ∧ a.erase = t ∧
      ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
        MSteps (Cfg.init a) st ρ ∧ Ok st (T.rename ρ) ∧ st.erase = c := by
  obtain ⟨a, ha, he, hl⟩ := source_lift d
  obtain ⟨st, ρ, hs, hok, hst⟩ := hl hc
  exact ⟨a, ha, he, st, ρ, hs, hok, hst⟩

end ResultSource

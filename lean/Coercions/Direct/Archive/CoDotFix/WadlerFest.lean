import Coercions.Direct.Archive.CoDotFix.Bridge
import Coercions.FC.DotMNF.WadlerFest.Correspondence
import Coercions.FC.DotMNF.WadlerFest.Erasure
import Coercions.FC.DotMNF.WadlerFest.OperationalCorrespondence
import Coercions.FC.DotMNF.WadlerFest.ReductionProgress
import Coercions.FC.DotMNF.WadlerFest.Sorted

/-!
# Safety of the four DOT / WadlerFest source presentations through `CoDotFix`

1. `DotMNF` (`CoDotFixSafety.dot_safety`)
2. `WadlerFest` (`WadlerFest.codotfix_safety`)
3. `WadlerFest.Retained` (`WadlerFest.Retained.codotfix_safety`)
4. `WadlerFest.Sorted` (`WadlerFest.Sorted.codotfix_safety`)
-/

namespace CoDotFixSafety

open FCdot (Sig)

theorem dot_safety {t : DotMNF.Tm []} {T : DotMNF.Ty []} (h : DotMNF.HasTy .nil t T)
    {s : Sig} {st : DotMNF.State s}
    (run : DotMNF.Steps (⟨.nil, .nil, t⟩ : DotMNF.State []) st) :
    st.Final ∨ ∃ (s' : Sig) (st' : DotMNF.State s'), DotMNF.Step st st' := by
  obtain ⟨cst, hok, he⟩ := CoDotFix.source_reach h run
  subst he
  exact CoDotFix.erase_not_stuck hok

end CoDotFixSafety

namespace WadlerFest

open FCdot (Sig)
open DotMNF (Ty)

theorem codotfix_safety {t : Tm []} {T : Ty []} (h : HasTy .nil t T)
    {s : Sig} {st : State s} (run : Steps (⟨.nil, .nil, t⟩ : State []) st) :
    st.Final ∨ ∃ (s' : Sig) (st' : State s'), Step st st' := by
  rcases CoDotFixSafety.dot_safety h.eraseAnnotations_closed
      (eraseAnnotations_steps run) with hf | ⟨s', u, hu⟩
  · exact .inl (st.eraseAnnotations_final_iff.mp hf)
  · obtain ⟨st', hst', _⟩ := eraseAnnotations_reflect hu
    exact .inr ⟨s', st', hst'⟩

theorem codotfix_not_stuck {t : Tm []} {T : Ty []} (h : HasTy .nil t T)
    {s : Sig} {st : State s} (run : Steps (⟨.nil, .nil, t⟩ : State []) st) :
    ¬ st.Stuck := by
  intro ⟨hnf, hns⟩
  exact (codotfix_safety h run).elim hnf hns

namespace Retained

theorem codotfix_not_stuck {t u : Tm []} {T : DotMNF.Ty []}
    (h : HasTy .nil t T) (run : Steps .nil t u) : ¬ Stuck .nil u := by
  intro hs
  have hb := run.behavior_back .nil h.wf .nil (hs.behavior .nil)
  obtain ⟨s, st, hr, hst⟩ := hb.stuck_run
  exact WadlerFest.codotfix_not_stuck h hr hst

theorem codotfix_safety {t u : Tm []} {T : DotMNF.Ty []}
    (h : HasTy .nil t T) (run : Steps .nil t u) :
    Answer u ∨ ∃ v, Red .nil u v := by
  rcases trichotomy Store.nil u with ha | hr | hs
  · exact .inl ha
  · exact .inr hr
  · exact False.elim (codotfix_not_stuck h run hs)

end Retained

namespace Sorted

theorem codotfix_safety {t u : Tm []} {T : Ty []}
    (h : HasTy .nil t T) (run : Steps .nil t u) :
    Answer u ∨ ∃ v : Tm [], Red .nil u v := by
  rcases WadlerFest.Retained.codotfix_safety h.raw run.raw with ha | ⟨v, hv⟩
  · exact .inl ha
  · exact .inr ⟨⟨v, hv.labelSorted .nil u.property⟩, hv⟩

end Sorted

end WadlerFest

import Coercions.Direct.Archive.CoDotFix.Eval

/-!
# CoDot-Fix Elimination: peeling `fld` and `all` wrappers
-/

namespace CoDotFix

open FCdot (Kind Sig BVar Rename Label)
open DotMNF (Ty Path)

theorem sel_step_wrapper {Γ : Ctx s} (wf : Γ.WF) {x : BVar s .var} {ws : List (Wrap s)}
    {a : Label} {c : Co s 0} {T : Ty s}
    (hx : VTy Γ ⟨x, .fld a c :: ws⟩ (.fld a T)) :
    ∃ T1, VTy Γ ⟨x, ws⟩ (.fld a T1) ∧ CoTy Γ CoEnv.empty none c T1 T := by
  rcases VTy.canon_fld wf hx with ⟨h, _⟩ | ⟨_, _, T1, hws, hv, hc⟩
  · cases h
  · cases hws; exact ⟨T1, hv, hc⟩

theorem app_step_wrapper {Γ : Ctx s} (wf : Γ.WF) {f z : BVar s .var} {ws : List (Wrap s)}
    {c : Co s 0} {d : Co (s,x) 0} {S : Ty s} {T : Ty (s,x)} {e : Co s 0}
    (hf : VTy Γ ⟨f, .all c d :: ws⟩ (.all S T))
    (he : CoTy Γ CoEnv.empty (some z) e (Γ.lookup z) S) :
    ∃ S1 T1, VTy Γ ⟨f, ws⟩ (.all S1 T1) ∧
      CoTy Γ CoEnv.empty (some z) (.seq e c) (Γ.lookup z) S1 ∧
      CoTy Γ CoEnv.empty none (d.csubst (CoSub.inst z e)) (T1.substVar z) (T.substVar z) := by
  rcases VTy.canon_all wf hf with ⟨h, _⟩ | ⟨_, _, _, S1, T1, hws, hv, hc, hd⟩
  · cases h
  · cases hws
    have hd0 : CoTy (Γ.cons S false) CoEnv.empty none d T1 T := by
      rwa [CoEnv.weaken, CoEnv.empty_rename] at hd
    exact ⟨S1, T1, hv, .seq he (hc.anySubject (some z)), hd0.csubst0 (CoSub.inst_ok he)⟩


end CoDotFix

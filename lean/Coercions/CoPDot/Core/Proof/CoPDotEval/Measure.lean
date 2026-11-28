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
import Coercions.CoPDot.Core.Proof.CoPDotEval.Seals
import Coercions.CoPDot.Core.Proof.CoPDotEval.Views
import Coercions.CoPDot.Core.Proof.CoPDotEval.Canon
import Coercions.CoPDot.Core.Proof.CoPDotEval.Eval
import Coercions.CoPDot.Core.Proof.CoPDotStore.Binding
import Coercions.CoPDot.Core.Proof.CoPDotStore.Renaming
import Coercions.CoPDot.Core.Proof.CoPDotStore.Substitution
import Coercions.CoPDot.Core.Proof.CoPDotStore.Instantiate
import Coercions.CoPDot.Core.Proof.CoPDotEval.Backed
import Coercions.CoPDot.Core.Proof.CoPDotEval.Safety

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotEval/Measure.lean` of the frozen GDOT-80 package (sha256 `cd5cbb0868932aa02ccf3df5addfe6b8558418dd93f704de592f287140fbeaec`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotEval.Measure` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe3/CoPDotEval/Measure.lean` (sha256 `ab24fd459d25bace809da4f1ececca92c950bbc4b5757740a4a303e3770693fe`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotEvalW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv Head)

open CoPDotAnnW (PEv Co PTy CTy ESub ofPath)

theorem lvl_lt : ∀ {s : Sig} {k : Kind} (y : BVar s k), lvl y < s.length
  | _, _, .here => Nat.lt_succ_self _
  | _, _, .there y => Nat.lt_succ_of_lt (lvl_lt y)


theorem Path.root_subst : ∀ (p : Path s₁) (σ : PathSubst s₁ s₂),
    (p.subst σ).root = (σ.var p.root).root
  | .var _, _ => rfl
  | .sel p _, σ => Path.root_subst p σ


theorem View.ch_repath (φ : Nat → Nat) : ∀ (w : View s) (p : Path s),
    (w.repath p).ch φ = w.ch φ
  | .bare _, _ => rfl
  | .wrap _ w, p => by simp only [View.repath, View.ch, View.ch_repath φ w p]
  | .both w₁ w₂, p => by
      simp only [View.repath, View.ch, View.ch_repath φ w₁ p, View.ch_repath φ w₂ p]
  | .fldI _ _ w, p => by simp only [View.repath, View.ch, View.ch_repath φ w _]
  | .inj _ _ w, p => by simp only [View.repath, View.ch, View.ch_repath φ w p]


theorem compile_ch (φ : Nat → Nat) : ∀ (P : PEv s), (compile P).ch φ = evCh φ P
  | .var _ => rfl
  | .sel P _ => by simp only [compile, St.ch, evCh, compile_ch φ P]
  | .fldI _ _ Q => by simp only [compile, St.ch, evCh, compile_ch φ Q]
  | .sngl P Q => by simp only [compile, St.ch, evCh, compile_ch φ P, compile_ch φ Q]
  | .selS P _ Q => by simp only [compile, St.ch, evCh, compile_ch φ P, compile_ch φ Q]
  | .fold _ P => by simp only [compile, St.ch, evCh, compile_ch φ P]
  | .unfold P => by simp only [compile, St.ch, evCh, compile_ch φ P]
  | .srefl P => by simp only [compile, St.ch, evCh, compile_ch φ P]
  | .both P Q => by simp only [compile, St.ch, evCh, compile_ch φ P, compile_ch φ Q]
  | .cast P _ => by simp only [compile, St.ch, evCh, compile_ch φ P]
  | .sld _ _ _ _ => rfl


theorem Step.path {Γ : Ctx s} {Ξ : SealTab s} {e e' : St s} (hs : Step Γ Ξ e e') :
    e'.path = e.path := by
  induction hs with
  | sel_c _ ih => simp only [St.path, ih]
  | fldI_c _ _ => rfl
  | sngl_l _ ih => exact ih
  | sngl_r _ _ => rfl
  | selS_l _ ih => simp only [St.path, ih]
  | selS_r _ _ => rfl
  | fold_c _ ih => exact ih
  | unfold_c _ ih => exact ih
  | both_l _ ih => exact ih
  | both_r _ _ => rfl
  | app_c _ ih => exact ih
  | dn_l _ ih => exact ih
  | dn_r _ _ => rfl
  | up_l _ ih => exact ih
  | up_r _ _ => rfl
  | rp_l _ ih => exact ih
  | rp_r _ _ => rfl
  | rq_l _ ih => exact ih
  | rq_r _ _ => rfl
  | sel_fldI h => exact h
  | sngl_ret => exact View.repath_path _ _
  | app_p2_both h => exact h
  | srefl_c _ ih => exact ih  -- **GDOT-80**
  | _ => rfl


theorem LStep.lvl {Γ : Ctx s} (hloc : Local Γ) {p q : Path s} (h : LStep Γ p q) :
    lvl q.root ≤ lvl p.root := by
  induction h with
  | alias hl hc =>
      have h := hloc _ _ _ _ hl hc
      exact h
  | pre _ _ ih => exact ih


/-- **A lookup never leads to a newer root.** -/
theorem LSteps.lvl {Γ : Ctx s} (hloc : Local Γ) {p q : Path s} (h : LSteps Γ p q) :
    lvl q.root ≤ lvl p.root := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hs _ ih => exact Nat.le_trans ih (hs.lvl hloc)


/-- The images of the variables other than `z` are variables. -/
def VarsExcept (θ : ESub s₁ s₂) (z : BVar s₁ .var) : Prop :=
  ∀ y, y ≠ z → ∃ y', θ.var y = .var y'


theorem VarsExcept.lift {θ : ESub s₁ s₂} {z : BVar s₁ .var} (h : VarsExcept θ z) :
    VarsExcept θ.lift (.there z) := by
  intro y hy
  cases y with
  | here => exact ⟨.here, rfl⟩
  | there y =>
      obtain ⟨y', e⟩ := h y (fun e₀ => hy (by rw [e₀]))
      exact ⟨.there y', by show (θ.var y).rename Rename.succ = _; rw [e]; rfl⟩


/-- The substitution does not raise the level of a root, and does not enlarge the scope. -/
structure LvlLe (θ : ESub s₁ s₂) : Prop where
  size : s₂.length ≤ s₁.length
  root : ∀ y : BVar s₁ .var, lvl (θ.var y).path.root ≤ lvl y


theorem LvlLe.lift {θ : ESub s₁ s₂} (h : LvlLe θ) : LvlLe θ.lift where
  size := Nat.succ_le_succ h.size
  root := by
    intro y
    cases y with
    | here => exact h.size
    | there y =>
        show lvl ((θ.var y).rename Rename.succ).path.root ≤ lvl y
        rw [PEv.path_rename]
        have : ((θ.var y).path.rename Rename.succ).root
            = (Rename.succ (k := .var)).var (θ.var y).path.root := by
          generalize (θ.var y).path = p
          induction p with
          | var _ => rfl
          | sel p _ ih => exact ih
        rw [this]
        exact h.root y


theorem LvlLe.path {θ : ESub s₁ s₂} (h : LvlLe θ) (p : Path s₁) :
    lvl (p.subst θ.paths).root ≤ lvl p.root := by
  rw [Path.root_subst]
  exact h.root p.root


mutual
theorem evCh_esubst_le {φ : Nat → Nat} (hφ : ∀ {a b : Nat}, a ≤ b → φ a ≤ φ b) :
    ∀ {s₁ s₂ : Sig} (P : PEv s₁) (θ : ESub s₁ s₂) (z : BVar s₁ .var), VarsExcept θ z →
      LvlLe θ → P.Avoids z → evCh φ (P.esubst θ) ≤ evCh φ P
  | _, _, .var y, θ, z, hv, _, h => by
      obtain ⟨y', e⟩ := hv y h
      show evCh φ (θ.var y) ≤ _
      rw [e]
      exact Nat.le_refl _
  | _, _, .sel P _, θ, z, hv, hl, h => evCh_esubst_le hφ P θ z hv hl h
  | _, _, .fldI _ _ Q, θ, z, hv, hl, h => evCh_esubst_le hφ Q θ z hv hl h
  | _, _, .sngl P Q, θ, z, hv, hl, h =>
      Nat.add_le_add (evCh_esubst_le hφ P θ z hv hl h.1) (evCh_esubst_le hφ Q θ z hv hl h.2)
  | _, _, .selS P _ Q, θ, z, hv, hl, h =>
      Nat.add_le_add (evCh_esubst_le hφ P θ z hv hl h.1) (evCh_esubst_le hφ Q θ z hv hl h.2)
  | _, _, .fold _ P, θ, z, hv, hl, h => evCh_esubst_le hφ P θ z hv hl h
  | _, _, .unfold P, θ, z, hv, hl, h => evCh_esubst_le hφ P θ z hv hl h
  | _, _, .srefl P, θ, z, hv, hl, h => evCh_esubst_le hφ P θ z hv hl h
  | _, _, .both P Q, θ, z, hv, hl, h =>
      Nat.add_le_add (evCh_esubst_le hφ P θ z hv hl h.1) (evCh_esubst_le hφ Q θ z hv hl h.2)
  | _, _, .cast P c, θ, z, hv, hl, h =>
      Nat.add_le_add (evCh_esubst_le hφ P θ z hv hl h.1) (coCh_esubst_le hφ c θ z hv hl h.2)
  | _, _, .sld p _ _ _, θ, _, _, hl, _ => hφ (hl.path p)
theorem coCh_esubst_le {φ : Nat → Nat} (hφ : ∀ {a b : Nat}, a ≤ b → φ a ≤ φ b) :
    ∀ {s₁ s₂ : Sig} (c : Co s₁) (θ : ESub s₁ s₂) (z : BVar s₁ .var), VarsExcept θ z →
      LvlLe θ → c.Avoids z → coCh φ (c.esubst θ) ≤ coCh φ c
  | _, _, .id, _, _, _, _, _ => Nat.le_refl _
  | _, _, .top, _, _, _, _, _ => Nat.le_refl _
  | _, _, .bot, _, _, _, _, _ => Nat.le_refl _
  | _, _, .seq c d, θ, z, hv, hl, h =>
      Nat.add_le_add (coCh_esubst_le hφ c θ z hv hl h.1) (coCh_esubst_le hφ d θ z hv hl h.2)
  | _, _, .case c d, θ, z, hv, hl, h =>
      Nat.add_le_add (coCh_esubst_le hφ c θ z hv hl h.1) (coCh_esubst_le hφ d θ z hv hl h.2)
  | _, _, .p1, _, _, _, _, _ => Nat.le_refl _
  | _, _, .unmu, _, _, _, _, _ => Nat.le_refl _  -- **GDOT-80-R2**
  | _, _, .inl, _, _, _, _, _ => Nat.le_refl _
  | _, _, .p2, _, _, _, _, _ => Nat.le_refl _
  | _, _, .inr, _, _, _, _, _ => Nat.le_refl _
  | _, _, .pair c d, θ, z, hv, hl, h =>
      Nat.add_le_add (coCh_esubst_le hφ c θ z hv hl h.1) (coCh_esubst_le hφ d θ z hv hl h.2)
  | _, _, .fld _ c, θ, z, hv, hl, h => coCh_esubst_le hφ c θ z hv hl h
  | _, _, .typ _ c d, θ, z, hv, hl, h =>
      Nat.add_le_add (coCh_esubst_le hφ c θ z hv hl h.1) (coCh_esubst_le hφ d θ z hv hl h.2)
  | _, _, .all c d, θ, z, hv, hl, h =>
      Nat.add_le_add (coCh_esubst_le hφ c θ z hv hl h.1)
        (coCh_esubst_le hφ d θ.lift (.there z) hv.lift hl.lift h.2)
  | _, _, .dn R _, θ, z, hv, hl, h => evCh_esubst_le hφ R θ z hv hl h
  | _, _, .sself R, θ, z, hv, hl, h => evCh_esubst_le hφ R θ z hv hl h
  | _, _, .up R _, θ, z, hv, hl, h => by
      show evCh φ (R.esubst θ) + φ (lvl (R.esubst θ).path.root) ≤ evCh φ R + φ (lvl R.path.root)
      rw [PEv.path_esubst]
      exact Nat.add_le_add (evCh_esubst_le hφ R θ z hv hl h) (hφ (hl.path R.path))
  | _, _, .rp P _ _, θ, z, hv, hl, h => evCh_esubst_le hφ P θ z hv hl h.1
  | _, _, .rq P _ _, θ, z, hv, hl, h => evCh_esubst_le hφ P θ z hv hl h.1
  | _, _, .mu c, θ, z, hv, hl, h => coCh_esubst_le hφ c θ.lift (.there z) hv.lift hl.lift h
  | _, _, .dnS _ _ _, _, _, _, _, _ => Nat.le_refl _
end

/-- **Instantiating the body of a `mu` does not raise its charge.** -/
theorem coCh_inst_le {φ : Nat → Nat} (hφ : ∀ {a b : Nat}, a ≤ b → φ a ≤ φ b) {c : Co (s,x)}
    (hc : CoPDotAnnW.NoSelf c) (l : Path s) : coCh φ (c.inst l) ≤ coCh φ c := by
  refine coCh_esubst_le hφ c (ESub.one (ofPath l)) .here ?_ ?_ hc
  · intro y hy
    cases y with
    | here => exact absurd rfl hy
    | there y => exact ⟨y, rfl⟩
  · refine ⟨Nat.le_succ _, ?_⟩
    intro y
    cases y with
    | here =>
        show lvl (ofPath l).path.root ≤ _
        rw [CoPDotAnnW.ofPath_path]
        exact Nat.le_of_lt (lvl_lt l.root)
    | there y => exact Nat.le_refl _


/-- **Every step lowers the size plus the charge**, for every state, over a local context with a
potential. -/
theorem Step.measure_lt {Γ : Ctx s} {Ξ : SealTab s} {φ : Nat → Nat} (hloc : Local Γ)
    (hφ : Potential Ξ φ) {e e' : St s} (hs : Step Γ Ξ e e') :
    e'.m + e'.ch φ < e.m + e.ch φ := by
  induction hs with
  | @app_mu w c hn =>
      have h₁ := coSize_inst hn (l := w.path)
      have h₂ := coCh_inst_le hφ.mono hn w.path
      simp only [St.m, St.ch, coSize, coCh, h₁]
      omega
  | up_r hs ih =>
      simp only [St.m, St.ch, (Step.path hs)]
      omega
  | sld hm =>
      have := hφ.pays _ _ _ hm
      simp only [St.m, St.ch, View.weight, View.ch, Wrap.weight, Wrap.co, coCh]
      omega
  | up_force hl hm =>
      have h₁ := hφ.pays _ _ _ hm
      have h₂ := hφ.mono (hl.lvl hloc)
      simp only [St.m, St.ch, View.weight, View.ch, St.path, View.path] at h₂ ⊢
      omega
  | _ =>
      simp only [St.m, St.ch, View.weight, View.ch, Wrap.weight, Wrap.co, coSize, coCh,
        View.weight_repath, View.ch_repath, compile_m, compile_ch, compile_path, St.path,
        View.path] <;> omega


/-- **Termination from every state.** -/
theorem step_acc {Γ : Ctx s} {Ξ : SealTab s} {φ : Nat → Nat} (hloc : Local Γ)
    (hφ : Potential Ξ φ) (e : St s) : Acc (fun e' e => Step Γ Ξ e e') e := by
  have hwf : ∀ n (e : St s), e.m + e.ch φ ≤ n → Acc (fun e' e => Step Γ Ξ e e') e := by
    intro n
    induction n with
    | zero =>
        intro e he
        exact ⟨e, fun e' hs =>
          absurd (Nat.lt_of_lt_of_le (hs.measure_lt hloc hφ) he) (Nat.not_lt_zero _)⟩
    | succ n ih =>
        intro e he
        exact ⟨e, fun e' hs =>
          ih e' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (hs.measure_lt hloc hφ) he))⟩
  exact hwf (e.m + e.ch φ) e (Nat.le_refl _)


end CoPDotEvalW

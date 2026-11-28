import CoPDotEval.Safety

/-!
# The measure of the extended evaluator (GDOT-4, new)

The accepted `Step.measure_lt` had no hypothesis.  With seals it cannot: two steps take a coercion
out of the store.  The replacement adds to the accepted size a **charge**, computed from a
potential on the levels of variables.

* `lvl y`: the level of a variable, the number of binders below it.  It is the age of a store
  variable, and it does not change when the store grows (`lvl_succ`).  A bound variable has a
  level above every variable of its scope (`lvl_lt`).
* `evCh φ`, `coCh φ`, `View.ch φ`, `St.ch φ`: the charge.  A projection `up R A` is charged
  `φ` at the level of **the root of the path of `R`**; a sealed claim `sld p …` is charged `φ` at
  the level of the root of `p`; a pending `up e A f` is charged `φ` at the root of the subject of
  its evidence.  A suspended injection is not charged.
* `Step.path`: every step keeps the subject of the state, with no typing hypothesis.  This is why
  the two accepted rules `sel_fldI` and `app_p2_both` carry the well-formedness of their view.
* `Local Γ`, **locality** of the context: an alias step from a location leads to a path whose
  root is not newer.  `LSteps.lvl`: hence a lookup never leads to a newer root.  So the root that
  a projection forces at is no newer than the root its charge was computed from.
* `Potential Ξ φ`: `φ` is monotone, and at every sealed member it pays for the size and the charge
  of the two coercions of the seal.  *Changed for GDOT-13:* the payment is at the level of the
  **root of the anchor**, and it is asked of every entry of the table, so `φ` at a level pays for
  every sealed location and label under the root of that level.  The charges were already
  computed from roots of paths; they are not changed.
* `evCh_esubst_le`, `coCh_esubst_le`, `coCh_inst_le`: under a monotone `φ`, instantiating the body
  of a `mu` at a path does not raise its charge.  The accepted `coSize_inst` gives the size.
* **`Step.measure_lt`**: over a local context with a potential, every step lowers
  `e.m + e.ch φ`, for every state, typed or not.
* `step_acc`: so the evaluator terminates from every state.
-/

namespace CoPDotEval

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv Head)
open CoPDotAnn (PEv Co PTy CTy ESub ofPath)

/-! ## Levels -/

/-- The level of a variable: the number of binders below it. -/
def lvl : {s : Sig} → {k : Kind} → BVar s k → Nat
  | _, _, .here (s := s) => s.length
  | _, _, .there y => lvl y

theorem lvl_lt : ∀ {s : Sig} {k : Kind} (y : BVar s k), lvl y < s.length
  | _, _, .here => Nat.lt_succ_self _
  | _, _, .there y => Nat.lt_succ_of_lt (lvl_lt y)

/-- Weakening keeps the level. -/
theorem lvl_succ {s : Sig} (y : BVar s .var) :
    lvl ((Rename.succ (k := .var) (s := s)).var y) = lvl y := rfl

theorem Path.root_subst : ∀ (p : Path s₁) (σ : PathSubst s₁ s₂),
    (p.subst σ).root = (σ.var p.root).root
  | .var _, _ => rfl
  | .sel p _, σ => Path.root_subst p σ

/-! ## Charges -/

mutual
def evCh (φ : Nat → Nat) : PEv s → Nat
  | .var _ => 0
  | .sel P _ => evCh φ P
  | .fldI _ _ Q => evCh φ Q
  | .sngl P Q => evCh φ P + evCh φ Q
  | .selS P _ Q => evCh φ P + evCh φ Q
  | .fold _ P => evCh φ P
  | .unfold P => evCh φ P
  | .both P Q => evCh φ P + evCh φ Q
  | .cast P c => evCh φ P + coCh φ c
  | .sld p _ _ _ => φ (lvl p.root)
def coCh (φ : Nat → Nat) : Co s → Nat
  | .id => 0
  | .top => 0
  | .bot => 0
  | .seq c d => coCh φ c + coCh φ d
  | .p1 => 0
  | .p2 => 0
  | .pair c d => coCh φ c + coCh φ d
  | .fld _ c => coCh φ c
  | .typ _ c d => coCh φ c + coCh φ d
  | .all c d => coCh φ c + coCh φ d
  | .dn R _ => evCh φ R
  | .up R _ => evCh φ R + φ (lvl R.path.root)
  | .rp P _ _ => evCh φ P
  | .rq P _ _ => evCh φ P
  | .mu c => coCh φ c
  | .dnS _ _ _ => 0
end

def View.ch (φ : Nat → Nat) : View s → Nat
  | .bare _ => 0
  | .wrap k w => coCh φ k.co + View.ch φ w
  | .both w₁ w₂ => View.ch φ w₁ + View.ch φ w₂
  | .fldI _ _ w => View.ch φ w
  | .inj _ _ w => View.ch φ w

theorem View.ch_repath (φ : Nat → Nat) : ∀ (w : View s) (p : Path s),
    (w.repath p).ch φ = w.ch φ
  | .bare _, _ => rfl
  | .wrap _ w, p => by simp only [View.repath, View.ch, View.ch_repath φ w p]
  | .both w₁ w₂, p => by
      simp only [View.repath, View.ch, View.ch_repath φ w₁ p, View.ch_repath φ w₂ p]
  | .fldI _ _ w, p => by simp only [View.repath, View.ch, View.ch_repath φ w _]
  | .inj _ _ w, p => by simp only [View.repath, View.ch, View.ch_repath φ w p]

def St.ch (φ : Nat → Nat) : St s → Nat
  | .ret w => w.ch φ
  | .sel e _ => St.ch φ e
  | .fldI _ _ e => St.ch φ e
  | .sngl e f => St.ch φ e + St.ch φ f
  | .selS e _ f => St.ch φ e + St.ch φ f
  | .fold e => St.ch φ e
  | .unfold e => St.ch φ e
  | .both e f => St.ch φ e + St.ch φ f
  | .app e c => St.ch φ e + coCh φ c
  | .dn e _ f => St.ch φ e + St.ch φ f
  | .up e _ f => St.ch φ e + St.ch φ f + φ (lvl f.path.root)
  | .rp e f => St.ch φ e + St.ch φ f
  | .rq e f => St.ch φ e + St.ch φ f
  | .sld p _ => φ (lvl p.root)

theorem compile_ch (φ : Nat → Nat) : ∀ (P : PEv s), (compile P).ch φ = evCh φ P
  | .var _ => rfl
  | .sel P _ => by simp only [compile, St.ch, evCh, compile_ch φ P]
  | .fldI _ _ Q => by simp only [compile, St.ch, evCh, compile_ch φ Q]
  | .sngl P Q => by simp only [compile, St.ch, evCh, compile_ch φ P, compile_ch φ Q]
  | .selS P _ Q => by simp only [compile, St.ch, evCh, compile_ch φ P, compile_ch φ Q]
  | .fold _ P => by simp only [compile, St.ch, evCh, compile_ch φ P]
  | .unfold P => by simp only [compile, St.ch, evCh, compile_ch φ P]
  | .both P Q => by simp only [compile, St.ch, evCh, compile_ch φ P, compile_ch φ Q]
  | .cast P _ => by simp only [compile, St.ch, evCh, compile_ch φ P]
  | .sld _ _ _ _ => rfl

/-! ## Every step keeps the subject -/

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
  | _ => rfl

/-! ## Locality -/

/-- An alias step from a location leads to a path whose root is not newer. -/
def Local (Γ : Ctx s) : Prop :=
  ∀ (l : Path s) (T : Ty (s,x)) (a : Label) (q : Path s),
    Loc Γ l (.mu T) → Comp (.trm a (.sngl q)) (T.substPath l) → lvl q.root ≤ lvl l.root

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

/-! ## Potentials -/

/-- `φ` is monotone in the level and pays, at every sealed member, for the two coercions of the
seal: their accepted size and their charge. -/
structure Potential (Ξ : SealTab s) (φ : Nat → Nat) : Prop where
  mono : ∀ {a b : Nat}, a ≤ b → φ a ≤ φ b
  pays : ∀ (l : Path s) (A : Label) (m : MemSeal s), Ξ l A = some m →
      coSize m.c + coSize m.d + coCh φ m.c + coCh φ m.d + 2 ≤ φ (lvl l.root)

/-! ## Charges under instantiation -/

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
  | _, _, .p1, _, _, _, _, _ => Nat.le_refl _
  | _, _, .p2, _, _, _, _, _ => Nat.le_refl _
  | _, _, .pair c d, θ, z, hv, hl, h =>
      Nat.add_le_add (coCh_esubst_le hφ c θ z hv hl h.1) (coCh_esubst_le hφ d θ z hv hl h.2)
  | _, _, .fld _ c, θ, z, hv, hl, h => coCh_esubst_le hφ c θ z hv hl h
  | _, _, .typ _ c d, θ, z, hv, hl, h =>
      Nat.add_le_add (coCh_esubst_le hφ c θ z hv hl h.1) (coCh_esubst_le hφ d θ z hv hl h.2)
  | _, _, .all c d, θ, z, hv, hl, h =>
      Nat.add_le_add (coCh_esubst_le hφ c θ z hv hl h.1)
        (coCh_esubst_le hφ d θ.lift (.there z) hv.lift hl.lift h.2)
  | _, _, .dn R _, θ, z, hv, hl, h => evCh_esubst_le hφ R θ z hv hl h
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
    (hc : CoPDotAnn.NoSelf c) (l : Path s) : coCh φ (c.inst l) ≤ coCh φ c := by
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
        rw [CoPDotAnn.ofPath_path]
        exact Nat.le_of_lt (lvl_lt l.root)
    | there y => exact Nat.le_refl _

/-! ## The measure -/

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

end CoPDotEval

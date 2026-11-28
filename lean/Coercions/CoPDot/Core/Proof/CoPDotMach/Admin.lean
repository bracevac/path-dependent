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
import Coercions.CoPDot.Core.Proof.CoPDotEval.Measure
import Coercions.CoPDot.Core.Proof.CoPDotEval.Local
import Coercions.CoPDot.Core.Proof.CoPDotEval.Normal
import Coercions.CoPDot.Core.Proof.CoPDotStore.Corollaries
import Coercions.CoPDot.Core.Proof.CoPDotStore.CtxRename
import Coercions.CoPDot.Core.Proof.SealPaths.Rank
import Coercions.CoPDot.Core.Proof.SealPaths.Alloc
import Coercions.CoPDot.Core.Proof.CoPDotStore.Store
import Coercions.CoPDot.Core.Proof.SealStore.Tables
import Coercions.CoPDot.Core.Proof.LocSeals.Finite
import Coercions.CoPDot.Core.Proof.LocSeals.Opening
import Coercions.CoPDot.Core.Proof.NestedStore.Meta
import Coercions.CoPDot.Core.Proof.NestedStore.Collect
import Coercions.CoPDot.Core.Proof.NestedStore.Subst
import Coercions.CoPDot.Core.Proof.SealStore.Static
import Coercions.CoPDot.Core.Proof.CoPDotStore.Open
import Coercions.CoPDot.Core.Proof.CoPDotStore.SourceLookup
import Coercions.CoPDot.Core.Proof.NestedStore.Store
import Coercions.CoPDot.Core.Proof.CoPDotMach.Raw
import Coercions.CoPDot.Core.Proof.CoPDotMach.Runtime
import Coercions.CoPDot.Core.Proof.CoPDotMach.Machine
import Coercions.CoPDot.Core.Proof.CoPDotMach.Erase
import Coercions.CoPDot.Core.Proof.CoPDotMach.Tools

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotMach/Admin.lean` of the frozen GDOT-80 package (sha256 `fa282e9d8754f63210956519d374b78937d60f7f506d6e6eebb9a48e6560b7e1`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotMach.Admin` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe5/CoPDotMach/Admin.lean` (sha256 `9a18a46ca75e6911fb46216d4dbe90628f05787c0cc52d590a85283d311a27c1`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotMachW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Lookups)

open CoPDotAnnW

open CoPDotEvalW

open SealStoreW

open NestedStoreW


/-- The casts and lets at the head of a term.  A sealed literal is a value. -/
def adm : ATm s → Nat
  | .cast t _ => adm t + 1
  | .lett t _ => adm t + 1
  | .path _ _ => 0
  | .val _ _ => 0
  | .app _ _ _ _ => 0
  | .valS _ _ _ _ => 0


/-- The coercion frames of a continuation. -/
def casts : List (Frame s) → Nat
  | [] => 0
  | .co _ :: K => casts K + 1
  | .lett _ :: K => casts K


def Cfg.phase (c : Cfg s) : Nat :=
  match c.r with
  | .tm _ => 2
  | .app _ _ _ _ => 1
  | .appR _ _ _ _ => 0


/-- The weight, for a potential `φ`: the head of an application is weighed with its charge. -/
def Cfg.weight (φ : Nat → Nat) (c : Cfg s) : Nat :=
  match c.r with
  | .tm t => 2 * adm t + casts c.K
  | .app _ e _ _ => 2 * (e.m + e.ch φ) + casts c.K
  | .appR _ e _ _ => 2 * (e.m + e.ch φ) + casts c.K


/-- An administrative step keeps the store. -/
theorem AStep.store {s : Sig} {c c' : Cfg s} (h : AStep c c') : c'.σ = c.σ := by
  cases h <;> rfl


/-- **Peeling pays for its frame.**  Removing an `all` wrapper from the head and adding one frame
lowers the weight, for every potential, payload and pair of coercions. -/
theorem peel_weight_lt {s : Sig} (φ : Nat → Nat) (w : View s) (c : Co s) (d : Co (s,x))
    (k : Nat) :
    2 * ((St.ret w).m + (St.ret w).ch φ) + (k + 1) <
      2 * ((St.ret (.wrap (.all c d) w)).m + (St.ret (.wrap (.all c d) w)).ch φ) + k := by
  simp only [St.m, St.ch, View.weight, View.ch, Wrap.weight, Wrap.co, coCh]
  omega


/-- **Every administrative step lowers the phase, or keeps it and lowers the weight**, over a
typed store and a potential of its table. -/
theorem AStep.measure {s : Sig} {c c' : Cfg s} {Γ : Ctx s} {φ : Nat → Nat}
    (hσ : NStoreTy c.σ Γ) (hφ : Potential c.σ.seals φ) (h : AStep c c') :
    c'.phase < c.phase ∨ (c'.phase = c.phase ∧ c'.weight φ < c.weight φ) := by
  cases h with
  | lett _ => exact .inr ⟨rfl, by simp only [Cfg.weight, adm, casts]; omega⟩
  | cast => exact .inr ⟨rfl, by simp only [Cfg.weight, adm, casts]; omega⟩
  | coPath => exact .inr ⟨rfl, by simp only [Cfg.weight, adm, casts]; omega⟩
  | coVal => exact .inr ⟨rfl, by simp only [Cfg.weight, adm, casts]; omega⟩
  | coValS => exact .inr ⟨rfl, by simp only [Cfg.weight, adm, casts]; omega⟩
  | focus => exact .inl (by simp only [Cfg.phase]; omega)
  | ev hs =>
      -- a runtime evidence step of the store is a step of the evidence layer at its context
      have := Step.measure_lt (local_all Γ) hφ ((SStep.iff_step hσ).1 hs)
      exact .inr ⟨rfl, by simp only [Cfg.weight]; omega⟩
  | evR hs =>
      have := Step.measure_lt (local_all Γ) hφ ((SStep.iff_step hσ).1 hs)
      exact .inr ⟨rfl, by simp only [Cfg.weight]; omega⟩
  | @peel σ K p q c d w Q =>
      exact .inr ⟨rfl, by
        have := peel_weight_lt φ w c d (casts K)
        simp only [Cfg.weight, casts]
        omega⟩
  | @peelR σ K p q c d w Q =>
      exact .inr ⟨rfl, by
        have := peel_weight_lt φ w c d (casts K)
        simp only [Cfg.weight, casts]
        omega⟩
  | opn _ _ => exact .inl (by simp only [Cfg.phase]; omega)


/-- The same along a fixed store, with the store of the successor. -/
theorem AStep.measure' {s : Sig} {σ₀ : NStore s} {Γ : Ctx s} {φ : Nat → Nat}
    (hσ : NStoreTy σ₀ Γ) (hφ : Potential σ₀.seals φ) {c c' : Cfg s} (e : c.σ = σ₀)
    (h : AStep c c') :
    c'.σ = σ₀ ∧ (c'.phase < c.phase ∨ (c'.phase = c.phase ∧ c'.weight φ < c.weight φ)) := by
  subst e
  exact ⟨h.store, h.measure hσ hφ⟩


theorem admin_acc_aux {s : Sig} {σ₀ : NStore s} {Γ : Ctx s} {φ : Nat → Nat}
    (hσ : NStoreTy σ₀ Γ) (hφ : Potential σ₀.seals φ) (n : Nat) :
    ∀ (m : Nat) (c : Cfg s), c.σ = σ₀ → c.phase ≤ n → c.weight φ ≤ m →
      Acc (fun c' c => AStep c c') c := by
  induction n with
  | zero =>
      intro m
      induction m with
      | zero =>
          intro c e hp hw
          constructor
          intro c' hs
          rcases hs.measure' hσ hφ e with ⟨_, h | ⟨_, h⟩⟩
          · exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le h hp)).elim
          · exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le h hw)).elim
      | succ m ihm =>
          intro c e hp hw
          constructor
          intro c' hs
          rcases hs.measure' hσ hφ e with ⟨e', h | ⟨h₁, h₂⟩⟩
          · exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le h hp)).elim
          · exact ihm c' e' (by rw [h₁]; exact hp)
              (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h₂ hw))
  | succ n ihn =>
      intro m
      induction m with
      | zero =>
          intro c e hp hw
          constructor
          intro c' hs
          rcases hs.measure' hσ hφ e with ⟨e', h | ⟨_, h⟩⟩
          · exact ihn (c'.weight φ) c' e' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h hp))
              (Nat.le_refl _)
          · exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le h hw)).elim
      | succ m ihm =>
          intro c e hp hw
          constructor
          intro c' hs
          rcases hs.measure' hσ hφ e with ⟨e', h | ⟨h₁, h₂⟩⟩
          · exact ihn (c'.weight φ) c' e' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h hp))
              (Nat.le_refl _)
          · exact ihm c' e' (by rw [h₁]; exact hp)
              (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h₂ hw))


/-- **A configuration whose store is admissibly typed is accessible** for the converse of
`AStep`.  The potential is derived from the store typing. -/
theorem admin_acc {s : Sig} {c : Cfg s} {Γ : Ctx s} (hσ : NStoreTy c.σ Γ) :
    Acc (fun c' c => AStep c c') c := by
  obtain ⟨φ, hφ⟩ := hσ.sealedR.pot
  exact admin_acc_aux hσ hφ c.phase (c.weight φ) c rfl (Nat.le_refl _) (Nat.le_refl _)


/-- A configuration that satisfies the invariant is accessible. -/
theorem Ok.admin_acc {s : Sig} {c : Cfg s} {A : Ty s} (h : Ok c A) :
    Acc (fun c' c => AStep c c') c := by
  cases h with
  | intro hσ _ _ _ _ => exact CoPDotMachW.admin_acc hσ


/-- **Administrative termination with typed progress**: after finitely many administrative steps
the configuration is final or takes a real step. -/
theorem admin_progress {s : Sig} {c : Cfg s} {A : Ty s} (h : Ok c A) :
    ∃ c' : Cfg s, ASteps c c' ∧ Ok c' A ∧
      (Final c' ∨ ∃ (s' : Sig) (c'' : Cfg s') (ρ : Rename s s'), RStep c' c'' ρ) := by
  have hacc := h.admin_acc
  induction hacc with
  | intro c _ ih =>
      rcases h.progress with hf | ⟨s', c', ρ, hstep⟩
      · exact ⟨c, .refl, h, .inl hf⟩
      · cases hstep with
        | adm ha =>
            obtain ⟨c₁, hs, hok, hres⟩ := ih _ ha (ha.preservation h)
            exact ⟨c₁, .step ha hs, hok, hres⟩
        | real hr => exact ⟨c, .refl, h, .inr ⟨_, _, _, hr⟩⟩


end CoPDotMachW

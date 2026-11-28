import CoPDotEval.Canon

/-!
# The ordinary evidence evaluator: states, steps, state typing, measure

The evaluator of `design.md` 4.2, without raw field-closure views.

* `St`: evaluation states, one former per former of path evidence, `app e c` for a pending
  coercion, and the four internal states `dn`, `up`, `rp`, `rq` in which the evidence of a bounds
  or replacement coercion is being evaluated.
* `compile P`: the state of path evidence `P`; `St.path`: the subject of a state.
* `Step`: one step.  (This sentence of the accepted header predates seals: since GDOT-4 two rules
  read the seal table and two ask where a path leads; see `StepK` below.  Since GDOT-13 the
  anchor of a seal in the rules `up_force`, `up_skip`, `app_dnS` and `sld`, and in the typing
  rule `EvTy.sld`, is a path, the literal location of the sealed object.)
* `EvTy Γ e T`: state typing.  Each rule ends at any type convertible to its natural one, so that
  inversion is by `cases`; `EvTy.conv` is closure under conversion.
* `evSize`, `coSize`, `View.weight`, `St.m`: the measure of `design.md` 4.4.

Results: `compile_path`, `compile_typed` (typed path evidence compiles to a typed state, proved by
recursion on the typing), `EvTy.conv`, and `Step.measure_lt` (every step lowers the measure, with
no hypothesis).
-/

namespace CoPDotEval

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv Head)
open CoPDotAnn (PEv Co PTy CTy)

/-- Evaluation states. -/
inductive St : Sig → Type where
  | ret : View s → St s
  | sel : St s → Label → St s
  | fldI : Path s → Label → St s → St s
  | sngl : St s → St s → St s
  | selS : St s → Label → St s → St s
  | fold : St s → St s
  | unfold : St s → St s
  | both : St s → St s → St s
  | app : St s → Co s → St s
  | dn : St s → Label → St s → St s
  | up : St s → Label → St s → St s
  | rp : St s → St s → St s
  | rq : St s → St s → St s
  /-- A sealed claim before it is fetched (GDOT-4). -/
  | sld : Path s → Label → St s

/-- The subject of a state. -/
def St.path : St s → Path s
  | .ret w => w.path
  | .sel e a => .sel e.path a
  | .fldI p _ _ => p
  | .sngl e _ => e.path
  | .selS e a _ => .sel e.path a
  | .fold e => e.path
  | .unfold e => e.path
  | .both e _ => e.path
  | .app e _ => e.path
  | .dn e _ _ => e.path
  | .up e _ _ => e.path
  | .rp e _ => e.path
  | .rq e _ => e.path
  | .sld p _ => p

/-- The state of path evidence. -/
def compile : PEv s → St s
  | .var y => .ret (.bare (.var y))
  | .sel P a => .sel (compile P) a
  | .fldI p a Q => .fldI p a (compile Q)
  | .sngl P Q => .sngl (compile P) (compile Q)
  | .selS P a Q => .selS (compile P) a (compile Q)
  | .fold _ P => .fold (compile P)
  | .unfold P => .unfold (compile P)
  | .both P Q => .both (compile P) (compile Q)
  | .cast P c => .app (compile P) c
  | .sld p A _ _ => .sld p A

theorem compile_path : ∀ (P : PEv s), (compile P).path = P.path
  | .var _ => rfl
  | .sel P _ => by simp only [compile, St.path, PEv.path, compile_path P]
  | .fldI _ _ _ => rfl
  | .sngl P _ => by simp only [compile, St.path, PEv.path, compile_path P]
  | .selS P _ _ => by simp only [compile, St.path, PEv.path, compile_path P]
  | .fold _ P => by simp only [compile, St.path, PEv.path, compile_path P]
  | .unfold P => by simp only [compile, St.path, PEv.path, compile_path P]
  | .both P _ => by simp only [compile, St.path, PEv.path, compile_path P]
  | .cast P _ => by simp only [compile, St.path, PEv.path, compile_path P]
  | .sld _ _ _ _ => rfl

/-! ## The measure -/

mutual
def evSize : PEv s → Nat
  | .var _ => 0
  | .sel P _ => evSize P + 1
  | .fldI _ _ Q => evSize Q + 2
  | .sngl P Q => evSize P + evSize Q + 1
  | .selS P _ Q => evSize P + evSize Q + 1
  | .fold _ P => evSize P + 1
  | .unfold P => evSize P + 1
  | .both P Q => evSize P + evSize Q + 2
  | .cast P c => evSize P + coSize c
  | .sld _ _ _ _ => 1
def coSize : Co s → Nat
  | .id => 1
  | .top => 1
  | .bot => 1
  | .seq c d => coSize c + coSize d + 1
  | .p1 => 1
  | .p2 => 1
  | .pair c d => coSize c + coSize d + 2
  | .fld _ c => coSize c + 2
  | .typ _ c d => coSize c + coSize d + 2
  | .all c d => coSize c + coSize d + 2
  | .dn R _ => evSize R + 2
  | .up R _ => evSize R + 2
  | .rp P _ _ => evSize P + 2
  | .rq P _ _ => evSize P + 2
  | .mu c => coSize c + 3
  | .dnS _ _ _ => 2
end

/-! ## Sizes under renaming, substitution and path instantiation

Extended copy (probe 9).  These are probe 8's size lemmas, with the case of `mu`.  They carry no
typing hypothesis.  The step for `mu` instantiates its body at a path; under `NoSelf` that keeps
the size, which is what the measure needs. -/

mutual
theorem evSize_rename : ∀ {s₁ s₂ : Sig} (P : PEv s₁) (ρ : Rename s₁ s₂),
    evSize (P.rename ρ) = evSize P
  | _, _, .var _, _ => rfl
  | _, _, .sel P _, ρ => by simp only [PEv.rename, evSize, evSize_rename P ρ]
  | _, _, .fldI _ _ Q, ρ => by simp only [PEv.rename, evSize, evSize_rename Q ρ]
  | _, _, .sngl P Q, ρ => by simp only [PEv.rename, evSize, evSize_rename P ρ, evSize_rename Q ρ]
  | _, _, .selS P _ Q, ρ => by
      simp only [PEv.rename, evSize, evSize_rename P ρ, evSize_rename Q ρ]
  | _, _, .fold _ P, ρ => by simp only [PEv.rename, evSize, evSize_rename P ρ]
  | _, _, .unfold P, ρ => by simp only [PEv.rename, evSize, evSize_rename P ρ]
  | _, _, .both P Q, ρ => by simp only [PEv.rename, evSize, evSize_rename P ρ, evSize_rename Q ρ]
  | _, _, .cast P c, ρ => by simp only [PEv.rename, evSize, evSize_rename P ρ, coSize_rename c ρ]
  | _, _, .sld _ _ _ _, _ => rfl
theorem coSize_rename : ∀ {s₁ s₂ : Sig} (c : Co s₁) (ρ : Rename s₁ s₂),
    coSize (c.rename ρ) = coSize c
  | _, _, .id, _ => rfl
  | _, _, .top, _ => rfl
  | _, _, .bot, _ => rfl
  | _, _, .seq c d, ρ => by simp only [Co.rename, coSize, coSize_rename c ρ, coSize_rename d ρ]
  | _, _, .p1, _ => rfl
  | _, _, .p2, _ => rfl
  | _, _, .pair c d, ρ => by simp only [Co.rename, coSize, coSize_rename c ρ, coSize_rename d ρ]
  | _, _, .fld _ c, ρ => by simp only [Co.rename, coSize, coSize_rename c ρ]
  | _, _, .typ _ c d, ρ => by simp only [Co.rename, coSize, coSize_rename c ρ, coSize_rename d ρ]
  | _, _, .all c d, ρ => by
      simp only [Co.rename, coSize, coSize_rename c ρ, coSize_rename d ρ.lift]
  | _, _, .dn R _, ρ => by simp only [Co.rename, coSize, evSize_rename R ρ]
  | _, _, .up R _, ρ => by simp only [Co.rename, coSize, evSize_rename R ρ]
  | _, _, .rp P _ _, ρ => by simp only [Co.rename, coSize, evSize_rename P ρ]
  | _, _, .rq P _ _, ρ => by simp only [Co.rename, coSize, evSize_rename P ρ]
  | _, _, .mu c, ρ => by simp only [Co.rename, coSize, coSize_rename c ρ.lift]
  | _, _, .dnS _ _ _, _ => rfl
end

theorem lift_small {s₁ s₂ : Sig} {θ : CoPDotAnn.ESub s₁ s₂} {z : BVar s₁ .var}
    (h : ∀ y, y ≠ z → evSize (θ.var y) = 0) :
    ∀ y : BVar (s₁,x) .var, y ≠ .there z → evSize (θ.lift.var y) = 0 := by
  intro y hy
  cases y with
  | here => rfl
  | there y =>
      show evSize ((θ.var y).rename Rename.succ) = 0
      rw [evSize_rename]
      exact h y (fun e₀ => hy (by rw [e₀]))

mutual
/-- A substitution that sends every variable but `z` to evidence of size `0` preserves the size
of evidence that avoids `z`. -/
theorem evSize_esubst : ∀ {s₁ s₂ : Sig} (P : PEv s₁) (θ : CoPDotAnn.ESub s₁ s₂)
    (z : BVar s₁ .var), (∀ y, y ≠ z → evSize (θ.var y) = 0) → P.Avoids z →
    evSize (P.esubst θ) = evSize P
  | _, _, .var y, _, _, hθ, h => hθ y h
  | _, _, .sel P _, θ, z, hθ, h => by simp only [PEv.esubst, evSize, evSize_esubst P θ z hθ h]
  | _, _, .fldI _ _ Q, θ, z, hθ, h => by simp only [PEv.esubst, evSize, evSize_esubst Q θ z hθ h]
  | _, _, .sngl P Q, θ, z, hθ, h => by
      simp only [PEv.esubst, evSize, evSize_esubst P θ z hθ h.1, evSize_esubst Q θ z hθ h.2]
  | _, _, .selS P _ Q, θ, z, hθ, h => by
      simp only [PEv.esubst, evSize, evSize_esubst P θ z hθ h.1, evSize_esubst Q θ z hθ h.2]
  | _, _, .fold _ P, θ, z, hθ, h => by simp only [PEv.esubst, evSize, evSize_esubst P θ z hθ h]
  | _, _, .unfold P, θ, z, hθ, h => by simp only [PEv.esubst, evSize, evSize_esubst P θ z hθ h]
  | _, _, .both P Q, θ, z, hθ, h => by
      simp only [PEv.esubst, evSize, evSize_esubst P θ z hθ h.1, evSize_esubst Q θ z hθ h.2]
  | _, _, .cast P c, θ, z, hθ, h => by
      simp only [PEv.esubst, evSize, evSize_esubst P θ z hθ h.1, coSize_esubst c θ z hθ h.2]
  | _, _, .sld _ _ _ _, _, _, _, _ => rfl
theorem coSize_esubst : ∀ {s₁ s₂ : Sig} (c : Co s₁) (θ : CoPDotAnn.ESub s₁ s₂)
    (z : BVar s₁ .var), (∀ y, y ≠ z → evSize (θ.var y) = 0) → c.Avoids z →
    coSize (c.esubst θ) = coSize c
  | _, _, .id, _, _, _, _ => rfl
  | _, _, .top, _, _, _, _ => rfl
  | _, _, .bot, _, _, _, _ => rfl
  | _, _, .seq c d, θ, z, hθ, h => by
      simp only [Co.esubst, coSize, coSize_esubst c θ z hθ h.1, coSize_esubst d θ z hθ h.2]
  | _, _, .p1, _, _, _, _ => rfl
  | _, _, .p2, _, _, _, _ => rfl
  | _, _, .pair c d, θ, z, hθ, h => by
      simp only [Co.esubst, coSize, coSize_esubst c θ z hθ h.1, coSize_esubst d θ z hθ h.2]
  | _, _, .fld _ c, θ, z, hθ, h => by simp only [Co.esubst, coSize, coSize_esubst c θ z hθ h]
  | _, _, .typ _ c d, θ, z, hθ, h => by
      simp only [Co.esubst, coSize, coSize_esubst c θ z hθ h.1, coSize_esubst d θ z hθ h.2]
  | _, _, .all c d, θ, z, hθ, h => by
      simp only [Co.esubst, coSize, coSize_esubst c θ z hθ h.1,
        coSize_esubst d θ.lift (.there z) (lift_small hθ) h.2]
  | _, _, .dn R _, θ, z, hθ, h => by simp only [Co.esubst, coSize, evSize_esubst R θ z hθ h]
  | _, _, .up R _, θ, z, hθ, h => by simp only [Co.esubst, coSize, evSize_esubst R θ z hθ h]
  | _, _, .rp P _ _, θ, z, hθ, h => by simp only [Co.esubst, coSize, evSize_esubst P θ z hθ h.1]
  | _, _, .rq P _ _, θ, z, hθ, h => by simp only [Co.esubst, coSize, evSize_esubst P θ z hθ h.1]
  | _, _, .mu c, θ, z, hθ, h => by
      simp only [Co.esubst, coSize, coSize_esubst c θ.lift (.there z) (lift_small hθ) h]
  | _, _, .dnS _ _ _, _, _, _, _ => rfl
end

/-- Under `NoSelf`, path instantiation preserves the size of a coercion. -/
theorem coSize_inst {s : Sig} {c : Co (s,x)} (hc : CoPDotAnn.NoSelf c) (l : Path s) :
    coSize (c.inst l) = coSize c :=
  coSize_esubst c _ .here
    (fun y hy => by
      cases y with
      | here => exact absurd rfl hy
      | there y => rfl)
    hc

/-- Under the restriction, path instantiation preserves the size of path evidence. -/
theorem evSize_inst {s : Sig} {P : PEv (s,x)} (hP : P.Avoids .here) (l : Path s) :
    evSize (P.inst l) = evSize P :=
  evSize_esubst P _ .here
    (fun y hy => by
      cases y with
      | here => exact absurd rfl hy
      | there y => rfl)
    hP

/-- The weight of a wrapper: the size of its coercion, less one. -/
def Wrap.weight : Wrap s → Nat
  | .pair c d => coSize c + coSize d + 1
  | .fld _ c => coSize c + 1
  | .typ _ c d => coSize c + coSize d + 1
  | .all c d => coSize c + coSize d + 1

def View.weight : View s → Nat
  | .bare _ => 0
  | .wrap k w => k.weight + w.weight
  | .both w₁ w₂ => w₁.weight + w₂.weight + 1
  | .fldI _ _ w => w.weight + 1
  | .inj _ _ w => w.weight + 1

theorem View.weight_repath : ∀ (w : View s) (p : Path s), (w.repath p).weight = w.weight
  | .bare _, _ => rfl
  | .wrap _ w, p => by simp only [View.repath, View.weight, View.weight_repath w p]
  | .both w₁ w₂, p => by
      simp only [View.repath, View.weight, View.weight_repath w₁ p, View.weight_repath w₂ p]
  | .fldI _ _ w, p => by simp only [View.repath, View.weight, View.weight_repath w _]
  | .inj _ _ w, p => by simp only [View.repath, View.weight, View.weight_repath w p]

/-- The measure of a state. -/
def St.m : St s → Nat
  | .ret w => w.weight
  | .sel e _ => e.m + 1
  | .fldI _ _ e => e.m + 2
  | .sngl e f => e.m + f.m + 1
  | .selS e _ f => e.m + f.m + 1
  | .fold e => e.m + 1
  | .unfold e => e.m + 1
  | .both e f => e.m + f.m + 2
  | .app e c => e.m + coSize c
  | .dn e _ f => e.m + f.m + 1
  | .up e _ f => e.m + f.m + 1
  | .rp e f => e.m + f.m + 1
  | .rq e f => e.m + f.m + 1
  | .sld _ _ => 1

theorem compile_m : ∀ (P : PEv s), (compile P).m = evSize P
  | .var _ => rfl
  | .sel P _ => by simp only [compile, St.m, evSize, compile_m P]
  | .fldI _ _ Q => by simp only [compile, St.m, evSize, compile_m Q]
  | .sngl P Q => by simp only [compile, St.m, evSize, compile_m P, compile_m Q]
  | .selS P _ Q => by simp only [compile, St.m, evSize, compile_m P, compile_m Q]
  | .fold _ P => by simp only [compile, St.m, evSize, compile_m P]
  | .unfold P => by simp only [compile, St.m, evSize, compile_m P]
  | .both P Q => by simp only [compile, St.m, evSize, compile_m P, compile_m Q]
  | .cast P _ => by simp only [compile, St.m, evSize, compile_m P]
  | .sld _ _ _ _ => rfl

/-! ## Steps -/

/-- **The lookup facts the evaluator reads** (GDOT-6): where a path leads, and which paths are
locations.  The step relation takes them as a parameter, so that the same rules can be read over
a typing context (`Lk.ofCtx`, below, used by every theorem of the evidence layer) and over a
concrete store (`Lk.ofStore`, `CoPDotMach/Runtime.lean`, used by the machine). -/
structure Lk (s : Sig) where
  steps : Path s → Path s → Prop
  loc : Path s → Prop

/-- The lookup facts of a context: the accepted lookup, and the accepted locations. -/
@[reducible] def Lk.ofCtx (Γ : Ctx s) : Lk s := ⟨LSteps Γ, fun l => ∃ D, Loc Γ l D⟩

/-- One step of the evaluator, over lookup facts and a seal table (GDOT-4; over `Lk` since GDOT-6).
`Step Γ Ξ`, below, is this relation at the lookup facts of the context `Γ`: the relation of the
accepted evidence layer, with the same rules.

The accepted evaluator read neither.  Two rules read the seal table: `sld` fetches a seal, and
`up_force` takes its lower coercion.  Two rules read the context: `up_force` and `up_skip` ask
where the path of the evidence leads.  Two accepted rules, `sel_fldI` and `app_p2_both`, get the
well-formedness of their view as a premise, so that every step keeps the subject (`Step.path`,
`Measure.lean`) with no typing hypothesis. -/
inductive StepK {s : Sig} (K : Lk s) (Ξ : SealTab s) : St s → St s → Prop where
  -- congruences
  | sel_c {e e' : St s} {a : Label} : StepK K Ξ e e' → StepK K Ξ (.sel e a) (.sel e' a)
  | fldI_c {e e' : St s} {p : Path s} {a : Label} : StepK K Ξ e e' → StepK K Ξ (.fldI p a e) (.fldI p a e')
  | sngl_l {e e' f : St s} : StepK K Ξ e e' → StepK K Ξ (.sngl e f) (.sngl e' f)
  | sngl_r {e f f' : St s} : StepK K Ξ f f' → StepK K Ξ (.sngl e f) (.sngl e f')
  | selS_l {e e' f : St s} {a : Label} : StepK K Ξ e e' → StepK K Ξ (.selS e a f) (.selS e' a f)
  | selS_r {e f f' : St s} {a : Label} : StepK K Ξ f f' → StepK K Ξ (.selS e a f) (.selS e a f')
  | fold_c {e e' : St s} : StepK K Ξ e e' → StepK K Ξ (.fold e) (.fold e')
  | unfold_c {e e' : St s} : StepK K Ξ e e' → StepK K Ξ (.unfold e) (.unfold e')
  | both_l {e e' f : St s} : StepK K Ξ e e' → StepK K Ξ (.both e f) (.both e' f)
  | both_r {e f f' : St s} : StepK K Ξ f f' → StepK K Ξ (.both e f) (.both e f')
  | app_c {e e' : St s} {c : Co s} : StepK K Ξ e e' → StepK K Ξ (.app e c) (.app e' c)
  | dn_l {e e' f : St s} {A : Label} : StepK K Ξ e e' → StepK K Ξ (.dn e A f) (.dn e' A f)
  | dn_r {e f f' : St s} {A : Label} : StepK K Ξ f f' → StepK K Ξ (.dn e A f) (.dn e A f')
  | up_l {e e' f : St s} {A : Label} : StepK K Ξ e e' → StepK K Ξ (.up e A f) (.up e' A f)
  | up_r {e f f' : St s} {A : Label} : StepK K Ξ f f' → StepK K Ξ (.up e A f) (.up e A f')
  | rp_l {e e' f : St s} : StepK K Ξ e e' → StepK K Ξ (.rp e f) (.rp e' f)
  | rp_r {e f f' : St s} : StepK K Ξ f f' → StepK K Ξ (.rp e f) (.rp e f')
  | rq_l {e e' f : St s} : StepK K Ξ e e' → StepK K Ξ (.rq e f) (.rq e' f)
  | rq_r {e f f' : St s} : StepK K Ξ f f' → StepK K Ξ (.rq e f) (.rq e f')
  -- selection
  | sel_bare {p : Path s} {a : Label} : StepK K Ξ (.sel (.ret (.bare p)) a) (.ret (.bare (p.sel a)))
  | sel_fld {a : Label} {c : Co s} {w : View s} :
      StepK K Ξ (.sel (.ret (.wrap (.fld a c) w)) a) (.app (.sel (.ret w) a) c)
  | sel_fldI {p : Path s} {a : Label} {w : View s} : w.path = p.sel a →
      StepK K Ξ (.sel (.ret (.fldI p a w)) a) (.ret w)
  -- the other formers of path evidence
  | fldI_ret {p : Path s} {a : Label} {w : View s} :
      StepK K Ξ (.fldI p a (.ret w)) (.ret (.fldI p a w))
  | sngl_ret {p : Path s} {w : View s} :
      StepK K Ξ (.sngl (.ret (.bare p)) (.ret w)) (.ret (w.repath p))
  | selS_ret {p : Path s} {a : Label} {w : View s} :
      StepK K Ξ (.selS (.ret (.bare p)) a (.ret w)) (.ret (.bare (p.sel a)))
  | fold_ret {w : View s} : StepK K Ξ (.fold (.ret w)) (.ret w)
  | unfold_ret {w : View s} : StepK K Ξ (.unfold (.ret w)) (.ret w)
  | both_ret {w₁ w₂ : View s} : StepK K Ξ (.both (.ret w₁) (.ret w₂)) (.ret (.both w₁ w₂))
  -- coercions
  | app_id {w : View s} : StepK K Ξ (.app (.ret w) .id) (.ret w)
  | app_top {w : View s} : StepK K Ξ (.app (.ret w) .top) (.ret w)
  | app_seq {w : View s} {c d : Co s} :
      StepK K Ξ (.app (.ret w) (.seq c d)) (.app (.app (.ret w) c) d)
  | app_p1_pair {c d : Co s} {w : View s} :
      StepK K Ξ (.app (.ret (.wrap (.pair c d) w)) .p1) (.app (.ret w) c)
  | app_p2_pair {c d : Co s} {w : View s} :
      StepK K Ξ (.app (.ret (.wrap (.pair c d) w)) .p2) (.app (.ret w) d)
  | app_p1_both {w₁ w₂ : View s} : StepK K Ξ (.app (.ret (.both w₁ w₂)) .p1) (.ret w₁)
  | app_p2_both {w₁ w₂ : View s} : w₂.path = w₁.path →
      StepK K Ξ (.app (.ret (.both w₁ w₂)) .p2) (.ret w₂)
  | app_p1_bare {p : Path s} : StepK K Ξ (.app (.ret (.bare p)) .p1) (.ret (.bare p))
  | app_p2_bare {p : Path s} : StepK K Ξ (.app (.ret (.bare p)) .p2) (.ret (.bare p))
  | app_pair {w : View s} {c d : Co s} :
      StepK K Ξ (.app (.ret w) (.pair c d)) (.ret (.wrap (.pair c d) w))
  | app_fld {w : View s} {a : Label} {c : Co s} :
      StepK K Ξ (.app (.ret w) (.fld a c)) (.ret (.wrap (.fld a c) w))
  | app_typ {w : View s} {A : Label} {c d : Co s} :
      StepK K Ξ (.app (.ret w) (.typ A c d)) (.ret (.wrap (.typ A c d) w))
  | app_all {w : View s} {c : Co s} {d : Co (s,x)} :
      StepK K Ξ (.app (.ret w) (.all c d)) (.ret (.wrap (.all c d) w))
  -- bounds
  | app_dn {w : View s} {R : PEv s} {A : Label} :
      StepK K Ξ (.app (.ret w) (.dn R A)) (.dn (.ret w) A (compile R))
  | app_up {w : View s} {R : PEv s} {A : Label} :
      StepK K Ξ (.app (.ret w) (.up R A)) (.up (.ret w) A (compile R))
  | dn_typ {w w' : View s} {A : Label} {c d : Co s} :
      StepK K Ξ (.dn (.ret w) A (.ret (.wrap (.typ A c d) w'))) (.dn (.app (.ret w) c) A (.ret w'))
  | dn_bare {w : View s} {A : Label} {r : Path s} :
      StepK K Ξ (.dn (.ret w) A (.ret (.bare r))) (.ret w)
  | up_typ {w w' : View s} {A : Label} {c d : Co s} :
      StepK K Ξ (.up (.ret w) A (.ret (.wrap (.typ A c d) w'))) (.app (.up (.ret w) A (.ret w')) d)
  /-- The accepted rule, for a subject that is not a suspension at the label `A`. -/
  | up_bare {w : View s} {A : Label} {r : Path s} : (∀ l w₀, w ≠ .inj l A w₀) →
      StepK K Ξ (.up (.ret w) A (.ret (.bare r))) (.ret w)
  /-- **Force** (GDOT-4; anchor at a path since GDOT-13).  The subject is a suspension labelled
  `(l, A)` and the path of the evidence leads to the anchor `l`: the lower coercion of the seal
  **of that anchor** is applied to the payload, once.  The premise is about where the path leads,
  not about its syntax, its root or its label. -/
  | up_force {l : Path s} {A : Label} {w₀ : View s} {r : Path s} {m : MemSeal s} :
      K.steps r l → Ξ l A = some m →
      StepK K Ξ (.up (.ret (.inj l A w₀)) A (.ret (.bare r))) (.app (.ret w₀) m.c)
  /-- **Skip** (GDOT-4; GDOT-13).  The subject is a suspension labelled `(l, A)` and the path of
  the evidence leads to a location `l'` that is not the anchor `l`: another object, possibly
  under the same root, whose member happens to be defined through `l.A`.  No computation. -/
  | up_skip {l : Path s} {A : Label} {w₀ : View s} {r l' : Path s} :
      K.steps r l' → K.loc l' → l' ≠ l →
      StepK K Ξ (.up (.ret (.inj l A w₀)) A (.ret (.bare r))) (.ret (.inj l A w₀))
  -- replacement
  | app_rp {w : View s} {P Q : PEv s} {H : Ty (s,x)} :
      StepK K Ξ (.app (.ret w) (.rp P Q H)) (.rp (.ret w) (compile P))
  | app_rq {w : View s} {P Q : PEv s} {H : Ty (s,x)} :
      StepK K Ξ (.app (.ret w) (.rq P Q H)) (.rq (.ret w) (compile P))
  | rp_ret {w w' : View s} : StepK K Ξ (.rp (.ret w) (.ret w')) (.ret w)
  | rq_ret {w w' : View s} : StepK K Ξ (.rq (.ret w) (.ret w')) (.ret w)
  -- a coercion between recursive types (probe 9): the body, which does not read the self, is
  -- instantiated at the path of the view and run between an unfolding and a folding
  | app_mu {w : View s} {c : Co (s,x)} : CoPDotAnn.NoSelf c →
      StepK K Ξ (.app (.ret w) (.mu c)) (.fold (.app (.unfold (.ret w)) (c.inst w.path)))
  -- sealed members (GDOT-4)
  /-- The injection at a sealed anchor is suspended.  Nothing is fetched. -/
  | app_dnS {w : View s} {l : Path s} {A : Label} {L : Ty s} :
      StepK K Ξ (.app (.ret w) (.dnS l A L)) (.ret (.inj l A w))
  /-- A sealed claim is fetched: the seal, as a wrapper over the anchor. -/
  | sld {l : Path s} {A : Label} {m : MemSeal s} : Ξ l A = some m →
      StepK K Ξ (.sld l A) (.ret (.wrap (.typ A m.c m.d) (.bare l)))

/-- **The accepted step relation**, over a context: `StepK` at the lookup facts of the context. -/
abbrev Step {s : Sig} (Γ : Ctx s) (Ξ : SealTab s) : St s → St s → Prop := StepK (Lk.ofCtx Γ) Ξ

/-- Zero or more steps. -/
inductive Steps {s : Sig} (Γ : Ctx s) (Ξ : SealTab s) : St s → St s → Prop where
  | refl (e : St s) : Steps Γ Ξ e e
  | step {e e' e'' : St s} : Step Γ Ξ e e' → Steps Γ Ξ e' e'' → Steps Γ Ξ e e''

/-! ## State typing -/

/-- `Γ ⊨ e : T`. -/
inductive EvTy {s : Sig} (Γ : Ctx s) (Ξ : SealTab s) : St s → Ty s → Prop where
  | ret {w : View s} {T : Ty s} : VwTy Γ Ξ w T → EvTy Γ Ξ (.ret w) T
  | sel {e : St s} {a : Label} {T₀ T : Ty s} :
      EvTy Γ Ξ e (.rcd (.trm a T₀)) → Conv (Joinable Γ) T₀ T → EvTy Γ Ξ (.sel e a) T
  | fldI {p : Path s} {a : Label} {e : St s} {T₀ T : Ty s} :
      EvTy Γ Ξ e T₀ → e.path = p.sel a → Conv (Joinable Γ) (.rcd (.trm a T₀)) T →
      EvTy Γ Ξ (.fldI p a e) T
  | sngl {e f : St s} {q : Path s} {T₀ T : Ty s} :
      EvTy Γ Ξ e (.sngl q) → EvTy Γ Ξ f T₀ → f.path = q → Conv (Joinable Γ) T₀ T →
      EvTy Γ Ξ (.sngl e f) T
  | selS {e f : St s} {q : Path s} {a : Label} {T₀ T : Ty s} :
      EvTy Γ Ξ e (.sngl q) → EvTy Γ Ξ f T₀ → f.path = q.sel a →
      Conv (Joinable Γ) (.sngl (q.sel a)) T → EvTy Γ Ξ (.selS e a f) T
  | fold {e : St s} {T₀ : Ty (s,x)} {T : Ty s} :
      EvTy Γ Ξ e (T₀.substPath e.path) → Conv (Joinable Γ) (.mu T₀) T → EvTy Γ Ξ (.fold e) T
  | unfold {e : St s} {T₀ : Ty (s,x)} {T : Ty s} :
      EvTy Γ Ξ e (.mu T₀) → Conv (Joinable Γ) (T₀.substPath e.path) T → EvTy Γ Ξ (.unfold e) T
  | both {e f : St s} {T₁ T₂ T : Ty s} :
      EvTy Γ Ξ e T₁ → EvTy Γ Ξ f T₂ → f.path = e.path → Conv (Joinable Γ) (.and T₁ T₂) T →
      EvTy Γ Ξ (.both e f) T
  | app {e : St s} {c : Co s} {S T : Ty s} :
      EvTy Γ Ξ e S → CTy (Joinable Γ) Γ c S T → EvTy Γ Ξ (.app e c) T
  | dn {e f : St s} {A : Label} {S₀ T₀ T : Ty s} :
      EvTy Γ Ξ e S₀ → EvTy Γ Ξ f (.rcd (.typ A S₀ T₀)) → Conv (Joinable Γ) (.sel f.path A) T →
      EvTy Γ Ξ (.dn e A f) T
  | up {e f : St s} {A : Label} {S₀ T₀ T : Ty s} :
      EvTy Γ Ξ e (.sel f.path A) → EvTy Γ Ξ f (.rcd (.typ A S₀ T₀)) → Conv (Joinable Γ) T₀ T →
      EvTy Γ Ξ (.up e A f) T
  | rp {e f : St s} {q : Path s} {H : Ty (s,x)} {T : Ty s} :
      EvTy Γ Ξ e (H.substPath f.path) → EvTy Γ Ξ f (.sngl q) →
      Conv (Joinable Γ) (H.substPath q) T → EvTy Γ Ξ (.rp e f) T
  | rq {e f : St s} {q : Path s} {H : Ty (s,x)} {T : Ty s} :
      EvTy Γ Ξ e (H.substPath q) → EvTy Γ Ξ f (.sngl q) →
      Conv (Joinable Γ) (H.substPath f.path) T → EvTy Γ Ξ (.rq e f) T
  /-- A sealed claim at an anchor, at the bounds of its seal (GDOT-4; GDOT-13). -/
  | sld {l : Path s} {A : Label} {m : MemSeal s} {T : Ty s} :
      Ξ l A = some m → Conv (Joinable Γ) (.rcd (.typ A m.L m.U)) T → EvTy Γ Ξ (.sld l A) T

/-- State typing is closed under conversion. -/
theorem EvTy.conv {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} (hΓ : WF Γ) {e : St s} {T' T : Ty s}
    (h : EvTy Γ Ξ e T') (hc : Conv (Joinable Γ) T' T) : EvTy Γ Ξ e T := by
  have hJ := Joinable.admissible hΓ
  cases h with
  | ret hw => exact .ret (hw.conv hΓ (Conv.symm hJ hc))
  | sel he h₀ => exact .sel he (Conv.trans hJ h₀ hc)
  | fldI he hp h₀ => exact .fldI he hp (Conv.trans hJ h₀ hc)
  | sngl he hf hq h₀ => exact .sngl he hf hq (Conv.trans hJ h₀ hc)
  | selS he hf hq h₀ => exact .selS he hf hq (Conv.trans hJ h₀ hc)
  | fold he h₀ => exact .fold he (Conv.trans hJ h₀ hc)
  | unfold he h₀ => exact .unfold he (Conv.trans hJ h₀ hc)
  | both he hf hp h₀ => exact .both he hf hp (Conv.trans hJ h₀ hc)
  | app he h₀ => exact .app he (.conv h₀ (Conv.refl hJ _) hc)
  | dn he hf h₀ => exact .dn he hf (Conv.trans hJ h₀ hc)
  | up he hf h₀ => exact .up he hf (Conv.trans hJ h₀ hc)
  | rp he hf h₀ => exact .rp he hf (Conv.trans hJ h₀ hc)
  | rq he hf h₀ => exact .rq he hf (Conv.trans hJ h₀ hc)
  | sld hm h₀ => exact .sld hm (Conv.trans hJ h₀ hc)

/-- Typed and **backed** path evidence compiles to a typed state, at the same type.  By recursion
on the typing of the evidence; the relation is a variable of the recursion and is joinability
throughout.  The case of a sealed claim is where backing is used: it gives the seal whose bounds
the claim carries. -/
theorem compile_typed_aux {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} (hΓ : WF Γ) {J : PRel s}
    {P : PEv s} {T : Ty s} (h : PTy J Γ P T) (hJeq : J = Joinable Γ) (hb : P.Backed Ξ) :
    EvTy Γ Ξ (compile P) T := by
  have hJ := Joinable.admissible hΓ
  match h with
  | .var => exact .ret (.loc (.refl _) (.var _) (ResStar.rfl' hΓ _))
  | .sel hP => exact .sel (compile_typed_aux hΓ hP hJeq hb) (Conv.refl hJ _)
  | .fldI hQ hq =>
      exact .fldI (compile_typed_aux hΓ hQ hJeq hb) (by rw [compile_path]; exact hq)
        (Conv.refl hJ _)
  | .sngl hP hQ hq =>
      exact .sngl (compile_typed_aux hΓ hP hJeq hb.1) (compile_typed_aux hΓ hQ hJeq hb.2)
        (by rw [compile_path]; exact hq) (Conv.refl hJ _)
  | .selS hP hQ hq =>
      exact .selS (compile_typed_aux hΓ hP hJeq hb.1) (compile_typed_aux hΓ hQ hJeq hb.2)
        (by rw [compile_path]; exact hq) (Conv.refl hJ _)
  | .fold hP =>
      exact .fold (by rw [compile_path]; exact compile_typed_aux hΓ hP hJeq hb) (Conv.refl hJ _)
  | .unfold hP =>
      exact .unfold (compile_typed_aux hΓ hP hJeq hb) (by rw [compile_path]; exact Conv.refl hJ _)
  | .both hP hQ hq =>
      exact .both (compile_typed_aux hΓ hP hJeq hb.1) (compile_typed_aux hΓ hQ hJeq hb.2)
        (by rw [compile_path, compile_path]; exact hq) (Conv.refl hJ _)
  | .cast hP hc => exact .app (compile_typed_aux hΓ hP hJeq hb.1) (hJeq ▸ hc)
  | .conv hP hc => exact (compile_typed_aux hΓ hP hJeq hb).conv hΓ (hJeq ▸ hc)
  | .sld =>
      obtain ⟨m, hm, eL, eU⟩ := hb
      subst eL; subst eU
      exact .sld hm (Conv.refl hJ _)

theorem compile_typed {s : Sig} {Γ : Ctx s} {Ξ : SealTab s} (hΓ : WF Γ) {P : PEv s} {T : Ty s}
    (h : PTy (Joinable Γ) Γ P T) (hb : P.Backed Ξ) : EvTy Γ Ξ (compile P) T :=
  compile_typed_aux hΓ h rfl hb

end CoPDotEval

import Coercions.CoPDot.Separation.PinnedPDot.Mach.Admin
import Coercions.CoPDot.PDot.Reduction

/-!
# Erasure of configurations, and the one-step correspondence

* `Run.erase`: a term erases as in probe 2; an application state, in either phase, erases to the
  source application of its two source paths.
* `eraseK`, `plug`: the bodies of the `let` frames, erased, plugged back around the term.  A
  coercion frame erases to nothing.
* `Cfg.erase : Cfg s → PDot.Source.Conf`.

Results.

* `AStep.erase`: an administrative step keeps the erasure.  No hypothesis.
* `RStep.erase`: a real step from a configuration that satisfies the invariant erases to one step
  `PDot.Source.Red`, with the same store renaming.  The invariant is used for three facts: the
  path of the evidence of a path term, and of the argument of an application, is the source path
  written beside it; and the source looks a lambda field's location up to the erasure of the
  opened lambda (`LamAt.src`, which needs the typed store).  `RStep.erase_letVal` shows that
  allocation needs none of them.
* `plug_red`: reduction under the plugged frames, which is the source's `red_let_tgt` once per
  frame, with the frames' bodies renamed by the step's renaming.

These are forward statements about one step.  Lifting a source execution to the machine, and the
source-safety theorem, are not here.
-/

namespace PinnedPDot.Mach

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Store Lookups Conf Red)
open PinnedPDot.Ann
open PinnedPDot.Eval
open PinnedPDot.Store (AStore StoreTy LitAt LamAt)

/-! ## Erasure -/

def Run.erase : Run s → Tm s
  | .tm t => t.erase
  | .app p _ q _ => .app p q
  | .appR p _ q _ => .app p q

/-- The erased bodies of the `let` frames, innermost first. -/
def eraseK : List (Frame s) → List (Tm (s,x))
  | [] => []
  | .lett u :: K => u.erase :: eraseK K
  | .co _ :: K => eraseK K

/-- The term in its frames. -/
def plug : List (Tm (s,x)) → Tm s → Tm s
  | [], t => t
  | u :: L, t => plug L (.lett t u)

/-- The source configuration of a machine configuration. -/
def Cfg.erase (c : Cfg s) : Conf := ⟨s, c.σ.erase, plug (eraseK c.K) c.r.erase⟩

/-! ## Laws -/

theorem eraseK_weakenK : ∀ (K : List (Frame s)),
    eraseK (weakenK K) = (eraseK K).map (·.rename (Rename.succ (k := .var)).lift)
  | [] => rfl
  | .lett u :: K => by
      simp only [weakenK, List.map, Frame.rename, eraseK, ATm.erase_rename]
      exact congrArg _ (eraseK_weakenK K)
  | .co c :: K => by
      simp only [weakenK, List.map, Frame.rename, eraseK]
      exact eraseK_weakenK K

theorem map_rename_id : ∀ (L : List (Tm (s,x))),
    L.map (·.rename (Rename.id (s := s)).lift) = L
  | [] => rfl
  | u :: L => by
      show u.rename (Rename.id (s := s)).lift :: L.map (·.rename (Rename.id (s := s)).lift)
        = u :: L
      rw [map_rename_id L, Rename.lift_id, PDot.Source.Tm.rename_id]

/-- Reduction under frames: one `red_let_tgt` per frame. -/
theorem plug_red {s s' : Sig} {γ : Store s} {γ' : Store s'} {ρ : Rename s s'} :
    ∀ (L : List (Tm (s,x))) {t : Tm s} {t' : Tm s'}, Red ⟨s, γ, t⟩ ⟨s', γ', t'⟩ ρ →
      Red ⟨s, γ, plug L t⟩ ⟨s', γ', plug (L.map (·.rename ρ.lift)) t'⟩ ρ
  | [], _, _, h => h
  | u :: L, _, _, h => plug_red L (.red_let_tgt (t := u) h)

/-- A source step between two configurations, with the terms replaced by equal ones. -/
theorem red_tm {s s' : Sig} {γ : Store s} {γ' : Store s'} {ρ : Rename s s'} {t t₁ : Tm s}
    {t' t₁' : Tm s'} (h : Red ⟨s, γ, t⟩ ⟨s', γ', t'⟩ ρ) (e : t₁ = t) (e' : t₁' = t') :
    Red ⟨s, γ, t₁⟩ ⟨s', γ', t₁'⟩ ρ := by
  subst e
  subst e'
  exact h

/-- The erasure of an instantiated body. -/
theorem erase_one (t : ATm (s,x)) (Q : PEv s) :
    (t.esubst (ESub.one Q)).erase = t.erase.substPath Q.path := by
  rw [ATm.erase_esubst, ESub.one_paths]
  rfl

/-- The erasure of a narrowed body. -/
theorem erase_narrow (u : ATm (s,x)) (c : Co s) :
    (u.esubst (PinnedPDot.Store.ESub.narrow c)).erase = u.erase := by
  rw [ATm.erase_esubst, PinnedPDot.Store.ESub.narrow_paths, PDot.Source.Tm.subst_ofRename,
    PDot.Source.Tm.rename_id]

/-! ## Administrative steps -/

/-- An administrative step keeps the erasure. -/
theorem AStep.erase {s : Sig} {c c' : Cfg s} (h : AStep c c') : c'.erase = c.erase := by
  cases h <;> simp only [Cfg.erase, Run.erase, eraseK, plug, ATm.erase]

/-! ## Real steps -/

/-- Allocation erases to `red_let_val`.  No hypothesis. -/
theorem RStep.erase_letVal {s : Sig} {σ : AStore s} {K : List (Frame s)} {u : ATm (s,x)}
    {v : AVal s} {c : Co s} :
    Red (Cfg.erase ⟨σ, .lett u :: K, .tm (.val v c)⟩)
      (Cfg.erase ⟨σ.cons v, weakenK K, .tm (u.esubst (PinnedPDot.Store.ESub.narrow c))⟩)
      Rename.succ := by
  have h := plug_red (γ := σ.erase) (eraseK K)
    (Red.red_let_val (γ := σ.erase) (v := v.erase) (t := u.erase))
  refine red_tm h ?_ ?_
  · simp only [Run.erase, eraseK, plug, ATm.erase]
  · simp only [Run.erase, eraseK_weakenK, erase_narrow]

/-- A real step of a configuration that satisfies the invariant erases to one source step, with
the same renaming of the store. -/
theorem RStep.erase {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {ρ : Rename s s'} {A : Ty s}
    (h : Ok c A) (hs : RStep c c' ρ) : Red c.erase c'.erase ρ := by
  cases hs with
  | letVal => exact RStep.erase_letVal
  | @letPath σ K u p P =>
      cases h with
      | intro hσ hr hK =>
          cases hr with
          | tm ht =>
              cases ht with
              | path hP hp =>
                  have h := plug_red (γ := σ.erase) (eraseK K)
                    (Red.red_let_path (γ := σ.erase) (p := p) (t := u.erase))
                  rw [map_rename_id] at h
                  refine red_tm h ?_ ?_
                  · simp only [Run.erase, eraseK, plug, ATm.erase]
                  · simp only [Run.erase, erase_one, hp]
  | @app σ K p p' q l Q S t hlk hlam =>
      cases h with
      | intro hσ hr hK =>
          cases hr with
          | app he hp hQ hq =>
              have hl : Lookups σ.erase (.defp p) (.defv (.lam S t.erase)) :=
                hlk.trans (.single (hlam.src hσ))
              have h := plug_red (γ := σ.erase) (eraseK K) (Red.red_app (p := q) hl)
              rw [map_rename_id] at h
              refine red_tm h ?_ ?_
              · simp only [Run.erase]
              · simp only [Run.erase, erase_one, hq]
  | @appFld σ K p p' q l Q S t c hlk hlam =>
      cases h with
      | intro hσ hr hK =>
          cases hr with
          | appR he hp hQ hq =>
              have hl : Lookups σ.erase (.defp p) (.defv (.lam S t.erase)) :=
                hlk.trans (.single (hlam.src hσ))
              have h := plug_red (γ := σ.erase) (eraseK K) (Red.red_app (p := q) hl)
              rw [map_rename_id] at h
              refine red_tm h ?_ ?_
              · simp only [Run.erase]
              · simp only [Run.erase, erase_one, hq]

/-- Every machine step of a configuration that satisfies the invariant keeps the erasure or
erases to one source step. -/
theorem MStep.erase {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {ρ : Rename s s'} {A : Ty s}
    (h : Ok c A) (hs : MStep c c' ρ) : c'.erase = c.erase ∨ Red c.erase c'.erase ρ := by
  cases hs with
  | adm ha => exact .inl ha.erase
  | real hr => exact .inr (hr.erase h)

end PinnedPDot.Mach

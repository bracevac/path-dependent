import CoPDotMach.Machine
import Coercions.PDot.Source.Reduction

/-!
# One-step erasure of the machine over stores with nested seal metadata (GDOT-6; GDOT-15)

*Changed for GDOT-15.*  The store is `NestedStore.NStore` and a sealed literal carries the
metadata of its tree; the statements `RStep.erase_letVal`, `RStep.erase_letValS`,
`RStep.erase_letS` are restated for them.  The metadata are not in the source: a sealed literal
erases to the literal, nested literals included, with its original annotations, and the store to
the source store.  Nothing else changes.

Extended copy of the one-step part of the accepted `mu-core/probe5/CoPDotMach/Erase.lean`.  The
accepted file imported the administrative-termination module; nothing of it is used here and it is
not imported.

A configuration erases to a source configuration: the store to the erasure of its plain store
(the seals are not in the source), the frames to the bodies of their `let`s, and the running
component to its term; a sealed literal erases to the literal without its seals.

* `AStep.erase`: **an administrative step keeps the erasure**, the new `coValS` included.
* `RStep.erase`: **a real step from a configuration that satisfies the invariant erases to one
  source step**, with the same renaming of the store.  The three allocations (`letVal`,
  `letValS`, `letS`) erase to `red_let_val` with no hypothesis; `letPath` to `red_let_path`;
  `app` and `appFld` to `red_app`, the lambda found by the source's lookup followed by the read
  of the stored value (`LamAt.src`).
* `MStep.erase`.

These are forward statements about one step.  They are not source safety, and no source execution
is lifted to the machine.
-/

namespace CoPDotMach

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Store Lookups Conf Red)
open CoPDotAnn
open CoPDotEval
open CoPDotStore (AStore StoreTy LitAt LamAt)
open SealStore
open NestedStore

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
def Cfg.erase (c : Cfg s) : Conf := ⟨s, c.σ.plain.erase, plug (eraseK c.K) c.r.erase⟩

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
    (u.esubst (CoPDotStore.ESub.narrow c)).erase = u.erase := by
  rw [ATm.erase_esubst, CoPDotStore.ESub.narrow_paths, PDot.Source.Tm.subst_ofRename,
    PDot.Source.Tm.rename_id]

/-! ## Administrative steps -/

/-- An administrative step keeps the erasure. -/
theorem AStep.erase {s : Sig} {c c' : Cfg s} (h : AStep c c') : c'.erase = c.erase := by
  cases h <;> simp only [Cfg.erase, Run.erase, eraseK, plug, ATm.erase]

/-! ## Real steps -/

/-- Allocation of an unsealed value erases to `red_let_val`.  No hypothesis. -/
theorem RStep.erase_letVal {s : Sig} {σ : NStore s} {K : List (Frame s)} {u : ATm (s,x)}
    {v : AVal s} {c : Co s} :
    Red (Cfg.erase ⟨σ, .lett u :: K, .tm (.val v c)⟩)
      (Cfg.erase ⟨σ.cons v Meta.empty, weakenK K, .tm (u.esubst (CoPDotStore.ESub.narrow c))⟩)
      Rename.succ := by
  have h := plug_red (γ := σ.plain.erase) (eraseK K)
    (Red.red_let_val (γ := σ.plain.erase) (v := v.erase) (t := u.erase))
  refine red_tm h ?_ ?_
  · simp only [Run.erase, eraseK, plug, ATm.erase]
  · simp only [Run.erase, eraseK_weakenK, erase_narrow]

/-- **Allocation of a sealed literal at a frame erases to `red_let_val`.**  The seals are not in
the source: the literal erases to the literal without them, and the store to the source store
extended by it.  (GDOT-20: the body with its variable replaced by the certificate erases to the
body, because the certificate is evidence for the variable: its path is the variable.) -/
theorem RStep.erase_letValS {s : Sig} {σ : NStore s} {K : List (Frame s)} {u : ATm (s,x)}
    {T : Ty (s,x)} {ds : ADefs (s,x)} {M : Meta s} {Q : PEv (s,x)} (hq : Q.path = .var .here) :
    Red (Cfg.erase ⟨σ, .lett u :: K, .tm (.valS T ds M Q)⟩)
      (Cfg.erase ⟨σ.cons (.new T ds) M, weakenK K,
        .tm (u.esubst (CoPDotStore.ESub.repl Q))⟩)
      Rename.succ := by
  have h := plug_red (γ := σ.plain.erase) (eraseK K)
    (Red.red_let_val (γ := σ.plain.erase) (v := (AVal.new T ds).erase) (t := u.erase))
  refine red_tm h ?_ ?_
  · simp only [Run.erase, eraseK, plug, ATm.erase, AVal.erase]
  · simp only [Run.erase, eraseK_weakenK, erase_repl u hq]

/-- **The direct `let` of a sealed literal erases to `red_let_val`**, in one step. -/
theorem RStep.erase_letS {s : Sig} {σ : NStore s} {K : List (Frame s)} {u : ATm (s,x)}
    {T : Ty (s,x)} {ds : ADefs (s,x)} {M : Meta s} {Q : PEv (s,x)} (hq : Q.path = .var .here) :
    Red (Cfg.erase ⟨σ, K, .tm (.lett (.valS T ds M Q) u)⟩)
      (Cfg.erase ⟨σ.cons (.new T ds) M, weakenK K,
        .tm (u.esubst (CoPDotStore.ESub.repl Q))⟩)
      Rename.succ := by
  have h := plug_red (γ := σ.plain.erase) (eraseK K)
    (Red.red_let_val (γ := σ.plain.erase) (v := (AVal.new T ds).erase) (t := u.erase))
  refine red_tm h ?_ ?_
  · simp only [Run.erase, ATm.erase, AVal.erase]
  · simp only [Run.erase, eraseK_weakenK, erase_repl u hq]

/-- A real step of a configuration that satisfies the invariant erases to one source step, with
the same renaming of the store. -/
theorem RStep.erase {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {ρ : Rename s s'} {A : Ty s}
    (h : Ok c A) (hs : RStep c c' ρ) : Red c.erase c'.erase ρ := by
  cases hs with
  | letVal => exact RStep.erase_letVal
  | letValS =>
      -- GDOT-20: the subject of the certificate is the variable, from the typing of the term
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | tm ht => exact RStep.erase_letValS (valS_inv ht).2.2.2
  | letS =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | tm ht =>
              cases ht with
              | lett ht₁ _ => exact RStep.erase_letS (valS_inv ht₁).2.2.2
  | @letPath σ K u p P =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | tm ht =>
              cases ht with
              | path hP hp =>
                  have h := plug_red (γ := σ.plain.erase) (eraseK K)
                    (Red.red_let_path (γ := σ.plain.erase) (p := p) (t := u.erase))
                  rw [map_rename_id] at h
                  refine red_tm h ?_ ?_
                  · simp only [Run.erase, eraseK, plug, ATm.erase]
                  · simp only [Run.erase, erase_one, hp]
  | @app σ K p p' q l Q S t hlk hlam =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | app he hp hQ hq =>
              have hl : Lookups σ.plain.erase (.defp p) (.defv (.lam S t.erase)) :=
                hlk.trans (.single (hlam.src hσ.plain))
              have h := plug_red (γ := σ.plain.erase) (eraseK K) (Red.red_app (p := q) hl)
              rw [map_rename_id] at h
              refine red_tm h ?_ ?_
              · simp only [Run.erase]
              · simp only [Run.erase, erase_one, hq]
  | @appFld σ K p p' q l Q S t c hlk hlam =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | appR he hp hQ hq =>
              have hl : Lookups σ.plain.erase (.defp p) (.defv (.lam S t.erase)) :=
                hlk.trans (.single (hlam.src hσ.plain))
              have h := plug_red (γ := σ.plain.erase) (eraseK K) (Red.red_app (p := q) hl)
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

end CoPDotMach

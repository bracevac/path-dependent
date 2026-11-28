import Coercions.CoPDot.Separation.PinnedPDot.Mach.Raw

/-!
# The term machine

Configurations `⟨σ, K, r⟩` over the scope of the store: a store of annotated values (probe 4), a
continuation of frames, and a running component.

* Frames: `lett u` (the body of a `let`, under its variable) and `co c` (a pending coercion).
* Running component: a term `tm t`; `app p e q Q`, an application whose head is being evaluated
  in the ordinary phase; `appR p e q Q`, the same after the field's stored coercion has been
  fetched, with the head read in the raw phase.  `p` and `q` are the source paths of the
  application.  The argument evidence `Q` is never evaluated.

Steps.  Every rule reads syntax only: the store, by the source's `Lookups` on the erased store
and the reading `LamAt` of probe 4.  No rule mentions a context or a typing.

* `AStep`, administrative, within one scope: `lett`, `cast`, `coPath`, `coVal`, `focus`, `ev`,
  `evR` (one evaluator step of the head, in either phase), `peel`, `peelR` (an `all` wrapper of
  the head: the argument is cast by its domain coercion and its codomain coercion, instantiated at
  the argument evidence, is pushed), `opn` (the head is a bare view and the source path of the
  application looks up to a lambda **field**: its opened stored coercion is fetched, once, and the
  phase changes).
* `RStep`, real, with the renaming of the store: `letVal` (allocation), `letPath`, `app` (the
  path looks up to a **root** lambda), `appFld` (raw phase: the path looks up to a lambda field;
  the body is the opened body read at that location).
* `MStep` has two constructors, `adm` for an `AStep` and `real` for an `RStep`; `mstep_iff`.

Typing.  `KTy Γ K T A` types a continuation from `T` to the answer type `A`; its first frame
accepts any type convertible to the one it expects (`KTy.conv`), and it weakens past an allocation
(`KTy.weaken`).  `RunTy σ Γ r T` types the running component; the constructor of the application
state fixes the judgment of its head, ordinary `EvTy` for `app` and raw `EvTyR` for `appR`, which
is the phase condition.  `Ok c A`: a store typing, `RunTy` and `KTy` at one type.

Results: `AStep.preservation`, `RStep.preservation` (the answer type is renamed with the store),
`MStep.preservation`, `Ok.progress`, `Ok.init` (from a closed static typing), `safety`.
-/

namespace PinnedPDot.Mach

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Lookups)
open CoPDotProbe (PRel Conv Head)
open PinnedPDot.Ann
open PinnedPDot.Eval
open PinnedPDot.Store (AStore StoreTy LitAt LamAt FieldCo RenTyped lsteps_iff_src)

/-! ## Syntax -/

/-- Frames. -/
inductive Frame : Sig → Type where
  | lett : ATm (s,x) → Frame s
  | co : Co s → Frame s

def Frame.rename : Frame s₁ → Rename s₁ s₂ → Frame s₂
  | .lett u, ρ => .lett (u.rename ρ.lift)
  | .co c, ρ => .co (c.rename ρ)

/-- A continuation, weakened past a new store variable. -/
def weakenK (K : List (Frame s)) : List (Frame (s,x)) := K.map (·.rename Rename.succ)

/-- The running component. -/
inductive Run : Sig → Type where
  | tm : ATm s → Run s
  | app : Path s → St s → Path s → PEv s → Run s
  | appR : Path s → St s → Path s → PEv s → Run s

/-- Configurations over the scope `s`. -/
structure Cfg (s : Sig) where
  σ : AStore s
  K : List (Frame s)
  r : Run s

/-! ## Steps -/

/-- Administrative steps. -/
inductive AStep {s : Sig} : Cfg s → Cfg s → Prop where
  | lett {σ : AStore s} {K : List (Frame s)} {t : ATm s} {u : ATm (s,x)} :
      AStep ⟨σ, K, .tm (.lett t u)⟩ ⟨σ, .lett u :: K, .tm t⟩
  | cast {σ : AStore s} {K : List (Frame s)} {t : ATm s} {c : Co s} :
      AStep ⟨σ, K, .tm (.cast t c)⟩ ⟨σ, .co c :: K, .tm t⟩
  | coPath {σ : AStore s} {K : List (Frame s)} {c : Co s} {p : Path s} {P : PEv s} :
      AStep ⟨σ, .co c :: K, .tm (.path p P)⟩ ⟨σ, K, .tm (.path p (.cast P c))⟩
  | coVal {σ : AStore s} {K : List (Frame s)} {d : Co s} {v : AVal s} {c : Co s} :
      AStep ⟨σ, .co d :: K, .tm (.val v c)⟩ ⟨σ, K, .tm (.val v (.seq c d))⟩
  | focus {σ : AStore s} {K : List (Frame s)} {p q : Path s} {P Q : PEv s} :
      AStep ⟨σ, K, .tm (.app p P q Q)⟩ ⟨σ, K, .app p (compile P) q Q⟩
  | ev {σ : AStore s} {K : List (Frame s)} {p q : Path s} {e e' : St s} {Q : PEv s} :
      Step e e' → AStep ⟨σ, K, .app p e q Q⟩ ⟨σ, K, .app p e' q Q⟩
  | evR {σ : AStore s} {K : List (Frame s)} {p q : Path s} {e e' : St s} {Q : PEv s} :
      Step e e' → AStep ⟨σ, K, .appR p e q Q⟩ ⟨σ, K, .appR p e' q Q⟩
  | peel {σ : AStore s} {K : List (Frame s)} {p q : Path s} {c : Co s} {d : Co (s,x)}
      {w : View s} {Q : PEv s} :
      AStep ⟨σ, K, .app p (.ret (.wrap (.all c d) w)) q Q⟩
        ⟨σ, .co (d.esubst (ESub.one Q)) :: K, .app p (.ret w) q (.cast Q c)⟩
  | peelR {σ : AStore s} {K : List (Frame s)} {p q : Path s} {c : Co s} {d : Co (s,x)}
      {w : View s} {Q : PEv s} :
      AStep ⟨σ, K, .appR p (.ret (.wrap (.all c d) w)) q Q⟩
        ⟨σ, .co (d.esubst (ESub.one Q)) :: K, .appR p (.ret w) q (.cast Q c)⟩
  | opn {σ : AStore s} {K : List (Frame s)} {p p' q l : Path s} {Q : PEv s} {S : Ty s}
      {t : ATm (s,x)} {c : Co s} :
      Lookups σ.erase (.defp p) (.defp l) → LamAt σ l S t (some c) →
      AStep ⟨σ, K, .app p (.ret (.bare p')) q Q⟩ ⟨σ, K, .appR p (.app (.ret (.bare p')) c) q Q⟩

/-- Real steps, with the renaming of the store. -/
inductive RStep : {s s' : Sig} → Cfg s → Cfg s' → Rename s s' → Prop where
  | letVal {s : Sig} {σ : AStore s} {K : List (Frame s)} {u : ATm (s,x)} {v : AVal s}
      {c : Co s} :
      RStep ⟨σ, .lett u :: K, .tm (.val v c)⟩
        ⟨σ.cons v, weakenK K, .tm (u.esubst (PinnedPDot.Store.ESub.narrow c))⟩ Rename.succ
  | letPath {s : Sig} {σ : AStore s} {K : List (Frame s)} {u : ATm (s,x)} {p : Path s}
      {P : PEv s} :
      RStep ⟨σ, .lett u :: K, .tm (.path p P)⟩ ⟨σ, K, .tm (u.esubst (ESub.one P))⟩ Rename.id
  | app {s : Sig} {σ : AStore s} {K : List (Frame s)} {p p' q l : Path s} {Q : PEv s}
      {S : Ty s} {t : ATm (s,x)} :
      Lookups σ.erase (.defp p) (.defp l) → LamAt σ l S t none →
      RStep ⟨σ, K, .app p (.ret (.bare p')) q Q⟩ ⟨σ, K, .tm (t.esubst (ESub.one Q))⟩ Rename.id
  | appFld {s : Sig} {σ : AStore s} {K : List (Frame s)} {p p' q l : Path s} {Q : PEv s}
      {S : Ty s} {t : ATm (s,x)} {c : Co s} :
      Lookups σ.erase (.defp p) (.defp l) → LamAt σ l S t (some c) →
      RStep ⟨σ, K, .appR p (.ret (.bare p')) q Q⟩ ⟨σ, K, .tm (t.esubst (ESub.one Q))⟩ Rename.id

/-- Machine steps. -/
inductive MStep : {s s' : Sig} → Cfg s → Cfg s' → Rename s s' → Prop where
  | adm {s : Sig} {c c' : Cfg s} : AStep c c' → MStep c c' Rename.id
  | real {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {ρ : Rename s s'} : RStep c c' ρ → MStep c c' ρ

/-- The machine's steps are exactly the administrative steps and the real steps.  This is the
definition of `MStep`; the statement is for two configurations over one scope, where the two kinds
can be compared. -/
theorem mstep_iff {s : Sig} {c c' : Cfg s} {ρ : Rename s s} :
    MStep c c' ρ ↔ (ρ = Rename.id ∧ AStep c c') ∨ RStep c c' ρ := by
  constructor
  · intro h
    cases h with
    | adm ha => exact .inl ⟨rfl, ha⟩
    | real hr => exact .inr hr
  · rintro (⟨rfl, ha⟩ | hr)
    · exact .adm ha
    · exact .real hr

/-- Final configurations: a path or a value, with nothing left to do. -/
inductive Final {s : Sig} : Cfg s → Prop where
  | path {σ : AStore s} {p : Path s} {P : PEv s} : Final ⟨σ, [], .tm (.path p P)⟩
  | val {σ : AStore s} {v : AVal s} {c : Co s} : Final ⟨σ, [], .tm (.val v c)⟩

/-- Zero or more machine steps, with the composed renaming. -/
inductive MSteps : {s s' : Sig} → Cfg s → Cfg s' → Rename s s' → Prop where
  | refl {s : Sig} {c : Cfg s} : MSteps c c Rename.id
  | step {s s' s'' : Sig} {c : Cfg s} {c' : Cfg s'} {c'' : Cfg s''} {ρ : Rename s s'}
      {ρ' : Rename s' s''} : MStep c c' ρ → MSteps c' c'' ρ' → MSteps c c'' (ρ.comp ρ')

/-! ## Typing -/

/-- `Γ ⊢ K : T ⇒ A`. -/
inductive KTy {s : Sig} (Γ : Ctx s) : List (Frame s) → Ty s → Ty s → Prop where
  | nil {T A : Ty s} : Conv (Joinable Γ) T A → KTy Γ [] T A
  | lett {u : ATm (s,x)} {K : List (Frame s)} {T T' U A : Ty s} :
      Conv (Joinable Γ) T T' → TTy (Joinable Γ).lift (Γ.cons T') u U.weaken → KTy Γ K U A →
      KTy Γ (.lett u :: K) T A
  | co {c : Co s} {K : List (Frame s)} {T U A : Ty s} :
      CTy (Joinable Γ) Γ c T U → KTy Γ K U A → KTy Γ (.co c :: K) T A

/-- `σ; Γ ⊢ r : T`.  The head of `app` is typed in the ordinary phase, the head of `appR` in the
raw phase. -/
inductive RunTy {s : Sig} (σ : AStore s) (Γ : Ctx s) : Run s → Ty s → Prop where
  | tm {t : ATm s} {T : Ty s} : TTy (Joinable Γ) Γ t T → RunTy σ Γ (.tm t) T
  | app {p q : Path s} {e : St s} {Q : PEv s} {S : Ty s} {U : Ty (s,x)} :
      EvTy Γ e (.all S U) → e.path = p → PTy (Joinable Γ) Γ Q S → Q.path = q →
      RunTy σ Γ (.app p e q Q) (U.substPath q)
  | appR {p q : Path s} {e : St s} {Q : PEv s} {S : Ty s} {U : Ty (s,x)} :
      EvTyR σ Γ e (.all S U) → e.path = p → PTy (Joinable Γ) Γ Q S → Q.path = q →
      RunTy σ Γ (.appR p e q Q) (U.substPath q)

/-- The invariant: the store is typed, and the running component and the continuation meet at one
type.  `A` is the answer type, in the scope of the configuration. -/
inductive Ok : {s : Sig} → Cfg s → Ty s → Prop where
  | intro {s : Sig} {σ : AStore s} {K : List (Frame s)} {r : Run s} {Γ : Ctx s} {T A : Ty s} :
      StoreTy σ Γ → RunTy σ Γ r T → KTy Γ K T A → Ok ⟨σ, K, r⟩ A

/-- A continuation accepts any type convertible to the one it expects. -/
theorem KTy.conv {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {K : List (Frame s)} {T T' A : Ty s}
    (hc : Conv (Joinable Γ) T' T) (h : KTy Γ K T A) : KTy Γ K T' A := by
  have hJ := Joinable.admissible hΓ
  cases h with
  | nil h₀ => exact .nil (Conv.trans hJ hc h₀)
  | lett h₀ hu hK => exact .lett (Conv.trans hJ hc h₀) hu hK
  | co hco hK => exact .co (.conv hco hc (Conv.refl hJ _)) hK

/-- A continuation weakened past an allocation is typed in the extended context, at its
joinability, from the weakened type to the weakened answer type. -/
theorem KTy.weaken {s : Sig} {Γ : Ctx s} (V : Ty s) {K : List (Frame s)} {T A : Ty s}
    (h : KTy Γ K T A) : KTy (Γ.cons V) (weakenK K) T.weaken A.weaken := by
  have hrel : ∀ p q : Path s, Joinable Γ p q →
      Joinable (Γ.cons V) (p.rename Rename.succ) (q.rename Rename.succ) :=
    fun _ _ h => PinnedPDot.Store.Joinable.weaken V h
  induction h with
  | nil h₀ => exact .nil (h₀.rename Rename.succ hrel)
  | lett h₀ hu _ ih =>
      have hu' := hu.rename ((RenTyped.succ (PinnedPDot.Store.Joinable.lift_le Γ V) Γ V).lift _)
      rw [PinnedPDot.Store.Ty.weaken_rename_lift] at hu'
      exact .lett (h₀.rename Rename.succ hrel) hu' ih
  | co hc _ ih => exact .co (hc.weaken (PinnedPDot.Store.Joinable.lift_le Γ V) V) ih

/-! ## Preservation -/

/-- The typing of a beta step: the body of a lambda typed at `∀(S₀) T₀`, applied to an argument
at the domain of a convertible function type, against a continuation that expects the codomain of
that type at the argument. -/
theorem beta_typed {s : Sig} {σ : AStore s} {Γ : Ctx s} (hσ : StoreTy σ Γ) {K : List (Frame s)}
    {S S₀ : Ty s} {U T₀ : Ty (s,x)} {t : ATm (s,x)} {Q : PEv s} {q : Path s} {A : Ty s}
    (hv : VTy (Joinable Γ) Γ (.lam S₀ t) (.all S₀ T₀))
    (hconv : Conv (Joinable Γ) (.all S U) (.all S₀ T₀)) (hQ : PTy (Joinable Γ) Γ Q S)
    (hq : Q.path = q) (hK : KTy Γ K (U.substPath q) A) :
    Ok ⟨σ, K, .tm (t.esubst (ESub.one Q))⟩ A := by
  have hΓ := hσ.wf
  have hJ := Joinable.admissible hΓ
  obtain ⟨hS, hU⟩ := hconv.all_inv
  obtain ⟨T₁, e, ht⟩ := hv.lam_inv
  cases e
  have ht' := ht.subst_arg hJ.refl (PTy.conv hQ hS)
  refine .intro hσ (.tm ht') (hK.conv hΓ ?_)
  rw [hq]
  exact Conv.open hJ (Conv.symm hJ.lift hU) (hJ.refl q)

/-- Administrative steps keep the invariant, at the same answer type. -/
theorem AStep.preservation {s : Sig} {c c' : Cfg s} {A : Ty s} (h : Ok c A) (hs : AStep c c') :
    Ok c' A := by
  cases hs with
  | lett =>
      cases h with
      | intro hσ hr hK =>
          have hJ := Joinable.admissible hσ.wf
          cases hr with
          | tm ht =>
              cases ht with
              | lett ht' hu => exact .intro hσ (.tm ht') (.lett (Conv.refl hJ _) hu hK)
  | cast =>
      cases h with
      | intro hσ hr hK =>
          cases hr with
          | tm ht =>
              cases ht with
              | cast ht' hc => exact .intro hσ (.tm ht') (.co hc hK)
  | coPath =>
      cases h with
      | intro hσ hr hK =>
          cases hr with
          | tm ht =>
              cases ht with
              | path hP hp =>
                  cases hK with
                  | co hc hK' => exact .intro hσ (.tm (.path (.cast hP hc) hp)) hK'
  | coVal =>
      cases h with
      | intro hσ hr hK =>
          cases hr with
          | tm ht =>
              cases ht with
              | val hv hc =>
                  cases hK with
                  | co hd hK' => exact .intro hσ (.tm (.val hv (.seq hc hd))) hK'
  | focus =>
      cases h with
      | intro hσ hr hK =>
          cases hr with
          | tm ht =>
              cases ht with
              | app hP hp hQ hq =>
                  exact .intro hσ
                    (.app (compile_typed hσ.wf hP) (by rw [compile_path]; exact hp) hQ hq) hK
  | ev hstep =>
      cases h with
      | intro hσ hr hK =>
          cases hr with
          | app he hp hQ hq =>
              obtain ⟨he', hpe⟩ := Step.preservation hσ.wf hstep he
              exact .intro hσ (.app he' (hpe.trans hp) hQ hq) hK
  | evR hstep =>
      cases h with
      | intro hσ hr hK =>
          cases hr with
          | appR he hp hQ hq =>
              obtain ⟨he', hpe⟩ := Step.preservation_raw hσ.wf hstep he
              exact .intro hσ (.appR he' (hpe.trans hp) hQ hq) hK
  | peel =>
      cases h with
      | intro hσ hr hK =>
          have hΓ := hσ.wf
          have hJ := Joinable.admissible hΓ
          cases hr with
          | app he hp hQ hq =>
              cases he with
              | ret hw =>
                  rcases VwTy.canon_all hΓ hw with
                    ⟨p', l, D, e, _⟩ | ⟨c', d', w', S₁, e, hw', hc⟩
                  · cases e
                  · cases e
                    -- the full inversion: domain coercion, and the codomain coercion under the
                    -- requested domain
                    obtain ⟨S₂, T₂, hS, hcc, hd⟩ := hc.inv_all_gen hJ
                    have hd' := hd.subst_arg hJ.refl hQ
                    rw [hq] at hd'
                    exact .intro hσ
                      (.app (.ret (hw'.conv hΓ (Conv.symm hJ hS))) hp (.cast hQ hcc) hq)
                      (.co hd' hK)
  | peelR =>
      cases h with
      | intro hσ hr hK =>
          have hΓ := hσ.wf
          have hJ := Joinable.admissible hΓ
          cases hr with
          | appR he hp hQ hq =>
              cases he with
              | ret hw =>
                  rcases VwTyR.canon_all hΓ hw with
                    ⟨p', l, S₀, t, c₀, T₀, e, _⟩ | ⟨c', d', w', S₁, e, hw', hc⟩
                  · cases e
                  · cases e
                    obtain ⟨S₂, T₂, hS, hcc, hd⟩ := hc.inv_all_gen hJ
                    have hd' := hd.subst_arg hJ.refl hQ
                    rw [hq] at hd'
                    exact .intro hσ
                      (.appR (.ret (hw'.conv hΓ (Conv.symm hJ hS))) hp (.cast hQ hcc) hq)
                      (.co hd' hK)
  | opn hlk hlam =>
      cases h with
      | intro hσ hr hK =>
          have hΓ := hσ.wf
          have hJ := Joinable.admissible hΓ
          cases hr with
          | app he hp hQ hq =>
              cases he with
              | ret hw =>
                  rcases VwTy.canon_all hΓ hw with
                    ⟨p'', l₀, D, e, hs, hl, hconv⟩ | ⟨c', d', w', S₁, e, _⟩
                  · cases e
                    -- the view's path is the source path of the application
                    have hp' : _ = _ := hp
                    subst hp'
                    have hs' := (lsteps_iff_src hσ).2 hlk
                    obtain ⟨T₀, D', hv, hl', hco⟩ := hlam.typed hσ
                    obtain ⟨e₁, e₂⟩ := Reaches.unique hΓ ⟨hs, hl⟩ ⟨hs', hl'⟩
                    subst e₁
                    subst e₂
                    cases hco with
                    | some hcc =>
                        -- the raw closure at its own type, under the fetched coercion, which
                        -- ends at the declared type; that type converts to the head's type
                        exact .intro hσ
                          (.appR (.app (.ret (.raw hs' hlam hv (ResStar.rfl' hΓ _)))
                            (.conv hcc (Conv.refl hJ _) (Conv.symm hJ hconv))) rfl hQ hq) hK
                  · cases e

/-- Real steps keep the invariant; the answer type is renamed with the store. -/
theorem RStep.preservation {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {ρ : Rename s s'} {A : Ty s}
    (h : Ok c A) (hs : RStep c c' ρ) : Ok c' (A.rename ρ) := by
  cases hs with
  | letVal =>
      cases h with
      | intro hσ hr hK =>
          have hJ := Joinable.admissible hσ.wf
          cases hr with
          | tm ht =>
              cases ht with
              | val hv hc =>
                  cases hK with
                  | lett h₀ hu hK' =>
                      -- the store grows by the value at its exact type; the body is narrowed
                      -- through the coercion; the rest of the continuation is weakened
                      obtain ⟨hσ', hu'⟩ := hσ.alloc hv (.conv hc (Conv.refl hJ _) h₀) hu
                      exact .intro hσ' (.tm hu') (hK'.weaken _)
  | letPath =>
      cases h with
      | intro hσ hr hK =>
          have hJ := Joinable.admissible hσ.wf
          cases hr with
          | tm ht =>
              cases ht with
              | path hP hp =>
                  cases hK with
                  | lett h₀ hu hK' =>
                      have hu' := hu.subst_arg hJ.refl (PTy.conv hP h₀)
                      rw [Ty.weaken_substPath] at hu'
                      rw [Ty.rename_id]
                      exact .intro hσ (.tm hu') hK'
  | app hlk hlam =>
      cases h with
      | intro hσ hr hK =>
          have hΓ := hσ.wf
          cases hr with
          | app he hp hQ hq =>
              cases he with
              | ret hw =>
                  rcases VwTy.canon_all hΓ hw with
                    ⟨p'', l₀, D, e, hs, hl, hconv⟩ | ⟨c', d', w', S₁, e, _⟩
                  · cases e
                    have hp' : _ = _ := hp
                    subst hp'
                    have hs' := (lsteps_iff_src hσ).2 hlk
                    obtain ⟨T₀, D', hv, hl', hco⟩ := hlam.typed hσ
                    obtain ⟨e₁, e₂⟩ := Reaches.unique hΓ ⟨hs, hl⟩ ⟨hs', hl'⟩
                    subst e₁
                    subst e₂
                    cases hco with
                    | none =>
                        rw [Ty.rename_id]
                        exact beta_typed hσ hv hconv hQ hq hK
                  · cases e
  | appFld hlk hlam =>
      cases h with
      | intro hσ hr hK =>
          have hΓ := hσ.wf
          cases hr with
          | appR he hp hQ hq =>
              cases he with
              | ret hw =>
                  rcases VwTyR.canon_all hΓ hw with
                    ⟨p'', l₀, S₁, t₁, c₁, T₀, e, hs, hlam₀, hv, hconv⟩ | ⟨c', d', w', S₁, e, _⟩
                  · cases e
                    have hp' : _ = _ := hp
                    subst hp'
                    have hs' := (lsteps_iff_src hσ).2 hlk
                    obtain ⟨_, D₀, _, hl₀, _⟩ := hlam₀.typed hσ
                    obtain ⟨_, D', _, hl', _⟩ := hlam.typed hσ
                    obtain ⟨e₁, _⟩ := Reaches.unique hΓ ⟨hs, hl₀⟩ ⟨hs', hl'⟩
                    subst e₁
                    -- the lambda read by the step is the one the raw view was typed with: the
                    -- body is the opened body at the location reached, and nothing is refetched
                    obtain ⟨rfl, rfl, _⟩ := hlam₀.unique hlam
                    rw [Ty.rename_id]
                    exact beta_typed hσ hv hconv hQ hq hK
                  · cases e

/-- Every machine step keeps the invariant. -/
theorem MStep.preservation {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {ρ : Rename s s'} {A : Ty s}
    (h : Ok c A) (hs : MStep c c' ρ) : Ok c' (A.rename ρ) := by
  cases hs with
  | adm ha =>
      rw [Ty.rename_id]
      exact ha.preservation h
  | real hr => exact hr.preservation h

theorem MSteps.preservation {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {ρ : Rename s s'}
    (hs : MSteps c c' ρ) : ∀ {A : Ty s}, Ok c A → Ok c' (A.rename ρ) := by
  induction hs with
  | refl =>
      intro A h
      rw [Ty.rename_id]
      exact h
  | step h₁ _ ih =>
      intro A h
      rw [← Ty.rename_rename]
      exact ih (h₁.preservation h)

/-! ## Progress -/

/-- A configuration that satisfies the invariant is final or takes a step. -/
theorem Ok.progress {s : Sig} {c : Cfg s} {A : Ty s} (h : Ok c A) :
    Final c ∨ ∃ (s' : Sig) (c' : Cfg s') (ρ : Rename s s'), MStep c c' ρ := by
  cases h with
  | intro hσ hr hK =>
      have hΓ := hσ.wf
      cases hr with
      | @tm t T ht =>
          cases t with
          | path p P =>
              cases hK with
              | nil _ => exact .inl .path
              | lett _ _ _ => exact .inr ⟨_, _, _, .real .letPath⟩
              | co _ _ => exact .inr ⟨_, _, _, .adm .coPath⟩
          | val v c =>
              cases hK with
              | nil _ => exact .inl .val
              | lett _ _ _ => exact .inr ⟨_, _, _, .real .letVal⟩
              | co _ _ => exact .inr ⟨_, _, _, .adm .coVal⟩
          | app p P q Q => exact .inr ⟨_, _, _, .adm .focus⟩
          | lett t u => exact .inr ⟨_, _, _, .adm .lett⟩
          | cast t c => exact .inr ⟨_, _, _, .adm .cast⟩
      | app he hp hQ hq =>
          rcases he.progress hΓ with ⟨w, e⟩ | ⟨e', hstep⟩
          · subst e
            cases he with
            | ret hw =>
                rcases VwTy.canon_all hΓ hw with
                  ⟨p', l, D, e, hs, hl, hconv⟩ | ⟨c', d', w', S₁, e, _⟩
                · subst e
                  have hp' : _ = _ := hp
                  subst hp'
                  -- the declared type of the location is a function type: a lambda is stored
                  obtain ⟨S', U', e, _⟩ := hconv.all_left
                  subst e
                  obtain ⟨S₀, t, oc, hlam⟩ := hl.lam hσ
                  have hlk := hs.src hσ
                  cases oc with
                  | none => exact .inr ⟨_, _, _, .real (.app hlk hlam)⟩
                  | some c => exact .inr ⟨_, _, _, .adm (.opn hlk hlam)⟩
                · subst e
                  exact .inr ⟨_, _, _, .adm .peel⟩
          · exact .inr ⟨_, _, _, .adm (.ev hstep)⟩
      | appR he hp hQ hq =>
          rcases he.progress hΓ with ⟨w, e⟩ | ⟨e', hstep⟩
          · subst e
            cases he with
            | ret hw =>
                rcases VwTyR.canon_all hΓ hw with
                  ⟨p', l, S₀, t, c₀, T₀, e, hs, hlam, _⟩ | ⟨c', d', w', S₁, e, _⟩
                · subst e
                  have hp' : _ = _ := hp
                  subst hp'
                  exact .inr ⟨_, _, _, .real (.appFld (hs.src hσ) hlam)⟩
                · subst e
                  exact .inr ⟨_, _, _, .adm .peelR⟩
          · exact .inr ⟨_, _, _, .adm (.evR hstep)⟩

/-! ## Initialization and safety -/

/-- The initial configuration of a closed term. -/
def Cfg.init (t : ATm []) : Cfg [] := ⟨.nil, [], .tm t⟩

/-- A closed term typed by the static rules, at the relation "equality", starts in a
configuration that satisfies the invariant at its type. -/
theorem Ok.init {t : ATm []} {A : Ty []} (h : TTy (Eq : PRel []) .nil t A) :
    Ok (Cfg.init t) A := by
  have hσ : StoreTy AStore.nil Ctx.nil := .nil
  have hJ := Joinable.admissible hσ.wf
  refine .intro hσ (.tm (h.mono ?_)) (.nil (Conv.refl hJ A))
  intro p q e
  subst e
  exact hJ.refl p

/-- Safety of the machine: every configuration reachable from a closed, statically typed term is
final or takes a step. -/
theorem safety {t : ATm []} {A : Ty []} (h : TTy (Eq : PRel []) .nil t A) {s : Sig} {c : Cfg s}
    {ρ : Rename [] s} (hs : MSteps (Cfg.init t) c ρ) :
    Final c ∨ ∃ (s' : Sig) (c' : Cfg s') (ρ' : Rename s s'), MStep c c' ρ' :=
  (hs.preservation (Ok.init h)).progress

/-- The same, with the invariant of the reached configuration at the transported answer type. -/
theorem reach_ok {t : ATm []} {A : Ty []} (h : TTy (Eq : PRel []) .nil t A) {s : Sig} {c : Cfg s}
    {ρ : Rename [] s} (hs : MSteps (Cfg.init t) c ρ) : Ok c (A.rename ρ) :=
  hs.preservation (Ok.init h)

end PinnedPDot.Mach

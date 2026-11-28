import CoPDotMach.Raw
import CoPDotMach.Runtime

/-!
# The term machine over stores with nested seal metadata (GDOT-6; GDOT-15)

Extended copy of the accepted `probes/guarded-recursive/probe5/CoPDotMach/Machine.lean`.

*Changed for GDOT-15.*  The store is the store of GDOT-14 (`NestedStore.NStore`): each entry is a
value and **the seal metadata of its literal tree**; the seal table is collected from them
(`σ.seals`).  A term may be a sealed literal `valS T ds M c` that carries such metadata.  The
rules and the proofs are the accepted ones, read over these stores.  Changed declarations: `Cfg`
(its store), `unsealed_bound`, the rules `coValS`, `letVal`, `letValS`, `letS` and `Final.valS`
(metadata in place of a list of root seals), `KBacked.weaken` and `sealSub_narrow_lift` (new
entries at any path under the new root), `entry_unsealed` (now `entryOk_unsealed` of the store
module), `Ok` (its store typing is `NStoreTy`), and the cases of the proofs that mention them.

Configurations `⟨σ, K, r⟩`: a store with metadata, a continuation of frames, and a running
component.  Frames and running components are the accepted ones.

## Steps

Every rule is determined by the configuration.  The store is read by the source's `Lookups` on its
erasure and by the reading `LamAt` (as accepted), and by the runtime evidence step `SStep`
(`Runtime.lean`), which reads the collected seal table and the lookup facts of the store.  No rule
mentions a context or a typing.

* `AStep`, administrative: the accepted rules.
  - `lett` asks that the bound term is **not a sealed literal** (`Unsealed t`): a direct `let` of
    a sealed literal is not focused, it is allocated by `letS`;
  - `coValS`: a pending coercion is composed with the coercion of a sealed literal; **the
    metadata are kept**;
  - `ev`, `evR` take one **runtime** evidence step.
* `RStep`, real:
  - `letS`: `let x = valS T ds M c in u`, **syntactically direct**: the literal is allocated with
    its metadata, and the body, which was checked with the collected table of the tree at `x`,
    continues;
  - `letValS`: a sealed literal that arrives at a `let` frame (through a cast, a call, a nested
    `let`): it is allocated **with its metadata**, which its own definitions and stored coercions
    may use; the body of the frame was checked with `x` unsealed and gets no claim;
  - `letVal`: the accepted allocation of an unsealed value, with empty metadata.
* `Final`: a path, a value, or a sealed literal with its metadata, with nothing left to do.

## The invariant

`Ok c A`: the store is admissibly typed (`NStoreTy`); the running component is typed (`RunTy`,
with the head of `appR` in the raw phase) **and backed** (`RunBacked`) by the table collected from
the store; the continuation is typed (`KTy`) **and backed** (`KBacked`).

**What a continuation may use.**  The body of every `let` frame is backed with its binder
**unsealed** (`u.Backed Ξ.lift`).  This is the permission the static rule gave it: a frame exists
only for a `let` whose bound term was not a sealed literal, and such a `let` exposes no entry.
The invariant does not look at the current focus to decide it.  When a sealed literal arrives,
the store gets the metadata of its whole tree and the body is transported from the lifted table
to the extended one (`sealSub_narrow_lift`): the store then has more entries, at the new root and
at the paths of its nested literals, than the body may name.

`SealedR`, `TargetsTyped`, progress, preservation and the success of a later allocation are
**not** premises of `Ok`: they are derived (`NStoreTy.sealedR`, and the theorems below).

## Results

`AStep.preservation`, `RStep.preservation` (the answer type is renamed with the store),
`MStep.preservation`, `MSteps.preservation`, `Ok.progress`, `Ok.init` (from every closed
admissible term), `safety`, `reach_ok`.  Administrative termination is not proved here.
-/

namespace CoPDotMach

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Lookups)
open CoPDotProbe (PRel Conv Head)
open CoPDotAnn
open CoPDotEval
open CoPDotStore (AStore StoreTy LitAt LamAt FieldCo RenTyped lsteps_iff_src ESub.narrow
  ESub.narrow_paths ESub.repl)
open SealPaths
open SealStore
open NestedStore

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

/-- Configurations over the scope `s`, with a store that carries seal metadata. -/
structure Cfg (s : Sig) where
  σ : NStore s
  K : List (Frame s)
  r : Run s

/-- A term that is not a sealed literal. -/
def Unsealed : ATm s → Prop
  | .valS _ _ _ _ => False
  | .path _ _ => True
  | .val _ _ => True
  | .app _ _ _ _ => True
  | .lett _ _ => True
  | .cast _ _ => True

/-- A `let` of an unsealed term gives its variable no entry, at any path. -/
theorem unsealed_bound : ∀ {t : ATm s}, Unsealed t → bound t = fun _ _ => none
  | .valS _ _ _ _, h => h.elim
  | .path _ _, _ => rfl
  | .val _ _, _ => rfl
  | .app _ _ _ _, _ => rfl
  | .lett _ _, _ => rfl
  | .cast _ _, _ => rfl

/-! ## Steps -/

/-- Administrative steps. -/
inductive AStep {s : Sig} : Cfg s → Cfg s → Prop where
  /-- A `let` of a term that is not a sealed literal is focused.  Its frame gives the binder no
  seal. -/
  | lett {σ : NStore s} {K : List (Frame s)} {t : ATm s} {u : ATm (s,x)} :
      Unsealed t → AStep ⟨σ, K, .tm (.lett t u)⟩ ⟨σ, .lett u :: K, .tm t⟩
  | cast {σ : NStore s} {K : List (Frame s)} {t : ATm s} {c : Co s} :
      AStep ⟨σ, K, .tm (.cast t c)⟩ ⟨σ, .co c :: K, .tm t⟩
  | coPath {σ : NStore s} {K : List (Frame s)} {c : Co s} {p : Path s} {P : PEv s} :
      AStep ⟨σ, .co c :: K, .tm (.path p P)⟩ ⟨σ, K, .tm (.path p (.cast P c))⟩
  | coVal {σ : NStore s} {K : List (Frame s)} {d : Co s} {v : AVal s} {c : Co s} :
      AStep ⟨σ, .co d :: K, .tm (.val v c)⟩ ⟨σ, K, .tm (.val v (.seq c d))⟩
  /-- A pending coercion is composed into the certificate of a sealed literal: the allocation
  variable under `Q`, then under the weakened coercion.  The metadata of the whole literal tree
  stay with the literal.  (GDOT-20: it was composed with the coercion of the literal.) -/
  | coValS {σ : NStore s} {K : List (Frame s)} {d : Co s} {T : Ty (s,x)} {ds : ADefs (s,x)}
      {M : Meta s} {Q : PEv (s,x)} :
      AStep ⟨σ, .co d :: K, .tm (.valS T ds M Q)⟩ ⟨σ, K, .tm (.valS T ds M (.cast Q d.weaken))⟩
  | focus {σ : NStore s} {K : List (Frame s)} {p q : Path s} {P Q : PEv s} :
      AStep ⟨σ, K, .tm (.app p P q Q)⟩ ⟨σ, K, .app p (compile P) q Q⟩
  /-- One **runtime** evidence step of the head, ordinary phase. -/
  | ev {σ : NStore s} {K : List (Frame s)} {p q : Path s} {e e' : St s} {Q : PEv s} :
      SStep σ e e' → AStep ⟨σ, K, .app p e q Q⟩ ⟨σ, K, .app p e' q Q⟩
  /-- One runtime evidence step of the head, raw phase. -/
  | evR {σ : NStore s} {K : List (Frame s)} {p q : Path s} {e e' : St s} {Q : PEv s} :
      SStep σ e e' → AStep ⟨σ, K, .appR p e q Q⟩ ⟨σ, K, .appR p e' q Q⟩
  | peel {σ : NStore s} {K : List (Frame s)} {p q : Path s} {c : Co s} {d : Co (s,x)}
      {w : View s} {Q : PEv s} :
      AStep ⟨σ, K, .app p (.ret (.wrap (.all c d) w)) q Q⟩
        ⟨σ, .co (d.esubst (ESub.one Q)) :: K, .app p (.ret w) q (.cast Q c)⟩
  | peelR {σ : NStore s} {K : List (Frame s)} {p q : Path s} {c : Co s} {d : Co (s,x)}
      {w : View s} {Q : PEv s} :
      AStep ⟨σ, K, .appR p (.ret (.wrap (.all c d) w)) q Q⟩
        ⟨σ, .co (d.esubst (ESub.one Q)) :: K, .appR p (.ret w) q (.cast Q c)⟩
  | opn {σ : NStore s} {K : List (Frame s)} {p p' q l : Path s} {Q : PEv s} {S : Ty s}
      {t : ATm (s,x)} {c : Co s} :
      Lookups σ.plain.erase (.defp p) (.defp l) → LamAt σ.plain l S t (some c) →
      AStep ⟨σ, K, .app p (.ret (.bare p')) q Q⟩ ⟨σ, K, .appR p (.app (.ret (.bare p')) c) q Q⟩

/-- Real steps, with the renaming of the store. -/
inductive RStep : {s s' : Sig} → Cfg s → Cfg s' → Rename s s' → Prop where
  /-- Allocation of an unsealed value.  Its entry has empty metadata. -/
  | letVal {s : Sig} {σ : NStore s} {K : List (Frame s)} {u : ATm (s,x)} {v : AVal s}
      {c : Co s} :
      RStep ⟨σ, .lett u :: K, .tm (.val v c)⟩
        ⟨σ.cons v Meta.empty, weakenK K, .tm (u.esubst (ESub.narrow c))⟩ Rename.succ
  /-- **Allocation of a sealed literal that arrives at a frame.**  The store entry is the literal
  with the metadata the term carried, of its whole tree; the frame's body gets no claim.
  (GDOT-20: the body gets the certificate of the literal for its variable; the certificate is
  not stored.) -/
  | letValS {s : Sig} {σ : NStore s} {K : List (Frame s)} {u : ATm (s,x)} {T : Ty (s,x)}
      {ds : ADefs (s,x)} {M : Meta s} {Q : PEv (s,x)} :
      RStep ⟨σ, .lett u :: K, .tm (.valS T ds M Q)⟩
        ⟨σ.cons (.new T ds) M, weakenK K, .tm (u.esubst (ESub.repl Q))⟩ Rename.succ
  /-- **Allocation by a direct `let` of a sealed literal.**  The body was checked with the
  collected table of the literal tree at the variable and at the paths of its nested literals. -/
  | letS {s : Sig} {σ : NStore s} {K : List (Frame s)} {u : ATm (s,x)} {T : Ty (s,x)}
      {ds : ADefs (s,x)} {M : Meta s} {Q : PEv (s,x)} :
      RStep ⟨σ, K, .tm (.lett (.valS T ds M Q) u)⟩
        ⟨σ.cons (.new T ds) M, weakenK K, .tm (u.esubst (ESub.repl Q))⟩ Rename.succ
  | letPath {s : Sig} {σ : NStore s} {K : List (Frame s)} {u : ATm (s,x)} {p : Path s}
      {P : PEv s} :
      RStep ⟨σ, .lett u :: K, .tm (.path p P)⟩ ⟨σ, K, .tm (u.esubst (ESub.one P))⟩ Rename.id
  | app {s : Sig} {σ : NStore s} {K : List (Frame s)} {p p' q l : Path s} {Q : PEv s}
      {S : Ty s} {t : ATm (s,x)} :
      Lookups σ.plain.erase (.defp p) (.defp l) → LamAt σ.plain l S t none →
      RStep ⟨σ, K, .app p (.ret (.bare p')) q Q⟩ ⟨σ, K, .tm (t.esubst (ESub.one Q))⟩ Rename.id
  | appFld {s : Sig} {σ : NStore s} {K : List (Frame s)} {p p' q l : Path s} {Q : PEv s}
      {S : Ty s} {t : ATm (s,x)} {c : Co s} :
      Lookups σ.plain.erase (.defp p) (.defp l) → LamAt σ.plain l S t (some c) →
      RStep ⟨σ, K, .appR p (.ret (.bare p')) q Q⟩ ⟨σ, K, .tm (t.esubst (ESub.one Q))⟩ Rename.id

/-- Machine steps. -/
inductive MStep : {s s' : Sig} → Cfg s → Cfg s' → Rename s s' → Prop where
  | adm {s : Sig} {c c' : Cfg s} : AStep c c' → MStep c c' Rename.id
  | real {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {ρ : Rename s s'} : RStep c c' ρ → MStep c c' ρ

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

/-- Final configurations: a path, a value or a sealed literal, with nothing left to do. -/
inductive Final {s : Sig} : Cfg s → Prop where
  | path {σ : NStore s} {p : Path s} {P : PEv s} : Final ⟨σ, [], .tm (.path p P)⟩
  | val {σ : NStore s} {v : AVal s} {c : Co s} : Final ⟨σ, [], .tm (.val v c)⟩
  | valS {σ : NStore s} {T : Ty (s,x)} {ds : ADefs (s,x)} {M : Meta s} {Q : PEv (s,x)} :
      Final ⟨σ, [], .tm (.valS T ds M Q)⟩

/-- Zero or more machine steps, with the composed renaming. -/
inductive MSteps : {s s' : Sig} → Cfg s → Cfg s' → Rename s s' → Prop where
  | refl {s : Sig} {c : Cfg s} : MSteps c c Rename.id
  | step {s s' s'' : Sig} {c : Cfg s} {c' : Cfg s'} {c'' : Cfg s''} {ρ : Rename s s'}
      {ρ' : Rename s' s''} : MStep c c' ρ → MSteps c' c'' ρ' → MSteps c c'' (ρ.comp ρ')

/-! ## Typing and backing -/

/-- `Γ ⊢ K : T ⇒ A`. -/
inductive KTy {s : Sig} (Γ : Ctx s) : List (Frame s) → Ty s → Ty s → Prop where
  | nil {T A : Ty s} : Conv (Joinable Γ) T A → KTy Γ [] T A
  | lett {u : ATm (s,x)} {K : List (Frame s)} {T T' U A : Ty s} :
      Conv (Joinable Γ) T T' → TTy (Joinable Γ).lift (Γ.cons T') u U.weaken → KTy Γ K U A →
      KTy Γ (.lett u :: K) T A
  | co {c : Co s} {K : List (Frame s)} {T U A : Ty s} :
      CTy (Joinable Γ) Γ c T U → KTy Γ K U A → KTy Γ (.co c :: K) T A

/-- **Backing of a continuation.**  The body of a `let` frame is backed with its binder
unsealed; a pending coercion is backed. -/
def KBacked (Ξ : SealTab s) : List (Frame s) → Prop
  | [] => True
  | .lett u :: K => u.Backed Ξ.lift ∧ KBacked Ξ K
  | .co c :: K => c.Backed Ξ ∧ KBacked Ξ K

/-- `σ; Γ; Ξ ⊢ r : T`.  The head of `app` is typed in the ordinary phase, the head of `appR` in
the raw phase. -/
inductive RunTy {s : Sig} (σ : AStore s) (Γ : Ctx s) (Ξ : SealTab s) : Run s → Ty s → Prop where
  | tm {t : ATm s} {T : Ty s} : TTy (Joinable Γ) Γ t T → RunTy σ Γ Ξ (.tm t) T
  | app {p q : Path s} {e : St s} {Q : PEv s} {S : Ty s} {U : Ty (s,x)} :
      EvTy Γ Ξ e (.all S U) → e.path = p → PTy (Joinable Γ) Γ Q S → Q.path = q →
      RunTy σ Γ Ξ (.app p e q Q) (U.substPath q)
  | appR {p q : Path s} {e : St s} {Q : PEv s} {S : Ty s} {U : Ty (s,x)} :
      EvTyR σ Γ Ξ e (.all S U) → e.path = p → PTy (Joinable Γ) Γ Q S → Q.path = q →
      RunTy σ Γ Ξ (.appR p e q Q) (U.substPath q)

/-- Backing of the running component: the term, or the head state and the argument evidence. -/
def RunBacked (Ξ : SealTab s) : Run s → Prop
  | .tm t => t.Backed Ξ
  | .app _ e _ Q => e.Backed Ξ ∧ Q.Backed Ξ
  | .appR _ e _ Q => e.Backed Ξ ∧ Q.Backed Ξ

/-- **The invariant.**  The store is admissibly typed; the running component and the continuation
are typed, at one type, and backed by the table read from the store.  `A` is the answer type, in
the scope of the configuration. -/
inductive Ok : {s : Sig} → Cfg s → Ty s → Prop where
  | intro {s : Sig} {σ : NStore s} {K : List (Frame s)} {r : Run s} {Γ : Ctx s} {T A : Ty s} :
      NStoreTy σ Γ → RunTy σ.plain Γ σ.seals r T → RunBacked σ.seals r → KTy Γ K T A →
      KBacked σ.seals K → Ok ⟨σ, K, r⟩ A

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
    fun _ _ h => CoPDotStore.Joinable.weaken V h
  induction h with
  | nil h₀ => exact .nil (h₀.rename Rename.succ hrel)
  | lett h₀ hu _ ih =>
      have hu' := hu.rename ((RenTyped.succ (CoPDotStore.Joinable.lift_le Γ V) Γ V).lift _)
      rw [CoPDotStore.Ty.weaken_rename_lift] at hu'
      exact .lett (h₀.rename Rename.succ hrel) hu' ih
  | co hc _ ih => exact .co (hc.weaken (CoPDotStore.Joinable.lift_le Γ V) V) ih

/-- **A continuation weakened past an allocation stays backed**, whatever entries the new root
and its nested literals carry: the pending bodies and coercions name older roots only, and their
entries are weakened with them. -/
theorem KBacked.weaken {Ξ : SealTab s} (N : Path (s,x) → Label → Option (MemSeal (s,x))) :
    ∀ {K : List (Frame s)}, KBacked Ξ K → KBacked (consTab Ξ N) (weakenK K)
  | [], _ => trivial
  | .lett u :: _, h =>
      ⟨tmBacked_rename u (SealRen.lift (sealRen_succ_cons Ξ N)) h.1, KBacked.weaken N h.2⟩
  | .co c :: _, h => ⟨backed_rename_co c (sealRen_succ_cons Ξ N) h.1, KBacked.weaken N h.2⟩

/-! ## Table transport at allocation -/

/-- **The store provides more than the continuation expects.**  A body checked with its binder
unsealed, narrowed by the coercion of the value, is backed in the table extended with whatever
entries the allocated literal tree carries, at its root and at its nested literals.  The frame
expected the lifted table; each of its anchors is an older path, and its entry is kept, weakened,
in the collected table (`consTab_of`).  This is about tables only; the typing of the coercion is
not used. -/
theorem sealSub_narrow_lift {Ξ : SealTab s} (N : Path (s,x) → Label → Option (MemSeal (s,x)))
    {c : Co s} (hc : c.Backed Ξ) : SealSub (ESub.narrow c) Ξ.lift (consTab Ξ N) where
  anchor := by
    intro l A m hm
    obtain ⟨l₀, m₀, rfl, h₀, rfl⟩ := lift_inv hm
    refine ⟨m₀.rename Rename.succ, ?_, ?_, ?_⟩
    · rw [ESub.narrow_paths, CoPDotAnn.Path.subst_id]
      exact consTab_of N h₀
    · rw [ESub.narrow_paths, CoPDotAnn.Ty.subst_id]
    · rw [ESub.narrow_paths, CoPDotAnn.Ty.subst_id]
  img := by
    intro y
    cases y with
    | here => exact ⟨trivial, backed_rename_co c (sealRen_succ_cons Ξ N) hc⟩
    | there y => exact trivial

/-! ## Preservation -/

/-- A beta step: the body of a lambda typed at `∀(S₀) T₀` and backed with its parameter
unsealed, applied to typed and backed argument evidence, against a continuation that expects the
codomain at the argument. -/
theorem beta_ok {s : Sig} {σ : NStore s} {Γ : Ctx s} (hσ : NStoreTy σ Γ) {K : List (Frame s)}
    {S S₀ : Ty s} {U T₀ : Ty (s,x)} {t : ATm (s,x)} {Q : PEv s} {q : Path s} {A : Ty s}
    (hv : VTy (Joinable Γ) Γ (.lam S₀ t) (.all S₀ T₀))
    (hconv : Conv (Joinable Γ) (.all S U) (.all S₀ T₀)) (hQ : PTy (Joinable Γ) Γ Q S)
    (hq : Q.path = q) (hK : KTy Γ K (U.substPath q) A) (htb : t.Backed σ.seals.lift)
    (hQb : Q.Backed σ.seals) (hKb : KBacked σ.seals K) :
    Ok ⟨σ, K, .tm (t.esubst (ESub.one Q))⟩ A := by
  have hΓ := hσ.plain.wf
  have hJ := Joinable.admissible hΓ
  obtain ⟨hS, hU⟩ := hconv.all_inv
  obtain ⟨T₁, e, ht⟩ := hv.lam_inv
  cases e
  have ht' := ht.subst_arg hJ.refl (PTy.conv hQ hS)
  refine .intro hσ (.tm ht') (tmBacked_subst_arg htb hQb) (hK.conv hΓ ?_) hKb
  rw [hq]
  exact Conv.open hJ (Conv.symm hJ.lift hU) (hJ.refl q)

/-- **Administrative steps keep the invariant**, at the same answer type. -/
theorem AStep.preservation {s : Sig} {c c' : Cfg s} {A : Ty s} (h : Ok c A) (hs : AStep c c') :
    Ok c' A := by
  cases hs with
  | lett hns =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hJ := Joinable.admissible hσ.plain.wf
          cases hr with
          | tm ht =>
              cases ht with
              | lett ht' hu =>
                  -- the frame's body: the bound term is not a sealed literal, so the binder
                  -- was given no seal
                  exact .intro hσ (.tm ht') hrb.1 (.lett (Conv.refl hJ _) hu hK)
                    ⟨tmBacked_let_body hrb (unsealed_bound hns), hKb⟩
  | cast =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | tm ht =>
              cases ht with
              | cast ht' hc => exact .intro hσ (.tm ht') hrb.1 (.co hc hK) ⟨hrb.2, hKb⟩
  | coPath =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | tm ht =>
              cases ht with
              | path hP hp =>
                  cases hK with
                  | co hc hK' =>
                      exact .intro hσ (.tm (.path (.cast hP hc) hp)) ⟨hrb, hKb.1⟩ hK' hKb.2
  | coVal =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | tm ht =>
              cases ht with
              | val hv hc =>
                  cases hK with
                  | co hd hK' =>
                      exact .intro hσ (.tm (.val hv (.seq hc hd))) ⟨hrb.1, hrb.2, hKb.1⟩ hK'
                        hKb.2
  | coValS =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | tm ht =>
              cases ht with
              | valS hv hM hQ hq =>
                  cases hK with
                  | co hd hK' =>
                      -- the metadata, their typing and their conditions are untouched; the
                      -- pending coercion, weakened, is typed and backed under the allocation
                      -- variable
                      exact .intro hσ
                        (.tm (.valS hv hM (.cast hQ (hd.weaken (fun _ _ h => h) _)) hq))
                        ⟨hrb.1, hrb.2.1, hrb.2.2.1, hrb.2.2.2,
                          backed_rename_co _ (sealRen_succ_cons _ _) hKb.1⟩ hK' hKb.2
  | focus =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | tm ht =>
              cases ht with
              | app hP hp hQ hq =>
                  exact .intro hσ
                    (.app (compile_typed hσ.plain.wf hP hrb.1) (by rw [compile_path]; exact hp)
                      hQ hq)
                    ⟨compile_backed _ hrb.1, hrb.2⟩ hK hKb
  | ev hstep =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hI := hσ.sealedR.inv
          have hstep' := (SStep.iff_step hσ).1 hstep
          cases hr with
          | app he hp hQ hq =>
              obtain ⟨he', hpe⟩ := Step.preservation hσ.plain.wf hI hstep' he hrb.1
              exact .intro hσ (.app he' (hpe.trans hp) hQ hq)
                ⟨Step.backed hI hstep' hrb.1, hrb.2⟩ hK hKb
  | evR hstep =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hI := hσ.sealedR.inv
          have hstep' := (SStep.iff_step hσ).1 hstep
          cases hr with
          | appR he hp hQ hq =>
              obtain ⟨he', hpe⟩ := Step.preservation_raw hσ.plain.wf hI hstep' he hrb.1
              exact .intro hσ (.appR he' (hpe.trans hp) hQ hq)
                ⟨Step.backed hI hstep' hrb.1, hrb.2⟩ hK hKb
  | peel =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hΓ := hσ.plain.wf
          have hJ := Joinable.admissible hΓ
          cases hr with
          | app he hp hQ hq =>
              cases he with
              | ret hw =>
                  rcases VwTy.canon_all hΓ hw with
                    ⟨p', l, D, e, _⟩ | ⟨c', d', w', S₁, e, hw', hc⟩
                  · cases e
                  · cases e
                    obtain ⟨S₂, T₂, hS, hcc, hd⟩ := hc.inv_all_gen hJ
                    have hd' := hd.subst_arg hJ.refl hQ
                    rw [hq] at hd'
                    -- backing: the argument is cast by the domain coercion of the wrapper, and
                    -- its codomain coercion is instantiated at the backed argument
                    exact .intro hσ
                      (.app (.ret (hw'.conv hΓ (Conv.symm hJ hS))) hp (.cast hQ hcc) hq)
                      ⟨hrb.1.2, hrb.2, hrb.1.1.1⟩
                      (.co hd' hK)
                      ⟨backed_esubst_co _ (SealSub.one_lift _ hrb.2) hrb.1.1.2, hKb⟩
  | peelR =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hΓ := hσ.plain.wf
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
                      ⟨hrb.1.2, hrb.2, hrb.1.1.1⟩
                      (.co hd' hK)
                      ⟨backed_esubst_co _ (SealSub.one_lift _ hrb.2) hrb.1.1.2, hKb⟩
  | opn hlk hlam =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hΓ := hσ.plain.wf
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
                    have hs' := (lsteps_iff_src hσ.plain).2 hlk
                    obtain ⟨T₀, D', hv, hl', hco⟩ := hlam.typed hσ.plain
                    obtain ⟨e₁, e₂⟩ := Reaches.unique hΓ ⟨hs, hl⟩ ⟨hs', hl'⟩
                    subst e₁
                    subst e₂
                    cases hco with
                    | some hcc =>
                        -- the raw closure at its own type, under the fetched coercion; the
                        -- coercion is backed because the stored field is (`LamAt.backed`)
                        exact .intro hσ
                          (.appR (.app (.ret (.raw hs' hlam hv (ResStar.rfl' hΓ _)))
                            (.conv hcc (Conv.refl hJ _) (Conv.symm hJ hconv))) rfl hQ hq)
                          ⟨⟨trivial, (LamAt.backed hσ hlam).2 _ rfl⟩, hrb.2⟩ hK hKb
                  · cases e

/-- **Real steps keep the invariant**; the answer type is renamed with the store. -/
theorem RStep.preservation {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {ρ : Rename s s'} {A : Ty s}
    (h : Ok c A) (hs : RStep c c' ρ) : Ok c' (A.rename ρ) := by
  cases hs with
  | letVal =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hJ := Joinable.admissible hσ.plain.wf
          cases hr with
          | tm ht =>
              cases ht with
              | val hv hc =>
                  cases hK with
                  | lett h₀ hu hK' =>
                      -- the store grows by the value at its exact type, without seals; the
                      -- body is narrowed through the coercion; the rest is weakened
                      have hc' := CTy.conv hc (Conv.refl hJ _) h₀
                      exact .intro (.cons hσ hv (entryOk_unsealed hrb.1))
                        (.tm (hu.narrow (CoPDotStore.Joinable.lift_le _ _) hc'))
                        (tmBacked_esubst _ (sealSub_narrow_lift _ hrb.2) hKb.1)
                        (hK'.weaken _) (hKb.2.weaken _)
  | letValS =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hJ := Joinable.admissible hσ.plain.wf
          cases hr with
          | tm ht =>
              obtain ⟨hv, hM, hQ, hq⟩ := valS_inv ht
              cases hK with
              | lett h₀ hu hK' =>
                  -- the store entry is derived from the admissible literal term
                  -- (`alloc_term`): it keeps the metadata of the whole tree, and its own
                  -- definitions and seal coercions are backed by the table collected from
                  -- them.  The frame's body was backed with the binder unsealed; it gets the
                  -- certificate of the literal for its variable and is transported to the
                  -- extended table (`alloc_frame`).  The frame may expect a type convertible
                  -- to the type of the certificate: the conversion is weakened and applied
                  -- to the certificate
                  have ht' : TTy (Joinable _) _ (.valS _ _ _ _) _ :=
                    .valS hv hM (.conv hQ h₀.weaken) hq
                  obtain ⟨hσ', hu', hub'⟩ := hσ.alloc_frame ht' hrb hu hKb.1
                  exact .intro hσ' (.tm hu') hub' (hK'.weaken _) (hKb.2.weaken _)
  | letS =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          cases hr with
          | tm ht =>
              -- the direct `let`: the body was backed with the collected table of the literal
              -- tree at the binder
              obtain ⟨hσ', hu', hub'⟩ := hσ.alloc_let ht hrb
              exact .intro hσ' (.tm hu') hub' (hK.weaken _) (hKb.weaken _)
  | letPath =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hJ := Joinable.admissible hσ.plain.wf
          cases hr with
          | tm ht =>
              cases ht with
              | path hP hp =>
                  cases hK with
                  | lett h₀ hu hK' =>
                      have hu' := hu.subst_arg hJ.refl (PTy.conv hP h₀)
                      rw [Ty.weaken_substPath] at hu'
                      rw [Ty.rename_id]
                      exact .intro hσ (.tm hu') (tmBacked_subst_arg hKb.1 hrb) hK' hKb.2
  | app hlk hlam =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hΓ := hσ.plain.wf
          cases hr with
          | app he hp hQ hq =>
              cases he with
              | ret hw =>
                  rcases VwTy.canon_all hΓ hw with
                    ⟨p'', l₀, D, e, hs, hl, hconv⟩ | ⟨c', d', w', S₁, e, _⟩
                  · cases e
                    have hp' : _ = _ := hp
                    subst hp'
                    have hs' := (lsteps_iff_src hσ.plain).2 hlk
                    obtain ⟨T₀, D', hv, hl', hco⟩ := hlam.typed hσ.plain
                    obtain ⟨e₁, e₂⟩ := Reaches.unique hΓ ⟨hs, hl⟩ ⟨hs', hl'⟩
                    subst e₁
                    subst e₂
                    cases hco with
                    | none =>
                        rw [Ty.rename_id]
                        exact beta_ok hσ hv hconv hQ hq hK (LamAt.backed hσ hlam).1 hrb.2 hKb
                  · cases e
  | appFld hlk hlam =>
      cases h with
      | intro hσ hr hrb hK hKb =>
          have hΓ := hσ.plain.wf
          cases hr with
          | appR he hp hQ hq =>
              cases he with
              | ret hw =>
                  rcases VwTyR.canon_all hΓ hw with
                    ⟨p'', l₀, S₁, t₁, c₁, T₀, e, hs, hlam₀, hv, hconv⟩ | ⟨c', d', w', S₁, e, _⟩
                  · cases e
                    have hp' : _ = _ := hp
                    subst hp'
                    have hs' := (lsteps_iff_src hσ.plain).2 hlk
                    obtain ⟨_, D₀, _, hl₀, _⟩ := hlam₀.typed hσ.plain
                    obtain ⟨_, D', _, hl', _⟩ := hlam.typed hσ.plain
                    obtain ⟨e₁, _⟩ := Reaches.unique hΓ ⟨hs, hl₀⟩ ⟨hs', hl'⟩
                    subst e₁
                    obtain ⟨rfl, rfl, _⟩ := hlam₀.unique hlam
                    rw [Ty.rename_id]
                    exact beta_ok hσ hv hconv hQ hq hK (LamAt.backed hσ hlam).1 hrb.2 hKb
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

/-- **A configuration that satisfies the invariant is final or takes a step.** -/
theorem Ok.progress {s : Sig} {c : Cfg s} {A : Ty s} (h : Ok c A) :
    Final c ∨ ∃ (s' : Sig) (c' : Cfg s') (ρ : Rename s s'), MStep c c' ρ := by
  cases h with
  | intro hσ hr hrb hK hKb =>
      have hΓ := hσ.plain.wf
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
          | valS T' ds M c =>
              cases hK with
              | nil _ => exact .inl .valS
              | lett _ _ _ => exact .inr ⟨_, _, _, .real .letValS⟩
              | co _ _ => exact .inr ⟨_, _, _, .adm .coValS⟩
          | app p P q Q => exact .inr ⟨_, _, _, .adm .focus⟩
          | lett t u =>
              -- a direct `let` of a sealed literal allocates; any other `let` is focused
              cases t with
              | valS T' ds M c => exact .inr ⟨_, _, _, .real .letS⟩
              | path _ _ => exact .inr ⟨_, _, _, .adm (.lett trivial)⟩
              | val _ _ => exact .inr ⟨_, _, _, .adm (.lett trivial)⟩
              | app _ _ _ _ => exact .inr ⟨_, _, _, .adm (.lett trivial)⟩
              | lett _ _ => exact .inr ⟨_, _, _, .adm (.lett trivial)⟩
              | cast _ _ => exact .inr ⟨_, _, _, .adm (.lett trivial)⟩
          | cast t c => exact .inr ⟨_, _, _, .adm .cast⟩
      | app he hp hQ hq =>
          rcases he.progress hΓ hrb.1 with ⟨w, e⟩ | ⟨e', hstep⟩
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
                  obtain ⟨S₀, t, oc, hlam⟩ := hl.lam hσ.plain
                  have hlk := hs.src hσ.plain
                  cases oc with
                  | none => exact .inr ⟨_, _, _, .real (.app hlk hlam)⟩
                  | some c => exact .inr ⟨_, _, _, .adm (.opn hlk hlam)⟩
                · subst e
                  exact .inr ⟨_, _, _, .adm .peel⟩
          · -- the evidence step of the typed head is a runtime step of the store
            exact .inr ⟨_, _, _, .adm (.ev ((SStep.iff_step hσ).2 hstep))⟩
      | appR he hp hQ hq =>
          rcases he.progress hΓ hrb.1 with ⟨w, e⟩ | ⟨e', hstep⟩
          · subst e
            cases he with
            | ret hw =>
                rcases VwTyR.canon_all hΓ hw with
                  ⟨p', l, S₀, t, c₀, T₀, e, hs, hlam, _⟩ | ⟨c', d', w', S₁, e, _⟩
                · subst e
                  have hp' : _ = _ := hp
                  subst hp'
                  exact .inr ⟨_, _, _, .real (.appFld (hs.src hσ.plain) hlam)⟩
                · subst e
                  exact .inr ⟨_, _, _, .adm .peelR⟩
          · exact .inr ⟨_, _, _, .adm (.evR ((SStep.iff_step hσ).2 hstep))⟩

/-! ## Initialization and safety -/

/-- The initial configuration of a closed term. -/
def Cfg.init (t : ATm []) : Cfg [] := ⟨.nil, [], .tm t⟩

/-- **Every closed admissible term**, at the relation "equality" and the empty seal table, starts
in a configuration that satisfies the invariant at its type. -/
theorem Ok.init {t : ATm []} {A : Ty []} (h : Adm (Eq : PRel []) .nil SealTab.empty t A) :
    Ok (Cfg.init t) A := by
  have hσ : NStoreTy NStore.nil Ctx.nil := .nil
  have hJ := Joinable.admissible hσ.plain.wf
  refine .intro hσ (.tm (h.1.mono ?_)) h.2 (.nil (Conv.refl hJ A)) trivial
  intro p q e
  subst e
  exact hJ.refl p

/-- **Safety of the machine**: every configuration reachable from a closed admissible term is
final or takes a step. -/
theorem safety {t : ATm []} {A : Ty []} (h : Adm (Eq : PRel []) .nil SealTab.empty t A)
    {s : Sig} {c : Cfg s} {ρ : Rename [] s} (hs : MSteps (Cfg.init t) c ρ) :
    Final c ∨ ∃ (s' : Sig) (c' : Cfg s') (ρ' : Rename s s'), MStep c c' ρ' :=
  (hs.preservation (Ok.init h)).progress

/-- The same, with the invariant of the reached configuration at the transported answer type. -/
theorem reach_ok {t : ATm []} {A : Ty []} (h : Adm (Eq : PRel []) .nil SealTab.empty t A)
    {s : Sig} {c : Cfg s} {ρ : Rename [] s} (hs : MSteps (Cfg.init t) c ρ) :
    Ok c (A.rename ρ) :=
  hs.preservation (Ok.init h)

end CoPDotMach

import Coercions.Direct.Archive.CoPDotFix.Examples
import Coercions.Direct.Archive.CoPDotFix.FlatList

/-!
# Computable, Proved-Sound Runners for `PDot.Source` and `CoPDotFix`

Two total, constructive, fuel-bounded evaluators with machine-checked soundness theorems into the
operational semantics they mirror:

1. **`PDot.Source` runner (`CoPDotFix.Runner`)**:
   - `lstepPath?`, `LStep?`, `lookupVal?`, `pathSafeB` (closed lookup chains, handling cyclic
     aliases) with `LStep?_sound`, `LStep?_complete`, `lookupVal?_sound`, `pathSafeB_sound`;
   - `Red?`, `runL`, `stepsL`, `run`, `isNF`, `confB` with `Red?_sound`, `run_sound`, `isNF_sound`,
     `run_nf`.
2. **`CoPDotFix.Ev` runner**:
   - `PathCo.toEvG` (structural copy of `PathCo.toEv`, proved equal by `PathCo.toEvG_eq`);
   - `BOracle`, `Ctx.boracle` deciding `Ctx.oracle` (`Ctx.boracle_iff_typ`, `Ctx.boracle_iff_fld`);
   - `Ev.step?`, `Ev.run`, `Ev.steps` covering ALL rules of `CoPDotFix.Step` including native
     unions (`inl`, `inr`, `case`), union distributivity (`distL`, `distLPair`, `distLBoth`,
     `distLInl`, `distLInr`, `distLCtx`), `unfoldFree`, `mu`, `boxDown`, and `fix`, proved sound
     by `Ev.step?_sound`, `Ev.run_sound`, `Ev.run_sound_ctx`.
3. **Kernel-checked (`rfl` / `decide +kernel`) execution suite (`CoPDotFix.Runner.Traces`)**:
   - `Ev.run` on `Co.distL` + `Co.case` (both `.inl` and `.inr` branches);
   - `Ev.run` on `Co.mu` + `Co.unfoldFree` and the flat refinements of `FlatOption` and `FlatList`;
   - `Ev.run` on `SourceFix.ChurchBool.R_sub_zB_mod.elabCo` (Park induction `Co.fix`);
   - `Ev.run` on covariant cyclic `List` (`SubFix.elabCo` through `Co.fix`, `Co.boxDown`, `Co.inr`,
     `Co.case`);
   - `PDot.Source` runs to normal form + `PathSafe` for `SourceFix.ChurchBool.prog`,
     `SourceFix.FlatOption.prog`, `SourceFix.FlatList.prog`, `SourceFix.UnionDist.prog`, and `PDot.Source.Programs`
     benchmarks `E5`, `E7`, `E8`.
-/

namespace CoPDotFix.Runner

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Tm Val Def Defs Rhs Store Conf LStep Lookups Red Reds NormForm PathSafe)

/-! ## 1. `PDot.Source`: lookup and path safety -/

/-- One lookup step from `defp p`, computing `LStep`. -/
def lstepPath? (γ : Store s) : Path s → Option (Rhs s)
  | .var x => some (.defv (γ.get x))
  | .sel p a =>
      match lstepPath? γ p with
      | some (.defp q) => some (.defp (q.sel a))
      | some (.defv (.new _ ds)) =>
          match ds.get a with
          | some (.trm b r) => if b = a then some (r.substPath p) else none
          | _ => none
      | _ => none

/-- One lookup step `γ ⊢ r ⤳ r'`, computed. -/
def LStep? (γ : Store s) : Rhs s → Option (Rhs s)
  | .defp p => lstepPath? γ p
  | .defv _ => none

theorem lstepPath?_sound {γ : Store s} :
    ∀ {p : Path s} {r : Rhs s}, lstepPath? γ p = some r → LStep γ (.defp p) r
  | .var x, r, h => by
      simp only [lstepPath?, Option.some.injEq] at h
      subst h; exact .lookup_var
  | .sel p a, r, h => by
      simp only [lstepPath?] at h
      cases hp : lstepPath? γ p with
      | none => rw [hp] at h; cases h
      | some r0 =>
          rw [hp] at h
          have ih := lstepPath?_sound hp
          cases r0 with
          | defp q =>
              simp only [Option.some.injEq] at h
              subst h; exact .lookup_sel_p ih
          | defv v =>
              cases v with
              | lam _ _ => cases h
              | new T ds =>
                  simp only at h
                  cases hg : ds.get a with
                  | none => rw [hg] at h; cases h
                  | some d =>
                      rw [hg] at h
                      cases d with
                      | typ _ _ => cases h
                      | trm b r1 =>
                          simp only at h
                          by_cases hb : b = a
                          · subst hb
                            rw [if_pos rfl] at h
                            simp only [Option.some.injEq] at h
                            subst h
                            exact .lookup_sel_v ih hg
                          · rw [if_neg hb] at h; cases h

theorem LStep?_sound {γ : Store s} {r r' : Rhs s} (h : LStep? γ r = some r') : LStep γ r r' := by
  cases r with
  | defp p => exact lstepPath?_sound h
  | defv _ => cases h

theorem LStep?_complete {γ : Store s} {r r' : Rhs s} (h : LStep γ r r') : LStep? γ r = some r' := by
  induction h with
  | lookup_var => rfl
  | lookup_sel_p _ ih =>
      simp only [LStep?, lstepPath?] at ih ⊢
      rw [ih]
  | @lookup_sel_v p T ds a r _ hg ih =>
      simp only [LStep?, lstepPath?] at ih ⊢
      rw [ih]
      simp only [hg, ↓reduceIte]

theorem LStep?_none {γ : Store s} {r r' : Rhs s} (h : LStep? γ r = none) : ¬ LStep γ r r' :=
  fun hs => by rw [LStep?_complete hs] at h; cases h

/-- Follow lookups from `r` for at most `n` steps, to a value. -/
def lookupVal? (γ : Store s) : Nat → Rhs s → Option (Val s)
  | _, .defv v => some v
  | 0, .defp _ => none
  | n+1, .defp p =>
      match lstepPath? γ p with
      | some r' => lookupVal? γ n r'
      | none => none

theorem lookupVal?_sound {γ : Store s} :
    ∀ {n : Nat} {r : Rhs s} {v : Val s}, lookupVal? γ n r = some v → Lookups γ r (.defv v)
  | n, .defv v, v', h => by
      cases n <;> simp only [lookupVal?, Option.some.injEq] at h <;> (subst h; exact .refl)
  | 0, .defp _, _, h => by cases h
  | n+1, .defp p, v, h => by
      simp only [lookupVal?] at h
      cases hp : lstepPath? γ p with
      | none => rw [hp] at h; cases h
      | some r' =>
          rw [hp] at h
          exact .step (lstepPath?_sound hp) (lookupVal?_sound h)

/-- Membership in a list of right-hand sides, as a `Bool`. -/
def memB (r : Rhs s) : List (Rhs s) → Bool
  | [] => false
  | r' :: rs => decide (r = r') || memB r rs

theorem memB_sound {r : Rhs s} : ∀ {rs : List (Rhs s)}, memB r rs = true → r ∈ rs
  | [], h => by cases h
  | r' :: rs, h => by
      simp only [memB, Bool.or_eq_true, decide_eq_true_eq] at h
      cases h with
      | inl e => subst e; exact List.Mem.head _
      | inr h => exact List.Mem.tail _ (memB_sound h)

/-- Every entry of `rs` is a value or steps to an entry of `S`. -/
def closedB (γ : Store s) (S : List (Rhs s)) : List (Rhs s) → Bool
  | [] => true
  | .defv _ :: rs => closedB γ S rs
  | .defp p :: rs =>
      (match lstepPath? γ p with
       | some r' => memB r' S
       | none => false) && closedB γ S rs

theorem closedB_sound {γ : Store s} {S : List (Rhs s)} :
    ∀ {rs : List (Rhs s)}, closedB γ S rs = true → ∀ r, r ∈ rs →
      (∃ v, r = .defv v) ∨ ∃ r', LStep γ r r' ∧ r' ∈ S
  | [], _, _, hm => nomatch hm
  | .defv v :: rs, h, r, hm => by
      simp only [closedB] at h
      cases hm with
      | head => exact .inl ⟨v, rfl⟩
      | tail _ hm => exact closedB_sound h r hm
  | .defp p :: rs, h, r, hm => by
      simp only [closedB, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      cases hm with
      | head =>
          cases hp : lstepPath? γ p with
          | none => rw [hp] at h1; cases h1
          | some r' =>
              rw [hp] at h1
              exact .inr ⟨r', lstepPath?_sound hp, memB_sound h1⟩
      | tail _ hm => exact closedB_sound h2 r hm

/-- The lookup chain from `r`, at most `n + 1` entries. -/
def chain (γ : Store s) : Nat → Rhs s → List (Rhs s)
  | 0, r => [r]
  | n+1, r =>
      match LStep? γ r with
      | some r' => r :: chain γ n r'
      | none => [r]

theorem chain_head (γ : Store s) : ∀ (n : Nat) (r : Rhs s), r ∈ chain γ n r
  | 0, _ => List.Mem.head _
  | n+1, r => by
      simp only [chain]
      cases LStep? γ r <;> exact List.Mem.head _

/-- The lookup chain from `defp p` (fuel `n`) is closed under lookup and every entry is a value
or steps (covers both acyclic paths and cyclic alias chains). -/
def pathSafeB (γ : Store s) (n : Nat) (p : Path s) : Bool :=
  let S := chain γ n (.defp p)
  closedB γ S S

theorem closed_lookups {γ : Store s} {S : List (Rhs s)}
    (hS : ∀ r, r ∈ S → (∃ v, r = .defv v) ∨ ∃ r', LStep γ r r' ∧ r' ∈ S) :
    ∀ {r r' : Rhs s}, Lookups γ r r' → r ∈ S → r' ∈ S := by
  intro r r' h
  induction h with
  | refl => exact id
  | step hst _ ih =>
      intro hm
      rcases hS _ hm with ⟨v, rfl⟩ | ⟨r2, hst2, hm2⟩
      · exact absurd hst PDot.Source.LStep.irred
      · exact ih (PDot.Source.LStep.det hst hst2 ▸ hm2)

theorem pathSafeB_sound {γ : Store s} {n : Nat} {p : Path s} (h : pathSafeB γ n p = true) :
    PathSafe γ p := by
  have hS := closedB_sound h
  intro r hl
  have hm := closed_lookups hS hl (chain_head γ n _)
  rcases hS r hm with hv | ⟨r', hst, _⟩
  · exact .inl hv
  · exact .inr ⟨r', hst⟩

/-! ## 2. `PDot.Source`: reduction -/

/-- One reduction step from `⟨s, γ, t⟩`, with its store renaming. `lf` is lookup fuel. -/
def redTm? (lf : Nat) : {s : Sig} → Store s → Tm s → Option (Σ c' : Conf, Rename s c'.s)
  | s, γ, .app q p =>
      match lookupVal? γ lf (.defp q) with
      | some (.lam _ t) => some ⟨⟨s, γ, t.substPath p⟩, Rename.id⟩
      | _ => none
  | s, γ, .lett (.val v) t => some ⟨⟨(s,x), γ.cons v, t⟩, Rename.succ⟩
  | s, γ, .lett (.path p) t => some ⟨⟨s, γ, t.substPath p⟩, Rename.id⟩
  | _, γ, .lett (.app q p) t =>
      match redTm? lf γ (.app q p) with
      | some ⟨c', ρ⟩ => some ⟨⟨c'.s, c'.store, .lett c'.tm (t.rename ρ.lift)⟩, ρ⟩
      | none => none
  | _, γ, .lett (.lett t₁ t₂) t =>
      match redTm? lf γ (.lett t₁ t₂) with
      | some ⟨c', ρ⟩ => some ⟨⟨c'.s, c'.store, .lett c'.tm (t.rename ρ.lift)⟩, ρ⟩
      | none => none
  | _, _, .val _ => none
  | _, _, .path _ => none

/-- One reduction step `c ⟼[ρ] c'`, computed, with lookup fuel `lf`. -/
def Red? (lf : Nat) (c : Conf) : Option (Σ c' : Conf, Rename c.s c'.s) :=
  redTm? lf c.store c.tm

theorem redTm?_sound {lf : Nat} :
    ∀ {s : Sig} {γ : Store s} {t : Tm s} {c' : Conf} {ρ : Rename s c'.s},
      redTm? lf γ t = some ⟨c', ρ⟩ → Red ⟨s, γ, t⟩ c' ρ
  | s, γ, .app q p, c', ρ, h => by
      simp only [redTm?] at h
      cases hl : lookupVal? γ lf (.defp q) with
      | none => rw [hl] at h; cases h
      | some v =>
          rw [hl] at h
          cases v with
          | new _ _ => cases h
          | lam T t =>
              simp only [Option.some.injEq] at h
              cases h
              exact .red_app (lookupVal?_sound hl)
  | s, γ, .lett (.val v) t, c', ρ, h => by
      simp only [redTm?, Option.some.injEq] at h
      cases h; exact .red_let_val
  | s, γ, .lett (.path p) t, c', ρ, h => by
      simp only [redTm?, Option.some.injEq] at h
      cases h; exact .red_let_path
  | s, γ, .lett (.app q p) t, c', ρ, h => by
      rw [redTm?] at h
      cases hr : redTm? lf γ (.app q p) with
      | none => rw [hr] at h; cases h
      | some r =>
          obtain ⟨c0, ρ0⟩ := r
          rw [hr] at h
          simp only [Option.some.injEq] at h
          cases h
          have ih := redTm?_sound hr
          obtain ⟨s0, γ0, t0⟩ := c0
          exact .red_let_tgt ih
  | s, γ, .lett (.lett t₁ t₂) t, c', ρ, h => by
      rw [redTm?] at h
      cases hr : redTm? lf γ (.lett t₁ t₂) with
      | none => rw [hr] at h; cases h
      | some r =>
          obtain ⟨c0, ρ0⟩ := r
          rw [hr] at h
          simp only [Option.some.injEq] at h
          cases h
          have ih := redTm?_sound hr
          obtain ⟨s0, γ0, t0⟩ := c0
          exact .red_let_tgt ih
  | _, _, .val _, _, _, h => by cases h
  | _, _, .path _, _, _, h => by cases h

theorem Red?_sound {lf : Nat} {c c' : Conf} {ρ : Rename c.s c'.s}
    (h : Red? lf c = some ⟨c', ρ⟩) : Red c c' ρ := by
  obtain ⟨s, γ, t⟩ := c
  exact redTm?_sound h

theorem Red?_step {lf : Nat} {c : Conf} {r : Σ c' : Conf, Rename c.s c'.s}
    (h : Red? lf c = some r) : PDot.Source.Step c r.1 := by
  obtain ⟨c', ρ⟩ := r
  exact ⟨ρ, Red?_sound h⟩

/-- Iterate `Red?` at most `n` times, with lookup fuel `lf`. -/
def runL (lf : Nat) : Nat → Conf → Conf
  | 0, c => c
  | n+1, c =>
      match Red? lf c with
      | some r => runL lf n r.1
      | none => c

/-- The number of steps `runL` takes. -/
def stepsL (lf : Nat) : Nat → Conf → Nat
  | 0, _ => 0
  | n+1, c =>
      match Red? lf c with
      | some r => stepsL lf n r.1 + 1
      | none => 0

/-- Iterate `Red?` at most `n` times, with lookup fuel `n`. -/
def run (n : Nat) (c : Conf) : Conf := runL n n c

theorem runL_sound (lf : Nat) : ∀ (n : Nat) (c : Conf), Reds c (runL lf n c)
  | 0, _ => .refl
  | n+1, c => by
      simp only [runL]
      cases h : Red? lf c with
      | none => exact .refl
      | some r => exact .step (Red?_step h) (runL_sound lf n r.1)

theorem run_sound (n : Nat) (c : Conf) : Reds c (run n c) := runL_sound n n c

/-- The configuration's term is a path or a value. -/
def isNF (c : Conf) : Bool :=
  match c.tm with
  | .path _ => true
  | .val _ => true
  | _ => false

theorem isNF_sound {c : Conf} (h : isNF c = true) : NormForm c.tm := by
  obtain ⟨s, γ, t⟩ := c
  cases t with
  | path p => exact .nf_path
  | val v => exact .nf_val
  | app _ _ => cases h
  | lett _ _ => cases h

/-- Whether a configuration is a value or a lookup-safe path (fuel `n`). -/
def isSafeNF (n : Nat) (c : Conf) : Bool :=
  match c.tm with
  | .val _ => true
  | .path p => pathSafeB c.store n p
  | _ => false

theorem isSafeNF_sound {n : Nat} {c : Conf} (h : isSafeNF n c = true) :
    (∃ v, c.tm = .val v) ∨ (∃ p, c.tm = .path p ∧ PathSafe c.store p) := by
  obtain ⟨s, γ, t⟩ := c
  cases t with
  | val v => exact .inl ⟨v, rfl⟩
  | path p => exact .inr ⟨p, rfl, pathSafeB_sound h⟩
  | app _ _ => cases h
  | lett _ _ => cases h

/-- A normal form is reached: `run n c` is a normal form of `c`. -/
theorem run_nf {n : Nat} {c : Conf} (h : isNF (run n c) = true) :
    ∃ c', Reds c c' ∧ NormForm c'.tm :=
  ⟨run n c, run_sound n c, isNF_sound h⟩

/-- A safe normal form (value or lookup-safe path) is reached by `run n c`. -/
theorem run_safe_nf {n : Nat} {c : Conf} (h : isSafeNF n (run n c) = true) :
    ∃ c', Reds c c' ∧ ((∃ v, c'.tm = .val v) ∨ (∃ p, c'.tm = .path p ∧ PathSafe c'.store p)) :=
  ⟨run n c, run_sound n c, isSafeNF_sound h⟩

end CoPDotFix.Runner

/-! ## 3. `CoPDotFix`: the evaluation machine `Ev` (with unions, `distL`, `unfoldFree`) -/

namespace CoPDotFix

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

/-- Structural copy of `PathCo.toEv` (which uses well-founded recursion because `n` is fixed to `0`),
enabling fast kernel reduction (`rfl` / `decide +kernel`). -/
def PathCo.toEvG : (P : PathCo s n) → n = 0 → Ev s
  | .var x, _ => .ret (.bare (.var x))
  | .sel P a, h => .proj (PathCo.toEvG P h) a
  | .fldI p a Q, h => .fldI p a (PathCo.toEvG Q h)
  | .sngl P Q, h => .sngl (PathCo.toEvG P h) (PathCo.toEvG Q h)
  | .selS P a _, h => .selS (PathCo.toEvG P h) a
  | .both P Q, h => .both (PathCo.toEvG P h) (PathCo.toEvG Q h)
  | .cast P c, h => .app (PathCo.toEvG P h) (h ▸ c)
termination_by structural P => P

theorem PathCo.toEvG_eq : ∀ (P : PathCo s 0), P.toEvG rfl = P.toEv
  | .var x => by simp only [PathCo.toEvG, PathCo.toEv]
  | .sel P a => by simp only [PathCo.toEvG, PathCo.toEv, PathCo.toEvG_eq P]
  | .fldI p a Q => by simp only [PathCo.toEvG, PathCo.toEv, PathCo.toEvG_eq Q]
  | .sngl P Q => by simp only [PathCo.toEvG, PathCo.toEv, PathCo.toEvG_eq P, PathCo.toEvG_eq Q]
  | .selS P a _ => by simp only [PathCo.toEvG, PathCo.toEv, PathCo.toEvG_eq P]
  | .both P Q => by simp only [PathCo.toEvG, PathCo.toEv, PathCo.toEvG_eq P, PathCo.toEvG_eq Q]
  | .cast P c => by simp only [PathCo.toEvG, PathCo.toEv, PathCo.toEvG_eq P]

/-- A store oracle as two `Bool` functions. -/
structure BOracle (s : Sig) where
  dTyp : Path s → Label → Bool
  dFld : Path s → Label → Bool

/-- Soundness of a `Bool` oracle against a `Prop` oracle. -/
def BOracle.Sound (B : BOracle s) (O : StoreOracle s) : Prop :=
  (∀ r A, B.dTyp r A = true → O.D_typ r A) ∧ (∀ r a, B.dFld r a = true → O.D_fld r a)

/-- Decision procedure for `Ctx.oracle Γ`. -/
def Ctx.boracle (Γ : Ctx s) : BOracle s where
  dTyp r A :=
    match Γ.nodeTy r with
    | some (.mu T0) => (member T0 A).isSome
    | _ => false
  dFld r a :=
    match Γ.nodeTy r with
    | some (.mu T0) => (fieldMember (T0.substPath r) a).isSome
    | _ => false

theorem Ctx.boracle_iff_typ (Γ : Ctx s) (r : Path s) (A : Label) :
    Γ.boracle.dTyp r A = true ↔ Γ.oracle.D_typ r A := by
  simp only [Ctx.boracle, Ctx.oracle]
  cases hn : Γ.nodeTy r with
  | none =>
      exact ⟨fun h => (by cases h), fun ⟨_, _, h, _⟩ => (by cases h)⟩
  | some U =>
      cases U with
      | mu T0 =>
          simp only
          cases hm : member T0 A with
          | none =>
              refine ⟨fun h => (by cases h), fun ⟨T1, U1, h1, h2⟩ => ?_⟩
              cases h1; rw [hm] at h2; cases h2
          | some U1 => exact ⟨fun _ => ⟨T0, U1, rfl, hm⟩, fun _ => rfl⟩
      | top | bot | rcd _ | and _ _ | or _ _ | sel _ _ | all _ _ | sngl _ =>
          exact ⟨fun h => (by cases h), fun ⟨_, _, h, _⟩ => (by cases h)⟩

theorem Ctx.boracle_iff_fld (Γ : Ctx s) (r : Path s) (a : Label) :
    Γ.boracle.dFld r a = true ↔ Γ.oracle.D_fld r a := by
  simp only [Ctx.boracle, Ctx.oracle]
  cases hn : Γ.nodeTy r with
  | none =>
      exact ⟨fun h => (by cases h), fun ⟨_, _, h, _⟩ => (by cases h)⟩
  | some U =>
      cases U with
      | mu T0 =>
          simp only
          cases hm : fieldMember (T0.substPath r) a with
          | none =>
              refine ⟨fun h => (by cases h), fun ⟨T1, U1, h1, h2⟩ => ?_⟩
              cases h1; rw [hm] at h2; cases h2
          | some U1 => exact ⟨fun _ => ⟨T0, U1, rfl, hm⟩, fun _ => rfl⟩
      | top | bot | rcd _ | and _ _ | or _ _ | sel _ _ | all _ _ | sngl _ =>
          exact ⟨fun h => (by cases h), fun ⟨_, _, h, _⟩ => (by cases h)⟩

theorem Ctx.boracle_sound (Γ : Ctx s) : Γ.boracle.Sound Γ.oracle :=
  ⟨fun r A => (Γ.boracle_iff_typ r A).mp, fun r a => (Γ.boracle_iff_fld r a).mp⟩

/-- `View.notPair`, as a `Bool`. -/
def View.notPairB : View s → Bool
  | .wrap (.pair _ _) _ => false
  | .both _ _ => false
  | _ => true

theorem View.notPairB_sound : ∀ {w : View s}, w.notPairB = true → w.notPair
  | .bare _, _ => trivial
  | .wrap (.fld _ _) _, _ => trivial
  | .wrap (.typ _ _ _) _, _ => trivial
  | .wrap (.all _ _) _, _ => trivial
  | .wrap (.inl _) _, _ => trivial
  | .wrap (.inr _) _, _ => trivial
  | .wrap (.sealed _ _ _) _, _ => trivial
  | .fldI _ _ _, _ => trivial
  | .wrap (.pair _ _) _, h => by cases h
  | .both _ _, h => by cases h

/-- Whether an evaluation state is a value `Ev.ret`. -/
def Ev.ret? : Ev s → Option (View s)
  | .ret w => some w
  | _ => none

theorem Ev.ret?_some : ∀ {e : Ev s} {w : View s}, e.ret? = some w → e = .ret w
  | .ret _, _, h => by cases h; rfl
  | .app _ _, _, h | .proj _ _, _, h | .fldI _ _ _, _, h | .sngl _ _, _, h | .selS _ _, _, h
  | .both _ _, _, h | .up _ _ _, _, h | .down _ _ _, _, h | .box _ _ _ _, _, h
  | .conv _ _, _, h | .distL _ _, _, h =>
      by cases h

/-- Head rules of `.app (.ret w) c` (covering unions, `distL`, `unfoldFree`, `mu`, `fix`). -/
def stepApp (w : View s) : Co s 0 → Option (Ev s)
  | .id => some (.ret w)
  | .top => some (.ret (.bare w.loc))
  | .unfold => some (.ret w)
  | .unfoldFree => some (.ret w)
  | .fold => some (.ret w)
  | .seq c d => some (.app (.app (.ret w) c) d)
  | .andL c =>
      match w with
      | .wrap (.pair c1 _) w' => some (.app (.app (.ret w') c1) c)
      | .both w1 _ => some (.app (.ret w1) c)
      | w => if w.notPairB then some (.app (.ret w) c) else none
  | .andR c =>
      match w with
      | .wrap (.pair _ c2) w' => some (.app (.app (.ret w') c2) c)
      | .both _ w2 => some (.app (.ret w2) c)
      | w => if w.notPairB then some (.app (.ret w) c) else none
  | .pair c d => some (.ret (.wrap (.pair c d) w))
  | .inl c => some (.ret (.wrap (.inl c) w))
  | .inr c => some (.ret (.wrap (.inr c) w))
  | .case c1 c2 =>
      match w with
      | .wrap (.inl c) w' => some (.app (.app (.ret w') c) c1)
      | .wrap (.inr c) w' => some (.app (.app (.ret w') c) c2)
      | _ => none
  | .distL =>
      match w with
      | .wrap (.pair c1 c2) w' => some (.distL (.app (.ret w') c1) (.app (.ret w') c2))
      | .both w1 w2 => some (.distL (.ret w1) (.ret w2))
      | _ => none
  | .fld a c => some (.ret (.wrap (.fld a c) w))
  | .typ A c d => some (.ret (.wrap (.typ A c d) w))
  | .all c d => some (.ret (.wrap (.all c d) w))
  | .mu c =>
      if c.okRoots blockHere then some (.app (.app (.ret w) (c.psubst (PathSubst.one w.loc))) .fold)
      else none
  | .up P A => some (.up (.ret w) A (P.toEvG rfl))
  | .down P A => some (.down (.ret w) A (P.toEvG rfl))
  | .boxDown P A c => some (.box (.ret w) A c (P.toEvG rfl))
  | .convSel _ P _ _ _ => some (.conv (.ret w) (P.toEvG rfl))
  | .convSngl _ P _ _ => some (.conv (.ret w) (P.toEvG rfl))
  | .bot => none
  | .cvar _ => none
  | .fix c => if SpineSafe c then some (.app (.ret w) (c.subst0 (.fix c))) else none

theorem stepApp_sound {O : StoreOracle s} {w : View s} {e' : Ev s} :
    ∀ {c : Co s 0}, stepApp w c = some e' → Step O (.app (.ret w) c) e'
  | .id, h => by simp only [stepApp, Option.some.injEq] at h; subst h; exact .id
  | .top, h => by simp only [stepApp, Option.some.injEq] at h; subst h; exact .top
  | .unfold, h => by simp only [stepApp, Option.some.injEq] at h; subst h; exact .unfold
  | .unfoldFree, h => by simp only [stepApp, Option.some.injEq] at h; subst h; exact .unfoldFree
  | .fold, h => by simp only [stepApp, Option.some.injEq] at h; subst h; exact .fold
  | .seq _ _, h => by simp only [stepApp, Option.some.injEq] at h; subst h; exact .seq
  | .pair _ _, h => by simp only [stepApp, Option.some.injEq] at h; subst h; exact .pair
  | .inl _, h => by simp only [stepApp, Option.some.injEq] at h; subst h; exact .inl
  | .inr _, h => by simp only [stepApp, Option.some.injEq] at h; subst h; exact .inr
  | .case _ _, h => by
      simp only [stepApp] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact .caseInl
      · simp only [Option.some.injEq] at h; subst h; exact .caseInr
      · cases h
  | .distL, h => by
      simp only [stepApp] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact .distLPair
      · simp only [Option.some.injEq] at h; subst h; exact .distLBoth
      · cases h
  | .fld _ _, h => by simp only [stepApp, Option.some.injEq] at h; subst h; exact .fld
  | .typ _ _ _, h => by simp only [stepApp, Option.some.injEq] at h; subst h; exact .typ
  | .all _ _, h => by simp only [stepApp, Option.some.injEq] at h; subst h; exact .all
  | .up _ _, h => by
      simp only [stepApp, Option.some.injEq, PathCo.toEvG_eq] at h; subst h; exact .upStart
  | .down _ _, h => by
      simp only [stepApp, Option.some.injEq, PathCo.toEvG_eq] at h; subst h; exact .downStart
  | .boxDown _ _ _, h => by
      simp only [stepApp, Option.some.injEq, PathCo.toEvG_eq] at h; subst h; exact .boxStart
  | .convSel _ _ _ _ _, h => by
      simp only [stepApp, Option.some.injEq, PathCo.toEvG_eq] at h; subst h; exact .convSelStart
  | .convSngl _ _ _ _, h => by
      simp only [stepApp, Option.some.injEq, PathCo.toEvG_eq] at h; subst h; exact .convSnglStart
  | .bot, h => by cases h
  | .cvar _, h => by cases h
  | .mu c, h => by
      simp only [stepApp] at h
      cases hc : c.okRoots blockHere with
      | false => rw [hc] at h; cases h
      | true =>
          rw [hc, if_pos rfl, Option.some.injEq] at h; subst h
          exact .mu hc
  | .fix c, h => by
      simp only [stepApp] at h
      cases hc : SpineSafe c with
      | false => rw [hc] at h; cases h
      | true =>
          rw [hc, if_pos rfl, Option.some.injEq] at h; subst h
          exact .fix hc
  | .andL c, h => by
      simp only [stepApp] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact .andLPair
      · simp only [Option.some.injEq] at h; subst h; exact .andLBoth
      · cases hp : w.notPairB with
        | false => rw [hp] at h; cases h
        | true =>
            rw [hp, if_pos rfl, Option.some.injEq] at h; subst h
            exact .andLOther (View.notPairB_sound hp)
  | .andR c, h => by
      simp only [stepApp] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact .andRPair
      · simp only [Option.some.injEq] at h; subst h; exact .andRBoth
      · cases hp : w.notPairB with
        | false => rw [hp] at h; cases h
        | true =>
            rw [hp, if_pos rfl, Option.some.injEq] at h; subst h
            exact .andROther (View.notPairB_sound hp)

/-- Head rules of `.proj (.ret w) a`. -/
def stepProj (B : BOracle s) (a : Label) : View s → Option (Ev s)
  | .wrap (.fld a' c) w => if a' = a then some (.app (.proj (.ret w) a) c) else none
  | .fldI _ a' w => if a' = a then some (.ret w) else none
  | .bare p => if B.dFld p a then some (.ret (.bare (.sel p a))) else none
  | _ => none

theorem stepProj_sound {B : BOracle s} {O : StoreOracle s} (hB : B.Sound O) {a : Label}
    {e' : Ev s} : ∀ {w : View s}, stepProj B a w = some e' → Step O (.proj (.ret w) a) e'
  | .wrap (.fld a' c) w, h => by
      simp only [stepProj] at h
      by_cases ha : a' = a
      · subst ha; rw [if_pos rfl, Option.some.injEq] at h; subst h; exact .projFld
      · rw [if_neg ha] at h; cases h
  | .fldI p a' w, h => by
      simp only [stepProj] at h
      by_cases ha : a' = a
      · subst ha; rw [if_pos rfl, Option.some.injEq] at h; subst h; exact .projFldI
      · rw [if_neg ha] at h; cases h
  | .bare p, h => by
      simp only [stepProj] at h
      cases hd : B.dFld p a with
      | false => rw [hd] at h; cases h
      | true =>
          rw [hd, if_pos rfl, Option.some.injEq] at h; subst h
          exact .projObj (hB.2 p a hd)
  | .wrap (.typ _ _ _) _, h | .wrap (.all _ _) _, h | .wrap (.pair _ _) _, h
  | .wrap (.inl _) _, h | .wrap (.inr _) _, h
  | .wrap (.sealed _ _ _) _, h | .both _ _, h => by cases h

/-- Head rules of `.up (.ret w) A (.ret v)`. -/
def stepUp (B : BOracle s) (w : View s) (A : Label) : View s → Option (Ev s)
  | .bare y =>
      if B.dTyp y A then
        match w with
        | .wrap (.sealed y' A' c) w' =>
            if y' = y ∧ A' = A then some (.app (.ret w') c) else some (.ret w)
        | _ => some (.ret w)
      else none
  | .wrap (.typ A' _ d) w' => if A' = A then some (.app (.up (.ret w) A (.ret w')) d) else none
  | _ => none

theorem stepUp_sound {B : BOracle s} {O : StoreOracle s} (hB : B.Sound O) {w : View s}
    {A : Label} {e' : Ev s} : ∀ {v : View s}, stepUp B w A v = some e' →
      Step O (.up (.ret w) A (.ret v)) e'
  | .bare y, h => by
      simp only [stepUp] at h
      cases hd : B.dTyp y A with
      | false => rw [hd] at h; cases h
      | true =>
          rw [hd, if_pos rfl] at h
          have hO := hB.1 y A hd
          split at h
          · rename_i y' A' c w'
            by_cases he : y' = y ∧ A' = A
            · rw [if_pos he, Option.some.injEq] at h; subst h
              obtain ⟨rfl, rfl⟩ := he
              exact .upSeal hO
            · rw [if_neg he, Option.some.injEq] at h; subst h
              exact .upObj hO he
          · rename_i hw
            simp only [Option.some.injEq] at h; subst h
            refine .upObj hO ?_
            cases w with
            | wrap k w1 =>
                cases k with
                | sealed y' A' c => exact absurd rfl (hw y' A' c w1)
                | fld _ _ | typ _ _ _ | all _ _ | pair _ _ | inl _ | inr _ => trivial
            | bare _ | both _ _ | fldI _ _ _ => trivial
  | .wrap (.typ A' c d) w', h => by
      simp only [stepUp] at h
      by_cases ha : A' = A
      · subst ha; rw [if_pos rfl, Option.some.injEq] at h; subst h; exact .upTyp
      · rw [if_neg ha] at h; cases h
  | .wrap (.fld _ _) _, h | .wrap (.all _ _) _, h | .wrap (.pair _ _) _, h
  | .wrap (.inl _) _, h | .wrap (.inr _) _, h
  | .wrap (.sealed _ _ _) _, h | .both _ _, h | .fldI _ _ _, h => by cases h

/-- Head rules of `.down (.ret w) A (.ret v)`. -/
def stepDown (B : BOracle s) (w : View s) (A : Label) : View s → Option (Ev s)
  | .bare y => if B.dTyp y A then some (.ret w) else none
  | .wrap (.typ A' c _) w' => if A' = A then some (.down (.app (.ret w) c) A (.ret w')) else none
  | _ => none

theorem stepDown_sound {B : BOracle s} {O : StoreOracle s} (hB : B.Sound O) {w : View s}
    {A : Label} {e' : Ev s} : ∀ {v : View s}, stepDown B w A v = some e' →
      Step O (.down (.ret w) A (.ret v)) e'
  | .bare y, h => by
      simp only [stepDown] at h
      cases hd : B.dTyp y A with
      | false => rw [hd] at h; cases h
      | true =>
          rw [hd, if_pos rfl, Option.some.injEq] at h; subst h
          exact .downObj (hB.1 y A hd)
  | .wrap (.typ A' c d) w', h => by
      simp only [stepDown] at h
      by_cases ha : A' = A
      · subst ha; rw [if_pos rfl, Option.some.injEq] at h; subst h; exact .downTyp
      · rw [if_neg ha] at h; cases h
  | .wrap (.fld _ _) _, h | .wrap (.all _ _) _, h | .wrap (.pair _ _) _, h
  | .wrap (.inl _) _, h | .wrap (.inr _) _, h
  | .wrap (.sealed _ _ _) _, h | .both _ _, h | .fldI _ _ _, h => by cases h

/-- Head rules of `.box (.ret w) A c (.ret v)`. -/
def stepBox (B : BOracle s) (w : View s) (A : Label) (c : Co s 0) : View s → Option (Ev s)
  | .bare y => if B.dTyp y A then some (.ret (.wrap (.sealed y A c) w)) else none
  | .wrap (.typ A' c' _) w' => if A' = A then some (.box (.ret w) A (.seq c c') (.ret w')) else none
  | _ => none

theorem stepBox_sound {B : BOracle s} {O : StoreOracle s} (hB : B.Sound O) {w : View s}
    {A : Label} {c : Co s 0} {e' : Ev s} : ∀ {v : View s}, stepBox B w A c v = some e' →
      Step O (.box (.ret w) A c (.ret v)) e'
  | .bare y, h => by
      simp only [stepBox] at h
      cases hd : B.dTyp y A with
      | false => rw [hd] at h; cases h
      | true =>
          rw [hd, if_pos rfl, Option.some.injEq] at h; subst h
          exact .boxObj (hB.1 y A hd)
  | .wrap (.typ A' c' d) w', h => by
      simp only [stepBox] at h
      by_cases ha : A' = A
      · subst ha; rw [if_pos rfl, Option.some.injEq] at h; subst h; exact .boxTyp
      · rw [if_neg ha] at h; cases h
  | .wrap (.fld _ _) _, h | .wrap (.all _ _) _, h | .wrap (.pair _ _) _, h
  | .wrap (.inl _) _, h | .wrap (.inr _) _, h
  | .wrap (.sealed _ _ _) _, h | .both _ _, h | .fldI _ _ _, h => by cases h

/-- One step of `CoPDotFix.Step`, computed from a `Bool` oracle. -/
def Ev.step? (B : BOracle s) : Ev s → Option (Ev s)
  | .ret _ => none
  | .app e c =>
      match e.ret? with
      | some w => stepApp w c
      | none => (Ev.step? B e).map (.app · c)
  | .proj e a =>
      match e.ret? with
      | some w => stepProj B a w
      | none => (Ev.step? B e).map (.proj · a)
  | .fldI p a e =>
      match e.ret? with
      | some w => some (.ret (.fldI p a w))
      | none => (Ev.step? B e).map (.fldI p a ·)
  | .sngl e1 e2 =>
      match e1.ret? with
      | some (.bare _) => some e2
      | some _ => none
      | none => (Ev.step? B e1).map (.sngl · e2)
  | .selS e a =>
      match e.ret? with
      | some (.bare p) => some (.ret (.bare (.sel p a)))
      | some _ => none
      | none => (Ev.step? B e).map (.selS · a)
  | .both e1 e2 =>
      match e1.ret? with
      | some w1 =>
          match e2.ret? with
          | some w2 => some (.ret (.both w1 w2))
          | none => (Ev.step? B e2).map (.both (.ret w1) ·)
      | none => (Ev.step? B e1).map (.both · e2)
  | .up e A ev =>
      match e.ret? with
      | some w =>
          match ev.ret? with
          | some v => stepUp B w A v
          | none => (Ev.step? B ev).map (.up (.ret w) A ·)
      | none => (Ev.step? B e).map (.up · A ev)
  | .down e A ev =>
      match e.ret? with
      | some w =>
          match ev.ret? with
          | some v => stepDown B w A v
          | none => (Ev.step? B ev).map (.down (.ret w) A ·)
      | none => (Ev.step? B e).map (.down · A ev)
  | .box e A c ev =>
      match e.ret? with
      | some w =>
          match ev.ret? with
          | some v => stepBox B w A c v
          | none => (Ev.step? B ev).map (.box (.ret w) A c ·)
      | none => (Ev.step? B e).map (.box · A c ev)
  | .conv e ev =>
      match e.ret? with
      | some w =>
          match ev.ret? with
          | some (.bare _) => some (.ret w)
          | some _ => none
          | none => (Ev.step? B ev).map (.conv (.ret w) ·)
      | none => (Ev.step? B e).map (.conv · ev)
  | .distL e1 e2 =>
      match e1.ret? with
      | some (.wrap (.inl c) w1) => some (.app (.both (.app (.ret w1) c) e2) (.inl .id))
      | some (.wrap (.inr c) w1) => some (.app (.both (.app (.ret w1) c) e2) (.inr .id))
      | some _ => none
      | none => (Ev.step? B e1).map (.distL · e2)

theorem Ev.step?_sound {B : BOracle s} {O : StoreOracle s} (hB : B.Sound O) :
    ∀ {e e' : Ev s}, e.step? B = some e' → Step O e e'
  | .ret _, _, h => by cases h
  | .app e c, e', h => by
      simp only [Ev.step?] at h
      split at h
      · rename_i w hw; rw [Ev.ret?_some hw]; exact stepApp_sound h
      · obtain ⟨e1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .appCtx (Ev.step?_sound hB h1)
  | .proj e a, e', h => by
      simp only [Ev.step?] at h
      split at h
      · rename_i w hw; rw [Ev.ret?_some hw]; exact stepProj_sound hB h
      · obtain ⟨e1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .projCtx (Ev.step?_sound hB h1)
  | .fldI p a e, e', h => by
      simp only [Ev.step?] at h
      split at h
      · rename_i w hw; rw [Ev.ret?_some hw]
        simp only [Option.some.injEq] at h; subst h; exact .fldIDone
      · obtain ⟨e1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .fldICtx (Ev.step?_sound hB h1)
  | .sngl e1 e2, e', h => by
      simp only [Ev.step?] at h
      split at h
      · rename_i p hw; rw [Ev.ret?_some hw]
        simp only [Option.some.injEq] at h; subst h; exact .snglDone
      · cases h
      · obtain ⟨e1', h1, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .snglL (Ev.step?_sound hB h1)
  | .selS e a, e', h => by
      simp only [Ev.step?] at h
      split at h
      · rename_i p hw; rw [Ev.ret?_some hw]
        simp only [Option.some.injEq] at h; subst h; exact .selSDone
      · cases h
      · obtain ⟨e1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .selSCtx (Ev.step?_sound hB h1)
  | .both e1 e2, e', h => by
      simp only [Ev.step?] at h
      split at h
      · rename_i w1 hw1
        rw [Ev.ret?_some hw1]
        split at h
        · rename_i w2 hw2; rw [Ev.ret?_some hw2]
          simp only [Option.some.injEq] at h; subst h; exact .bothDone
        · obtain ⟨e2', h2, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .bothR (Ev.step?_sound hB h2)
      · obtain ⟨e1', h1, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .bothL (Ev.step?_sound hB h1)
  | .up e A ev, e', h => by
      simp only [Ev.step?] at h
      split at h
      · rename_i w hw
        rw [Ev.ret?_some hw]
        split at h
        · rename_i v hv; rw [Ev.ret?_some hv]; exact stepUp_sound hB h
        · obtain ⟨ev', h2, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .upEv (Ev.step?_sound hB h2)
      · obtain ⟨e1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .upSubj (Ev.step?_sound hB h1)
  | .down e A ev, e', h => by
      simp only [Ev.step?] at h
      split at h
      · rename_i w hw
        rw [Ev.ret?_some hw]
        split at h
        · rename_i v hv; rw [Ev.ret?_some hv]; exact stepDown_sound hB h
        · obtain ⟨ev', h2, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .downEv (Ev.step?_sound hB h2)
      · obtain ⟨e1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .downSubj (Ev.step?_sound hB h1)
  | .box e A c ev, e', h => by
      simp only [Ev.step?] at h
      split at h
      · rename_i w hw
        rw [Ev.ret?_some hw]
        split at h
        · rename_i v hv; rw [Ev.ret?_some hv]; exact stepBox_sound hB h
        · obtain ⟨ev', h2, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .boxEv (Ev.step?_sound hB h2)
      · obtain ⟨e1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .boxSubj (Ev.step?_sound hB h1)
  | .conv e ev, e', h => by
      simp only [Ev.step?] at h
      split at h
      · rename_i w hw
        rw [Ev.ret?_some hw]
        split at h
        · rename_i y hv; rw [Ev.ret?_some hv]
          simp only [Option.some.injEq] at h; subst h; exact .convDone
        · cases h
        · obtain ⟨ev', h2, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .convEv (Ev.step?_sound hB h2)
      · obtain ⟨e1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .convSubj (Ev.step?_sound hB h1)
  | .distL e1 e2, e', h => by
      simp only [Ev.step?] at h
      split at h
      · rename_i c w1 hw1; rw [Ev.ret?_some hw1]
        simp only [Option.some.injEq] at h; subst h; exact .distLInl
      · rename_i c w1 hw1; rw [Ev.ret?_some hw1]
        simp only [Option.some.injEq] at h; subst h; exact .distLInr
      · cases h
      · obtain ⟨e1', h1, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .distLCtx (Ev.step?_sound hB h1)

/-- Iterate `Ev.step?` at most `n` times. -/
def Ev.run (B : BOracle s) : Nat → Ev s → Ev s
  | 0, e => e
  | n+1, e =>
      match e.step? B with
      | some e' => Ev.run B n e'
      | none => e

/-- Number of steps taken by `Ev.run`. -/
def Ev.steps (B : BOracle s) : Nat → Ev s → Nat
  | 0, _ => 0
  | n+1, e =>
      match e.step? B with
      | some e' => Ev.steps B n e' + 1
      | none => 0

theorem Ev.run_sound {B : BOracle s} {O : StoreOracle s} (hB : B.Sound O) :
    ∀ (n : Nat) (e : Ev s), StepStar O e (e.run B n)
  | 0, _ => .refl
  | n+1, e => by
      simp only [Ev.run]
      cases h : e.step? B with
      | none => exact .refl
      | some e' => exact .step (Ev.step?_sound hB h) (Ev.run_sound hB n e')

/-- `Ev.run` with `Γ.boracle`, sound for `Γ.oracle`. -/
theorem Ev.run_sound_ctx (Γ : Ctx s) (n : Nat) (e : Ev s) :
    StepStar Γ.oracle e (e.run Γ.boracle n) :=
  Ev.run_sound Γ.boracle_sound n e

end CoPDotFix

/-! ## 4. Kernel-checked execution suite (`rfl` / `decide +kernel`) -/

namespace CoPDotFix.Runner.Traces

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Tm Val Store Conf Reds NormForm PathSafe)
open CoPDotFix (Co PathCo View Wrap Ev StepStar Ctx CoEnv SubFix)

/-! ### 4.1 `Ev.run`: Union Distributivity `Co.distL` + `Co.case` (both branches) -/

abbrev la : Label := .trm 0
abbrev lb : Label := .trm 1
abbrev Γ1 : Ctx (([] : Sig),x) := Ctx.empty.cons .top true
abbrev xBare : View (([] : Sig),x) := .bare (.var .here)

/-- Left branch of `distL`: `((x ▹ pair (inl (fld la id)) (fld lb id)) ▹ distL) ▹ case (andL id) (andR id)`
distributes into the `inl` branch and eliminates to `x ▹ fld la id`! -/
abbrev evDistL_left : Ev (([] : Sig),x) :=
  .app (.app (.app (.ret xBare) (.pair (.inl (.fld la .id)) (.fld lb .id))) .distL)
    (.case (.andL .id) (.andR .id))

/-- Right branch of `distL`: `((x ▹ pair (inr (fld la id)) (fld lb id)) ▹ distL) ▹ case (andL id) (andR id)`
distributes into the `inr` branch and eliminates to `x ▹ fld lb id`! -/
abbrev evDistL_right : Ev (([] : Sig),x) :=
  .app (.app (.app (.ret xBare) (.pair (.inr (.fld la .id)) (.fld lb .id))) .distL)
    (.case (.andL .id) (.andR .id))

theorem distL_left_run :
    evDistL_left.run Γ1.boracle 30 = .ret (.wrap (.fld la .id) xBare) := rfl

theorem distL_right_run :
    evDistL_right.run Γ1.boracle 30 = .ret (.wrap (.fld lb .id) xBare) := rfl

theorem distL_left_star :
    StepStar Γ1.oracle evDistL_left (.ret (.wrap (.fld la .id) xBare)) :=
  distL_left_run ▸ Ev.run_sound_ctx Γ1 30 evDistL_left

theorem distL_right_star :
    StepStar Γ1.oracle evDistL_right (.ret (.wrap (.fld lb .id) xBare)) :=
  distL_right_run ▸ Ev.run_sound_ctx Γ1 30 evDistL_right

/-! ### 4.2 `Ev.run` on `Co.mu`, `Co.unfoldFree`, and flat constructor results -/

/-- Direct execution of `mu (andR id) ; unfoldFree` on a bare view. -/
abbrev evUnfoldFree : Ev (([] : Sig),x) :=
  .app (.ret xBare) (.seq (.mu (.andR .id)) .unfoldFree)

theorem unfoldFree_run :
    evUnfoldFree.run Γ1.boracle 20 = .ret xBare ∧ evUnfoldFree.steps Γ1.boracle 20 = 6 :=
  ⟨rfl, rfl⟩

theorem unfoldFree_star : StepStar Γ1.oracle evUnfoldFree (.ret xBare) :=
  unfoldFree_run.1 ▸ Ev.run_sound_ctx Γ1 20 evUnfoldFree

/-- Direct execution of `SourceFix.FlatOption.subSomeFlat.elabCo` (from `SubFix.elabCo`!)
followed by projecting the flat `{get : x.type}` refinement (`.andR .id`). -/
abbrev evFlatSomeGet : Ev (([],x),x,x) :=
  .app (.app (.ret (.bare (.var .here))) SourceFix.FlatOption.subSomeFlat.elabCo) (.andR .id)

theorem flatSomeGet_run :
    evFlatSomeGet.run SourceFix.FlatOption.Γes.boracle 30 = .ret (.bare (.var .here)) := rfl

theorem flatSomeGet_star :
    StepStar SourceFix.FlatOption.Γes.oracle evFlatSomeGet (.ret (.bare (.var .here))) :=
  flatSomeGet_run ▸ Ev.run_sound_ctx SourceFix.FlatOption.Γes 30 evFlatSomeGet

section FlatListTrace

open SourceFix.FlatList (Γsci Γnil Γcons LList nodeBody subNilFlat subConsFlat)
open SourceFix.FlatOption (LA x0 x1 x2 x3)

/-- Execute the module's publication coercion and select its public List member. -/
abbrev evFlatListExport : Ev ([],x) :=
  .app (.app (.ret (.bare (.var x0))) SourceFix.FlatList.mod_pub_flat.elabCo) (.andL (.andL .id))

theorem flatListExport_run :
    evFlatListExport.run Γsci.boracle 20 = .ret (.wrap (.typ LList .bot .id) (.bare (.var x0))) := rfl

/- Each constructor has just allocated its precise cell at x0. Weaken the same coercion
used in the module export into this context, then select its flat A refinement. -/
abbrev ΓnilCell := Γnil.cons (.mu (nodeBody x1 x0)) true
abbrev ΓconsCell := Γcons.cons (.mu (nodeBody x3 x2)) true

abbrev evFlatNilA : Ev ([],x,x,x) :=
  .app (.app (.ret (.bare (.var x0))) ((subNilFlat (Φ := CoEnv.empty)).elabCo.rename Rename.succ)) (.andR .id)

abbrev evFlatConsA : Ev ([],x,x,x,x,x) :=
  .app (.app (.ret (.bare (.var x0))) ((subConsFlat (Φ := CoEnv.empty)).elabCo.rename Rename.succ)) (.andR .id)

theorem flatNilA_run : evFlatNilA.run ΓnilCell.boracle 20 = .ret (.bare (.var x0)) := rfl

theorem flatConsA_run :
    evFlatConsA.run ΓconsCell.boracle 20 = .ret (.wrap (.typ LA .bot .id) (.bare (.var x0))) := rfl

theorem flatNilA_star : StepStar ΓnilCell.oracle evFlatNilA (.ret (.bare (.var x0))) :=
  flatNilA_run ▸ Ev.run_sound_ctx ΓnilCell 20 evFlatNilA

theorem flatConsA_star :
    StepStar ΓconsCell.oracle evFlatConsA (.ret (.wrap (.typ LA .bot .id) (.bare (.var x0)))) :=
  flatConsA_run ▸ Ev.run_sound_ctx ΓconsCell 20 evFlatConsA

end FlatListTrace

/-! ### 4.3 `Ev.run`: `SubFix.elabCo` on Park induction (`ChurchBool.R_sub_zB_mod` & cyclic `List`) -/

/-- Direct execution of `SourceFix.ChurchBool.R_sub_zB_mod.elabCo` (`Co.fix` + `Co.down`)
evaluating to a value view! -/
abbrev evChurchFix : Ev (([] : Sig),x) :=
  .app (.ret (.bare (.var .here))) (SourceFix.ChurchBool.R_sub_zB_mod (o := none)).elabCo

theorem churchFix_run :
    (evChurchFix.run SourceFix.ChurchBool.Γm.boracle 40).ret?.isSome = true := by
  decide +kernel

/- Concrete covariant cyclic `List` (`m.List[A ∧ B] <: m.List[A]` via `SubFix.fix` + `boxDownPure`
+ `inr` + `case`), elaborated directly by `SubFix.elabCo` and executed on a `Cons` view! -/
section CyclicListTrace

open Examples (listBody ConsTy)

abbrev lblLSub : Label := .typ 2
abbrev lblLSup : Label := .typ 3

abbrev modListBody {s : Sig} : CoPDotFix.Ty (s,x) :=
  .and (.rcd (.typ lblLSub
          (listBody (.and .top .top) (.var .here) lblLSub)
          (listBody (.and .top .top) (.var .here) lblLSub)))
       (.rcd (.typ lblLSup
          (listBody .top (.var .here) lblLSup)
          (listBody .top (.var .here) lblLSup)))

abbrev Γlist : Ctx (([] : Sig),x) := Ctx.empty.cons (.mu modListBody) true
abbrev PmSub {n : Nat} : PathCo (([] : Sig),x) n := .cast (.var .here) (.seq .unfold (.andL .id))
abbrev PmSup {n : Nat} : PathCo (([] : Sig),x) n := .cast (.var .here) (.seq .unfold (.andR .id))

def cyclicListSubFix :
    SubFix .free Γlist CoEnv.empty none
      (.sel (.var .here) lblLSub) (.sel (.var .here) lblLSup) := by
  let Φ1 : CoEnv (([] : Sig),x) 1 :=
    CoEnv.empty.cons (none, ConsTy (.and .top .top) (.var .here) lblLSub, .sel (.var .here) lblLSup)
  have hSub0 : PathCoTy Γlist CoEnv.empty (PmSub (n := 0))
      (.rcd (.typ lblLSub (listBody (.and .top .top) (.var .here) lblLSub)
                          (listBody (.and .top .top) (.var .here) lblLSub))) :=
    .cast .var (.seq (.unfold (T := modListBody.rename Rename.succ.lift)) (.andL .id))
  have hSup0 : PathCoTy Γlist CoEnv.empty (PmSup (n := 0))
      (.rcd (.typ lblLSup (listBody .top (.var .here) lblLSup)
                          (listBody .top (.var .here) lblLSup))) :=
    .cast .var (.seq (.unfold (T := modListBody.rename Rename.succ.lift)) (.andR .id))
  have hSup1 : PathCoTy Γlist Φ1 (PmSup (n := 1))
      (.rcd (.typ lblLSup (listBody .top (.var .here) lblLSup)
                          (listBody .top (.var .here) lblLSup))) :=
    .cast .var (.seq (.unfold (T := modListBody.rename Rename.succ.lift)) (.andR .id))
  have hSubWk : PathCoTy (Γlist.cons .top false) Φ1.weaken
      (.cast (.var (.there .here)) (.seq .unfold (.andL .id)))
      (.rcd (.typ lblLSub (listBody (.and .top .top) (.var .here) lblLSub).weaken
                          (listBody (.and .top .top) (.var .here) lblLSub).weaken)) :=
    .cast .var (.seq (.unfold (T := modListBody.rename (Rename.succ.comp Rename.succ).lift)) (.andL .id))
  have hSupWk : PathCoTy (Γlist.cons .top false) Φ1.weaken
      (.cast (.var (.there .here)) (.seq .unfold (.andR .id)))
      (.rcd (.typ lblLSup (listBody .top (.var .here) lblLSup).weaken
                          (listBody .top (.var .here) lblLSup).weaken)) :=
    .cast .var (.seq (.unfold (T := modListBody.rename (Rename.succ.comp Rename.succ).lift)) (.andR .id))
  refine .seq (.upFree hSub0) (.case (.seq (.inl .id) (.downFree hSup0)) (.fix (o' := none) ?_ (.inl rfl)))
  refine .boxDownPure rfl hSup1 (.inr (.fld (.all .id (.pair (.andL (.andL .id)) (.andR (.fld ?_))))))
  exact .seq (.upFree hSubWk) (.case (.seq (.inl .id) (.downFree hSupWk))
    (.cvar (i := 0) (o' := none) rfl (.inl rfl) (by decide)))

/-- Executing `cyclicListSubFix.elabCo` on a `Cons`-tagged view (`wrap (inr id) x`) runs through
`upObj`, `caseInr`, `fix`, `boxStart`, `boxObj` and produces a sealed `ListSuper` view! -/
abbrev evCyclicListCons : Ev (([] : Sig),x) :=
  .app (.ret (.wrap (.inr .id) (.bare (.var .here)))) cyclicListSubFix.elabCo

theorem cyclicListCons_run :
    (evCyclicListCons.run Γlist.boracle 40).ret?.isSome = true := by
  decide +kernel

theorem cyclicListCons_star :
    StepStar Γlist.oracle evCyclicListCons (evCyclicListCons.run Γlist.boracle 40) :=
  Ev.run_sound_ctx Γlist 40 evCyclicListCons

end CyclicListTrace

/-! ### 4.4 `PDot.Source` kernel-checked execution (`SourceFix` programs & `E5`, `E7`, `E8`) -/

/-- `SourceFix.ChurchBool.prog` reduces to a lookup-safe normal form in ≤ 30 steps. -/
theorem churchBool_exec :
    ∃ c', Reds ⟨[], .nil, SourceFix.ChurchBool.prog⟩ c' ∧
      ((∃ v, c'.tm = .val v) ∨ (∃ p, c'.tm = .path p ∧ PathSafe c'.store p)) :=
  run_safe_nf (n := 30) (by decide +kernel)

/-- `SourceFix.FlatOption.prog` (WadlerFest 2016 Version-2 flat `Option` client!)
reduces to a lookup-safe normal form in ≤ 50 steps. -/
theorem flatOption_exec :
    ∃ c', Reds ⟨[], .nil, SourceFix.FlatOption.prog⟩ c' ∧
      ((∃ v, c'.tm = .val v) ∨ (∃ p, c'.tm = .path p ∧ PathSafe c'.store p)) :=
  run_safe_nf (n := 50) (by decide +kernel)

/-- The source client constructs a covariantly widened list and reads its head. -/
theorem flatList_exec :
    ∃ c', Reds ⟨[], .nil, SourceFix.FlatList.prog⟩ c' ∧
      ((∃ v, c'.tm = .val v) ∨ (∃ p, c'.tm = .path p ∧ PathSafe c'.store p)) :=
  run_safe_nf (n := 30) (by decide +kernel)

private def lookupResultPath? (c : Conf) : Option (Val c.s) :=
  match c.tm with
  | .path p => lookupVal? c.store 2 (.defp p)
  | _ => none

/-- The final path looks up the identity function supplied to `cons`. -/
theorem flatList_head :
    lookupResultPath? (run 30 ⟨[], .nil, SourceFix.FlatList.prog⟩) = some SourceFix.FlatOption.idTop := by
  decide +kernel

/-- `SourceFix.UnionDist.prog` (native union + `distL` + `or_case`) reduces to a lookup-safe
normal form in ≤ 20 steps. -/
theorem unionDist_exec :
    ∃ c', Reds ⟨[], .nil, SourceFix.UnionDist.prog⟩ c' ∧
      ((∃ v, c'.tm = .val v) ∨ (∃ p, c'.tm = .path p ∧ PathSafe c'.store p)) :=
  run_safe_nf (n := 20) (by decide +kernel)

/-- `PDot.Source.Programs` benchmark `E5` (`SingletonTypeExample.v`) reduces to a safe NF. -/
theorem E5_exec :
    ∃ c', Reds ⟨[], .nil, PDot.Source.sngl_t⟩ c' ∧
      ((∃ v, c'.tm = .val v) ∨ (∃ p, c'.tm = .path p ∧ PathSafe c'.store p)) :=
  run_safe_nf (n := 40) (by decide +kernel)

/-- `PDot.Source.Programs` benchmark `E7` (module alias prefix) reduces to a safe NF. -/
theorem E7_exec :
    ∃ c', Reds ⟨[], .nil, PDot.Source.E7_prog⟩ c' ∧
      ((∃ v, c'.tm = .val v) ∨ (∃ p, c'.tm = .path p ∧ PathSafe c'.store p)) :=
  run_safe_nf (n := 40) (by decide +kernel)

/-- `PDot.Source.Programs` benchmark `E8` (`λ(y : x.type)` singleton replacement) reduces to a safe NF. -/
theorem E8_exec :
    ∃ c', Reds ⟨[], .nil, PDot.Source.E8_prog⟩ c' ∧
      ((∃ v, c'.tm = .val v) ∨ (∃ p, c'.tm = .path p ∧ PathSafe c'.store p)) :=
  run_safe_nf (n := 40) (by decide +kernel)

end CoPDotFix.Runner.Traces

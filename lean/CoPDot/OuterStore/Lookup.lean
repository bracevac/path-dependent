import OuterStore.Defs

/-!
# What lookup finds at a typed path: the interpretation of types by the store (GDOT-41, new)

The pinned lookup (`PDot.Source.LStep`, `Lookups`, unchanged) reads a variable, moves under a
field of a path that steps, and **opens a field of a literal at the path where the literal
was found**.  This module says, type by type, what a path of that type must find.

**`Sem γ G Δ q T`**, by recursion on the size of `T` (path substitution does not change it):

```text
Sem q ⊤              =  True
Sem q ⊥              =  False
Sem q (T ∧ U)        =  Sem q T  and  Sem q U
Sem q {a : T}        =  Sem q.a T
Sem q μ(z. T)        =  Sem q T[q]
Sem q p.type         =  LEq q p            q and p find the same values, under every field path
Sem q (∀(x : S) T)   =  FunCl q S T        every function λ(x : S₀) b that lookup finds at q
                                           has  G, x : S; Δ↑ ⊢G b : T
Sem q {A : L..U}     =  True
Sem q p.A            =  True
```

* **The function clause is the canonical form**, stated for the actual lookup closure of the
  call rule: whatever function value `Lookups γ (defp q)` reaches, its body is typed **under the
  visible parameter type `S`, at the visible result type `T`**, in the current context and
  claims.  Nothing is said of its annotation `S₀`.
* **Type members are opaque**: a type selection and a type declaration are interpreted by `True`.
  With that, the definition is a recursion on the type alone.  The rule that projects an upper
  bound out of a selection does not preserve this interpretation (`sel1_not_sem` in
  `OuterStore/Instances.lean`); `OuterStore/Canon.lean` states the class of derivations
  accordingly.
* **`LEq`**: lookup equivalence, closed under fields by its definition.  One lookup step to a
  path gives it (`LEq.of_step`).

**The store satisfies its own context** (`sem_var`): for a typed plain store, every variable
satisfies the interpretation of its declared type.  A function variable: lookup finds the stored
value, and `StoreOK` has its body.  A literal variable: `sem_defs` walks the opened form — a
method is found by one field step and its body is the recorded one; a stored literal is found
by one field step and its own definitions are opened at its path; an alias field steps to its
path.  The field steps are the pinned `lookup_sel_v`, read from the opened definitions by the
accepted `CoPDotStore.src_field`.
-/

namespace OuterStore

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl LStep Lookups)
open SealSource
open CoPDotStore (src_field)
open OpenedRec
open OpenedAlloc
open AllocSubst

/-! ## Lookup equivalence -/

/-- `q` and `p` find the same values, under every field path. -/
def LEq {s : Sig} (γ : Store s) (p q : Path s) : Prop :=
  ∀ (fs : List Label) (v : Val s),
    Lookups γ (.defp (p.ext fs)) (.defv v) ↔ Lookups γ (.defp (q.ext fs)) (.defv v)

theorem LEq.refl {s : Sig} (γ : Store s) (p : Path s) : LEq γ p p := fun _ _ => Iff.rfl

theorem LEq.symm {s : Sig} {γ : Store s} {p q : Path s} (h : LEq γ p q) : LEq γ q p :=
  fun fs v => (h fs v).symm

theorem LEq.trans {s : Sig} {γ : Store s} {p q r : Path s} (h₁ : LEq γ p q) (h₂ : LEq γ q r) :
    LEq γ p r := fun fs v => (h₁ fs v).trans (h₂ fs v)

/-- Under one more field. -/
theorem LEq.sel {s : Sig} {γ : Store s} {p q : Path s} (h : LEq γ p q) (a : Label) :
    LEq γ (p.sel a) (q.sel a) := fun fs v => h (a :: fs) v

/-- Under a field path. -/
theorem LEq.ext {s : Sig} {γ : Store s} : ∀ (bs : List Label) {p q : Path s}, LEq γ p q →
    LEq γ (p.ext bs) (q.ext bs)
  | [], _, _, h => h
  | a :: bs, _, _, h => LEq.ext bs (h.sel a)

/-- A step to a path lifts under a field path. -/
theorem lstep_ext {s : Sig} {γ : Store s} : ∀ (fs : List Label) {p q : Path s},
    LStep γ (.defp p) (.defp q) → LStep γ (.defp (p.ext fs)) (.defp (q.ext fs))
  | [], _, _, h => h
  | a :: fs, _, _, h => lstep_ext fs (.lookup_sel_p (a := a) h)

/-- A lookup to a value from a start that steps goes through that step. -/
theorem lookups_after_step {s : Sig} {γ : Store s} {r r' : Rhs s} {v : Val s}
    (h : LStep γ r r') (hl : Lookups γ r (.defv v)) : Lookups γ r' (.defv v) := by
  cases hl with
  | refl => exact absurd h LStep.irred
  | step h' rest =>
      cases LStep.det h' h
      exact rest

/-- **One lookup step to a path gives lookup equivalence.** -/
theorem LEq.of_step {s : Sig} {γ : Store s} {p q : Path s} (h : LStep γ (.defp p) (.defp q)) :
    LEq γ p q := fun fs _ =>
  ⟨fun hl => lookups_after_step (lstep_ext fs h) hl, fun hl => .step (lstep_ext fs h) hl⟩

/-- The value at a path that steps to a value. -/
theorem lookups_step_val {s : Sig} {γ : Store s} {r : Rhs s} {v w : Val s}
    (h : LStep γ r (.defv v)) (hl : Lookups γ r (.defv w)) : w = v :=
  Rhs.defv.inj (Lookups.from_val (lookups_after_step h hl))

/-! ## The size of a type -/

mutual
/-- The number of type constructors.  Paths do not count. -/
def tySize : {s : Sig} → Ty s → Nat
  | _, .top => 1
  | _, .bot => 1
  | _, .rcd D => decSize D + 1
  | _, .and T U => tySize T + tySize U + 1
  | _, .sel _ _ => 1
  | _, .mu T => tySize T + 1
  | _, .all S T => tySize S + tySize T + 1
  | _, .sngl _ => 1
def decSize : {s : Sig} → Dec s → Nat
  | _, .typ _ S U => tySize S + tySize U + 1
  | _, .trm _ T => tySize T + 1
end

mutual
/-- **A path substitution does not change the size.** -/
theorem tySize_subst : ∀ {s₁ s₂ : Sig} (T : Ty s₁) (σ : PathSubst s₁ s₂),
    tySize (T.subst σ) = tySize T
  | _, _, .top, _ => rfl
  | _, _, .bot, _ => rfl
  | _, _, .rcd D, σ => by simp only [Ty.subst, tySize, decSize_subst D σ]
  | _, _, .and T U, σ => by simp only [Ty.subst, tySize, tySize_subst T σ, tySize_subst U σ]
  | _, _, .sel _ _, _ => rfl
  | _, _, .mu T, σ => by simp only [Ty.subst, tySize, tySize_subst T σ.lift]
  | _, _, .all S T, σ => by
      simp only [Ty.subst, tySize, tySize_subst S σ, tySize_subst T σ.lift]
  | _, _, .sngl _, _ => rfl
theorem decSize_subst : ∀ {s₁ s₂ : Sig} (D : Dec s₁) (σ : PathSubst s₁ s₂),
    decSize (D.subst σ) = decSize D
  | _, _, .typ _ S U, σ => by
      simp only [Dec.subst, decSize, tySize_subst S σ, tySize_subst U σ]
  | _, _, .trm _ T, σ => by simp only [Dec.subst, decSize, tySize_subst T σ]
end

/-- A type has a positive size. -/
theorem tySize_pos {s : Sig} (T : Ty s) : 0 < tySize T := by
  cases T <;> (simp only [tySize]; exact Nat.succ_pos _)

/-! ## The interpretation -/

/-- **The canonical form at a function type**: every function value that lookup finds at `q`
has its body typed under the visible parameter type, at the visible result type. -/
def FunCl {s : Sig} (γ : Store s) (G : Ctx s) (Δ : SCl s) (q : Path s) (S : Ty s)
    (T : Ty (s,x)) : Prop :=
  ∀ (S₀ : Ty s) (body : Tm (s,x)), Lookups γ (.defp q) (.defv (.lam S₀ body)) →
    Nonempty (GTy (G.cons S) Δ.lift body T)

/-- **What a path of a type finds in the store.** -/
def Sem {s : Sig} (γ : Store s) (G : Ctx s) (Δ : SCl s) (q : Path s) (T : Ty s) : Prop :=
  match T with
  | .top => True
  | .bot => False
  | .and T U => Sem γ G Δ q T ∧ Sem γ G Δ q U
  | .rcd (.trm a T) => Sem γ G Δ (q.sel a) T
  | .rcd (.typ _ _ _) => True
  | .sel _ _ => True
  | .sngl p => LEq γ q p
  | .mu T => Sem γ G Δ q (T.substPath q)
  | .all S T => FunCl γ G Δ q S T
termination_by tySize T
decreasing_by
  all_goals simp only [tySize, decSize, Ty.substPath, tySize_subst]
  all_goals omega

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {q : Path s}

theorem sem_top : Sem γ G Δ q .top := by
  rw [Sem]
  trivial

theorem sem_bot : ¬ Sem γ G Δ q .bot := by
  rw [Sem]
  exact id

theorem sem_and {T U : Ty s} : Sem γ G Δ q (.and T U) ↔ Sem γ G Δ q T ∧ Sem γ G Δ q U := by
  rw [Sem]

theorem sem_fld {a : Label} {T : Ty s} :
    Sem γ G Δ q (.rcd (.trm a T)) ↔ Sem γ G Δ (q.sel a) T := by
  rw [Sem]

theorem sem_typ {A : Label} {L U : Ty s} : Sem γ G Δ q (.rcd (.typ A L U)) := by
  rw [Sem]
  trivial

theorem sem_sel {p : Path s} {A : Label} : Sem γ G Δ q (.sel p A) := by
  rw [Sem]
  trivial

theorem sem_sngl {p : Path s} : Sem γ G Δ q (.sngl p) ↔ LEq γ q p := by
  rw [Sem]

theorem sem_mu {T : Ty (s,x)} : Sem γ G Δ q (.mu T) ↔ Sem γ G Δ q (T.substPath q) := by
  rw [Sem]

theorem sem_all {S : Ty s} {T : Ty (s,x)} : Sem γ G Δ q (.all S T) ↔ FunCl γ G Δ q S T := by
  rw [Sem]

end

/-! ## The definitions of a literal at its location -/

/-- The newest definition of a list is the definition at its label. -/
theorem get_last {s : Sig} (ds : Defs s) (d : Def s) : (Defs.cons ds d).get d.label = some d :=
  if_pos rfl

/-- An older definition is still found when the newest has another label. -/
theorem get_older {s : Sig} {ds : Defs s} {d : Def s} (hn : ds.hasnt d.label) {a : Label}
    {d' : Def s} (hg : ds.get a = some d') : (Defs.cons ds d).get a = some d' := by
  have hne : ¬ d.label = a := by
    intro e
    rw [← e] at hg
    have hn' : ds.get d.label = none := hn
    rw [hn'] at hg
    cases hg
  show (if d.label = a then some d else ds.get a) = some d'
  rw [if_neg hne]
  exact hg

mutual
/-- **A definition in opened form, at a location whose field steps as the definition says.** -/
theorem sem_def {s : Sig} {G : Ctx s} {Δ : SCl s} (γ : Store s) : {l : Path s} → {d : Def s} →
    {D : Dec s} → DefOK G Δ l d D →
    (∀ r, d = .trm d.label r → LStep γ (.defp (l.sel d.label)) r) → Sem γ G Δ l (.rcd D)
  | _, _, _, .typ, _ => sem_typ
  | _, _, _, .lam hb, hs =>
      sem_fld.mpr (sem_all.mpr (fun S₀ body hl => by
        have e := lookups_step_val (hs _ rfl) hl
        cases e
        exact hb))
  | _, _, _, .new h, hs =>
      sem_fld.mpr (sem_mu.mpr (sem_defs γ h (fun _ _ hg => src_field (hs _ rfl) hg)))
  | _, _, _, .path, hs => sem_fld.mpr (sem_sngl.mpr (LEq.of_step (hs _ rfl)))
/-- **Definitions in opened form, at a location whose fields step as the definitions say.** -/
theorem sem_defs {s : Sig} {G : Ctx s} {Δ : SCl s} (γ : Store s) : {l : Path s} →
    {ds : Defs s} → {T : Ty s} → DefsOK G Δ l ds T →
    (∀ a r, ds.get a = some (.trm a r) → LStep γ (.defp (l.sel a)) r) → Sem γ G Δ l T
  | _, _, _, .one (d := d) h, hs =>
      sem_def γ h (fun r e => hs d.label r (by rw [← e]; exact get_last _ d))
  | _, _, _, .cons (ds := ds) (d := d) h₁ h₂ hn, hs =>
      sem_and.mpr
        ⟨sem_defs γ h₁ (fun a r hg => hs a r (get_older hn hg)),
          sem_def γ h₂ (fun r e => hs d.label r (by rw [← e]; exact get_last ds d))⟩
end

/-! ## The store satisfies its context -/

/-- **Every variable of a typed plain store satisfies its declared type.** -/
theorem sem_var {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} (h : StoreOK γ G Δ)
    (y : BVar s .var) : Sem γ G Δ (.var y) (G.lookup y) := by
  cases hv : γ.get y with
  | lam S t =>
      obtain ⟨U, hl, hb⟩ := (h y).1 S t hv
      rw [hl]
      refine sem_all.mpr (fun S₀ body hlk => ?_)
      have e := lookups_step_val (LStep.var_of_get hv) hlk
      cases e
      exact hb
  | new T ds =>
      obtain ⟨hl, hd⟩ := (h y).2 T ds hv
      rw [hl]
      exact sem_mu.mpr (sem_defs γ hd (fun _ _ hg => src_field (LStep.var_of_get hv) hg))

end OuterStore

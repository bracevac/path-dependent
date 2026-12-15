import Coercions.Direct.Archive.CoDotFix.Machine

/-!
# `Option` and covariant `List` libraries in `CoDotFix`

Two standard DOT library patterns, each in two versions.

* **Version 1, allocation-time packaging.**  Every method allocates its result object with a
  self-bound coercion `Tm.val v c` whose subject is the new location; `c` does
  `unfold ; (record coercion) ; fold ; down o.Option` there, so the method already returns the
  public type.  The module object itself is exported with `unfold ; (lower bound := ⊥) ; fold`.
  Both libraries: module typed at the abstract interface, client program typed, `prog_safe`.

* **Version 2, module-level export from precise implementation types.**  Methods return their
  precise object types (`none : μ(n. …)`, `mkSome : ∀A ∀x μ(s. …)`, `nil : ∀x μ(n. …)`,
  `cons : ∀x ∀hd ∀tl μ(c. …)`), and the module's packaging coercion has to turn those field
  types into the abstract ones.  The module literal types at its precise type
  (`oObj2_typed`, `sciObj2_typed`).  The packaging coercion reduces to coercions at subject
  `none` out of a `μ` type (`GoalNone`/`GoalSome`, `GoalNil`/`GoalCons`; `export2_of_goal`).
  A junk model (`Model`) proves that **no coercion without `fix` and `cvar`** discharges those
  goals, nor any packaging coercion of the version-2 modules (`*_no_cofree`,
  `export2_no_cofree`).  Whether a productive `fix` could is not settled here: no derivation
  was found, and none is claimed impossible.  The missing steps, both at subject `none`, are
  `μ(z. T) ↝ μ(z. U)` for the `o.Option`/`sci.List` conjunct (a subject-free rule
  `Co.mu : Co (s,x) n → Co s n`, `μ(z.T) <: μ(z.U)` from `T <: U` under a bound `z`) and
  `μ(z. T) ↝ U` with `z ∉ fv(U)` for the `{T : …}`/`{A : …}`/`{get : …}` conjuncts (a
  non-dependent `μ`-elimination); `Co.mu` alone leaves the second one open.

Church Booleans: `IFT = ∀(A : {A : ⊥..⊤}) A.A → A.A → A.A`.
-/

namespace CoDotFix.Gauntlet.OptionList

set_option linter.unusedSimpArgs false

open FCdot (Kind Sig BVar Rename Label)
open DotMNF (Ty Path)
open CoDotFix

/-! ## Shared helpers -/

abbrev x0 {s : Sig} : BVar (s,,.var) .var := .here
abbrev x1 {s : Sig} {a : Kind} : BVar (s,,.var,,a) .var := .there .here
abbrev x2 {s : Sig} {a b : Kind} : BVar (s,,.var,,a,,b) .var := .there (.there .here)
abbrev x3 {s : Sig} {a b c : Kind} : BVar (s,,.var,,a,,b,,c) .var := .there (.there (.there .here))
abbrev x4 {s : Sig} {a b c d : Kind} : BVar (s,,.var,,a,,b,,c,,d) .var :=
  .there (.there (.there (.there .here)))
abbrev x5 {s : Sig} {a b c d e : Kind} : BVar (s,,.var,,a,,b,,c,,d,,e) .var :=
  .there (.there (.there (.there (.there .here))))
abbrev x6 {s : Sig} {a b c d e f : Kind} : BVar (s,,.var,,a,,b,,c,,d,,e,,f) .var :=
  .there (.there (.there (.there (.there (.there .here)))))
abbrev x8 {s : Sig} {a b c d e f g h : Kind} : BVar (s,,.var,,a,,b,,c,,d,,e,,f,,g,,h) .var :=
  .there (.there (.there (.there (.there (.there (.there (.there .here)))))))
abbrev x9 {s : Sig} {a b c d e f g h i : Kind} :
    BVar (s,,.var,,a,,b,,c,,d,,e,,f,,g,,h,,i) .var :=
  .there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))
abbrev x10 {s : Sig} {a b c d e f g h i j : Kind} :
    BVar (s,,.var,,a,,b,,c,,d,,e,,f,,g,,h,,i,,j) .var :=
  .there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))

abbrev sel {s : Sig} (x : BVar s .var) (A : Label) : Ty s := .sel (.var x) A

abbrev amap {s : Sig} {n : Nat} (c d : Co s n) : Co s n := .pair (.andL c) (.andR d)

theorem amap_typed {Γ : Ctx s} {Φ : CoEnv s n} {o} {c d : Co s n} {S S' T T' : Ty s}
    (hc : CoTy Γ Φ o c S S') (hd : CoTy Γ Φ o d T T') :
    CoTy Γ Φ o (amap c d) (.and S T) (.and S' T') :=
  .pair (.andL hc) (.andR hd)

/-- `all` at the empty coercion environment (the premise's `CoEnv.empty.weaken` is rewritten). -/
theorem all_empty {Γ : Ctx s} {o} {c : Co s 0} {d : Co (s,x) 0} {S1 S2 : Ty s} {T1 T2 : Ty (s,x)}
    (hc : CoTy Γ CoEnv.empty none c S2 S1) (hd : CoTy (Γ.cons S2 false) CoEnv.empty none d T1 T2) :
    CoTy Γ CoEnv.empty o (.all c d) (.all S1 T1) (.all S2 T2) :=
  .all hc (by rw [CoEnv.weaken, CoEnv.empty_rename]; exact hd)

/-- Application whose result type is given up to computation (`rfl`). -/
theorem Typed.app' {Γ : Ctx s} {x y : BVar s .var} {c d : Co s 0} {S : Ty s} {T : Ty (s,x)}
    {U : Ty s} (h1 : CoTy Γ CoEnv.empty (some x) c (Γ.lookup x) (.all S T))
    (h2 : CoTy Γ CoEnv.empty (some y) d (Γ.lookup y) S) (h : T.substVar y = U) :
    Typed Γ (.tm (.app x c y d) U) := by cases h; exact .app h1 h2

/-- Label disjointness for `Typed.dand`, also under a generic scope. -/
macro "dis" : tactic => `(tactic| (intro ℓ h1 h2; simp_all [Defs.labels]))

/-- Labels (type labels and term labels are disjoint). -/
abbrev LOption : Label := .typ 0
abbrev LT : Label := .typ 1
abbrev LU : Label := .typ 2
abbrev LA : Label := .typ 3
abbrev LList : Label := .typ 4
abbrev lisEmpty : Label := .trm 0
abbrev lpmatch : Label := .trm 1
abbrev lget : Label := .trm 2
abbrev lnone : Label := .trm 3
abbrev lmkSome : Label := .trm 4
abbrev lnil : Label := .trm 5
abbrev lcons : Label := .trm 6
abbrev lhead : Label := .trm 7
abbrev ltail : Label := .trm 8

/-- `∀⊤.⊤`, the closed element type used by the clients. -/
abbrev F0 {s : Sig} : Ty s := .all .top .top

/-- Church Booleans `∀(A : {A : ⊥..⊤}) A.A → A.A → A.A`. -/
abbrev IFT {s : Sig} : Ty s :=
  .all (.typ LA .bot .top) (.all (sel .here LA) (.all (sel (.there .here) LA)
    (sel (.there (.there .here)) LA)))

def trueV {s : Sig} : Value s :=
  .lam (.typ LA .bot .top) (.val (.lam (sel .here LA)
    (.val (.lam (sel (.there .here) LA) (.ref (.there .here) .id)) .id)) .id)

def falseV {s : Sig} : Value s :=
  .lam (.typ LA .bot .top) (.val (.lam (sel .here LA)
    (.val (.lam (sel (.there .here) LA) (.ref .here .id)) .id)) .id)

theorem trueV_typed {Γ : Ctx s} : Typed Γ (.val (trueV (s := s)) IFT) :=
  .lam (.val (.lam (.val (.lam (.ref .id)) .id)) .id)

theorem falseV_typed {Γ : Ctx s} : Typed Γ (.val (falseV (s := s)) IFT) :=
  .lam (.val (.lam (.val (.lam (.ref .id)) .id)) .id)

/-- `λ(_:⊤). b` returning a Boolean, as a field term. -/
def constB {s : Sig} (b : Value (s,x)) : Tm s := .val (.lam .top (.val b .id)) .id

/-- `λ(u:⊤). u`, the element value used by the clients. -/
def idTop {s : Sig} : Value s := .lam .top (.ref .here .id)

theorem idTop_typed {Γ : Ctx s} : Typed Γ (.val (idTop (s := s)) F0) := .lam (.ref .id)

/-! ## A junk model for fix-free coercions

`den obs M T η e` interprets types over `Option α`: `some a` are locations, `none` is a junk
element.  Every `μ` type contains the junk element; no type-member declaration `{A : S..U}`
contains it.  Type selections are interpreted by `M`.  With `obs = false`, field and function
types are `⊤`; with `obs = true`, a field type `{a : T}` holds iff the junk element is in `T`,
and `∀(x:S) T` holds iff, for every location `a` in `S`, the junk element is in `T[x := a]`.

`den_sound`: every `CoTy` derivation without `fix` and `cvar` is sound in every such model whose
context is satisfied.  At subject `none` it is sound for the junk element too; this is where
the missing subject shows: `unfold`/`fold` are the only rules that relate `μ(z.T)` to `T`, and
they need a subject. -/

namespace Model

/-- No `fix`, no `cvar`. -/
def CoFree : Co s n → Bool
  | .fix _ | .cvar _ => false
  | .id | .top | .bot | .unfold | .fold => true
  | .seq c d | .pair c d | .typ _ c d | .all c d | .boxDown _ _ c d => CoFree c && CoFree d
  | .andL c | .andR c | .fld _ c | .up _ _ c | .down _ _ c => CoFree c

def envCons {β : Type} (η : BVar s .var → β) (b : β) : BVar (s,x) .var → β
  | .here => b
  | .there y => η y

def den {α : Type} (obs : Bool) (M : Option α → Label → Option α → Prop) :
    {s : Sig} → Ty s → (BVar s .var → Option α) → Option α → Prop
  | _, .top, _, _ => True
  | _, .bot, _, _ => False
  | _, .typ A S U, η, e =>
      e.isSome = true ∧ (∀ e', den obs M S η e' → M e A e') ∧ (∀ e', M e A e' → den obs M U η e')
  | _, .fld _ T, η, _ => obs = true → den obs M T η none
  | _, .sel p A, η, e => M (η p.root) A e
  | _, .mu _, _, none => True
  | _, .mu T, η, some a => den obs M T (envCons η (some a)) (some a)
  | _, .all S T, η, _ => obs = true → ∀ a, den obs M S η (some a) → den obs M T (envCons η (some a)) none
  | _, .and S T, η, e => den obs M S η e ∧ den obs M T η e

theorem envCons_lift {β : Type} {ρ : Rename s1 s2} (η : BVar s2 .var → β) (b : β) :
    (fun y => envCons η b (ρ.lift.var y)) = envCons (fun y => η (ρ.var y)) b := by
  funext y; cases y <;> rfl

theorem den_rename {α : Type} (obs : Bool) (M : Option α → Label → Option α → Prop) :
    ∀ {s1 s2 : Sig} (T : Ty s1) (ρ : Rename s1 s2) (η : BVar s2 .var → Option α) (e : Option α),
      den obs M (T.rename ρ) η e ↔ den obs M T (fun y => η (ρ.var y)) e
  | _, _, .top, _, _, _ | _, _, .bot, _, _, _ => Iff.rfl
  | _, _, .typ A S U, ρ, η, e => by
      simp only [Ty.rename, den]
      exact and_congr Iff.rfl (and_congr
        (forall_congr' fun e' => imp_congr (den_rename obs M S ρ η e') Iff.rfl)
        (forall_congr' fun e' => imp_congr Iff.rfl (den_rename obs M U ρ η e')))
  | _, _, .fld a T, ρ, η, e => by
      simp only [Ty.rename, den]
      exact imp_congr Iff.rfl (den_rename obs M T ρ η none)
  | _, _, .sel p A, ρ, η, e => by cases p; exact Iff.rfl
  | _, _, .mu T, ρ, η, none => Iff.rfl
  | _, _, .mu T, ρ, η, some a => by
      show den obs M (T.rename ρ.lift) (envCons η (some a)) (some a) ↔
        den obs M T (envCons (fun y => η (ρ.var y)) (some a)) (some a)
      rw [den_rename obs M T ρ.lift, envCons_lift]
  | _, _, .all S T, ρ, η, e => by
      simp only [Ty.rename, den]
      refine imp_congr Iff.rfl (forall_congr' fun a => imp_congr (den_rename obs M S ρ η _) ?_)
      rw [den_rename obs M T ρ.lift, envCons_lift]
  | _, _, .and S U, ρ, η, e => by
      simp only [Ty.rename, den]
      exact and_congr (den_rename obs M S ρ η e) (den_rename obs M U ρ η e)

theorem den_weaken {α : Type} (obs : Bool) (M : Option α → Label → Option α → Prop)
    {s : Sig} (T : Ty s) (η : BVar s .var → Option α) (b : Option α) (e : Option α) :
    den obs M T.weaken (envCons η b) e ↔ den obs M T η e :=
  den_rename obs M T Rename.succ (envCons η b) e

theorem den_substVar {α : Type} (obs : Bool) (M : Option α → Label → Option α → Prop)
    {s : Sig} (T : Ty (s,x)) (η : BVar s .var → Option α) (x : BVar s .var) (e : Option α) :
    den obs M (T.substVar x) η e ↔ den obs M T (envCons η (η x)) e := by
  have h : (fun y => η ((Rename.subst x).var y)) = envCons η (η x) := by
    funext y; cases y <;> rfl
  rw [Ty.substVar, den_rename, h]

/-- A context is satisfied when every variable `x` is in the denotation of its type. -/
def Sat {α : Type} (obs : Bool) (M : Option α → Label → Option α → Prop) (Γ : Ctx s)
    (η : BVar s .var → α) : Prop :=
  ∀ x, den obs M (Γ.lookup x) (fun y => some (η y)) (some (η x))

theorem Sat.cons {α : Type} {obs : Bool} {M : Option α → Label → Option α → Prop} {Γ : Ctx s}
    {η : BVar s .var → α} (h : Sat obs M Γ η) (S : Ty s) (b : Bool) (a : α)
    (ha : den obs M S (fun y => some (η y)) (some a)) : Sat obs M (Γ.cons S b) (envCons η a) := by
  have henv : (fun y => some (envCons η a y)) = envCons (fun y => some (η y)) (some a) := by
    funext y; cases y <;> rfl
  intro y
  cases y with
  | here => show den obs M S.weaken _ (some a); rw [henv, den_weaken]; exact ha
  | there y => show den obs M (Γ.lookup y).weaken _ (some (η y)); rw [henv, den_weaken]; exact h y

/-- **Soundness of fix-free coercions.**  At subject `some x` the element is the location of `x`;
at subject `none` it is any element, the junk element included. -/
theorem den_sound {α : Type} (obs : Bool) (M : Option α → Label → Option α → Prop) :
    ∀ {s n} {Γ : Ctx s} {Φ : CoEnv s n} {o} {c : Co s n} {S T : Ty s},
    CoTy Γ Φ o c S T → CoFree c = true → ∀ (η : BVar s .var → α), Sat obs M Γ η →
    ∀ e, (∀ x, o = some x → e = some (η x)) →
      den obs M S (fun y => some (η y)) e → den obs M T (fun y => some (η y)) e := by
  intro s n Γ Φ o c S T h
  induction h with
  | id => intro _ _ _ _ _ h; exact h
  | top => intro _ _ _ _ _ _; trivial
  | bot => intro _ _ _ _ _ h; exact h.elim
  | seq _ _ ih1 ih2 =>
      intro hc η hΓ e he h
      simp only [CoFree, Bool.and_eq_true] at hc
      exact ih2 hc.2 η hΓ e he (ih1 hc.1 η hΓ e he h)
  | @unfold _ _ _ _ x T =>
      intro _ η _ e he h
      obtain rfl := he x rfl
      exact (den_substVar obs M T _ x _).mpr h
  | @fold _ _ _ _ x T =>
      intro _ η _ e he h
      obtain rfl := he x rfl
      exact (den_substVar obs M T _ x _).mp h
  | andL _ ih => intro hc η hΓ e he h; exact ih hc η hΓ e he h.1
  | andR _ ih => intro hc η hΓ e he h; exact ih hc η hΓ e he h.2
  | pair _ _ ih1 ih2 =>
      intro hc η hΓ e he h
      simp only [CoFree, Bool.and_eq_true] at hc
      exact ⟨ih1 hc.1 η hΓ e he h, ih2 hc.2 η hΓ e he h⟩
  | fld _ ih =>
      intro hc η hΓ e _ h hobs
      exact ih hc η hΓ none (fun _ h' => nomatch h') (h hobs)
  | typ _ _ ih1 ih2 =>
      intro hc η hΓ e _ h
      simp only [CoFree, Bool.and_eq_true] at hc
      exact ⟨h.1, fun e' h' => h.2.1 e' (ih1 hc.1 η hΓ e' (fun _ h'' => nomatch h'') h'),
        fun e' h' => ih2 hc.2 η hΓ e' (fun _ h'' => nomatch h'') (h.2.2 e' h')⟩
  | all _ _ ih1 ih2 =>
      intro hc η hΓ e _ h hobs a ha
      simp only [CoFree, Bool.and_eq_true] at hc
      have ha1 := ih1 hc.1 η hΓ (some a) (fun _ h'' => nomatch h'') ha
      have henv : (fun y => some (envCons η a y)) = envCons (fun y => some (η y)) (some a) := by
        funext y; cases y <;> rfl
      have := ih2 hc.2 (envCons η a) (hΓ.cons _ false a ha) none (fun _ h'' => nomatch h'')
      rw [henv] at this
      exact this (h hobs a ha1)
  | @up _ _ _ _ x _ _ _ _ _ _ ih =>
      intro hc η hΓ e _ h
      have hk := ih hc η hΓ (some (η x)) (fun _ h' => by cases h'; rfl) (hΓ x)
      exact hk.2.2 e h
  | @down _ _ _ _ x _ _ _ _ _ _ ih =>
      intro hc η hΓ e _ h
      have hk := ih hc η hΓ (some (η x)) (fun _ h' => by cases h'; rfl) (hΓ x)
      exact hk.2.1 e h
  | boxDown _ _ ihk ihc =>
      intro hc η hΓ e he h
      simp only [CoFree, Bool.and_eq_true] at hc
      exact (ihk hc.1 η hΓ (some (η _)) (fun _ h' => by cases h'; rfl) (hΓ _)).2.1 e
        (ihc hc.2 η hΓ e he h)
  | cvar => intro hc; simp [CoFree] at hc
  | fix => intro hc; simp [CoFree] at hc

theorem den_mu_iff {α : Type} (obs : Bool) (M : Option α → Label → Option α → Prop)
    {s : Sig} (T : Ty (s,x)) (η : BVar s .var → Option α) (e : Option α) :
    den obs M (.mu T) η e ↔ ∀ a, e = some a → den obs M T (envCons η (some a)) (some a) := by
  cases e with
  | none => exact ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  | some a => exact ⟨fun h b hb => by cases hb; exact h, fun h => h a rfl⟩

/-- The junk element is in every `μ` type. -/
theorem den_mu_junk {α : Type} (obs : Bool) (M : Option α → Label → Option α → Prop)
    {s : Sig} (T : Ty (s,x)) (η : BVar s .var → Option α) : den obs M (.mu T) η none := trivial

/-- No type-member declaration contains the junk element. -/
theorem den_typ_junk {α : Type} {obs : Bool} {M : Option α → Label → Option α → Prop}
    {s : Sig} {A : Label} {S U : Ty s} {η : BVar s .var → Option α} :
    ¬ den obs M (.typ A S U) η none := fun h => nomatch h.1

/-- At subject `none`, a fix-free coercion cannot go from a `μ` type to a type that excludes
the junk element. -/
theorem no_cofree_mu {α : Type} (obs : Bool) (M : Option α → Label → Option α → Prop)
    {Γ : Ctx s} {η : BVar s .var → α} (hΓ : Sat obs M Γ η) {T : Ty (s,x)} {U : Ty s}
    (hU : ¬ den obs M U (fun y => some (η y)) none) :
    ∀ c, CoFree c = true → ¬ CoTy Γ CoEnv.empty none c (.mu T) U :=
  fun _ hc h => hU (den_sound obs M h hc η hΓ none (fun _ h' => nomatch h') trivial)

end Model

/-! # Part (a): `Option` -/

namespace Opt

/-- `pmatch : ∀(U : {U:⊥..⊤}) U.U → (z.T → U.U) → U.U`, at self `z`. -/
abbrev PMAt {s : Sig} (z : BVar s .var) : Ty s :=
  .all (.typ LU .bot .top) (.all (sel .here LU)
    (.all (.all (sel (.there (.there z)) LT) (sel (.there (.there .here)) LU))
      (sel (.there (.there .here)) LU)))

/-- The body of the `Option` type at self `z`. -/
abbrev OptAt {s : Sig} (z : BVar s .var) : Ty s :=
  .and (.typ LT .bot .top) (.and (.fld lisEmpty IFT) (.fld lpmatch (PMAt z)))

/-- `type Option = μ(self. {T:⊥..⊤} ∧ {isEmpty : IFT} ∧ {pmatch : …})`. -/
abbrev OptMu {s : Sig} : Ty s := .mu (OptAt .here)

/-- Precise body of the `none` object at self `n`. -/
abbrev NAt {s : Sig} (n : BVar s .var) : Ty s :=
  .and (.typ LT .bot .bot) (.and (.fld lisEmpty IFT) (.fld lpmatch (PMAt n)))

/-- Precise body of a `some` object at self `z`, element type `A.A`. -/
abbrev SAt {s : Sig} (z A : BVar s .var) : Ty s :=
  .and (.typ LT (sel A LA) (sel A LA))
    (.and (.fld lisEmpty IFT) (.and (.fld lpmatch (PMAt z)) (.fld lget (sel A LA))))

/-- `o.Option ∧ {T : ⊥..⊥}`. -/
abbrev NoneT {s : Sig} (o : BVar s .var) : Ty s :=
  .and (sel o LOption) (.typ LT .bot .bot)

/-- `o.Option ∧ {T : A.A..A.A} ∧ {get : A.A}`. -/
abbrev SomeT {s : Sig} (o A : BVar s .var) : Ty s :=
  .and (.and (sel o LOption) (.typ LT (sel A LA) (sel A LA))) (.fld lget (sel A LA))

/-- `∀(A : {A:⊥..⊤}) ∀(x : A.A) o.Option ∧ {T : A.A..A.A} ∧ {get : A.A}`. -/
abbrev MkT {s : Sig} (o : BVar s .var) : Ty s :=
  .all (.typ LA .bot .top) (.all (sel .here LA) (SomeT (.there (.there o)) (.there .here)))

/-- Implementation type of the module (version 1). -/
abbrev OAt {s : Sig} (o : BVar s .var) : Ty s :=
  .and (.typ LOption OptMu OptMu) (.and (.fld lnone (NoneT o)) (.fld lmkSome (MkT o)))

/-- The exported interface: `Option : ⊥..μ(self. …)`. -/
abbrev OPubAt {s : Sig} (o : BVar s .var) : Ty s :=
  .and (.typ LOption .bot OptMu) (.and (.fld lnone (NoneT o)) (.fld lmkSome (MkT o)))

/-! ## Object literals -/

/-- `pmatch = λU. λa. λf. a` (for `none`), at self `.here`. -/
def pmNone {s : Sig} : Tm (s,x) :=
  .val (.lam (.typ LU .bot .top) (.val (.lam (sel .here LU)
    (.val (.lam (.all (sel (.there (.there .here)) LT) (sel (.there (.there .here)) LU))
      (.ref (.there .here) .id)) .id)) .id)) .id

/-- `pmatch = λU. λa. λf. f s.get` (for `some`), at self `.here`. -/
def pmSome {s : Sig} : Tm (s,x) :=
  .val (.lam (.typ LU .bot .top) (.val (.lam (sel .here LU)
    (.val (.lam (.all (sel (.there (.there .here)) LT) (sel (.there (.there .here)) LU))
      (.let (.proj (.there (.there (.there .here)))
              (.seq .unfold (.andR (.andR (.andR .id)))) lget)
        (.app (.there .here) .id .here
          (.down (.there (.there (.there (.there .here)))) LT (.seq .unfold (.andL .id))))))
      .id)) .id)) .id

abbrev nDefs {s : Sig} : Defs (s,x) :=
  .and (.typ LT .bot) (.and (.trm lisEmpty (.val trueV .id)) (.trm lpmatch pmNone))

/-- `ν(n){T = ⊥; isEmpty = true; pmatch = λU.λa.λf. a}`. -/
def nObj {s : Sig} : Value s := .obj nDefs

/-- `ν(s){T = A.A; isEmpty = false; pmatch = λU.λa.λf. f s.get; get = x}` with `x = .here`,
`A = .there .here`. -/
abbrev sDefs {s : Sig} : Defs ((s,x),x,x) :=
  .and (.typ LT (sel (.there (.there .here)) LA))
    (.and (.trm lisEmpty (.val falseV .id))
      (.and (.trm lpmatch pmSome) (.trm lget (.ref (.there .here) .id))))

def sObj {s : Sig} : Value ((s,x),x) := .obj sDefs

theorem pmNone_typed {Γ : Ctx (s,x)} : Typed Γ (.tm (pmNone (s := s)) (PMAt .here)) :=
  .val (.lam (.val (.lam (.val (.lam (.ref .id)) .id)) .id)) .id

theorem nObj_typed {Γ : Ctx s} : Typed Γ (.val (nObj (s := s)) (.mu (NAt .here))) :=
  .obj (.dand .dtyp (.dand (.dtrm (.val trueV_typed .id)) (.dtrm pmNone_typed) (by dis))
    (by dis))

theorem sObj_typed {Γ : Ctx (s,x)} :
    Typed (Γ.cons (sel .here LA) false) (.val (sObj (s := s)) (.mu (SAt .here (.there (.there .here))))) := by
  refine .obj (.dand .dtyp (.dand (.dtrm (.val falseV_typed .id)) (.dand (.dtrm ?_)
    (.dtrm (.ref .id)) (by dis)) (by dis)) (by dis))
  refine .val (.lam (.val (.lam (.val (.lam ?_) .id)) .id)) .id
  refine .let (.proj (.seq .unfold (.andR (.andR (.andR .id))))) ?_
  exact Typed.app' .id (.down (.seq .unfold (.andL .id))) rfl

/-! ## Version 1: allocation-time packaging -/

/-- `none ▷ (unfold ; T:⊥..⊥ ↝ ⊥..⊤ ; fold ; down o.Option) ∧ (unfold ; T)`, subject `n`;
`o = .there .here`. -/
def cNone {s : Sig} : Co ((s,x),x) 0 :=
  .pair (.seq .unfold (.seq (amap (.typ LT .id .top) .id)
          (.seq .fold (.down (.there .here) LOption (.seq .unfold (.andL .id))))))
        (.seq .unfold (.andL .id))

/-- `some ▷ …`, subject `s`; `A = .there (.there .here)`, `o = .there (.there (.there .here))`. -/
def cSome {s : Sig} : Co ((((s,x),x),x),x) 0 :=
  .pair (.pair (.seq .unfold (.seq (amap (.typ LT .bot .top) (amap .id (.andL .id)))
                  (.seq .fold (.down (.there (.there (.there .here))) LOption
                    (.seq .unfold (.andL .id))))))
               (.seq .unfold (.andL .id)))
        (.seq .unfold (.andR (.andR (.andR .id))))

def noneT {s : Sig} : Tm (s,x) := .val nObj cNone

def mkSomeT {s : Sig} : Tm (s,x) :=
  .val (.lam (.typ LA .bot .top) (.val (.lam (sel .here LA) (.val sObj cSome)) .id)) .id

abbrev oDefs : Defs ([],x) :=
  .and (.typ LOption OptMu) (.and (.trm lnone noneT) (.trm lmkSome mkSomeT))

def oObj : Value [] := .obj oDefs

/-- Module export: `Option : μ..μ ↝ ⊥..μ`, at the new location. -/
def cO : Co ([],x) 0 := .seq .unfold (.seq (amap (.typ LOption .bot .id) (amap .id .id)) .fold)

abbrev Γin : Ctx ([],x) := Ctx.nil.cons (.mu (OAt .here)) true

theorem noneT_typed : Typed Γin (.tm noneT (NoneT .here)) := by
  refine .val nObj_typed ?_
  refine .pair (.seq .unfold (.seq (amap_typed (.typ .id .top) .id)
    (.seq (.fold (T := OptAt .here)) (.down (.seq .unfold (.andL .id)))))) (.seq .unfold (.andL .id))

theorem mkSomeT_typed : Typed Γin (.tm mkSomeT (MkT .here)) := by
  refine .val (.lam (.val (.lam (.val sObj_typed ?_)) .id)) .id
  refine .pair (.pair (.seq .unfold (.seq (amap_typed (.typ .bot .top) (amap_typed .id (.andL .id)))
    (.seq (.fold (T := OptAt .here)) (.down (.seq .unfold (.andL .id)))))) (.seq .unfold (.andL .id)))
    (.seq .unfold (.andR (.andR (.andR .id))))

theorem oObj_typed : Typed Ctx.nil (.val oObj (.mu (OAt .here))) :=
  .obj (.dand .dtyp (.dand (.dtrm noneT_typed) (.dtrm mkSomeT_typed) (by dis)) (by dis))

theorem cO_typed :
    CoTy Γin CoEnv.empty (some .here) cO (Ty.mu (OAt .here)).weaken (Ty.mu (OPubAt .here)).weaken :=
  .seq .unfold (.seq (amap_typed (.typ .bot .id) (amap_typed .id .id)) (.fold (T := OPubAt .here)))

/-- The `Option` module, version 1, typed at its abstract interface. -/
theorem module_typed : Typed Ctx.nil (.tm (.val oObj cO) (.mu (OPubAt .here))) :=
  .val oObj_typed cO_typed

/-- `ν{A = ∀⊤.⊤}` and `ν{U = ∀⊤.⊤}`. -/
def taObj {s : Sig} : Value s := .obj (.typ LA F0)
def tuObj {s : Sig} : Value s := .obj (.typ LU F0)

/-- Client:
```
let o = module; let ta = ν{A = ∀⊤.⊤}; let mk = o.mkSome; let m1 = mk ta
let v = (λu.u) ▷ down ta.A; let r = m1 v                   -- r : o.Option ∧ {T : ta.A..ta.A} ∧ {get : ta.A}
let pm = r.pmatch; let tu = ν{U = ∀⊤.⊤}; let pm1 = pm tu
let dflt = (λu.u) ▷ down tu.U; let pm2 = pm1 dflt
let fn = λ(w : r.T). w ▷ (r.T ↝ ta.A ↝ ∀⊤.⊤ ↝ tu.U); let res = pm2 fn
res ▷ (tu.U ↝ ∀⊤.⊤)
``` -/
def prog : Tm [] :=
  .let (.val oObj cO)
  (.let (.val taObj .id)
  (.let (.proj x1 (.seq .unfold (.andR (.andR .id))) lmkSome)
  (.let (.app x0 .id x1 (.seq .unfold (.typ LA .bot .top)))
  (.let (.val idTop (.down x3 LA .unfold))
  (.let (.app x1 .id x0 .id)
  (.let (.proj x0 (.seq (.andL (.andL (.up x5 LOption (.seq .unfold (.andL .id)))))
                    (.seq .unfold (.andR (.andR .id)))) lpmatch)
  (.let (.val tuObj .id)
  (.let (.app x1 .id x0 (.seq .unfold (.typ LU .bot .top)))
  (.let (.val idTop (.down x2 LU .unfold))
  (.let (.app x1 .id x0 .id)
  (.let (.val (.lam (sel x5 LT)
           (.ref .here (.seq (.up x6 LT (.andL (.andR .id)))
                         (.seq (.up x10 LA .unfold) (.down x4 LU .unfold))))) .id)
  (.let (.app x1 .id x0 .id)
    (.ref x0 (.up x5 LU .unfold))))))))))))))

theorem prog_typed : Typed Ctx.nil (.tm prog F0) := by
  refine .let module_typed ?_
  refine .let (.val (.obj .dtyp) .id) ?_
  refine .let (.proj (.seq .unfold (.andR (.andR .id)))) ?_
  refine .let (Typed.app' .id (.seq .unfold (.typ .bot .top)) rfl) ?_
  refine .let (T := sel x2 LA) (.val idTop_typed (.down .unfold)) ?_
  refine .let (Typed.app' .id .id rfl) ?_
  refine .let (.proj (.seq (.andL (.andL (.up (.seq .unfold (.andL .id)))))
    (.seq .unfold (.andR (.andR .id))))) ?_
  refine .let (.val (.obj .dtyp) .id) ?_
  refine .let (Typed.app' .id (.seq .unfold (.typ .bot .top)) rfl) ?_
  refine .let (T := sel x1 LU) (.val idTop_typed (.down .unfold)) ?_
  refine .let (Typed.app' .id .id rfl) ?_
  refine .let (.val (.lam (.ref (.seq (.up (.andL (.andR .id)))
    (.seq (.up .unfold) (.down .unfold))))) .id) ?_
  refine .let (Typed.app' .id .id rfl) ?_
  exact .ref (.up .unfold)

theorem prog_safe {s : Sig} {st : State s}
    (hs : MSteps (⟨.nil, [], .tm prog⟩ : State []) st) :
    st.Final ∨ ∃ (s' : Sig) (st' : State s'), MStep st st' :=
  safety prog_typed hs

/-! ## Version 2: methods return precise types, the module exports -/

/-- `mkSome : ∀(A) ∀(x : A.A) μ(s. SAt s A)`. -/
abbrev MkPreciseT {s : Sig} : Ty s :=
  .all (.typ LA .bot .top) (.all (sel .here LA) (.mu (SAt .here (.there (.there .here)))))

/-- Precise implementation type of the version-2 module. -/
abbrev O2At {s : Sig} : Ty s :=
  .and (.typ LOption OptMu OptMu) (.and (.fld lnone (.mu (NAt .here))) (.fld lmkSome MkPreciseT))

abbrev oDefs2 : Defs ([],x) :=
  .and (.typ LOption OptMu) (.and (.trm lnone (.val nObj .id))
    (.trm lmkSome (.val (.lam (.typ LA .bot .top) (.val (.lam (sel .here LA) (.val sObj .id)) .id)) .id)))

def oObj2 : Value [] := .obj oDefs2

/-- The version-2 module literal types at its precise implementation type. -/
theorem oObj2_typed : Typed Ctx.nil (.val oObj2 (.mu O2At)) :=
  .obj (.dand .dtyp (.dand (.dtrm (.val nObj_typed .id))
    (.dtrm (.val (.lam (.val (.lam (.val sObj_typed .id)) .id)) .id)) (by dis)) (by dis))

abbrev Γ2 : Ctx ([],x) := Ctx.nil.cons (.mu O2At) true

/-- The context of the `mkSome` result coercion inside `all (all ·)`. -/
abbrev Γ2s : Ctx ((([],x),x),x) := (Γ2.cons (.typ LA .bot .top) false).cons (sel .here LA) false

/-- **Blocked sub-goal (none).**  A coercion at subject `none` from the precise `μ` type of
`none` to the abstract `o.Option ∧ {T : ⊥..⊥}`. -/
def GoalNone : Prop :=
  ∃ c, CoTy Γ2 CoEnv.empty none c (.mu (NAt .here)) (NoneT .here)

/-- **Blocked sub-goal (some).** -/
def GoalSome : Prop :=
  ∃ c, CoTy Γ2s CoEnv.empty none c (.mu (SAt .here (.there (.there .here))))
    (SomeT (.there (.there .here)) (.there .here))

/-- The module-level export reduces to the two subject-free `μ` goals: with them, the packaging
coercion `unfold ; (fld none c ∧ fld mkSome (all id (all id d))) ; fold` types. -/
theorem export2_of_goal (hN : GoalNone) (hS : GoalSome) :
    ∃ c, CoTy Γ2 CoEnv.empty (some .here) c (Ty.mu O2At).weaken (Ty.mu (OPubAt .here)).weaken := by
  obtain ⟨cn, hcn⟩ := hN
  obtain ⟨cs, hcs⟩ := hS
  exact ⟨_, .seq .unfold (.seq (amap_typed (.typ .bot .id) (amap_typed (.fld hcn)
    (.fld (all_empty .id (all_empty .id hcs))))) (.fold (T := OPubAt .here)))⟩

/-- With a subject (the allocation of `none`), the same `μ ↝ o.Option` step is derivable: this is
the coercion used by version 1.  Version 2 lacks only the subject. -/
theorem goalNone_with_subject :
    CoTy (Γ2.cons (.mu (NAt .here)) true) CoEnv.empty (some .here) cNone
      (Ty.mu (NAt .here)).weaken (NoneT (.there .here)) :=
  .pair (.seq .unfold (.seq (amap_typed (.typ .id .top) .id)
    (.seq (.fold (T := OptAt .here)) (.down (.seq .unfold (.andL .id)))))) (.seq .unfold (.andL .id))


/-! ## Version 2 is not derivable without `fix` (junk model) -/

/-- Every type selection is `⊤`. -/
abbrev Mtop : Option Unit → Label → Option Unit → Prop := fun _ _ _ => True

theorem sat_Γ2 (obs : Bool) : Model.Sat obs Mtop Γ2 (fun _ => ()) := by
  intro x; cases x with
  | here => simp [Γ2, Ctx.cons, Ty.weaken, Ty.rename, Model.den, Model.den_mu_iff, Mtop]
  | there y => nomatch y

theorem sat_Γ2s : Model.Sat false Mtop Γ2s (fun _ => ()) := by
  intro x; cases x with
  | here => simp [Γ2, Ctx.cons, Ty.weaken, Ty.rename, Model.den, Model.den_mu_iff, Mtop]
  | there y => cases y with
    | here => simp [Γ2, Ctx.cons, Ty.weaken, Ty.rename, Model.den, Model.den_mu_iff, Mtop]
    | there y => cases y with
      | here => simp [Γ2, Ctx.cons, Ty.weaken, Ty.rename, Model.den, Model.den_mu_iff, Mtop]
      | there y => nomatch y

/-- **No fix-free coercion discharges `GoalNone`.** -/
theorem goalNone_no_cofree :
    ∀ c, Model.CoFree c = true → ¬ CoTy Γ2 CoEnv.empty none c (.mu (NAt .here)) (NoneT .here) :=
  Model.no_cofree_mu false Mtop (sat_Γ2 false) (fun h => Model.den_typ_junk h.2)

/-- **No fix-free coercion discharges `GoalSome`.** -/
theorem goalSome_no_cofree :
    ∀ c, Model.CoFree c = true → ¬ CoTy Γ2s CoEnv.empty none c
      (.mu (SAt .here (.there (.there .here)))) (SomeT (.there (.there .here)) (.there .here)) :=
  Model.no_cofree_mu false Mtop sat_Γ2s (fun h => Model.den_typ_junk h.1.2)

/-- **No fix-free packaging coercion exports the version-2 module** (any coercion at the new
location from the precise type to the interface, not only the shape of `export2_of_goal`). -/
theorem export2_no_cofree :
    ∀ c, Model.CoFree c = true → ¬ CoTy Γ2 CoEnv.empty (some .here) c
      (Ty.mu O2At).weaken (Ty.mu (OPubAt .here)).weaken := by
  intro c hc h
  have h1 := Model.den_sound true Mtop h hc (fun _ => ()) (sat_Γ2 true) (some ())
    (fun _ _ => rfl) (sat_Γ2 true .here)
  simp [Ty.weaken, Ty.rename, Model.den] at h1

end Opt

/-! # Part (b): covariant `List` (WadlerFest 2016) -/

namespace Lst

/-- The body of the `List` type, at self `z`, with the module at `q`. -/
abbrev LBAt {s : Sig} (q z : BVar s .var) : Ty s :=
  .and (.typ LA .bot .top)
  (.and (.fld lisEmpty (.all .top IFT))
  (.and (.fld lhead (.all .top (sel (.there z) LA)))
        (.fld ltail (.all .top (.and (sel (.there q) LList) (.typ LA .bot (sel (.there z) LA)))))))

/-- `type List = μ(self. …)`, with the module at `q`. -/
abbrev LMuAt {s : Sig} (q : BVar s .var) : Ty s := .mu (LBAt (.there q) .here)

/-- Precise body of a `nil`/`cons` object at self `z`, element type `x.A`. -/
abbrev NBAt {s : Sig} (q x z : BVar s .var) : Ty s :=
  .and (.typ LA (sel x LA) (sel x LA))
  (.and (.fld lisEmpty (.all .top IFT))
  (.and (.fld lhead (.all .top (sel (.there z) LA)))
        (.fld ltail (.all .top (.and (sel (.there q) LList) (.typ LA .bot (sel (.there z) LA)))))))

/-- `sci.List ∧ {A : ⊥..x.A}`. -/
abbrev LUp {s : Sig} (q x : BVar s .var) : Ty s := .and (sel q LList) (.typ LA .bot (sel x LA))

/-- `∀(x : {A:⊥..⊤}) sci.List ∧ {A : x.A..x.A}`. -/
abbrev NilT {s : Sig} (q : BVar s .var) : Ty s :=
  .all (.typ LA .bot .top) (.and (sel (.there q) LList) (.typ LA (sel .here LA) (sel .here LA)))

/-- `∀(x) ∀(hd : x.A) ∀(tl : sci.List ∧ {A:⊥..x.A}) sci.List ∧ {A:⊥..x.A}`. -/
abbrev ConsT {s : Sig} (q : BVar s .var) : Ty s :=
  .all (.typ LA .bot .top) (.all (sel .here LA)
    (.all (LUp (.there (.there q)) (.there .here)) (LUp (.there (.there (.there q))) (.there (.there .here)))))

abbrev SciAt {s : Sig} (q : BVar s .var) : Ty s :=
  .and (.typ LList (LMuAt q) (LMuAt q)) (.and (.fld lnil (NilT q)) (.fld lcons (ConsT q)))

abbrev SciPubAt {s : Sig} (q : BVar s .var) : Ty s :=
  .and (.typ LList .bot (LMuAt q)) (.and (.fld lnil (NilT q)) (.fld lcons (ConsT q)))

/-! ## Object literals -/

/-- `λ(u:⊤). z.m u` at self `z = .here`, looping on itself (for `nil.head`, `nil.tail`). -/
def loop {s : Sig} (k : Co (s,x,x) 0) (m : Label) : Tm (s,x) :=
  .val (.lam .top (.let (.proj (.there .here) k m) (.app .here .id (.there .here) .top))) .id

/-- `nil` object at self `.here`, `x = .there .here`. -/
abbrev nilDefs {s : Sig} : Defs (s,x,x,x) :=
  .and (.typ LA (sel (.there .here) LA))
  (.and (.trm lisEmpty (constB trueV))
  (.and (.trm lhead (loop (.seq .unfold (.andR (.andR (.andL .id)))) lhead))
        (.trm ltail (loop (.seq .unfold (.andR (.andR (.andR .id)))) ltail))))

/-- `cons` object at self `.here`; `tl = .there .here`, `hd = x2`, `x = x3`. -/
abbrev consDefs {s : Sig} : Defs (s,x,x,x,x,x) :=
  .and (.typ LA (sel x3 LA))
  (.and (.trm lisEmpty (constB falseV))
  (.and (.trm lhead (.val (.lam .top (.ref x3 (.down x1 LA (.seq .unfold (.andL .id))))) .id))
        (.trm ltail (.val (.lam .top (.ref x2
            (amap .id (.typ LA .id (.down x1 LA (.seq .unfold (.andL .id))))))) .id))))

theorem constB_typed {Γ : Ctx s} {b : Value (s,x)} (hb : ∀ {Γ' : Ctx (s,x)}, Typed Γ' (.val b IFT)) :
    Typed Γ (.tm (constB b) (.all .top IFT)) :=
  .val (.lam (.val hb .id)) .id

theorem nilObj_typed {Γ : Ctx (s,x,x)} :
    Typed Γ (.val (.obj (nilDefs (s := s))) (.mu (NBAt x2 x1 .here))) := by
  refine .obj (.dand .dtyp (.dand (.dtrm (constB_typed trueV_typed)) (.dand (.dtrm ?_) (.dtrm ?_)
    (by dis)) (by dis)) (by dis))
  · refine .val (.lam (.let (.proj (.seq .unfold (.andR (.andR (.andL .id))))) ?_)) .id
    exact Typed.app' .id .top rfl
  · refine .val (.lam (.let (.proj (.seq .unfold (.andR (.andR (.andR .id))))) ?_)) .id
    exact Typed.app' .id .top rfl

theorem consObj_typed {Γ0 : Ctx (s,x)} :
    Typed (((Γ0.cons (.typ LA .bot .top) false).cons (sel .here LA) false).cons (LUp x2 x1) false)
      (.val (.obj (consDefs (s := s))) (.mu (NBAt x4 x3 .here))) := by
  refine .obj (.dand .dtyp (.dand (.dtrm (constB_typed falseV_typed)) (.dand (.dtrm ?_) (.dtrm ?_)
    (by dis)) (by dis)) (by dis))
  · exact .val (.lam (.ref (.down (.seq .unfold (.andL .id))))) .id
  · exact .val (.lam (.ref (amap_typed .id (.typ .id (.down (.seq .unfold (.andL .id))))))) .id

/-! ## Version 1: allocation-time packaging -/

/-- Record coercion `NBAt ↝ LBAt` (`A : x.A..x.A ↝ ⊥..⊤`). -/
abbrev rL {s : Sig} : Co s 0 := amap (.typ LA .bot .top) .id

/-- `nil ▷ (unfold ; rL ; fold ; down sci.List) ∧ (unfold ; A)`; subject `n`, `sci = x2`. -/
def cNil {s : Sig} : Co (s,x,x,x) 0 :=
  .pair (.seq .unfold (.seq rL (.seq .fold (.down x2 LList (.seq .unfold (.andL .id))))))
        (.seq .unfold (.andL .id))

/-- `cons ▷ (unfold ; rL ; fold ; down sci.List) ∧ (unfold ; A ; x.A..x.A ↝ ⊥..x.A)`; `sci = x4`. -/
def cCons {s : Sig} : Co (s,x,x,x,x,x) 0 :=
  .pair (.seq .unfold (.seq rL (.seq .fold (.down x4 LList (.seq .unfold (.andL .id))))))
        (.seq .unfold (.andL (.typ LA .bot .id)))

def nilT {s : Sig} : Tm (s,x) := .val (.lam (.typ LA .bot .top) (.val (.obj nilDefs) cNil)) .id

def consT {s : Sig} : Tm (s,x) :=
  .val (.lam (.typ LA .bot .top) (.val (.lam (sel .here LA)
    (.val (.lam (LUp x2 x1) (.val (.obj consDefs) cCons)) .id)) .id)) .id

abbrev sciDefs : Defs ([],x) :=
  .and (.typ LList (LMuAt .here)) (.and (.trm lnil nilT) (.trm lcons consT))

def sciObj : Value [] := .obj sciDefs

def cSci : Co ([],x) 0 := .seq .unfold (.seq (amap (.typ LList .bot .id) (amap .id .id)) .fold)

abbrev Γin : Ctx ([],x) := Ctx.nil.cons (.mu (SciAt .here)) true

theorem nilT_typed : Typed Γin (.tm nilT (NilT .here)) := by
  refine .val (.lam (.val nilObj_typed ?_)) .id
  exact .pair (.seq .unfold (.seq (amap_typed (.typ .bot .top) .id)
    (.seq (.fold (T := LBAt (.there x2) .here)) (.down (.seq .unfold (.andL .id))))))
    (.seq .unfold (.andL .id))

theorem consT_typed : Typed Γin (.tm consT (ConsT .here)) := by
  refine .val (.lam (.val (.lam (.val (.lam (.val consObj_typed ?_)) .id)) .id)) .id
  exact .pair (.seq .unfold (.seq (amap_typed (.typ .bot .top) .id)
    (.seq (.fold (T := LBAt (.there x4) .here)) (.down (.seq .unfold (.andL .id))))))
    (.seq .unfold (.andL (.typ .bot .id)))

theorem sciObj_typed : Typed Ctx.nil (.val sciObj (.mu (SciAt .here))) :=
  .obj (.dand .dtyp (.dand (.dtrm nilT_typed) (.dtrm consT_typed) (by dis)) (by dis))

theorem cSci_typed :
    CoTy Γin CoEnv.empty (some .here) cSci (Ty.mu (SciAt .here)).weaken
      (Ty.mu (SciPubAt .here)).weaken :=
  .seq .unfold (.seq (amap_typed (.typ .bot .id) (amap_typed .id .id)) (.fold (T := SciPubAt .here)))

/-- The `List` module, version 1, typed at its abstract interface. -/
theorem module_typed : Typed Ctx.nil (.tm (.val sciObj cSci) (.mu (SciPubAt .here))) :=
  .val sciObj_typed cSci_typed

def txObj {s : Sig} : Value s := .obj (.typ LA F0)

/-- Client:
```
let sci = module; let tx = ν{A = ∀⊤.⊤}; let nilf = sci.nil; let l0 = nilf tx
let consf = sci.cons; let c1 = consf tx; let hdv = (λu.u) ▷ down tx.A; let c2 = c1 hdv
let l1 = c2 (l0 ▷ (A : tx.A..tx.A ↝ ⊥..tx.A))              -- l1 : sci.List ∧ {A : ⊥..tx.A}
let h = l1.head; let hv = h l1                              -- hv : l1.A
hv ▷ (l1.A ↝ tx.A ↝ ∀⊤.⊤)
``` -/
def prog : Tm [] :=
  .let (.val sciObj cSci)
  (.let (.val txObj .id)
  (.let (.proj x1 (.seq .unfold (.andR (.andL .id))) lnil)
  (.let (.app x0 .id x1 (.seq .unfold (.typ LA .bot .top)))
  (.let (.proj x3 (.seq .unfold (.andR (.andR .id))) lcons)
  (.let (.app x0 .id x3 (.seq .unfold (.typ LA .bot .top)))
  (.let (.val idTop (.down x5 LA .unfold))
  (.let (.app x1 .id x0 .id)
  (.let (.app x0 .id x4 (amap .id (.typ LA .bot .id)))
  (.let (.proj x0 (.seq (.andL (.up x8 LList (.seq .unfold (.andL .id))))
                    (.seq .unfold (.andR (.andR (.andL .id))))) lhead)
  (.let (.app x0 .id x1 .top)
    (.ref x0 (.seq (.up x2 LA (.andR .id)) (.up x9 LA .unfold)))))))))))))

theorem prog_typed : Typed Ctx.nil (.tm prog F0) := by
  refine .let module_typed ?_
  refine .let (.val (.obj .dtyp) .id) ?_
  refine .let (.proj (.seq .unfold (.andR (.andL .id)))) ?_
  refine .let (Typed.app' .id (.seq .unfold (.typ .bot .top)) rfl) ?_
  refine .let (.proj (.seq .unfold (.andR (.andR .id)))) ?_
  refine .let (Typed.app' .id (.seq .unfold (.typ .bot .top)) rfl) ?_
  refine .let (T := sel x4 LA) (.val idTop_typed (.down .unfold)) ?_
  refine .let (Typed.app' .id .id rfl) ?_
  refine .let (Typed.app' .id (amap_typed .id (.typ .bot .id)) rfl) ?_
  refine .let (.proj (.seq (.andL (.up (.seq .unfold (.andL .id))))
    (.seq .unfold (.andR (.andR (.andL .id)))))) ?_
  refine .let (Typed.app' .id .top rfl) ?_
  exact .ref (.seq (.up (.andR .id)) (.up .unfold))

theorem prog_safe {s : Sig} {st : State s}
    (hs : MSteps (⟨.nil, [], .tm prog⟩ : State []) st) :
    st.Final ∨ ∃ (s' : Sig) (st' : State s'), MStep st st' :=
  safety prog_typed hs

/-! ## Version 2: methods return precise types, the module exports -/

/-- `nil : ∀(x) μ(n. NBAt sci x n)`, `cons : ∀(x) ∀(hd) ∀(tl) μ(c. NBAt sci x c)`. -/
abbrev NilPreciseT {s : Sig} (q : BVar s .var) : Ty s :=
  .all (.typ LA .bot .top) (.mu (NBAt (.there (.there q)) (.there .here) .here))

abbrev ConsPreciseT {s : Sig} (q : BVar s .var) : Ty s :=
  .all (.typ LA .bot .top) (.all (sel .here LA)
    (.all (LUp (.there (.there q)) (.there .here))
      (.mu (NBAt (.there (.there (.there (.there q))))
        (.there (.there (.there .here))) .here))))

abbrev Sci2At {s : Sig} (q : BVar s .var) : Ty s :=
  .and (.typ LList (LMuAt q) (LMuAt q)) (.and (.fld lnil (NilPreciseT q)) (.fld lcons (ConsPreciseT q)))

abbrev sciDefs2 : Defs ([],x) :=
  .and (.typ LList (LMuAt .here))
    (.and (.trm lnil (.val (.lam (.typ LA .bot .top) (.val (.obj nilDefs) .id)) .id))
      (.trm lcons (.val (.lam (.typ LA .bot .top) (.val (.lam (sel .here LA)
        (.val (.lam (LUp x2 x1) (.val (.obj consDefs) .id)) .id)) .id)) .id)))

def sciObj2 : Value [] := .obj sciDefs2

/-- The version-2 module literal types at its precise implementation type. -/
theorem sciObj2_typed : Typed Ctx.nil (.val sciObj2 (.mu (Sci2At .here))) :=
  .obj (.dand .dtyp (.dand (.dtrm (.val (.lam (.val nilObj_typed .id)) .id))
    (.dtrm (.val (.lam (.val (.lam (.val (.lam (.val consObj_typed .id)) .id)) .id)) .id))
    (by dis)) (by dis))

abbrev Γ2 : Ctx ([],x) := Ctx.nil.cons (.mu (Sci2At .here)) true
abbrev Γ2n : Ctx (([],x),x) := Γ2.cons (.typ LA .bot .top) false
abbrev Γ2c : Ctx (((([],x),x),x),x) :=
  ((Γ2.cons (.typ LA .bot .top) false).cons (sel .here LA) false).cons (LUp x2 x1) false

/-- **Blocked sub-goal (nil).** -/
def GoalNil : Prop :=
  ∃ c, CoTy Γ2n CoEnv.empty none c (.mu (NBAt x2 x1 .here))
    (.and (sel x1 LList) (.typ LA (sel .here LA) (sel .here LA)))

/-- **Blocked sub-goal (cons).** -/
def GoalCons : Prop :=
  ∃ c, CoTy Γ2c CoEnv.empty none c (.mu (NBAt x4 x3 .here)) (LUp x3 x2)

theorem export2_of_goal (hN : GoalNil) (hC : GoalCons) :
    ∃ c, CoTy Γ2 CoEnv.empty (some .here) c (Ty.mu (Sci2At .here)).weaken
      (Ty.mu (SciPubAt .here)).weaken := by
  obtain ⟨cn, hcn⟩ := hN
  obtain ⟨cc, hcc⟩ := hC
  exact ⟨_, .seq .unfold (.seq (amap_typed (.typ .bot .id) (amap_typed (.fld (all_empty .id hcn))
    (.fld (all_empty .id (all_empty .id (all_empty .id hcc)))))) (.fold (T := SciPubAt .here)))⟩


/-! ## Version 2 is not derivable without `fix` (junk model) -/

abbrev Mtop : Option Unit → Label → Option Unit → Prop := fun _ _ _ => True

theorem sat_Γ2n : Model.Sat false Mtop Γ2n (fun _ => ()) := by
  intro x; cases x with
  | here => simp [Γ2n, Γ2, Ctx.cons, Ty.weaken, Ty.rename, Model.den, Model.den_mu_iff, Mtop]
  | there y => cases y with
    | here => simp [Γ2n, Γ2, Ctx.cons, Ty.weaken, Ty.rename, Model.den, Model.den_mu_iff, Mtop]
    | there y => nomatch y

theorem sat_Γ2c : Model.Sat false Mtop Γ2c (fun _ => ()) := by
  intro x; cases x with
  | here => simp [Γ2c, Γ2, Ctx.cons, Ty.weaken, Ty.rename, Model.den, Model.den_mu_iff, Mtop]
  | there y => cases y with
    | here => simp [Γ2c, Γ2, Ctx.cons, Ty.weaken, Ty.rename, Model.den, Model.den_mu_iff, Mtop]
    | there y => cases y with
      | here => simp [Γ2c, Γ2, Ctx.cons, Ty.weaken, Ty.rename, Model.den, Model.den_mu_iff, Mtop]
      | there y => cases y with
        | here => simp [Γ2c, Γ2, Ctx.cons, Ty.weaken, Ty.rename, Model.den, Model.den_mu_iff, Mtop]
        | there y => nomatch y

/-- **No fix-free coercion discharges `GoalNil`.** -/
theorem goalNil_no_cofree :
    ∀ c, Model.CoFree c = true → ¬ CoTy Γ2n CoEnv.empty none c (.mu (NBAt x2 x1 .here))
      (.and (sel x1 LList) (.typ LA (sel .here LA) (sel .here LA))) :=
  Model.no_cofree_mu false Mtop sat_Γ2n (fun h => Model.den_typ_junk h.2)

/-- **No fix-free coercion discharges `GoalCons`.** -/
theorem goalCons_no_cofree :
    ∀ c, Model.CoFree c = true → ¬ CoTy Γ2c CoEnv.empty none c (.mu (NBAt x4 x3 .here)) (LUp x3 x2) :=
  Model.no_cofree_mu false Mtop sat_Γ2c (fun h => Model.den_typ_junk h.2)

/-- Selections are `⊤`, except `sci.List`, which holds only the junk element. -/
abbrev Mlist : Option Unit → Label → Option Unit → Prop :=
  fun e A e' => e = some () ∧ A = LList → e' = none

theorem sat_Γ2_obs : Model.Sat true Mlist Γ2 (fun _ => ()) := by
  intro x; cases x with
  | here =>
      simp [Γ2, Ctx.cons, Ty.weaken, Ty.rename, Model.den, Model.den_mu_iff, Mlist]
      intro e' h
      cases e' with
      | none => rfl
      | some a => exact (h a rfl).elim
  | there y => nomatch y

/-- **No fix-free packaging coercion exports the version-2 `List` module.** -/
theorem export2_no_cofree :
    ∀ c, Model.CoFree c = true → ¬ CoTy Γ2 CoEnv.empty (some .here) c
      (Ty.mu (Sci2At .here)).weaken (Ty.mu (SciPubAt .here)).weaken := by
  intro c hc h
  have h1 := Model.den_sound true Mlist h hc (fun _ => ()) sat_Γ2_obs (some ())
    (fun _ _ => rfl) (sat_Γ2_obs .here)
  simp [Ty.weaken, Ty.rename, Model.den] at h1

end Lst

end CoDotFix.Gauntlet.OptionList

import CoPDotEval.Eval
import CoPDotStore.Instantiate

/-!
# Backed states, the store invariant for seals, and backing under substitution (GDOT-4; anchors
at literal locations since GDOT-13)

* `View.Backed`, `St.Backed`: every sealed claim in a view or a state is backed.
* `SealInv Γ Ξ`, the store invariant for seals.  For every seal `(l, A) ↦ m`: the anchor `l` is
  a **literal location**, `Loc Γ l (.mu R)`, and the opened body `R⟨l⟩` has the member
  `{A : V..V}`; the two coercions are typed `m.c : m.L <: V` and `m.d : V <: m.U` at the lookup
  relation; and both are backed by the same table.  The typing may use the claim it justifies:
  `dnS l A m.L` is typed by `C-DnS` and backed by this very entry.
  *Changed for GDOT-13:* the anchor was a root variable `y` with `Γ.lookup y = .mu R`.  A root
  variable is a location, so that is the case `l = .var y`.  An alias of an object is not a
  location, so it is not a second anchor for the object.

**Backing under renaming and substitution** (the generic contract of `GDOT-4.md` section 3).

* `SealRen ρ Ξ₁ Ξ₂`: the renaming takes every anchor to an anchor sealed at the renamed bounds.
  `SealRen.lift`, `SealRen.succ`; `backed_rename_ev`, `backed_rename_co`.
* `SealSub θ Ξ₁ Ξ₂`: two clauses.  `anchor`: the image of every anchor **under the path part of
  the substitution** is an anchor of the target table, sealed at the substituted bounds.  `img`:
  the image of every variable is backed evidence.  The first clause is why a claim stays at an
  anchor: a substitution may put any backed evidence for a variable, but where a seal is claimed
  the path of the image must be sealed in the target.  *Changed for GDOT-13:* the old clause
  asked the image of a sealed root to have a **variable** for its path.  The new one lets a
  sealed self variable go to a nested literal location, with the entry of the target table.
  `SealSub.lift`; `backed_esubst_ev`, `backed_esubst_co`.
* `SealSub.one_lift`: the substitution of the innermost variable, from the lifted table.  No path
  rooted at that variable has a seal there, so its image is unconstrained by the first clause.
* `backed_inst`: so the body of a `mu`, backed in the lifted table, is backed at every path it is
  instantiated at.  No hypothesis on the path.

`Step.backed`: every step keeps a backed state backed, over a store that satisfies `SealInv`.
-/

namespace CoPDotEval

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv Head)
open CoPDotAnn (PEv Co PTy CTy ESub ofPath)

/-! ## Views and states -/

def View.Backed : View s → SealTab s → Prop
  | .bare _, _ => True
  | .wrap k w, Ξ => k.co.Backed Ξ ∧ View.Backed w Ξ
  | .both w₁ w₂, Ξ => View.Backed w₁ Ξ ∧ View.Backed w₂ Ξ
  | .fldI _ _ w, Ξ => View.Backed w Ξ
  | .inj _ _ w, Ξ => View.Backed w Ξ

def St.Backed : St s → SealTab s → Prop
  | .ret w, Ξ => w.Backed Ξ
  | .sel e _, Ξ => St.Backed e Ξ
  | .fldI _ _ e, Ξ => St.Backed e Ξ
  | .sngl e f, Ξ => St.Backed e Ξ ∧ St.Backed f Ξ
  | .selS e _ f, Ξ => St.Backed e Ξ ∧ St.Backed f Ξ
  | .fold e, Ξ => St.Backed e Ξ
  | .unfold e, Ξ => St.Backed e Ξ
  | .both e f, Ξ => St.Backed e Ξ ∧ St.Backed f Ξ
  | .app e c, Ξ => St.Backed e Ξ ∧ c.Backed Ξ
  | .dn e _ f, Ξ => St.Backed e Ξ ∧ St.Backed f Ξ
  | .up e _ f, Ξ => St.Backed e Ξ ∧ St.Backed f Ξ
  | .rp e f, Ξ => St.Backed e Ξ ∧ St.Backed f Ξ
  | .rq e f, Ξ => St.Backed e Ξ ∧ St.Backed f Ξ
  | .sld _ _, _ => True

theorem View.Backed.repath {Ξ : SealTab s} {w : View s} (h : w.Backed Ξ) :
    ∀ p : Path s, (w.repath p).Backed Ξ := by
  induction w with
  | bare _ => intro p; exact trivial
  | wrap k w ih => intro p; exact ⟨h.1, ih h.2 p⟩
  | both w₁ w₂ ih₁ ih₂ => intro p; exact ⟨ih₁ h.1 p, ih₂ h.2 p⟩
  | fldI q a w ih => intro p; exact ih h _
  | inj y A w ih => intro p; exact ih h p

theorem compile_backed {Ξ : SealTab s} : ∀ (P : PEv s), P.Backed Ξ → (compile P).Backed Ξ
  | .var _, _ => trivial
  | .sel P _, h => compile_backed P h
  | .fldI _ _ Q, h => compile_backed Q h
  | .sngl P Q, h => ⟨compile_backed P h.1, compile_backed Q h.2⟩
  | .selS P _ Q, h => ⟨compile_backed P h.1, compile_backed Q h.2⟩
  | .fold _ P, h => compile_backed P h
  | .unfold P, h => compile_backed P h
  | .both P Q, h => ⟨compile_backed P h.1, compile_backed Q h.2⟩
  | .cast P _, h => ⟨compile_backed P h.1, h.2⟩
  | .sld _ _ _ _, _ => trivial

/-- **The store invariant for seals.** -/
structure SealInv {s : Sig} (Γ : Ctx s) (Ξ : SealTab s) : Prop where
  /-- the anchor is a literal location, the member exists in its opened type, and the two
  coercions are typed against the member's definition -/
  typed : ∀ (l : Path s) (A : Label) (m : MemSeal s), Ξ l A = some m →
      ∃ (R : Ty (s,x)) (V : Ty s), Loc Γ l (.mu R) ∧
        Comp (.typ A V V) (R.substPath l) ∧
        CTy (Joinable Γ) Γ m.c m.L V ∧ CTy (Joinable Γ) Γ m.d V m.U
  /-- the two coercions are backed by the table they are in -/
  backed : ∀ (l : Path s) (A : Label) (m : MemSeal s), Ξ l A = some m →
      m.c.Backed Ξ ∧ m.d.Backed Ξ

/-! ## Renaming -/

/-- The renaming takes anchors to anchors, at the renamed bounds. -/
def SealRen (ρ : Rename s₁ s₂) (Ξ₁ : SealTab s₁) (Ξ₂ : SealTab s₂) : Prop :=
  ∀ (l : Path s₁) (A : Label) (m : MemSeal s₁), Ξ₁ l A = some m →
    ∃ m', Ξ₂ (l.rename ρ) A = some m' ∧ m'.L = m.L.rename ρ ∧ m'.U = m.U.rename ρ

/-- An entry of the lifted table is the weakening of an entry of the table: its anchor is a
weakened path (GDOT-13; the accepted `lift_there`). -/
theorem lift_inv {Ξ : SealTab s} {l : Path (s,x)} {A : Label} {m : MemSeal (s,x)}
    (h : Ξ.lift l A = some m) :
    ∃ l₀ m₀, l = l₀.rename Rename.succ ∧ Ξ l₀ A = some m₀ ∧ m = m₀.rename Rename.succ := by
  have h' : (strengthen l).bind (fun l₀ => (Ξ l₀ A).map fun m => m.rename Rename.succ)
      = some m := h
  cases hl : strengthen l with
  | none => rw [hl] at h'; cases h'
  | some l₀ =>
      rw [hl] at h'
      have h'' : (Ξ l₀ A).map (fun m => m.rename Rename.succ) = some m := h'
      cases h₀ : Ξ l₀ A with
      | none => rw [h₀] at h''; cases h''
      | some m₀ =>
          rw [h₀] at h''
          exact ⟨l₀, m₀, strengthen_some hl, h₀, (Option.some.inj h'').symm⟩

theorem lift_of {Ξ : SealTab s} {l : Path s} {A : Label} {m₀ : MemSeal s}
    (h : Ξ l A = some m₀) :
    Ξ.lift (l.rename Rename.succ) A = some (m₀.rename Rename.succ) := by
  show (strengthen (l.rename Rename.succ)).bind
      (fun l₀ => (Ξ l₀ A).map fun m => m.rename Rename.succ) = _
  rw [strengthen_weaken]
  show (Ξ l A).map (fun m => m.rename Rename.succ) = _
  rw [h]
  rfl

theorem SealRen.lift {ρ : Rename s₁ s₂} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    (h : SealRen ρ Ξ₁ Ξ₂) : SealRen (ρ.lift (k := .var)) Ξ₁.lift Ξ₂.lift := by
  intro l A m hm
  obtain ⟨l₀, m₀, el, h₀, e⟩ := lift_inv hm
  subst el; subst e
  obtain ⟨m', hm', eL, eU⟩ := h l₀ A m₀ h₀
  refine ⟨m'.rename Rename.succ, ?_, ?_, ?_⟩
  · have e := Paths.FCdot.Path.weaken_rename (k := .var) l₀ ρ
    show Ξ₂.lift ((l₀.rename Rename.succ).rename ρ.lift) A = _
    rw [show (l₀.rename Rename.succ).rename ρ.lift = (l₀.rename ρ).rename Rename.succ from e]
    exact lift_of hm'
  · show m'.L.rename Rename.succ = (m₀.L.rename Rename.succ).rename ρ.lift
    rw [eL]
    exact (CoPDotStore.Ty.weaken_rename_lift m₀.L ρ).symm
  · show m'.U.rename Rename.succ = (m₀.U.rename Rename.succ).rename ρ.lift
    rw [eU]
    exact (CoPDotStore.Ty.weaken_rename_lift m₀.U ρ).symm

/-- Weakening: the seals of the lifted table are the weakened seals. -/
theorem SealRen.succ (Ξ : SealTab s) : SealRen (Rename.succ (k := .var)) Ξ Ξ.lift :=
  fun _ _ m hm => ⟨m.rename Rename.succ, lift_of hm, rfl, rfl⟩

mutual
theorem backed_rename_ev : ∀ {s₁ s₂ : Sig} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    {ρ : Rename s₁ s₂} (P : PEv s₁), SealRen ρ Ξ₁ Ξ₂ → P.Backed Ξ₁ → (P.rename ρ).Backed Ξ₂
  | _, _, _, _, _, .var _, _, _ => trivial
  | _, _, _, _, _, .sel P _, hρ, h => backed_rename_ev P hρ h
  | _, _, _, _, _, .fldI _ _ Q, hρ, h => backed_rename_ev Q hρ h
  | _, _, _, _, _, .sngl P Q, hρ, h => ⟨backed_rename_ev P hρ h.1, backed_rename_ev Q hρ h.2⟩
  | _, _, _, _, _, .selS P _ Q, hρ, h => ⟨backed_rename_ev P hρ h.1, backed_rename_ev Q hρ h.2⟩
  | _, _, _, _, _, .fold _ P, hρ, h => backed_rename_ev P hρ h
  | _, _, _, _, _, .unfold P, hρ, h => backed_rename_ev P hρ h
  | _, _, _, _, _, .both P Q, hρ, h => ⟨backed_rename_ev P hρ h.1, backed_rename_ev Q hρ h.2⟩
  | _, _, _, _, _, .cast P c, hρ, h => ⟨backed_rename_ev P hρ h.1, backed_rename_co c hρ h.2⟩
  | _, _, _, _, _, .sld p _ _ _, hρ, h => by
      obtain ⟨m, hm, eL, eU⟩ := h
      subst eL; subst eU
      obtain ⟨m', hm', eL', eU'⟩ := hρ p _ m hm
      exact ⟨m', hm', eL', eU'⟩
theorem backed_rename_co : ∀ {s₁ s₂ : Sig} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    {ρ : Rename s₁ s₂} (c : Co s₁), SealRen ρ Ξ₁ Ξ₂ → c.Backed Ξ₁ → (c.rename ρ).Backed Ξ₂
  | _, _, _, _, _, .id, _, _ => trivial
  | _, _, _, _, _, .top, _, _ => trivial
  | _, _, _, _, _, .bot, _, _ => trivial
  | _, _, _, _, _, .seq c d, hρ, h => ⟨backed_rename_co c hρ h.1, backed_rename_co d hρ h.2⟩
  | _, _, _, _, _, .p1, _, _ => trivial
  | _, _, _, _, _, .p2, _, _ => trivial
  | _, _, _, _, _, .pair c d, hρ, h => ⟨backed_rename_co c hρ h.1, backed_rename_co d hρ h.2⟩
  | _, _, _, _, _, .fld _ c, hρ, h => backed_rename_co c hρ h
  | _, _, _, _, _, .typ _ c d, hρ, h => ⟨backed_rename_co c hρ h.1, backed_rename_co d hρ h.2⟩
  | _, _, _, _, _, .all c d, hρ, h =>
      ⟨backed_rename_co c hρ h.1, backed_rename_co d hρ.lift h.2⟩
  | _, _, _, _, _, .dn R _, hρ, h => backed_rename_ev R hρ h
  | _, _, _, _, _, .up R _, hρ, h => backed_rename_ev R hρ h
  | _, _, _, _, _, .rp P Q _, hρ, h => ⟨backed_rename_ev P hρ h.1, backed_rename_ev Q hρ h.2⟩
  | _, _, _, _, _, .rq P Q _, hρ, h => ⟨backed_rename_ev P hρ h.1, backed_rename_ev Q hρ h.2⟩
  | _, _, _, _, _, .mu c, hρ, h => backed_rename_co c hρ.lift h
  | _, _, _, _, _, .dnS p _ _, hρ, h => by
      obtain ⟨m, hm, eL⟩ := h
      subst eL
      obtain ⟨m', hm', eL', _⟩ := hρ p _ m hm
      exact ⟨m', hm', eL'⟩
end

/-! ## Substitution -/

/-- The contract of a substitution on seals. -/
structure SealSub (θ : ESub s₁ s₂) (Ξ₁ : SealTab s₁) (Ξ₂ : SealTab s₂) : Prop where
  /-- **anchor-preserving** (GDOT-13): the image of an anchor under the path part of the
  substitution is an anchor of the target, sealed at the substituted bounds.  The image need not
  be a variable: a sealed self variable may go to a nested literal location. -/
  anchor : ∀ (l : Path s₁) (A : Label) (m : MemSeal s₁), Ξ₁ l A = some m →
      ∃ m', Ξ₂ (l.subst θ.paths) A = some m' ∧
        m'.L = m.L.subst θ.paths ∧ m'.U = m.U.subst θ.paths
  /-- every image is backed evidence -/
  img : ∀ y : BVar s₁ .var, (θ.var y).Backed Ξ₂

theorem SealSub.lift {θ : ESub s₁ s₂} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    (h : SealSub θ Ξ₁ Ξ₂) : SealSub θ.lift Ξ₁.lift Ξ₂.lift where
  anchor := by
    intro l A m hm
    obtain ⟨l₀, m₀, el, h₀, e⟩ := lift_inv hm
    subst el; subst e
    obtain ⟨m', hm', eL, eU⟩ := h.anchor l₀ A m₀ h₀
    refine ⟨m'.rename Rename.succ, ?_, ?_, ?_⟩
    · rw [ESub.lift_paths]
      have e := Paths.FCdot.Path.weaken_subst_lift l₀ θ.paths
      rw [show (l₀.rename Rename.succ).subst θ.paths.lift
        = (l₀.subst θ.paths).rename Rename.succ from e]
      exact lift_of hm'
    · show m'.L.rename Rename.succ = (m₀.L.rename Rename.succ).subst θ.lift.paths
      rw [eL, ESub.lift_paths]
      exact (CoPDotStore.Ty.weaken_subst_lift m₀.L θ.paths).symm
    · show m'.U.rename Rename.succ = (m₀.U.rename Rename.succ).subst θ.lift.paths
      rw [eU, ESub.lift_paths]
      exact (CoPDotStore.Ty.weaken_subst_lift m₀.U θ.paths).symm
  img := by
    intro y
    cases y with
    | here => exact trivial
    | there y => exact backed_rename_ev _ (SealRen.succ Ξ₂) (h.img y)

mutual
theorem backed_esubst_ev : ∀ {s₁ s₂ : Sig} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    {θ : ESub s₁ s₂} (P : PEv s₁), SealSub θ Ξ₁ Ξ₂ → P.Backed Ξ₁ → (P.esubst θ).Backed Ξ₂
  | _, _, _, _, _, .var y, hθ, _ => hθ.img y
  | _, _, _, _, _, .sel P _, hθ, h => backed_esubst_ev P hθ h
  | _, _, _, _, _, .fldI _ _ Q, hθ, h => backed_esubst_ev Q hθ h
  | _, _, _, _, _, .sngl P Q, hθ, h => ⟨backed_esubst_ev P hθ h.1, backed_esubst_ev Q hθ h.2⟩
  | _, _, _, _, _, .selS P _ Q, hθ, h => ⟨backed_esubst_ev P hθ h.1, backed_esubst_ev Q hθ h.2⟩
  | _, _, _, _, _, .fold _ P, hθ, h => backed_esubst_ev P hθ h
  | _, _, _, _, _, .unfold P, hθ, h => backed_esubst_ev P hθ h
  | _, _, _, _, _, .both P Q, hθ, h => ⟨backed_esubst_ev P hθ h.1, backed_esubst_ev Q hθ h.2⟩
  | _, _, _, _, _, .cast P c, hθ, h => ⟨backed_esubst_ev P hθ h.1, backed_esubst_co c hθ h.2⟩
  | _, _, _, _, _, .sld p _ _ _, hθ, h => by
      obtain ⟨m, hm, eL, eU⟩ := h
      subst eL; subst eU
      obtain ⟨m', hm', eL', eU'⟩ := hθ.anchor p _ m hm
      exact ⟨m', hm', eL', eU'⟩
theorem backed_esubst_co : ∀ {s₁ s₂ : Sig} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    {θ : ESub s₁ s₂} (c : Co s₁), SealSub θ Ξ₁ Ξ₂ → c.Backed Ξ₁ → (c.esubst θ).Backed Ξ₂
  | _, _, _, _, _, .id, _, _ => trivial
  | _, _, _, _, _, .top, _, _ => trivial
  | _, _, _, _, _, .bot, _, _ => trivial
  | _, _, _, _, _, .seq c d, hθ, h => ⟨backed_esubst_co c hθ h.1, backed_esubst_co d hθ h.2⟩
  | _, _, _, _, _, .p1, _, _ => trivial
  | _, _, _, _, _, .p2, _, _ => trivial
  | _, _, _, _, _, .pair c d, hθ, h => ⟨backed_esubst_co c hθ h.1, backed_esubst_co d hθ h.2⟩
  | _, _, _, _, _, .fld _ c, hθ, h => backed_esubst_co c hθ h
  | _, _, _, _, _, .typ _ c d, hθ, h => ⟨backed_esubst_co c hθ h.1, backed_esubst_co d hθ h.2⟩
  | _, _, _, _, _, .all c d, hθ, h =>
      ⟨backed_esubst_co c hθ h.1, backed_esubst_co d hθ.lift h.2⟩
  | _, _, _, _, _, .dn R _, hθ, h => backed_esubst_ev R hθ h
  | _, _, _, _, _, .up R _, hθ, h => backed_esubst_ev R hθ h
  | _, _, _, _, _, .rp P Q _, hθ, h => ⟨backed_esubst_ev P hθ h.1, backed_esubst_ev Q hθ h.2⟩
  | _, _, _, _, _, .rq P Q _, hθ, h => ⟨backed_esubst_ev P hθ h.1, backed_esubst_ev Q hθ h.2⟩
  | _, _, _, _, _, .mu c, hθ, h => backed_esubst_co c hθ.lift h
  | _, _, _, _, _, .dnS p _ _, hθ, h => by
      obtain ⟨m, hm, eL⟩ := h
      subst eL
      obtain ⟨m', hm', eL', _⟩ := hθ.anchor p _ m hm
      exact ⟨m', hm', eL'⟩
end

theorem ofPath_backed (Ξ : SealTab s) : ∀ l : Path s, (ofPath l).Backed Ξ
  | .var _ => trivial
  | .sel p _ => ofPath_backed Ξ p

/-- The substitution of the innermost variable by backed evidence, from the lifted table. -/
theorem SealSub.one_lift (Ξ : SealTab s) {Q : PEv s} (hQ : Q.Backed Ξ) :
    SealSub (ESub.one Q) Ξ.lift Ξ where
  anchor := by
    intro l A m hm
    obtain ⟨l₀, m₀, el, h₀, e⟩ := lift_inv hm
    subst el; subst e
    refine ⟨m₀, ?_, ?_, ?_⟩
    · rw [ESub.one_paths, Paths.FCdot.Path.subst_one]
      have e := Paths.FCdot.Path.weaken_substPath l₀ Q.path
      rw [show (l₀.rename Rename.succ).substPath Q.path = l₀ from e]
      exact h₀
    · show m₀.L = (m₀.L.rename Rename.succ).subst (ESub.one Q).paths
      rw [ESub.one_paths]
      exact (PDot.Source.Ty.weaken_substPath m₀.L Q.path).symm
    · show m₀.U = (m₀.U.rename Rename.succ).subst (ESub.one Q).paths
      rw [ESub.one_paths]
      exact (PDot.Source.Ty.weaken_substPath m₀.U Q.path).symm
  img := by
    intro y
    cases y with
    | here => exact hQ
    | there y => exact trivial

/-- **The body of a `mu` is backed at every instantiation.**  No hypothesis on the path. -/
theorem backed_inst {Ξ : SealTab s} {c : Co (s,x)} (h : c.Backed Ξ.lift) (l : Path s) :
    (c.inst l).Backed Ξ :=
  backed_esubst_co c (SealSub.one_lift Ξ (ofPath_backed Ξ l)) h

/-! ## Steps keep backing -/

/-- **Every step keeps a backed state backed.**  The two steps that take a coercion out of the
store, `sld` and `up_force`, take a backed one (`SealInv.backed`); the step for `mu` instantiates
a backed body (`backed_inst`). -/
theorem Step.backed {Γ : Ctx s} {Ξ : SealTab s} (hI : SealInv Γ Ξ) {e e' : St s}
    (hs : Step Γ Ξ e e') : e.Backed Ξ → e'.Backed Ξ := by
  induction hs with
  | sel_c _ ih => exact ih
  | fldI_c _ ih => exact ih
  | sngl_l _ ih => exact fun h => ⟨ih h.1, h.2⟩
  | sngl_r _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | selS_l _ ih => exact fun h => ⟨ih h.1, h.2⟩
  | selS_r _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | fold_c _ ih => exact ih
  | unfold_c _ ih => exact ih
  | both_l _ ih => exact fun h => ⟨ih h.1, h.2⟩
  | both_r _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | app_c _ ih => exact fun h => ⟨ih h.1, h.2⟩
  | dn_l _ ih => exact fun h => ⟨ih h.1, h.2⟩
  | dn_r _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | up_l _ ih => exact fun h => ⟨ih h.1, h.2⟩
  | up_r _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | rp_l _ ih => exact fun h => ⟨ih h.1, h.2⟩
  | rp_r _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | rq_l _ ih => exact fun h => ⟨ih h.1, h.2⟩
  | rq_r _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | sel_bare => exact fun _ => trivial
  | sel_fld => exact fun h => ⟨h.2, h.1⟩
  | sel_fldI _ => exact fun h => h
  | fldI_ret => exact fun h => h
  | sngl_ret => exact fun h => View.Backed.repath h.2 _
  | selS_ret => exact fun _ => trivial
  | fold_ret => exact fun h => h
  | unfold_ret => exact fun h => h
  | both_ret => exact fun h => h
  | app_id => exact fun h => h.1
  | app_top => exact fun h => h.1
  | app_seq => exact fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  | app_p1_pair => exact fun h => ⟨h.1.2, h.1.1.1⟩
  | app_p2_pair => exact fun h => ⟨h.1.2, h.1.1.2⟩
  | app_p1_both => exact fun h => h.1.1
  | app_p2_both _ => exact fun h => h.1.2
  | app_p1_bare => exact fun _ => trivial
  | app_p2_bare => exact fun _ => trivial
  | app_pair => exact fun h => ⟨h.2, h.1⟩
  | app_fld => exact fun h => ⟨h.2, h.1⟩
  | app_typ => exact fun h => ⟨h.2, h.1⟩
  | app_all => exact fun h => ⟨h.2, h.1⟩
  | app_dn => exact fun h => ⟨h.1, compile_backed _ h.2⟩
  | app_up => exact fun h => ⟨h.1, compile_backed _ h.2⟩
  | dn_typ => exact fun h => ⟨⟨h.1, h.2.1.1⟩, h.2.2⟩
  | dn_bare => exact fun h => h.1
  | up_typ => exact fun h => ⟨⟨h.1, h.2.2⟩, h.2.1.2⟩
  | up_bare _ => exact fun h => h.1
  | up_force _ hm => exact fun h => ⟨h.1, (hI.backed _ _ _ hm).1⟩
  | up_skip _ _ _ => exact fun h => h.1
  | app_rp => exact fun h => ⟨h.1, compile_backed _ h.2.1⟩
  | app_rq => exact fun h => ⟨h.1, compile_backed _ h.2.1⟩
  | rp_ret => exact fun h => h.1
  | rq_ret => exact fun h => h.1
  | app_mu _ => exact fun h => ⟨h.1, backed_inst h.2 _⟩
  | app_dnS => exact fun h => h.1
  | sld hm => exact fun _ => ⟨hI.backed _ _ _ hm, trivial⟩

end CoPDotEval

import CoPDotStore.Substitution
import CoPDotEval.Normal

/-!
# The machine's instances of the substitution theorem

Each is a substitution checked against (S1) and (S2), with its relation hypotheses stated.

* `*.of_id`: an identity substitution that satisfies the contract transfers a judgment unchanged.
  Two uses: **relation enlargement** `*.mono` (hypothesis `J ⊆ J'`), and **context conversion**
  `*.conv_ctx` (hypothesis `CtxConv J Γ' Γ`, any relation), with `conv_entry` for the newest entry
  and `conv_entry_under` beneath a further binder (admissible `J`).
* **Argument and let-path substitution**: `SubTyped.one`, from `(J↑; Γ, z : S)` to `(J; Γ)` for
  reflexive `J`; `PTy.subst_arg`, `CTy.subst_arg`, `TTy.subst_arg`.
* **Self opening into an existing context**: `SubTyped.oneSelf`, from `(J↑; Γ, z :ˢ T)` to `(J; Γ)`
  for reflexive `J` and evidence `W : T⟨W.path⟩`; `DsTy.open_self`.  This is the opening of a
  stored literal: the store variable already exists.
* **Allocation narrowing**: `SubTyped.narrow`, from `(J↑; Γ, z : T)` to `(J₂; Γ, z : V)` for
  `J↑ ⊆ J₂` and `c : V <: T`; `TTy.narrow`.
* **Root-self opening at allocation**: `SubTyped.openRoot`, from `(J₁; Γ, z :ˢ T)` to
  `(J₂; Γ, x : μ(z. T))` for `J₁ ⊆ J₂`; `DsTy.open_root`.
* **The full `all` inversion**: `CTy.inv_all_full` and `CTy.inv_all_gen`, the domain coercion and
  the codomain coercion typed under the requested domain, endpoint conversions absorbed.
-/

namespace CoPDotStore

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open CoPDotProbe (PRel Conv)
open CoPDotAnn

theorem Dec.subst_id (D : Dec s) : D.subst (PathSubst.ofRename Rename.id) = D := by
  rw [Dec.subst_ofRename, Dec.rename_id]

/-! ## Identity substitutions -/

section OfId

variable {s : Sig} {J J' : PRel s} {Γ Γ' : Ctx s} (hθ : SubTyped ESub.id J Γ J' Γ')
include hθ

theorem _root_.CoPDotAnn.PTy.of_id {P : PEv s} {T : Ty s} (h : PTy J Γ P T) : PTy J' Γ' P T := by
  have h' := h.esubst hθ
  simp only [PEv.esubst_id, ESub.id_paths, CoPDotAnn.Ty.subst_id] at h'
  exact h'

theorem _root_.CoPDotAnn.CTy.of_id {c : Co s} {S T : Ty s} (h : CTy J Γ c S T) :
    CTy J' Γ' c S T := by
  have h' := h.esubst hθ
  simp only [Co.esubst_id, ESub.id_paths, CoPDotAnn.Ty.subst_id] at h'
  exact h'

theorem _root_.CoPDotAnn.TTy.of_id {t : ATm s} {T : Ty s} (h : TTy J Γ t T) : TTy J' Γ' t T := by
  have h' := h.esubst hθ
  simp only [ATm.esubst_id, ESub.id_paths, CoPDotAnn.Ty.subst_id] at h'
  exact h'

theorem _root_.CoPDotAnn.VTy.of_id {v : AVal s} {T : Ty s} (h : VTy J Γ v T) : VTy J' Γ' v T := by
  have h' := h.esubst hθ
  simp only [AVal.esubst_id, ESub.id_paths, CoPDotAnn.Ty.subst_id] at h'
  exact h'

theorem _root_.CoPDotAnn.DTy.of_id {r : Path s} {d : ADef s} {D : Dec s} (h : DTy J Γ r d D) :
    DTy J' Γ' r d D := by
  have h' := h.esubst hθ
  simp only [ADef.esubst_id, ESub.id_paths, CoPDotAnn.Path.subst_id, Dec.subst_id] at h'
  exact h'

theorem _root_.CoPDotAnn.DsTy.of_id {r : Path s} {ds : ADefs s} {T : Ty s}
    (h : DsTy J Γ r ds T) : DsTy J' Γ' r ds T := by
  have h' := h.esubst hθ
  simp only [ADefs.esubst_id, ESub.id_paths, CoPDotAnn.Path.subst_id,
    CoPDotAnn.Ty.subst_id] at h'
  exact h'

end OfId

/-! ## Relation enlargement -/

theorem SubTyped.id_mono {s : Sig} {J J' : PRel s} (hJ : ∀ p q, J p q → J' p q) (Γ : Ctx s) :
    SubTyped ESub.id J Γ J' Γ where
  var := by
    intro y
    show PTy J' Γ (.var y) ((Γ.lookup y).subst ESub.id.paths)
    rw [ESub.id_paths, CoPDotAnn.Ty.subst_id]
    exact .var
  rel := by
    rw [ESub.id_paths]
    intro p q h
    rw [CoPDotAnn.Path.subst_id, CoPDotAnn.Path.subst_id]
    exact hJ p q h

section Mono

variable {s : Sig} {J J' : PRel s} (hJ : ∀ p q, J p q → J' p q) {Γ : Ctx s}
include hJ

theorem _root_.CoPDotAnn.PTy.mono {P : PEv s} {T : Ty s} (h : PTy J Γ P T) : PTy J' Γ P T :=
  h.of_id (SubTyped.id_mono hJ Γ)
theorem _root_.CoPDotAnn.CTy.mono {c : Co s} {S T : Ty s} (h : CTy J Γ c S T) : CTy J' Γ c S T :=
  h.of_id (SubTyped.id_mono hJ Γ)
theorem _root_.CoPDotAnn.TTy.mono {t : ATm s} {T : Ty s} (h : TTy J Γ t T) : TTy J' Γ t T :=
  h.of_id (SubTyped.id_mono hJ Γ)
theorem _root_.CoPDotAnn.VTy.mono {v : AVal s} {T : Ty s} (h : VTy J Γ v T) : VTy J' Γ v T :=
  h.of_id (SubTyped.id_mono hJ Γ)
theorem _root_.CoPDotAnn.DTy.mono {r : Path s} {d : ADef s} {D : Dec s} (h : DTy J Γ r d D) :
    DTy J' Γ r d D :=
  h.of_id (SubTyped.id_mono hJ Γ)
theorem _root_.CoPDotAnn.DsTy.mono {r : Path s} {ds : ADefs s} {T : Ty s}
    (h : DsTy J Γ r ds T) : DsTy J' Γ r ds T :=
  h.of_id (SubTyped.id_mono hJ Γ)

end Mono

/-! ## Conversion of a context -/

/-- `Γ'` is a conversion of `Γ`: each variable's type in `Γ'` converts to its type in `Γ`. -/
def CtxConv {s : Sig} (J : PRel s) (Γ' Γ : Ctx s) : Prop :=
  ∀ y : BVar s .var, Conv J (Γ'.lookup y) (Γ.lookup y)

theorem CtxConv.refl {s : Sig} {J : PRel s} (hJ : ∀ p, J p p) (Γ : Ctx s) : CtxConv J Γ Γ :=
  fun _ => Conv.refl_of hJ _

theorem CtxConv.cons {s : Sig} {J : PRel s} {Γ' Γ : Ctx s} (hΓ : CtxConv J Γ' Γ) {S' S : Ty s}
    (hS : Conv J S' S) : CtxConv J.lift (Γ'.cons S') (Γ.cons S) := by
  intro y
  cases y with
  | here => exact hS.weaken
  | there y => exact (hΓ y).weaken

theorem CtxConv.consSelf {s : Sig} {J : PRel s} {Γ' Γ : Ctx s} (hΓ : CtxConv J Γ' Γ)
    {T' T : Ty (s,x)} (hT : Conv J.lift T' T) :
    CtxConv J.lift (Γ'.consSelf T') (Γ.consSelf T) := by
  intro y
  cases y with
  | here => exact hT
  | there y => exact (hΓ y).weaken

theorem SubTyped.id_conv {s : Sig} {J : PRel s} {Γ' Γ : Ctx s} (hΓ : CtxConv J Γ' Γ) :
    SubTyped ESub.id J Γ J Γ' where
  var := by
    intro y
    show PTy J Γ' (.var y) ((Γ.lookup y).subst ESub.id.paths)
    rw [ESub.id_paths, CoPDotAnn.Ty.subst_id]
    exact .conv .var (hΓ y)
  rel := by
    rw [ESub.id_paths]
    intro p q h
    rw [CoPDotAnn.Path.subst_id, CoPDotAnn.Path.subst_id]
    exact h

theorem _root_.CoPDotAnn.PTy.conv_ctx {s : Sig} {J : PRel s} {Γ' Γ : Ctx s}
    (hΓ : CtxConv J Γ' Γ) {P : PEv s} {T : Ty s} (h : PTy J Γ P T) : PTy J Γ' P T :=
  h.of_id (SubTyped.id_conv hΓ)
theorem _root_.CoPDotAnn.CTy.conv_ctx {s : Sig} {J : PRel s} {Γ' Γ : Ctx s}
    (hΓ : CtxConv J Γ' Γ) {c : Co s} {S T : Ty s} (h : CTy J Γ c S T) : CTy J Γ' c S T :=
  h.of_id (SubTyped.id_conv hΓ)
theorem _root_.CoPDotAnn.TTy.conv_ctx {s : Sig} {J : PRel s} {Γ' Γ : Ctx s}
    (hΓ : CtxConv J Γ' Γ) {t : ATm s} {T : Ty s} (h : TTy J Γ t T) : TTy J Γ' t T :=
  h.of_id (SubTyped.id_conv hΓ)
theorem _root_.CoPDotAnn.VTy.conv_ctx {s : Sig} {J : PRel s} {Γ' Γ : Ctx s}
    (hΓ : CtxConv J Γ' Γ) {v : AVal s} {T : Ty s} (h : VTy J Γ v T) : VTy J Γ' v T :=
  h.of_id (SubTyped.id_conv hΓ)
theorem _root_.CoPDotAnn.DsTy.conv_ctx {s : Sig} {J : PRel s} {Γ' Γ : Ctx s}
    (hΓ : CtxConv J Γ' Γ) {r : Path s} {ds : ADefs s} {T : Ty s} (h : DsTy J Γ r ds T) :
    DsTy J Γ' r ds T :=
  h.of_id (SubTyped.id_conv hΓ)

/-- Conversion of the newest entry. -/
theorem _root_.CoPDotAnn.CTy.conv_entry {s : Sig} {J : PRel s} (hJ : J.Admissible) {Γ : Ctx s}
    {S S' : Ty s} (hS : Conv J S S') {c : Co (s,x)} {T U : Ty (s,x)}
    (h : CTy J.lift (Γ.cons S) c T U) : CTy J.lift (Γ.cons S') c T U :=
  h.conv_ctx ((CtxConv.refl hJ.refl Γ).cons (hS.symm hJ))

theorem _root_.CoPDotAnn.TTy.conv_entry {s : Sig} {J : PRel s} (hJ : J.Admissible) {Γ : Ctx s}
    {S S' : Ty s} (hS : Conv J S S') {t : ATm (s,x)} {T : Ty (s,x)}
    (h : TTy J.lift (Γ.cons S) t T) : TTy J.lift (Γ.cons S') t T :=
  h.conv_ctx ((CtxConv.refl hJ.refl Γ).cons (hS.symm hJ))

/-- Conversion of an entry beneath a further binder whose type may mention it. -/
theorem _root_.CoPDotAnn.TTy.conv_entry_under {s : Sig} {J : PRel s} (hJ : J.Admissible)
    {Γ : Ctx s} {S S' : Ty s} (hS : Conv J S S') (U : Ty (s,x)) {t : ATm (s,x,x)}
    {T : Ty (s,x,x)} (h : TTy J.lift.lift ((Γ.cons S).cons U) t T) :
    TTy J.lift.lift ((Γ.cons S').cons U) t T :=
  h.conv_ctx (((CtxConv.refl hJ.refl Γ).cons (hS.symm hJ)).cons (Conv.refl_lift U))

theorem _root_.CoPDotAnn.CTy.conv_entry_under {s : Sig} {J : PRel s} (hJ : J.Admissible)
    {Γ : Ctx s} {S S' : Ty s} (hS : Conv J S S') (U : Ty (s,x)) {c : Co (s,x,x)}
    {T₁ T₂ : Ty (s,x,x)} (h : CTy J.lift.lift ((Γ.cons S).cons U) c T₁ T₂) :
    CTy J.lift.lift ((Γ.cons S').cons U) c T₁ T₂ :=
  h.conv_ctx (((CtxConv.refl hJ.refl Γ).cons (hS.symm hJ)).cons (Conv.refl_lift U))

/-! ## Argument substitution, and self opening into an existing context -/

/-- Clause (S2) of `[z := q]`, from `J↑` to `J`, for reflexive `J`. -/
theorem one_rel {s : Sig} {J : PRel s} (hJ : ∀ p, J p p) (q : Path s) :
    ∀ a b, J.lift a b → J (a.subst (PathSubst.one q)) (b.subst (PathSubst.one q)) := by
  intro a b hab
  cases hab with
  | refl => exact hJ _
  | weaken h =>
      rw [Path.subst_one, Path.subst_one, Path.weaken_substPath, Path.weaken_substPath]
      exact h

/-- `[z := Q] : (J↑; Γ, z : S) ⇒ (J; Γ)` when `Q : S`. -/
theorem SubTyped.one {s : Sig} {J : PRel s} (hJ : ∀ p, J p p) {Γ : Ctx s} {S : Ty s} {Q : PEv s}
    (hQ : PTy J Γ Q S) : SubTyped (ESub.one Q) J.lift (Γ.cons S) J Γ where
  var := by
    intro y
    cases y with
    | here =>
        show PTy J Γ Q (S.weaken.subst (ESub.one Q).paths)
        rw [ESub.one_paths]
        have e : S.weaken.subst (PathSubst.one Q.path) = S := Ty.weaken_substPath S Q.path
        rw [e]
        exact hQ
    | there y =>
        show PTy J Γ (.var y) ((Γ.lookup y).weaken.subst (ESub.one Q).paths)
        rw [ESub.one_paths]
        have e : (Γ.lookup y).weaken.subst (PathSubst.one Q.path) = Γ.lookup y :=
          Ty.weaken_substPath _ Q.path
        rw [e]
        exact .var
  rel := by
    rw [ESub.one_paths]
    exact one_rel hJ Q.path

/-- `[z := W] : (J↑; Γ, z :ˢ T) ⇒ (J; Γ)` when `W : T⟨W.path⟩`: the self of a literal is replaced
by evidence for the path where the literal is, typed at the annotation opened there. -/
theorem SubTyped.oneSelf {s : Sig} {J : PRel s} (hJ : ∀ p, J p p) {Γ : Ctx s} {T : Ty (s,x)}
    {W : PEv s} (hW : PTy J Γ W (T.substPath W.path)) :
    SubTyped (ESub.one W) J.lift (Γ.consSelf T) J Γ where
  var := by
    intro y
    cases y with
    | here =>
        show PTy J Γ W (T.subst (ESub.one W).paths)
        rw [ESub.one_paths]
        exact hW
    | there y =>
        show PTy J Γ (.var y) ((Γ.lookup y).weaken.subst (ESub.one W).paths)
        rw [ESub.one_paths]
        have e : (Γ.lookup y).weaken.subst (PathSubst.one W.path) = Γ.lookup y :=
          Ty.weaken_substPath _ W.path
        rw [e]
        exact .var
  rel := by
    rw [ESub.one_paths]
    exact one_rel hJ W.path

theorem _root_.CoPDotAnn.PTy.subst_arg {s : Sig} {J : PRel s} (hJ : ∀ p, J p p) {Γ : Ctx s}
    {S : Ty s} {P : PEv (s,x)} {T : Ty (s,x)} {Q : PEv s} (h : PTy J.lift (Γ.cons S) P T)
    (hQ : PTy J Γ Q S) : PTy J Γ (P.esubst (ESub.one Q)) (T.substPath Q.path) := by
  have h' := h.esubst (SubTyped.one hJ hQ)
  rw [ESub.one_paths] at h'
  exact h'

theorem _root_.CoPDotAnn.CTy.subst_arg {s : Sig} {J : PRel s} (hJ : ∀ p, J p p) {Γ : Ctx s}
    {S : Ty s} {c : Co (s,x)} {T U : Ty (s,x)} {Q : PEv s} (h : CTy J.lift (Γ.cons S) c T U)
    (hQ : PTy J Γ Q S) :
    CTy J Γ (c.esubst (ESub.one Q)) (T.substPath Q.path) (U.substPath Q.path) := by
  have h' := h.esubst (SubTyped.one hJ hQ)
  rw [ESub.one_paths] at h'
  exact h'

/-- Argument and let-path substitution for terms. -/
theorem _root_.CoPDotAnn.TTy.subst_arg {s : Sig} {J : PRel s} (hJ : ∀ p, J p p) {Γ : Ctx s}
    {S : Ty s} {t : ATm (s,x)} {T : Ty (s,x)} {Q : PEv s} (h : TTy J.lift (Γ.cons S) t T)
    (hQ : PTy J Γ Q S) : TTy J Γ (t.esubst (ESub.one Q)) (T.substPath Q.path) := by
  have h' := h.esubst (SubTyped.one hJ hQ)
  rw [ESub.one_paths] at h'
  exact h'

/-- Definitions typed under a self binder, opened at evidence for the literal's path. -/
theorem _root_.CoPDotAnn.DsTy.open_self {s : Sig} {J : PRel s} (hJ : ∀ p, J p p) {Γ : Ctx s}
    {T : Ty (s,x)} {ds : ADefs (s,x)} {W : PEv s}
    (h : DsTy J.lift (Γ.consSelf T) (.var .here) ds T) (hW : PTy J Γ W (T.substPath W.path)) :
    DsTy J Γ W.path (ds.esubst (ESub.one W)) (T.substPath W.path) := by
  have h' := h.esubst (SubTyped.oneSelf hJ hW)
  rw [ESub.one_paths] at h'
  exact h'

/-! ## Allocation narrowing -/

/-- The newest variable under the cast `c`, weakened.  The identity on paths. -/
def ESub.narrow {s : Sig} (c : Co s) : ESub (s,x) (s,x) where
  var := fun
    | .here => .cast (.var .here) c.weaken
    | .there y => .var (.there y)

theorem ESub.narrow_paths {s : Sig} (c : Co s) :
    (ESub.narrow c).paths = PathSubst.ofRename Rename.id := by
  apply PathSubst.funext'
  intro y
  cases y <;> rfl

/-- `[z := cast (var z) c] : (J↑; Γ, z : T) ⇒ (J₂; Γ, z : V)` when `c : V <: T` and `J↑ ⊆ J₂`. -/
theorem SubTyped.narrow {s : Sig} {J : PRel s} {J₂ : PRel (s,x)}
    (hJ : ∀ p q, J.lift p q → J₂ p q) {Γ : Ctx s} {V T : Ty s} {c : Co s}
    (hc : CTy J Γ c V T) : SubTyped (ESub.narrow c) J.lift (Γ.cons T) J₂ (Γ.cons V) where
  var := by
    intro y
    cases y with
    | here =>
        show PTy J₂ (Γ.cons V) (.cast (.var .here) c.weaken)
          (T.weaken.subst (ESub.narrow c).paths)
        rw [ESub.narrow_paths, CoPDotAnn.Ty.subst_id]
        exact .cast .var (hc.weaken hJ V)
    | there y =>
        show PTy J₂ (Γ.cons V) (.var (.there y))
          ((Γ.lookup y).weaken.subst (ESub.narrow c).paths)
        rw [ESub.narrow_paths, CoPDotAnn.Ty.subst_id]
        exact .var
  rel := by
    rw [ESub.narrow_paths]
    intro p q h
    rw [CoPDotAnn.Path.subst_id, CoPDotAnn.Path.subst_id]
    exact hJ p q h

/-- The body of a `let` of a value, after allocation at the value's exact type. -/
theorem _root_.CoPDotAnn.TTy.narrow {s : Sig} {J : PRel s} {J₂ : PRel (s,x)}
    (hJ : ∀ p q, J.lift p q → J₂ p q) {Γ : Ctx s} {V T : Ty s} {c : Co s}
    (hc : CTy J Γ c V T) {t : ATm (s,x)} {U : Ty (s,x)} (h : TTy J.lift (Γ.cons T) t U) :
    TTy J₂ (Γ.cons V) (t.esubst (ESub.narrow c)) U := by
  have h' := h.esubst (SubTyped.narrow hJ hc)
  rw [ESub.narrow_paths, CoPDotAnn.Ty.subst_id] at h'
  exact h'

/-! ## Allocation with a certificate (GDOT-20)

A sealed literal carries path evidence `Q` for the variable of its allocation.  At the allocation
the body of the `let` gets `Q` for that variable. -/

/-- The newest variable replaced by evidence for itself; the other variables are kept. -/
def ESub.repl {s : Sig} (Q : PEv (s,x)) : ESub (s,x) (s,x) where
  var := fun
    | .here => Q
    | .there y => .var (.there y)

/-- It is the identity on paths when the evidence is for the variable. -/
theorem ESub.repl_paths {s : Sig} {Q : PEv (s,x)} (hq : Q.path = .var .here) :
    (ESub.repl Q).paths = PathSubst.ofRename Rename.id := by
  apply PathSubst.funext'
  intro y
  cases y with
  | here => exact hq
  | there y => rfl

/-- **The narrowing of an allocation under a coercion is the replacement by the certificate of
the derived form**, `cast x c↑`. -/
theorem ESub.narrow_eq_repl {s : Sig} (c : Co s) :
    ESub.narrow c = ESub.repl (.cast (.var .here) c.weaken) := by
  apply ESub.ext
  intro y
  cases y <;> rfl

/-- `[x := Q] : (J↑; Γ, x : V) ⇒ (J₂; Γ, x : W)` when `Q` is evidence for `x` at `V` over
`Γ, x : W`, and `J↑ ⊆ J₂`. -/
theorem SubTyped.repl {s : Sig} {J : PRel s} {J₂ : PRel (s,x)}
    (hJ : ∀ p q, J.lift p q → J₂ p q) {Γ : Ctx s} {V W : Ty s} {Q : PEv (s,x)}
    (hQ : PTy J₂ (Γ.cons W) Q V.weaken) (hq : Q.path = .var .here) :
    SubTyped (ESub.repl Q) J.lift (Γ.cons V) J₂ (Γ.cons W) where
  var := by
    intro y
    cases y with
    | here =>
        show PTy J₂ (Γ.cons W) Q (V.weaken.subst (ESub.repl Q).paths)
        rw [ESub.repl_paths hq, CoPDotAnn.Ty.subst_id]
        exact hQ
    | there y =>
        show PTy J₂ (Γ.cons W) (.var (.there y))
          ((Γ.lookup y).weaken.subst (ESub.repl Q).paths)
        rw [ESub.repl_paths hq, CoPDotAnn.Ty.subst_id]
        exact .var
  rel := by
    rw [ESub.repl_paths hq]
    intro p q h
    rw [CoPDotAnn.Path.subst_id, CoPDotAnn.Path.subst_id]
    exact hJ p q h

/-- The body of a `let` of a sealed literal, after allocation at the literal's precise type: its
variable was at the type `V` of the certificate. -/
theorem _root_.CoPDotAnn.TTy.repl {s : Sig} {J : PRel s} {J₂ : PRel (s,x)}
    (hJ : ∀ p q, J.lift p q → J₂ p q) {Γ : Ctx s} {V W : Ty s} {Q : PEv (s,x)}
    (hQ : PTy J₂ (Γ.cons W) Q V.weaken) (hq : Q.path = .var .here) {t : ATm (s,x)}
    {U : Ty (s,x)} (h : TTy J.lift (Γ.cons V) t U) :
    TTy J₂ (Γ.cons W) (t.esubst (ESub.repl Q)) U := by
  have h' := h.esubst (SubTyped.repl hJ hQ hq)
  rw [ESub.repl_paths hq, CoPDotAnn.Ty.subst_id] at h'
  exact h'

/-- Path evidence, after the replacement. -/
theorem _root_.CoPDotAnn.PTy.repl {s : Sig} {J : PRel s} {J₂ : PRel (s,x)}
    (hJ : ∀ p q, J.lift p q → J₂ p q) {Γ : Ctx s} {V W : Ty s} {Q : PEv (s,x)}
    (hQ : PTy J₂ (Γ.cons W) Q V.weaken) (hq : Q.path = .var .here) {P : PEv (s,x)}
    {U : Ty (s,x)} (h : PTy J.lift (Γ.cons V) P U) :
    PTy J₂ (Γ.cons W) (P.esubst (ESub.repl Q)) U := by
  have h' := h.esubst (SubTyped.repl hJ hQ hq)
  rw [ESub.repl_paths hq, CoPDotAnn.Ty.subst_id] at h'
  exact h'

/-- **Rule compatibility, typing**: the premises of the rule for a sealed literal under a
coercion, as it was before GDOT-20, type the derived form. -/
theorem _root_.CoPDotAnn.TTy.valSc {s : Sig} {J : PRel s} {Γ : Ctx s} {T : Ty (s,x)}
    {ds : ADefs (s,x)} {M : NestedStore.Meta s} {c : Co s} {V : Ty s}
    (hv : VTy J Γ (.new T ds) (.mu T)) (hM : NestedStore.MetaTy J Γ T ds M)
    (hc : CTy J Γ c (.mu T) V) : TTy J Γ (ATm.valSc T ds M c) V :=
  .valS hv hM (.cast .var (hc.weaken (fun _ _ h => h) (.mu T))) rfl

/-! ## Root-self opening at allocation -/

/-- The self goes to `unfold (var x)`, every other variable to itself. -/
def ESub.openRoot {s : Sig} : ESub (s,x) (s,x) where
  var := fun
    | .here => .unfold (.var .here)
    | .there y => .var (.there y)

theorem ESub.openRoot_paths {s : Sig} :
    (ESub.openRoot : ESub (s,x) (s,x)).paths = PathSubst.ofRename Rename.id := by
  apply PathSubst.funext'
  intro y
  cases y <;> rfl

/-- The de Bruijn identity of root opening. -/
theorem Ty.open_weaken_self {s : Sig} (T : Ty (s,x)) :
    (T.rename (Rename.succ (k := .var)).lift).substPath (Path.var .here) = T := by
  have h : (PathSubst.ofRename ((Rename.succ (s := s) (k := .var)).lift (k := .var))).comp
      (PathSubst.one (Path.var .here)) = PathSubst.ofRename Rename.id := by
    apply PathSubst.funext'
    intro y
    cases y <;> rfl
  rw [Ty.substPath, ← Ty.subst_ofRename, Ty.subst_subst, h, CoPDotAnn.Ty.subst_id]

/-- `ο : (J₁; Γ, z :ˢ T) ⇒ (J₂; Γ, x : μ(z. T))` for `J₁ ⊆ J₂`. -/
theorem SubTyped.openRoot {s : Sig} {J₁ J₂ : PRel (s,x)} (hJ : ∀ p q, J₁ p q → J₂ p q)
    (Γ : Ctx s) (T : Ty (s,x)) :
    SubTyped ESub.openRoot J₁ (Γ.consSelf T) J₂ (Γ.cons (.mu T)) where
  var := by
    intro y
    cases y with
    | here =>
        show PTy J₂ (Γ.cons (.mu T)) (.unfold (.var .here)) (T.subst ESub.openRoot.paths)
        rw [ESub.openRoot_paths, CoPDotAnn.Ty.subst_id]
        have h : PTy J₂ (Γ.cons (.mu T)) (.var .here) (.mu (T.rename Rename.succ.lift)) := .var
        have h' := PTy.unfold h
        have e : (PEv.var (.here : BVar (s,x) .var)).path = Path.var .here := rfl
        rw [e, Ty.open_weaken_self] at h'
        exact h'
    | there y =>
        show PTy J₂ (Γ.cons (.mu T)) (.var (.there y))
          ((Γ.lookup y).weaken.subst ESub.openRoot.paths)
        rw [ESub.openRoot_paths, CoPDotAnn.Ty.subst_id]
        exact .var
  rel := by
    rw [ESub.openRoot_paths]
    intro p q h
    rw [CoPDotAnn.Path.subst_id, CoPDotAnn.Path.subst_id]
    exact hJ p q h

/-- Definitions typed under the self binder are typed, after `ο`, in the allocating context. -/
theorem _root_.CoPDotAnn.DsTy.open_root {s : Sig} {J₁ J₂ : PRel (s,x)}
    (hJ : ∀ p q, J₁ p q → J₂ p q) {Γ : Ctx s} {T : Ty (s,x)} {ds : ADefs (s,x)}
    (h : DsTy J₁ (Γ.consSelf T) (.var .here) ds T) :
    DsTy J₂ (Γ.cons (.mu T)) (.var .here) (ds.esubst ESub.openRoot) T := by
  have h' := h.esubst (SubTyped.openRoot hJ Γ T)
  simp only [ESub.openRoot_paths, CoPDotAnn.Ty.subst_id, CoPDotAnn.Path.subst_id] at h'
  exact h'

/-! ## The full `all` inversion -/

/-- An `all` coercion into a function type, from any source type: the source converts to a
function type, the domain coercion is typed, and the codomain coercion is typed under the requested
domain `S₂`. -/
theorem _root_.CoPDotAnn.CTy.inv_all_gen {s : Sig} {J : PRel s} (hJ : J.Admissible) {Γ : Ctx s}
    {c : Co s} {d : Co (s,x)} {S₀ S₂ : Ty s} {T₂ : Ty (s,x)}
    (h : CTy J Γ (.all c d) S₀ (.all S₂ T₂)) :
    ∃ (S₁ : Ty s) (T₁ : Ty (s,x)), Conv J S₀ (.all S₁ T₁) ∧ CTy J Γ c S₂ S₁ ∧
      CTy J.lift (Γ.cons S₂) d T₁ T₂ := by
  obtain ⟨S', T', hh, hS, hT⟩ := CoPDotEval.CTy.peel hJ h
  cases hh with
  | all hc hd =>
      obtain ⟨hS₂, hT₂⟩ := hT.all_inv
      exact ⟨_, _, hS, .conv hc (hS₂.symm hJ) (Conv.refl hJ _),
        .conv (hd.conv_entry hJ hS₂) (Conv.refl_lift _) hT₂⟩

/-- Between two function types: the domain coercion and the codomain coercion at the requested
endpoints. -/
theorem _root_.CoPDotAnn.CTy.inv_all_full {s : Sig} {J : PRel s} (hJ : J.Admissible)
    {Γ : Ctx s} {c : Co s} {d : Co (s,x)} {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)}
    (h : CTy J Γ (.all c d) (.all S₁ T₁) (.all S₂ T₂)) :
    CTy J Γ c S₂ S₁ ∧ CTy J.lift (Γ.cons S₂) d T₁ T₂ := by
  obtain ⟨S₁', T₁', hS, hc, hd⟩ := h.inv_all_gen hJ
  obtain ⟨hS₁, hT₁⟩ := hS.all_inv
  exact ⟨.conv hc (Conv.refl hJ _) (hS₁.symm hJ), .conv hd hT₁ (Conv.refl_lift _)⟩

end CoPDotStore

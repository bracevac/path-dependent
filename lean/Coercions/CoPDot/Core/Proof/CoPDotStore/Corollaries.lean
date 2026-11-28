import Coercions.CoPDot.Core.Rules
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Relation
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Conversion
import Coercions.CoPDot.PDot.ReplU
import Coercions.CoPDot.PDot.TypingU
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Evidence
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Terms
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Reskel
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Occurs
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Typing
import Coercions.CoPDot.Core.Proof.CoPDotEval.Shape
import Coercions.CoPDot.Core.Proof.CoPDotEval.Lookup
import Coercions.CoPDot.Core.Proof.CoPDotEval.Resolution
import Coercions.CoPDot.Core.Proof.CoPDotEval.CoInv
import Coercions.CoPDot.Core.Proof.CoPDotEval.Seals
import Coercions.CoPDot.Core.Proof.CoPDotEval.Views
import Coercions.CoPDot.Core.Proof.CoPDotEval.Canon
import Coercions.CoPDot.Core.Proof.CoPDotEval.Eval
import Coercions.CoPDot.Core.Proof.CoPDotStore.Binding
import Coercions.CoPDot.Core.Proof.CoPDotStore.Renaming
import Coercions.CoPDot.Core.Proof.CoPDotStore.Substitution
import Coercions.CoPDot.Core.Proof.CoPDotStore.Instantiate
import Coercions.CoPDot.Core.Proof.CoPDotEval.Backed
import Coercions.CoPDot.Core.Proof.CoPDotEval.Safety
import Coercions.CoPDot.Core.Proof.CoPDotEval.Measure
import Coercions.CoPDot.Core.Proof.CoPDotEval.Local
import Coercions.CoPDot.Core.Proof.CoPDotEval.Normal

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotStore/Corollaries.lean` of the frozen GDOT-80 package (sha256 `46bb218742f9fad7665575968b09b1cdbad3de59d54d4fd68f8b2c0674f08d1e`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotStore.Corollaries` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe4/CoPDotStore/Corollaries.lean` (sha256 `86f1a3257f27ebce228e30af9ee9a9b9eb32a02209a103134ea907ab9dea19c4`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW


section OfId


variable {s : Sig} {J J' : PRel s} {Γ Γ' : Ctx s} (hθ : SubTyped ESub.id J Γ J' Γ')

include hθ


theorem _root_.CoPDotAnnW.PTy.of_id {P : PEv s} {T : Ty s} (h : PTy J Γ P T) : PTy J' Γ' P T := by
  have h' := h.esubst hθ
  simp only [PEv.esubst_id, ESub.id_paths, CoPDotAnnW.Ty.subst_id] at h'
  exact h'


theorem _root_.CoPDotAnnW.CTy.of_id {c : Co s} {S T : Ty s} (h : CTy J Γ c S T) :
    CTy J' Γ' c S T := by
  have h' := h.esubst hθ
  simp only [Co.esubst_id, ESub.id_paths, CoPDotAnnW.Ty.subst_id] at h'
  exact h'


theorem _root_.CoPDotAnnW.TTy.of_id {t : ATm s} {T : Ty s} (h : TTy J Γ t T) : TTy J' Γ' t T := by
  have h' := h.esubst hθ
  simp only [ATm.esubst_id, ESub.id_paths, CoPDotAnnW.Ty.subst_id] at h'
  exact h'


end OfId


theorem SubTyped.id_mono {s : Sig} {J J' : PRel s} (hJ : ∀ p q, J p q → J' p q) (Γ : Ctx s) :
    SubTyped ESub.id J Γ J' Γ where
  var := by
    intro y
    show PTy J' Γ (.var y) ((Γ.lookup y).subst ESub.id.paths)
    rw [ESub.id_paths, CoPDotAnnW.Ty.subst_id]
    exact .var
  rel := by
    rw [ESub.id_paths]
    intro p q h
    rw [CoPDotAnnW.Path.subst_id, CoPDotAnnW.Path.subst_id]
    exact hJ p q h


section Mono


variable {s : Sig} {J J' : PRel s} (hJ : ∀ p q, J p q → J' p q) {Γ : Ctx s}

include hJ


theorem _root_.CoPDotAnnW.PTy.mono {P : PEv s} {T : Ty s} (h : PTy J Γ P T) : PTy J' Γ P T :=
  h.of_id (SubTyped.id_mono hJ Γ)

theorem _root_.CoPDotAnnW.TTy.mono {t : ATm s} {T : Ty s} (h : TTy J Γ t T) : TTy J' Γ t T :=
  h.of_id (SubTyped.id_mono hJ Γ)

end Mono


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


theorem SubTyped.id_conv {s : Sig} {J : PRel s} {Γ' Γ : Ctx s} (hΓ : CtxConv J Γ' Γ) :
    SubTyped ESub.id J Γ J Γ' where
  var := by
    intro y
    show PTy J Γ' (.var y) ((Γ.lookup y).subst ESub.id.paths)
    rw [ESub.id_paths, CoPDotAnnW.Ty.subst_id]
    exact .conv .var (hΓ y)
  rel := by
    rw [ESub.id_paths]
    intro p q h
    rw [CoPDotAnnW.Path.subst_id, CoPDotAnnW.Path.subst_id]
    exact h


theorem _root_.CoPDotAnnW.CTy.conv_ctx {s : Sig} {J : PRel s} {Γ' Γ : Ctx s}
    (hΓ : CtxConv J Γ' Γ) {c : Co s} {S T : Ty s} (h : CTy J Γ c S T) : CTy J Γ' c S T :=
  h.of_id (SubTyped.id_conv hΓ)

/-- Conversion of the newest entry. -/
theorem _root_.CoPDotAnnW.CTy.conv_entry {s : Sig} {J : PRel s} (hJ : J.Admissible) {Γ : Ctx s}
    {S S' : Ty s} (hS : Conv J S S') {c : Co (s,x)} {T U : Ty (s,x)}
    (h : CTy J.lift (Γ.cons S) c T U) : CTy J.lift (Γ.cons S') c T U :=
  h.conv_ctx ((CtxConv.refl hJ.refl Γ).cons (hS.symm hJ))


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


theorem _root_.CoPDotAnnW.CTy.subst_arg {s : Sig} {J : PRel s} (hJ : ∀ p, J p p) {Γ : Ctx s}
    {S : Ty s} {c : Co (s,x)} {T U : Ty (s,x)} {Q : PEv s} (h : CTy J.lift (Γ.cons S) c T U)
    (hQ : PTy J Γ Q S) :
    CTy J Γ (c.esubst (ESub.one Q)) (T.substPath Q.path) (U.substPath Q.path) := by
  have h' := h.esubst (SubTyped.one hJ hQ)
  rw [ESub.one_paths] at h'
  exact h'


/-- Argument and let-path substitution for terms. -/
theorem _root_.CoPDotAnnW.TTy.subst_arg {s : Sig} {J : PRel s} (hJ : ∀ p, J p p) {Γ : Ctx s}
    {S : Ty s} {t : ATm (s,x)} {T : Ty (s,x)} {Q : PEv s} (h : TTy J.lift (Γ.cons S) t T)
    (hQ : PTy J Γ Q S) : TTy J Γ (t.esubst (ESub.one Q)) (T.substPath Q.path) := by
  have h' := h.esubst (SubTyped.one hJ hQ)
  rw [ESub.one_paths] at h'
  exact h'


/-- Definitions typed under a self binder, opened at evidence for the literal's path. -/
theorem _root_.CoPDotAnnW.DsTy.open_self {s : Sig} {J : PRel s} (hJ : ∀ p, J p p) {Γ : Ctx s}
    {T : Ty (s,x)} {ds : ADefs (s,x)} {W : PEv s}
    (h : DsTy J.lift (Γ.consSelf T) (.var .here) ds T) (hW : PTy J Γ W (T.substPath W.path)) :
    DsTy J Γ W.path (ds.esubst (ESub.one W)) (T.substPath W.path) := by
  have h' := h.esubst (SubTyped.oneSelf hJ hW)
  rw [ESub.one_paths] at h'
  exact h'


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
        rw [ESub.narrow_paths, CoPDotAnnW.Ty.subst_id]
        exact .cast .var (hc.weaken hJ V)
    | there y =>
        show PTy J₂ (Γ.cons V) (.var (.there y))
          ((Γ.lookup y).weaken.subst (ESub.narrow c).paths)
        rw [ESub.narrow_paths, CoPDotAnnW.Ty.subst_id]
        exact .var
  rel := by
    rw [ESub.narrow_paths]
    intro p q h
    rw [CoPDotAnnW.Path.subst_id, CoPDotAnnW.Path.subst_id]
    exact hJ p q h


/-- The body of a `let` of a value, after allocation at the value's exact type. -/
theorem _root_.CoPDotAnnW.TTy.narrow {s : Sig} {J : PRel s} {J₂ : PRel (s,x)}
    (hJ : ∀ p q, J.lift p q → J₂ p q) {Γ : Ctx s} {V T : Ty s} {c : Co s}
    (hc : CTy J Γ c V T) {t : ATm (s,x)} {U : Ty (s,x)} (h : TTy J.lift (Γ.cons T) t U) :
    TTy J₂ (Γ.cons V) (t.esubst (ESub.narrow c)) U := by
  have h' := h.esubst (SubTyped.narrow hJ hc)
  rw [ESub.narrow_paths, CoPDotAnnW.Ty.subst_id] at h'
  exact h'


/-- It is the identity on paths when the evidence is for the variable. -/
theorem ESub.repl_paths {s : Sig} {Q : PEv (s,x)} (hq : Q.path = .var .here) :
    (ESub.repl Q).paths = PathSubst.ofRename Rename.id := by
  apply PathSubst.funext'
  intro y
  cases y with
  | here => exact hq
  | there y => rfl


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
        rw [ESub.repl_paths hq, CoPDotAnnW.Ty.subst_id]
        exact hQ
    | there y =>
        show PTy J₂ (Γ.cons W) (.var (.there y))
          ((Γ.lookup y).weaken.subst (ESub.repl Q).paths)
        rw [ESub.repl_paths hq, CoPDotAnnW.Ty.subst_id]
        exact .var
  rel := by
    rw [ESub.repl_paths hq]
    intro p q h
    rw [CoPDotAnnW.Path.subst_id, CoPDotAnnW.Path.subst_id]
    exact hJ p q h


/-- The body of a `let` of a sealed literal, after allocation at the literal's precise type: its
variable was at the type `V` of the certificate. -/
theorem _root_.CoPDotAnnW.TTy.repl {s : Sig} {J : PRel s} {J₂ : PRel (s,x)}
    (hJ : ∀ p q, J.lift p q → J₂ p q) {Γ : Ctx s} {V W : Ty s} {Q : PEv (s,x)}
    (hQ : PTy J₂ (Γ.cons W) Q V.weaken) (hq : Q.path = .var .here) {t : ATm (s,x)}
    {U : Ty (s,x)} (h : TTy J.lift (Γ.cons V) t U) :
    TTy J₂ (Γ.cons W) (t.esubst (ESub.repl Q)) U := by
  have h' := h.esubst (SubTyped.repl hJ hQ hq)
  rw [ESub.repl_paths hq, CoPDotAnnW.Ty.subst_id] at h'
  exact h'


/-- **Rule compatibility, typing**: the premises of the rule for a sealed literal under a
coercion, as it was before GDOT-20, type the derived form. -/
theorem _root_.CoPDotAnnW.TTy.valSc {s : Sig} {J : PRel s} {Γ : Ctx s} {T : Ty (s,x)}
    {ds : ADefs (s,x)} {M : NestedStoreW.Meta s} {c : Co s} {V : Ty s}
    (hv : VTy J Γ (.new T ds) (.mu T)) (hM : NestedStoreW.MetaTy J Γ T ds M)
    (hc : CTy J Γ c (.mu T) V) : TTy J Γ (ATm.valSc T ds M c) V :=
  .valS hv hM (.cast .var (hc.weaken (fun _ _ h => h) (.mu T))) rfl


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
  rw [Ty.substPath, ← Ty.subst_ofRename, Ty.subst_subst, h, CoPDotAnnW.Ty.subst_id]


/-- `ο : (J₁; Γ, z :ˢ T) ⇒ (J₂; Γ, x : μ(z. T))` for `J₁ ⊆ J₂`. -/
theorem SubTyped.openRoot {s : Sig} {J₁ J₂ : PRel (s,x)} (hJ : ∀ p q, J₁ p q → J₂ p q)
    (Γ : Ctx s) (T : Ty (s,x)) :
    SubTyped ESub.openRoot J₁ (Γ.consSelf T) J₂ (Γ.cons (.mu T)) where
  var := by
    intro y
    cases y with
    | here =>
        show PTy J₂ (Γ.cons (.mu T)) (.unfold (.var .here)) (T.subst ESub.openRoot.paths)
        rw [ESub.openRoot_paths, CoPDotAnnW.Ty.subst_id]
        have h : PTy J₂ (Γ.cons (.mu T)) (.var .here) (.mu (T.rename Rename.succ.lift)) := .var
        have h' := PTy.unfold h
        have e : (PEv.var (.here : BVar (s,x) .var)).path = Path.var .here := rfl
        rw [e, Ty.open_weaken_self] at h'
        exact h'
    | there y =>
        show PTy J₂ (Γ.cons (.mu T)) (.var (.there y))
          ((Γ.lookup y).weaken.subst ESub.openRoot.paths)
        rw [ESub.openRoot_paths, CoPDotAnnW.Ty.subst_id]
        exact .var
  rel := by
    rw [ESub.openRoot_paths]
    intro p q h
    rw [CoPDotAnnW.Path.subst_id, CoPDotAnnW.Path.subst_id]
    exact hJ p q h


/-- An `all` coercion into a function type, from any source type: the source converts to a
function type, the domain coercion is typed, and the codomain coercion is typed under the requested
domain `S₂`. -/
theorem _root_.CoPDotAnnW.CTy.inv_all_gen {s : Sig} {J : PRel s} (hJ : J.Admissible) {Γ : Ctx s}
    {c : Co s} {d : Co (s,x)} {S₀ S₂ : Ty s} {T₂ : Ty (s,x)}
    (h : CTy J Γ (.all c d) S₀ (.all S₂ T₂)) :
    ∃ (S₁ : Ty s) (T₁ : Ty (s,x)), Conv J S₀ (.all S₁ T₁) ∧ CTy J Γ c S₂ S₁ ∧
      CTy J.lift (Γ.cons S₂) d T₁ T₂ := by
  obtain ⟨S', T', hh, hS, hT⟩ := CoPDotEvalW.CTy.peel hJ h
  cases hh with
  | all hc hd =>
      obtain ⟨hS₂, hT₂⟩ := hT.all_inv
      exact ⟨_, _, hS, .conv hc (hS₂.symm hJ) (Conv.refl hJ _),
        .conv (hd.conv_entry hJ hS₂) (Conv.refl_lift _) hT₂⟩


end CoPDotStoreW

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
import Coercions.CoPDot.Core.Proof.CoPDotStore.Corollaries
import Coercions.CoPDot.Core.Proof.CoPDotStore.CtxRename
import Coercions.CoPDot.Core.Proof.SealPaths.Rank
import Coercions.CoPDot.Core.Proof.SealPaths.Alloc
import Coercions.CoPDot.Core.Proof.CoPDotStore.Store
import Coercions.CoPDot.Core.Proof.SealStore.Tables
import Coercions.CoPDot.Core.Proof.LocSeals.Finite
import Coercions.CoPDot.Core.Proof.LocSeals.Opening
import Coercions.CoPDot.Core.Proof.NestedStore.Meta
import Coercions.CoPDot.Core.Proof.NestedStore.Collect
import Coercions.CoPDot.Core.Proof.NestedStore.Subst

/-! *Ported for GDOT-80-R2* from `OptProof/SealStore/Static.lean` of the frozen GDOT-80 package (sha256 `dd3353dd1cc807d0cb508403e0eb660cfa4144295cbf9ae8a0abd58c2f84987b`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `SealStore.Static` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/SealStore/Static.lean` (sha256 `6a7def71fb7d51f734ec57b3bb88116a3d771655d3cfa7f4dabfd803006b963f`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace SealStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotEvalW (SealTab MemSeal)

open CoPDotAnnW

open NestedStoreW (flatTab)

end SealStoreW


namespace CoPDotAnnW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotEvalW (SealTab MemSeal)

open SealPathsW (consTab atRoot)

open SealStoreW (bound)

open NestedStoreW (flatTab MetaOk MetaBacked)

end CoPDotAnnW


namespace SealStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW

open CoPDotStoreW (ESub.openRoot ESub.narrow ESub.narrow_paths)

open SealPathsW

open NestedStoreW


/-- The collected table of a renamed `let`-bound term corresponds to that of the term. -/
theorem bound_rename {Ξ : SealTab s₁} (t : ATm s₁) (ρ : Rename s₁ s₂) (ht : t.Backed Ξ) :
    ∀ l A m, l.root = .here → bound t l A = some m →
      ∃ m', bound (t.rename ρ) (l.rename (ρ.lift (k := .var))) A = some m' ∧
        m'.L = m.L.rename (ρ.lift (k := .var)) ∧ m'.U = m.U.rename (ρ.lift (k := .var)) := by
  cases t with
  | valS T ds M c => exact flatTab_rename ρ ht.2.1 (Nat.le_refl _)
  | path _ _ => exact fun _ _ _ _ h => nomatch h
  | val _ _ => exact fun _ _ _ _ h => nomatch h
  | app _ _ _ _ => exact fun _ _ _ _ h => nomatch h
  | lett _ _ => exact fun _ _ _ _ h => nomatch h
  | cast _ _ => exact fun _ _ _ _ h => nomatch h


/-- The same under a substitution. -/
theorem bound_esubst {Ξ : SealTab s₁} (t : ATm s₁) (θ : ESub s₁ s₂) (ht : t.Backed Ξ) :
    ∀ l A m, l.root = .here → bound t l A = some m →
      ∃ m', bound (t.esubst θ) (l.subst θ.lift.paths) A = some m' ∧
        m'.L = m.L.subst θ.lift.paths ∧ m'.U = m.U.subst θ.lift.paths := by
  cases t with
  | valS T ds M c => exact flatTab_esubst θ ht.2.1 (Nat.le_refl _)
  | path _ _ => exact fun _ _ _ _ h => nomatch h
  | val _ _ => exact fun _ _ _ _ h => nomatch h
  | app _ _ _ _ => exact fun _ _ _ _ h => nomatch h
  | lett _ _ => exact fun _ _ _ _ h => nomatch h
  | cast _ _ => exact fun _ _ _ _ h => nomatch h


mutual
theorem tmBacked_rename : ∀ {s₁ s₂ : Sig} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    {ρ : Rename s₁ s₂} (t : ATm s₁), SealRen ρ Ξ₁ Ξ₂ → t.Backed Ξ₁ → (t.rename ρ).Backed Ξ₂
  | _, _, _, _, _, .path _ P, hρ, h => backed_rename_ev P hρ h
  | _, _, _, _, _, .val v c, hρ, h => ⟨valBacked_rename v hρ h.1, backed_rename_co c hρ h.2⟩
  | _, _, _, _, _, .app _ P _ Q, hρ, h => ⟨backed_rename_ev P hρ h.1, backed_rename_ev Q hρ h.2⟩
  | _, _, _, _, ρ, .lett t u, hρ, h =>
      ⟨tmBacked_rename t hρ h.1,
        tmBacked_rename u (SealRen.cons hρ (bound_rename t ρ h.1)) h.2⟩
  | _, _, _, _, _, .cast t c, hρ, h => ⟨tmBacked_rename t hρ h.1, backed_rename_co c hρ h.2⟩
  -- GDOT-15: the collected tables correspond (`flatTab_rename`); the conditions and the backing
  -- of the metadata are kept
  -- GDOT-20: the certificate is renamed under the allocation variable, in the same tables
  | _, _, _, _, ρ, .valS _ ds _ Q, hρ, h =>
      ⟨defsBacked_rename ds (SealRen.cons hρ (flatTab_rename ρ h.2.1 (Nat.le_refl _))) h.1,
        h.2.1.rename_outer ρ,
        MetaBacked.rename hρ h.2.1 (Nat.le_refl _) h.2.2.1,
        backed_rename_ev Q (SealRen.cons hρ (flatTab_rename ρ h.2.1 (Nat.le_refl _))) h.2.2.2⟩
theorem valBacked_rename : ∀ {s₁ s₂ : Sig} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    {ρ : Rename s₁ s₂} (v : AVal s₁), SealRen ρ Ξ₁ Ξ₂ → v.Backed Ξ₁ → (v.rename ρ).Backed Ξ₂
  | _, _, _, _, _, .new _ ds, hρ, h => defsBacked_rename ds hρ.lift h
  | _, _, _, _, _, .lam _ t, hρ, h => tmBacked_rename t hρ.lift h
theorem defBacked_rename : ∀ {s₁ s₂ : Sig} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    {ρ : Rename s₁ s₂} (d : ADef s₁), SealRen ρ Ξ₁ Ξ₂ → d.Backed Ξ₁ → (d.rename ρ).Backed Ξ₂
  | _, _, _, _, _, .typ _ _, _, _ => trivial
  | _, _, _, _, _, .path _ _ Q, hρ, h => backed_rename_ev Q hρ h
  | _, _, _, _, _, .lam _ _ t c, hρ, h =>
      ⟨tmBacked_rename t hρ.lift h.1, backed_rename_co c hρ h.2⟩
  | _, _, _, _, _, .new _ _ ds P, hρ, h =>
      ⟨defsBacked_rename ds hρ.lift h.1, backed_rename_ev P hρ h.2⟩
theorem defsBacked_rename : ∀ {s₁ s₂ : Sig} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    {ρ : Rename s₁ s₂} (ds : ADefs s₁), SealRen ρ Ξ₁ Ξ₂ → ds.Backed Ξ₁ → (ds.rename ρ).Backed Ξ₂
  | _, _, _, _, _, .nil, _, _ => trivial
  | _, _, _, _, _, .cons ds d, hρ, h => ⟨defsBacked_rename ds hρ h.1, defBacked_rename d hρ h.2⟩
end

mutual
/-- **Backing of terms under substitution.**  The contract is `SealSub`.  At a `let` and at a
sealed literal the tables are extended by `SealSub.cons`; at the other binders they are lifted.
The conditions on the metadata of a literal are kept with no hypothesis on `θ`. -/
theorem tmBacked_esubst : ∀ {s₁ s₂ : Sig} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    {θ : ESub s₁ s₂} (t : ATm s₁), SealSub θ Ξ₁ Ξ₂ → t.Backed Ξ₁ → (t.esubst θ).Backed Ξ₂
  | _, _, _, _, _, .path _ P, hθ, h => backed_esubst_ev P hθ h
  | _, _, _, _, _, .val v c, hθ, h => ⟨valBacked_esubst v hθ h.1, backed_esubst_co c hθ h.2⟩
  | _, _, _, _, _, .app _ P _ Q, hθ, h => ⟨backed_esubst_ev P hθ h.1, backed_esubst_ev Q hθ h.2⟩
  | _, _, _, _, θ, .lett t u, hθ, h =>
      ⟨tmBacked_esubst t hθ h.1,
        tmBacked_esubst u (SealSub.cons hθ (bound_esubst t θ h.1)) h.2⟩
  | _, _, _, _, _, .cast t c, hθ, h => ⟨tmBacked_esubst t hθ h.1, backed_esubst_co c hθ h.2⟩
  -- GDOT-15: the collected tables correspond (`flatTab_esubst`); the conditions are kept with
  -- no hypothesis on `θ`, the backing of the metadata by `MetaBacked.esubst`
  -- GDOT-20: the certificate is substituted under the allocation variable, in the same tables
  | _, _, _, _, θ, .valS _ ds M Q, hθ, h =>
      ⟨defsBacked_esubst ds (SealSub.cons hθ (flatTab_esubst θ h.2.1 (Nat.le_refl _))) h.1,
        h.2.1.esubst_outer θ,
        MetaBacked.esubst M hθ h.2.1 (Nat.le_refl _) h.2.2.1,
        backed_esubst_ev Q (SealSub.cons hθ (flatTab_esubst θ h.2.1 (Nat.le_refl _))) h.2.2.2⟩
theorem valBacked_esubst : ∀ {s₁ s₂ : Sig} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    {θ : ESub s₁ s₂} (v : AVal s₁), SealSub θ Ξ₁ Ξ₂ → v.Backed Ξ₁ → (v.esubst θ).Backed Ξ₂
  | _, _, _, _, _, .new _ ds, hθ, h => defsBacked_esubst ds hθ.lift h
  | _, _, _, _, _, .lam _ t, hθ, h => tmBacked_esubst t hθ.lift h
theorem defBacked_esubst : ∀ {s₁ s₂ : Sig} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    {θ : ESub s₁ s₂} (d : ADef s₁), SealSub θ Ξ₁ Ξ₂ → d.Backed Ξ₁ → (d.esubst θ).Backed Ξ₂
  | _, _, _, _, _, .typ _ _, _, _ => trivial
  | _, _, _, _, _, .path _ _ Q, hθ, h => backed_esubst_ev Q hθ h
  | _, _, _, _, _, .lam _ _ t c, hθ, h =>
      ⟨tmBacked_esubst t hθ.lift h.1, backed_esubst_co c hθ h.2⟩
  | _, _, _, _, _, .new _ _ ds P, hθ, h =>
      ⟨defsBacked_esubst ds hθ.lift h.1, backed_esubst_ev P hθ h.2⟩
theorem defsBacked_esubst : ∀ {s₁ s₂ : Sig} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    {θ : ESub s₁ s₂} (ds : ADefs s₁), SealSub θ Ξ₁ Ξ₂ → ds.Backed Ξ₁ → (ds.esubst θ).Backed Ξ₂
  | _, _, _, _, _, .nil, _, _ => trivial
  | _, _, _, _, _, .cons ds d, hθ, h => ⟨defsBacked_esubst ds hθ h.1, defBacked_esubst d hθ h.2⟩
end

/-- A definition read at a label of a backed list is backed. -/
theorem defsBacked_get {Ξ : SealTab s} : ∀ {ds : ADefs s} {a : Label} {d : ADef s},
    ds.Backed Ξ → CoPDotStoreW.ADefs.get? ds a = some d → d.Backed Ξ
  | .nil, _, _, _, h => nomatch h
  | .cons ds d', a, d, hb, h => by
      by_cases hl : CoPDotStoreW.ADef.label d' = a
      · have h' : (if CoPDotStoreW.ADef.label d' = a then some d' else CoPDotStoreW.ADefs.get? ds a)
            = some d := h
        rw [if_pos hl] at h'
        cases h'
        exact hb.2
      · have h' : (if CoPDotStoreW.ADef.label d' = a then some d' else CoPDotStoreW.ADefs.get? ds a)
            = some d := h
        rw [if_neg hl] at h'
        exact defsBacked_get hb.1 h'


/-- **Allocation of a sealed literal by a direct `let`** (GDOT-20).  The body was backed by the
table with the entries `N` of the literal at the variable; the certificate is backed by the same
table. -/
theorem sealSub_repl {Ξ : SealTab s} (N : Path (s,x) → Label → Option (MemSeal (s,x)))
    {Q : PEv (s,x)} (hq : Q.path = .var .here) (hQ : Q.Backed (consTab Ξ N)) :
    SealSub (CoPDotStoreW.ESub.repl Q) (consTab Ξ N) (consTab Ξ N) where
  anchor := by
    intro l A m hm
    refine ⟨m, ?_, ?_, ?_⟩
    · rw [CoPDotStoreW.ESub.repl_paths hq, CoPDotAnnW.Path.subst_id]
      exact hm
    · rw [CoPDotStoreW.ESub.repl_paths hq, CoPDotAnnW.Ty.subst_id]
    · rw [CoPDotStoreW.ESub.repl_paths hq, CoPDotAnnW.Ty.subst_id]
  img := by
    intro y
    cases y with
    | here => exact hQ
    | there y => exact trivial


/-- **Allocation of a sealed literal that arrives at an ordinary frame** (GDOT-20).  The body was
backed by the lifted table: no entry at the variable.  Each of its anchors is an older path, and
its entry is kept, weakened, in the extended table (`consTab_of`).  The certificate is backed by
the extended table. -/
theorem sealSub_repl_lift {Ξ : SealTab s} (N : Path (s,x) → Label → Option (MemSeal (s,x)))
    {Q : PEv (s,x)} (hq : Q.path = .var .here) (hQ : Q.Backed (consTab Ξ N)) :
    SealSub (CoPDotStoreW.ESub.repl Q) Ξ.lift (consTab Ξ N) where
  anchor := by
    intro l A m hm
    obtain ⟨l₀, m₀, rfl, h₀, rfl⟩ := lift_inv hm
    refine ⟨m₀.rename Rename.succ, ?_, ?_, ?_⟩
    · rw [CoPDotStoreW.ESub.repl_paths hq, CoPDotAnnW.Path.subst_id]
      exact consTab_of N h₀
    · rw [CoPDotStoreW.ESub.repl_paths hq, CoPDotAnnW.Ty.subst_id]
    · rw [CoPDotStoreW.ESub.repl_paths hq, CoPDotAnnW.Ty.subst_id]
  img := by
    intro y
    cases y with
    | here => exact hQ
    | there y => exact trivial


/-- **An argument for an unsealed variable** (application, and a `let` of a path): from the lifted
table.  The parameter had no entry, so nothing is asked of the path of the argument. -/
theorem tmBacked_subst_arg {Ξ : SealTab s} {t : ATm (s,x)} (ht : t.Backed Ξ.lift) {Q : PEv s}
    (hQ : Q.Backed Ξ) : (t.esubst (ESub.one Q)).Backed Ξ :=
  tmBacked_esubst t (SealSub.one_lift Ξ hQ) ht


/-- The body of a `let` of an unsealed term is backed in the lifted table. -/
theorem tmBacked_let_body {Ξ : SealTab s} {t : ATm s} {u : ATm (s,x)}
    (h : (ATm.lett t u).Backed Ξ) (ht : bound t = fun _ _ => none) : u.Backed Ξ.lift := by
  have h' : u.Backed (consTab Ξ (bound t)) := h.2
  rw [ht, consTab_empty] at h'
  exact h'


/-- **Nested opening**: the definitions of a nested literal at their witness. -/
theorem defsBacked_open_nested {Ξ : SealTab s} {ds : ADefs (s,x)} (hds : ds.Backed Ξ.lift)
    {P : PEv s} (hP : P.Backed Ξ) : (ds.esubst (ESub.one P)).Backed Ξ :=
  defsBacked_esubst ds (SealSub.one_lift Ξ hP) hds


/-- **Root opening**: the definitions of a root literal at `unfold x`, in the table they were
checked in.  The self becomes the root, whose entries are the literal's own. -/
theorem defsBacked_open_root {Ξ : SealTab (s,x)} {ds : ADefs (s,x)} (hds : ds.Backed Ξ) :
    (ds.esubst ESub.openRoot).Backed Ξ :=
  defsBacked_esubst ds (sealSub_openRoot Ξ) hds


/-- **Rule compatibility, backing**: the conditions of a sealed literal under a coercion before
GDOT-20 give the backing of the derived form.  The coercion, backed outside the literal, is
backed, weakened, by the table with the entries of the literal at the variable. -/
theorem backed_valSc {Ξ : SealTab s} {T : Ty (s,x)} {ds : ADefs (s,x)} {M : Meta s} {c : Co s}
    (hds : ds.Backed (consTab Ξ (flatTab M.flat))) (hok : MetaOk s.length ds M)
    (hM : MetaBacked Ξ M) (hc : c.Backed Ξ) : (ATm.valSc T ds M c).Backed Ξ :=
  ⟨hds, hok, hM, trivial, backed_rename_co c (sealRen_succ_cons Ξ _) hc⟩


end SealStoreW

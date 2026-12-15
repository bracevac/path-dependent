import Coercions.Direct.Types
import Coercions.Direct.CoPDotSimp.Poly

/-!
# CoPDotSimp Core: unified `c ⟼ c'` calculus for full pDOT + unions + guarded `fix`

Eliminates `View`, `Wrap`, `Ev`, `Res`, `VTy`, `WrapTy`, `EvTy`, `PathCo`, and `PathCoTy`
from `CoPDotFix`. All coercions, paths, singletons, unions (`inl`/`inr`/`case`/`distL`/`both`),
and guarded `fix` live in ONE `Co`/`Elem` grammar and ONE `CoTy` judgment, reducing by a
pure syntactic, deterministic relation `Step : Co s 0 → Co s 0 → Prop`.
-/

namespace CoPDotSimp

open Paths.FCdot (Kind Sig BVar Rename Label Path PathSubst)
open CoPDotFix (Ty Dec Repl ReplDec)

theorem band_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

/-! ## 1. Records, nested value shapes, contexts, `AliasEq`, and `TyEq` -/

def labels : Ty s → List Label
  | .rcd (.typ A _ _) => [A]
  | .rcd (.trm a _) => [a]
  | .and S T => labels S ++ labels T
  | _ => []

mutual

/-- Shape of a bare value (object literal `μ(Record)` or lambda `∀`). -/
inductive ValShape : {s : Sig} → Ty s → Prop where
  | mu : Record T0 → ValShape (.mu T0)
  | all : ValShape (.all S T)

/-- Record body of a concrete pDOT object literal: exact type members, value-literal fields,
or singleton alias fields, with pairwise distinct labels. -/
inductive Record : {s : Sig} → Ty s → Prop where
  | typ : Record (.rcd (.typ A U U))
  | fldVal : ValShape T → Record (.rcd (.trm a T))
  | fldSngl : Record (.rcd (.trm a (.sngl q)))
  | and : Record S → Record T → (∀ ℓ, ℓ ∈ labels S → ℓ ∉ labels T) → Record (.and S T)

end

def member : Ty s → Label → Option (Ty s)
  | .rcd (.typ B _ T), A => if A = B then some T else none
  | .and S T, A => (member T A).or (member S A)
  | _, _ => none

def fieldMember : Ty s → Label → Option (Ty s)
  | .rcd (.trm b T), a => if a = b then some T else none
  | .and S T, a => (fieldMember T a).or (fieldMember S a)
  | _, _ => none

inductive Comp : {s : Sig} → Ty s → Ty s → Prop where
  | refl : Comp T T
  | left : Comp S C → Comp (.and S T) C
  | right : Comp T C → Comp (.and S T) C

theorem Comp.trans {A B C : Ty s} (h1 : Comp A B) (h2 : Comp B C) : Comp A C := by
  induction h1 with
  | refl => exact h2
  | left _ ih => exact .left (ih h2)
  | right _ ih => exact .right (ih h2)

theorem labels_rename : ∀ (T : Ty s1) (ρ : Rename s1 s2), labels (T.rename ρ) = labels T
  | .top, _ | .bot, _ | .sel _ _, _ | .all _ _, _ | .mu _, _ | .sngl _, _ | .or _ _, _ => rfl
  | .rcd (.typ _ _ _), _ | .rcd (.trm _ _), _ => rfl
  | .and S T, ρ => by simp only [Ty.rename, labels, labels_rename S ρ, labels_rename T ρ]

theorem labels_subst : ∀ (T : Ty s1) (σ : PathSubst s1 s2), labels (T.subst σ) = labels T
  | .top, _ | .bot, _ | .sel _ _, _ | .all _ _, _ | .mu _, _ | .sngl _, _ | .or _ _, _ => rfl
  | .rcd (.typ _ _ _), _ | .rcd (.trm _ _), _ => rfl
  | .and S T, σ => by simp only [Ty.subst, labels, labels_subst S σ, labels_subst T σ]

mutual

theorem ValShape.rename : ∀ {s1 s2} {T : Ty s1}, ValShape T → ∀ (ρ : Rename s1 s2), ValShape (T.rename ρ)
  | _, _, _, .mu hr, ρ => .mu (hr.rename ρ.lift)
  | _, _, _, .all, _ => .all

theorem Record.rename : ∀ {s1 s2} {T : Ty s1}, Record T → ∀ (ρ : Rename s1 s2), Record (T.rename ρ)
  | _, _, _, .typ, _ => .typ
  | _, _, _, .fldVal hv, ρ => .fldVal (hv.rename ρ)
  | _, _, _, .fldSngl, _ => .fldSngl
  | _, _, _, .and h1 h2 hd, ρ =>
      .and (h1.rename ρ) (h2.rename ρ)
        (fun ℓ hℓ1 hℓ2 => hd ℓ (by rwa [labels_rename] at hℓ1) (by rwa [labels_rename] at hℓ2))

end

mutual

theorem ValShape.subst : ∀ {s1 s2} {T : Ty s1}, ValShape T → ∀ (σ : PathSubst s1 s2), ValShape (T.subst σ)
  | _, _, _, .mu hr, σ => .mu (hr.subst σ.lift)
  | _, _, _, .all, _ => .all

theorem Record.subst : ∀ {s1 s2} {T : Ty s1}, Record T → ∀ (σ : PathSubst s1 s2), Record (T.subst σ)
  | _, _, _, .typ, _ => .typ
  | _, _, _, .fldVal hv, σ => .fldVal (hv.subst σ)
  | _, _, _, .fldSngl, _ => .fldSngl
  | _, _, _, .and h1 h2 hd, σ =>
      .and (h1.subst σ) (h2.subst σ)
        (fun ℓ hℓ1 hℓ2 => hd ℓ (by rwa [labels_subst] at hℓ1) (by rwa [labels_subst] at hℓ2))

end

theorem member_rename : ∀ (T : Ty s1) (ρ : Rename s1 s2) (A : Label),
    member (T.rename ρ) A = (member T A).map (fun U => U.rename ρ)
  | .top, _, _ | .bot, _, _ | .sel _ _, _, _ | .all _ _, _, _ | .mu _, _, _
  | .sngl _, _, _ | .or _ _, _, _ | .rcd (.trm _ _), _, _ => rfl
  | .rcd (.typ B _ _), ρ, A => by simp only [Ty.rename, Dec.rename, member]; split <;> rfl
  | .and S T, ρ, A => by
      simp only [Ty.rename, member, member_rename S ρ A, member_rename T ρ A]
      cases member T A <;> rfl

theorem member_subst : ∀ (T : Ty s1) (σ : PathSubst s1 s2) (A : Label),
    member (T.subst σ) A = (member T A).map (fun U => U.subst σ)
  | .top, _, _ | .bot, _, _ | .sel _ _, _, _ | .all _ _, _, _ | .mu _, _, _
  | .sngl _, _, _ | .or _ _, _, _ | .rcd (.trm _ _), _, _ => rfl
  | .rcd (.typ B _ _), σ, A => by simp only [Ty.subst, Dec.subst, member]; split <;> rfl
  | .and S T, σ, A => by
      simp only [Ty.subst, member, member_subst S σ A, member_subst T σ A]
      cases member T A <;> rfl

theorem fieldMember_rename : ∀ (T : Ty s1) (ρ : Rename s1 s2) (a : Label),
    fieldMember (T.rename ρ) a = (fieldMember T a).map (fun U => U.rename ρ)
  | .top, _, _ | .bot, _, _ | .sel _ _, _, _ | .all _ _, _, _ | .mu _, _, _
  | .sngl _, _, _ | .or _ _, _, _ | .rcd (.typ _ _ _), _, _ => rfl
  | .rcd (.trm b _), ρ, a => by simp only [Ty.rename, Dec.rename, fieldMember]; split <;> rfl
  | .and S T, ρ, a => by
      simp only [Ty.rename, fieldMember, fieldMember_rename S ρ a, fieldMember_rename T ρ a]
      cases fieldMember T a <;> rfl

theorem fieldMember_subst : ∀ (T : Ty s1) (σ : PathSubst s1 s2) (a : Label),
    fieldMember (T.subst σ) a = (fieldMember T a).map (fun U => U.subst σ)
  | .top, _, _ | .bot, _, _ | .sel _ _, _, _ | .all _ _, _, _ | .mu _, _, _
  | .sngl _, _, _ | .or _ _, _, _ | .rcd (.typ _ _ _), _, _ => rfl
  | .rcd (.trm b _), σ, a => by simp only [Ty.subst, Dec.subst, fieldMember]; split <;> rfl
  | .and S T, σ, a => by
      simp only [Ty.subst, fieldMember, fieldMember_subst S σ a, fieldMember_subst T σ a]
      cases fieldMember T a <;> rfl

theorem member_none_of_not_label : ∀ {s} {R : Ty s}, Record R → ∀ {A : Label}, A ∉ labels R →
    member R A = none
  | _, _, .typ, _, h => by simp only [labels, List.mem_singleton] at h; simp [member, h]
  | _, _, .fldVal _, _, _ | _, _, .fldSngl, _, _ => rfl
  | _, _, .and hr1 hr2 _, _, h => by
      simp only [labels, List.mem_append, not_or] at h
      simp [member, member_none_of_not_label hr1 h.1, member_none_of_not_label hr2 h.2]

theorem fieldMember_none_of_not_label : ∀ {s} {R : Ty s}, Record R → ∀ {a : Label}, a ∉ labels R →
    fieldMember R a = none
  | _, _, .typ, _, _ => rfl
  | _, _, .fldVal _, _, h | _, _, .fldSngl, _, h => by
      simp only [labels, List.mem_singleton] at h; simp [fieldMember, h]
  | _, _, .and hr1 hr2 _, _, h => by
      simp only [labels, List.mem_append, not_or] at h
      simp [fieldMember, fieldMember_none_of_not_label hr1 h.1, fieldMember_none_of_not_label hr2 h.2]

theorem comp_typ_mem_labels : ∀ {s} {R : Ty s}, Record R → ∀ {A : Label} {S T : Ty s},
    Comp R (.rcd (.typ A S T)) → A ∈ labels R
  | _, _, .typ, _, _, _, hc => by cases hc; simp [labels]
  | _, _, .fldVal _, _, _, _, hc | _, _, .fldSngl, _, _, _, hc => by cases hc
  | _, _, .and hr1 hr2 _, _, _, _, .left h => by simp [labels, comp_typ_mem_labels hr1 h]
  | _, _, .and hr1 hr2 _, _, _, _, .right h => by simp [labels, comp_typ_mem_labels hr2 h]

theorem comp_fld_mem_labels : ∀ {s} {R : Ty s}, Record R → ∀ {a : Label} {T : Ty s},
    Comp R (.rcd (.trm a T)) → a ∈ labels R
  | _, _, .typ, _, _, hc => by cases hc
  | _, _, .fldVal _, _, _, hc | _, _, .fldSngl, _, _, hc => by cases hc; simp [labels]
  | _, _, .and hr1 hr2 _, _, _, .left h => by simp [labels, comp_fld_mem_labels hr1 h]
  | _, _, .and hr1 hr2 _, _, _, .right h => by simp [labels, comp_fld_mem_labels hr2 h]

theorem member_of_comp_typ : ∀ {s} {R : Ty s}, Record R → ∀ {A : Label} {S T : Ty s},
    Comp R (.rcd (.typ A S T)) → S = T ∧ member R A = some T
  | _, _, .typ, _, _, _, hc => by cases hc; exact ⟨rfl, by simp [member]⟩
  | _, _, .fldVal _, _, _, _, hc | _, _, .fldSngl, _, _, _, hc => by cases hc
  | _, _, .and hr1 hr2 hd, A, _, _, .left hc1 => by
      obtain ⟨rfl, hm1⟩ := member_of_comp_typ hr1 hc1
      have hnot2 := member_none_of_not_label hr2 (hd A (comp_typ_mem_labels hr1 hc1))
      exact ⟨rfl, by simp [member, hnot2, hm1]⟩
  | _, _, .and _ hr2 _, _, _, _, .right hc2 => by
      obtain ⟨rfl, hm2⟩ := member_of_comp_typ hr2 hc2
      exact ⟨rfl, by simp [member, hm2]⟩

theorem fieldMember_of_comp_fld : ∀ {s} {R : Ty s}, Record R → ∀ {a : Label} {T : Ty s},
    Comp R (.rcd (.trm a T)) → fieldMember R a = some T ∧ (ValShape T ∨ ∃ q, T = .sngl q)
  | _, _, .typ, _, _, hc => by cases hc
  | _, _, .fldVal hv, _, _, hc => by cases hc; exact ⟨by simp [fieldMember], .inl hv⟩
  | _, _, .fldSngl, _, _, hc => by cases hc; exact ⟨by simp [fieldMember], .inr ⟨_, rfl⟩⟩
  | _, _, .and hr1 hr2 hd, a, _, .left hc1 => by
      obtain ⟨hm1, hsh⟩ := fieldMember_of_comp_fld hr1 hc1
      have hnot2 := fieldMember_none_of_not_label hr2 (hd a (comp_fld_mem_labels hr1 hc1))
      exact ⟨by simp [fieldMember, hnot2, hm1], hsh⟩
  | _, _, .and _ hr2 _, _, _, .right hc2 => by
      obtain ⟨hm2, hsh⟩ := fieldMember_of_comp_fld hr2 hc2
      exact ⟨by simp [fieldMember, hm2], hsh⟩

structure Ctx (s : Sig) where
  lookup : BVar s .var → Ty s
  bare : BVar s .var → Bool

def Ctx.nil : Ctx [] where
  lookup x := nomatch x
  bare x := nomatch x

def Ctx.cons (Γ : Ctx s) (T : Ty s) (isBare : Bool := false) : Ctx (s,x) where
  lookup
    | .here => T.weaken
    | .there y => (Γ.lookup y).weaken
  bare
    | .here => isBare
    | .there y => Γ.bare y

/-- Canonical literal-node lookup in `Γ` (requires bare root along every step). -/
def Ctx.nodeTy (Γ : Ctx s) : Path s → Option (Ty s)
  | .var x =>
      if Γ.bare x then
        match Γ.lookup x with
        | .mu T0 => some (.mu T0)
        | .all S T => some (.all S T)
        | _ => none
      else none
  | .sel p a =>
      match Γ.nodeTy p with
      | some (.mu T0) =>
          match fieldMember (T0.substPath p) a with
          | some (.mu T1) => some (.mu T1)
          | some (.all S T1) => some (.all S T1)
          | _ => none
      | _ => none

/-- Definition-based bare path check (true iff `p` is a bare literal object node). -/
def Ctx.barePath (Γ : Ctx s) : Path s → Bool
  | .var x => Γ.bare x
  | .sel p a =>
      if Γ.barePath p then
        match Γ.nodeTy p with
        | some (.mu T0) =>
            match fieldMember (T0.substPath p) a with
            | some (.mu _) => true
            | _ => false
        | _ => false
      else false

/-- Bare-value context invariant: every variable is bare and has a value shape (`μ(Record)` or `∀`). -/
def Ctx.WF (Γ : Ctx s) : Prop :=
  ∀ x, Γ.bare x = true ∧ ValShape (Γ.lookup x)

theorem Record.fieldMember_shape : ∀ {s} {R : Ty s}, Record R → ∀ {a : Label} {Tf : Ty s},
    fieldMember R a = some Tf → ValShape Tf ∨ ∃ q, Tf = .sngl q
  | _, _, .typ, _, _, h => by cases h
  | _, _, .fldVal hv, _, _, h => by
      simp only [fieldMember] at h; split at h
      · cases h; exact .inl hv
      · cases h
  | _, _, .fldSngl, _, _, h => by
      simp only [fieldMember] at h; split at h
      · cases h; exact .inr ⟨_, rfl⟩
      · cases h
  | _, _, .and hr1 hr2 _, a, _, h => by
      simp only [fieldMember] at h
      cases h2 : fieldMember _ a with
      | some _ => rw [h2] at h; cases h; exact Record.fieldMember_shape hr2 h2
      | none => rw [h2] at h; exact Record.fieldMember_shape hr1 h

theorem Ctx.nodeTy_valShape {Γ : Ctx s} (hwf : Γ.WF) :
    ∀ {p : Path s} {U : Ty s}, Γ.nodeTy p = some U → ValShape U
  | .var x, U, h => by
      simp only [Ctx.nodeTy] at h
      obtain ⟨hb, hsh⟩ := hwf x
      rw [hb] at h; simp only [↓reduceIte] at h
      generalize hl : Γ.lookup x = Tx at hsh h
      cases hsh with
      | mu hr => cases h; exact .mu hr
      | all => cases h; exact .all
  | .sel p a, U, h => by
      simp only [Ctx.nodeTy] at h
      cases hnp : Γ.nodeTy p with
      | none => rw [hnp] at h; cases h
      | some Up =>
          rw [hnp] at h
          have hshp := Ctx.nodeTy_valShape hwf hnp
          cases Up with
          | mu T0 =>
              cases hshp with
              | mu hr0 =>
                  dsimp only at h
                  have hr0' := hr0.subst (PathSubst.one p)
                  cases hfm : fieldMember (T0.substPath p) a with
                  | none => rw [hfm] at h; cases h
                  | some Tf =>
                      rw [hfm] at h
                      rcases Record.fieldMember_shape hr0' hfm with hv | ⟨q, rfl⟩
                      · cases hv with
                        | mu hr1 => cases h; exact .mu hr1
                        | all => cases h; exact .all
                      · cases h
          | _ => cases h

/-- One deterministic alias step in `Γ` (`defp q` fields on bare literal nodes). -/
inductive AliasStep (Γ : Ctx s) : Path s → Path s → Prop where
  | base : Γ.nodeTy p = some (.mu T0) →
      fieldMember (T0.substPath p) a = some (.sngl q) →
      AliasStep Γ (.sel p a) q
  | sel : AliasStep Γ p p' → AliasStep Γ (.sel p a) (.sel p' a)

inductive AliasStar (Γ : Ctx s) : Path s → Path s → Prop where
  | refl : AliasStar Γ p p
  | step : AliasStep Γ p q → AliasStar Γ q r → AliasStar Γ p r

inductive AliasEq (Γ : Ctx s) : Path s → Path s → Prop where
  | refl : AliasEq Γ p p
  | step : AliasStep Γ p q → AliasEq Γ p q
  | symm : AliasEq Γ p q → AliasEq Γ q p
  | trans : AliasEq Γ p q → AliasEq Γ q r → AliasEq Γ p r

theorem nodeTy_no_aliasStep {Γ : Ctx s} :
    ∀ {p : Path s} {U : Ty s} {q : Path s}, Γ.nodeTy p = some U → ¬ AliasStep Γ p q
  | .var _, _, _, _, h => nomatch h
  | .sel p0 a, _, _, hn, h => by
      cases h with
      | base hn0 hf => simp only [Ctx.nodeTy, hn0, hf] at hn; cases hn
      | sel h0 =>
          simp only [Ctx.nodeTy] at hn
          cases hnp : Γ.nodeTy p0 with
          | none => rw [hnp] at hn; cases hn
          | some _ => exact nodeTy_no_aliasStep hnp h0

theorem AliasStep.det {Γ : Ctx s} :
    ∀ {p q1 q2 : Path s}, AliasStep Γ p q1 → AliasStep Γ p q2 → q1 = q2
  | _, _, _, .base hn1 hf1, .base hn2 hf2 => by
      rw [hn1] at hn2; cases hn2; rw [hf1] at hf2; cases hf2; rfl
  | _, _, _, .base hn1 _, .sel h2 => (nodeTy_no_aliasStep hn1 h2).elim
  | _, _, _, .sel h1, .base hn2 _ => (nodeTy_no_aliasStep hn2 h1).elim
  | _, _, _, .sel h1, .sel h2 => congrArg (fun p => Path.sel p _) (AliasStep.det h1 h2)

theorem AliasStar.of_node {Γ : Ctx s} {r p : Path s} {U : Ty s}
    (hn : Γ.nodeTy r = some U) (hs : AliasStar Γ r p) : r = p := by
  cases hs with
  | refl => rfl
  | step h _ => exact (nodeTy_no_aliasStep hn h).elim

theorem AliasStar.det_node {Γ : Ctx s} {p r1 r2 : Path s} {U1 U2 : Ty s}
    (h1 : AliasStar Γ p r1) (h2 : AliasStar Γ p r2)
    (hn1 : Γ.nodeTy r1 = some U1) (hn2 : Γ.nodeTy r2 = some U2) : r1 = r2 := by
  induction h1 with
  | refl => exact AliasStar.of_node hn1 h2
  | step hs1 _ ih =>
      cases h2 with
      | refl => exact (nodeTy_no_aliasStep hn2 hs1).elim
      | step hs2 h2' => cases AliasStep.det hs1 hs2; exact ih h2' hn1

/-- Functional-graph confluence: alias-equivalent paths reach the exact same literal node. -/
theorem AliasEq.reaches_node_iff {Γ : Ctx s} {p q r : Path s} {U : Ty s}
    (heq : AliasEq Γ p q) (hn : Γ.nodeTy r = some U) :
    AliasStar Γ p r ↔ AliasStar Γ q r := by
  induction heq with
  | refl => exact Iff.rfl
  | step hs =>
      refine ⟨fun hp => ?_, fun hq => .step hs hq⟩
      cases hp with
      | refl => exact (nodeTy_no_aliasStep hn hs).elim
      | step hs' hr => cases AliasStep.det hs hs'; exact hr
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem AliasEq.sel {Γ : Ctx s} {p q : Path s} (h : AliasEq Γ p q) (a : Label) :
    AliasEq Γ (.sel p a) (.sel q a) := by
  induction h with
  | refl => exact .refl
  | step hs => exact .step (.sel hs)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Structural congruence of `AliasEq Γ` on types. -/
inductive TyEq : {s : Sig} → Ctx s → Ty s → Ty s → Prop where
  | refl : TyEq Γ T T
  | symm : TyEq Γ S T → TyEq Γ T S
  | trans : TyEq Γ S M → TyEq Γ M T → TyEq Γ S T
  | typ : TyEq Γ S1 S2 → TyEq Γ T1 T2 → TyEq Γ (.rcd (.typ A S1 T1)) (.rcd (.typ A S2 T2))
  | trm : TyEq Γ T1 T2 → TyEq Γ (.rcd (.trm a T1)) (.rcd (.trm a T2))
  | and : TyEq Γ S1 S2 → TyEq Γ T1 T2 → TyEq Γ (.and S1 T1) (.and S2 T2)
  | or : TyEq Γ S1 S2 → TyEq Γ T1 T2 → TyEq Γ (.or S1 T1) (.or S2 T2)
  | sel : AliasEq Γ p q → TyEq Γ (.sel p A) (.sel q A)
  | sngl : AliasEq Γ p q → TyEq Γ (.sngl p) (.sngl q)
  | mu : TyEq (Γ.cons .top false) T1 T2 → TyEq Γ (.mu T1) (.mu T2)
  | all : TyEq Γ S1 S2 → TyEq (Γ.cons .top false) T1 T2 → TyEq Γ (.all S1 T1) (.all S2 T2)

/-- Type-member definition environment `Δ(p, A) = T` derived from bare literal nodes in `Γ`. -/
def Ctx.Defs (Γ : Ctx s) (p : Path s) (A : Label) (T : Ty s) : Prop :=
  ∃ r T0 U, AliasStar Γ p r ∧ Γ.nodeTy r = some (.mu T0) ∧
    Record T0 ∧ member T0 A = some U ∧ T = U.substPath r

theorem Ctx.Defs.det_of_aliasEq {Γ : Ctx s} {p q : Path s} {A : Label} {T1 T2 : Ty s}
    (h1 : Γ.Defs p A T1) (h2 : Γ.Defs q A T2) (heq : AliasEq Γ p q) : T1 = T2 := by
  obtain ⟨r1, T01, U1, hs1, hn1, _, hm1, rfl⟩ := h1
  obtain ⟨r2, T02, U2, hs2, hn2, _, hm2, rfl⟩ := h2
  have hs1' := (heq.reaches_node_iff hn2).mpr hs2
  have hr : r1 = r2 := AliasStar.det_node hs1 hs1' hn1 hn2
  subst hr
  rw [hn1] at hn2; cases hn2
  rw [hm1] at hm2; cases hm2
  rfl

/-! ## 2. Unified coercion grammar (`Co`, `Elem`), append, path, renaming, and substitutions -/

mutual

inductive Co : Sig → Nat → Type where
  | id : Co s n
  | var : BVar s .var → Co s n
  | both : Co s n → Co s n → Co s n
  | distBoth : Co s n → Co s n → Co s n
  | fldI : Path s → Label → Co s n → Co s n
  | sngl : Co s n → Co s n → Co s n
  | snoc : Co s n → Elem s n → Co s n

inductive Elem : Sig → Nat → Type where
  | top : Elem s n
  | bot : Elem s n
  | unfold : Elem s n
  | unfoldFree : Elem s n
  | fold : Elem s n
  | andL : Elem s n
  | andR : Elem s n
  | pair : Co s n → Co s n → Elem s n
  | inl : Elem s n
  | inr : Elem s n
  | case : Co s n → Co s n → Elem s n
  | distL : Elem s n
  | fld : Label → Co s n → Elem s n
  | prj : Label → Elem s n
  | selS : Label → Co s n → Elem s n
  | typ : Label → Co s n → Co s n → Elem s n
  | all : Co s n → Co (s,x) n → Elem s n
  | mu : Co (s,x) n → Elem s n
  | up : Label → Co s n → Elem s n
  | dn : Label → Co s n → Co s n → Elem s n
  | inC : Label → Co s n → Elem s n
  | outC : Label → Elem s n
  | conv : Co s n → Elem s n
  | cvar : Fin n → Elem s n
  | fix : Co s (n + 1) → Elem s n

end

abbrev Co.one (e : Elem s n) : Co s n := .snoc .id e

def Co.append (c : Co s n) : Co s n → Co s n
  | .id => c
  | .var x => .var x
  | .both c1 c2 => .both c1 c2
  | .distBoth c1 c2 => .distBoth c1 c2
  | .fldI p a Q => .fldI p a Q
  | .sngl k c0 => .sngl k c0
  | .snoc d e => .snoc (c.append d) e

/-- Syntactic path of a grounded coercion (defaults to `none` on `id`). -/
def Co.path? : Co s n → Option (Path s)
  | .id => none
  | .var x => some (.var x)
  | .both c1 _ => c1.path?
  | .distBoth c1 _ => c1.path?
  | .fldI p _ _ => some p
  | .sngl k _ => k.path?
  | .snoc c (.prj a) => c.path?.map (fun p => .sel p a)
  | .snoc c (.selS a _) => c.path?.map (fun p => .sel p a)
  | .snoc c _ => c.path?

def Co.ofPath : Path s → Co s n
  | .var x => .var x
  | .sel p a => .snoc (Co.ofPath p) (.prj a)

theorem Co.append_assoc (c d : Co s n) : ∀ (k : Co s n),
    (c.append d).append k = c.append (d.append k)
  | .id | .var _ | .both _ _ | .distBoth _ _ | .fldI _ _ _ | .sngl _ _ => rfl
  | .snoc k _ => by simp only [Co.append, Co.append_assoc c d k]

mutual

def Co.rename : Co s1 n → Rename s1 s2 → Co s2 n
  | .id, _ => .id
  | .var x, ρ => .var (ρ.var x)
  | .both c1 c2, ρ => .both (c1.rename ρ) (c2.rename ρ)
  | .distBoth c1 c2, ρ => .distBoth (c1.rename ρ) (c2.rename ρ)
  | .fldI p a Q, ρ => .fldI (p.rename ρ) a (Q.rename ρ)
  | .sngl k c, ρ => .sngl (k.rename ρ) (c.rename ρ)
  | .snoc c e, ρ => .snoc (c.rename ρ) (e.rename ρ)

def Elem.rename : Elem s1 n → Rename s1 s2 → Elem s2 n
  | .top, _ => .top
  | .bot, _ => .bot
  | .unfold, _ => .unfold
  | .unfoldFree, _ => .unfoldFree
  | .fold, _ => .fold
  | .andL, _ => .andL
  | .andR, _ => .andR
  | .pair c d, ρ => .pair (c.rename ρ) (d.rename ρ)
  | .inl, _ => .inl
  | .inr, _ => .inr
  | .case c d, ρ => .case (c.rename ρ) (d.rename ρ)
  | .distL, _ => .distL
  | .fld a c, ρ => .fld a (c.rename ρ)
  | .prj a, _ => .prj a
  | .selS a Q, ρ => .selS a (Q.rename ρ)
  | .typ A c d, ρ => .typ A (c.rename ρ) (d.rename ρ)
  | .all c d, ρ => .all (c.rename ρ) (d.rename ρ.lift)
  | .mu c, ρ => .mu (c.rename ρ.lift)
  | .up A k, ρ => .up A (k.rename ρ)
  | .dn A k d, ρ => .dn A (k.rename ρ) (d.rename ρ)
  | .inC A d, ρ => .inC A (d.rename ρ)
  | .outC A, _ => .outC A
  | .conv k, ρ => .conv (k.rename ρ)
  | .cvar i, _ => .cvar i
  | .fix body, ρ => .fix (body.rename ρ)

end

def Co.weaken (c : Co s n) : Co (s,x) n := c.rename Rename.succ

def pathOkRoots (ok : BVar s .var → Bool) : Path s → Bool
  | .var x => ok x
  | .sel p _ => pathOkRoots ok p

def liftAllow (ok : BVar s .var → Bool) : BVar (s,x) .var → Bool
  | .here => true
  | .there y => ok y

def blockHere : BVar (s,x) .var → Bool
  | .here => false
  | .there _ => true

mutual

def Co.okRoots (ok : BVar s .var → Bool) : Co s n → Bool
  | .id => true
  | .var x => ok x
  | .both c1 c2 | .distBoth c1 c2 | .sngl c1 c2 => c1.okRoots ok && c2.okRoots ok
  | .fldI p _ Q => pathOkRoots ok p && Q.okRoots ok
  | .snoc c e => c.okRoots ok && e.okRoots ok

def Elem.okRoots (ok : BVar s .var → Bool) : Elem s n → Bool
  | .top | .bot | .unfold | .unfoldFree | .fold | .andL | .andR | .inl | .inr
  | .distL | .prj _ | .outC _ | .cvar _ => true
  | .pair c d | .case c d | .typ _ c d | .dn _ c d => c.okRoots ok && d.okRoots ok
  | .fld _ c | .selS _ c | .up _ c | .inC _ c | .conv c | .fix c => c.okRoots ok
  | .all c d => c.okRoots ok && d.okRoots (liftAllow ok)
  | .mu c => c.okRoots (liftAllow ok)

end

mutual

def Co.psubst : Co s1 n → PathSubst s1 s2 → Co s2 n
  | .id, _ => .id
  | .var x, σ => Co.ofPath (σ.var x)
  | .both c1 c2, σ => .both (c1.psubst σ) (c2.psubst σ)
  | .distBoth c1 c2, σ => .distBoth (c1.psubst σ) (c2.psubst σ)
  | .fldI p a Q, σ => .fldI (p.subst σ) a (Q.psubst σ)
  | .sngl k c, σ => .sngl (k.psubst σ) (c.psubst σ)
  | .snoc c e, σ => .snoc (c.psubst σ) (e.psubst σ)

def Elem.psubst : Elem s1 n → PathSubst s1 s2 → Elem s2 n
  | .top, _ => .top
  | .bot, _ => .bot
  | .unfold, _ => .unfold
  | .unfoldFree, _ => .unfoldFree
  | .fold, _ => .fold
  | .andL, _ => .andL
  | .andR, _ => .andR
  | .pair c d, σ => .pair (c.psubst σ) (d.psubst σ)
  | .inl, _ => .inl
  | .inr, _ => .inr
  | .case c d, σ => .case (c.psubst σ) (d.psubst σ)
  | .distL, _ => .distL
  | .fld a c, σ => .fld a (c.psubst σ)
  | .prj a, _ => .prj a
  | .selS a Q, σ => .selS a (Q.psubst σ)
  | .typ A c d, σ => .typ A (c.psubst σ) (d.psubst σ)
  | .all c d, σ => .all (c.psubst σ) (d.psubst σ.lift)
  | .mu c, σ => .mu (c.psubst σ.lift)
  | .up A k, σ => .up A (k.psubst σ)
  | .dn A k d, σ => .dn A (k.psubst σ) (d.psubst σ)
  | .inC A d, σ => .inC A (d.psubst σ)
  | .outC A, _ => .outC A
  | .conv k, σ => .conv (k.psubst σ)
  | .cvar i, _ => .cvar i
  | .fix body, σ => .fix (body.psubst σ)

end

mutual

def Co.crename : Co s n1 → (Fin n1 → Fin n2) → Co s n2
  | .id, _ => .id
  | .var x, _ => .var x
  | .both c1 c2, f => .both (c1.crename f) (c2.crename f)
  | .distBoth c1 c2, f => .distBoth (c1.crename f) (c2.crename f)
  | .fldI p a Q, f => .fldI p a (Q.crename f)
  | .sngl k c, f => .sngl (k.crename f) (c.crename f)
  | .snoc c e, f => .snoc (c.crename f) (e.crename f)

def Elem.crename : Elem s n1 → (Fin n1 → Fin n2) → Elem s n2
  | .top, _ => .top
  | .bot, _ => .bot
  | .unfold, _ => .unfold
  | .unfoldFree, _ => .unfoldFree
  | .fold, _ => .fold
  | .andL, _ => .andL
  | .andR, _ => .andR
  | .pair c d, f => .pair (c.crename f) (d.crename f)
  | .inl, _ => .inl
  | .inr, _ => .inr
  | .case c d, f => .case (c.crename f) (d.crename f)
  | .distL, _ => .distL
  | .fld a c, f => .fld a (c.crename f)
  | .prj a, _ => .prj a
  | .selS a Q, f => .selS a (Q.crename f)
  | .typ A c d, f => .typ A (c.crename f) (d.crename f)
  | .all c d, f => .all (c.crename f) (d.crename f)
  | .mu c, f => .mu (c.crename f)
  | .up A k, f => .up A (k.crename f)
  | .dn A k d, f => .dn A (k.crename f) (d.crename f)
  | .inC A d, f => .inC A (d.crename f)
  | .outC A, _ => .outC A
  | .conv k, f => .conv (k.crename f)
  | .cvar i, f => .cvar (f i)
  | .fix body, f => .fix (body.crename (Fin.cases 0 (fun j => (f j).succ)))

end

def Co.cweaken (c : Co s n) : Co s (n + 1) := c.crename Fin.succ
def Co.ofClosed (c : Co s 0) : Co s n := c.crename (fun i => nomatch i)

mutual

def Co.csubstCo : Co s n1 → (Fin n1 → Co s n2) → Co s n2
  | .id, _ => .id
  | .var x, _ => .var x
  | .both c1 c2, f => .both (c1.csubstCo f) (c2.csubstCo f)
  | .distBoth c1 c2, f => .distBoth (c1.csubstCo f) (c2.csubstCo f)
  | .fldI p a Q, f => .fldI p a (Q.csubstCo f)
  | .sngl k c, f => .sngl (k.csubstCo f) (c.csubstCo f)
  | .snoc c (.cvar i), f => (c.csubstCo f).append (f i)
  | .snoc c e, f => .snoc (c.csubstCo f) (e.csubstCo f)

def Elem.csubstCo : Elem s n1 → (Fin n1 → Co s n2) → Elem s n2
  | .top, _ => .top
  | .bot, _ => .bot
  | .unfold, _ => .unfold
  | .unfoldFree, _ => .unfoldFree
  | .fold, _ => .fold
  | .andL, _ => .andL
  | .andR, _ => .andR
  | .pair c d, f => .pair (c.csubstCo f) (d.csubstCo f)
  | .inl, _ => .inl
  | .inr, _ => .inr
  | .case c d, f => .case (c.csubstCo f) (d.csubstCo f)
  | .distL, _ => .distL
  | .fld a c, f => .fld a (c.csubstCo f)
  | .prj a, _ => .prj a
  | .selS a Q, f => .selS a (Q.csubstCo f)
  | .typ A c d, f => .typ A (c.csubstCo f) (d.csubstCo f)
  | .all c d, f => .all (c.csubstCo f) (d.csubstCo (fun i => (f i).weaken))
  | .mu c, f => .mu (c.csubstCo (fun i => (f i).weaken))
  | .up A k, f => .up A (k.csubstCo f)
  | .dn A k d, f => .dn A (k.csubstCo f) (d.csubstCo f)
  | .inC A d, f => .inC A (d.csubstCo f)
  | .outC A, _ => .outC A
  | .conv k, f => .conv (k.csubstCo f)
  | .cvar _, _ => .top
  | .fix body, f => .fix (body.csubstCo (Fin.cases (.one (.cvar 0)) (fun j => (f j).cweaken)))

end

def Co.subst0 (body : Co s (n + 1)) (e : Co s n) : Co s n :=
  body.csubstCo (Fin.cases e (fun j => .one (.cvar j)))

/-! ## 3. Productivity guard (`PureK`, `ProdSpine`, `ProdPair`, `ProdValid`) -/

def liftCoerced (bare : BVar s .var → Bool) : BVar (s,x) .var → Bool
  | .here => false
  | .there y => bare y

mutual

def PureK (b : BVar s .var → Bool) : Co s n → Bool
  | .id => true
  | .var x => b x
  | .both c1 c2 | .sngl c1 c2 => PureK b c1 && PureK b c2
  | .distBoth _ _ => false
  | .fldI _ _ Q => PureK b Q
  | .snoc c e => PureK b c && PureKElem b e

def PureKElem (b : BVar s .var → Bool) : Elem s n → Bool
  | .top | .bot | .unfold | .unfoldFree | .fold | .andL | .andR
  | .inl | .inr | .prj _ | .outC _ => true
  | .pair c d | .case c d | .dn _ c d => PureK b c && PureK b d
  | .fld _ c | .selS _ c | .up _ c | .inC _ c | .conv c => PureK b c
  | .all c d => PureK b c && PureK (liftCoerced b) d
  | .mu c => PureK (liftCoerced b) c
  | .distL | .typ _ _ _ | .cvar _ | .fix _ => false

end

mutual

def ProdSpine (b : BVar s .var → Bool) : Co s n → Bool
  | .id => true
  | .var _ | .both _ _ | .distBoth _ _ | .fldI _ _ _ | .sngl _ _ => false
  | .snoc c e => ProdSpine b c && ProdSpineElem b e

def ProdSpineElem (b : BVar s .var → Bool) : Elem s n → Bool
  | .top | .bot | .unfold | .unfoldFree | .fold | .inl | .inr => true
  | .cvar _ | .andL | .andR | .case _ _ | .distL | .prj _ | .selS _ _
  | .typ _ _ _ | .up _ _ | .outC _ => false
  | .pair c d => ProdPair b c && ProdPair b d
  | .fld _ c => ProdPair b c
  | .all c d => ProdValid b c && ProdValid (liftCoerced b) d
  | .mu c => ProdSpine (liftCoerced b) c
  | .dn _ k d => PureK b k && ProdPair b d
  | .inC _ d => ProdPair b d
  | .conv k => PureK b k
  | .fix body => ProdSpine b body

def ProdPair (b : BVar s .var → Bool) : Co s n → Bool
  | .id => true
  | .var _ | .both _ _ | .distBoth _ _ | .fldI _ _ _ | .sngl _ _ => false
  | .snoc c e => ProdPair b c && ProdPairElem b e

def ProdPairElem (b : BVar s .var → Bool) : Elem s n → Bool
  | .top | .bot | .unfold | .unfoldFree | .fold | .inl | .inr | .cvar _ => true
  | .andL | .andR | .case _ _ | .distL | .prj _ | .selS _ _
  | .typ _ _ _ | .up _ _ | .outC _ => false
  | .pair c d => ProdPair b c && ProdPair b d
  | .fld _ c => ProdPair b c
  | .all c d => ProdValid b c && ProdValid (liftCoerced b) d
  | .mu c => ProdPair (liftCoerced b) c
  | .dn _ k d => PureK b k && ProdPair b d
  | .inC _ d => ProdPair b d
  | .conv k => PureK b k
  | .fix body => ProdSpine b body

def ProdValid (b : BVar s .var → Bool) : Co s n → Bool
  | .id | .var _ => true
  | .both c1 c2 | .distBoth c1 c2 | .sngl c1 c2 => ProdValid b c1 && ProdValid b c2
  | .fldI _ _ Q => ProdValid b Q
  | .snoc c e => ProdValid b c && ProdValidElem b e

def ProdValidElem (b : BVar s .var → Bool) : Elem s n → Bool
  | .top | .bot | .unfold | .unfoldFree | .fold | .andL | .andR | .inl | .inr
  | .distL | .prj _ | .outC _ | .cvar _ => true
  | .pair c d | .case c d | .typ _ c d | .dn _ c d => ProdValid b c && ProdValid b d
  | .fld _ c | .selS _ c | .up _ c | .inC _ c | .conv c => ProdValid b c
  | .all c d => ProdValid b c && ProdValid (liftCoerced b) d
  | .mu c => ProdValid (liftCoerced b) c
  | .fix body => ProdSpine b body

end

abbrev PureK0 (c : Co s n) : Bool := PureK (fun _ => true) c
abbrev SpineSafe (c : Co s n) : Bool := ProdSpine (fun _ => true) c
abbrev UnderPair (c : Co s n) : Bool := ProdPair (fun _ => true) c
abbrev ValidCo (c : Co s n) : Bool := ProdValid (fun _ => true) c

/-! ## 4. ONE coercion typing judgment `CoTy` (paths, singletons, unions, `fix`, `in`/`out`) -/

abbrev CoEntry (s : Sig) := Option (Path s) × Ty s × Ty s
abbrev CoEnv (s : Sig) (n : Nat) := Fin n → CoEntry s

def CoEnv.empty {s : Sig} : CoEnv s 0 := fun i => nomatch i
def CoEnv.cons {s : Sig} {n : Nat} (Φ : CoEnv s n) (e : CoEntry s) : CoEnv s (n + 1) := Fin.cases e Φ
def CoEnv.rename {s1 s2 : Sig} {n : Nat} (Φ : CoEnv s1 n) (ρ : Rename s1 s2) : CoEnv s2 n :=
  fun i => let (o, S, T) := Φ i; (o.map (·.rename ρ), S.rename ρ, T.rename ρ)
def CoEnv.weaken {s : Sig} {n : Nat} (Φ : CoEnv s n) : CoEnv (s,x) n := Φ.rename Rename.succ
def CoEnv.psubst {s1 s2 : Sig} {n : Nat} (Φ : CoEnv s1 n) (σ : PathSubst s1 s2) : CoEnv s2 n :=
  fun i => let (o, S, T) := Φ i; (o.map (·.subst σ), S.subst σ, T.subst σ)

inductive Src (s : Sig) : Type where
  | ty : Ty s → Src s
  | path : Path s → Src s

def Src.rename : Src s1 → Rename s1 s2 → Src s2
  | .ty S, ρ => .ty (S.rename ρ)
  | .path p, ρ => .path (p.rename ρ)

def Src.psubst : Src s1 → PathSubst s1 s2 → Src s2
  | .ty S, σ => .ty (S.subst σ)
  | .path p, σ => .path (p.subst σ)

abbrev SubjLe (o' o : Option (Path s)) : Prop := o' = none ∨ o' = o

inductive CoTy : Bool → {s : Sig} → {n : Nat} → Ctx s → CoEnv s n → Option (Path s) →
    Co s n → Src s → Ty s → Prop where
  | id : CoTy rt Γ Φ o .id (.ty S) S
  | var : CoTy rt Γ Φ (some (.var x)) (.var x) (.path (.var x)) (Γ.lookup x)
  | both : CoTy rt Γ Φ (some p) c1 (.path p) T1 → CoTy rt Γ Φ (some p) c2 (.path p) T2 →
      CoTy rt Γ Φ (some p) (.both c1 c2) (.path p) (.and T1 T2)
  | bothRT : CoTy true Γ Φ o c1 src T1 → CoTy true Γ Φ o c2 src T2 →
      CoTy true Γ Φ o (.both c1 c2) src (.and T1 T2)
  | distBoth : CoTy true Γ Φ o c1 src (.or S1 S2) → CoTy true Γ Φ o c2 src U →
      CoTy true Γ Φ o (.distBoth c1 c2) src (.or (.and S1 U) (.and S2 U))
  | fldI : CoTy rt Γ Φ (some (.sel p a)) Q (.path (.sel p a)) T →
      CoTy rt Γ Φ (some p) (.fldI p a Q) (.path p) (.rcd (.trm a T))
  | sngl : CoTy rt Γ Φ (some p) k (.path p) (.sngl q) → CoTy rt Γ Φ (some q) c (.path q) T →
      CoTy rt Γ Φ (some p) (.sngl k c) (.path p) T
  | top : CoTy rt Γ Φ o c src S → CoTy rt Γ Φ o (.snoc c .top) src .top
  | bot : CoTy rt Γ Φ o c src .bot → CoTy rt Γ Φ o (.snoc c .bot) src T
  | unfold : CoTy rt Γ Φ (some p) c src (.mu T) →
      CoTy rt Γ Φ (some p) (.snoc c .unfold) src (T.substPath p)
  | unfoldFree : CoTy rt Γ Φ o c src (.mu T.weaken) →
      CoTy rt Γ Φ o (.snoc c .unfoldFree) src T
  | fold : CoTy rt Γ Φ (some p) c src (T.substPath p) →
      CoTy rt Γ Φ (some p) (.snoc c .fold) src (.mu T)
  | andL : CoTy rt Γ Φ o c src (.and S U) → CoTy rt Γ Φ o (.snoc c .andL) src S
  | andR : CoTy rt Γ Φ o c src (.and S U) → CoTy rt Γ Φ o (.snoc c .andR) src U
  | pair : CoTy rt Γ Φ o c src S →
      CoTy false Γ Φ o d1 (.ty S) T1 → CoTy false Γ Φ o d2 (.ty S) T2 →
      CoTy rt Γ Φ o (.snoc c (.pair d1 d2)) src (.and T1 T2)
  | inl : CoTy rt Γ Φ o c src S → CoTy rt Γ Φ o (.snoc c .inl) src (.or S U)
  | inr : CoTy rt Γ Φ o c src U → CoTy rt Γ Φ o (.snoc c .inr) src (.or S U)
  | case : CoTy rt Γ Φ o c src (.or S1 S2) →
      CoTy false Γ Φ o d1 (.ty S1) T → CoTy false Γ Φ o d2 (.ty S2) T →
      CoTy rt Γ Φ o (.snoc c (.case d1 d2)) src T
  | distL : CoTy rt Γ Φ o c src (.and (.or S1 S2) U) →
      CoTy rt Γ Φ o (.snoc c .distL) src (.or (.and S1 U) (.and S2 U))
  | fld : CoTy rt Γ Φ o c src (.rcd (.trm a S)) →
      CoTy false Γ Φ (o.map (fun p => Path.sel p a)) d (.ty S) T →
      CoTy rt Γ Φ o (.snoc c (.fld a d)) src (.rcd (.trm a T))
  | prj : CoTy rt Γ Φ (some p) c (.path p) (.rcd (.trm a T)) →
      CoTy rt Γ Φ (some (.sel p a)) (.snoc c (.prj a)) (.path (.sel p a)) T
  | selS : CoTy rt Γ Φ (some p) k (.path p) (.sngl q) →
      CoTy rt Γ Φ (some (.sel q a)) Q (.path (.sel q a)) U →
      CoTy rt Γ Φ (some (.sel p a)) (.snoc k (.selS a Q)) (.path (.sel p a)) (.sngl (.sel q a))
  | typ : CoTy rt Γ Φ o c src (.rcd (.typ A S1 T1)) →
      CoTy false Γ Φ none d1 (.ty S2) S1 → CoTy false Γ Φ none d2 (.ty T1) T2 →
      CoTy rt Γ Φ o (.snoc c (.typ A d1 d2)) src (.rcd (.typ A S2 T2))
  | all : CoTy rt Γ Φ o c src (.all S1 T1) →
      CoTy false Γ Φ none d1 (.ty S2) S1 →
      CoTy false (Γ.cons S2 false) Φ.weaken none d2 (.ty T1) T2 →
      CoTy rt Γ Φ o (.snoc c (.all d1 d2)) src (.all S2 T2)
  | mu : CoTy rt Γ Φ o c src (.mu S) →
      d.okRoots blockHere = true →
      CoTy false (Γ.cons .top false) Φ.weaken none d (.ty S) T →
      CoTy rt Γ Φ o (.snoc c (.mu d)) src (.mu T)
  | up : CoTy rt Γ Φ o c src (.sel p A) →
      CoTy rt Γ Φ (some p) k (.path p) (.rcd (.typ A S T)) →
      CoTy rt Γ Φ o (.snoc c (.up A k)) src T
  | dn : CoTy rt Γ Φ o c src S' →
      CoTy rt Γ Φ (some p) k (.path p) (.rcd (.typ A S T)) →
      CoTy false Γ Φ o d (.ty S') S →
      CoTy rt Γ Φ o (.snoc c (.dn A k d)) src (.sel p A)
  | inC : CoTy rt Γ Φ o c src S' →
      Γ.Defs p A T →
      CoTy false Γ Φ o d (.ty S') T →
      CoTy rt Γ Φ o (.snoc c (.inC A d)) src (.sel p A)
  | outC : CoTy rt Γ Φ o c src (.sel p A) →
      Γ.Defs p A T →
      CoTy rt Γ Φ o (.snoc c (.outC A)) src T
  | conv : CoTy rt Γ Φ o c src S →
      CoTy rt Γ Φ (some p) k (.path p) (.sngl q) →
      (Nonempty (Repl p q S T) ∨ Nonempty (Repl q p S T)) →
      CoTy rt Γ Φ o (.snoc c (.conv k)) src T
  | cvar : CoTy rt Γ Φ o c src S →
      Φ i = (o', S, T) → SubjLe o' o →
      CoTy rt Γ Φ o (.snoc c (.cvar i)) src T
  | fix : CoTy rt Γ Φ o c src S →
      ProdSpine Γ.bare body = true →
      CoTy false Γ (Φ.cons (o', S, T)) o' body (.ty S) T →
      SubjLe o' o →
      CoTy rt Γ Φ o (.snoc c (.fix body)) src T
  | tyEq : CoTy rt Γ Φ o c src S → TyEq Γ S T → CoTy rt Γ Φ o c src T
  | pathEq : CoTy true Γ Φ (some q) c (.path q) T → AliasEq Γ p q →
      CoTy true Γ Φ (some p) c (.path p) T

theorem CoTy.toRT {Γ : Ctx s} {Φ : CoEnv s n} {o : Option (Path s)} {c : Co s n} {src : Src s} {T : Ty s}
    (h : CoTy false Γ Φ o c src T) : CoTy true Γ Φ o c src T := by
  generalize hrt : false = rt at h
  induction h with
  | id => exact .id
  | var => exact .var
  | both _ _ ih1 ih2 => exact .both (ih1 hrt) (ih2 hrt)
  | bothRT _ _ _ _ | distBoth _ _ _ _ | pathEq _ _ _ => cases hrt
  | fldI _ ih => exact .fldI (ih hrt)
  | sngl _ _ ih1 ih2 => exact .sngl (ih1 hrt) (ih2 hrt)
  | top _ ih => exact .top (ih hrt)
  | bot _ ih => exact .bot (ih hrt)
  | unfold _ ih => exact .unfold (ih hrt)
  | unfoldFree _ ih => exact .unfoldFree (ih hrt)
  | fold _ ih => exact .fold (ih hrt)
  | andL _ ih => exact .andL (ih hrt)
  | andR _ ih => exact .andR (ih hrt)
  | pair _ hd1 hd2 ih1 _ _ => exact .pair (ih1 hrt) hd1 hd2
  | inl _ ih => exact .inl (ih hrt)
  | inr _ ih => exact .inr (ih hrt)
  | case _ hd1 hd2 ih1 _ _ => exact .case (ih1 hrt) hd1 hd2
  | distL _ ih => exact .distL (ih hrt)
  | fld _ hd ih1 _ => exact .fld (ih1 hrt) hd
  | prj _ ih => exact .prj (ih hrt)
  | selS _ _ ih1 ih2 => exact .selS (ih1 hrt) (ih2 hrt)
  | typ _ hd1 hd2 ih1 _ _ => exact .typ (ih1 hrt) hd1 hd2
  | all _ hd1 hd2 ih1 _ _ => exact .all (ih1 hrt) hd1 hd2
  | mu _ hok hd ih1 _ => exact .mu (ih1 hrt) hok hd
  | up _ _ ih1 ih2 => exact .up (ih1 hrt) (ih2 hrt)
  | dn _ _ hd ih1 ih2 _ => exact .dn (ih1 hrt) (ih2 hrt) hd
  | inC _ hdef hd ih1 _ => exact .inC (ih1 hrt) hdef hd
  | outC _ hdef ih => exact .outC (ih hrt) hdef
  | conv _ _ hr ih1 ih2 => exact .conv (ih1 hrt) (ih2 hrt) hr
  | cvar _ hΦ hle ih => exact .cvar (ih hrt) hΦ hle
  | fix _ hsp hbody hle ih _ => exact .fix (ih hrt) hsp hbody hle
  | tyEq _ hte ih => exact .tyEq (ih hrt) hte

theorem CoTy.of_false {rt : Bool} {Γ : Ctx s} {Φ : CoEnv s n} {o : Option (Path s)}
    {c : Co s n} {src : Src s} {T : Ty s}
    (h : CoTy false Γ Φ o c src T) : CoTy rt Γ Φ o c src T := by
  cases rt with
  | false => exact h
  | true => exact h.toRT

theorem CoTy.to_true {rt : Bool} {Γ : Ctx s} {Φ : CoEnv s n} {o : Option (Path s)}
    {c : Co s n} {src : Src s} {T : Ty s}
    (h : CoTy rt Γ Φ o c src T) : CoTy true Γ Φ o c src T := by
  cases rt with
  | false => exact h.toRT
  | true => exact h

/-! ## 5. Normal forms (`Base`, `NF`) and pure syntactic deterministic `Step` -/

inductive Base : Co s 0 → Prop where
  | var : Base (.var x)
  | unfold : Base c → Base (.snoc c .unfold)
  | andL : Base c → Base (.snoc c .andL)
  | andR : Base c → Base (.snoc c .andR)
  | prj : Base c → Base (.snoc c (.prj a))

inductive NF : Co s 0 → Prop where
  | id : NF .id
  | base : Base c → NF c
  | both : NF (.both c1 c2)
  | fldI : NF (.fldI p a Q)
  | top : NF c → NF (.snoc c .top)
  | fold : NF c → NF (.snoc c .fold)
  | pair : NF c → NF (.snoc c (.pair d1 d2))
  | inl : NF c → NF (.snoc c .inl)
  | inr : NF c → NF (.snoc c .inr)
  | fld : NF c → NF (.snoc c (.fld a d))
  | selS : NF k → NF (.snoc k (.selS a Q))
  | typ : NF c → NF (.snoc c (.typ A d1 d2))
  | all : NF c → NF (.snoc c (.all d1 d2))
  | mu : NF c → NF (.snoc c (.mu d))
  | inC : NF c → NF (.snoc c (.inC A d))

/-- Pure syntactic one-step coercion reduction `c ⟼ c'` (store-free, deterministic). -/
inductive Step : Co s 0 → Co s 0 → Prop where
  | snocL : Step c c' → Step (.snoc c e) (.snoc c' e)
  | distStep : Step c1 c1' → Step (.distBoth c1 c2) (.distBoth c1' c2)
  | snglK : Step k k' → Step (.sngl k c) (.sngl k' c)
  | upK : NF c → Step k k' → Step (.snoc c (.up A k)) (.snoc c (.up A k'))
  | dnK : NF c → Step k k' → Step (.snoc c (.dn A k d)) (.snoc c (.dn A k' d))
  | convK : NF c → Step k k' → Step (.snoc c (.conv k)) (.snoc c (.conv k'))
  | foldUnfold : NF c → Step (.snoc (.snoc c .fold) .unfold) c
  | foldUnfoldFree : NF c → Step (.snoc (.snoc c .fold) .unfoldFree) c
  | muUnfold : NF c → c.path? = some p → d.okRoots blockHere = true →
      Step (.snoc (.snoc c (.mu d)) .unfold) ((Co.snoc c .unfold).append (d.psubst (PathSubst.one p)))
  | muUnfoldFree : NF c → c.path? = some p → d.okRoots blockHere = true →
      Step (.snoc (.snoc c (.mu d)) .unfoldFree) ((Co.snoc c .unfold).append (d.psubst (PathSubst.one p)))
  | baseUnfoldFree : Base b → Step (.snoc b .unfoldFree) (.snoc b .unfold)
  | pairAndL : NF c → Step (.snoc (.snoc c (.pair d1 d2)) .andL) (c.append d1)
  | pairAndR : NF c → Step (.snoc (.snoc c (.pair d1 d2)) .andR) (c.append d2)
  | bothAndL : Step (.snoc (.both c1 c2) .andL) c1
  | bothAndR : Step (.snoc (.both c1 c2) .andR) c2
  | inlCase : NF c → Step (.snoc (.snoc c .inl) (.case d1 d2)) (c.append d1)
  | inrCase : NF c → Step (.snoc (.snoc c .inr) (.case d1 d2)) (c.append d2)
  | pairDistL : NF c → Step (.snoc (.snoc c (.pair d1 d2)) .distL) (.distBoth (c.append d1) (c.append d2))
  | bothDistL : Step (.snoc (.both c1 c2) .distL) (.distBoth c1 c2)
  | distInl : NF c1 → Step (.distBoth (.snoc c1 .inl) c2) (.snoc (.both c1 c2) .inl)
  | distInr : NF c1 → Step (.distBoth (.snoc c1 .inr) c2) (.snoc (.both c1 c2) .inr)
  | fldPrj : NF c → Step (.snoc (.snoc c (.fld a d)) (.prj a)) ((Co.snoc c (.prj a)).append d)
  | fldIPrj : Step (.snoc (.fldI p a Q) (.prj a)) Q
  | snglDone : NF k → Step (.sngl k c) c
  | convDone : NF c → NF k → Step (.snoc c (.conv k)) c
  | upTyp : NF c → NF k →
      Step (.snoc c (.up A (.snoc k (.typ A d1 d2)))) ((Co.snoc c (.up A k)).append d2)
  | upBase : NF c → Base k → Step (.snoc c (.up A k)) (.snoc c (.outC A))
  | dnTyp : NF c → NF k →
      Step (.snoc c (.dn A (.snoc k (.typ A d1 d2)) d)) (.snoc c (.dn A k (d.append d1)))
  | dnBase : NF c → Base k → Step (.snoc c (.dn A k d)) (.snoc c (.inC A d))
  | inOut : NF c → Step (.snoc (.snoc c (.inC A d)) (.outC A)) (c.append d)
  | fix : NF c → SpineSafe body = true →
      Step (.snoc c (.fix body)) (c.append (body.subst0 (.one (.fix body))))

inductive Steps : Co s 0 → Co s 0 → Prop where
  | refl : Steps c c
  | step : Step c c' → Steps c' c'' → Steps c c''

theorem Base.not_step {c : Co s 0} (hb : Base c) : ∀ {c'}, Step c c' → False := by
  induction hb with
  | var => intro _ st; cases st
  | unfold hb ih =>
      intro _ st; cases st with
      | snocL st' => exact ih st'
      | foldUnfold | muUnfold => cases hb
  | andL hb ih =>
      intro _ st; cases st with
      | snocL st' => exact ih st'
      | pairAndL | bothAndL => cases hb
  | andR hb ih =>
      intro _ st; cases st with
      | snocL st' => exact ih st'
      | pairAndR | bothAndR => cases hb
  | prj hb ih =>
      intro _ st; cases st with
      | snocL st' => exact ih st'
      | fldPrj | fldIPrj => cases hb

theorem NF.not_step {c : Co s 0} (hn : NF c) : ∀ {c'}, Step c c' → False := by
  induction hn with
  | base hb => exact fun st => hb.not_step st
  | id | both | fldI => intro _ st; cases st
  | top _ ih | fold _ ih | pair _ ih | inl _ ih | inr _ ih | fld _ ih | selS _ ih
  | typ _ ih | all _ ih | mu _ ih | inC _ ih =>
      intro _ st; cases st with | snocL st' => exact ih st'

theorem Step.det {c c1 c2 : Co s 0} (h1 : Step c c1) (h2 : Step c c2) : c1 = c2 := by
  induction h1 generalizing c2 with
  | snocL st1 ih =>
      cases h2 with
      | snocL st2 => exact congrArg (fun x => Co.snoc x _) (ih st2)
      | upK hn _ | dnK hn _ | convK hn _ | convDone hn _ | upTyp hn _ | upBase hn _
      | dnTyp hn _ | dnBase hn _ | fix hn _ => exact (hn.not_step st1).elim
      | foldUnfold hn | foldUnfoldFree hn => exact ((NF.fold hn).not_step st1).elim
      | muUnfold hn _ _ | muUnfoldFree hn _ _ => exact ((NF.mu hn).not_step st1).elim
      | baseUnfoldFree hb => exact (hb.not_step st1).elim
      | pairAndL hn | pairAndR hn | pairDistL hn => exact ((NF.pair hn).not_step st1).elim
      | bothAndL | bothAndR | bothDistL => exact (NF.both.not_step st1).elim
      | inlCase hn => exact ((NF.inl hn).not_step st1).elim
      | inrCase hn => exact ((NF.inr hn).not_step st1).elim
      | fldPrj hn => exact ((NF.fld hn).not_step st1).elim
      | fldIPrj => exact (NF.fldI.not_step st1).elim
      | inOut hn => exact ((NF.inC hn).not_step st1).elim
  | distStep st1 ih =>
      cases h2 with
      | distStep st2 => exact congrArg (fun x => Co.distBoth x _) (ih st2)
      | distInl hn => exact ((NF.inl hn).not_step st1).elim
      | distInr hn => exact ((NF.inr hn).not_step st1).elim
  | snglK st1 ih =>
      cases h2 with
      | snglK st2 => exact congrArg (fun x => Co.sngl x _) (ih st2)
      | snglDone hn => exact (hn.not_step st1).elim
  | upK hn st1 ih =>
      cases h2 with
      | snocL st2 => exact (hn.not_step st2).elim
      | upK _ st2 => exact congrArg (fun k => Co.snoc _ (.up _ k)) (ih st2)
      | upTyp _ hnk => exact ((NF.typ hnk).not_step st1).elim
      | upBase _ hbk => exact (hbk.not_step st1).elim
  | dnK hn st1 ih =>
      cases h2 with
      | snocL st2 => exact (hn.not_step st2).elim
      | dnK _ st2 => exact congrArg (fun k => Co.snoc _ (.dn _ k _)) (ih st2)
      | dnTyp _ hnk => exact ((NF.typ hnk).not_step st1).elim
      | dnBase _ hbk => exact (hbk.not_step st1).elim
  | convK hn st1 ih =>
      cases h2 with
      | snocL st2 => exact (hn.not_step st2).elim
      | convK _ st2 => exact congrArg (fun k => Co.snoc _ (.conv k)) (ih st2)
      | convDone _ hnk => exact (hnk.not_step st1).elim
  | foldUnfold hn =>
      cases h2 with
      | snocL st2 => exact ((NF.fold hn).not_step st2).elim
      | foldUnfold => rfl
  | foldUnfoldFree hn =>
      cases h2 with
      | snocL st2 => exact ((NF.fold hn).not_step st2).elim
      | foldUnfoldFree => rfl
      | baseUnfoldFree hb => cases hb
  | muUnfold hn hp _ =>
      cases h2 with
      | snocL st2 => exact ((NF.mu hn).not_step st2).elim
      | muUnfold _ hp2 _ => rw [hp] at hp2; cases hp2; rfl
  | muUnfoldFree hn hp _ =>
      cases h2 with
      | snocL st2 => exact ((NF.mu hn).not_step st2).elim
      | muUnfoldFree _ hp2 _ => rw [hp] at hp2; cases hp2; rfl
      | baseUnfoldFree hb => cases hb
  | baseUnfoldFree hb =>
      cases h2 with
      | snocL st2 => exact (hb.not_step st2).elim
      | foldUnfoldFree | muUnfoldFree => cases hb
      | baseUnfoldFree => rfl
  | pairAndL hn =>
      cases h2 with | snocL st2 => exact ((NF.pair hn).not_step st2).elim | pairAndL => rfl
  | pairAndR hn =>
      cases h2 with | snocL st2 => exact ((NF.pair hn).not_step st2).elim | pairAndR => rfl
  | bothAndL =>
      cases h2 with | snocL st2 => exact (NF.both.not_step st2).elim | bothAndL => rfl
  | bothAndR =>
      cases h2 with | snocL st2 => exact (NF.both.not_step st2).elim | bothAndR => rfl
  | inlCase hn =>
      cases h2 with | snocL st2 => exact ((NF.inl hn).not_step st2).elim | inlCase => rfl
  | inrCase hn =>
      cases h2 with | snocL st2 => exact ((NF.inr hn).not_step st2).elim | inrCase => rfl
  | pairDistL hn =>
      cases h2 with | snocL st2 => exact ((NF.pair hn).not_step st2).elim | pairDistL => rfl
  | bothDistL =>
      cases h2 with | snocL st2 => exact (NF.both.not_step st2).elim | bothDistL => rfl
  | distInl hn =>
      cases h2 with | distStep st2 => exact ((NF.inl hn).not_step st2).elim | distInl => rfl
  | distInr hn =>
      cases h2 with | distStep st2 => exact ((NF.inr hn).not_step st2).elim | distInr => rfl
  | fldPrj hn =>
      cases h2 with | snocL st2 => exact ((NF.fld hn).not_step st2).elim | fldPrj => rfl
  | fldIPrj =>
      cases h2 with | snocL st2 => exact (NF.fldI.not_step st2).elim | fldIPrj => rfl
  | snglDone hn =>
      cases h2 with | snglK st2 => exact (hn.not_step st2).elim | snglDone => rfl
  | convDone hn hnk =>
      cases h2 with
      | snocL st2 => exact (hn.not_step st2).elim
      | convK _ st2 => exact (hnk.not_step st2).elim
      | convDone => rfl
  | upTyp hn hnk =>
      cases h2 with
      | snocL st2 => exact (hn.not_step st2).elim
      | upK _ st2 => exact ((NF.typ hnk).not_step st2).elim
      | upTyp => rfl
      | upBase _ hbk => cases hbk
  | upBase hn hbk =>
      cases h2 with
      | snocL st2 => exact (hn.not_step st2).elim
      | upK _ st2 => exact (hbk.not_step st2).elim
      | upTyp => cases hbk
      | upBase => rfl
  | dnTyp hn hnk =>
      cases h2 with
      | snocL st2 => exact (hn.not_step st2).elim
      | dnK _ st2 => exact ((NF.typ hnk).not_step st2).elim
      | dnTyp => rfl
      | dnBase _ hbk => cases hbk
  | dnBase hn hbk =>
      cases h2 with
      | snocL st2 => exact (hn.not_step st2).elim
      | dnK _ st2 => exact (hbk.not_step st2).elim
      | dnTyp => cases hbk
      | dnBase => rfl
  | inOut hn =>
      cases h2 with | snocL st2 => exact ((NF.inC hn).not_step st2).elim | inOut => rfl
  | fix hn _ =>
      cases h2 with | snocL st2 => exact (hn.not_step st2).elim | fix => rfl

end CoPDotSimp

import CoPDotAnn.Evidence

/-!
# Occurrence of a variable as evidence, and path instantiation

Extended copy of probe 8's `CoPDotMu/Occurs.lean`, moved before the typing rules because the rule
for `mu` mentions `NoSelf`.  The definitions and laws are those of probe 8 with one more case
each, for the coercion `mu`, whose body is under a self binder: the distinguished variable `z`
becomes `there z` in the body, exactly as in the codomain of `all`.  The size lemmas of probe 8
are in `CoPDotEval/Eval.lean`, after the sizes are defined.

A variable occurs **as evidence** when a subterm is `PEv.var y`.  The explicit path of `fldI`,
the annotation of `fold` and the hole type of `rp`, `rq` are not evidence.  `P.Avoids z`,
`c.Avoids z`: `z` does not occur as evidence.  `NoSelf c := c.Avoids here`.

* `avoids_rename`, `avoids_fresh`, `avoids_esubst`; `noSelf_rename_lift`, `noSelf_esubst_lift`.
* `esubst_congr`: substitutions that agree off `z` and induce the same path substitution act
  alike on evidence that avoids `z`.
* `c.inst l`, `P.inst l`: path instantiation, defined with no premise through the representative
  `ofPath l`; `inst_eq`: independent of the representative; `Co.inst_esubst`: it commutes with a
  substitution of the other variables.
* `Co.decAvoids`, `PEv.decAvoids`: the predicate is decidable.  The certified evaluator strategy
  of probe 7 uses this to produce the premise of the step for `mu`.

Nothing in this file mentions typing or liveness.
-/

namespace CoPDotAnn

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)

/-! ## Occurrence as evidence -/

mutual
/-- `P.Avoids z`: the variable `z` does not occur as evidence in `P`. -/
def PEv.Avoids : PEv s → BVar s .var → Prop
  | .var y, z => y ≠ z
  | .sel P _, z => P.Avoids z
  | .fldI _ _ Q, z => Q.Avoids z
  | .sngl P Q, z => P.Avoids z ∧ Q.Avoids z
  | .selS P _ Q, z => P.Avoids z ∧ Q.Avoids z
  | .fold _ P, z => P.Avoids z
  | .unfold P, z => P.Avoids z
  | .both P Q, z => P.Avoids z ∧ Q.Avoids z
  | .cast P c, z => P.Avoids z ∧ c.Avoids z
  -- GDOT-4: a sealed claim holds a path and two types, no evidence
  | .sld _ _ _ _, _ => True
/-- `c.Avoids z`: the variable `z` does not occur as evidence in `c`.  In the codomain of `all`
the variable is `there z`. -/
def Co.Avoids : Co s → BVar s .var → Prop
  | .id, _ => True
  | .top, _ => True
  | .bot, _ => True
  | .seq c d, z => c.Avoids z ∧ d.Avoids z
  | .p1, _ => True
  | .p2, _ => True
  | .pair c d, z => c.Avoids z ∧ d.Avoids z
  | .fld _ c, z => c.Avoids z
  | .typ _ c d, z => c.Avoids z ∧ d.Avoids z
  | .all c d, z => c.Avoids z ∧ d.Avoids (.there z)
  | .dn R _, z => R.Avoids z
  | .up R _, z => R.Avoids z
  | .rp P Q _, z => P.Avoids z ∧ Q.Avoids z
  | .rq P Q _, z => P.Avoids z ∧ Q.Avoids z
  | .mu c, z => c.Avoids (.there z)
  -- GDOT-4: a suspended injection holds a path and a type, no evidence.  Whether it reads a
  -- seal is decided by `Backed` (`CoPDotEval/Seals.lean`), not by this predicate
  | .dnS _ _ _, _ => True
end

/-- The body of a coercion between recursive types does not read the self. -/
abbrev NoSelf {s : Sig} (c : Co (s,x)) : Prop := c.Avoids .here

/-- The explicit path of `fldI` is not evidence: it may be the variable itself. -/
theorem avoids_fldI_path {s : Sig} {z : BVar s .var} {a : Label} {Q : PEv s} (h : Q.Avoids z) :
    (PEv.fldI (.var z) a Q).Avoids z := h

/-- The annotation of `fold` is not evidence, whatever it mentions. -/
theorem avoids_fold_annotation {s : Sig} {z : BVar s .var} {T : Ty (s,x)} {P : PEv s}
    (h : P.Avoids z) : (PEv.fold T P).Avoids z := h

/-- The hole type of `rp` is not evidence. -/
theorem avoids_rp_hole {s : Sig} {z : BVar s .var} {H : Ty (s,x)} {P Q : PEv s}
    (hP : P.Avoids z) (hQ : Q.Avoids z) : (Co.rp P Q H).Avoids z := ⟨hP, hQ⟩

/-- In an `all` codomain the variable is tracked through the binder: the bound variable `here`
may be read, the shifted self may not. -/
theorem avoids_all_codomain {s : Sig} {z : BVar s .var} {c : Co s} {d : Co (s,x)} :
    (Co.all c d).Avoids z ↔ c.Avoids z ∧ d.Avoids (.there z) := Iff.rfl

/-- In the body of `mu` the variable is tracked through the self binder, as through `all`.  The
body's own self, `here`, is a different variable. -/
theorem avoids_mu_body {s : Sig} {z : BVar s .var} {c : Co (s,x)} :
    (Co.mu c).Avoids z ↔ c.Avoids (.there z) := Iff.rfl

/-! ## Renaming -/

theorem lift_ne {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {z : BVar s₁ .var} {z' : BVar s₂ .var}
    (h : ∀ y, y ≠ z → ρ.var y ≠ z') :
    ∀ y : BVar (s₁,x) .var, y ≠ .there z → ρ.lift.var y ≠ .there z' := by
  intro y hy
  cases y with
  | here => exact fun e => nomatch e
  | there y =>
      intro e
      have e' : ρ.var y = z' := by injection e
      exact h y (fun e₀ => hy (by rw [e₀])) e'

theorem lift_fresh {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {z' : BVar s₂ .var}
    (h : ∀ y, ρ.var y ≠ z') : ∀ y : BVar (s₁,x) .var, ρ.lift.var y ≠ .there z' := by
  intro y
  cases y with
  | here => exact fun e => nomatch e
  | there y =>
      intro e
      have e' : ρ.var y = z' := by injection e
      exact h y e'

mutual
/-- Renaming: if `ρ` sends no other variable to `z'`, evidence that avoids `z` is renamed to
evidence that avoids `z'`. -/
theorem PEv.avoids_rename : ∀ {s₁ s₂ : Sig} (P : PEv s₁) (ρ : Rename s₁ s₂)
    (z : BVar s₁ .var) (z' : BVar s₂ .var), (∀ y, y ≠ z → ρ.var y ≠ z') → P.Avoids z →
    (P.rename ρ).Avoids z'
  | _, _, .var y, _, _, _, hρ, h => hρ y h
  | _, _, .sel P _, ρ, z, z', hρ, h => PEv.avoids_rename P ρ z z' hρ h
  | _, _, .fldI _ _ Q, ρ, z, z', hρ, h => PEv.avoids_rename Q ρ z z' hρ h
  | _, _, .sngl P Q, ρ, z, z', hρ, h =>
      ⟨PEv.avoids_rename P ρ z z' hρ h.1, PEv.avoids_rename Q ρ z z' hρ h.2⟩
  | _, _, .selS P _ Q, ρ, z, z', hρ, h =>
      ⟨PEv.avoids_rename P ρ z z' hρ h.1, PEv.avoids_rename Q ρ z z' hρ h.2⟩
  | _, _, .fold _ P, ρ, z, z', hρ, h => PEv.avoids_rename P ρ z z' hρ h
  | _, _, .unfold P, ρ, z, z', hρ, h => PEv.avoids_rename P ρ z z' hρ h
  | _, _, .both P Q, ρ, z, z', hρ, h =>
      ⟨PEv.avoids_rename P ρ z z' hρ h.1, PEv.avoids_rename Q ρ z z' hρ h.2⟩
  | _, _, .cast P c, ρ, z, z', hρ, h =>
      ⟨PEv.avoids_rename P ρ z z' hρ h.1, Co.avoids_rename c ρ z z' hρ h.2⟩
  | _, _, .sld _ _ _ _, _, _, _, _, _ => trivial
theorem Co.avoids_rename : ∀ {s₁ s₂ : Sig} (c : Co s₁) (ρ : Rename s₁ s₂)
    (z : BVar s₁ .var) (z' : BVar s₂ .var), (∀ y, y ≠ z → ρ.var y ≠ z') → c.Avoids z →
    (c.rename ρ).Avoids z'
  | _, _, .id, _, _, _, _, _ => trivial
  | _, _, .top, _, _, _, _, _ => trivial
  | _, _, .bot, _, _, _, _, _ => trivial
  | _, _, .seq c d, ρ, z, z', hρ, h =>
      ⟨Co.avoids_rename c ρ z z' hρ h.1, Co.avoids_rename d ρ z z' hρ h.2⟩
  | _, _, .p1, _, _, _, _, _ => trivial
  | _, _, .p2, _, _, _, _, _ => trivial
  | _, _, .pair c d, ρ, z, z', hρ, h =>
      ⟨Co.avoids_rename c ρ z z' hρ h.1, Co.avoids_rename d ρ z z' hρ h.2⟩
  | _, _, .fld _ c, ρ, z, z', hρ, h => Co.avoids_rename c ρ z z' hρ h
  | _, _, .typ _ c d, ρ, z, z', hρ, h =>
      ⟨Co.avoids_rename c ρ z z' hρ h.1, Co.avoids_rename d ρ z z' hρ h.2⟩
  | _, _, .all c d, ρ, z, z', hρ, h =>
      ⟨Co.avoids_rename c ρ z z' hρ h.1,
        Co.avoids_rename d ρ.lift (.there z) (.there z') (lift_ne hρ) h.2⟩
  | _, _, .dn R _, ρ, z, z', hρ, h => PEv.avoids_rename R ρ z z' hρ h
  | _, _, .up R _, ρ, z, z', hρ, h => PEv.avoids_rename R ρ z z' hρ h
  | _, _, .rp P Q _, ρ, z, z', hρ, h =>
      ⟨PEv.avoids_rename P ρ z z' hρ h.1, PEv.avoids_rename Q ρ z z' hρ h.2⟩
  | _, _, .rq P Q _, ρ, z, z', hρ, h =>
      ⟨PEv.avoids_rename P ρ z z' hρ h.1, PEv.avoids_rename Q ρ z z' hρ h.2⟩
  | _, _, .mu c, ρ, z, z', hρ, h =>
      Co.avoids_rename c ρ.lift (.there z) (.there z') (lift_ne hρ) h
  | _, _, .dnS _ _ _, _, _, _, _, _ => trivial
end

mutual
/-- A variable outside the range of a renaming does not occur in the renamed evidence. -/
theorem PEv.avoids_fresh : ∀ {s₁ s₂ : Sig} (P : PEv s₁) (ρ : Rename s₁ s₂)
    (z' : BVar s₂ .var), (∀ y, ρ.var y ≠ z') → (P.rename ρ).Avoids z'
  | _, _, .var y, _, _, hρ => hρ y
  | _, _, .sel P _, ρ, z', hρ => PEv.avoids_fresh P ρ z' hρ
  | _, _, .fldI _ _ Q, ρ, z', hρ => PEv.avoids_fresh Q ρ z' hρ
  | _, _, .sngl P Q, ρ, z', hρ => ⟨PEv.avoids_fresh P ρ z' hρ, PEv.avoids_fresh Q ρ z' hρ⟩
  | _, _, .selS P _ Q, ρ, z', hρ => ⟨PEv.avoids_fresh P ρ z' hρ, PEv.avoids_fresh Q ρ z' hρ⟩
  | _, _, .fold _ P, ρ, z', hρ => PEv.avoids_fresh P ρ z' hρ
  | _, _, .unfold P, ρ, z', hρ => PEv.avoids_fresh P ρ z' hρ
  | _, _, .both P Q, ρ, z', hρ => ⟨PEv.avoids_fresh P ρ z' hρ, PEv.avoids_fresh Q ρ z' hρ⟩
  | _, _, .cast P c, ρ, z', hρ => ⟨PEv.avoids_fresh P ρ z' hρ, Co.avoids_fresh c ρ z' hρ⟩
  | _, _, .sld _ _ _ _, _, _, _ => trivial
theorem Co.avoids_fresh : ∀ {s₁ s₂ : Sig} (c : Co s₁) (ρ : Rename s₁ s₂)
    (z' : BVar s₂ .var), (∀ y, ρ.var y ≠ z') → (c.rename ρ).Avoids z'
  | _, _, .id, _, _, _ => trivial
  | _, _, .top, _, _, _ => trivial
  | _, _, .bot, _, _, _ => trivial
  | _, _, .seq c d, ρ, z', hρ => ⟨Co.avoids_fresh c ρ z' hρ, Co.avoids_fresh d ρ z' hρ⟩
  | _, _, .p1, _, _, _ => trivial
  | _, _, .p2, _, _, _ => trivial
  | _, _, .pair c d, ρ, z', hρ => ⟨Co.avoids_fresh c ρ z' hρ, Co.avoids_fresh d ρ z' hρ⟩
  | _, _, .fld _ c, ρ, z', hρ => Co.avoids_fresh c ρ z' hρ
  | _, _, .typ _ c d, ρ, z', hρ => ⟨Co.avoids_fresh c ρ z' hρ, Co.avoids_fresh d ρ z' hρ⟩
  | _, _, .all c d, ρ, z', hρ =>
      ⟨Co.avoids_fresh c ρ z' hρ, Co.avoids_fresh d ρ.lift (.there z') (lift_fresh hρ)⟩
  | _, _, .dn R _, ρ, z', hρ => PEv.avoids_fresh R ρ z' hρ
  | _, _, .up R _, ρ, z', hρ => PEv.avoids_fresh R ρ z' hρ
  | _, _, .rp P Q _, ρ, z', hρ => ⟨PEv.avoids_fresh P ρ z' hρ, PEv.avoids_fresh Q ρ z' hρ⟩
  | _, _, .rq P Q _, ρ, z', hρ => ⟨PEv.avoids_fresh P ρ z' hρ, PEv.avoids_fresh Q ρ z' hρ⟩
  | _, _, .mu c, ρ, z', hρ => Co.avoids_fresh c ρ.lift (.there z') (lift_fresh hρ)
  | _, _, .dnS _ _ _, _, _, _ => trivial
end

/-- Weakened evidence does not read the new variable. -/
theorem PEv.weaken_avoids {s : Sig} (P : PEv s) : P.weaken.Avoids .here :=
  PEv.avoids_fresh P Rename.succ .here (fun _ e => nomatch e)

theorem Co.weaken_avoids {s : Sig} (c : Co s) : c.weaken.Avoids .here :=
  Co.avoids_fresh c Rename.succ .here (fun _ e => nomatch e)

/-- `NoSelf` is preserved by a lifted renaming. -/
theorem noSelf_rename_lift {s₁ s₂ : Sig} {c : Co (s₁,x)} (ρ : Rename s₁ s₂) (h : NoSelf c) :
    NoSelf (c.rename ρ.lift) :=
  Co.avoids_rename c ρ.lift .here .here
    (fun y hy => by
      cases y with
      | here => exact absurd rfl hy
      | there y => exact fun e => nomatch e)
    h

/-! ## Substitution -/

theorem lift_avoids {s₁ s₂ : Sig} {θ : ESub s₁ s₂} {z : BVar s₁ .var} {z' : BVar s₂ .var}
    (h : ∀ y, y ≠ z → (θ.var y).Avoids z') :
    ∀ y : BVar (s₁,x) .var, y ≠ .there z → (θ.lift.var y).Avoids (.there z') := by
  intro y hy
  cases y with
  | here => exact fun e => nomatch e
  | there y =>
      exact PEv.avoids_rename (θ.var y) Rename.succ z' (.there z')
        (fun y' hy' e => hy' (by injection e))
        (h y (fun e₀ => hy (by rw [e₀])))

mutual
/-- Substitution: if the image of every other variable avoids `z'`, evidence that avoids `z` is
sent to evidence that avoids `z'`. -/
theorem PEv.avoids_esubst : ∀ {s₁ s₂ : Sig} (P : PEv s₁) (θ : ESub s₁ s₂)
    (z : BVar s₁ .var) (z' : BVar s₂ .var), (∀ y, y ≠ z → (θ.var y).Avoids z') → P.Avoids z →
    (P.esubst θ).Avoids z'
  | _, _, .var y, _, _, _, hθ, h => hθ y h
  | _, _, .sel P _, θ, z, z', hθ, h => PEv.avoids_esubst P θ z z' hθ h
  | _, _, .fldI _ _ Q, θ, z, z', hθ, h => PEv.avoids_esubst Q θ z z' hθ h
  | _, _, .sngl P Q, θ, z, z', hθ, h =>
      ⟨PEv.avoids_esubst P θ z z' hθ h.1, PEv.avoids_esubst Q θ z z' hθ h.2⟩
  | _, _, .selS P _ Q, θ, z, z', hθ, h =>
      ⟨PEv.avoids_esubst P θ z z' hθ h.1, PEv.avoids_esubst Q θ z z' hθ h.2⟩
  | _, _, .fold _ P, θ, z, z', hθ, h => PEv.avoids_esubst P θ z z' hθ h
  | _, _, .unfold P, θ, z, z', hθ, h => PEv.avoids_esubst P θ z z' hθ h
  | _, _, .both P Q, θ, z, z', hθ, h =>
      ⟨PEv.avoids_esubst P θ z z' hθ h.1, PEv.avoids_esubst Q θ z z' hθ h.2⟩
  | _, _, .cast P c, θ, z, z', hθ, h =>
      ⟨PEv.avoids_esubst P θ z z' hθ h.1, Co.avoids_esubst c θ z z' hθ h.2⟩
  | _, _, .sld _ _ _ _, _, _, _, _, _ => trivial
theorem Co.avoids_esubst : ∀ {s₁ s₂ : Sig} (c : Co s₁) (θ : ESub s₁ s₂)
    (z : BVar s₁ .var) (z' : BVar s₂ .var), (∀ y, y ≠ z → (θ.var y).Avoids z') → c.Avoids z →
    (c.esubst θ).Avoids z'
  | _, _, .id, _, _, _, _, _ => trivial
  | _, _, .top, _, _, _, _, _ => trivial
  | _, _, .bot, _, _, _, _, _ => trivial
  | _, _, .seq c d, θ, z, z', hθ, h =>
      ⟨Co.avoids_esubst c θ z z' hθ h.1, Co.avoids_esubst d θ z z' hθ h.2⟩
  | _, _, .p1, _, _, _, _, _ => trivial
  | _, _, .p2, _, _, _, _, _ => trivial
  | _, _, .pair c d, θ, z, z', hθ, h =>
      ⟨Co.avoids_esubst c θ z z' hθ h.1, Co.avoids_esubst d θ z z' hθ h.2⟩
  | _, _, .fld _ c, θ, z, z', hθ, h => Co.avoids_esubst c θ z z' hθ h
  | _, _, .typ _ c d, θ, z, z', hθ, h =>
      ⟨Co.avoids_esubst c θ z z' hθ h.1, Co.avoids_esubst d θ z z' hθ h.2⟩
  | _, _, .all c d, θ, z, z', hθ, h =>
      ⟨Co.avoids_esubst c θ z z' hθ h.1,
        Co.avoids_esubst d θ.lift (.there z) (.there z') (lift_avoids hθ) h.2⟩
  | _, _, .dn R _, θ, z, z', hθ, h => PEv.avoids_esubst R θ z z' hθ h
  | _, _, .up R _, θ, z, z', hθ, h => PEv.avoids_esubst R θ z z' hθ h
  | _, _, .rp P Q _, θ, z, z', hθ, h =>
      ⟨PEv.avoids_esubst P θ z z' hθ h.1, PEv.avoids_esubst Q θ z z' hθ h.2⟩
  | _, _, .rq P Q _, θ, z, z', hθ, h =>
      ⟨PEv.avoids_esubst P θ z z' hθ h.1, PEv.avoids_esubst Q θ z z' hθ h.2⟩
  | _, _, .mu c, θ, z, z', hθ, h =>
      Co.avoids_esubst c θ.lift (.there z) (.there z') (lift_avoids hθ) h
  | _, _, .dnS _ _ _, _, _, _, _, _ => trivial
end

/-- `NoSelf` is preserved by a lifted substitution. -/
theorem noSelf_esubst_lift {s₁ s₂ : Sig} {c : Co (s₁,x)} (θ : ESub s₁ s₂) (h : NoSelf c) :
    NoSelf (c.esubst θ.lift) :=
  Co.avoids_esubst c θ.lift .here .here
    (fun y hy => by
      cases y with
      | here => exact absurd rfl hy
      | there y => exact PEv.weaken_avoids (θ.var y))
    h

/-! ## Independence of the evidence at an avoided variable -/

theorem lift_agree {s₁ s₂ : Sig} {θ θ' : ESub s₁ s₂} {z : BVar s₁ .var}
    (h : ∀ y, y ≠ z → θ.var y = θ'.var y) :
    ∀ y : BVar (s₁,x) .var, y ≠ .there z → θ.lift.var y = θ'.lift.var y := by
  intro y hy
  cases y with
  | here => rfl
  | there y =>
      show (θ.var y).weaken = (θ'.var y).weaken
      rw [h y (fun e₀ => hy (by rw [e₀]))]

mutual
/-- Two substitutions that agree on every variable but `z` and induce the same path substitution
act alike on evidence that avoids `z`. -/
theorem PEv.esubst_congr : ∀ {s₁ s₂ : Sig} (P : PEv s₁) (θ θ' : ESub s₁ s₂)
    (z : BVar s₁ .var), (∀ y, y ≠ z → θ.var y = θ'.var y) → θ.paths = θ'.paths → P.Avoids z →
    P.esubst θ = P.esubst θ'
  | _, _, .var y, _, _, _, hv, _, h => hv y h
  | _, _, .sel P _, θ, θ', z, hv, hp, h => by
      simp only [PEv.esubst, PEv.esubst_congr P θ θ' z hv hp h]
  | _, _, .fldI _ _ Q, θ, θ', z, hv, hp, h => by
      simp only [PEv.esubst, hp, PEv.esubst_congr Q θ θ' z hv hp h]
  | _, _, .sngl P Q, θ, θ', z, hv, hp, h => by
      simp only [PEv.esubst, PEv.esubst_congr P θ θ' z hv hp h.1,
        PEv.esubst_congr Q θ θ' z hv hp h.2]
  | _, _, .selS P _ Q, θ, θ', z, hv, hp, h => by
      simp only [PEv.esubst, PEv.esubst_congr P θ θ' z hv hp h.1,
        PEv.esubst_congr Q θ θ' z hv hp h.2]
  | _, _, .fold _ P, θ, θ', z, hv, hp, h => by
      simp only [PEv.esubst, hp, PEv.esubst_congr P θ θ' z hv hp h]
  | _, _, .unfold P, θ, θ', z, hv, hp, h => by
      simp only [PEv.esubst, PEv.esubst_congr P θ θ' z hv hp h]
  | _, _, .both P Q, θ, θ', z, hv, hp, h => by
      simp only [PEv.esubst, PEv.esubst_congr P θ θ' z hv hp h.1,
        PEv.esubst_congr Q θ θ' z hv hp h.2]
  | _, _, .cast P c, θ, θ', z, hv, hp, h => by
      simp only [PEv.esubst, PEv.esubst_congr P θ θ' z hv hp h.1,
        Co.esubst_congr c θ θ' z hv hp h.2]
  | _, _, .sld _ _ _ _, θ, θ', _, _, hp, _ => by simp only [PEv.esubst, hp]
theorem Co.esubst_congr : ∀ {s₁ s₂ : Sig} (c : Co s₁) (θ θ' : ESub s₁ s₂)
    (z : BVar s₁ .var), (∀ y, y ≠ z → θ.var y = θ'.var y) → θ.paths = θ'.paths → c.Avoids z →
    c.esubst θ = c.esubst θ'
  | _, _, .id, _, _, _, _, _, _ => rfl
  | _, _, .top, _, _, _, _, _, _ => rfl
  | _, _, .bot, _, _, _, _, _, _ => rfl
  | _, _, .seq c d, θ, θ', z, hv, hp, h => by
      simp only [Co.esubst, Co.esubst_congr c θ θ' z hv hp h.1,
        Co.esubst_congr d θ θ' z hv hp h.2]
  | _, _, .p1, _, _, _, _, _, _ => rfl
  | _, _, .p2, _, _, _, _, _, _ => rfl
  | _, _, .pair c d, θ, θ', z, hv, hp, h => by
      simp only [Co.esubst, Co.esubst_congr c θ θ' z hv hp h.1,
        Co.esubst_congr d θ θ' z hv hp h.2]
  | _, _, .fld _ c, θ, θ', z, hv, hp, h => by
      simp only [Co.esubst, Co.esubst_congr c θ θ' z hv hp h]
  | _, _, .typ _ c d, θ, θ', z, hv, hp, h => by
      simp only [Co.esubst, Co.esubst_congr c θ θ' z hv hp h.1,
        Co.esubst_congr d θ θ' z hv hp h.2]
  | _, _, .all c d, θ, θ', z, hv, hp, h => by
      have hp' : θ.lift.paths = θ'.lift.paths := by rw [ESub.lift_paths, ESub.lift_paths, hp]
      simp only [Co.esubst, Co.esubst_congr c θ θ' z hv hp h.1,
        Co.esubst_congr d θ.lift θ'.lift (.there z) (lift_agree hv) hp' h.2]
  | _, _, .dn R _, θ, θ', z, hv, hp, h => by
      simp only [Co.esubst, PEv.esubst_congr R θ θ' z hv hp h]
  | _, _, .up R _, θ, θ', z, hv, hp, h => by
      simp only [Co.esubst, PEv.esubst_congr R θ θ' z hv hp h]
  | _, _, .rp P Q _, θ, θ', z, hv, hp, h => by
      simp only [Co.esubst, hp, PEv.esubst_congr P θ θ' z hv hp h.1,
        PEv.esubst_congr Q θ θ' z hv hp h.2]
  | _, _, .rq P Q _, θ, θ', z, hv, hp, h => by
      simp only [Co.esubst, hp, PEv.esubst_congr P θ θ' z hv hp h.1,
        PEv.esubst_congr Q θ θ' z hv hp h.2]
  | _, _, .mu c, θ, θ', z, hv, hp, h => by
      have hp' : θ.lift.paths = θ'.lift.paths := by rw [ESub.lift_paths, ESub.lift_paths, hp]
      simp only [Co.esubst, Co.esubst_congr c θ.lift θ'.lift (.there z) (lift_agree hv) hp' h]
  | _, _, .dnS _ _ _, θ, θ', _, _, hp, _ => by simp only [Co.esubst, hp]
end

/-! ## Path instantiation -/

/-- A representative of a path as evidence: the chain of selections on its root variable.  It is
not typed, and nothing below asks that it be. -/
def ofPath {s : Sig} : Path s → PEv s
  | .var y => .var y
  | .sel p a => .sel (ofPath p) a

theorem ofPath_path : ∀ {s : Sig} (p : Path s), (ofPath p).path = p
  | _, .var _ => rfl
  | _, .sel p a => by simp only [ofPath, PEv.path, ofPath_path p]

/-- **Path instantiation** of a coercion: the innermost variable is replaced by the path `l`. -/
def Co.inst {s : Sig} (c : Co (s,x)) (l : Path s) : Co s :=
  c.esubst (ESub.one (ofPath l))

/-- Path instantiation of path evidence. -/
def PEv.inst {s : Sig} (P : PEv (s,x)) (l : Path s) : PEv s :=
  P.esubst (ESub.one (ofPath l))

/-- The path substitution of an instantiation is the substitution of the path. -/
theorem one_ofPath_paths {s : Sig} (l : Path s) :
    (ESub.one (ofPath l)).paths = PathSubst.one l := by
  rw [ESub.one_paths, ofPath_path]

/-- **Independence of the representative**, for coercions: under `NoSelf`, substituting any
evidence whose path is `l` gives the instantiation at `l`. -/
theorem Co.inst_eq {s : Sig} {c : Co (s,x)} (hc : NoSelf c) {Q : PEv s}
    {l : Path s} (hQ : Q.path = l) : c.esubst (ESub.one Q) = c.inst l :=
  Co.esubst_congr c (ESub.one Q) (ESub.one (ofPath l)) .here
    (fun y hy => by
      cases y with
      | here => exact absurd rfl hy
      | there y => rfl)
    (by rw [ESub.one_paths, one_ofPath_paths, hQ])
    hc

/-- Independence of the representative, for path evidence. -/
theorem PEv.inst_eq {s : Sig} {P : PEv (s,x)} (hP : P.Avoids .here) {Q : PEv s}
    {l : Path s} (hQ : Q.path = l) : P.esubst (ESub.one Q) = P.inst l :=
  PEv.esubst_congr P (ESub.one Q) (ESub.one (ofPath l)) .here
    (fun y hy => by
      cases y with
      | here => exact absurd rfl hy
      | there y => rfl)
    (by rw [ESub.one_paths, one_ofPath_paths, hQ])
    hP

/-- The path of instantiated evidence is the instantiated path. -/
theorem PEv.inst_path {s : Sig} (P : PEv (s,x)) (l : Path s) :
    (P.inst l).path = P.path.subst (PathSubst.one l) := by
  rw [PEv.inst, PEv.path_esubst, one_ofPath_paths]

/-- **Instantiation commutes with a substitution of the other variables**: instantiating at `l`
and then substituting is substituting under the binder and then instantiating at the substituted
path.  The two sides substitute different evidence for the self; they agree because the body does
not read it. -/
theorem Co.inst_esubst {s₁ s₂ : Sig} {c : Co (s₁,x)} (hc : NoSelf c) (l : Path s₁)
    (θ : ESub s₁ s₂) : (c.inst l).esubst θ = (c.esubst θ.lift).inst (l.subst θ.paths) := by
  show (c.esubst (ESub.one (ofPath l))).esubst θ
    = (c.esubst θ.lift).esubst (ESub.one (ofPath (l.subst θ.paths)))
  rw [Co.esubst_esubst, Co.esubst_esubst]
  refine Co.esubst_congr c _ _ .here ?_ ?_ hc
  · intro y hy
    cases y with
    | here => exact absurd rfl hy
    | there y => exact (PEv.weaken_inst (θ.var y) _).symm
  · apply PathSubst.funext'
    intro y
    cases y with
    | here =>
        show ((ofPath l).esubst θ).path = (ofPath (l.subst θ.paths)).path
        rw [PEv.path_esubst, ofPath_path, ofPath_path]
    | there y =>
        show (θ.var y).path = ((θ.var y).weaken.esubst (ESub.one _)).path
        rw [PEv.weaken_inst]


/-! ## Decidability -/

mutual
/-- `P.Avoids z` is decidable. -/
def PEv.decAvoids : (P : PEv s) → (z : BVar s .var) → Decidable (P.Avoids z)
  | .var y, z => if h : y = z then .isFalse (fun hn => hn h) else .isTrue h
  | .sel P _, z => PEv.decAvoids P z
  | .fldI _ _ Q, z => PEv.decAvoids Q z
  | .sngl P Q, z => @instDecidableAnd _ _ (PEv.decAvoids P z) (PEv.decAvoids Q z)
  | .selS P _ Q, z => @instDecidableAnd _ _ (PEv.decAvoids P z) (PEv.decAvoids Q z)
  | .fold _ P, z => PEv.decAvoids P z
  | .unfold P, z => PEv.decAvoids P z
  | .both P Q, z => @instDecidableAnd _ _ (PEv.decAvoids P z) (PEv.decAvoids Q z)
  | .cast P c, z => @instDecidableAnd _ _ (PEv.decAvoids P z) (Co.decAvoids c z)
  | .sld _ _ _ _, _ => isTrue trivial
/-- `c.Avoids z` is decidable. -/
def Co.decAvoids : (c : Co s) → (z : BVar s .var) → Decidable (c.Avoids z)
  | .id, _ => .isTrue trivial
  | .top, _ => .isTrue trivial
  | .bot, _ => .isTrue trivial
  | .seq c d, z => @instDecidableAnd _ _ (Co.decAvoids c z) (Co.decAvoids d z)
  | .p1, _ => .isTrue trivial
  | .p2, _ => .isTrue trivial
  | .pair c d, z => @instDecidableAnd _ _ (Co.decAvoids c z) (Co.decAvoids d z)
  | .fld _ c, z => Co.decAvoids c z
  | .typ _ c d, z => @instDecidableAnd _ _ (Co.decAvoids c z) (Co.decAvoids d z)
  | .all c d, z => @instDecidableAnd _ _ (Co.decAvoids c z) (Co.decAvoids d (.there z))
  | .dn R _, z => PEv.decAvoids R z
  | .up R _, z => PEv.decAvoids R z
  | .rp P Q _, z => @instDecidableAnd _ _ (PEv.decAvoids P z) (PEv.decAvoids Q z)
  | .rq P Q _, z => @instDecidableAnd _ _ (PEv.decAvoids P z) (PEv.decAvoids Q z)
  | .mu c, z => Co.decAvoids c (.there z)
  | .dnS _ _ _, _ => isTrue trivial
end

instance (c : Co s) (z : BVar s .var) : Decidable (c.Avoids z) := Co.decAvoids c z
instance (P : PEv s) (z : BVar s .var) : Decidable (P.Avoids z) := PEv.decAvoids P z

end CoPDotAnn

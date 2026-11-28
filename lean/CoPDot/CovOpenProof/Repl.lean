import CovOpenProof.Apps

/-!
# The replacement of a path, under a substitution that identifies the two paths (GDOT-74, new)

**Obligation (R).**  If a path substitution sends `p` and `q` to the same path, a type and its
replacement have the same substituted erasure:

```text
p[σ] = q[σ]      T₁ ~[p := q]* T₂
────────────────────────────────────
T₁°[σ] = T₂°[σ]
```

`prepl_subst` for a path, `trepl_subst` and `drepl_subst` for one step in a type and in a
declaration, `replStar_subst` for the closure.  Under the codomain of a function type and under
a recursive type the relation has the weakened paths and the erasure has the lifted
substitution; the two commute by the accepted `Path.weaken_subst_lift`.

This is what the marked rules `oreplL` and `oreplR` are translated by: after the substitution
of the path for the opened self, the two sides of the subsumption are the same type.
-/

namespace CovOpenProof

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open RuleAudit
open CovOpen

/-- A path and its replacement, under the substitution. -/
theorem prepl_subst {s t : Sig} {p q : Path s} (σ : PathSubst s t) (h : p.subst σ = q.subst σ) :
    ∀ {p₁ p₂ : Path s}, PRepl p q p₁ p₂ → p₁.subst σ = p₂.subst σ
  | _, _, .base => h
  | _, _, .sel (l := l) r => congrArg (fun x => Path.sel x l) (prepl_subst σ h r)

/-- The hypothesis of (R) under a binder. -/
theorem lift_eq {s t : Sig} {p q : Path s} (σ : PathSubst s t) (h : p.subst σ = q.subst σ) :
    p.weaken.subst σ.lift = q.weaken.subst σ.lift := by
  rw [Path.weaken_subst_lift, Path.weaken_subst_lift, h]

mutual
/-- One replacement step in a type, under the substitution. -/
theorem trepl_subst : ∀ {s t : Sig} {p q : Path s} {T₁ T₂ : GTy s} (σ : PathSubst s t),
    p.subst σ = q.subst σ → TRepl p q T₁ T₂ → T₁.erase.subst σ = T₂.erase.subst σ
  | _, _, _, _, _, _, σ, h, .and1 (U := U) r =>
      congrArg (fun X => Ty.and X (U.erase.subst σ)) (trepl_subst σ h r)
  | _, _, _, _, _, _, σ, h, .and2 (U := U) r =>
      congrArg (fun X => Ty.and (U.erase.subst σ) X) (trepl_subst σ h r)
  | _, _, _, _, _, _, σ, h, .later (T₁ := T₁) (T₂ := T₂) r =>
      trepl_subst (T₁ := T₁) (T₂ := T₂) σ h r
  | _, _, _, _, _, _, σ, h, .all1 (T := T) r =>
      congrArg (fun X => Ty.all X (T.erase.subst σ.lift)) (trepl_subst σ h r)
  | _, _, _, _, _, _, σ, h, .all2 (S := S) r =>
      congrArg (fun X => Ty.all (S.erase.subst σ) X) (trepl_subst σ.lift (lift_eq σ h) r)
  | _, _, _, _, _, _, σ, h, .mu r => congrArg Ty.mu (trepl_subst σ.lift (lift_eq σ h) r)
  | _, _, _, _, _, _, σ, h, .rcd r => congrArg Ty.rcd (drepl_subst σ h r)
  | _, _, _, _, _, _, σ, h, .sel (A := A) r =>
      congrArg (fun x => Ty.sel x A) (prepl_subst σ h r)
  | _, _, _, _, _, _, σ, h, .sngl r => congrArg Ty.sngl (prepl_subst σ h r)
/-- One replacement step in a declaration, under the substitution. -/
theorem drepl_subst : ∀ {s t : Sig} {p q : Path s} {D₁ D₂ : GDec s} (σ : PathSubst s t),
    p.subst σ = q.subst σ → DRepl p q D₁ D₂ → D₁.erase.subst σ = D₂.erase.subst σ
  | _, _, _, _, _, _, σ, h, .trm (a := a) r => congrArg (Dec.trm a) (trepl_subst σ h r)
  | _, _, _, _, _, _, σ, h, .typ1 (A := A) (U := U) r =>
      congrArg (fun X => Dec.typ A X (U.erase.subst σ)) (trepl_subst σ h r)
  | _, _, _, _, _, _, σ, h, .typ2 (A := A) (L := L) r =>
      congrArg (fun X => Dec.typ A (L.erase.subst σ) X) (trepl_subst σ h r)
end

/-- **Obligation (R)**: a type and its replacement have the same substituted erasure. -/
theorem replStar_subst {s t : Sig} {p q : Path s} (σ : PathSubst s t)
    (h : p.subst σ = q.subst σ) :
    ∀ {T₁ T₂ : GTy s}, ReplStar p q T₁ T₂ → T₁.erase.subst σ = T₂.erase.subst σ
  | _, _, .refl => rfl
  | _, _, .step r rs => (trepl_subst σ h r).trans (replStar_subst σ h rs)

end CovOpenProof

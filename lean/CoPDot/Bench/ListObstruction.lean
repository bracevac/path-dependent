import Bench.ListWitness

/-!
# The two missing judgments of the list client are not derivable (GDOT-69, new)

```lean
cellHyp_empty : LW.CellHyp → False
nilHyp_empty  : LW.NilHyp → False
```

The two judgments of class O⁺ from which `Bench/ListWitness.lean` builds a marked derivation
of the list client have no derivation in the frozen classes.  **This does not refute
`GDOT69.ListMembership`**: it excludes the derivations of the list client that contain one of
these two judgments, with these declared types, contexts and empty sealings.  A derivation with
other declared types, other placements of laters, sealed members or another shape is not
covered.

**The choice of the model.**  Each judgment is `μ(T) <:⁺ X ∧ Y`.  Both `μ(T) <:⁺ X` and
`μ(T) <:⁺ Y` are derivable (`LW.cellHypX`, `LW.cellHypY`, `LW.nilHypX`, `LW.nilHypY`).  In the
accepted models the denotation of an intersection is the intersection of the denotations, and a
recursive type denotes the values that are in its body at themselves.  The model below differs
at two values that no path has.  This paragraph explains the choice; it is not a theorem.

**The model.**  Five values: `k`, `m` (the list module), `c` (the object of the chain, named),
and two anonymous copies of that object, `a` (unfolded) and `b` (folded).  Variables and paths
have the values `k`, `m`, `c` only.  The denotation `den` of a gDOT type ignores laters, has
every function type at all values (no value has an application result), and is the usual
denotation at `k`, `m`, `c`.  At the anonymous objects:

* `b` is in no record type; it is in `μ(T)` when `a` or `b` is in `T` at the self `c`;
* `a` is in no recursive type; it is in a record type when `c` is;
* the member `List` of the module has every value but `a`.

**Soundness.**  `npS`, `nsS`, `nspS`, `opS`, `osS`, `ospS`: the six frozen classes, by recursion
on the marked derivation, in an anchor environment with no anchor (`NoAnch`).  Path typing is
true at the value of the path; subtyping of classes N and O is an inclusion at **all five**
values; the subsumptions of classes N⁺ and O⁺ are inclusions at the values of paths.

**The chain.**  `chain_views`: a derivation of class O⁺ keeps the property *`c` is in the type,
and `a` or `b` is in the type*.  A step of class O keeps each of the three.  The elimination
and the introduction of a recursive type exchange `b` and `a`.  The readable rule for
recursive types is used at the self `c`.  The recursive type of the object has the property:
`c` and `a` are in its body, so `b` is in it.  The intersection has not: `a` is not in
`l.List`, and `b` is not in the record type.

The model is one model for these two judgments.  It is not a model of the term rules: it has no
application.
-/

namespace Bench.LO

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open ListIface (LA LList LBool LT lIsEmpty lHead lTail lNil lCons lTrue lFalse lLoop up)

/-! ## The values -/

/-- `k`: every field, and every object that is not named below.  `m`: the list module.
`c`: the object of the chain, named.  `a`: that object, anonymous and unfolded.  `b`: that
object, anonymous and folded. -/
inductive W : Type where
  | k | m | c | a | b

/-- A value that a variable or a path can have. -/
def StdV (v : W) : Prop := v ≠ .a ∧ v ≠ .b

/-- Members.  The member `List` (`.typ 1`) of the module is every value but the unfolded
anonymous object; the member `A` (`.typ 0`) of `k` is empty; that of the object of the chain is
empty or full, by `full`; every other member is full. -/
def memW (full : Bool) : W → Label → W → Prop
  | .m, .typ 1, w => w ≠ .a
  | .k, .typ 0, _ => False
  | .c, .typ 0, _ => full = true
  | .a, .typ 0, _ => full = true
  | _, _, _ => True

abbrev Env (s : Sig) : Type := BVar s .var → W

def e0 : Env ([] : Sig) := fun y => nomatch y

def econs {s : Sig} (ρ : Env s) (v : W) : Env (s,x) := fun
  | .here => v
  | .there y => ρ y

/-- The value of a path: every field is `k`. -/
def eval {s : Sig} (ρ : Env s) : Path s → W
  | .var y => ρ y
  | .sel _ _ => .k

/-- Every variable has a standard value. -/
def Std {s : Sig} (ρ : Env s) : Prop := ∀ y, StdV (ρ y)

theorem std_eval {s : Sig} {ρ : Env s} (h : Std ρ) : ∀ p : Path s, StdV (eval ρ p)
  | .var y => h y
  | .sel _ _ => ⟨(fun e => nomatch e), (fun e => nomatch e)⟩

theorem std_econs {s : Sig} {ρ : Env s} (h : Std ρ) {v : W} (hv : StdV v) : Std (econs ρ v) := by
  intro y
  cases y with
  | here => exact hv
  | there y => exact h y

theorem std_c : StdV .c := ⟨(fun e => nomatch e), (fun e => nomatch e)⟩
theorem std_k : StdV .k := ⟨(fun e => nomatch e), (fun e => nomatch e)⟩
theorem std_m : StdV .m := ⟨(fun e => nomatch e), (fun e => nomatch e)⟩

/-! ## The denotation -/

section
variable (full : Bool)

mutual
/-- **The denotation of a gDOT type.**  Laters are ignored; every function type is all values
(no value has an application result).  It is the usual denotation at a standard value.  The
folded anonymous object is in no record type, and in a recursive type when one of the two
anonymous objects is in its body at the named self; the unfolded anonymous object is in no
recursive type. -/
def den : {s : Sig} → GTy s → Env s → W → Prop
  | _, .top, _, _ => True
  | _, .bot, _, _ => False
  | _, .rcd D, ρ, v => v ≠ .b ∧ denD D ρ v
  | _, .and T U, ρ, v => den T ρ v ∧ den U ρ v
  | _, .sel p A, ρ, v => memW full (eval ρ p) A v
  | _, .mu _, _, .a => False
  | _, .mu T, ρ, .b => den T (econs ρ .c) .a ∨ den T (econs ρ .c) .b
  | _, .mu T, ρ, .k => den T (econs ρ .k) .k
  | _, .mu T, ρ, .m => den T (econs ρ .m) .m
  | _, .mu T, ρ, .c => den T (econs ρ .c) .c
  | _, .all _ _, _, _ => True
  | _, .sngl q, ρ, v => v = eval ρ q
  | _, .later T, ρ, v => den T ρ v
def denD : {s : Sig} → GDec s → Env s → W → Prop
  | _, .typ A L U, ρ, v =>
      (∀ w, den L ρ w → memW full v A w) ∧ (∀ w, memW full v A w → den U ρ w)
  | _, .trm _ T, ρ, _ => den T ρ .k
end

/-- At a standard value a recursive type is its body at that value. -/
theorem den_mu_std {s : Sig} (T : GTy (s,x)) (ρ : Env s) :
    ∀ v, StdV v → (den full (.mu T) ρ v ↔ den full T (econs ρ v) v)
  | .k, _ => Iff.rfl
  | .m, _ => Iff.rfl
  | .c, _ => Iff.rfl
  | .a, h => absurd rfl h.1
  | .b, h => absurd rfl h.2

theorem den_laterN {s : Sig} (T : GTy s) (ρ : Env s) (v : W) :
    ∀ i, den full (GTy.laterN i T) ρ v ↔ den full T ρ v
  | 0 => Iff.rfl
  | i + 1 => den_laterN T ρ v i

/-! ## Renaming and substitution -/

theorem eval_subst {s t : Sig} (σ : PathSubst s t) (ρ : Env t) (ρ' : Env s)
    (h : ∀ y, eval ρ (σ.var y) = ρ' y) : ∀ p : Path s, eval ρ (p.subst σ) = eval ρ' p
  | .var y => h y
  | .sel _ _ => rfl

theorem eval_rename {s t : Sig} (r : Rename s t) (ρ : Env t) (ρ' : Env s)
    (h : ∀ y, ρ (r.var y) = ρ' y) : ∀ p : Path s, eval ρ (p.rename r) = eval ρ' p
  | .var y => h y
  | .sel _ _ => rfl

theorem eval_weaken {s : Sig} (ρ : Env s) (v : W) (p : Path s) :
    eval (econs ρ v) (p.weaken (k := .var)) = eval ρ p :=
  eval_rename Rename.succ (econs ρ v) ρ (fun _ => rfl) p

theorem lift_env {s t : Sig} {σ : PathSubst s t} {ρ : Env t} {ρ' : Env s}
    (h : ∀ y, eval ρ (σ.var y) = ρ' y) (v : W) :
    ∀ y, eval (econs ρ v) (σ.lift.var y) = econs ρ' v y
  | .here => rfl
  | .there y => (eval_weaken ρ v (σ.var y)).trans (h y)

theorem lift_ren {s t : Sig} {r : Rename s t} {ρ : Env t} {ρ' : Env s}
    (h : ∀ y, ρ (r.var y) = ρ' y) (v : W) : ∀ y, econs ρ v (r.lift.var y) = econs ρ' v y
  | .here => rfl
  | .there y => h y

mutual
theorem den_subst : ∀ {s t : Sig} (T : GTy s) (σ : PathSubst s t) (ρ : Env t) (ρ' : Env s),
    (∀ y, eval ρ (σ.var y) = ρ' y) → ∀ v, den full (T.subst σ) ρ v ↔ den full T ρ' v
  | _, _, .top, _, _, _, _, _ => Iff.rfl
  | _, _, .bot, _, _, _, _, _ => Iff.rfl
  | _, _, .rcd D, σ, ρ, ρ', h, v => and_congr Iff.rfl (denD_subst D σ ρ ρ' h v)
  | _, _, .and T U, σ, ρ, ρ', h, v =>
      and_congr (den_subst T σ ρ ρ' h v) (den_subst U σ ρ ρ' h v)
  | _, _, .sel p A, σ, ρ, ρ', h, v => by
      show memW full (eval ρ (p.subst σ)) A v ↔ memW full (eval ρ' p) A v
      rw [eval_subst σ ρ ρ' h p]
  | _, _, .mu _, _, _, _, _, .a => Iff.rfl
  | _, _, .mu T, σ, ρ, ρ', h, .b =>
      or_congr (den_subst T σ.lift (econs ρ .c) (econs ρ' .c) (lift_env h .c) .a)
        (den_subst T σ.lift (econs ρ .c) (econs ρ' .c) (lift_env h .c) .b)
  | _, _, .mu T, σ, ρ, ρ', h, .k =>
      den_subst T σ.lift (econs ρ .k) (econs ρ' .k) (lift_env h .k) .k
  | _, _, .mu T, σ, ρ, ρ', h, .m =>
      den_subst T σ.lift (econs ρ .m) (econs ρ' .m) (lift_env h .m) .m
  | _, _, .mu T, σ, ρ, ρ', h, .c =>
      den_subst T σ.lift (econs ρ .c) (econs ρ' .c) (lift_env h .c) .c
  | _, _, .all _ _, _, _, _, _, _ => Iff.rfl
  | _, _, .sngl q, σ, ρ, ρ', h, v => by
      show v = eval ρ (q.subst σ) ↔ v = eval ρ' q
      rw [eval_subst σ ρ ρ' h q]
  | _, _, .later T, σ, ρ, ρ', h, v => den_subst T σ ρ ρ' h v
theorem denD_subst : ∀ {s t : Sig} (D : GDec s) (σ : PathSubst s t) (ρ : Env t) (ρ' : Env s),
    (∀ y, eval ρ (σ.var y) = ρ' y) → ∀ v, denD full (D.subst σ) ρ v ↔ denD full D ρ' v
  | _, _, .typ _ L U, σ, ρ, ρ', h, _ =>
      and_congr (forall_congr' fun w => imp_congr (den_subst L σ ρ ρ' h w) Iff.rfl)
        (forall_congr' fun w => imp_congr Iff.rfl (den_subst U σ ρ ρ' h w))
  | _, _, .trm _ T, σ, ρ, ρ', h, _ => den_subst T σ ρ ρ' h .k
end

mutual
theorem den_rename : ∀ {s t : Sig} (T : GTy s) (r : Rename s t) (ρ : Env t) (ρ' : Env s),
    (∀ y, ρ (r.var y) = ρ' y) → ∀ v, den full (T.rename r) ρ v ↔ den full T ρ' v
  | _, _, .top, _, _, _, _, _ => Iff.rfl
  | _, _, .bot, _, _, _, _, _ => Iff.rfl
  | _, _, .rcd D, r, ρ, ρ', h, v => and_congr Iff.rfl (denD_rename D r ρ ρ' h v)
  | _, _, .and T U, r, ρ, ρ', h, v =>
      and_congr (den_rename T r ρ ρ' h v) (den_rename U r ρ ρ' h v)
  | _, _, .sel p A, r, ρ, ρ', h, v => by
      show memW full (eval ρ (p.rename r)) A v ↔ memW full (eval ρ' p) A v
      rw [eval_rename r ρ ρ' h p]
  | _, _, .mu _, _, _, _, _, .a => Iff.rfl
  | _, _, .mu T, r, ρ, ρ', h, .b =>
      or_congr (den_rename T r.lift (econs ρ .c) (econs ρ' .c) (lift_ren h .c) .a)
        (den_rename T r.lift (econs ρ .c) (econs ρ' .c) (lift_ren h .c) .b)
  | _, _, .mu T, r, ρ, ρ', h, .k =>
      den_rename T r.lift (econs ρ .k) (econs ρ' .k) (lift_ren h .k) .k
  | _, _, .mu T, r, ρ, ρ', h, .m =>
      den_rename T r.lift (econs ρ .m) (econs ρ' .m) (lift_ren h .m) .m
  | _, _, .mu T, r, ρ, ρ', h, .c =>
      den_rename T r.lift (econs ρ .c) (econs ρ' .c) (lift_ren h .c) .c
  | _, _, .all _ _, _, _, _, _, _ => Iff.rfl
  | _, _, .sngl q, r, ρ, ρ', h, v => by
      show v = eval ρ (q.rename r) ↔ v = eval ρ' q
      rw [eval_rename r ρ ρ' h q]
  | _, _, .later T, r, ρ, ρ', h, v => den_rename T r ρ ρ' h v
theorem denD_rename : ∀ {s t : Sig} (D : GDec s) (r : Rename s t) (ρ : Env t) (ρ' : Env s),
    (∀ y, ρ (r.var y) = ρ' y) → ∀ v, denD full (D.rename r) ρ v ↔ denD full D ρ' v
  | _, _, .typ _ L U, r, ρ, ρ', h, _ =>
      and_congr (forall_congr' fun w => imp_congr (den_rename L r ρ ρ' h w) Iff.rfl)
        (forall_congr' fun w => imp_congr Iff.rfl (den_rename U r ρ ρ' h w))
  | _, _, .trm _ T, r, ρ, ρ', h, _ => den_rename T r ρ ρ' h .k
end

theorem den_weaken {s : Sig} (T : GTy s) (ρ : Env s) (x v : W) :
    den full T.weaken (econs ρ x) v ↔ den full T ρ v :=
  den_rename full T Rename.succ (econs ρ x) ρ (fun _ => rfl) v

theorem den_substPath {s : Sig} (T : GTy (s,x)) (p : Path s) (ρ : Env s) (v : W) :
    den full (T.substPath p) ρ v ↔ den full T (econs ρ (eval ρ p)) v :=
  den_subst full T (PathSubst.one p) ρ (econs ρ (eval ρ p)) (fun y => by cases y <;> rfl) v

end

/-! ## Type equivalence, anchors, satisfaction -/

section
variable (full : Bool)

theorem den_geq {s : Sig} {T₁ T₂ : GTy s} (h : GEq T₁ T₂) :
    ∀ (ρ : Env s) (v : W), den full T₁ ρ v ↔ den full T₂ ρ v := by
  induction h with
  | later_and => exact fun _ _ => Iff.rfl
  | later_mu =>
      intro ρ v
      cases v <;> exact Iff.rfl
  | top => exact fun _ _ => Iff.rfl
  | bot => exact fun _ _ => Iff.rfl
  | and _ _ ih₁ ih₂ => exact fun ρ v => and_congr (ih₁ ρ v) (ih₂ ρ v)
  | later _ ih => exact fun ρ v => ih ρ v
  | all _ _ _ _ => exact fun _ _ => Iff.rfl
  | mu _ ih =>
      intro ρ v
      cases v with
      | a => exact Iff.rfl
      | b => exact or_congr (ih _ _) (ih _ _)
      | k => exact ih _ _
      | m => exact ih _ _
      | c => exact ih _ _
  | vmem _ ih => exact fun ρ _ => and_congr Iff.rfl (ih ρ .k)
  | tmem _ _ ih₁ ih₂ =>
      exact fun ρ _ => and_congr Iff.rfl
        (and_congr (forall_congr' fun w => imp_congr (ih₁ ρ w) Iff.rfl)
          (forall_congr' fun w => imp_congr Iff.rfl (ih₂ ρ w)))
  | sel => exact fun _ _ => Iff.rfl
  | sing => exact fun _ _ => Iff.rfl
  | symm _ ih => exact fun ρ v => (ih ρ v).symm
  | trans _ _ ih₁ ih₂ => exact fun ρ v => (ih₁ ρ v).trans (ih₂ ρ v)

/-- No anchor. -/
def NoAnch {s : Sig} (Θ : GCl s) : Prop := ∀ p A, Θ p A = none

theorem noAnch_empty {s : Sig} : NoAnch (GCl.empty (s := s)) := fun _ _ => rfl

theorem noAnch_cons {s : Sig} {Θ : GCl s} (h : NoAnch Θ)
    {N : Path (s,x) → Label → Option (GTy (s,x) × GTy (s,x))} (hN : ∀ l A, N l A = none) :
    NoAnch (Θ.cons N) := by
  intro l A
  show (match unweaken l with
    | none => N l A
    | some l₀ => (Θ l₀ A).map (fun b => (b.1.weaken, b.2.weaken))) = none
  cases unweaken l with
  | none => exact hN l A
  | some l₀ =>
      show (Θ l₀ A).map _ = none
      rw [h l₀ A]
      rfl

theorem noAnch_lift {s : Sig} {Θ : GCl s} (h : NoAnch Θ) : NoAnch Θ.lift :=
  noAnch_cons h (fun _ _ => rfl)

/-- **Satisfaction**: every variable that is readable and not avoided has its value in the
denotation of its declaration. -/
def Sat {s : Sig} (u a : Av s) (ρ : Env s) (Γ : GCtx s) : Prop :=
  ∀ y, u y = false → a y = false → den full (Γ.lookup y) ρ (ρ y)

variable {full}

theorem sat_self_avoid {s : Sig} {u a : Av s} {ρ : Env s} {Γ : GCtx s} (h : Sat full u a ρ Γ)
    (T : GTy (s,x)) (v : W) : Sat full u.lift a.self (econs ρ v) (Γ.consSelf T) := by
  intro y hu ha
  cases y with
  | here => exact nomatch ha
  | there y => exact (den_weaken full (Γ.lookup y) ρ v (ρ y)).mpr (h y hu ha)

theorem sat_self_read {s : Sig} {u a : Av s} {ρ : Env s} {Γ : GCtx s} (h : Sat full u a ρ Γ)
    {T : GTy (s,x)} {v : W} (hv : den full T (econs ρ v) v) :
    Sat full u.lift a.lift (econs ρ v) (Γ.consSelf T) := by
  intro y hu ha
  cases y with
  | here => exact hv
  | there y => exact (den_weaken full (Γ.lookup y) ρ v (ρ y)).mpr (h y hu ha)

theorem satO_self_read {s : Sig} {u : Av s} {ρ : Env s} {Γ : GCtx s}
    (h : Sat full u Av.none ρ Γ) {T : GTy (s,x)} {v : W} (hv : den full T (econs ρ v) v) :
    Sat full u.lift Av.none (econs ρ v) (Γ.consSelf T) := by
  intro y hu _
  cases y with
  | here => exact hv
  | there y => exact (den_weaken full (Γ.lookup y) ρ v (ρ y)).mpr (h y hu rfl)

theorem sat_cons {s : Sig} {u : Av s} {ρ : Env s} {Γ : GCtx s} (h : Sat full u Av.none ρ Γ)
    {T : GTy s} {v : W} (hv : den full T ρ v) :
    Sat full u.lift Av.none (econs ρ v) (Γ.cons T) := by
  intro y hu _
  cases y with
  | here => exact (den_weaken full T ρ v v).mpr hv
  | there y => exact (den_weaken full (Γ.lookup y) ρ v (ρ y)).mpr (h y hu rfl)

/-! ## Soundness of the frozen classes -/

variable (full)

mutual
theorem npS : ∀ {s : Sig} {Γ : GCtx s} {u a : Av s} {Θ : GCl s} {p : Path s} {T : GTy s}
    {i : Nat}, NP Γ u a Θ p T i → NoAnch Θ → ∀ ρ : Env s, Std ρ → Sat full u a ρ Γ →
      den full T ρ (eval ρ p)
  | _, _, _, _, _, _, _, _, .var hu ha h, _, _, _, hS => h ▸ hS _ hu ha
  | _, _, _, _, _, _, _, _, .leaf hΘ _, hN, _, _, _ => by
      rw [hN] at hΘ
      cases hΘ
  | _, _, _, _, _, _, _, _, .fldE d, hN, ρ, hρ, hS => (npS d hN ρ hρ hS).2
  | _, _, _, _, _, _, _, _, .fldI d, hN, ρ, hρ, hS => ⟨(std_eval hρ _).2, npS d hN ρ hρ hS⟩
  | _, _, _, _, _, _, _, _, .later d, hN, ρ, hρ, hS => npS d hN ρ hρ hS
  | _, _, _, _, _, _, _, _, .muI d, hN, ρ, hρ, hS =>
      (den_mu_std full _ ρ _ (std_eval hρ _)).mpr
        ((den_substPath full _ _ ρ _).mp (npS d hN ρ hρ hS))
  | _, _, _, _, _, _, _, _, .muE d, hN, ρ, hρ, hS =>
      (den_substPath full _ _ ρ _).mpr
        ((den_mu_std full _ ρ _ (std_eval hρ _)).mp (npS d hN ρ hρ hS))
  | _, _, _, _, _, _, _, _, .snglTrans d₁ d₂, hN, ρ, hρ, hS => by
      have e : eval ρ _ = eval ρ _ := npS d₁ hN ρ hρ hS
      rw [e]
      exact npS d₂ hN ρ hρ hS
  | _, _, _, _, _, _, _, _, .snglE _ _, _, _, _, _ => rfl
  | _, _, _, _, _, _, _, _, .isub c d, hN, ρ, hρ, hS =>
      nspS c hN ρ hρ hS _ (std_eval hρ _) (npS d hN ρ hρ hS)
theorem nsS : ∀ {s : Sig} {Γ : GCtx s} {u a : Av s} {Θ : GCl s} {i : Nat} {T₁ T₂ : GTy s},
    NS Γ u a Θ i T₁ T₂ → NoAnch Θ → ∀ ρ : Env s, Std ρ → Sat full u a ρ Γ →
      ∀ v, den full T₁ ρ v → den full T₂ ρ v
  | _, _, _, _, _, _, _, _, .refl, _, _, _, _, _, h => h
  | _, _, _, _, _, _, _, _, .trans c₁ c₂, hN, ρ, hρ, hS, v, h =>
      nsS c₂ hN ρ hρ hS v (nsS c₁ hN ρ hρ hS v h)
  | _, _, _, _, _, _, _, _, .laterIdx c, hN, ρ, hρ, hS, v, h => nsS c hN ρ hρ hS v h
  | _, _, _, _, _, _, _, _, .idxLater c, hN, ρ, hρ, hS, v, h => nsS c hN ρ hρ hS v h
  | _, _, _, _, _, _, _, _, .addLater, _, _, _, _, _, h => h
  | _, _, _, _, _, _, _, _, .top, _, _, _, _, _, _ => trivial
  | _, _, _, _, _, _, _, _, .bot, _, _, _, _, _, h => nomatch h
  | _, _, _, _, _, _, _, _, .and1, _, _, _, _, _, h => h.1
  | _, _, _, _, _, _, _, _, .and2, _, _, _, _, _, h => h.2
  | _, _, _, _, _, _, _, _, .and c₁ c₂, hN, ρ, hρ, hS, v, h =>
      ⟨nsS c₁ hN ρ hρ hS v h, nsS c₂ hN ρ hρ hS v h⟩
  | _, _, _, _, _, _, _, _, .selStp d, hN, ρ, hρ, hS, v, h => (npS d hN ρ hρ hS).2.2 v h
  | _, _, _, _, _, _, _, _, .stpSel d, hN, ρ, hρ, hS, v, h => (npS d hN ρ hρ hS).2.1 v h
  | _, _, _, _, _, _, _, _, .muMu _, _, _, _, _, .a, h => nomatch h
  | _, _, _, _, _, _, _, _, .muMu c, hN, ρ, hρ, hS, .b, h =>
      h.imp
        (nsS c (noAnch_lift hN) (econs ρ .c) (std_econs hρ std_c) (sat_self_avoid hS _ .c) .a)
        (nsS c (noAnch_lift hN) (econs ρ .c) (std_econs hρ std_c) (sat_self_avoid hS _ .c) .b)
  | _, _, _, _, _, _, _, _, .muMu c, hN, ρ, hρ, hS, .k, h =>
      nsS c (noAnch_lift hN) (econs ρ .k) (std_econs hρ std_k) (sat_self_avoid hS _ .k) .k h
  | _, _, _, _, _, _, _, _, .muMu c, hN, ρ, hρ, hS, .m, h =>
      nsS c (noAnch_lift hN) (econs ρ .m) (std_econs hρ std_m) (sat_self_avoid hS _ .m) .m h
  | _, _, _, _, _, _, _, _, .muMu c, hN, ρ, hρ, hS, .c, h =>
      nsS c (noAnch_lift hN) (econs ρ .c) (std_econs hρ std_c) (sat_self_avoid hS _ .c) .c h
  | _, _, _, _, _, _, _, _, .all _ _, _, _, _, _, _, _ => trivial
  | _, _, _, _, _, _, _, _, .fld c, hN, ρ, hρ, hS, _, h => ⟨h.1, nsS c hN ρ hρ hS .k h.2⟩
  | _, _, _, _, _, _, _, _, .typ c₁ c₂, hN, ρ, hρ, hS, _, h =>
      ⟨h.1, fun w hw => h.2.1 w (nsS c₁ hN ρ hρ hS w hw),
        fun w hw => nsS c₂ hN ρ hρ hS w (h.2.2 w hw)⟩
  | _, _, _, _, _, _, _, _, .eq he, _, ρ, _, _, v, h => (den_geq full he ρ v).mp h
theorem nspS : ∀ {s : Sig} {Γ : GCtx s} {u a : Av s} {Θ : GCl s} {i : Nat} {T₁ T₂ : GTy s},
    NSp Γ u a Θ i T₁ T₂ → NoAnch Θ → ∀ ρ : Env s, Std ρ → Sat full u a ρ Γ →
      ∀ v, StdV v → den full T₁ ρ v → den full T₂ ρ v
  | _, _, _, _, _, _, _, _, .ofN c, hN, ρ, hρ, hS, v, _, h => nsS c hN ρ hρ hS v h
  | _, _, _, _, _, _, _, _, .trans c₁ c₂, hN, ρ, hρ, hS, v, hv, h =>
      nspS c₂ hN ρ hρ hS v hv (nspS c₁ hN ρ hρ hS v hv h)
  | _, _, _, _, _, _, _, _, .muStp, _, ρ, _, _, v, hv, h =>
      (den_weaken full _ ρ v v).mp ((den_mu_std full _ ρ v hv).mp h)
  | _, _, _, _, _, _, _, _, .stpMu, _, ρ, _, _, v, hv, h =>
      (den_mu_std full _ ρ v hv).mpr ((den_weaken full _ ρ v v).mpr h)
  | _, _, _, _, _, _, _, _, .muMu c, hN, ρ, hρ, hS, v, hv, h =>
      (den_mu_std full _ ρ v hv).mpr
        (nsS c (noAnch_lift hN) (econs ρ v) (std_econs hρ hv)
          (sat_self_read hS ((den_laterN full _ _ _ _).mpr ((den_mu_std full _ ρ v hv).mp h)))
          v ((den_mu_std full _ ρ v hv).mp h))
end

mutual
theorem opS : ∀ {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {p : Path s} {T : GTy s}
    {i : Nat}, OP Γ u Θ p T i → NoAnch Θ → ∀ ρ : Env s, Std ρ → Sat full u Av.none ρ Γ →
      den full T ρ (eval ρ p)
  | _, _, _, _, _, _, _, .var hu h, _, _, _, hS => h ▸ hS _ hu rfl
  | _, _, _, _, _, _, _, .leaf hΘ _, hN, _, _, _ => by
      rw [hN] at hΘ
      cases hΘ
  | _, _, _, _, _, _, _, .fldE d, hN, ρ, hρ, hS => (opS d hN ρ hρ hS).2
  | _, _, _, _, _, _, _, .fldI d, hN, ρ, hρ, hS => ⟨(std_eval hρ _).2, opS d hN ρ hρ hS⟩
  | _, _, _, _, _, _, _, .later d, hN, ρ, hρ, hS => opS d hN ρ hρ hS
  | _, _, _, _, _, _, _, .muI d, hN, ρ, hρ, hS =>
      (den_mu_std full _ ρ _ (std_eval hρ _)).mpr
        ((den_substPath full _ _ ρ _).mp (opS d hN ρ hρ hS))
  | _, _, _, _, _, _, _, .muE d, hN, ρ, hρ, hS =>
      (den_substPath full _ _ ρ _).mpr
        ((den_mu_std full _ ρ _ (std_eval hρ _)).mp (opS d hN ρ hρ hS))
  | _, _, _, _, _, _, _, .snglTrans d₁ d₂, hN, ρ, hρ, hS => by
      have e : eval ρ _ = eval ρ _ := opS d₁ hN ρ hρ hS
      rw [e]
      exact opS d₂ hN ρ hρ hS
  | _, _, _, _, _, _, _, .snglE _ _, _, _, _, _ => rfl
  | _, _, _, _, _, _, _, .isub c d, hN, ρ, hρ, hS =>
      ospS c hN ρ hρ hS _ (std_eval hρ _) (opS d hN ρ hρ hS)
theorem osS : ∀ {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {i : Nat} {T₁ T₂ : GTy s},
    OS Γ u Θ i T₁ T₂ → NoAnch Θ → ∀ ρ : Env s, Std ρ → Sat full u Av.none ρ Γ →
      ∀ v, den full T₁ ρ v → den full T₂ ρ v
  | _, _, _, _, _, _, _, .refl, _, _, _, _, _, h => h
  | _, _, _, _, _, _, _, .trans c₁ c₂, hN, ρ, hρ, hS, v, h =>
      osS c₂ hN ρ hρ hS v (osS c₁ hN ρ hρ hS v h)
  | _, _, _, _, _, _, _, .laterIdx c, hN, ρ, hρ, hS, v, h => osS c hN ρ hρ hS v h
  | _, _, _, _, _, _, _, .idxLater c, hN, ρ, hρ, hS, v, h => osS c hN ρ hρ hS v h
  | _, _, _, _, _, _, _, .addLater, _, _, _, _, _, h => h
  | _, _, _, _, _, _, _, .top, _, _, _, _, _, _ => trivial
  | _, _, _, _, _, _, _, .bot, _, _, _, _, _, h => nomatch h
  | _, _, _, _, _, _, _, .and1, _, _, _, _, _, h => h.1
  | _, _, _, _, _, _, _, .and2, _, _, _, _, _, h => h.2
  | _, _, _, _, _, _, _, .and c₁ c₂, hN, ρ, hρ, hS, v, h =>
      ⟨osS c₁ hN ρ hρ hS v h, osS c₂ hN ρ hρ hS v h⟩
  | _, _, _, _, _, _, _, .selStp d, hN, ρ, hρ, hS, v, h => (opS d hN ρ hρ hS).2.2 v h
  | _, _, _, _, _, _, _, .stpSel d, hN, ρ, hρ, hS, v, h => (opS d hN ρ hρ hS).2.1 v h
  | _, _, _, _, _, _, _, .muMu _, _, _, _, _, .a, h => nomatch h
  | _, _, _, _, _, _, _, .muMu c, hN, ρ, hρ, hS, .b, h =>
      h.imp
        (nsS full c (noAnch_lift hN) (econs ρ .c) (std_econs hρ std_c)
          (sat_self_avoid hS _ .c) .a)
        (nsS full c (noAnch_lift hN) (econs ρ .c) (std_econs hρ std_c)
          (sat_self_avoid hS _ .c) .b)
  | _, _, _, _, _, _, _, .muMu c, hN, ρ, hρ, hS, .k, h =>
      nsS full c (noAnch_lift hN) (econs ρ .k) (std_econs hρ std_k) (sat_self_avoid hS _ .k)
        .k h
  | _, _, _, _, _, _, _, .muMu c, hN, ρ, hρ, hS, .m, h =>
      nsS full c (noAnch_lift hN) (econs ρ .m) (std_econs hρ std_m) (sat_self_avoid hS _ .m)
        .m h
  | _, _, _, _, _, _, _, .muMu c, hN, ρ, hρ, hS, .c, h =>
      nsS full c (noAnch_lift hN) (econs ρ .c) (std_econs hρ std_c) (sat_self_avoid hS _ .c)
        .c h
  | _, _, _, _, _, _, _, .all _ _, _, _, _, _, _, _ => trivial
  | _, _, _, _, _, _, _, .fld c, hN, ρ, hρ, hS, _, h => ⟨h.1, osS c hN ρ hρ hS .k h.2⟩
  | _, _, _, _, _, _, _, .typ c₁ c₂, hN, ρ, hρ, hS, _, h =>
      ⟨h.1, fun w hw => h.2.1 w (osS c₁ hN ρ hρ hS w hw),
        fun w hw => osS c₂ hN ρ hρ hS w (h.2.2 w hw)⟩
  | _, _, _, _, _, _, _, .eq he, _, ρ, _, _, v, h => (den_geq full he ρ v).mp h
theorem ospS : ∀ {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {i : Nat} {T₁ T₂ : GTy s},
    OSp Γ u Θ i T₁ T₂ → NoAnch Θ → ∀ ρ : Env s, Std ρ → Sat full u Av.none ρ Γ →
      ∀ v, StdV v → den full T₁ ρ v → den full T₂ ρ v
  | _, _, _, _, _, _, _, .ofO c, hN, ρ, hρ, hS, v, _, h => osS c hN ρ hρ hS v h
  | _, _, _, _, _, _, _, .trans c₁ c₂, hN, ρ, hρ, hS, v, hv, h =>
      ospS c₂ hN ρ hρ hS v hv (ospS c₁ hN ρ hρ hS v hv h)
  | _, _, _, _, _, _, _, .muStp, _, ρ, _, _, v, hv, h =>
      (den_weaken full _ ρ v v).mp ((den_mu_std full _ ρ v hv).mp h)
  | _, _, _, _, _, _, _, .stpMu, _, ρ, _, _, v, hv, h =>
      (den_mu_std full _ ρ v hv).mpr ((den_weaken full _ ρ v v).mpr h)
  | _, _, _, _, _, _, _, .muMu c, hN, ρ, hρ, hS, v, hv, h =>
      (den_mu_std full _ ρ v hv).mpr
        (osS c (noAnch_lift hN) (econs ρ v) (std_econs hρ hv)
          (satO_self_read hS ((den_laterN full _ _ _ _).mpr ((den_mu_std full _ ρ v hv).mp h)))
          v ((den_mu_std full _ ρ v hv).mp h))
end

end

/-! ## A chain of class O⁺ keeps the two views -/

section
variable (full : Bool)

/-- **The views of the object**: the named object is in the type, and one of the two anonymous
objects is. -/
def Views {s : Sig} (T : GTy s) (ρ : Env s) : Prop :=
  den full T ρ .c ∧ (den full T ρ .a ∨ den full T ρ .b)

/-- **A derivation of class O⁺ keeps the views.**  A step of class O is an inclusion at every
value.  The two rules for the recursive type exchange the folded and the unfolded anonymous
object.  The readable rule for recursive types is used at the named object, which is in its
declared type.  There is no rule for an intersection: the two anonymous objects are never both
required. -/
theorem chain_views : ∀ {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {i : Nat}
    {T₁ T₂ : GTy s}, OSp Γ u Θ i T₁ T₂ → NoAnch Θ → ∀ ρ : Env s, Std ρ →
      Sat full u Av.none ρ Γ → Views full T₁ ρ → Views full T₂ ρ
  | _, _, _, _, _, _, _, .ofO c, hN, ρ, hρ, hS, h =>
      ⟨osS full c hN ρ hρ hS .c h.1,
        h.2.imp (osS full c hN ρ hρ hS .a) (osS full c hN ρ hρ hS .b)⟩
  | _, _, _, _, _, _, _, .trans c₁ c₂, hN, ρ, hρ, hS, h =>
      chain_views c₂ hN ρ hρ hS (chain_views c₁ hN ρ hρ hS h)
  | _, _, _, _, _, _, _, .muStp, _, ρ, _, _, h =>
      ⟨(den_weaken full _ ρ .c .c).mp h.1,
        h.2.elim (fun h' => nomatch h')
          (fun h' => h'.imp (den_weaken full _ ρ .c .a).mp (den_weaken full _ ρ .c .b).mp)⟩
  | _, _, _, _, _, _, _, .stpMu, _, ρ, _, _, h =>
      ⟨(den_weaken full _ ρ .c .c).mpr h.1,
        .inr (h.2.imp (den_weaken full _ ρ .c .a).mpr (den_weaken full _ ρ .c .b).mpr)⟩
  | _, _, _, _, _, _, _, .muMu c, hN, ρ, hρ, hS, h =>
      have hS' := satO_self_read hS ((den_laterN full _ _ _ _).mpr h.1)
      ⟨osS full c (noAnch_lift hN) (econs ρ .c) (std_econs hρ std_c) hS' .c h.1,
        h.2.elim (fun h' => nomatch h')
          (fun h' => .inr
            (h'.imp (osS full c (noAnch_lift hN) (econs ρ .c) (std_econs hρ std_c) hS' .a)
              (osS full c (noAnch_lift hN) (econs ρ .c) (std_econs hρ std_c) hS' .b)))⟩

/-! ## The types of the list program in the model -/

theorem ne_ab : W.a ≠ W.b := (fun e => nomatch e)
theorem ne_kb : W.k ≠ W.b := (fun e => nomatch e)
theorem ne_mb : W.m ≠ W.b := (fun e => nomatch e)
theorem ne_cb : W.c ≠ W.b := (fun e => nomatch e)

/-- A value that is not the folded anonymous object is in the body of the list type with the
bounds `⊥..⊤`: its member `A` is within them, and every function type is all values. -/
theorem den_listC {s : Sig} (b l : Path s) (ρ : Env (s,x)) (v : W) (hv : v ≠ .b) :
    den full (LW.gListC b l .bot .top) ρ v :=
  ⟨⟨⟨⟨hv, (fun _ h => nomatch h), fun _ _ => trivial⟩, hv, trivial⟩, hv, trivial⟩, hv, trivial⟩

/-- **The definition of `List` denotes every value but the unfolded anonymous object.** -/
theorem den_body {s : Sig} (b l : Path s) (ρ : Env s) :
    ∀ w, den full (LW.gBody b l) ρ w ↔ w ≠ .a
  | .a => ⟨(fun h => nomatch h), fun h => absurd rfl h⟩
  | .b => ⟨(fun _ e => nomatch e), fun _ => .inl (den_listC full b l _ .a ne_ab)⟩
  | .k => ⟨(fun _ e => nomatch e), fun _ => den_listC full b l _ .k ne_kb⟩
  | .m => ⟨(fun _ e => nomatch e), fun _ => den_listC full b l _ .m ne_mb⟩
  | .c => ⟨(fun _ e => nomatch e), fun _ => den_listC full b l _ .c ne_cb⟩

/-- A list object: a value that is not the folded anonymous object, with its member `A` within
the bounds. -/
theorem den_objAt {s : Sig} (b l p : Path s) (L U : GTy s) (ρ : Env s) (v : W) (hv : v ≠ .b)
    (h1 : ∀ w, den full L ρ w → memW full v LA w)
    (h2 : ∀ w, memW full v LA w → den full U ρ w) : den full (LW.gObjAt b l L U p) ρ v :=
  ⟨⟨hv, h1, h2⟩, ⟨hv, trivial⟩, ⟨hv, trivial⟩, ⟨hv, trivial⟩, trivial⟩

/-- The list module is in the body of its type, at any paths. -/
theorem den_mod {s : Sig} (b l : Path s) (ρ : Env s) : den full (LW.gModAt b l) ρ .m :=
  ⟨⟨ne_mb, fun w h => (den_body full b l ρ w).mp h, fun w h => (den_body full b l ρ w).mpr h⟩,
    ⟨ne_mb, den_objAt full _ _ _ _ _ _ .k ne_kb (fun _ h => nomatch h) (fun _ h => nomatch h)⟩,
    ⟨ne_mb, trivial⟩, trivial⟩

/-- `k` is in the body of the type of the Boolean module. -/
theorem den_bool {s : Sig} (ρ : Env (s,x)) : den full LW.gBoolC ρ .k :=
  ⟨⟨ne_kb, fun _ _ => trivial, fun _ _ => trivial⟩, ⟨ne_kb, trivial⟩, ⟨ne_kb, trivial⟩, trivial⟩

end

theorem std0 : Std e0 := (fun y => nomatch y)

theorem noAnch_l : NoAnch LW.Θl :=
  noAnch_cons (noAnch_cons noAnch_empty (fun _ _ => rfl)) (fun _ _ => rfl)

/-! ## The first missing judgment is not derivable -/

/-- `b ↦ k; l ↦ m; u ↦ k; hd ↦ k; tl ↦ c`. -/
abbrev ρ5 : Env ((((((([] : Sig),x),x),x),x),x)) :=
  econs (econs (econs (econs (econs e0 .k) .m) .k) .k) .c

theorem std5 : Std ρ5 :=
  std_econs (std_econs (std_econs (std_econs (std_econs std0 std_k) std_m) std_k) std_k) std_c

theorem sat5 : Sat true Av.none.lift.lift.lift.lift.lift Av.none ρ5 (LW.Γ5 GCtx.nil LW.gModC) := by
  intro y _ _
  match y with
  | .here => exact ⟨(fun e => nomatch e), ne_cb, (fun _ h => nomatch h), fun _ _ => trivial⟩
  | .there .here => exact trivial
  | .there (.there .here) => exact ⟨ne_kb, (fun _ h => nomatch h), fun _ _ => trivial⟩
  | .there (.there (.there .here)) =>
      exact (den_weaken true _ _ _ _).mpr ((den_weaken true _ _ _ _).mpr
        ((den_weaken true _ _ _ _).mpr (den_mod true LW.bq LW.lq _)))
  | .there (.there (.there (.there .here))) =>
      exact (den_weaken true _ _ _ _).mpr ((den_weaken true _ _ _ _).mpr
        ((den_weaken true _ _ _ _).mpr ((den_weaken true _ _ _ _).mpr
          ((den_weaken true _ _ _ _).mpr (den_bool true _)))))
  | .there (.there (.there (.there (.there y)))) => exact nomatch y

/-- The recursive type of the cell has the views: the named object and the unfolded anonymous
object are in its body. -/
theorem views5 : Views true (.mu LW.gCellC) ρ5 :=
  ⟨den_objAt true _ _ _ _ _ _ .c ne_cb (fun _ _ => rfl) (fun _ _ => trivial),
    .inr (.inl (den_objAt true _ _ _ _ _ _ .a ne_ab (fun _ _ => rfl) (fun _ _ => trivial)))⟩

/-- **The first missing judgment has no derivation in the frozen classes.** -/
theorem cellHyp_empty : LW.CellHyp → False := fun D =>
  (chain_views true D (noAnch_lift (noAnch_lift (noAnch_lift noAnch_l))) ρ5 std5 sat5
    views5).2.elim (fun h => h.1 rfl) (fun h => h.2.1 rfl)

/-! ## The second missing judgment is not derivable -/

/-- `b ↦ k; lists ↦ m; u ↦ k; e ↦ k; c1 ↦ k; c2 ↦ k`. -/
abbrev ρ6 : Env (((((((([] : Sig),x),x),x),x),x),x)) :=
  econs (econs (econs (econs (econs (econs e0 .k) .m) .k) .k) .k) .k

theorem std6 : Std ρ6 :=
  std_econs (std_econs (std_econs (std_econs (std_econs (std_econs std0 std_k) std_m) std_k)
    std_k) std_k) std_k

theorem sat6 :
    Sat false Av.none.lift.lift.lift.lift.lift.lift Av.none ρ6 (LW.G6 GCtx.nil) := by
  intro y _ _
  match y with
  | .here => exact trivial
  | .there .here => exact trivial
  | .there (.there .here) => exact trivial
  | .there (.there (.there .here)) =>
      exact (den_weaken false _ _ _ _).mpr ((den_weaken false _ _ _ _).mpr
        ((den_weaken false _ _ _ _).mpr ((den_weaken false _ _ _ _).mpr
          ⟨⟨ne_kb, fun _ _ => trivial, fun _ _ => trivial⟩, trivial⟩)))
  | .there (.there (.there (.there .here))) =>
      exact (den_weaken false _ _ _ _).mpr ((den_weaken false _ _ _ _).mpr
        ((den_weaken false _ _ _ _).mpr ((den_weaken false _ _ _ _).mpr
          ((den_weaken false _ _ _ _).mpr (den_mod false LW.bq LW.lq _)))))
  | .there (.there (.there (.there (.there .here)))) =>
      exact (den_weaken false _ _ _ _).mpr ((den_weaken false _ _ _ _).mpr
        ((den_weaken false _ _ _ _).mpr ((den_weaken false _ _ _ _).mpr
          ((den_weaken false _ _ _ _).mpr ((den_weaken false _ _ _ _).mpr
            (den_bool false _))))))
  | .there (.there (.there (.there (.there (.there y))))) => exact nomatch y

theorem views6 : Views false (.mu (LW.gObjC LW.p5 LW.p4 .bot (.later .bot))) ρ6 :=
  ⟨den_objAt false _ _ _ _ _ _ .c ne_cb (fun _ h => nomatch h) (fun _ h => nomatch h),
    .inr (.inl
      (den_objAt false _ _ _ _ _ _ .a ne_ab (fun _ h => nomatch h) (fun _ h => nomatch h)))⟩

/-- **The second missing judgment has no derivation in the frozen classes.** -/
theorem nilHyp_empty : LW.NilHyp → False := fun D =>
  (chain_views false D
    (noAnch_lift (noAnch_lift (noAnch_lift (noAnch_cons noAnch_l (fun _ _ => rfl))))) ρ6 std6
    sat6 views6).2.elim (fun h => h.1 rfl) (fun h => h.2.1 rfl)

end Bench.LO

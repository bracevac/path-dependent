import FnStore.Instances

/-!
# The allocation of a function value, certified (GDOT-47, new)

The accepted store extension `OuterStore.letVal` (GDOT-41, unchanged) takes a typed store and a
typing of `let x = v in u` to a typed store for `γ, x ↦ v` and a typing of `u`.  This file is
about its output at one form of derivation:

```text
d  =  ty_let (ty_all_intro db) du          db : G, z : S; Δ↑ ⊢G b : U
                                           du : G, x : ∀(z : S) U; Δ↑ ⊢G u : V↑
```

an ordinary `let` whose initializer is a function value typed by the introduction rule.

**The computation of the output** (four equations by unfolding; no cast of an index occurs):

* `letVal_W`: the declaration of the new variable is the precise function type `∀(z : S) U`;
* `letVal_N`: the new variable has no claim;
* `letVal_store`: the store is `GStoreTy.lam hγ db`: the entry is the premise of the
  introduction;
* `letVal_cont`: **the continuation is `gnarrow subtyp_refl du`**, not `du`.  The accepted
  extension narrows the continuation by the comparison above the introduction, which here is
  reflexivity at the function type.  Narrowing by reflexivity is the accepted substitution at
  the identity with the new variable at the variable rule under `subtyp_refl`; it changes the
  derivation though the two types are the same (`FnStore.lvH_cont`, GDOT-46, is an instance).

**The two certificates** of that output, from `fnOK hγ` and `tmOK d`:

* `alloc_fn`: `fnOK (letVal hγ d).store`.  The new entry `db` is the body of the function,
  certified by `tmOK_let` and `tmOK_lam` applied to `tmOK d`; the older entries by `fnOK hγ`.
* `alloc_tm`: `tmOK (letVal hγ d).cont`.  The continuation premise `du` is certified by
  `tmOK_let`.  The narrowed declaration is a function type, in the row `plain`, and the
  comparison is `subtyp_refl`, in `dclSub`; so the accepted `tmOK_gnarrow` (GDOT-45) applies to
  `gnarrow subtyp_refl du`, which is the continuation by `letVal_cont`.  No preservation of a
  certificate by narrowing is assumed beyond that theorem.
* `letVal_certified`: the two together; `letVal_certified_of_eq`: for a derivation that is
  equal to one of this form.

**The pinned step** (`red_let_val_certified`): every step of `let x = λ(z : S). b in u` from
`γ` is to the configuration with the store `γ, x ↦ λ(z : S). b` and the term `u`.  The output
of `letVal` types that store in the context `G, x : ∀(z : S) U` with the claims `Δ↑`, and the
term `u` there at the weakened type `V↑`; both are certified.

No `plain`, `rootTrees` or `jtrees`.  The scope is exactly `ty_let (ty_all_intro db) du`: no
subsumption around the initializer or around the `let`, and no literal as initializer.  This is
not a certificate theorem for every input of `letVal`, and `letVal` is not changed.
-/

namespace FnAlloc

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl LStep Lookups)
open SealSource
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore
open PreciseSel
open DeclSub
open ClassSubst
open TermClass
open FnStore

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {S : Ty s} {b : Tm (s,x)}
  {U : Ty (s,x)} {u : Tm (s,x)} {V : Ty s}

/-! ## The computation of the output -/

/-- **The declaration of the new variable**: the precise function type. -/
theorem letVal_W (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b U)
    (du : GTy (G.cons (.all S U)) Δ.lift u V.weaken) :
    (letVal hγ (.ty_let (.ty_all_intro db) du)).W = .all S U := rfl

/-- **The new variable has no claim.** -/
theorem letVal_N (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b U)
    (du : GTy (G.cons (.all S U)) Δ.lift u V.weaken) :
    (letVal hγ (.ty_let (.ty_all_intro db) du)).N = fun _ _ => none := rfl

/-- **The store**: the entry of the new function is the premise of the introduction. -/
theorem letVal_store (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b U)
    (du : GTy (G.cons (.all S U)) Δ.lift u V.weaken) :
    (letVal hγ (.ty_let (.ty_all_intro db) du)).store = .lam hγ db := rfl

/-- **The continuation**: the continuation premise, narrowed by reflexivity at the new
variable. -/
theorem letVal_cont (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b U)
    (du : GTy (G.cons (.all S U)) Δ.lift u V.weaken) :
    (letVal hγ (.ty_let (.ty_all_intro db) du)).cont = gnarrow .subtyp_refl du := rfl

/-! ## The two certificates -/

/-- **The function entries of the extended store are certified.** -/
theorem alloc_fn {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) (db : GTy (G.cons S) Δ.lift b U)
    (du : GTy (G.cons (.all S U)) Δ.lift u V.weaken)
    (hd : tmOK (.ty_let (.ty_all_intro db) du)) :
    fnOK (letVal hγ (.ty_let (.ty_all_intro db) du)).store := by
  rw [letVal_store]
  exact (fnOK_lam hγ db).mpr ⟨hf, (tmOK_lam db).mp ((tmOK_let _ du).mp hd).1⟩

/-- **The continuation that the extension returns is certified.** -/
theorem alloc_tm (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b U)
    (du : GTy (G.cons (.all S U)) Δ.lift u V.weaken)
    (hd : tmOK (.ty_let (.ty_all_intro db) du)) :
    tmOK (letVal hγ (.ty_let (.ty_all_intro db) du)).cont := by
  rw [letVal_cont]
  exact tmOK_gnarrow (.subtyp_refl : GSub G Δ (.all S U) (.all S U)) rfl (by trivial) du
    ((tmOK_let _ du).mp hd).2

/-- **The output of the accepted extension at the allocation of a function value**: both
certificates. -/
theorem letVal_certified {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) (db : GTy (G.cons S) Δ.lift b U)
    (du : GTy (G.cons (.all S U)) Δ.lift u V.weaken)
    (hd : tmOK (.ty_let (.ty_all_intro db) du)) :
    fnOK (letVal hγ (.ty_let (.ty_all_intro db) du)).store ∧
      tmOK (letVal hγ (.ty_let (.ty_all_intro db) du)).cont :=
  ⟨alloc_fn hf db du hd, alloc_tm hγ db du hd⟩

/-- The same for a derivation that is equal to one of that form. -/
theorem letVal_certified_of_eq {hγ : GStoreTy γ G Δ} (hf : fnOK hγ)
    (d : GTy G Δ (.lett (.val (.lam S b)) u) V) (db : GTy (G.cons S) Δ.lift b U)
    (du : GTy (G.cons (.all S U)) Δ.lift u V.weaken) (he : d = .ty_let (.ty_all_intro db) du)
    (hd : tmOK d) : fnOK (letVal hγ d).store ∧ tmOK (letVal hγ d).cont := by
  subst he
  exact letVal_certified hf db du hd

/-! ## The pinned step -/

/-- **The step `red_let_val` at a function value**: the configuration it reaches, and the
certificates of the store and of the continuation that the accepted extension gives for it. -/
theorem red_let_val_certified {hγ : GStoreTy γ G Δ} (hf : fnOK hγ)
    (db : GTy (G.cons S) Δ.lift b U) (du : GTy (G.cons (.all S U)) Δ.lift u V.weaken)
    (hd : tmOK (.ty_let (.ty_all_intro db) du)) {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, .lett (.val (.lam S b)) u⟩ c' ρ) :
    c' = ⟨(s,x), γ.cons (.lam S b), u⟩ ∧
      fnOK (letVal hγ (.ty_let (.ty_all_intro db) du)).store ∧
      tmOK (letVal hγ (.ty_let (.ty_all_intro db) du)).cont := by
  cases hr with
  | red_let_val => exact ⟨rfl, alloc_fn hf db du hd, alloc_tm hγ db du hd⟩
  | red_let_tgt h => cases h

end

end FnAlloc

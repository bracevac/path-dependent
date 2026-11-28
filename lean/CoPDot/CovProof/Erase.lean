import CovProof.Image

/-!
# Erasure and the context relations under binders (GDOT-68, new)

Lemmas for the proof of the typing contracts.  No contract is proved in this module.

* `erase_lookup`: erasure commutes with lookup in a context.
* `geq_erase`: equivalent types have equal erasures.
* `anchCons`, `anchLift`, `anchLiftCons`: anchors against claims under a binder.
* `invUnderVar`, `invUnderSelf`, `invParam`, `invSelfReadable`, `invStrip`: the ordinary context
  relation under a variable binder, under a self binder and along context stripping.  The
  witness of the new variable is asked only if it is readable.
* `invToN`: **entry into avoiding mode** under a fresh avoided self: nothing is asked for the
  self; an older witness goes through the accepted `SrcSubst.path_to_npath` and
  `SrcWeaken.weaken_self_npath`.
* `invNUnderSelf`, `invNParam`: the avoiding relation under a binder.
* `sretype`, `nsretype`, `jretype`: a subtyping derivation at equal types.
-/

namespace CovProof

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open SrcWeaken
open SrcSubst
open NestedRel (retype)
open SelfAlloc (nretype)

/-! ## Erasure -/

theorem erase_lookup : ∀ {s : Sig} (Γ : GCtx s) (x : BVar s .var),
    (Γ.lookup x).erase = Γ.erase.lookup x
  | _, .cons _ T, .here => GTy.erase_weaken T
  | _, .consSelf _ _, .here => rfl
  | _, .cons Γ _, .there y => by
      show ((Γ.lookup y).weaken).erase = (Γ.erase.lookup y).weaken
      rw [GTy.erase_weaken, erase_lookup Γ y]
  | _, .consSelf Γ _, .there y => by
      show ((Γ.lookup y).weaken).erase = (Γ.erase.lookup y).weaken
      rw [GTy.erase_weaken, erase_lookup Γ y]

theorem geq_erase {s : Sig} {T U : GTy s} (h : GEq T U) : T.erase = U.erase := by
  induction h with
  | later_and => rfl
  | later_mu => rfl
  | top => rfl
  | bot => rfl
  | and _ _ ih₁ ih₂ => simp only [GTy.erase, ih₁, ih₂]
  | later _ ih => simpa only [GTy.erase] using ih
  | all _ _ ih₁ ih₂ => simp only [GTy.erase, ih₁, ih₂]
  | mu _ ih => simp only [GTy.erase, ih]
  | vmem _ ih => simp only [GTy.erase, GDec.erase, ih]
  | tmem _ _ ih₁ ih₂ => simp only [GTy.erase, GDec.erase, ih₁, ih₂]
  | sel => rfl
  | sing => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A subtyping derivation at equal types. -/
def sretype {s : Sig} {G : Ctx s} {Δ : SCl s} {S S' U U' : Ty s} (e₁ : S = S') (e₂ : U = U')
    (h : SSub G Δ S U) : SSub G Δ S' U' := e₁ ▸ e₂ ▸ h

def nsretype {s : Sig} {G : Ctx s} {Δ : SCl s} {a : Av s} {S S' U U' : Ty s} (e₁ : S = S')
    (e₂ : U = U') (h : NSub G Δ a S U) : NSub G Δ a S' U' := e₁ ▸ e₂ ▸ h

def jretype {s : Sig} {n : Nat} {G : Ctx s} {Δ : SCl s} {S S' U U' : Ty s} (e₁ : S = S')
    (e₂ : U = U') (h : JSub n G Δ S U) : JSub n G Δ S' U' := e₁ ▸ e₂ ▸ h

/-! ## Anchors against claims, under a binder -/

theorem gcons_at_new {s : Sig} (Θ : GCl s)
    (N : Path (s,x) → Label → Option (GTy (s,x) × GTy (s,x))) {l : Path (s,x)} (A : Label)
    (h : unweaken l = none) : Θ.cons N l A = N l A := by
  simp only [GCl.cons, h]

theorem gcons_at_old {s : Sig} (Θ : GCl s)
    (N : Path (s,x) → Label → Option (GTy (s,x) × GTy (s,x))) {l : Path (s,x)} {l₀ : Path s}
    (A : Label) (h : unweaken l = some l₀) :
    Θ.cons N l A = (Θ l₀ A).map (fun b => (b.1.weaken, b.2.weaken)) := by
  simp only [GCl.cons, h]

theorem anchCons {s : Sig} {Θ : GCl s} {Δ : SCl s} (h : AnchLe Θ Δ)
    {N : Path (s,x) → Label → Option (GTy (s,x) × GTy (s,x))}
    {N' : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))}
    (hN : ∀ (p : Path (s,x)) (A : Label) (L U : GTy (s,x)), unweaken p = none →
      N p A = some (L, U) → N' p A = some (L.erase, U.erase)) :
    AnchLe (Θ.cons N) (Δ.cons N') := by
  intro p A L U hp
  cases hu : unweaken p with
  | none =>
      rw [gcons_at_new Θ N A hu] at hp
      rw [cons_at_new Δ N' A hu]
      exact hN p A L U hu hp
  | some p₀ =>
      rw [gcons_at_old Θ N A hu] at hp
      rw [cons_at_old Δ N' A hu]
      cases hc : Θ p₀ A with
      | none =>
          rw [hc] at hp
          cases hp
      | some b =>
          obtain ⟨L₀, U₀⟩ := b
          rw [hc] at hp
          have hLU : (L₀.weaken, U₀.weaken) = (L, U) := Option.some.inj hp
          have hL : L₀.weaken = L := congrArg Prod.fst hLU
          have hU : U₀.weaken = U := congrArg Prod.snd hLU
          rw [h p₀ A L₀ U₀ hc, ← hL, ← hU, GTy.erase_weaken, GTy.erase_weaken]
          rfl

theorem anchLiftCons {s : Sig} {Θ : GCl s} {Δ : SCl s} (h : AnchLe Θ Δ)
    (N' : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) :
    AnchLe Θ.lift (Δ.cons N') :=
  anchCons h (fun _ _ _ _ _ hn => nomatch hn)

theorem anchLift {s : Sig} {Θ : GCl s} {Δ : SCl s} (h : AnchLe Θ Δ) :
    AnchLe (Θ.lift : GCl (s,x)) Δ.lift := anchLiftCons h _

/-! ## The ordinary relation under binders -/

/-- Under a variable binder, at any target declaration and claims.  The witness of the new
variable is asked only if it is readable. -/
def invUnderVar {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {G : Ctx s} {Δ : SCl s}
    (inv : Inv Γ u Θ G Δ) (X : GTy s) (S : Ty s)
    (N' : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) {Θ' : GCl (s,x)} (u' : Av (s,x))
    (hu : ∀ y, u' (.there y) = false → u y = false)
    (w : u' .here = false → STy (G.cons S) (Δ.cons N') (.path (.var .here)) X.erase.weaken)
    (hA : AnchLe Θ' (Δ.cons N')) : Inv (Γ.cons X) u' Θ' (G.cons S) (Δ.cons N') where
  wit := fun y =>
    match y with
    | .here => fun h => w h
    | .there y' => fun h => weaken_path S N' (inv.wit y' (hu y' h))
  anch := hA

/-- Under a self binder. -/
def invUnderSelf {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {G : Ctx s} {Δ : SCl s}
    (inv : Inv Γ u Θ G Δ) (X : GTy (s,x)) (S : Ty (s,x))
    (N' : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) {Θ' : GCl (s,x)} (u' : Av (s,x))
    (hu : ∀ y, u' (.there y) = false → u y = false)
    (w : u' .here = false → STy (G.consSelf S) (Δ.cons N') (.path (.var .here)) X.erase)
    (hA : AnchLe Θ' (Δ.cons N')) : Inv (Γ.consSelf X) u' Θ' (G.consSelf S) (Δ.cons N') where
  wit := fun y =>
    match y with
    | .here => fun h => w h
    | .there y' => fun h => weaken_self_path S N' (inv.wit y' (hu y' h))
  anch := hA

/-- Under a readable parameter at the erased declaration, with no claim. -/
def invParam {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {G : Ctx s} {Δ : SCl s}
    (inv : Inv Γ u Θ G Δ) (X : GTy s) (S : Ty s) (hX : X.erase = S) :
    Inv (Γ.cons X) u.lift Θ.lift (G.cons S) Δ.lift :=
  invUnderVar inv X S (fun _ _ => none) u.lift (fun _ h => h)
    (fun _ => retype (show S.weaken = X.erase.weaken by rw [hX]) (.ty_var rfl))
    (anchLift inv.anch)

/-- Under a readable self at the erased declaration, with no claim. -/
def invSelfReadable {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {G : Ctx s} {Δ : SCl s}
    (inv : Inv Γ u Θ G Δ) (X : GTy (s,x)) (S : Ty (s,x)) (hX : X.erase = S) :
    Inv (Γ.consSelf X) u.lift Θ.lift (G.consSelf S) Δ.lift :=
  invUnderSelf inv X S (fun _ _ => none) u.lift (fun _ h => h)
    (fun _ => retype hX.symm (.ty_var rfl)) (anchLift inv.anch)

/-- Along context stripping: the erased contexts are equal. -/
def invStrip {s : Sig} {Γ Γ' : GCtx s} {u : Av s} {Θ : GCl s} {G : Ctx s} {Δ : SCl s}
    (h : CtxStrip Γ Γ') (inv : Inv Γ u Θ G Δ) : Inv Γ' u Θ G Δ where
  wit := fun y hy => retype (by rw [h.erase]) (inv.wit y hy)
  anch := inv.anch

/-! ## The avoiding relation -/

/-- **Entry into avoiding mode**, under a fresh avoided self: nothing is asked for the self. -/
def invToN {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {G : Ctx s} {Δ : SCl s}
    (inv : Inv Γ u Θ G Δ) (X : GTy (s,x)) (S : Ty (s,x)) :
    InvN (Γ.consSelf X) u.lift Av.none.self Θ.lift (G.consSelf S) Δ.lift where
  wit := fun y =>
    match y with
    | .here => fun _ h => Bool.noConfusion (h : true = false)
    | .there y' => fun hu _ =>
        weaken_self_npath S (fun _ _ => none) (AvRen.succ_self Av.none)
          (path_to_npath (inv.wit y' hu))
  anch := anchLift inv.anch

/-- Avoiding mode under a further self, avoided or readable. -/
def invNUnderSelf {s : Sig} {Γ : GCtx s} {u a : Av s} {Θ : GCl s} {G : Ctx s} {Δ : SCl s}
    (inv : InvN Γ u a Θ G Δ) (X : GTy (s,x)) (S : Ty (s,x)) (a' : Av (s,x))
    (ha : ∀ y, a' (.there y) = a y)
    (w : a' .here = false → NPath (G.consSelf S) Δ.lift a' (.var .here) X.erase) :
    InvN (Γ.consSelf X) u.lift a' Θ.lift (G.consSelf S) Δ.lift where
  wit := fun y =>
    match y with
    | .here => fun _ h => w h
    | .there y' => fun hu h =>
        weaken_self_npath S (fun _ _ => none) (fun z hz => (ha z).trans hz)
          (inv.wit y' hu ((ha y').symm.trans h))
  anch := anchLift inv.anch

/-- Avoiding mode under a readable parameter at the erased declaration. -/
def invNParam {s : Sig} {Γ : GCtx s} {u a : Av s} {Θ : GCl s} {G : Ctx s} {Δ : SCl s}
    (inv : InvN Γ u a Θ G Δ) (X : GTy s) (S : Ty s) (hX : X.erase = S) :
    InvN (Γ.cons X) u.lift a.lift Θ.lift (G.cons S) Δ.lift where
  wit := fun y =>
    match y with
    | .here => fun _ _ =>
        nretype (show S.weaken = X.erase.weaken by rw [hX]) (.var rfl rfl)
    | .there y' => fun hu h =>
        weaken_npath S (fun _ _ => none) (AvRen.succ_lift a) (inv.wit y' hu h)
  anch := anchLift inv.anch

end CovProof

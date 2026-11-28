import Coercions.CoPDot.Separation.PinnedPDot.Store.Binding

/-!
# Typed renaming for the six judgments

Probe 1 proved typed renaming for path evidence and coercions over a fragment.  This is the same
contract and the same theorem for the full rules of probe 2, all six judgments, by one mutual
recursion.  It is proved before substitution and does not refer to it.

`RenTyped ρ J₁ Γ₁ J₂ Γ₂`: (R1) the type of `ρ y` in `Γ₂` is the renamed type of `y`; (R2) `ρ` sends
`J₁` into `J₂`.  `RenTyped.lift` and `RenTyped.liftSelf` are the contract under an ordinary binder
and under a self binder.

In the definition judgments the index path is renamed with the definition.  `D-New` keeps its
tightness premise (`tight_mu_rename`) and renames the typed opened premise, which
`ADefs.esubst_one_rename` identifies with the opening of the renamed stored body.  `D-Cons` keeps
its label premise (`Defs.hasnt_rename`).  Value and definition typing stay exact.
-/

namespace PinnedPDot.Store

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open CoPDotProbe (PRel Conv)
open PinnedPDot.Ann

/-- The contract of a renaming from `(J₁; Γ₁)` to `(J₂; Γ₂)`. -/
structure RenTyped {s₁ s₂ : Sig} (ρ : Rename s₁ s₂) (J₁ : PRel s₁) (Γ₁ : Ctx s₁)
    (J₂ : PRel s₂) (Γ₂ : Ctx s₂) : Prop where
  /-- (R1) -/
  var : ∀ y : BVar s₁ .var, Γ₂.lookup (ρ.var y) = (Γ₁.lookup y).rename ρ
  /-- (R2) -/
  rel : ∀ p q, J₁ p q → J₂ (p.rename ρ) (q.rename ρ)

namespace RenTyped

/-- The contract under an ordinary binder. -/
theorem lift {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {J₁ : PRel s₁} {Γ₁ : Ctx s₁} {J₂ : PRel s₂}
    {Γ₂ : Ctx s₂} (h : RenTyped ρ J₁ Γ₁ J₂ Γ₂) (S : Ty s₁) :
    RenTyped ρ.lift J₁.lift (Γ₁.cons S) J₂.lift (Γ₂.cons (S.rename ρ)) where
  var := by
    intro y
    cases y with
    | here =>
        show (S.rename ρ).weaken = S.weaken.rename ρ.lift
        exact (Ty.weaken_rename_lift S ρ).symm
    | there y =>
        show (Γ₂.lookup (ρ.var y)).weaken = (Γ₁.lookup y).weaken.rename ρ.lift
        rw [h.var y, Ty.weaken_rename_lift]
  rel := PRel.lift_rename h.rel

/-- The contract under a self binder. -/
theorem liftSelf {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {J₁ : PRel s₁} {Γ₁ : Ctx s₁} {J₂ : PRel s₂}
    {Γ₂ : Ctx s₂} (h : RenTyped ρ J₁ Γ₁ J₂ Γ₂) (T : Ty (s₁,x)) :
    RenTyped ρ.lift J₁.lift (Γ₁.consSelf T) J₂.lift (Γ₂.consSelf (T.rename ρ.lift)) where
  var := by
    intro y
    cases y with
    | here => rfl
    | there y =>
        show (Γ₂.lookup (ρ.var y)).weaken = (Γ₁.lookup y).weaken.rename ρ.lift
        rw [h.var y, Ty.weaken_rename_lift]
  rel := PRel.lift_rename h.rel

/-- Weakening past an ordinary binder, into a relation that contains the lift. -/
theorem succ {s : Sig} {J : PRel s} {J' : PRel (s,x)} (hJ : ∀ p q, J.lift p q → J' p q)
    (Γ : Ctx s) (S : Ty s) : RenTyped Rename.succ J Γ J' (Γ.cons S) where
  var := fun _ => rfl
  rel := fun _ _ h => hJ _ _ (.weaken h)

end RenTyped

mutual
theorem _root_.PinnedPDot.Ann.PTy.rename {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {J₁ : PRel s₁} {Γ₁ : Ctx s₁} {J₂ : PRel s₂}
    {Γ₂ : Ctx s₂} (hρ : RenTyped ρ J₁ Γ₁ J₂ Γ₂) {P : PEv s₁} {T : Ty s₁} (h : PTy J₁ Γ₁ P T) :
    PTy J₂ Γ₂ (P.rename ρ) (T.rename ρ) := by
  match h with
  | .var (y := y) =>
      rw [← hρ.var y]
      exact .var
  | .sel hP => exact .sel (hP.rename hρ)
  | .fldI hQ hq => exact .fldI (hQ.rename hρ) (by rw [PEv.path_rename, hq]; rfl)
  | .sngl hP hQ hq => exact .sngl (hP.rename hρ) (hQ.rename hρ) (by rw [PEv.path_rename, hq])
  | .selS hP hQ hq =>
      exact .selS (hP.rename hρ) (hQ.rename hρ) (by rw [PEv.path_rename, hq]; rfl)
  | .fold hP =>
      have h' := hP.rename hρ
      rw [Ty.substPath_rename, ← PEv.path_rename] at h'
      exact .fold h'
  | .unfold hP =>
      have h' := PTy.unfold (hP.rename hρ)
      rw [PEv.path_rename] at h'
      rw [Ty.substPath_rename]
      exact h'
  | .both hP hQ hq =>
      exact .both (hP.rename hρ) (hQ.rename hρ) (by rw [PEv.path_rename, PEv.path_rename, hq])
  | .cast hP hc => exact .cast (hP.rename hρ) (hc.rename hρ)
  | .conv hP hc => exact .conv (hP.rename hρ) (hc.rename ρ hρ.rel)
theorem _root_.PinnedPDot.Ann.CTy.rename {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {J₁ : PRel s₁} {Γ₁ : Ctx s₁} {J₂ : PRel s₂}
    {Γ₂ : Ctx s₂} (hρ : RenTyped ρ J₁ Γ₁ J₂ Γ₂) {c : Co s₁} {S T : Ty s₁}
    (h : CTy J₁ Γ₁ c S T) : CTy J₂ Γ₂ (c.rename ρ) (S.rename ρ) (T.rename ρ) := by
  match h with
  | .id => exact .id
  | .top => exact .top
  | .bot => exact .bot
  | .seq hc hd => exact .seq (hc.rename hρ) (hd.rename hρ)
  | .p1 => exact .p1
  | .p2 => exact .p2
  | .pair hc hd => exact .pair (hc.rename hρ) (hd.rename hρ)
  | .fld hc => exact .fld (hc.rename hρ)
  | .typ hc hd => exact .typ (hc.rename hρ) (hd.rename hρ)
  | .all hc hd => exact .all (hc.rename hρ) (hd.rename (hρ.lift _))
  | .dn hR =>
      have h' := CTy.dn (hR.rename hρ)
      rw [PEv.path_rename] at h'
      exact h'
  | .up hR =>
      have h' := CTy.up (hR.rename hρ)
      rw [PEv.path_rename] at h'
      exact h'
  | .rp (H := H) hP hQ hq =>
      have h' := CTy.rp (H := H.rename ρ.lift) (hP.rename hρ) (hQ.rename hρ)
        (by rw [PEv.path_rename, hq])
      rw [PEv.path_rename] at h'
      rw [Ty.substPath_rename, Ty.substPath_rename]
      exact h'
  | .rq (H := H) hP hQ hq =>
      have h' := CTy.rq (H := H.rename ρ.lift) (hP.rename hρ) (hQ.rename hρ)
        (by rw [PEv.path_rename, hq])
      rw [PEv.path_rename] at h'
      rw [Ty.substPath_rename, Ty.substPath_rename]
      exact h'
  | .conv hc hS hT => exact .conv (hc.rename hρ) (hS.rename ρ hρ.rel) (hT.rename ρ hρ.rel)
theorem _root_.PinnedPDot.Ann.TTy.rename {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {J₁ : PRel s₁} {Γ₁ : Ctx s₁} {J₂ : PRel s₂}
    {Γ₂ : Ctx s₂} (hρ : RenTyped ρ J₁ Γ₁ J₂ Γ₂) {t : ATm s₁} {T : Ty s₁} (h : TTy J₁ Γ₁ t T) :
    TTy J₂ Γ₂ (t.rename ρ) (T.rename ρ) := by
  match h with
  | .path hP hp => exact .path (hP.rename hρ) (by rw [PEv.path_rename, hp])
  | .app hP hp hQ hq =>
      have h' := TTy.app (hP.rename hρ) (by rw [PEv.path_rename, hp]) (hQ.rename hρ)
        (by rw [PEv.path_rename, hq])
      rw [Ty.substPath_rename]
      exact h'
  | .lett ht hu =>
      have hu' := hu.rename (hρ.lift _)
      rw [Ty.weaken_rename_lift] at hu'
      exact .lett (ht.rename hρ) hu'
  | .val hv hc => exact .val (hv.rename hρ) (hc.rename hρ)
  | .cast ht hc => exact .cast (ht.rename hρ) (hc.rename hρ)
theorem _root_.PinnedPDot.Ann.VTy.rename {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {J₁ : PRel s₁} {Γ₁ : Ctx s₁} {J₂ : PRel s₂}
    {Γ₂ : Ctx s₂} (hρ : RenTyped ρ J₁ Γ₁ J₂ Γ₂) {v : AVal s₁} {T : Ty s₁} (h : VTy J₁ Γ₁ v T) :
    VTy J₂ Γ₂ (v.rename ρ) (T.rename ρ) := by
  match h with
  | .lam ht => exact .lam (ht.rename (hρ.lift _))
  | .new hds => exact .new (hds.rename (hρ.liftSelf _))
theorem _root_.PinnedPDot.Ann.DTy.rename {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {J₁ : PRel s₁} {Γ₁ : Ctx s₁} {J₂ : PRel s₂}
    {Γ₂ : Ctx s₂} (hρ : RenTyped ρ J₁ Γ₁ J₂ Γ₂) {r : Path s₁} {d : ADef s₁} {D : Dec s₁}
    (h : DTy J₁ Γ₁ r d D) : DTy J₂ Γ₂ (r.rename ρ) (d.rename ρ) (D.rename ρ) := by
  match h with
  | .typ => exact .typ
  | .lam hv hc => exact .lam (hv.rename hρ) (hc.rename hρ)
  | .new ht hP hp hds =>
      -- the typed opened premise, renamed, is the opening of the renamed stored body
      have hds' := hds.rename hρ
      rw [ADefs.esubst_one_rename, Ty.substPath_rename] at hds'
      exact .new (tight_mu_rename ht ρ) (hP.rename hρ) (by rw [PEv.path_rename, hp]; rfl) hds'
  | .path hQ hq => exact .path (hQ.rename hρ) (by rw [PEv.path_rename, hq])
theorem _root_.PinnedPDot.Ann.DsTy.rename {s₁ s₂ : Sig} {ρ : Rename s₁ s₂} {J₁ : PRel s₁} {Γ₁ : Ctx s₁} {J₂ : PRel s₂}
    {Γ₂ : Ctx s₂} (hρ : RenTyped ρ J₁ Γ₁ J₂ Γ₂) {r : Path s₁} {ds : ADefs s₁} {T : Ty s₁}
    (h : DsTy J₁ Γ₁ r ds T) : DsTy J₂ Γ₂ (r.rename ρ) (ds.rename ρ) (T.rename ρ) := by
  match h with
  | .one hd => exact .one (hd.rename hρ)
  | .cons hds hd hn =>
      refine .cons (hds.rename hρ) (hd.rename hρ) ?_
      rw [ADefs.erase_rename, ADef.erase_rename, Def.label_rename]
      exact Defs.hasnt_rename hn ρ
end

/-! ## Weakening past an ordinary binder -/

theorem _root_.PinnedPDot.Ann.PTy.weaken {s : Sig} {J : PRel s} {J' : PRel (s,x)} (hJ : ∀ p q, J.lift p q → J' p q)
    {Γ : Ctx s} {P : PEv s} {T : Ty s} (S : Ty s) (h : PTy J Γ P T) :
    PTy J' (Γ.cons S) P.weaken T.weaken :=
  h.rename (RenTyped.succ hJ Γ S)

theorem _root_.PinnedPDot.Ann.CTy.weaken {s : Sig} {J : PRel s} {J' : PRel (s,x)} (hJ : ∀ p q, J.lift p q → J' p q)
    {Γ : Ctx s} {c : Co s} {T U : Ty s} (S : Ty s) (h : CTy J Γ c T U) :
    CTy J' (Γ.cons S) c.weaken T.weaken U.weaken :=
  h.rename (RenTyped.succ hJ Γ S)

theorem _root_.PinnedPDot.Ann.VTy.weaken {s : Sig} {J : PRel s} {J' : PRel (s,x)} (hJ : ∀ p q, J.lift p q → J' p q)
    {Γ : Ctx s} {v : AVal s} {T : Ty s} (S : Ty s) (h : VTy J Γ v T) :
    VTy J' (Γ.cons S) (v.rename Rename.succ) T.weaken :=
  h.rename (RenTyped.succ hJ Γ S)

end PinnedPDot.Store

import CoPDotEval.CoInv

/-!
# Seal tables and backed claims (GDOT-4; anchors at paths since GDOT-13)

A **seal** is attached to one type member of one **anchor**: the claimed bounds `L`, `U` of the
member and two coercions, `c : L <: V` and `d : V <: U`, where `V` is the member's definition in
the context.  A **seal table** gives, for a path and a label, at most one seal.

*Changed for GDOT-13.*  The key of the table was a root variable.  It is now a path.  The table
itself does not say which paths may be keys: the invariant `SealInv` (`Backed.lean`) asks every
key to be a literal location, `Loc Γ l (.mu R)`, so an alias of an object is not a second key for
it.  A path that is not a key has no seal of its own; it reaches the seal of a location through
lookup and alias conversion (`Views.lean`, `Eval.lean`).

`strengthen`: the path of the smaller scope that weakens to a given path, when its root is not the
bound variable.  `Ξ.lift`: under a binder no path rooted at the bound variable has a seal, and the
seals of the others are weakened.

**Backed claims.**  The static rules `P-Sld` and `C-DnS` have no premise: a sealed claim
`sld p A L U` and a suspended injection `dnS p A L` carry their types.  `P.Backed Ξ` and
`c.Backed Ξ` say that every such claim is at a path that the table seals at that label, with the
carried bounds.  Under a binder the claims are checked in the lifted table, so no claim is at a
path rooted at the bound variable: the body of an `all` or of a `mu` cannot read a seal of its
own argument or self.
-/

namespace CoPDotEval

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotAnn (PEv Co)

/-- The seal of one type member. -/
structure MemSeal (s : Sig) where
  L : Ty s
  U : Ty s
  c : Co s
  d : Co s

def MemSeal.rename (m : MemSeal s₁) (ρ : Rename s₁ s₂) : MemSeal s₂ :=
  ⟨m.L.rename ρ, m.U.rename ρ, m.c.rename ρ, m.d.rename ρ⟩

/-- A seal table: for an anchor path and a label, at most one seal (GDOT-13: the key is a path). -/
def SealTab (s : Sig) : Type := Path s → Label → Option (MemSeal s)

/-- The table with no seal. -/
def SealTab.empty : SealTab s := fun _ _ => none

/-- The path of the smaller scope that weakens to `l`; none when `l` is rooted at the bound
variable (GDOT-13). -/
def strengthen : Path (s,x) → Option (Path s)
  | .var .here => none
  | .var (.there y) => some (.var y)
  | .sel p a => (strengthen p).map (·.sel a)

theorem strengthen_weaken : ∀ l : Path s, strengthen (l.rename (Rename.succ (k := .var))) = some l
  | .var _ => rfl
  | .sel p a => by
      show (strengthen (p.rename Rename.succ)).map (·.sel a) = _
      rw [strengthen_weaken p]
      rfl

theorem strengthen_some : ∀ {l : Path (s,x)} {l₀ : Path s}, strengthen l = some l₀ →
    l = l₀.rename (Rename.succ (k := .var))
  | .var .here, _, h => nomatch h
  | .var (.there _), _, h => by
      cases h
      rfl
  | .sel p a, l₀, h => by
      have h' : (strengthen p).map (·.sel a) = some l₀ := h
      cases hp : strengthen p with
      | none => rw [hp] at h'; cases h'
      | some p₀ =>
          rw [hp] at h'
          cases h'
          show Path.sel p a = Path.sel (p₀.rename Rename.succ) a
          rw [strengthen_some hp]

/-- A path has no strengthening exactly when its root is the bound variable. -/
theorem strengthen_none : ∀ {l : Path (s,x)}, strengthen l = none ↔ l.root = .here
  | .var .here => ⟨fun _ => rfl, fun _ => rfl⟩
  | .var (.there _) => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .sel p a => by
      have ih := strengthen_none (l := p)
      constructor
      · intro h
        have h' : (strengthen p).map (·.sel a) = none := h
        cases hp : strengthen p with
        | none => exact ih.mp hp
        | some p₀ => rw [hp] at h'; cases h'
      · intro h
        show (strengthen p).map (·.sel a) = none
        rw [ih.mpr h]
        rfl

/-- Under a binder (GDOT-13: by strengthening of the key). -/
def SealTab.lift (Ξ : SealTab s) : SealTab (s,x) := fun l A =>
  (strengthen l).bind fun l₀ => (Ξ l₀ A).map fun m => m.rename Rename.succ

end CoPDotEval

namespace CoPDotAnn

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotEval (SealTab MemSeal)

mutual
/-- Every sealed claim in the evidence is backed by the table. -/
def PEv.Backed : PEv s → SealTab s → Prop
  | .var _, _ => True
  | .sel P _, Ξ => PEv.Backed P Ξ
  | .fldI _ _ Q, Ξ => PEv.Backed Q Ξ
  | .sngl P Q, Ξ => PEv.Backed P Ξ ∧ PEv.Backed Q Ξ
  | .selS P _ Q, Ξ => PEv.Backed P Ξ ∧ PEv.Backed Q Ξ
  | .fold _ P, Ξ => PEv.Backed P Ξ
  | .unfold P, Ξ => PEv.Backed P Ξ
  | .both P Q, Ξ => PEv.Backed P Ξ ∧ PEv.Backed Q Ξ
  | .cast P c, Ξ => PEv.Backed P Ξ ∧ Co.Backed c Ξ
  | .sld p A L U, Ξ => ∃ m, Ξ p A = some m ∧ m.L = L ∧ m.U = U
/-- Every sealed claim in the coercion is backed by the table. -/
def Co.Backed : Co s → SealTab s → Prop
  | .id, _ => True
  | .top, _ => True
  | .bot, _ => True
  | .seq c d, Ξ => Co.Backed c Ξ ∧ Co.Backed d Ξ
  | .p1, _ => True
  | .p2, _ => True
  | .pair c d, Ξ => Co.Backed c Ξ ∧ Co.Backed d Ξ
  | .fld _ c, Ξ => Co.Backed c Ξ
  | .typ _ c d, Ξ => Co.Backed c Ξ ∧ Co.Backed d Ξ
  | .all c d, Ξ => Co.Backed c Ξ ∧ Co.Backed d Ξ.lift
  | .dn R _, Ξ => PEv.Backed R Ξ
  | .up R _, Ξ => PEv.Backed R Ξ
  | .rp P Q _, Ξ => PEv.Backed P Ξ ∧ PEv.Backed Q Ξ
  | .rq P Q _, Ξ => PEv.Backed P Ξ ∧ PEv.Backed Q Ξ
  | .mu c, Ξ => Co.Backed c Ξ.lift
  | .dnS p A L, Ξ => ∃ m, Ξ p A = some m ∧ m.L = L
end

end CoPDotAnn

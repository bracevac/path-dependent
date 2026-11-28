import RuleAudit.Erasure

/-!
# The transcribed gDOT syntax (GDOT-67, new)

Definitions only.  The syntax of `coverage-contract.md` 2.2: terms, values, definitions and
definition lists of the pinned gDOT artifact (`theories/Dot/syn/syn.v:35-77`, revision
`203d45ea4be590e9dfca84ed83374494af0a3db4`), restricted to the fragment and written over the
scoped binders of the pinned pDOT syntax.  Types and contexts are the accepted `RuleAudit.GTy`,
`GDec`, `GCtx`; nothing of them is changed.

* `GTm`, `GVl`, `GDm`, `GDms`: `tv`, `tapp`, `tproj`, `tskip`; `vvar`, `vabs`, `vobj`;
  `dtysyn T`, and `dpt p` in three forms (`fn e` for `dpt (pv (vabs e))`, `ob ds` for
  `dpt (pv (vobj ds))`, `pt p` for a path rooted at a variable); lists `[]` and `(l, d) :: ds`,
  the first definition first.  The artifact's one type of labels is the pinned `Label`; no
  condition on the sort of a label is imposed.
* `path2tm` (`syn.v:440-444`), renaming and weakening of the four sorts.
* `GCtx.lookup`: the artifact's `shiftN x T` (`subtyping.v:16-19`), entry by entry, as the pinned
  `Ctx.lookup`.
* `GDms.lookup`, `GDms.hasnt`: `dms_lookup` (`syn.v:487`) and `dms_hasnt`
  (`lr_syn_aux.v:214`).
* `GEq`: the artifact's type equivalence `|- T1 == T2` (`type_eq.v:10-37`) on the fragment: later
  over an intersection and over a recursive type, the congruences, symmetry, transitivity.  The
  artifact's rule for a type member goes through its equivalence of kinds; here it is the one
  rule `tmem` for the two bounds.
* `GCl`: anchor environments, the gDOT-side counterpart of `SCl`, with `cons` and `lift`.  The
  contract writes an anchor environment `Σ`; in Lean text it is `Θ`, since `Σ` is a reserved
  token.
* `GDecl`, `GTree`, `GTrees`: the sealing of an object with the declared bounds of its sealed
  members, as a tree; `flat`, `ganch`, `GTree.anch`: its anchors, defined as the accepted
  `STree.flat` and `claims` are; `GTree.sealed`: some member of the tree is sealed; `erase`: the
  target tree.
-/

namespace Coverage

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit

/-! ## Terms, values, definitions, lists -/

mutual
/-- gDOT terms of the fragment (`syn.v:35-39`). -/
inductive GTm : Sig → Type where
  | tv : GVl s → GTm s                       -- tv v
  | app : GTm s → GTm s → GTm s              -- tapp e₁ e₂
  | proj : GTm s → Label → GTm s             -- tproj e l
  | skip : GTm s → GTm s                     -- tskip e
/-- gDOT values of the fragment (`syn.v:45-49`). -/
inductive GVl : Sig → Type where
  | var : BVar s .var → GVl s                -- vvar x
  | abs : GTm (s,x) → GVl s                  -- vabs e
  | obj : GDms (s,x) → GVl s                 -- vobj ds
/-- gDOT definitions of the fragment (`syn.v:51-54`). -/
inductive GDm : Sig → Type where
  | tysyn : GTy s → GDm s                    -- dtysyn T
  | fn : GTm (s,x) → GDm s                   -- dpt (pv (vabs e))
  | ob : GDms (s,x) → GDm s                  -- dpt (pv (vobj ds))
  | pt : Path s → GDm s                      -- dpt p, p rooted at a variable
/-- gDOT definition lists (`syn.v:83`), the first definition first. -/
inductive GDms : Sig → Type where
  | nil : GDms s                             -- []
  | cons : Label → GDm s → GDms s → GDms s   -- (l, d) :: ds
end

/-- A path as a term (`syn.v:440-444`). -/
def path2tm : Path s → GTm s
  | .var x => .tv (.var x)
  | .sel p l => .proj (path2tm p) l

mutual
def GTm.rename : GTm s₁ → Rename s₁ s₂ → GTm s₂
  | .tv v, ρ => .tv (v.rename ρ)
  | .app e₁ e₂, ρ => .app (e₁.rename ρ) (e₂.rename ρ)
  | .proj e l, ρ => .proj (e.rename ρ) l
  | .skip e, ρ => .skip (e.rename ρ)
def GVl.rename : GVl s₁ → Rename s₁ s₂ → GVl s₂
  | .var x, ρ => .var (ρ.var x)
  | .abs e, ρ => .abs (e.rename ρ.lift)
  | .obj ds, ρ => .obj (ds.rename ρ.lift)
def GDm.rename : GDm s₁ → Rename s₁ s₂ → GDm s₂
  | .tysyn T, ρ => .tysyn (T.rename ρ)
  | .fn e, ρ => .fn (e.rename ρ.lift)
  | .ob ds, ρ => .ob (ds.rename ρ.lift)
  | .pt p, ρ => .pt (p.rename ρ)
def GDms.rename : GDms s₁ → Rename s₁ s₂ → GDms s₂
  | .nil, _ => .nil
  | .cons l d ds, ρ => .cons l (d.rename ρ) (ds.rename ρ)
end

/-- Weakening past one new variable. -/
def GTm.weaken (e : GTm s) : GTm (s,x) := e.rename Rename.succ

/-- The first definition at a label (`dms_lookup`, `syn.v:487`). -/
def GDms.lookup : GDms s → Label → Option (GDm s)
  | .nil, _ => none
  | .cons l' d ds, l => if l = l' then some d else ds.lookup l

/-- No definition at a label (`dms_hasnt`, `lr_syn_aux.v:214`). -/
def GDms.hasnt (ds : GDms s) (l : Label) : Prop := ds.lookup l = none

/-! ## Contexts -/

/-- The declaration of a variable, in the scope of the context: the artifact's `shiftN x T`
(`subtyping.v:16-19`). -/
def _root_.RuleAudit.GCtx.lookup : GCtx s → BVar s .var → GTy s
  | .cons _ T, .here => T.weaken
  | .consSelf _ T, .here => T
  | .cons Γ _, .there y => (Γ.lookup y).weaken
  | .consSelf Γ _, .there y => (Γ.lookup y).weaken

/-! ## Type equivalence -/

/-- The artifact's `|- T1 == T2` (`type_eq.v:10-37`), on the fragment. -/
inductive GEq : {s : Sig} → GTy s → GTy s → Prop where
  | later_and {s : Sig} {T₁ T₂ : GTy s} : GEq (.later (.and T₁ T₂)) (.and (.later T₁) (.later T₂))
  | later_mu {s : Sig} {T : GTy (s,x)} : GEq (.later (.mu T)) (.mu (.later T))
  | top {s : Sig} : GEq (.top : GTy s) .top
  | bot {s : Sig} : GEq (.bot : GTy s) .bot
  | and {s : Sig} {T₁ T₂ U₁ U₂ : GTy s} : GEq T₁ T₂ → GEq U₁ U₂ → GEq (.and T₁ U₁) (.and T₂ U₂)
  | later {s : Sig} {T₁ T₂ : GTy s} : GEq T₁ T₂ → GEq (.later T₁) (.later T₂)
  | all {s : Sig} {S₁ S₂ : GTy s} {T₁ T₂ : GTy (s,x)} :
      GEq S₁ S₂ → GEq T₁ T₂ → GEq (.all S₁ T₁) (.all S₂ T₂)
  | mu {s : Sig} {T₁ T₂ : GTy (s,x)} : GEq T₁ T₂ → GEq (.mu T₁) (.mu T₂)
  | vmem {s : Sig} {l : Label} {T₁ T₂ : GTy s} :
      GEq T₁ T₂ → GEq (.rcd (.trm l T₁)) (.rcd (.trm l T₂))
  | tmem {s : Sig} {l : Label} {L₁ L₂ U₁ U₂ : GTy s} :
      GEq L₁ L₂ → GEq U₁ U₂ → GEq (.rcd (.typ l L₁ U₁)) (.rcd (.typ l L₂ U₂))
  | sel {s : Sig} {p : Path s} {l : Label} : GEq (.sel p l) (.sel p l)
  | sing {s : Sig} {p : Path s} : GEq (.sngl p) (.sngl p)
  | symm {s : Sig} {T₁ T₂ : GTy s} : GEq T₁ T₂ → GEq T₂ T₁
  | trans {s : Sig} {T₁ T₂ T₃ : GTy s} : GEq T₁ T₂ → GEq T₂ T₃ → GEq T₁ T₃

/-! ## Anchor environments -/

/-- An anchor environment: the declared bounds of sealed members, by anchor path and label.  The
gDOT-side counterpart of `SCl`. -/
def GCl (s : Sig) : Type := Path s → Label → Option (GTy s × GTy s)

/-- No anchor. -/
def GCl.empty : GCl s := fun _ _ => none

/-- Under a new variable, with the entries `N` at the paths rooted at it.  The older entries are
kept, weakened, at the weakened paths.  Defined as `SCl.cons` is. -/
def GCl.cons (Θ : GCl s) (N : Path (s,x) → Label → Option (GTy (s,x) × GTy (s,x))) : GCl (s,x) :=
  fun l A =>
    match unweaken l with
    | none => N l A
    | some l₀ => (Θ l₀ A).map (fun b => (b.1.weaken, b.2.weaken))

/-- Under a new variable with no entry. -/
def GCl.lift (Θ : GCl s) : GCl (s,x) := Θ.cons (fun _ _ => none)

/-! ## The sealing of an object, as a tree -/

/-- A sealed member `A`, with its definition `V` and its declared bounds `L`, `U`, in the scope
of the self of its object. -/
structure GDecl (s : Sig) where
  A : Label
  V : GTy s
  L : GTy s
  U : GTy s

mutual
/-- The sealing of an object whose outer scope is `s`: its sealed members, under its self, and
the sealings of the objects stored in it. -/
inductive GTree : Sig → Type where
  | node : List (GDecl (s,x)) → GTrees (s,x) → GTree s
/-- The sealings of the objects stored in an object, by field label. -/
inductive GTrees : Sig → Type where
  | nil : GTrees s
  | cons : GTrees s → Label → GTree s → GTrees s
end

/-- A sealed member with the self of its object replaced by the path `p`. -/
def GDecl.inst (e : GDecl (s,x)) (p : Path s) : GDecl s :=
  ⟨e.A, e.V.substPath p, e.L.substPath p, e.U.substPath p⟩

mutual
/-- The sealed members of the tree, each with the fields that lead to its object, in the scope
of the root self.  Defined as `STree.flat` is. -/
def GTree.flat : GTree s → List (List Label × GDecl (s,x))
  | .node I kids => I.map (fun e => ([], e)) ++ GTrees.flatWith (.var .here) kids
def GTrees.flatWith (p : Path t) : GTrees t → List (List Label × GDecl t)
  | .nil => []
  | .cons ks b K =>
      GTrees.flatWith p ks
        ++ (GTree.flat K).map (fun f => (b :: f.1, GDecl.inst f.2 (p.sel b)))
end

/-- The anchors of a flattened list, under the self of the root: at the path of each sealed
member's object and its label, its declared bounds.  Defined as `claims` is. -/
def ganch : List (List Label × GDecl (s,x)) → Path (s,x) → Label →
    Option (GTy (s,x) × GTy (s,x))
  | [], _, _ => none
  | f :: L, l, A =>
      if fieldPath (.var .here) f.1 = l ∧ f.2.A = A then some (f.2.L, f.2.U) else ganch L l A

/-- **The anchors of an object**, `anch(o)` of the contract, under its self. -/
def GTree.anch (K : GTree s) : Path (s,x) → Label → Option (GTy (s,x) × GTy (s,x)) :=
  ganch K.flat

mutual
/-- Some object of the tree has a sealed member: `κ` of the contract. -/
def GTree.sealed : GTree s → Bool
  | .node I kids => !I.isEmpty || GTrees.sealed kids
def GTrees.sealed : GTrees s → Bool
  | .nil => false
  | .cons ks _ K => GTrees.sealed ks || GTree.sealed K
end

/-- The interface declaration of the target for a sealed member. -/
def GDecl.erase (e : GDecl s) : SDecl s := ⟨e.A, e.V.erase, e.L.erase, e.U.erase⟩

mutual
/-- The interface tree of the target: the erasure of the sealing. -/
def GTree.erase : GTree s → STree s
  | .node I kids => .node (I.map GDecl.erase) (GTrees.erase kids)
def GTrees.erase : GTrees s → STrees s
  | .nil => .nil
  | .cons ks b K => .cons (GTrees.erase ks) b (GTree.erase K)
end

end Coverage

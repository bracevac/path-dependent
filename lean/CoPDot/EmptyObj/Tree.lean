import EmptyObj.Objects

/-!
# Port of `CovOpenProof/Tree.lean` to the candidate judgments (GDOT-78)

**Generated.**  From `namespace EmptyP` to the end, this file is the text of the accepted module
`CovOpenProof/Tree.lean` of GDOT-74 (sha256
b3e533eef5b6ec3e3d8431a6dd89c0a5e8dca1b0ac8399924580834fe2817a3e; the same bytes in the package
`tower/`), from its `namespace` line, with these names replaced everywhere: `STyo`, `SDefo`,
`SDefso`, `SSubo` by `STye`, `SDefe`, `SDefse`, `SSube`; `F1o`, `Memso`, `F1otop` by `F1e`, `Memse`,
`F1etop`; `sincl…` by `esincl…`; the contract names by those of `EmptyObj/Contracts.lean`; `oelab…`
by `eelab…`.  The namespace is `EmptyP`, and `CovOpenProof` is opened for the accepted declarations
that are not ported: the inner contracts and their helpers.  A declaration of this file hides the
accepted one of the same short name.

**Added to the accepted text:** nothing.

Copied comments speak of GDOT-74 and of "the frozen contracts"; here the contracts are those of the
candidate.
-/

namespace EmptyP

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovProof
open CovAnd
open CovOpen
open CovOpenProof
open EmptyQ
open EmptyC


/-- The lower bounds of the sealed members. -/
def jlow {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memse n Γ ud ub ΘO ΘJ ds T I ks) → (G : Ctx t) → (Δ : SCl t) → AnchLe ΘJ Δ →
    ∀ e, e ∈ I.map GDecl.erase → JSub n G Δ e.L e.V
  | .nil, _, _, _ => fun _ h => nomatch h
  | .sealed c₁ _ m _, G, Δ, hJ =>
      memFam (X := fun e : SDecl t => JSub n G Δ e.L e.V) (trJS c₁ G Δ hJ) (jlow m G Δ hJ)
  | .plain _ _ m _, G, Δ, hJ => jlow m G Δ hJ
  | .fn _ _ _ m _, G, Δ, hJ => jlow m G Δ hJ
  | .stored _ _ m _, G, Δ, hJ => jlow m G Δ hJ
  | .pathm _ _ m _, G, Δ, hJ => jlow m G Δ hJ
  | .opened _ _ m _, G, Δ, hJ => jlow m G Δ hJ

/-- The upper bounds of the sealed members. -/
def jup {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memse n Γ ud ub ΘO ΘJ ds T I ks) → (G : Ctx t) → (Δ : SCl t) → AnchLe ΘJ Δ →
    ∀ e, e ∈ I.map GDecl.erase → JSub n G Δ e.V e.U
  | .nil, _, _, _ => fun _ h => nomatch h
  | .sealed _ c₂ m _, G, Δ, hJ =>
      memFam (X := fun e : SDecl t => JSub n G Δ e.V e.U) (trJS c₂ G Δ hJ) (jup m G Δ hJ)
  | .plain _ _ m _, G, Δ, hJ => jup m G Δ hJ
  | .fn _ _ _ m _, G, Δ, hJ => jup m G Δ hJ
  | .stored _ _ m _, G, Δ, hJ => jup m G Δ hJ
  | .pathm _ _ m _, G, Δ, hJ => jup m G Δ hJ
  | .opened _ _ m _, G, Δ, hJ => jup m G Δ hJ

/-- Every declaration names a type member of the image, with the erased definition. -/
theorem sealed_get {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t}
    (m : Memse n Γ ud ub ΘO ΘJ ds T I ks) (D : Defs t)
    (hD : ∀ d, d ∈ m.defs → D.get d.label = some d) :
    ∀ e, e ∈ I.map GDecl.erase → D.get e.A = some (.typ e.A e.V) := by
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  exact hD _ (sealed_def m e₀ he₀)


/-- **The stored objects fit**: the accepted `KidsTy`, relative to the definitions `D` of the
enclosing literal. -/
def kids {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memse n Γ ud ub ΘO ΘJ ds T I ks) → (G : Ctx t) → (Δ : SCl t) → AnchLe ΘJ Δ →
    (D : Defs t) → (∀ d, d ∈ m.defs → D.get d.label = some d) →
    KidsTy n G Δ D (GTrees.erase ks)
  | .nil, _, _, _, _, _ => .nil
  | .sealed _ _ m _, G, Δ, hJ, D, hD =>
      kids m G Δ hJ D (fun d h => hD d (List.mem_cons_of_mem _ h))
  | .plain _ _ m _, G, Δ, hJ, D, hD =>
      kids m G Δ hJ D (fun d h => hD d (List.mem_cons_of_mem _ h))
  | .fn _ _ _ m _, G, Δ, hJ, D, hD =>
      kids m G Δ hJ D (fun d h => hD d (List.mem_cons_of_mem _ h))
  | .pathm _ _ m _, G, Δ, hJ, D, hD =>
      kids m G Δ hJ D (fun d h => hD d (List.mem_cons_of_mem _ h))
  | .opened _ _ m _, G, Δ, hJ, D, hD =>
      kids m G Δ hJ D (fun d h => hD d (List.mem_cons_of_mem _ h))
  | .stored (I' := I') (ks' := ks') m' _ m _, G, Δ, hJ, D, hD =>
      .cons (kids m G Δ hJ D (fun d h => hD d (List.mem_cons_of_mem _ h)))
        (hD _ List.mem_cons_self)
        (.node
          (sealed_get m' (toDefs m'.defs) (fun _ h => get_toDefs (defs_nodup m') h))
          (mems_flat_nodup m')
          (jlow m' _ _ (anchNode hJ (.node I' ks')))
          (jup m' _ _ (anchNode hJ (.node I' ks')))
          (kids m' _ _ (anchNode hJ (.node I' ks')) (toDefs m'.defs)
            (fun _ h => get_toDefs (defs_nodup m') h)))

/-- **The interface tree of an object fits its image.** -/
def treeNode {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {ΘO : GCl (s,x)}
    {Θ : GCl s} {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))}
    {ks : GTrees (s,x)}
    (m : Memse n Γ ud ub ΘO (Θ.cons (GTree.anch (.node I ks))) ds T I ks) (G : Ctx s)
    (Δ : SCl s) (hJ : AnchLe Θ Δ) : TreeTy n G Δ m.prec (toDefs m.defs) m.itree :=
  .node
    (sealed_get m (toDefs m.defs) (fun _ h => get_toDefs (defs_nodup m) h))
    (mems_flat_nodup m)
    (jlow m _ _ (anchNode hJ (.node I ks)))
    (jup m _ _ (anchNode hJ (.node I ks)))
    (kids m _ _ (anchNode hJ (.node I ks)) (toDefs m.defs)
      (fun _ h => get_toDefs (defs_nodup m) h))

end EmptyP

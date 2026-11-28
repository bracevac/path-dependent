import CovAndProof.Objects

/-!
# Ported from `CovProof/Tree.lean` (GDOT-71, new)

Generated.  The declarations of the accepted module `CovProof/Tree.lean` that mention a marked family the
extension replaces, or a declaration ported before, with the names of the families replaced
(`OP`, `OS`, `OSp`, `F1`, `F1top`, `Mems` by `OPa`, `OSa`, `OSpa`, `F1a`, `F1atop`, `Memsa`) and
the names of the contracts and of their inhabitants given the suffix `a`.  The statements and
the proofs are otherwise the accepted text.  The other declarations of that module are used as
they are, from the namespace `CovProof`.

Ported: `jlow`, `jup`, `sealed_get`, `kids`, `treeNode`.
-/



namespace CovAndProof

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovProof
open CovAnd

section
variable {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}

/-- The lower bounds of the sealed members. -/
def jlow {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) → (G : Ctx t) → (Δ : SCl t) → AnchLe ΘJ Δ →
    ∀ e, e ∈ I.map GDecl.erase → JSub n G Δ e.L e.V
  | .nil, _, _, _ => fun _ h => nomatch h
  | .sealed c₁ _ m _, G, Δ, hJ =>
      memFam (X := fun e : SDecl t => JSub n G Δ e.L e.V) (trJS c₁ G Δ hJ) (jlow m G Δ hJ)
  | .plain _ _ m _, G, Δ, hJ => jlow m G Δ hJ
  | .fn _ _ _ m _, G, Δ, hJ => jlow m G Δ hJ
  | .stored _ _ m _, G, Δ, hJ => jlow m G Δ hJ
  | .pathm _ _ m _, G, Δ, hJ => jlow m G Δ hJ

/-- The upper bounds of the sealed members. -/
def jup {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) → (G : Ctx t) → (Δ : SCl t) → AnchLe ΘJ Δ →
    ∀ e, e ∈ I.map GDecl.erase → JSub n G Δ e.V e.U
  | .nil, _, _, _ => fun _ h => nomatch h
  | .sealed _ c₂ m _, G, Δ, hJ =>
      memFam (X := fun e : SDecl t => JSub n G Δ e.V e.U) (trJS c₂ G Δ hJ) (jup m G Δ hJ)
  | .plain _ _ m _, G, Δ, hJ => jup m G Δ hJ
  | .fn _ _ _ m _, G, Δ, hJ => jup m G Δ hJ
  | .stored _ _ m _, G, Δ, hJ => jup m G Δ hJ
  | .pathm _ _ m _, G, Δ, hJ => jup m G Δ hJ

/-- Every declaration names a type member of the image, with the erased definition. -/
theorem sealed_get {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t}
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) (D : Defs t)
    (hD : ∀ d, d ∈ m.defs → D.get d.label = some d) :
    ∀ e, e ∈ I.map GDecl.erase → D.get e.A = some (.typ e.A e.V) := by
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  exact hD _ (sealed_def m e₀ he₀)

end

/-- **The stored objects fit**: the accepted `KidsTy`, relative to the definitions `D` of the
enclosing literal. -/
def kids {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) → (G : Ctx t) → (Δ : SCl t) → AnchLe ΘJ Δ →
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
    (m : Memsa n Γ ud ub ΘO (Θ.cons (GTree.anch (.node I ks))) ds T I ks) (G : Ctx s)
    (Δ : SCl s) (hJ : AnchLe Θ Δ) : TreeTy n G Δ m.prec (toDefs m.defs) m.itree :=
  .node
    (sealed_get m (toDefs m.defs) (fun _ h => get_toDefs (defs_nodup m) h))
    (mems_flat_nodup m)
    (jlow m _ _ (anchNode hJ (.node I ks)))
    (jup m _ _ (anchNode hJ (.node I ks)))
    (kids m _ _ (anchNode hJ (.node I ks)) (toDefs m.defs)
      (fun _ h => get_toDefs (defs_nodup m) h))

end CovAndProof

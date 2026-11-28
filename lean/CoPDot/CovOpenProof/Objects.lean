import CovOpenProof.InnerMems

/-!
# The members of an outer object: labels, tightness, sealings (GDOT-74)

Ported from the accepted `CovAndProof/Objects.lean`: its twelve declarations, stated and proved
again for the member family `CovOpen.Memso`, with the name of the family replaced.  The section
variables of that module are written out in each statement, because the added constructor
`opened` is at a non-empty scope.  **One case is added in each recursion**, for `opened`: an
opened member adds one definition and one precise declaration, as a stored member does, and
**no** sealed member and **no** node of the sealing; its precise declaration is tight by
`idecs_tight` at the child.

Ported: `mems_labels`, `mems_nodup`, `defs_nodup`, `decs_tight`, `prec_tight`, `sealed_def`,
`sealed_label`, `sealed_nodup`, `kids_label`, `kids_nodup`, `mems_flat_nodup`,
`mems_kids_nodup`.
-/

namespace CovOpenProof

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovProof
open CovAnd
open CovOpen

/-! ## Labels -/


theorem mems_labels {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memso n Γ ud ub ΘO ΘJ ds T I ks) → m.defs.map Def.label = glabels ds
  | .nil => rfl
  | .sealed _ _ m _ => congrArg (List.cons _) (mems_labels m)
  | .plain _ _ m _ => congrArg (List.cons _) (mems_labels m)
  | .fn _ _ _ m _ => congrArg (List.cons _) (mems_labels m)
  | .stored _ _ m _ => congrArg (List.cons _) (mems_labels m)
  | .pathm _ _ m _ => congrArg (List.cons _) (mems_labels m)
  | .opened _ _ m _ => congrArg (List.cons _) (mems_labels m)

theorem mems_nodup {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memso n Γ ud ub ΘO ΘJ ds T I ks) → (glabels ds).Nodup
  | .nil => List.nodup_nil
  | .sealed _ _ m h => List.nodup_cons.mpr ⟨hasnt_notin _ _ h, mems_nodup m⟩
  | .plain _ _ m h => List.nodup_cons.mpr ⟨hasnt_notin _ _ h, mems_nodup m⟩
  | .fn _ _ _ m h => List.nodup_cons.mpr ⟨hasnt_notin _ _ h, mems_nodup m⟩
  | .stored _ _ m h => List.nodup_cons.mpr ⟨hasnt_notin _ _ h, mems_nodup m⟩
  | .pathm _ _ m h => List.nodup_cons.mpr ⟨hasnt_notin _ _ h, mems_nodup m⟩
  | .opened _ _ m h => List.nodup_cons.mpr ⟨hasnt_notin _ _ h, mems_nodup m⟩

theorem defs_nodup {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t}
    (m : Memso n Γ ud ub ΘO ΘJ ds T I ks) : (m.defs.map Def.label).Nodup := by
  rw [mems_labels m]
  exact mems_nodup m


/-! ## Tightness of the precise body -/

theorem decs_tight {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memso n Γ ud ub ΘO ΘJ ds T I ks) → ∀ D, D ∈ m.decs → D.tight = true
  | .nil => fun _ h => nomatch h
  | .sealed _ _ m _ => fun D h => by
      cases h with
      | head => exact typ_tight _ _
      | tail _ h' => exact decs_tight m D h'
  | .plain _ _ m _ => fun D h => by
      cases h with
      | head => exact typ_tight _ _
      | tail _ h' => exact decs_tight m D h'
  | .fn _ _ _ m _ => fun D h => by
      cases h with
      | head => rfl
      | tail _ h' => exact decs_tight m D h'
  | .stored m' _ m _ => fun D h => by
      cases h with
      | head => exact andL_tight _ (decs_tight m')
      | tail _ h' => exact decs_tight m D h'
  | .pathm _ _ m _ => fun D h => by
      cases h with
      | head => rfl
      | tail _ h' => exact decs_tight m D h'
  | .opened m' _ m _ => fun D h => by
      cases h with
      | head => exact andL_tight _ (idecs_tight m')
      | tail _ h' => exact decs_tight m D h'

/-- **The precise recursive type of an object is tight.** -/
theorem prec_tight {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)}
    {ΘO ΘJ : GCl (s,x)} {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))}
    {ks : GTrees (s,x)} (m : Memso n Γ ud ub ΘO ΘJ ds T I ks) : (Ty.mu m.prec).tight = true :=
  andL_tight _ (decs_tight m)

/-! ## Sealed members -/


theorem sealed_def {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memso n Γ ud ub ΘO ΘJ ds T I ks) → ∀ e, e ∈ I → Def.typ e.A e.V.erase ∈ m.defs
  | .nil => fun _ h => nomatch h
  | .sealed _ _ m _ => fun e h => by
      cases h with
      | head => exact List.mem_cons_self
      | tail _ h' => exact List.mem_cons_of_mem _ (sealed_def m e h')
  | .plain _ _ m _ => fun e h => List.mem_cons_of_mem _ (sealed_def m e h)
  | .fn _ _ _ m _ => fun e h => List.mem_cons_of_mem _ (sealed_def m e h)
  | .stored _ _ m _ => fun e h => List.mem_cons_of_mem _ (sealed_def m e h)
  | .pathm _ _ m _ => fun e h => List.mem_cons_of_mem _ (sealed_def m e h)
  | .opened _ _ m _ => fun e h => List.mem_cons_of_mem _ (sealed_def m e h)

theorem sealed_label {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memso n Γ ud ub ΘO ΘJ ds T I ks) → ∀ e, e ∈ I → e.A ∈ glabels ds
  | .nil => fun _ h => nomatch h
  | .sealed _ _ m _ => fun e h => by
      cases h with
      | head => exact List.mem_cons_self
      | tail _ h' => exact List.mem_cons_of_mem _ (sealed_label m e h')
  | .plain _ _ m _ => fun e h => List.mem_cons_of_mem _ (sealed_label m e h)
  | .fn _ _ _ m _ => fun e h => List.mem_cons_of_mem _ (sealed_label m e h)
  | .stored _ _ m _ => fun e h => List.mem_cons_of_mem _ (sealed_label m e h)
  | .pathm _ _ m _ => fun e h => List.mem_cons_of_mem _ (sealed_label m e h)
  | .opened _ _ m _ => fun e h => List.mem_cons_of_mem _ (sealed_label m e h)

theorem sealed_nodup {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memso n Γ ud ub ΘO ΘJ ds T I ks) → (I.map (fun e => e.A)).Nodup
  | .nil => List.nodup_nil
  | .sealed _ _ m h =>
      List.nodup_cons.mpr
        ⟨fun hm => by
          obtain ⟨e, he, hA⟩ := List.mem_map.mp hm
          have hl := sealed_label m e he
          have hA' : e.A = _ := hA
          rw [hA'] at hl
          exact hasnt_notin _ _ h hl, sealed_nodup m⟩
  | .plain _ _ m _ => sealed_nodup m
  | .fn _ _ _ m _ => sealed_nodup m
  | .stored _ _ m _ => sealed_nodup m
  | .pathm _ _ m _ => sealed_nodup m
  | .opened _ _ m _ => sealed_nodup m


/-! ## Stored objects -/


theorem kids_label {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memso n Γ ud ub ΘO ΘJ ds T I ks) → ∀ b, b ∈ gfields ks → b ∈ glabels ds
  | .nil => fun _ h => nomatch h
  | .sealed _ _ m _ => fun b h => List.mem_cons_of_mem _ (kids_label m b h)
  | .plain _ _ m _ => fun b h => List.mem_cons_of_mem _ (kids_label m b h)
  | .fn _ _ _ m _ => fun b h => List.mem_cons_of_mem _ (kids_label m b h)
  | .stored _ _ m _ => fun b h => by
      cases h with
      | head => exact List.mem_cons_self
      | tail _ h' => exact List.mem_cons_of_mem _ (kids_label m b h')
  | .pathm _ _ m _ => fun b h => List.mem_cons_of_mem _ (kids_label m b h)
  | .opened _ _ m _ => fun b h => List.mem_cons_of_mem _ (kids_label m b h)

theorem kids_nodup {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memso n Γ ud ub ΘO ΘJ ds T I ks) → (gfields ks).Nodup
  | .nil => List.nodup_nil
  | .sealed _ _ m _ => kids_nodup m
  | .plain _ _ m _ => kids_nodup m
  | .fn _ _ _ m _ => kids_nodup m
  | .stored _ _ m h =>
      List.nodup_cons.mpr ⟨fun hm => hasnt_notin _ _ h (kids_label m _ hm), kids_nodup m⟩
  | .pathm _ _ m _ => kids_nodup m
  | .opened _ _ m _ => kids_nodup m


/-! ## The keys of the interface tree of an object -/


mutual
/-- **The keys of the interface tree of an object are distinct.** -/
theorem mems_flat_nodup {n : Nat}
    {s : Sig} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {ΘO ΘJ : GCl (s,x)}
    {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)} :
    (m : Memso n Γ ud ub ΘO ΘJ ds T I ks) →
    ((STree.flat (.node (I.map GDecl.erase) (GTrees.erase ks))).map fkey).Nodup
  | m =>
      flat_node_nodup _ _ (by rw [erase_labels]; exact sealed_nodup m)
        (flatWith_nodup _ _ (by rw [sfields_erase]; exact kids_nodup m) (mems_kids_nodup m))
theorem mems_kids_nodup {n : Nat}
    {t : Sig} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memso n Γ ud ub ΘO ΘJ ds T I ks) →
    SKidsAll (fun M => (M.flat.map fkey).Nodup) (GTrees.erase ks)
  | .nil => trivial
  | .sealed _ _ m _ => mems_kids_nodup m
  | .plain _ _ m _ => mems_kids_nodup m
  | .fn _ _ _ m _ => mems_kids_nodup m
  | .stored m' _ m _ => ⟨mems_kids_nodup m, mems_flat_nodup m'⟩
  | .pathm _ _ m _ => mems_kids_nodup m
  | .opened _ _ m _ => mems_kids_nodup m
end


end CovOpenProof

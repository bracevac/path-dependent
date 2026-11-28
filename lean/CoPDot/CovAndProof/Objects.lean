import CovAndProof.Modes

/-!
# Ported from `CovProof/Objects.lean` (GDOT-71, new)

Generated.  The declarations of the accepted module `CovProof/Objects.lean` that mention a marked family the
extension replaces, or a declaration ported before, with the names of the families replaced
(`OP`, `OS`, `OSp`, `F1`, `F1top`, `Mems` by `OPa`, `OSa`, `OSpa`, `F1a`, `F1atop`, `Memsa`) and
the names of the contracts and of their inhabitants given the suffix `a`.  The statements and
the proofs are otherwise the accepted text.  The other declarations of that module are used as
they are, from the namespace `CovProof`.

Ported: `mems_labels`, `mems_nodup`, `defs_nodup`, `decs_tight`, `prec_tight`, `sealed_def`, `sealed_label`, `sealed_nodup`, `kids_label`, `kids_nodup`, `mems_flat_nodup`, `mems_kids_nodup`.
-/



namespace CovAndProof

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovProof
open CovAnd

/-! ## Labels -/

section
variable {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}

theorem mems_labels {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) → m.defs.map Def.label = glabels ds
  | .nil => rfl
  | .sealed _ _ m _ => congrArg (List.cons _) (mems_labels m)
  | .plain _ _ m _ => congrArg (List.cons _) (mems_labels m)
  | .fn _ _ _ m _ => congrArg (List.cons _) (mems_labels m)
  | .stored _ _ m _ => congrArg (List.cons _) (mems_labels m)
  | .pathm _ _ m _ => congrArg (List.cons _) (mems_labels m)

theorem mems_nodup {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) → (glabels ds).Nodup
  | .nil => List.nodup_nil
  | .sealed _ _ m h => List.nodup_cons.mpr ⟨hasnt_notin _ _ h, mems_nodup m⟩
  | .plain _ _ m h => List.nodup_cons.mpr ⟨hasnt_notin _ _ h, mems_nodup m⟩
  | .fn _ _ _ m h => List.nodup_cons.mpr ⟨hasnt_notin _ _ h, mems_nodup m⟩
  | .stored _ _ m h => List.nodup_cons.mpr ⟨hasnt_notin _ _ h, mems_nodup m⟩
  | .pathm _ _ m h => List.nodup_cons.mpr ⟨hasnt_notin _ _ h, mems_nodup m⟩

theorem defs_nodup {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t}
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) : (m.defs.map Def.label).Nodup := by
  rw [mems_labels m]
  exact mems_nodup m

end

/-! ## Tightness of the precise body -/

theorem decs_tight {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) → ∀ D, D ∈ m.decs → D.tight = true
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

/-- **The precise recursive type of an object is tight.** -/
theorem prec_tight {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)}
    {ΘO ΘJ : GCl (s,x)} {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))}
    {ks : GTrees (s,x)} (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) : (Ty.mu m.prec).tight = true :=
  andL_tight _ (decs_tight m)

/-! ## Sealed members -/

section
variable {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}

theorem sealed_def {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) → ∀ e, e ∈ I → Def.typ e.A e.V.erase ∈ m.defs
  | .nil => fun _ h => nomatch h
  | .sealed _ _ m _ => fun e h => by
      cases h with
      | head => exact List.mem_cons_self
      | tail _ h' => exact List.mem_cons_of_mem _ (sealed_def m e h')
  | .plain _ _ m _ => fun e h => List.mem_cons_of_mem _ (sealed_def m e h)
  | .fn _ _ _ m _ => fun e h => List.mem_cons_of_mem _ (sealed_def m e h)
  | .stored _ _ m _ => fun e h => List.mem_cons_of_mem _ (sealed_def m e h)
  | .pathm _ _ m _ => fun e h => List.mem_cons_of_mem _ (sealed_def m e h)

theorem sealed_label {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) → ∀ e, e ∈ I → e.A ∈ glabels ds
  | .nil => fun _ h => nomatch h
  | .sealed _ _ m _ => fun e h => by
      cases h with
      | head => exact List.mem_cons_self
      | tail _ h' => exact List.mem_cons_of_mem _ (sealed_label m e h')
  | .plain _ _ m _ => fun e h => List.mem_cons_of_mem _ (sealed_label m e h)
  | .fn _ _ _ m _ => fun e h => List.mem_cons_of_mem _ (sealed_label m e h)
  | .stored _ _ m _ => fun e h => List.mem_cons_of_mem _ (sealed_label m e h)
  | .pathm _ _ m _ => fun e h => List.mem_cons_of_mem _ (sealed_label m e h)

theorem sealed_nodup {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) → (I.map (fun e => e.A)).Nodup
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

end

/-! ## Stored objects -/

section
variable {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}

theorem kids_label {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) → ∀ b, b ∈ gfields ks → b ∈ glabels ds
  | .nil => fun _ h => nomatch h
  | .sealed _ _ m _ => fun b h => List.mem_cons_of_mem _ (kids_label m b h)
  | .plain _ _ m _ => fun b h => List.mem_cons_of_mem _ (kids_label m b h)
  | .fn _ _ _ m _ => fun b h => List.mem_cons_of_mem _ (kids_label m b h)
  | .stored _ _ m _ => fun b h => by
      cases h with
      | head => exact List.mem_cons_self
      | tail _ h' => exact List.mem_cons_of_mem _ (kids_label m b h')
  | .pathm _ _ m _ => fun b h => List.mem_cons_of_mem _ (kids_label m b h)

theorem kids_nodup {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) → (gfields ks).Nodup
  | .nil => List.nodup_nil
  | .sealed _ _ m _ => kids_nodup m
  | .plain _ _ m _ => kids_nodup m
  | .fn _ _ _ m _ => kids_nodup m
  | .stored _ _ m h =>
      List.nodup_cons.mpr ⟨fun hm => hasnt_notin _ _ h (kids_label m _ hm), kids_nodup m⟩
  | .pathm _ _ m _ => kids_nodup m

end

/-! ## The keys of the interface tree of an object -/

section
variable {n : Nat}

mutual
/-- **The keys of the interface tree of an object are distinct.** -/
theorem mems_flat_nodup {s : Sig} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {ΘO ΘJ : GCl (s,x)}
    {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)} :
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) →
    ((STree.flat (.node (I.map GDecl.erase) (GTrees.erase ks))).map fkey).Nodup
  | m =>
      flat_node_nodup _ _ (by rw [erase_labels]; exact sealed_nodup m)
        (flatWith_nodup _ _ (by rw [sfields_erase]; exact kids_nodup m) (mems_kids_nodup m))
theorem mems_kids_nodup {t : Sig} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) →
    SKidsAll (fun M => (M.flat.map fkey).Nodup) (GTrees.erase ks)
  | .nil => trivial
  | .sealed _ _ m _ => mems_kids_nodup m
  | .plain _ _ m _ => mems_kids_nodup m
  | .fn _ _ _ m _ => mems_kids_nodup m
  | .stored m' _ m _ => ⟨mems_kids_nodup m, mems_flat_nodup m'⟩
  | .pathm _ _ m _ => mems_kids_nodup m
end

end

end CovAndProof

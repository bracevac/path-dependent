import CovProof.Lists

/-!
# The definitions of an object: labels, sealed members, tightness, keys (GDOT-68, new)

Facts about a derivation of the object discipline `Mems`, by recursion on it.  No contract is
proved in this module.

* `glabels`, `hasnt_notin`, `mems_labels`, `mems_nodup`, `defs_nodup`: the labels of the image
  definitions are the labels of the gDOT list, and they are distinct.
* `decs_tight`, `prec_tight`: the precise body is tight, in the sense of the pinned `Ty.tight`.
* `sealed_def`, `sealed_label`, `sealed_nodup`: a sealed member is a type definition of the
  image, with the erased definition; the labels of the sealed members are distinct.
* `gfields`, `kids_label`, `kids_nodup`: the fields of the stored objects are labels of the
  list and are distinct.
* `sfields`, `SKidsAll`, `flatWith_key_head`, `flatWith_nodup`, `flat_node_nodup`: the keys of a
  flattened interface tree are distinct when the labels of each node and the fields of its
  children are.
* `mems_flat_nodup`: **the keys of the interface tree of an object are distinct.**
-/

namespace CovProof

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage

/-! ## Labels -/

/-- The labels of a gDOT definition list, in order. -/
def glabels : GDms t → List Label
  | .nil => []
  | .cons l _ ds => l :: glabels ds

theorem hasnt_notin : ∀ {t : Sig} (ds : GDms t) (l : Label), ds.hasnt l → l ∉ glabels ds
  | _, .nil, _, _ => fun h => nomatch h
  | _, .cons l' d ds, l, h => by
      have h' : (if l = l' then some d else ds.lookup l) = none := h
      by_cases e : l = l'
      · rw [if_pos e] at h'
        cases h'
      · rw [if_neg e] at h'
        intro hm
        cases hm with
        | head => exact e rfl
        | tail _ hm' => exact hasnt_notin ds l h' hm'

section
variable {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}

theorem mems_labels {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) → m.defs.map Def.label = glabels ds
  | .nil => rfl
  | .sealed _ _ m _ => congrArg (List.cons _) (mems_labels m)
  | .plain _ _ m _ => congrArg (List.cons _) (mems_labels m)
  | .fn _ _ _ m _ => congrArg (List.cons _) (mems_labels m)
  | .stored _ _ m _ => congrArg (List.cons _) (mems_labels m)
  | .pathm _ _ m _ => congrArg (List.cons _) (mems_labels m)

theorem mems_nodup {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) → (glabels ds).Nodup
  | .nil => List.nodup_nil
  | .sealed _ _ m h => List.nodup_cons.mpr ⟨hasnt_notin _ _ h, mems_nodup m⟩
  | .plain _ _ m h => List.nodup_cons.mpr ⟨hasnt_notin _ _ h, mems_nodup m⟩
  | .fn _ _ _ m h => List.nodup_cons.mpr ⟨hasnt_notin _ _ h, mems_nodup m⟩
  | .stored _ _ m h => List.nodup_cons.mpr ⟨hasnt_notin _ _ h, mems_nodup m⟩
  | .pathm _ _ m h => List.nodup_cons.mpr ⟨hasnt_notin _ _ h, mems_nodup m⟩

theorem defs_nodup {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t}
    (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) : (m.defs.map Def.label).Nodup := by
  rw [mems_labels m]
  exact mems_nodup m

end

/-! ## Tightness of the precise body -/

theorem foldl_tight : ∀ {t : Sig} (Ds : List (Dec t)) (T₀ : Ty t), T₀.tight = true →
    (∀ D, D ∈ Ds → D.tight = true) →
    (Ds.foldl (fun T D => Ty.and T (.rcd D)) T₀).tight = true
  | _, [], _, h, _ => h
  | _, D :: Ds, T₀, h, hD =>
      foldl_tight Ds (.and T₀ (.rcd D))
        (by
          show (T₀.tight && D.tight) = true
          rw [h, hD D List.mem_cons_self]
          rfl)
        (fun D' h' => hD D' (List.mem_cons_of_mem _ h'))

theorem andL_tight {t : Sig} : ∀ (Ds : List (Dec t)), (∀ D, D ∈ Ds → D.tight = true) →
    (andL Ds).tight = true
  | [], _ => rfl
  | D :: Ds, hD =>
      foldl_tight Ds (.rcd D) (hD D List.mem_cons_self)
        (fun D' h' => hD D' (List.mem_cons_of_mem _ h'))

theorem typ_tight {t : Sig} (A : Label) (V : Ty t) : (Dec.typ A V V).tight = true :=
  decide_eq_true rfl

theorem decs_tight {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) → ∀ D, D ∈ m.decs → D.tight = true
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
    {ks : GTrees (s,x)} (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) : (Ty.mu m.prec).tight = true :=
  andL_tight _ (decs_tight m)

/-! ## Sealed members -/

section
variable {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}

theorem sealed_def {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) → ∀ e, e ∈ I → Def.typ e.A e.V.erase ∈ m.defs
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
    (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) → ∀ e, e ∈ I → e.A ∈ glabels ds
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
    (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) → (I.map (fun e => e.A)).Nodup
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

/-- The fields of the stored objects of a sealing. -/
def gfields : GTrees t → List Label
  | .nil => []
  | .cons ks b _ => b :: gfields ks

/-- The fields of the children of an interface tree. -/
def sfields : STrees t → List Label
  | .nil => []
  | .cons ks b _ => b :: sfields ks

theorem sfields_erase : ∀ {t : Sig} (ks : GTrees t), sfields (GTrees.erase ks) = gfields ks
  | _, .nil => rfl
  | _, .cons ks b _ => congrArg (List.cons b) (sfields_erase ks)

section
variable {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}

theorem kids_label {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) → ∀ b, b ∈ gfields ks → b ∈ glabels ds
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
    (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) → (gfields ks).Nodup
  | .nil => List.nodup_nil
  | .sealed _ _ m _ => kids_nodup m
  | .plain _ _ m _ => kids_nodup m
  | .fn _ _ _ m _ => kids_nodup m
  | .stored _ _ m h =>
      List.nodup_cons.mpr ⟨fun hm => hasnt_notin _ _ h (kids_label m _ hm), kids_nodup m⟩
  | .pathm _ _ m _ => kids_nodup m

end

/-! ## Keys of a flattened interface tree -/

/-- A property of every child. -/
def SKidsAll (P : STree t → Prop) : STrees t → Prop
  | .nil => True
  | .cons ks _ M => SKidsAll P ks ∧ P M

theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) {l : List α}
    (h : l.Nodup) : (l.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun hne e => hne (hf _ _ e)) h)

theorem flatWith_cons {t : Sig} (p : Path t) (ks : STrees t) (b : Label) (M : STree t) :
    STrees.flatWith p (.cons ks b M)
      = STrees.flatWith p ks
        ++ (STree.flat M).map (fun f => (b :: f.1, instDecl f.2 (p.sel b))) := rfl

theorem flatWith_key_head : ∀ {t : Sig} (ks : STrees t) (p : Path t) (k : List Label × Label),
    k ∈ (STrees.flatWith p ks).map fkey → ∃ b fs, k.1 = b :: fs ∧ b ∈ sfields ks
  | _, .nil, _, _, h => nomatch h
  | _, .cons ks b M, p, k, h => by
      rw [flatWith_cons, List.map_append] at h
      rcases List.mem_append.mp h with h₁ | h₂
      · obtain ⟨b', fs, e, hb⟩ := flatWith_key_head ks p k h₁
        exact ⟨b', fs, e, List.mem_cons_of_mem _ hb⟩
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h₂
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hg
        exact ⟨b, f.1, rfl, List.mem_cons_self⟩

theorem flatWith_nodup : ∀ {t : Sig} (ks : STrees t) (p : Path t), (sfields ks).Nodup →
    SKidsAll (fun M => (M.flat.map fkey).Nodup) ks → ((STrees.flatWith p ks).map fkey).Nodup
  | _, .nil, _, _, _ => List.nodup_nil
  | _, .cons ks b M, p, hf, hk => by
      have hf' : b ∉ sfields ks ∧ (sfields ks).Nodup := List.nodup_cons.mp hf
      rw [flatWith_cons, List.map_append]
      refine List.nodup_append.mpr ⟨flatWith_nodup ks p hf'.2 hk.1, ?_, ?_⟩
      · have e : ((STree.flat M).map (fun f => (b :: f.1, instDecl f.2 (p.sel b)))).map fkey
            = ((STree.flat M).map fkey).map (fun k => (b :: k.1, k.2)) := by
          rw [List.map_map, List.map_map]
          rfl
        rw [e]
        exact nodup_map_inj (fun k₁ k₂ h => by
          obtain ⟨a₁, a₂⟩ := k₁
          obtain ⟨c₁, c₂⟩ := k₂
          have h₁ : b :: a₁ = b :: c₁ := congrArg Prod.fst h
          have h₂ : a₂ = c₂ := congrArg Prod.snd h
          rw [List.cons.inj h₁ |>.2, h₂]) hk.2
      · intro k hk₁ k' hk₂ e
        obtain ⟨b', fs, e₁, hb⟩ := flatWith_key_head ks p k hk₁
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hk₂
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hg
        rw [e] at e₁
        have e₂ : b :: f.1 = b' :: fs := e₁
        exact hf'.1 ((List.cons.inj e₂).1 ▸ hb)

theorem flat_node {s : Sig} (I : List (SDecl (s,x))) (ks : STrees (s,x)) :
    STree.flat (.node I ks)
      = I.map (fun e => (([] : List Label), e)) ++ STrees.flatWith (.var .here) ks := rfl

theorem flat_node_nodup {s : Sig} (I : List (SDecl (s,x))) (ks : STrees (s,x))
    (hI : (I.map (fun e => e.A)).Nodup)
    (hk : ((STrees.flatWith (.var .here) ks).map fkey).Nodup) :
    ((STree.flat (.node I ks)).map fkey).Nodup := by
  rw [flat_node, List.map_append]
  refine List.nodup_append.mpr ⟨?_, hk, ?_⟩
  · have e : (I.map (fun e => (([] : List Label), e))).map fkey
        = (I.map (fun e => e.A)).map (fun A => (([] : List Label), A)) := by
      rw [List.map_map, List.map_map]
      rfl
    rw [e]
    exact nodup_map_inj (fun _ _ h => congrArg Prod.snd h) hI
  · intro k hk₁ k' hk₂ e
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hk₁
    obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp hg
    obtain ⟨b, fs, e₁, _⟩ := flatWith_key_head ks _ k' hk₂
    rw [← e] at e₁
    cases e₁

/-! ## The keys of the interface tree of an object -/

section
variable {n : Nat}

theorem erase_labels {t : Sig} (I : List (GDecl t)) :
    (I.map GDecl.erase).map (fun e => e.A) = I.map (fun e => e.A) := by
  rw [List.map_map]
  rfl

mutual
/-- **The keys of the interface tree of an object are distinct.** -/
theorem mems_flat_nodup {s : Sig} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {ΘO ΘJ : GCl (s,x)}
    {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)} :
    (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) →
    ((STree.flat (.node (I.map GDecl.erase) (GTrees.erase ks))).map fkey).Nodup
  | m =>
      flat_node_nodup _ _ (by rw [erase_labels]; exact sealed_nodup m)
        (flatWith_nodup _ _ (by rw [sfields_erase]; exact kids_nodup m) (mems_kids_nodup m))
theorem mems_kids_nodup {t : Sig} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) →
    SKidsAll (fun M => (M.flat.map fkey).Nodup) (GTrees.erase ks)
  | .nil => trivial
  | .sealed _ _ m _ => mems_kids_nodup m
  | .plain _ _ m _ => mems_kids_nodup m
  | .fn _ _ _ m _ => mems_kids_nodup m
  | .stored m' _ m _ => ⟨mems_kids_nodup m, mems_flat_nodup m'⟩
  | .pathm _ _ m _ => mems_kids_nodup m
end

end

end CovProof

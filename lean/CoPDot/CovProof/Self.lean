import CovProof.Tree

/-!
# The self of an object at its declared type (GDOT-68, new)

Step 2 of `coverage-contract.md` 3.2.  No contract is proved in this module.

* `gkids`, `flat_root_mem`, `flatWith_kid_mem`, `flat_kid_mem`: the members of a flattened
  interface tree: the declarations of the root, and those of each child, instantiated at the
  field of the child.
* `selfWit`: **the self of an object has the erasure of its declared type**, in the context
  where it is declared at any type `Tp` and the claim environment has the claims of a
  flattened list `F` with distinct keys.  The hypotheses are: the ordinary relation for the
  premises of the definitions (the self is not read); a typing of the self at each precise
  declaration; the declarations of the object and of its stored objects are in `F`.  Member by
  member: a sealed member by its claim; a plain member, a function and a path from the precise
  declaration and the translated premises; a stored object by the same statement at its own
  self, in the environment extended by the claims of its subtree, then the accepted
  substitution of its field path for its self (`SrcSubst.sb_path` with `ClSub.one_cons`), then
  its subsumption in O⁺.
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
open TermSubst (fieldPath_subst)

/-! ## Members of a flattened tree -/

/-- The stored objects of a sealing, with their fields. -/
def gkids : GTrees t → List (Label × GTree t)
  | .nil => []
  | .cons ks b K => (b, K) :: gkids ks

theorem flat_root_mem {s : Sig} {I : List (GDecl (s,x))} (ks : GTrees (s,x)) {e : GDecl (s,x)}
    (h : e ∈ I) :
    (([] : List Label), e.erase) ∈ (GTree.erase (.node I ks)).flat := by
  show _ ∈ STree.flat (.node (I.map GDecl.erase) (GTrees.erase ks))
  rw [flat_node]
  exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨e.erase, List.mem_map_of_mem h, rfl⟩))

theorem flatWith_kid_mem : ∀ {t : Sig} (ks : GTrees t) (p : Path t) {b : Label} {K : GTree t},
    (b, K) ∈ gkids ks → ∀ f, f ∈ (GTree.erase K).flat →
    (b :: f.1, instDecl f.2 (p.sel b)) ∈ STrees.flatWith p (GTrees.erase ks)
  | _, .nil, _, _, _, h, _, _ => nomatch h
  | _, .cons ks b' K', p, b, K, h, f, hf => by
      show _ ∈ STrees.flatWith p (.cons (GTrees.erase ks) b' (GTree.erase K'))
      rw [flatWith_cons]
      cases h with
      | head => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨f, hf, rfl⟩))
      | tail _ h' => exact List.mem_append.mpr (.inl (flatWith_kid_mem ks p h' f hf))

theorem flat_kid_mem {s : Sig} (I : List (GDecl (s,x))) {ks : GTrees (s,x)} {b : Label}
    {K : GTree (s,x)} (h : (b, K) ∈ gkids ks) {f : List Label × SDecl ((s,x),x)}
    (hf : f ∈ (GTree.erase K).flat) :
    (b :: f.1, instDecl f.2 ((Path.var .here).sel b)) ∈ (GTree.erase (.node I ks)).flat := by
  show _ ∈ STree.flat (.node (I.map GDecl.erase) (GTrees.erase ks))
  rw [flat_node]
  exact List.mem_append.mpr (.inr (flatWith_kid_mem ks _ h f hf))

/-! ## The self at its declared type -/

/-- **Lemma W.**  The self of an object has the erasure of its declared type. -/
def selfWit {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {ΘO ΘJ : GCl (s,x)}
    {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)} :
    (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) → (G : Ctx s) → (Tp : Ty (s,x)) → (Δ : SCl s) →
    (F : List (List Label × SDecl (s,x))) → (F.map fkey).Nodup →
    Inv Γ ud ΘO (G.consSelf Tp) (Δ.cons (claims F)) →
    ((D : Dec (s,x)) → D ∈ m.decs →
      STy (G.consSelf Tp) (Δ.cons (claims F)) (.path (.var .here)) (.rcd D)) →
    (∀ e, e ∈ I → (([] : List Label), e.erase) ∈ F) →
    (∀ b K, (b, K) ∈ gkids ks → ∀ f, f ∈ (GTree.erase K).flat →
      (b :: f.1, instDecl f.2 ((Path.var .here).sel b)) ∈ F) →
    STy (G.consSelf Tp) (Δ.cons (claims F)) (.path (.var .here)) T.erase
  | .nil, _, _, _, _, _, _, _, _, _ => .ty_sub (.ty_var rfl) .subtyp_top
  | .sealed (A := A) (V := V) (L := L) (U := U) _ _ m _, G, Tp, Δ, F, hF, inv, hprec, hI, hK =>
      .ty_and_intro
        (.ty_claim (by
          have hcl := claims_of_mem F hF _ (hI ⟨A, V, L, U⟩ List.mem_cons_self)
          rw [cons_at_new Δ (claims F) A (rfl : unweaken (Path.var .here) = none)]
          exact hcl))
        (selfWit m G Tp Δ F hF inv (fun D h => hprec D (List.mem_cons_of_mem _ h))
          (fun e h => hI e (List.mem_cons_of_mem _ h)) hK)
  | .plain c₁ c₂ m _, G, Tp, Δ, F, hF, inv, hprec, hI, hK =>
      .ty_and_intro
        (.ty_sub (hprec _ List.mem_cons_self)
          (.subtyp_typ (trOS c₁ _ _ inv) (trOS c₂ _ _ inv)))
        (selfWit m G Tp Δ F hF inv (fun D h => hprec D (List.mem_cons_of_mem _ h)) hI hK)
  | .fn _ _ c m _, G, Tp, Δ, F, hF, inv, hprec, hI, hK =>
      .ty_and_intro
        (.ty_rcd_intro (.ty_sub (.ty_new_elim (hprec _ List.mem_cons_self)) (trOS c _ _ inv)))
        (selfWit m G Tp Δ F hF inv (fun D h => hprec D (List.mem_cons_of_mem _ h)) hI hK)
  | .pathm d c m _, G, Tp, Δ, F, hF, inv, hprec, hI, hK =>
      .ty_and_intro
        (.ty_rcd_intro
          (.ty_sngl (.ty_new_elim (hprec _ List.mem_cons_self))
            (.ty_sub (trOP d _ _ inv) (trOS c _ _ inv))))
        (selfWit m G Tp Δ F hF inv (fun D h => hprec D (List.mem_cons_of_mem _ h)) hI hK)
  | .stored (b := b) (T' := T') (I' := I') (ks' := ks') m' c m _, G, Tp, Δ, F, hF, inv, hprec,
      hI, hK =>
      -- the stored object at its own self, with the claims of its subtree
      let w' := selfWit m' (G.consSelf Tp) m'.prec (Δ.cons (claims F))
        (GTree.erase (.node I' ks')).flat (mems_flat_nodup m')
        (invUnderSelf inv (.later T') m'.prec _ ud.self (fun _ h => h)
          (fun h => Bool.noConfusion (h : true = false)) (anchLiftCons inv.anch _))
        (fun D h => .ty_sub (.ty_var rfl) (andLProj m'.decs D h))
        (fun _ h => flat_root_mem ks' h)
        (fun _ _ hk _ hf => flat_kid_mem I' hk hf)
      -- its field path at the opened precise type
      let hp : STy (G.consSelf Tp) (Δ.cons (claims F)) (.path ((Path.var .here).sel b))
          (m'.prec.substPath ((Path.var .here).sel b)) :=
        .ty_rec_elim (.ty_new_elim (hprec _ List.mem_cons_self))
      -- the claims of its subtree are claims at its field path
      have hN : ∀ (l : Path ((s,x),x)) (A : Label) (L U : Ty ((s,x),x)), unweaken l = none →
          claims (GTree.erase (.node I' ks')).flat l A = some (L, U) →
          (Δ.cons (claims F)) (l.subst (PathSubst.one ((Path.var .here).sel b))) A
            = some (L.substPath ((Path.var .here).sel b),
                U.substPath ((Path.var .here).sel b)) := by
        intro l A L U _ hc
        obtain ⟨f, hf, hl, hA, hL, hU⟩ := claims_some_mem _ hc
        have hm := hK b (.node I' ks') List.mem_cons_self f hf
        have hcl := claims_of_mem F hF _ hm
        have e1 : l.subst (PathSubst.one ((Path.var .here).sel b))
            = fieldPath (.var .here) (b :: f.1) := by
          rw [← hl, fieldPath_subst]
          rfl
        rw [e1, cons_at_new Δ (claims F) A (unweaken_fieldPath (b :: f.1) (.var .here) rfl),
          ← hA, ← hL, ← hU]
        exact hcl
      let w : STy (G.consSelf Tp) (Δ.cons (claims F)) (.path ((Path.var .here).sel b))
          (T'.erase.substPath ((Path.var .here).sel b)) :=
        sb_path w' (PathSubst.one ((Path.var .here).sel b)) (CtxSub.one_self hp)
          (ClSub.one_cons _ _ _ hN)
      .ty_and_intro
        (.ty_rcd_intro (trOSpId c _ _ inv (.ty_rec_intro w)))
        (selfWit m G Tp Δ F hF inv (fun D h => hprec D (List.mem_cons_of_mem _ h)) hI
          (fun b' K' hk => hK b' K' (List.mem_cons_of_mem _ hk)))

end CovProof

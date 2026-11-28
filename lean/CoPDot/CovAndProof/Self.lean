import CovAndProof.Tree

/-!
# Ported from `CovProof/Self.lean` (GDOT-71, new)

Generated.  The declarations of the accepted module `CovProof/Self.lean` that mention a marked family the
extension replaces, or a declaration ported before, with the names of the families replaced
(`OP`, `OS`, `OSp`, `F1`, `F1top`, `Mems` by `OPa`, `OSa`, `OSpa`, `F1a`, `F1atop`, `Memsa`) and
the names of the contracts and of their inhabitants given the suffix `a`.  The statements and
the proofs are otherwise the accepted text.  The other declarations of that module are used as
they are, from the namespace `CovProof`.

Ported: `selfWit`.
-/



namespace CovAndProof

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open SrcWeaken
open SrcSubst
open NestedRel (retype)
open TermSubst (fieldPath_subst)
open CovProof
open CovAnd

/-! ## The self at its declared type -/

/-- **Lemma W.**  The self of an object has the erasure of its declared type. -/
def selfWit {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {ΘO ΘJ : GCl (s,x)}
    {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)} :
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) → (G : Ctx s) → (Tp : Ty (s,x)) → (Δ : SCl s) →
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

end CovAndProof

import EmptyObj.Entry

/-!
# Port of `CovOpenProof/Self.lean` to the candidate judgments (GDOT-78)

**Generated.**  From `namespace EmptyP` to the end, this file is the text of the accepted module
`CovOpenProof/Self.lean` of GDOT-74 (sha256
5f67609a630597e65441f7e6e04e0021eac13803a72e1033b1d822a9d01e9963; the same bytes in the package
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
open SrcWeaken
open SrcSubst
open NestedRel (retype)
open TermSubst (fieldPath_subst)
open CovProof
open CovAnd
open CovAndProof (trOP trOS trOSp trOSpId)
open CovOpen
open CovOpenProof
open EmptyQ
open EmptyC

/-! ## The self at its declared type -/

/-- **Lemma W.**  The self of an object has the erasure of its declared type. -/
def selfWit {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {ΘO ΘJ : GCl (s,x)}
    {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)} :
    (m : Memse n Γ ud ub ΘO ΘJ ds T I ks) → (G : Ctx s) → (Tp : Ty (s,x)) → (Δ : SCl s) →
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
  /- The added rule: the member's path at its opened precise body, by the precise evidence; from
  there at its declared body, by W° (`wOuter`); packed, and subsumed in the frozen class O⁺. -/
  | .opened (b := b) (T' := T') m' c m _, G, Tp, Δ, F, hF, inv, hprec, hI, hK =>
      .ty_and_intro
        (.ty_rcd_intro
          (trOSpId c _ _ inv
            (.ty_rec_intro (T := T'.erase)
              (wOuter m' inv (.ty_rec_elim (.ty_new_elim (hprec _ List.mem_cons_self)))))))
        (selfWit m G Tp Δ F hF inv (fun D h => hprec D (List.mem_cons_of_mem _ h)) hI hK)

end EmptyP

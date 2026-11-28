import EmptyObj.Self
import EmptyObj.Witness

/-!
# Port of `CovOpenProof/Terms.lean` to the candidate judgments (GDOT-78)

**Generated.**  From `namespace EmptyP` to the end, this file is the text of the accepted module
`CovOpenProof/Terms.lean` of GDOT-74 (sha256
7e17b0f53a1acc9d05f39006b9cf5912b12e8a091045f481a10487e8b8b95ccd; the same bytes in the package
`tower/`), from its `namespace` line, with these names replaced everywhere: `STyo`, `SDefo`,
`SDefso`, `SSubo` by `STye`, `SDefe`, `SDefse`, `SSube`; `F1o`, `Memso`, `F1otop` by `F1e`, `Memse`,
`F1etop`; `sincl…` by `esincl…`; the contract names by those of `EmptyObj/Contracts.lean`; `oelab…`
by `eelab…`.  The namespace is `EmptyP`, and `CovOpenProof` is opened for the accepted declarations
that are not ported: the inner contracts and their helpers.  A declaration of this file hides the
accepted one of the same short name.

**Added to the accepted text:** one case in `trF1`, for the added rule `objEmpty`: the unchanged
rule `ty_new_pub` at the empty list and the empty interface tree.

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
open RelBounds (open_lift)
open CovProof
open CovAnd
open CovAndProof (trOP trOS trOSp trOSpId)
open CovOpen
open CovOpenProof
open EmptyQ
open EmptyC

/-! ## Accumulating the definitions of a literal -/

theorem decs_ne {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {l : Label}
    {d : GDm t} {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t}
    (m : Memse n Γ ud ub ΘO ΘJ (.cons l d ds) T I ks) : m.decs ≠ [] := by
  cases m <;> intro h <;> cases h

/-- The accumulator of `trDefs`, in the extended target: nothing yet, or the definitions typed
so far.  The accepted `AccOK`, with `SDefse`. -/
def AccOKo {t : Sig} (Gs : Ctx t) (Δs : SCl t) (r : Path t) (ds : Defs t) :
    Option (Ty t) → Type
  | none => PLift (ds = .nil)
  | some T => SDefse Gs Δs r ds T

/-- One more definition.  The accepted `stepOK`, with `SDefe`. -/
def stepOKo {t : Sig} {Gs : Ctx t} {Δs : SCl t} {r : Path t} {ds₀ : Defs t} :
    (o : Option (Ty t)) → AccOKo Gs Δs r ds₀ o → {d : Def t} → {D : Dec t} →
    SDefe Gs Δs r d D → ds₀.get d.label = none →
    AccOKo Gs Δs r (.cons ds₀ d) (some (pushTy o D))
  | none, ⟨e⟩, _, _, sd, _ => by
      subst e
      exact SDefse.ty_defs_one sd
  | some _, h, _, _, sd, hf => SDefse.ty_defs_cons h sd hf

/-- The accumulated definitions of a non-empty object, at its precise body. -/
def accDone {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {l : Label}
    {d : GDm t} {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t}
    (m : Memse n Γ ud ub ΘO ΘJ (.cons l d ds) T I ks) {Gs : Ctx t} {Δs : SCl t} {r : Path t}
    (a : AccOKo Gs Δs r (toDefs m.defs) (accO none m.decs)) :
    SDefse Gs Δs r (toDefs m.defs) (andL m.decs) := by
  have e : accO none m.decs = some (andL m.decs) := by
    cases hD : m.decs with
    | nil => exact absurd hD (decs_ne m)
    | cons D Ds => exact accO_some Ds (.rcd D)
  rw [e] at a
  exact a


/-! ## The parts of the object rules that do not recurse into bodies -/

section
variable {s : Sig} {n : Nat} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {ub : Av (s,x)}
  {ΘO : GCl (s,x)} {l : Label} {d : GDm (s,x)} {ds : GDms (s,x)} {T : GTy (s,x)}
  {I : List (GDecl (s,x))} {ks : GTrees (s,x)}

/-- The relation for the premises of the definitions of a root object: its self is not read. -/
def objInvD (m : Memse n (Γ.consSelf (.later T)) u.self ub ΘO
      (Θ.cons (GTree.anch (.node I ks))) (.cons l d ds) T I ks) {Θ' : GCl (s,x)}
    (G : Ctx s) (Δ : SCl s) (inv : Inv Γ u Θ G Δ)
    (hA : AnchLe Θ' (Δ.cons (claims m.itree.flat))) :
    Inv (Γ.consSelf (.later T)) u.self Θ' (G.consSelf m.prec) (Δ.cons (claims m.itree.flat)) :=
  invUnderSelf inv (.later T) m.prec _ u.self (fun _ h => h)
    (fun h => Bool.noConfusion (h : true = false)) hA

/-- **The self of a root object at its declared type** (step 2). -/
def objSelf (m : Memse n (Γ.consSelf (.later T)) u.self ub
      (Θ.cons (GTree.anch (.node I ks))) (Θ.cons (GTree.anch (.node I ks))) (.cons l d ds) T I
      ks) (G : Ctx s) (Δ : SCl s) (inv : Inv Γ u Θ G Δ) :
    STy (G.consSelf m.prec) (Δ.cons (claims m.itree.flat)) (.path (.var .here)) T.erase :=
  selfWit m G m.prec Δ m.itree.flat (mems_flat_nodup m)
    (objInvD m G Δ inv (anchNode inv.anch (.node I ks)))
    (fun D h => .ty_sub (.ty_var rfl) (andLProj m.decs D h))
    (fun _ h => flat_root_mem ks h)
    (fun _ _ hk _ hf => flat_kid_mem I hk hf)

/-- The relation for the bodies of the functions of a root object: its self is readable, at
the witness of `objSelf`. -/
def objInvB (m : Memse n (Γ.consSelf (.later T)) u.self u.lift
      (Θ.cons (GTree.anch (.node I ks))) (Θ.cons (GTree.anch (.node I ks))) (.cons l d ds) T I
      ks) (G : Ctx s) (Δ : SCl s) (inv : Inv Γ u Θ G Δ) :
    Inv (Γ.consSelf (.later T)) u.lift (Θ.cons (GTree.anch (.node I ks)))
      (G.consSelf m.prec) (Δ.cons (claims m.itree.flat)) :=
  invUnderSelf inv (.later T) m.prec _ u.lift (fun _ h => h)
    (fun _ => objSelf m G Δ inv) (anchNode inv.anch (.node I ks))

/-- **The allocation variable of a root object at its declared recursive type** (step 4, before
the subsumption). -/
def objAlloc (m : Memse n (Γ.consSelf (.later T)) u.self ub
      (Θ.cons (GTree.anch (.node I ks))) (Θ.cons (GTree.anch (.node I ks))) (.cons l d ds) T I
      ks) (G : Ctx s) (Δ : SCl s) (inv : Inv Γ u Θ G Δ) :
    STy (G.cons (.mu m.prec)) (Δ.cons (claims m.itree.flat)) (.path (.var .here))
      ((GTy.mu T).erase.rename Rename.succ) :=
  .ty_rec_intro (T := T.erase.rename (Rename.succ (k := .var)).lift)
    (retype (open_lift T.erase).symm (SelfAlloc.self_to_alloc_path (objSelf m G Δ inv)))

end

/-- The self of a stored object with no sealed member in its subtree, at its declared type,
in the context of its own definitions. -/
def childSelf {t : Sig} {n : Nat} {Γ : GCtx t} {ud : Av t} {ΘO : GCl t} {ub' : Av (t,x)}
    {ΘJ' : GCl (t,x)} {l' : Label} {d' : GDm (t,x)} {ds' : GDms (t,x)} {T' : GTy (t,x)}
    {I' : List (GDecl (t,x))} {ks' : GTrees (t,x)}
    (m' : Memse n (Γ.consSelf (.later T')) ud.self ub' ΘO.lift ΘJ' (.cons l' d' ds') T' I' ks')
    (hκ : GTree.sealed (.node I' ks') = false) (Gs : Ctx t) (Δs : SCl t)
    (invD : Inv Γ ud ΘO Gs Δs) :
    STy (Gs.consSelf m'.prec) Δs.lift (.path (.var .here)) T'.erase :=
  castClaims (flat_of_unsealed (.node I' ks') hκ)
    (selfWit m' Gs m'.prec Δs (GTree.erase (.node I' ks')).flat (mems_flat_nodup m')
      (invUnderSelf invD (.later T') m'.prec _ ud.self (fun _ h => h)
        (fun h => Bool.noConfusion (h : true = false)) (anchLiftCons invD.anch _))
      (fun D h => .ty_sub (.ty_var rfl) (andLProj m'.decs D h))
      (fun _ h => flat_root_mem ks' h)
      (fun _ _ hk _ hf => flat_kid_mem I' hk hf))
/-! ## The translation of terms and definitions -/

mutual
/-- **C1ge, by recursion on the marked derivation.**  The accepted `trF1`, into the extended
target: a path is typed in the accepted judgment and included (`esincl`); the applications and
the projection use the derived rules of `CovOpenProof/Apps.lean`. -/
def trF1 {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    (D : F1e Γ u Θ e T) → (G : Ctx s) → (Δ : SCl s) → Inv Γ u Θ G Δ → STye G Δ D.img T.erase
  | .path d, G, Δ, inv => esincl (trOP d G Δ inv)
  | .appP (T₂ := T₂) (p₂ := p₂) d₁ d₂, G, Δ, inv =>
      oretype (GTy.erase_substPath T₂ p₂).symm
        (appPathTyO (trF1 d₁ G Δ inv) (trOP d₂ G Δ inv))
  | .app (T₁ := T₁) (T₂ := T₂) d₁ d₂, G, Δ, inv =>
      appTmTyO (S := T₁.erase) (R := T₂.erase)
        (oretype (congrArg (Ty.all T₁.erase) (GTy.erase_weaken T₂)) (trF1 d₁ G Δ inv))
        (trF1 d₂ G Δ inv)
  | .proj d, G, Δ, inv => projTmTyO (trF1 d G Δ inv)
  | .lam (T₁ := T₁) hs d, G, Δ, inv =>
      .ty_all_intro (trF1 d (G.cons T₁.erase) Δ.lift (invParam (invStrip hs inv) T₁ T₁.erase rfl))
  | .sub c d, G, Δ, inv => .ty_sub (trF1 d G Δ inv) (esinclSub (trOS c G Δ inv))
  | .skip d, G, Δ, inv => trF1 d G Δ inv
  /- The added rule.  The empty literal by the unchanged rule `ty_new_pub`, at the empty list
  (`ty_defs_nil`) and the empty interface tree.  The subsumption is in class O⁺ and acts on the
  variable of the allocation, declared at `μ(x. ⊤)`. -/
  | .objEmpty c, G, Δ, inv =>
      .ty_new_pub STree.empty .ty_defs_nil (emptyTree _ G Δ)
        (esincl (trOSp c G Δ inv Rename.succ (CtxRen.succ_cons G _) (ClRen.succ_cons Δ _)
          (.ty_var rfl)))
  | .obj (I := I) (ks := ks) m c, G, Δ, inv =>
      .ty_new_pub m.itree
        (accDone m
          (trDefs m (G.consSelf m.prec) (Δ.cons (claims m.itree.flat)) (.var .here) .here
            (objInvD m G Δ inv (anchNode inv.anch (.node I ks))) (objInvB m G Δ inv)
            (fun D h => .ty_sub (.ty_var rfl) (andLProj m.decs D h))
            .nil none ⟨rfl⟩ (fun _ _ => rfl) (defs_nodup m)))
        (treeNode m G Δ inv.anch)
        (esincl (trOSp c G Δ inv Rename.succ (CtxRen.succ_cons G _) (ClRen.succ_cons Δ _)
          (objAlloc m G Δ inv)))
  | .lett (T₁ := T₁) (T₂ := T₂) hs db d₂, G, Δ, inv =>
      .ty_let (trF1 d₂ G Δ inv)
        (oretype (GTy.erase_weaken T₂)
          (trF1 db (G.cons T₁.erase) Δ.lift (invParam (invStrip hs inv) T₁ T₁.erase rfl)))
  | .letobj (T := T) (I := I) (ks := ks) (T₂ := T₂) m hs db, G, Δ, inv =>
      .ty_let_tree m.itree
        (accDone m
          (trDefs m (G.consSelf m.prec) (Δ.cons (claims m.itree.flat)) (.var .here) .here
            (objInvD m G Δ inv (anchNode inv.anch (.node I ks))) (objInvB m G Δ inv)
            (fun D h => .ty_sub (.ty_var rfl) (andLProj m.decs D h))
            .nil none ⟨rfl⟩ (fun _ _ => rfl) (defs_nodup m)))
        (treeNode m G Δ inv.anch)
        (oretype (GTy.erase_weaken T₂)
          (trF1 db (G.cons (.mu m.prec)) (Δ.cons (claims m.itree.flat))
            (invUnderVar (invStrip hs inv) (.mu T) (.mu m.prec) _ u.lift (fun _ h => h)
              (fun _ => objAlloc m G Δ inv) (anchNode inv.anch (.node I ks)))))
/-- The image definitions of an object are typed, after those already typed.  The accepted
`trDefs`, with **the precise evidence of the path member by member** (`hprec`) and the fact
that the path is the self of the object (`AtSelf`): every call is at a fresh self, which has
the evidence by the variable rule.  Both are used in the added case only. -/
def trDefs {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memse n Γ ud ub ΘO ΘJ ds T I ks) → (Gs : Ctx t) → (Δs : SCl t) → (r : Path t) →
    AtSelf r → Inv Γ ud ΘO Gs Δs → Inv Γ ub ΘO Gs Δs →
    ((D : Dec t) → D ∈ m.decs → STy Gs Δs (.path r) (.rcd D)) →
    (ds₀ : Defs t) → (o : Option (Ty t)) →
    AccOKo Gs Δs r ds₀ o → (∀ d, d ∈ m.defs → ds₀.get d.label = none) →
    (m.defs.map Def.label).Nodup →
    AccOKo Gs Δs r (m.defs.foldl (fun ds d => Defs.cons ds d) ds₀) (accO o m.decs)
  | .nil, _, _, _, _, _, _, _, _, _, h, _, _ => h
  | .sealed (A := A) (V := V) _ _ m _, Gs, Δs, r, hr, invD, invB, hprec, ds₀, o, h, hf, hn =>
      trDefs m Gs Δs r hr invD invB (fun D hD => hprec D (List.mem_cons_of_mem _ hD)) _ _
        (stepOKo o h (SDefe.ty_def_typ (A := A) (T := V.erase)) (hf _ List.mem_cons_self))
        (freshTail hf hn) (List.nodup_cons.mp hn).2
  | .plain (A := A) (V := V) _ _ m _, Gs, Δs, r, hr, invD, invB, hprec, ds₀, o, h, hf, hn =>
      trDefs m Gs Δs r hr invD invB (fun D hD => hprec D (List.mem_cons_of_mem _ hD)) _ _
        (stepOKo o h (SDefe.ty_def_typ (A := A) (T := V.erase)) (hf _ List.mem_cons_self))
        (freshTail hf hn) (List.nodup_cons.mp hn).2
  | .fn (T₁ := T₁) hs db _ m _, Gs, Δs, r, hr, invD, invB, hprec, ds₀, o, h, hf, hn =>
      trDefs m Gs Δs r hr invD invB (fun D hD => hprec D (List.mem_cons_of_mem _ hD)) _ _
        (stepOKo o h
          (.ty_def_all (.ty_all_intro
            (trF1 db (Gs.cons T₁.erase) Δs.lift
              (invParam (invStrip hs invB) T₁ T₁.erase rfl))))
          (hf _ List.mem_cons_self))
        (freshTail hf hn) (List.nodup_cons.mp hn).2
  | .stored (T' := T') (I' := I') (ks' := ks') m' _ m _, Gs, Δs, r, hr, invD, invB, hprec, ds₀, o,
      h, hf, hn =>
      trDefs m Gs Δs r hr invD invB (fun D hD => hprec D (List.mem_cons_of_mem _ hD)) _ _
        (stepOKo o h
          (.ty_def_new_fresh (prec_tight m')
            (accDone m'
              (trDefs m' (Gs.consSelf m'.prec) Δs.lift (.var .here) .here
                (invUnderSelf invD (.later T') m'.prec _ ud.self (fun _ h => h)
                  (fun h => Bool.noConfusion (h : true = false)) (anchLift invD.anch))
                (invUnderSelf invB (.later T') m'.prec _ (keep (GTree.sealed (.node I' ks')) ub)
                  (fun y h => (keep_there _ ub y).symm.trans h)
                  (fun h => childSelf m' ((keep_here _ ub).symm.trans h) Gs Δs invD)
                  (anchLift invB.anch))
                (fun D hD => .ty_sub (.ty_var rfl) (andLProj m'.decs D hD))
                .nil none ⟨rfl⟩ (fun _ _ => rfl) (defs_nodup m'))))
          (hf _ List.mem_cons_self))
        (freshTail hf hn) (List.nodup_cons.mp hn).2
  | .pathm d _ m _, Gs, Δs, r, hr, invD, invB, hprec, ds₀, o, h, hf, hn =>
      trDefs m Gs Δs r hr invD invB (fun D hD => hprec D (List.mem_cons_of_mem _ hD)) _ _
        (stepOKo o h (.ty_def_path (esincl (trOP d Gs Δs invD))) (hf _ List.mem_cons_self))
        (freshTail hf hn) (List.nodup_cons.mp hn).2
  /- The added rule (`openedDef`).  The member's path has the opened precise body of the child,
  by the precise evidence of the object; the opened definitions of the child are typed in the
  frozen fragment (`openedBody`: the frozen `e0`, `e1`, W°, `e2`, then `c1gIMo`); the added
  target rule `ty_def_open` types the member. -/
  | .opened m' _ m _, Gs, Δs, r, hr, invD, invB, hprec, ds₀, o, h, hf, hn =>
      trDefs m Gs Δs r hr invD invB (fun D hD => hprec D (List.mem_cons_of_mem _ hD)) _ _
        (stepOKo o h
          (openedDef m' invD invB hr (hprec _ List.mem_cons_self))
          (hf _ List.mem_cons_self))
        (freshTail hf hn) (List.nodup_cons.mp hn).2
end

/-! ## The contracts -/

/-- **C1gMe**: the definitions of a non-empty outer object, at its self, from the two frozen
invariants and the self at the precise body. -/
def c1gMe : C1gMe := fun _ _ _ _ _ _ _ _ _ _ _ m Gs Δs invD invB hp =>
  accDone m
    (trDefs m Gs Δs (.var .here) .here invD invB
      (fun D hD => .ty_sub hp (andLProj m.decs D hD))
      .nil none ⟨rfl⟩ (fun _ _ => rfl) (defs_nodup m))

/-- **C1ge.**  Its only invariant premise is the frozen `Inv`. -/
def c1ge : C1ge := fun _ _ _ _ _ D G Δ inv => trF1 D G Δ inv

/-- **C1e.** -/
def c1e : C1e := fun Γ _ _ D Δ => trF1 D Γ.erase Δ (invTop Γ Δ)

/-- **C3e**: the image of a closed derivation is safe.  General coverage `c1e`, then the safety
and the lifting of the extended target (`tSafety`, `tLift`). -/
theorem c3e : C3e := fun _ _ D =>
  safeImage_of_stye tSafety tLift (c1e .nil _ _ D SCl.empty)

end EmptyP

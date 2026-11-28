import CovAndProof.Self

/-!
# Ported from `CovProof/Terms.lean` (GDOT-71, new)

Generated.  The declarations of the accepted module `CovProof/Terms.lean` that mention a marked family the
extension replaces, or a declaration ported before, with the names of the families replaced
(`OP`, `OS`, `OSp`, `F1`, `F1top`, `Mems` by `OPa`, `OSa`, `OSpa`, `F1a`, `F1atop`, `Memsa`) and
the names of the contracts and of their inhabitants given the suffix `a`.  The statements and
the proofs are otherwise the accepted text.  The other declarations of that module are used as
they are, from the namespace `CovProof`.

Ported: `decs_ne`, `accDone`, `objInvD`, `objSelf`, `objInvB`, `objAlloc`, `childSelf`, `trF1`, `trDefs`, `c1ga`, `c1a`, `c3a`.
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
open RelBounds (open_lift)
open CovProof
open CovAnd

/-! ## Accumulating the definitions of a literal -/

theorem decs_ne {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {l : Label}
    {d : GDm t} {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t}
    (m : Memsa n Γ ud ub ΘO ΘJ (.cons l d ds) T I ks) : m.decs ≠ [] := by
  cases m <;> intro h <;> cases h

/-- The accumulated definitions of a non-empty object, at its precise body. -/
def accDone {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {l : Label}
    {d : GDm t} {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t}
    (m : Memsa n Γ ud ub ΘO ΘJ (.cons l d ds) T I ks) {Gs : Ctx t} {Δs : SCl t} {r : Path t}
    (a : AccOK Gs Δs r (toDefs m.defs) (accO none m.decs)) :
    SDefs Gs Δs r (toDefs m.defs) (andL m.decs) := by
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
def objInvD (m : Memsa n (Γ.consSelf (.later T)) u.self ub ΘO
      (Θ.cons (GTree.anch (.node I ks))) (.cons l d ds) T I ks) {Θ' : GCl (s,x)}
    (G : Ctx s) (Δ : SCl s) (inv : Inv Γ u Θ G Δ)
    (hA : AnchLe Θ' (Δ.cons (claims m.itree.flat))) :
    Inv (Γ.consSelf (.later T)) u.self Θ' (G.consSelf m.prec) (Δ.cons (claims m.itree.flat)) :=
  invUnderSelf inv (.later T) m.prec _ u.self (fun _ h => h)
    (fun h => Bool.noConfusion (h : true = false)) hA

/-- **The self of a root object at its declared type** (step 2). -/
def objSelf (m : Memsa n (Γ.consSelf (.later T)) u.self ub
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
def objInvB (m : Memsa n (Γ.consSelf (.later T)) u.self u.lift
      (Θ.cons (GTree.anch (.node I ks))) (Θ.cons (GTree.anch (.node I ks))) (.cons l d ds) T I
      ks) (G : Ctx s) (Δ : SCl s) (inv : Inv Γ u Θ G Δ) :
    Inv (Γ.consSelf (.later T)) u.lift (Θ.cons (GTree.anch (.node I ks)))
      (G.consSelf m.prec) (Δ.cons (claims m.itree.flat)) :=
  invUnderSelf inv (.later T) m.prec _ u.lift (fun _ h => h)
    (fun _ => objSelf m G Δ inv) (anchNode inv.anch (.node I ks))

/-- **The allocation variable of a root object at its declared recursive type** (step 4, before
the subsumption). -/
def objAlloc (m : Memsa n (Γ.consSelf (.later T)) u.self ub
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
    (m' : Memsa n (Γ.consSelf (.later T')) ud.self ub' ΘO.lift ΘJ' (.cons l' d' ds') T' I' ks')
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
/-- **C1ga, by recursion on the marked derivation.** -/
def trF1 {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    (D : F1a Γ u Θ e T) → (G : Ctx s) → (Δ : SCl s) → Inv Γ u Θ G Δ → STy G Δ D.img T.erase
  | .path d, G, Δ, inv => trOP d G Δ inv
  | .appP (T₂ := T₂) (p₂ := p₂) d₁ d₂, G, Δ, inv =>
      retype (GTy.erase_substPath T₂ p₂).symm
        (appPathTy (trF1 d₁ G Δ inv) (trOP d₂ G Δ inv))
  | .app (T₁ := T₁) (T₂ := T₂) d₁ d₂, G, Δ, inv =>
      appTmTy (S := T₁.erase) (R := T₂.erase)
        (retype (congrArg (Ty.all T₁.erase) (GTy.erase_weaken T₂)) (trF1 d₁ G Δ inv))
        (trF1 d₂ G Δ inv)
  | .proj d, G, Δ, inv => projTmTy (trF1 d G Δ inv)
  | .lam (T₁ := T₁) hs d, G, Δ, inv =>
      .ty_all_intro (trF1 d (G.cons T₁.erase) Δ.lift (invParam (invStrip hs inv) T₁ T₁.erase rfl))
  | .sub c d, G, Δ, inv => .ty_sub (trF1 d G Δ inv) (trOS c G Δ inv)
  | .skip d, G, Δ, inv => trF1 d G Δ inv
  | .obj (I := I) (ks := ks) m c, G, Δ, inv =>
      .ty_new_pub m.itree
        (accDone m
          (trDefs m (G.consSelf m.prec) (Δ.cons (claims m.itree.flat)) (.var .here)
            (objInvD m G Δ inv (anchNode inv.anch (.node I ks))) (objInvB m G Δ inv)
            .nil none ⟨rfl⟩ (fun _ _ => rfl) (defs_nodup m)))
        (treeNode m G Δ inv.anch)
        (trOSp c G Δ inv Rename.succ (CtxRen.succ_cons G _) (ClRen.succ_cons Δ _)
          (objAlloc m G Δ inv))
  | .lett (T₁ := T₁) (T₂ := T₂) hs db d₂, G, Δ, inv =>
      .ty_let (trF1 d₂ G Δ inv)
        (retype (GTy.erase_weaken T₂)
          (trF1 db (G.cons T₁.erase) Δ.lift (invParam (invStrip hs inv) T₁ T₁.erase rfl)))
  | .letobj (T := T) (I := I) (ks := ks) (T₂ := T₂) m hs db, G, Δ, inv =>
      .ty_let_tree m.itree
        (accDone m
          (trDefs m (G.consSelf m.prec) (Δ.cons (claims m.itree.flat)) (.var .here)
            (objInvD m G Δ inv (anchNode inv.anch (.node I ks))) (objInvB m G Δ inv)
            .nil none ⟨rfl⟩ (fun _ _ => rfl) (defs_nodup m)))
        (treeNode m G Δ inv.anch)
        (retype (GTy.erase_weaken T₂)
          (trF1 db (G.cons (.mu m.prec)) (Δ.cons (claims m.itree.flat))
            (invUnderVar (invStrip hs inv) (.mu T) (.mu m.prec) _ u.lift (fun _ h => h)
              (fun _ => objAlloc m G Δ inv) (anchNode inv.anch (.node I ks)))))
/-- The image definitions of an object are typed, after those already typed. -/
def trDefs {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) → (Gs : Ctx t) → (Δs : SCl t) → (r : Path t) →
    Inv Γ ud ΘO Gs Δs → Inv Γ ub ΘO Gs Δs → (ds₀ : Defs t) → (o : Option (Ty t)) →
    AccOK Gs Δs r ds₀ o → (∀ d, d ∈ m.defs → ds₀.get d.label = none) →
    (m.defs.map Def.label).Nodup →
    AccOK Gs Δs r (m.defs.foldl (fun ds d => Defs.cons ds d) ds₀) (accO o m.decs)
  | .nil, _, _, _, _, _, _, _, h, _, _ => h
  | .sealed (A := A) (V := V) _ _ m _, Gs, Δs, r, invD, invB, ds₀, o, h, hf, hn =>
      trDefs m Gs Δs r invD invB _ _
        (stepOK o h (SDef.ty_def_typ (A := A) (T := V.erase)) (hf _ List.mem_cons_self))
        (freshTail hf hn) (List.nodup_cons.mp hn).2
  | .plain (A := A) (V := V) _ _ m _, Gs, Δs, r, invD, invB, ds₀, o, h, hf, hn =>
      trDefs m Gs Δs r invD invB _ _
        (stepOK o h (SDef.ty_def_typ (A := A) (T := V.erase)) (hf _ List.mem_cons_self))
        (freshTail hf hn) (List.nodup_cons.mp hn).2
  | .fn (T₁ := T₁) hs db _ m _, Gs, Δs, r, invD, invB, ds₀, o, h, hf, hn =>
      trDefs m Gs Δs r invD invB _ _
        (stepOK o h
          (.ty_def_all (.ty_all_intro
            (trF1 db (Gs.cons T₁.erase) Δs.lift
              (invParam (invStrip hs invB) T₁ T₁.erase rfl))))
          (hf _ List.mem_cons_self))
        (freshTail hf hn) (List.nodup_cons.mp hn).2
  | .stored (T' := T') (I' := I') (ks' := ks') m' _ m _, Gs, Δs, r, invD, invB, ds₀, o, h, hf,
      hn =>
      trDefs m Gs Δs r invD invB _ _
        (stepOK o h
          (.ty_def_new_fresh (prec_tight m')
            (accDone m'
              (trDefs m' (Gs.consSelf m'.prec) Δs.lift (.var .here)
                (invUnderSelf invD (.later T') m'.prec _ ud.self (fun _ h => h)
                  (fun h => Bool.noConfusion (h : true = false)) (anchLift invD.anch))
                (invUnderSelf invB (.later T') m'.prec _ (keep (GTree.sealed (.node I' ks')) ub)
                  (fun y h => (keep_there _ ub y).symm.trans h)
                  (fun h => childSelf m' ((keep_here _ ub).symm.trans h) Gs Δs invD)
                  (anchLift invB.anch))
                .nil none ⟨rfl⟩ (fun _ _ => rfl) (defs_nodup m'))))
          (hf _ List.mem_cons_self))
        (freshTail hf hn) (List.nodup_cons.mp hn).2
  | .pathm d _ m _, Gs, Δs, r, invD, invB, ds₀, o, h, hf, hn =>
      trDefs m Gs Δs r invD invB _ _
        (stepOK o h (.ty_def_path (trOP d Gs Δs invD)) (hf _ List.mem_cons_self))
        (freshTail hf hn) (List.nodup_cons.mp hn).2
end

/-! ## The contracts -/

/-- **C1ga.** -/
def c1ga : C1ga := fun _ _ _ _ _ D G Δ inv => trF1 D G Δ inv

/-- **C1a.** -/
def c1a : C1a := fun Γ _ _ D Δ => trF1 D Γ.erase Δ (invTop Γ Δ)

/-- **C3a.** -/
theorem c3a : C3a := fun _ _ D => safeImage_of_sty (c1a .nil _ _ D SCl.empty)

end CovAndProof

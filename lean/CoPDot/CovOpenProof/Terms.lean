import CovOpenProof.Self

/-!
# General coverage for the extended fragment (GDOT-74)

The frozen contracts `C1gMo`, `C1go`, `C1o` and `C3o` of `CovOpen/Contracts.lean`.

Ported from the accepted `CovAndProof/Terms.lean`.  `decs_ne`, `objInvD`, `objSelf`,
`objInvB`, `objAlloc`, `childSelf` are the accepted text for the member family
`CovOpen.Memso`; they are in the accepted judgment `STy`, as the frozen invariant is.
`AccOKo`, `stepOKo`, `accDone` are the accepted accumulator with the definitions of the
extended target.  The mutual recursion `trF1`/`trDefs` is the accepted one, with three changes:

1. **The result is in the extended target** `STyo`.  A path is typed in `STy`, by the accepted
   `trOP`, and included.  The applications and the projection use the derived rules for `STyo`.
2. **`trDefs` carries the precise evidence of its path**, member by member, and the fact that
   the path is the self of the object (`AtSelf`).  Its three calls (`obj`, `letobj`, a stored
   object) are at a fresh self declared at the precise body: the evidence is the variable rule
   and a projection.  This is the frozen helper contract `C1gMo`; the evidence is **not** an
   input of `C1go`, `C1o`, `C3o`.
3. **One case is added**, for `opened`: the added target rule `ty_def_open` at the result of
   `openedBody` (`CovOpenProof/Entry.lean`).
-/

namespace CovOpenProof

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

/-! ## Accumulating the definitions of a literal -/

theorem decs_ne {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {l : Label}
    {d : GDm t} {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t}
    (m : Memso n Γ ud ub ΘO ΘJ (.cons l d ds) T I ks) : m.decs ≠ [] := by
  cases m <;> intro h <;> cases h

/-- The accumulator of `trDefs`, in the extended target: nothing yet, or the definitions typed
so far.  The accepted `AccOK`, with `SDefso`. -/
def AccOKo {t : Sig} (Gs : Ctx t) (Δs : SCl t) (r : Path t) (ds : Defs t) :
    Option (Ty t) → Type
  | none => PLift (ds = .nil)
  | some T => SDefso Gs Δs r ds T

/-- One more definition.  The accepted `stepOK`, with `SDefo`. -/
def stepOKo {t : Sig} {Gs : Ctx t} {Δs : SCl t} {r : Path t} {ds₀ : Defs t} :
    (o : Option (Ty t)) → AccOKo Gs Δs r ds₀ o → {d : Def t} → {D : Dec t} →
    SDefo Gs Δs r d D → ds₀.get d.label = none →
    AccOKo Gs Δs r (.cons ds₀ d) (some (pushTy o D))
  | none, ⟨e⟩, _, _, sd, _ => by
      subst e
      exact SDefso.ty_defs_one sd
  | some _, h, _, _, sd, hf => SDefso.ty_defs_cons h sd hf

/-- The accumulated definitions of a non-empty object, at its precise body. -/
def accDone {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {l : Label}
    {d : GDm t} {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t}
    (m : Memso n Γ ud ub ΘO ΘJ (.cons l d ds) T I ks) {Gs : Ctx t} {Δs : SCl t} {r : Path t}
    (a : AccOKo Gs Δs r (toDefs m.defs) (accO none m.decs)) :
    SDefso Gs Δs r (toDefs m.defs) (andL m.decs) := by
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
def objInvD (m : Memso n (Γ.consSelf (.later T)) u.self ub ΘO
      (Θ.cons (GTree.anch (.node I ks))) (.cons l d ds) T I ks) {Θ' : GCl (s,x)}
    (G : Ctx s) (Δ : SCl s) (inv : Inv Γ u Θ G Δ)
    (hA : AnchLe Θ' (Δ.cons (claims m.itree.flat))) :
    Inv (Γ.consSelf (.later T)) u.self Θ' (G.consSelf m.prec) (Δ.cons (claims m.itree.flat)) :=
  invUnderSelf inv (.later T) m.prec _ u.self (fun _ h => h)
    (fun h => Bool.noConfusion (h : true = false)) hA

/-- **The self of a root object at its declared type** (step 2). -/
def objSelf (m : Memso n (Γ.consSelf (.later T)) u.self ub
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
def objInvB (m : Memso n (Γ.consSelf (.later T)) u.self u.lift
      (Θ.cons (GTree.anch (.node I ks))) (Θ.cons (GTree.anch (.node I ks))) (.cons l d ds) T I
      ks) (G : Ctx s) (Δ : SCl s) (inv : Inv Γ u Θ G Δ) :
    Inv (Γ.consSelf (.later T)) u.lift (Θ.cons (GTree.anch (.node I ks)))
      (G.consSelf m.prec) (Δ.cons (claims m.itree.flat)) :=
  invUnderSelf inv (.later T) m.prec _ u.lift (fun _ h => h)
    (fun _ => objSelf m G Δ inv) (anchNode inv.anch (.node I ks))

/-- **The allocation variable of a root object at its declared recursive type** (step 4, before
the subsumption). -/
def objAlloc (m : Memso n (Γ.consSelf (.later T)) u.self ub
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
    (m' : Memso n (Γ.consSelf (.later T')) ud.self ub' ΘO.lift ΘJ' (.cons l' d' ds') T' I' ks')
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
/-- **C1go, by recursion on the marked derivation.**  The accepted `trF1`, into the extended
target: a path is typed in the accepted judgment and included (`sincl`); the applications and
the projection use the derived rules of `CovOpenProof/Apps.lean`. -/
def trF1 {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    (D : F1o Γ u Θ e T) → (G : Ctx s) → (Δ : SCl s) → Inv Γ u Θ G Δ → STyo G Δ D.img T.erase
  | .path d, G, Δ, inv => sincl (trOP d G Δ inv)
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
  | .sub c d, G, Δ, inv => .ty_sub (trF1 d G Δ inv) (sinclSub (trOS c G Δ inv))
  | .skip d, G, Δ, inv => trF1 d G Δ inv
  | .obj (I := I) (ks := ks) m c, G, Δ, inv =>
      .ty_new_pub m.itree
        (accDone m
          (trDefs m (G.consSelf m.prec) (Δ.cons (claims m.itree.flat)) (.var .here) .here
            (objInvD m G Δ inv (anchNode inv.anch (.node I ks))) (objInvB m G Δ inv)
            (fun D h => .ty_sub (.ty_var rfl) (andLProj m.decs D h))
            .nil none ⟨rfl⟩ (fun _ _ => rfl) (defs_nodup m)))
        (treeNode m G Δ inv.anch)
        (sincl (trOSp c G Δ inv Rename.succ (CtxRen.succ_cons G _) (ClRen.succ_cons Δ _)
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
    (m : Memso n Γ ud ub ΘO ΘJ ds T I ks) → (Gs : Ctx t) → (Δs : SCl t) → (r : Path t) →
    AtSelf r → Inv Γ ud ΘO Gs Δs → Inv Γ ub ΘO Gs Δs →
    ((D : Dec t) → D ∈ m.decs → STy Gs Δs (.path r) (.rcd D)) →
    (ds₀ : Defs t) → (o : Option (Ty t)) →
    AccOKo Gs Δs r ds₀ o → (∀ d, d ∈ m.defs → ds₀.get d.label = none) →
    (m.defs.map Def.label).Nodup →
    AccOKo Gs Δs r (m.defs.foldl (fun ds d => Defs.cons ds d) ds₀) (accO o m.decs)
  | .nil, _, _, _, _, _, _, _, _, _, h, _, _ => h
  | .sealed (A := A) (V := V) _ _ m _, Gs, Δs, r, hr, invD, invB, hprec, ds₀, o, h, hf, hn =>
      trDefs m Gs Δs r hr invD invB (fun D hD => hprec D (List.mem_cons_of_mem _ hD)) _ _
        (stepOKo o h (SDefo.ty_def_typ (A := A) (T := V.erase)) (hf _ List.mem_cons_self))
        (freshTail hf hn) (List.nodup_cons.mp hn).2
  | .plain (A := A) (V := V) _ _ m _, Gs, Δs, r, hr, invD, invB, hprec, ds₀, o, h, hf, hn =>
      trDefs m Gs Δs r hr invD invB (fun D hD => hprec D (List.mem_cons_of_mem _ hD)) _ _
        (stepOKo o h (SDefo.ty_def_typ (A := A) (T := V.erase)) (hf _ List.mem_cons_self))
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
        (stepOKo o h (.ty_def_path (sincl (trOP d Gs Δs invD))) (hf _ List.mem_cons_self))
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

/-- **C1gMo**: the definitions of a non-empty outer object, at its self, from the two frozen
invariants and the self at the precise body. -/
def c1gMo : C1gMo := fun _ _ _ _ _ _ _ _ _ _ _ m Gs Δs invD invB hp =>
  accDone m
    (trDefs m Gs Δs (.var .here) .here invD invB
      (fun D hD => .ty_sub hp (andLProj m.decs D hD))
      .nil none ⟨rfl⟩ (fun _ _ => rfl) (defs_nodup m))

/-- **C1go.**  Its only invariant premise is the frozen `Inv`. -/
def c1go : C1go := fun _ _ _ _ _ D G Δ inv => trF1 D G Δ inv

/-- **C1o.** -/
def c1o : C1o := fun Γ _ _ D Δ => trF1 D Γ.erase Δ (invTop Γ Δ)

/-- **C3o**: the image of a closed derivation is safe.  General coverage `c1o`, then the safety
and the lifting of the extended target (`tSafety`, `tLift`). -/
theorem c3o : C3o := fun _ _ D =>
  safeImage_of_styo tSafety tLift (c1o .nil _ _ D SCl.empty)

end CovOpenProof

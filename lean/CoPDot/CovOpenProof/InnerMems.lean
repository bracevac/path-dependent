import CovOpenProof.InnerTerms

/-!
# The members of an opened object, along a substitution (GDOT-74, new)

Proofs of two frozen contracts of `CovOpen/Contracts.lean`:

* `wIo : WIo`, **the declared body of an opened object** (W°): from the invariant for its
  definitions and the image of its self at the substituted **precise** body, the image of its
  self at the substituted **declared** body.  No typing at the declared body is an input.
* `c1gIMo : C1gIMo`, **the members of an opened object**, which is not empty: from the two
  invariants and the same precise evidence, the substituted image definitions in the frozen
  fragment, at the path that is the image of the self.  This is the premise of `ty_def_open`.

`wIaux`: by recursion on the list of members, as the accepted Lemma W (`selfWit`,
`CovAndProof/Self.lean`): the precise evidence is threaded member by member.  For a nested
opened member, the evidence goes down one field (`evidence_down`), the invariant for the
child's definitions is the frozen `e1`, the child's declared body is the recursion, and the
subsumption of the member is `trISp` at the path of the member.

`trIMems`: by recursion on the list of members, with an accumulator of the definitions typed so
far (`AccOKF`), as the accepted `trDefs` (`CovAndProof/Terms.lean`).  For a nested opened
member: the invariant for the child's definitions is `e1`; its declared body is `wIobj`; the
invariant for its function bodies is the frozen `e2` **at that derived typing**; the child's
definitions are the recursion; and the member is typed by the rule `ty_def_open` of the
fragment, whose premise is the child's result, because the opening of a lifted substitution at
a path is the extended substitution (`open_lift_ty`, `open_lift_defs`).
-/

namespace CovOpenProof

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open NestedRel (retype)
open CovProof (glabels hasnt_notin andLProj andL_tight typ_tight pushTy accO)
open OpenedRec (FTy FSub FDef FDefs inclPath inclSub')
open OpenedSubst (fretype fdefs_cast)
open CovOpen

/-! ## Labels, tightness -/

theorem imems_labels {t : Sig} {Γ : GCtx t} {ud ub : Av t} {Θ : GCl t} {Ω : Op t}
    {ds : GDms t} {T : GTy t} :
    (m : IMems Γ ud ub Θ Ω ds T) → m.defs.map Def.label = glabels ds
  | .nil => rfl
  | .plain _ _ m _ => congrArg (List.cons _) (imems_labels m)
  | .fn _ _ _ m _ => congrArg (List.cons _) (imems_labels m)
  | .pathm _ _ m _ => congrArg (List.cons _) (imems_labels m)
  | .opened _ _ m _ => congrArg (List.cons _) (imems_labels m)

theorem imems_nodup {t : Sig} {Γ : GCtx t} {ud ub : Av t} {Θ : GCl t} {Ω : Op t}
    {ds : GDms t} {T : GTy t} :
    (m : IMems Γ ud ub Θ Ω ds T) → (glabels ds).Nodup
  | .nil => List.nodup_nil
  | .plain _ _ m h => List.nodup_cons.mpr ⟨hasnt_notin _ _ h, imems_nodup m⟩
  | .fn _ _ _ m h => List.nodup_cons.mpr ⟨hasnt_notin _ _ h, imems_nodup m⟩
  | .pathm _ _ m h => List.nodup_cons.mpr ⟨hasnt_notin _ _ h, imems_nodup m⟩
  | .opened _ _ m h => List.nodup_cons.mpr ⟨hasnt_notin _ _ h, imems_nodup m⟩

theorem idefs_nodup {t : Sig} {Γ : GCtx t} {ud ub : Av t} {Θ : GCl t} {Ω : Op t}
    {ds : GDms t} {T : GTy t} (m : IMems Γ ud ub Θ Ω ds T) :
    (m.defs.map Def.label).Nodup := by
  rw [imems_labels m]
  exact imems_nodup m

theorem idecs_ne {t : Sig} {Γ : GCtx t} {ud ub : Av t} {Θ : GCl t} {Ω : Op t} {l : Label}
    {d : GDm t} {ds : GDms t} {T : GTy t}
    (m : IMems Γ ud ub Θ Ω (.cons l d ds) T) : m.decs ≠ [] := by
  cases m <;> intro h <;> cases h

theorem idecs_tight {t : Sig} {Γ : GCtx t} {ud ub : Av t} {Θ : GCl t} {Ω : Op t} {ds : GDms t}
    {T : GTy t} : (m : IMems Γ ud ub Θ Ω ds T) → ∀ D, D ∈ m.decs → D.tight = true
  | .nil => fun _ h => nomatch h
  | .plain _ _ m _ => fun D h => by
      cases h with
      | head => exact typ_tight _ _
      | tail _ h' => exact idecs_tight m D h'
  | .fn _ _ _ m _ => fun D h => by
      cases h with
      | head => rfl
      | tail _ h' => exact idecs_tight m D h'
  | .pathm _ _ m _ => fun D h => by
      cases h with
      | head => rfl
      | tail _ h' => exact idecs_tight m D h'
  | .opened m' _ m _ => fun D h => by
      cases h with
      | head => exact andL_tight _ (idecs_tight m')
      | tail _ h' => exact idecs_tight m D h'

/-- **The precise recursive type of an opened object is tight.** -/
theorem iprec_tight {t : Sig} {Γ : GCtx (t,x)} {ud ub : Av (t,x)} {Θ : GCl (t,x)}
    {Ω : Op (t,x)} {ds : GDms (t,x)} {T : GTy (t,x)} (m : IMems Γ ud ub Θ Ω ds T) :
    (Ty.mu m.prec).tight = true :=
  andL_tight _ (idecs_tight m)

/-! ## Lists under a substitution -/

theorem foldl_and_subst {t t' : Sig} (σ : PathSubst t t') : ∀ (Ds : List (Dec t)) (T₀ : Ty t),
    (Ds.foldl (fun T D => Ty.and T (.rcd D)) T₀).subst σ
      = (Ds.map (fun D => D.subst σ)).foldl (fun T D => Ty.and T (.rcd D)) (T₀.subst σ)
  | [], _ => rfl
  | D :: Ds, T₀ => foldl_and_subst σ Ds (.and T₀ (.rcd D))

/-- The precise body under a substitution. -/
theorem andL_subst {t t' : Sig} (σ : PathSubst t t') : ∀ (Ds : List (Dec t)),
    (andL Ds).subst σ = andL (Ds.map (fun D => D.subst σ))
  | [] => rfl
  | D :: Ds => foldl_and_subst σ Ds (.rcd D)

/-- The substituted precise body is a subtype of each substituted precise declaration. -/
def andLProjσ {t t' : Sig} {G : Ctx t'} {Δ : SCl t'} (σ : PathSubst t t') (Ds : List (Dec t))
    (D : Dec t) (h : D ∈ Ds) : SSub G Δ ((andL Ds).subst σ) (.rcd (D.subst σ)) := by
  rw [andL_subst]
  exact andLProj _ _ (List.mem_map_of_mem h)

/-- The definitions accumulated after a substitution. -/
def defsσ {t t' : Sig} (σ : PathSubst t t') : Defs t' → List (Def t) → Defs t'
  | ds₀, [] => ds₀
  | ds₀, d :: L => defsσ σ (.cons ds₀ (d.subst σ)) L

/-- The type accumulated after a substitution. -/
def accOσ {t t' : Sig} (σ : PathSubst t t') : Option (Ty t') → List (Dec t) → Option (Ty t')
  | o, [] => o
  | o, D :: Ds => accOσ σ (some (pushTy o (D.subst σ))) Ds

theorem defsσ_eq {t t' : Sig} (σ : PathSubst t t') : ∀ (L : List (Def t)) (ds₀ : Defs t),
    defsσ σ (ds₀.subst σ) L = (L.foldl (fun ds d => Defs.cons ds d) ds₀).subst σ
  | [], _ => rfl
  | d :: L, ds₀ => defsσ_eq σ L (.cons ds₀ d)

theorem accOσ_some {t t' : Sig} (σ : PathSubst t t') : ∀ (Ds : List (Dec t)) (T : Ty t),
    accOσ σ (some (T.subst σ)) Ds
      = some ((Ds.foldl (fun T D => Ty.and T (.rcd D)) T).subst σ)
  | [], _ => rfl
  | D :: Ds, T => accOσ_some σ Ds (.and T (.rcd D))

/-! ## The accumulator, in the fragment -/

/-- The accumulator of `trIMems`: nothing yet, or the definitions typed so far. -/
def AccOKF {t : Sig} (G : Ctx t) (Δ : SCl t) (r : Path t) (ds : Defs t) :
    Option (Ty t) → Type
  | none => PLift (ds = .nil)
  | some T => FDefs G Δ r ds T

/-- One more definition. -/
def stepOKF {t : Sig} {G : Ctx t} {Δ : SCl t} {r : Path t} {ds₀ : Defs t} :
    (o : Option (Ty t)) → AccOKF G Δ r ds₀ o → {d : Def t} → {D : Dec t} →
    FDef G Δ r d D → ds₀.get d.label = none →
    AccOKF G Δ r (.cons ds₀ d) (some (pushTy o D))
  | none, ⟨e⟩, _, _, sd, _ => by
      subst e
      exact FDefs.ty_defs_one sd
  | some _, h, _, _, sd, hf => FDefs.ty_defs_cons h sd hf

/-- After one more definition, the labels of the remaining ones are still absent. -/
theorem freshTailσ {t t' : Sig} (σ : PathSubst t t') {ds₀ : Defs t'} {d : Def t}
    {L : List (Def t)} (hf : ∀ d', d' ∈ d :: L → ds₀.get d'.label = none)
    (hn : ((d :: L).map Def.label).Nodup) :
    ∀ d', d' ∈ L → (Defs.cons ds₀ (d.subst σ)).get d'.label = none := by
  intro d' h'
  have hn' : d.label ∉ L.map Def.label ∧ (L.map Def.label).Nodup := List.nodup_cons.mp hn
  show (if (d.subst σ).label = d'.label then some (d.subst σ) else ds₀.get d'.label) = none
  have hne : ¬ (d.subst σ).label = d'.label := by
    rw [CoPDotStore.Def.label_subst]
    exact fun e => hn'.1 (e ▸ List.mem_map_of_mem h')
  rw [if_neg hne]
  exact hf d' (List.mem_cons_of_mem _ h')

/-- The accumulated definitions of a non-empty opened object, at its substituted precise
body. -/
def iaccDone {t t' : Sig} {Γ : GCtx t} {ud ub : Av t} {Θ : GCl t} {Ω : Op t} {l : Label}
    {d : GDm t} {ds : GDms t} {T : GTy t} (m : IMems Γ ud ub Θ Ω (.cons l d ds) T)
    (σ : PathSubst t t') {G : Ctx t'} {Δ : SCl t'} {r : Path t'}
    (a : AccOKF G Δ r (defsσ σ .nil m.defs) (accOσ σ none m.decs)) :
    FDefs G Δ r ((toDefs m.defs).subst σ) ((andL m.decs).subst σ) := by
  have e₁ : defsσ σ .nil m.defs = (toDefs m.defs).subst σ := defsσ_eq σ m.defs .nil
  have e₂ : accOσ σ none m.decs = some ((andL m.decs).subst σ) := by
    cases hD : m.decs with
    | nil => exact absurd hD (idecs_ne m)
    | cons D Ds => exact accOσ_some σ Ds (.rcd D)
  rw [e₁, e₂] at a
  exact a

/-! ## W°: the declared body of an opened object -/

/-- **W°, with the precise evidence member by member.**  `hx` is any typing of the image of the
self; it is used for the empty tail only. -/
def wIaux : {t₀ t' : Sig} → {Γ : GCtx (t₀,x)} → {ud ub : Av (t₀,x)} → {Θ : GCl (t₀,x)} →
    {Ω : Op (t₀,x)} → {ds : GDms (t₀,x)} → {T : GTy (t₀,x)} →
    (m : IMems Γ ud ub Θ Ω ds T) → (σ : PathSubst (t₀,x) t') → (G : Ctx t') → (Δ : SCl t') →
    InvΩ Γ ud Θ Ω σ G Δ → {X : Ty t'} → STy G Δ (.path (σ.var .here)) X →
    ((D : Dec (t₀,x)) → D ∈ m.decs → STy G Δ (.path (σ.var .here)) (.rcd (D.subst σ))) →
    STy G Δ (.path (σ.var .here)) (T.erase.subst σ)
  | _, _, _, _, _, _, _, _, _, .nil, _, _, _, _, _, hx, _ => .ty_sub hx .subtyp_top
  | _, _, _, _, _, _, _, _, _, .plain c₁ c₂ m _, σ, G, Δ, inv, _, hx, hprec =>
      .ty_and_intro
        (.ty_sub (hprec _ List.mem_cons_self)
          (.subtyp_typ (trIS c₁ σ G Δ inv) (trIS c₂ σ G Δ inv)))
        (wIaux m σ G Δ inv hx (fun D h => hprec D (List.mem_cons_of_mem _ h)))
  | _, _, _, _, _, _, _, _, _, .fn _ _ c m _, σ, G, Δ, inv, _, hx, hprec =>
      .ty_and_intro
        (.ty_rcd_intro
          (.ty_sub (.ty_new_elim (hprec _ List.mem_cons_self)) (trIS c σ G Δ inv)))
        (wIaux m σ G Δ inv hx (fun D h => hprec D (List.mem_cons_of_mem _ h)))
  | _, _, _, _, _, _, _, _, _, .pathm d c m _, σ, G, Δ, inv, _, hx, hprec =>
      .ty_and_intro
        (.ty_rcd_intro
          (.ty_sngl (.ty_new_elim (hprec _ List.mem_cons_self))
            (.ty_sub (trIP d σ G Δ inv) (trIS c σ G Δ inv))))
        (wIaux m σ G Δ inv hx (fun D h => hprec D (List.mem_cons_of_mem _ h)))
  | _, _, _, _, _, _, _, _, _, .opened (b := b) (T' := T') m' c m _, σ, G, Δ, inv, _, hx, hprec =>
      -- the field path of the member, at the opened precise body of the child
      let hp' : STy G Δ (.path ((σ.var .here).sel b))
          ((andL m'.decs).subst (ext σ ((σ.var .here).sel b))) :=
        retype (open_lift_ty (andL m'.decs) σ ((σ.var .here).sel b))
          (evidence_down (W := (andL m'.decs).subst σ.lift) (hprec _ List.mem_cons_self))
      -- the child at its declared body: the recursion, under the frozen `e1`
      let w' : STy G Δ (.path ((σ.var .here).sel b))
          (T'.erase.subst (ext σ ((σ.var .here).sel b))) :=
        wIaux m' (ext σ ((σ.var .here).sel b)) G Δ (e1 inv T' ((Path.var .here).sel b)) hp'
          (fun D h => .ty_sub hp' (andLProjσ _ m'.decs D h))
      .ty_and_intro
        (.ty_rcd_intro
          (trISp c σ G Δ inv
            (.ty_rec_intro (T := T'.erase.subst σ.lift)
              (retype (open_lift_ty T'.erase σ ((σ.var .here).sel b)).symm w'))))
        (wIaux m σ G Δ inv hx (fun D h => hprec D (List.mem_cons_of_mem _ h)))

/-- **W°, for an object**: from the image of its self at the substituted precise body. -/
def wIobj {t₀ t' : Sig} {Γ : GCtx (t₀,x)} {ud ub : Av (t₀,x)} {Θ : GCl (t₀,x)}
    {Ω : Op (t₀,x)} {ds : GDms (t₀,x)} {T : GTy (t₀,x)} (m : IMems Γ ud ub Θ Ω ds T)
    (σ : PathSubst (t₀,x) t') (G : Ctx t') (Δ : SCl t') (inv : InvΩ Γ ud Θ Ω σ G Δ)
    (hp : STy G Δ (.path (σ.var .here)) ((andL m.decs).subst σ)) :
    STy G Δ (.path (σ.var .here)) (T.erase.subst σ) :=
  wIaux m σ G Δ inv hp (fun D h => .ty_sub hp (andLProjσ σ m.decs D h))

/-! ## The definitions of an opened object -/

/-- **C1gIMo, with an accumulator and the precise evidence member by member.** -/
def trIMems : {t₀ t' : Sig} → {Γ : GCtx (t₀,x)} → {ud ub : Av (t₀,x)} → {Θ : GCl (t₀,x)} →
    {Ω : Op (t₀,x)} → {ds : GDms (t₀,x)} → {T : GTy (t₀,x)} →
    (m : IMems Γ ud ub Θ Ω ds T) → (σ : PathSubst (t₀,x) t') → (G : Ctx t') → (Δ : SCl t') →
    InvΩ Γ ud Θ Ω σ G Δ → InvΩ Γ ub Θ Ω σ G Δ →
    ((D : Dec (t₀,x)) → D ∈ m.decs → STy G Δ (.path (σ.var .here)) (.rcd (D.subst σ))) →
    (ds₀ : Defs t') → (o : Option (Ty t')) → AccOKF G Δ (σ.var .here) ds₀ o →
    (∀ d, d ∈ m.defs → ds₀.get d.label = none) → (m.defs.map Def.label).Nodup →
    AccOKF G Δ (σ.var .here) (defsσ σ ds₀ m.defs) (accOσ σ o m.decs)
  | _, _, _, _, _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, h, _, _ => h
  | _, _, _, _, _, _, _, _, _, .plain (A := A) (V := V) _ _ m _, σ, G, Δ, invD, invB, hprec, ds₀, o, h, hf, hn =>
      trIMems m σ G Δ invD invB (fun D hD => hprec D (List.mem_cons_of_mem _ hD)) _ _
        (stepOKF o h (FDef.ty_def_typ (A := A) (T := V.erase.subst σ))
          (hf _ List.mem_cons_self))
        (freshTailσ σ hf hn) (List.nodup_cons.mp hn).2
  | _, _, _, _, _, _, _, _, _, .fn (T₁ := T₁) hs db _ m _, σ, G, Δ, invD, invB, hprec, ds₀, o, h, hf, hn =>
      trIMems m σ G Δ invD invB (fun D hD => hprec D (List.mem_cons_of_mem _ hD)) _ _
        (stepOKF o h
          (.ty_def_all (.ty_all_intro
            (trIF db σ.lift (G.cons (T₁.erase.subst σ)) Δ.lift (b1 (b2 hs invB) T₁))))
          (hf _ List.mem_cons_self))
        (freshTailσ σ hf hn) (List.nodup_cons.mp hn).2
  | _, _, _, _, _, _, _, _, _, .pathm d _ m _, σ, G, Δ, invD, invB, hprec, ds₀, o, h, hf, hn =>
      trIMems m σ G Δ invD invB (fun D hD => hprec D (List.mem_cons_of_mem _ hD)) _ _
        (stepOKF o h (.ty_def_path (inclPath (trIP d σ G Δ invD))) (hf _ List.mem_cons_self))
        (freshTailσ σ hf hn) (List.nodup_cons.mp hn).2
  | _, _, _, _, _, _, _, _, _, .opened (b := b) (T' := T') m' _ m _, σ, G, Δ, invD, invB, hprec, ds₀, o, h, hf, hn =>
      -- the field path of the member, at the opened precise body of the child
      let hp' : STy G Δ (.path ((σ.var .here).sel b))
          ((andL m'.decs).subst (ext σ ((σ.var .here).sel b))) :=
        retype (open_lift_ty (andL m'.decs) σ ((σ.var .here).sel b))
          (evidence_down (W := (andL m'.decs).subst σ.lift) (hprec _ List.mem_cons_self))
      -- the child's definitions under the frozen `e1`; its declared body by W°; its function
      -- bodies under the frozen `e2` at that derived typing
      let invD' := e1 invD T' ((Path.var .here).sel b)
      let invB' := e2 invB T' ((Path.var .here).sel b)
        (wIobj m' (ext σ ((σ.var .here).sel b)) G Δ invD' hp')
      let body : FDefs G Δ ((σ.var .here).sel b)
          ((toDefs m'.defs).subst (ext σ ((σ.var .here).sel b)))
          ((andL m'.decs).subst (ext σ ((σ.var .here).sel b))) :=
        iaccDone m' (ext σ ((σ.var .here).sel b))
          (trIMems m' (ext σ ((σ.var .here).sel b)) G Δ invD' invB'
            (fun D hD => .ty_sub hp' (andLProjσ _ m'.decs D hD))
            .nil none ⟨rfl⟩ (fun _ _ => rfl) (idefs_nodup m'))
      trIMems m σ G Δ invD invB (fun D hD => hprec D (List.mem_cons_of_mem _ hD)) _ _
        (stepOKF o h
          (FDef.ty_def_open (b := b) (T := m'.prec.subst σ.lift)
            (ds := (toDefs m'.defs).subst σ.lift)
            (CoPDotStore.tight_mu_subst (iprec_tight m') σ)
            (fdefs_cast (open_lift_defs (toDefs m'.defs) σ ((σ.var .here).sel b)).symm
              (open_lift_ty (andL m'.decs) σ ((σ.var .here).sel b)).symm body))
          (hf _ List.mem_cons_self))
        (freshTailσ σ hf hn) (List.nodup_cons.mp hn).2

/-! ## The two frozen contracts -/

/-- **WIo.** -/
def wIo : WIo := fun _ _ _ _ _ _ _ m σ G Δ inv hp => wIobj m σ G Δ inv hp

/-- **C1gIMo.** -/
def c1gIMo : C1gIMo := fun _ _ _ _ _ _ _ _ _ m σ G Δ invD invB hp =>
  iaccDone m σ
    (trIMems m σ G Δ invD invB (fun D hD => .ty_sub hp (andLProjσ σ m.decs D hD))
      .nil none ⟨rfl⟩ (fun _ _ => rfl) (idefs_nodup m))

end CovOpenProof

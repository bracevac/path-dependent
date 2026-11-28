import CovOpen.Raw

/-!
# Opened selves, and the invariant along a substitution (GDOT-73)

**Provenance.**  The text of this module below its `open` lines is the text of the reviewed
query `notes-gdot/opened-self-query/Q72R1.lean` (SHA-256
`c8456eb911d0fe41e8604127bbd24bf8fafc012731b53e9ceec0618101ba5e71`): its sections "Opened
selves and substitutions" and "The invariant along a substitution", and everything from "Entry
and binder obligations of the invariant, as types" to its end.  The namespace `Q72R1` is
replaced by `CovOpen`; nothing else is changed.  The section of the query with the contract
types over abstract families is in `CovOpen/Contracts.lean`.

* `Op`, `Op.none`, `Op.lift`, `Op.opened`: the opening environment.
* `ext σ p`: a path substitution extended by one variable, which goes to `p`.
* `InvΩ Γ u Θ Ω σ G Δ`: the invariant of the inner family.  All its typings are in the
  **unchanged** judgment `SealSource.STy`.  Its field `decl` tests the **erased** entry of an
  opened self.  That is a condition on arbitrary entries that the first version of the
  proposal did not have: there the test was on the entry itself.  It is a changed, stronger
  auxiliary invariant, not a rewording.
* The types `E0`, `E1`, `E2`, `B1`, `B2` and their inhabitants `e0`, `e1`, `e2`, `b1`, `b2`:
  the entry and binder obligations of the invariant that mention no marked family.
* Facts about unchanged judgments: `no_empty_fdefs`, `evidence_down`, `evidence_member`,
  `path_to_F`, `path_of_F`, `sub_to_F`, `open_lift_ty`, `open_lift_defs`, `ext_id`.
-/

namespace CovOpen

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs)
open SealSource
open RuleAudit
open Coverage
open OpenedRec (FTy FSub FDef FDefs)

/-! ## Opened selves and substitutions -/

/-- An opening environment: for each variable, the path of its singleton when it is the self of
an opened object. -/
def Op (s : Sig) : Type := BVar s .var → Option (Path s)

/-- No opened self. -/
def Op.none {s : Sig} : Op s := fun _ => Option.none

/-- Under an ordinary binder. -/
def Op.lift {s : Sig} (Ω : Op s) : Op (s,x) := fun
  | .here => Option.none
  | .there y => (Ω y).map Path.weaken

/-- Under the self of an opened object whose singleton is `q`. -/
def Op.opened {s : Sig} (Ω : Op s) (q : Path s) : Op (s,x) := fun
  | .here => some q.weaken
  | .there y => (Ω y).map Path.weaken

/-- `σ` extended by one variable, which goes to the path `p`. -/
def ext {s s' : Sig} (σ : PathSubst s s') (p : Path s') : PathSubst (s,x) s' :=
  σ.lift.comp (PathSubst.one p)

/-! ## The invariant along a substitution -/

/-- **`InvΩ`.**  (S1) an ordinary readable variable: its image has the substituted erasure of its
declaration.  (S2) an opened self goes where its path goes.  (S3) a readable opened self: its
image has the substituted declared part of its entry.  (S4) the anchors are claims, along `σ`.
All typings are in the unchanged `STy`. -/
structure InvΩ {s s' : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (Ω : Op s)
    (σ : PathSubst s s') (G : Ctx s') (Δ : SCl s') : Type where
  wit : (y : BVar s .var) → Ω y = Option.none → u y = false →
    STy G Δ (.path (σ.var y)) ((Γ.erase.lookup y).subst σ)
  eqn : ∀ (w : BVar s .var) (q : Path s), Ω w = some q → σ.var w = q.subst σ
  decl : (w : BVar s .var) → (q : Path s) → (D S : Ty s) → Ω w = some q → u w = false →
    Γ.erase.lookup w = .and D S → STy G Δ (.path (σ.var w)) (D.subst σ)
  anch : ∀ (p : Path s) (A : Label) (L U : GTy s), Θ p A = some (L, U) →
    Δ (p.subst σ) A = some (L.erase.subst σ, U.erase.subst σ)

/-! ## Entry and binder obligations of the invariant, as types -/

/-- (E0) The frozen invariant is the new one with no opened self, at the identity. -/
def E0 : Type :=
  {s : Sig} → {Γ : GCtx s} → {u : Av s} → {Θ : GCl s} → {G : Ctx s} → {Δ : SCl s} →
    Inv Γ u Θ G Δ → InvΩ Γ u Θ Op.none (PathSubst.ofRename Rename.id) G Δ

/-- (E1) Entry for the **definitions** of an opened object whose singleton is `q`: the new self
is unreadable, it goes to the image of `q`, and nothing is asked for it. -/
def E1 : Type :=
  {s s' : Sig} → {Γ : GCtx s} → {u : Av s} → {Θ : GCl s} → {Ω : Op s} → {σ : PathSubst s s'} →
    {G : Ctx s'} → {Δ : SCl s'} → InvΩ Γ u Θ Ω σ G Δ → (T' : GTy (s,x)) → (q : Path s) →
    InvΩ (Γ.consSelf (.and (.later T') (.sngl q.weaken))) u.self Θ.lift (Ω.opened q)
      (ext σ (q.subst σ)) G Δ

/-- (E2) Entry for the **function bodies** of an opened object: the new self is readable, and
its typing at the substituted declared body is the argument `W`. -/
def E2 : Type :=
  {s s' : Sig} → {Γ : GCtx s} → {u : Av s} → {Θ : GCl s} → {Ω : Op s} → {σ : PathSubst s s'} →
    {G : Ctx s'} → {Δ : SCl s'} → InvΩ Γ u Θ Ω σ G Δ → (T' : GTy (s,x)) → (q : Path s) →
    STy G Δ (.path (q.subst σ)) (T'.erase.subst (ext σ (q.subst σ))) →
    InvΩ (Γ.consSelf (.and (.later T') (.sngl q.weaken))) u.lift Θ.lift (Ω.opened q)
      (ext σ (q.subst σ)) G Δ

/-- (B1) Under a readable parameter, with no claim. -/
def B1 : Type :=
  {s s' : Sig} → {Γ : GCtx s} → {u : Av s} → {Θ : GCl s} → {Ω : Op s} → {σ : PathSubst s s'} →
    {G : Ctx s'} → {Δ : SCl s'} → InvΩ Γ u Θ Ω σ G Δ → (X : GTy s) →
    InvΩ (Γ.cons X) u.lift Θ.lift Ω.lift σ.lift (G.cons (X.erase.subst σ)) Δ.lift

/-- (B2) Along context stripping. -/
def B2 : Type :=
  {s s' : Sig} → {Γ Γ' : GCtx s} → {u : Av s} → {Θ : GCl s} → {Ω : Op s} →
    {σ : PathSubst s s'} → {G : Ctx s'} → {Δ : SCl s'} → CtxStrip Γ Γ' →
    InvΩ Γ u Θ Ω σ G Δ → InvΩ Γ' u Θ Ω σ G Δ


/-! ## Proofs of the obligations that mention no marked family -/

open NestedRel (retype)
open SrcWeaken (weaken_path)
open SrcSubst (weaken_subst)

theorem ext_here {s s' : Sig} (σ : PathSubst s s') (p : Path s') : (ext σ p).var .here = p := by
  show (Path.var .here : Path (s',x)).subst (PathSubst.one p) = p
  rfl

theorem ext_there {s s' : Sig} (σ : PathSubst s s') (p : Path s') (y : BVar s .var) :
    (ext σ p).var (.there y) = σ.var y := by
  show ((σ.var y).weaken).subst (PathSubst.one p) = σ.var y
  rw [Path.subst_one, Path.weaken_substPath]

/-- A weakened path under the extended substitution. -/
theorem path_weaken_ext {s s' : Sig} (q : Path s) (σ : PathSubst s s') (p : Path s') :
    q.weaken.subst (ext σ p) = q.subst σ := by
  show q.weaken.subst (σ.lift.comp (PathSubst.one p)) = q.subst σ
  rw [← Path.subst_subst, Path.weaken_subst_lift, Path.subst_one, Path.weaken_substPath]

/-- A weakened type under the extended substitution. -/
theorem ty_weaken_ext {s s' : Sig} (T : Ty s) (σ : PathSubst s s') (p : Path s') :
    T.weaken.subst (ext σ p) = T.subst σ := by
  show T.weaken.subst (σ.lift.comp (PathSubst.one p)) = T.subst σ
  rw [← Ty.subst_subst, weaken_subst]
  exact Ty.weaken_substPath (T.subst σ) p

/-- The inverse of `unweaken`. -/
theorem weaken_of_unweaken : ∀ {s : Sig} (p : Path (s,x)) (p₀ : Path s),
    unweaken p = some p₀ → p = p₀.weaken
  | _, .var .here, _, h => nomatch h
  | _, .var (.there y), _, h => by cases Option.some.inj h; rfl
  | _, .sel p a, p₀, h => by
      cases hu : unweaken p with
      | none => rw [unweaken, hu] at h; exact nomatch h
      | some p₁ =>
          rw [unweaken, hu] at h
          cases Option.some.inj h
          rw [weaken_of_unweaken p p₁ hu]
          rfl

/-- A lifted anchor is an old anchor, weakened. -/
theorem lift_anchor {s : Sig} {Θ : GCl s} {p : Path (s,x)} {A : Label} {L U : GTy (s,x)}
    (h : Θ.lift p A = some (L, U)) :
    ∃ (p₀ : Path s) (L₀ U₀ : GTy s), p = p₀.weaken ∧ Θ p₀ A = some (L₀, U₀) ∧
      L = L₀.weaken ∧ U = U₀.weaken := by
  cases hu : unweaken p with
  | none =>
      rw [GCl.lift, CovProof.gcons_at_new Θ _ A hu] at h
      exact nomatch h
  | some p₀ =>
      rw [GCl.lift, CovProof.gcons_at_old Θ _ A hu] at h
      cases hc : Θ p₀ A with
      | none => rw [hc] at h; exact nomatch h
      | some b =>
          obtain ⟨L₀, U₀⟩ := b
          rw [hc] at h
          have e : (L₀.weaken, U₀.weaken) = (L, U) := Option.some.inj h
          exact ⟨p₀, L₀, U₀, weaken_of_unweaken p p₀ hu, hc,
            (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩

/-- A mapped option that is `none`. -/
theorem map_none {α β : Type} {f : α → β} : ∀ {o : Option α}, o.map f = Option.none → o = Option.none
  | Option.none, _ => rfl
  | some _, h => nomatch h

/-- A mapped option that is `some`. -/
theorem map_some {α β : Type} {f : α → β} : ∀ {o : Option α} {b : β}, o.map f = some b →
    ∃ a, o = some a ∧ b = f a
  | Option.none, _, h => nomatch h
  | some a, _, h => ⟨a, rfl, (Option.some.inj h).symm⟩

/-- (E0), proved. -/
def e0 : E0 := fun inv =>
  { wit := fun y _ hu => by
      rw [CoPDotAnn.Ty.subst_id]
      exact inv.wit y hu
    eqn := fun _ _ h => nomatch h
    decl := fun _ _ _ _ h => nomatch h
    anch := fun p A L U h => by
      rw [CoPDotAnn.Path.subst_id, CoPDotAnn.Ty.subst_id, CoPDotAnn.Ty.subst_id]
      exact inv.anch p A L U h }

/-- (B2), proved: stripping keeps the erased context. -/
def b2 : B2 := fun h inv =>
  { wit := fun y hΩ hu => by rw [← h.erase]; exact inv.wit y hΩ hu
    eqn := inv.eqn
    decl := fun w q D S hΩ hu hl => inv.decl w q D S hΩ hu (by rw [h.erase]; exact hl)
    anch := inv.anch }


/-- An intersection that is a weakened type is the intersection of weakened types. -/
theorem weaken_and : ∀ {s : Sig} (T : Ty s) (D S : Ty (s,x)), T.weaken = .and D S →
    ∃ D₀ S₀, T = .and D₀ S₀ ∧ D = D₀.weaken ∧ S = S₀.weaken
  | _, .and A B, D, S, h => by
      have h' : Ty.and A.weaken B.weaken = .and D S := h
      cases h'
      exact ⟨A, B, rfl, rfl, rfl⟩
  | _, .top, _, _, h => nomatch h
  | _, .bot, _, _, h => nomatch h
  | _, .rcd _, _, _, h => nomatch h
  | _, .sel _ _, _, _, h => nomatch h
  | _, .mu _, _, _, h => nomatch h
  | _, .all _ _, _, _, h => nomatch h
  | _, .sngl _, _, _, h => nomatch h

/-- The parts of (E1) and (E2) that do not depend on readability of the new self. -/
theorem open_eqn {s s' : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {Ω : Op s}
    {σ : PathSubst s s'} {G : Ctx s'} {Δ : SCl s'} (inv : InvΩ Γ u Θ Ω σ G Δ) (q : Path s) :
    ∀ (w : BVar (s,x) .var) (q' : Path (s,x)), (Ω.opened q) w = some q' →
      (ext σ (q.subst σ)).var w = q'.subst (ext σ (q.subst σ))
  | .here, q', h => by
      cases Option.some.inj h
      rw [ext_here, path_weaken_ext]
  | .there y, q', h => by
      obtain ⟨q₀, hq₀, e⟩ := map_some (h : (Ω y).map Path.weaken = some q')
      rw [e, ext_there, path_weaken_ext]
      exact inv.eqn y q₀ hq₀

theorem open_anch {s s' : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {Ω : Op s}
    {σ : PathSubst s s'} {G : Ctx s'} {Δ : SCl s'} (inv : InvΩ Γ u Θ Ω σ G Δ) (r : Path s') :
    ∀ (p : Path (s,x)) (A : Label) (L U : GTy (s,x)), Θ.lift p A = some (L, U) →
      Δ (p.subst (ext σ r)) A = some (L.erase.subst (ext σ r), U.erase.subst (ext σ r)) := by
  intro p A L U h
  obtain ⟨p₀, L₀, U₀, hp, hΘ, hL, hU⟩ := lift_anchor h
  rw [hp, hL, hU, path_weaken_ext, GTy.erase_weaken, GTy.erase_weaken, ty_weaken_ext,
    ty_weaken_ext]
  exact inv.anch p₀ A L₀ U₀ hΘ

/-- The witness of an older ordinary variable, under an opened self. -/
def open_wit {s s' : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {Ω : Op s}
    {σ : PathSubst s s'} {G : Ctx s'} {Δ : SCl s'} (inv : InvΩ Γ u Θ Ω σ G Δ) (X : GTy (s,x))
    (q : Path s) (y : BVar s .var) (hΩ : (Ω.opened q) (.there y) = Option.none) (hu : u y = false) :
    STy G Δ (.path ((ext σ (q.subst σ)).var (.there y)))
      (((Γ.consSelf X).erase.lookup (.there y)).subst (ext σ (q.subst σ))) := by
  have e : ((Γ.consSelf X).erase.lookup (.there y)) = (Γ.erase.lookup y).weaken := rfl
  rw [e, ext_there, ty_weaken_ext]
  exact inv.wit y (map_none hΩ) hu

/-- The declared part of an older opened self, under an opened self. -/
def open_decl {s s' : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {Ω : Op s}
    {σ : PathSubst s s'} {G : Ctx s'} {Δ : SCl s'} (inv : InvΩ Γ u Θ Ω σ G Δ) (X : GTy (s,x))
    (q : Path s) (y : BVar s .var) (q' : Path (s,x)) (D S : Ty (s,x))
    (hΩ : (Ω.opened q) (.there y) = some q') (hu : u y = false)
    (hl : (Γ.consSelf X).erase.lookup (.there y) = .and D S) :
    STy G Δ (.path ((ext σ (q.subst σ)).var (.there y))) (D.subst (ext σ (q.subst σ))) := by
  have hΩ' : (Ω y).map Path.weaken = some q' := hΩ
  have e : ((Γ.consSelf X).erase.lookup (.there y)) = (Γ.erase.lookup y).weaken := rfl
  rw [e] at hl
  have hw := weaken_and _ D S hl
  have hD : ∃ D₀ S₀, Γ.erase.lookup y = .and D₀ S₀ ∧ D = D₀.weaken := by
    obtain ⟨D₀, S₀, h₁, h₂, _⟩ := hw
    exact ⟨D₀, S₀, h₁, h₂⟩
  rw [ext_there]
  cases hq : Ω y with
  | none => rw [hq] at hΩ'; exact nomatch hΩ'
  | some q₀ =>
    -- the existential is in `Prop`; the typing is data: recover the components by cases on the type
    cases hT : Γ.erase.lookup y with
    | and D₀ S₀ =>
        have hD' : D = D₀.weaken := by
          obtain ⟨D₁, S₁, h₁, h₂⟩ := hD
          rw [hT] at h₁
          cases h₁
          exact h₂
        rw [hD', ty_weaken_ext]
        exact inv.decl y q₀ D₀ S₀ hq hu hT
    | top => exact absurd hD (fun ⟨_, _, h, _⟩ => by rw [hT] at h; cases h)
    | bot => exact absurd hD (fun ⟨_, _, h, _⟩ => by rw [hT] at h; cases h)
    | rcd _ => exact absurd hD (fun ⟨_, _, h, _⟩ => by rw [hT] at h; cases h)
    | sel _ _ => exact absurd hD (fun ⟨_, _, h, _⟩ => by rw [hT] at h; cases h)
    | mu _ => exact absurd hD (fun ⟨_, _, h, _⟩ => by rw [hT] at h; cases h)
    | all _ _ => exact absurd hD (fun ⟨_, _, h, _⟩ => by rw [hT] at h; cases h)
    | sngl _ => exact absurd hD (fun ⟨_, _, h, _⟩ => by rw [hT] at h; cases h)

/-- (E1), proved. -/
def e1 : E1 := fun inv _ q =>
  { wit := fun y =>
      match y with
      | .here => fun h _ => nomatch h
      | .there y' => fun hΩ hu => open_wit inv _ q y' hΩ hu
    eqn := open_eqn inv q
    decl := fun w =>
      match w with
      | .here => fun _ _ _ _ hu _ => Bool.noConfusion (hu : true = false)
      | .there y' => fun q' D S hΩ hu hl => open_decl inv _ q y' q' D S hΩ hu hl
    anch := open_anch inv _ }

/-- (E2), proved: the typing of the new self at its declared body is the argument. -/
def e2 : E2 := fun inv T' q W =>
  { wit := fun y =>
      match y with
      | .here => fun h _ => nomatch h
      | .there y' => fun hΩ hu => open_wit inv _ q y' hΩ hu
    eqn := open_eqn inv q
    decl := fun w =>
      match w with
      | .here => fun _ D S _ _ hl => by
          have hl' : Ty.and T'.erase (.sngl q.weaken) = .and D S := hl
          cases hl'
          rw [ext_here]
          exact W
      | .there y' => fun q' D S hΩ hu hl => open_decl inv _ q y' q' D S hΩ hu hl
    anch := open_anch inv _ }


/-- The witness of an older ordinary variable, under a parameter. -/
def lift_wit {s s' : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {Ω : Op s}
    {σ : PathSubst s s'} {G : Ctx s'} {Δ : SCl s'} (inv : InvΩ Γ u Θ Ω σ G Δ) (X : GTy s)
    (S : Ty s') (y : BVar s .var) (hΩ : Ω.lift (.there y) = Option.none) (hu : u y = false) :
    STy (G.cons S) Δ.lift (.path (σ.lift.var (.there y)))
      (((Γ.cons X).erase.lookup (.there y)).subst σ.lift) := by
  have e : ((Γ.cons X).erase.lookup (.there y)) = (Γ.erase.lookup y).weaken := rfl
  rw [e, weaken_subst]
  exact weaken_path S (fun _ _ => Option.none) (inv.wit y (map_none hΩ) hu)

/-- The declared part of an older opened self, under a parameter. -/
def lift_decl {s s' : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {Ω : Op s}
    {σ : PathSubst s s'} {G : Ctx s'} {Δ : SCl s'} (inv : InvΩ Γ u Θ Ω σ G Δ) (X : GTy s)
    (S₁ : Ty s') (y : BVar s .var) (q' : Path (s,x)) (D S : Ty (s,x))
    (hΩ : Ω.lift (.there y) = some q') (hu : u y = false)
    (hl : (Γ.cons X).erase.lookup (.there y) = .and D S) :
    STy (G.cons S₁) Δ.lift (.path (σ.lift.var (.there y))) (D.subst σ.lift) := by
  have hΩ' : (Ω y).map Path.weaken = some q' := hΩ
  have e : ((Γ.cons X).erase.lookup (.there y)) = (Γ.erase.lookup y).weaken := rfl
  rw [e] at hl
  have hw := weaken_and _ D S hl
  have hD : ∃ D₀ S₀, Γ.erase.lookup y = .and D₀ S₀ ∧ D = D₀.weaken := by
    obtain ⟨D₀, S₀, h₁, h₂, _⟩ := hw
    exact ⟨D₀, S₀, h₁, h₂⟩
  cases hq : Ω y with
  | none => rw [hq] at hΩ'; exact nomatch hΩ'
  | some q₀ =>
    cases hT : Γ.erase.lookup y with
    | and D₀ S₀ =>
        have hD' : D = D₀.weaken := by
          obtain ⟨D₁, S₁, h₁, h₂⟩ := hD
          rw [hT] at h₁
          cases h₁
          exact h₂
        rw [hD', weaken_subst]
        exact weaken_path S₁ (fun _ _ => Option.none) (inv.decl y q₀ D₀ S₀ hq hu hT)
    | top => exact absurd hD (fun ⟨_, _, h, _⟩ => by rw [hT] at h; cases h)
    | bot => exact absurd hD (fun ⟨_, _, h, _⟩ => by rw [hT] at h; cases h)
    | rcd _ => exact absurd hD (fun ⟨_, _, h, _⟩ => by rw [hT] at h; cases h)
    | sel _ _ => exact absurd hD (fun ⟨_, _, h, _⟩ => by rw [hT] at h; cases h)
    | mu _ => exact absurd hD (fun ⟨_, _, h, _⟩ => by rw [hT] at h; cases h)
    | all _ _ => exact absurd hD (fun ⟨_, _, h, _⟩ => by rw [hT] at h; cases h)
    | sngl _ => exact absurd hD (fun ⟨_, _, h, _⟩ => by rw [hT] at h; cases h)

theorem lift_eqn {s s' : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {Ω : Op s}
    {σ : PathSubst s s'} {G : Ctx s'} {Δ : SCl s'} (inv : InvΩ Γ u Θ Ω σ G Δ) :
    ∀ (w : BVar (s,x) .var) (q' : Path (s,x)), Ω.lift w = some q' →
      σ.lift.var w = q'.subst σ.lift
  | .here, _, h => nomatch h
  | .there y, q', h => by
      obtain ⟨q₀, hq₀, e⟩ := map_some (h : (Ω y).map Path.weaken = some q')
      rw [e, Path.weaken_subst_lift, ← inv.eqn y q₀ hq₀]
      rfl

theorem lift_anch {s s' : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {Ω : Op s}
    {σ : PathSubst s s'} {G : Ctx s'} {Δ : SCl s'} (inv : InvΩ Γ u Θ Ω σ G Δ) :
    ∀ (p : Path (s,x)) (A : Label) (L U : GTy (s,x)), Θ.lift p A = some (L, U) →
      Δ.lift (p.subst σ.lift) A = some (L.erase.subst σ.lift, U.erase.subst σ.lift) := by
  intro p A L U h
  obtain ⟨p₀, L₀, U₀, hp, hΘ, hL, hU⟩ := lift_anchor h
  rw [hp, hL, hU, Path.weaken_subst_lift, GTy.erase_weaken, GTy.erase_weaken, weaken_subst,
    weaken_subst]
  have hu : unweaken ((p₀.subst σ).weaken) = some (p₀.subst σ) :=
    RelBounds.Counter.unweaken_succ (p₀.subst σ)
  rw [SCl.lift, SrcWeaken.cons_at_old Δ _ A hu, inv.anch p₀ A L₀ U₀ hΘ]
  rfl

/-- (B1), proved. -/
def b1 : B1 := fun inv X =>
  { wit := fun y =>
      match y with
      | .here => fun _ _ => retype (weaken_subst _ _).symm (.ty_var rfl)
      | .there y' => fun hΩ hu => lift_wit inv X _ y' hΩ hu
    eqn := lift_eqn inv
    decl := fun w =>
      match w with
      | .here => fun _ _ _ hΩ _ _ => nomatch hΩ
      | .there y' => fun q' D S hΩ hu hl => lift_decl inv X _ y' q' D S hΩ hu hl
    anch := lift_anch inv }

/-! ## Facts about unchanged judgments that the proposal uses -/

/-- The frozen fragment types no empty definition list: the reason for the non-empty child of
the proposed rule. -/
theorem no_empty_fdefs {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {T : Ty s}
    (d : FDefs G Δ r .nil T) : False := nomatch d

/-- Precise evidence goes down one field: from the object at the declaration of a stored
literal, its field path at the opened precise body.  (The step `hp` of the accepted
`selfWit`.) -/
def evidence_down {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {b : Label} {W : Ty (s,x)}
    (h : STy G Δ (.path r) (.rcd (.trm b (.mu W)))) :
    STy G Δ (.path (r.sel b)) (W.substPath (r.sel b)) :=
  .ty_rec_elim (.ty_new_elim h)

/-- Precise evidence for each declaration, from the precise body. -/
def evidence_member {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} (Ds : List (Dec s))
    (h : STy G Δ (.path r) (andL Ds)) (D : Dec s) (hD : D ∈ Ds) : STy G Δ (.path r) (.rcd D) :=
  .ty_sub h (CovProof.andLProj Ds D hD)

/-- Path typings of the fragment and of the accepted judgment are the same thing: the two
accepted conversions. -/
def path_to_F {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s} {T : Ty s}
    (d : STy G Δ (.path p) T) : FTy G Δ (.path p) T := OpenedRec.inclPath d
def path_of_F {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s} {T : Ty s}
    (d : FTy G Δ (.path p) T) : STy G Δ (.path p) T := OpenedSubst.toSpath d
/-- Subtyping of the accepted judgment is subtyping of the fragment. -/
def sub_to_F {s : Sig} {G : Ctx s} {Δ : SCl s} {S T : Ty s} (d : SSub G Δ S T) : FSub G Δ S T :=
  OpenedRec.inclSub' d

/-- The premise of `ty_def_open` for a literal that is inside a substituted body, in the form of
`C1gIM`: opening the lifted substitution at a path is the extended substitution. -/
theorem open_lift_ty {s s' : Sig} (T : Ty (s,x)) (σ : PathSubst s s') (p : Path s') :
    (T.subst σ.lift).substPath p = T.subst (ext σ p) := by
  show (T.subst σ.lift).subst (PathSubst.one p) = T.subst (σ.lift.comp (PathSubst.one p))
  rw [Ty.subst_subst]
theorem open_lift_defs {s s' : Sig} (ds : Defs (s,x)) (σ : PathSubst s s') (p : Path s') :
    (ds.subst σ.lift).substPath p = ds.subst (ext σ p) := by
  show (ds.subst σ.lift).subst (PathSubst.one p) = ds.subst (σ.lift.comp (PathSubst.one p))
  rw [Defs.subst_subst]

/-- The outer entry: at the identity, the extension by a path is the substitution of that path
for the newest variable. -/
theorem ext_id {s : Sig} (p : Path s) :
    ext (PathSubst.ofRename Rename.id) p = PathSubst.one p := by
  apply PathSubst.funext'
  intro y
  cases y with
  | here => exact ext_here _ p
  | there y' => rw [ext_there]; rfl

end CovOpen

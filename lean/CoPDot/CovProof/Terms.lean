import CovProof.Self
import SrcWeaken.Derived
import TermWeaken.Derived
import RelBounds.Open

/-!
# Typing coverage: `C1g`, `C1`, `C3` (GDOT-68, new)

Proofs of the three remaining frozen contracts of `Coverage/Contracts.lean`.

* `trF1`, `trDefs`: by mutual structural recursion on a marked derivation and on the
  definitions of an object.  `trF1 D G Δ inv : STy G Δ D.img T.erase`.  `trDefs` types the image
  definitions of an object by the accepted `SDefs`, with an accumulator for the definitions
  already typed (`AccOK`): a type member by `ty_def_typ`, a function by `ty_def_all` over
  `ty_all_intro` at its translated body, a stored object by `ty_def_new_fresh` at its own
  definitions, with the tightness of its precise body, and a path by `ty_def_path`.
* The object rules.  `obj`: the accepted `ty_new_pub` with the interface tree of the object:
  its definitions (`trDefs`), its tree (`treeNode`), and the third premise: the self at its
  declared type (`selfWit`), carried to the allocation variable by the accepted
  `self_to_alloc_path`, packed by `ty_rec_intro`, then the subsumption in O⁺ along the
  weakening under that variable (`trOSp`).  `letobj`: the accepted `ty_let_tree`, the
  continuation under the relation extended by that typing of the bound variable.
* Terms: `appPathTy`, `appTmTy`, `projTmTy` type the applications and projections of images,
  with the accepted `app_let`, `app2_let` and one more derived rule of that kind,
  `pathAppLet`.
* `c1g : C1g`, `c1 : C1`, `c3 : C3`.  `c1` is `c1g` at the erased context with the variable
  rule; `c3` is `c1` at the empty claim environment with the accepted safety theorems
  (`safeImage_of_sty`).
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
open RelBounds (open_lift)

/-! ## The unreadable set of a stored object -/

theorem keep_there {t : Sig} (c : Bool) (ub : Av t) (y : BVar t .var) :
    (keep c ub : Av (t,x)) (.there y) = ub y := by
  cases c <;> rfl

theorem keep_here {t : Sig} (c : Bool) (ub : Av t) : (keep c ub : Av (t,x)) .here = c := by
  cases c <;> rfl

theorem or_false_split {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

mutual
/-- A sealing with no sealed member has an empty interface tree. -/
theorem flat_of_unsealed : ∀ {s : Sig} (K : GTree s), K.sealed = false →
    (GTree.erase K).flat = []
  | _, .node [] kids, h => by
      have h' : GTrees.sealed kids = false := h
      show ([] : List _) ++ STrees.flatWith (.var .here) (GTrees.erase kids) = []
      rw [flatWith_of_unsealed kids _ h']
      rfl
  | _, .node (_ :: _) _, h => nomatch h
theorem flatWith_of_unsealed : ∀ {t : Sig} (ks : GTrees t) (p : Path t),
    GTrees.sealed ks = false → STrees.flatWith p (GTrees.erase ks) = []
  | _, .nil, _, _ => rfl
  | _, .cons ks b K, p, h => by
      have h' : GTrees.sealed ks = false ∧ GTree.sealed K = false := or_false_split h
      show STrees.flatWith p (GTrees.erase ks)
        ++ (STree.flat (GTree.erase K)).map (fun f => (b :: f.1, instDecl f.2 (p.sel b))) = []
      rw [flatWith_of_unsealed ks p h'.1, flat_of_unsealed K h'.2]
      rfl
end

/-- A typing in the environment with the claims of an empty list is a typing in the lifted
environment. -/
def castClaims {s : Sig} {G : Ctx (s,x)} {Δ : SCl s} {F : List (List Label × SDecl (s,x))}
    (h : F = []) {t : Tm (s,x)} {T : Ty (s,x)} (w : STy G (Δ.cons (claims F)) t T) :
    STy G Δ.lift t T := by
  subst h
  exact w

/-! ## Accumulating the definitions of a literal -/

/-- The accumulator of `trDefs`: nothing yet, or the definitions typed so far. -/
def AccOK {t : Sig} (Gs : Ctx t) (Δs : SCl t) (r : Path t) (ds : Defs t) :
    Option (Ty t) → Type
  | none => PLift (ds = .nil)
  | some T => SDefs Gs Δs r ds T

def pushTy {t : Sig} : Option (Ty t) → Dec t → Ty t
  | none, D => .rcd D
  | some T, D => .and T (.rcd D)

def accO {t : Sig} : Option (Ty t) → List (Dec t) → Option (Ty t)
  | o, [] => o
  | o, D :: Ds => accO (some (pushTy o D)) Ds

theorem accO_some : ∀ {t : Sig} (Ds : List (Dec t)) (T : Ty t),
    accO (some T) Ds = some (Ds.foldl (fun T D => Ty.and T (.rcd D)) T)
  | _, [], _ => rfl
  | _, D :: Ds, T => accO_some Ds (.and T (.rcd D))

/-- One more definition. -/
def stepOK {t : Sig} {Gs : Ctx t} {Δs : SCl t} {r : Path t} {ds₀ : Defs t} :
    (o : Option (Ty t)) → AccOK Gs Δs r ds₀ o → {d : Def t} → {D : Dec t} →
    SDef Gs Δs r d D → ds₀.get d.label = none →
    AccOK Gs Δs r (.cons ds₀ d) (some (pushTy o D))
  | none, ⟨e⟩, _, _, sd, _ => by
      subst e
      exact SDefs.ty_defs_one sd
  | some _, h, _, _, sd, hf => SDefs.ty_defs_cons h sd hf

/-- After one more definition, the labels of the remaining ones are still absent. -/
theorem freshTail {t : Sig} {ds₀ : Defs t} {d : Def t} {L : List (Def t)}
    (hf : ∀ d', d' ∈ d :: L → ds₀.get d'.label = none)
    (hn : ((d :: L).map Def.label).Nodup) :
    ∀ d', d' ∈ L → (Defs.cons ds₀ d).get d'.label = none := by
  intro d' h'
  have hn' : d.label ∉ L.map Def.label ∧ (L.map Def.label).Nodup := List.nodup_cons.mp hn
  show (if d.label = d'.label then some d else ds₀.get d'.label) = none
  have hne : ¬ d.label = d'.label := fun e => hn'.1 (e ▸ List.mem_map_of_mem h')
  rw [if_neg hne]
  exact hf d' (List.mem_cons_of_mem _ h')

theorem decs_ne {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {l : Label}
    {d : GDm t} {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t}
    (m : Mems n Γ ud ub ΘO ΘJ (.cons l d ds) T I ks) : m.decs ≠ [] := by
  cases m <;> intro h <;> cases h

/-- The accumulated definitions of a non-empty object, at its precise body. -/
def accDone {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {l : Label}
    {d : GDm t} {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t}
    (m : Mems n Γ ud ub ΘO ΘJ (.cons l d ds) T I ks) {Gs : Ctx t} {Δs : SCl t} {r : Path t}
    (a : AccOK Gs Δs r (toDefs m.defs) (accO none m.decs)) :
    SDefs Gs Δs r (toDefs m.defs) (andL m.decs) := by
  have e : accO none m.decs = some (andL m.decs) := by
    cases hD : m.decs with
    | nil => exact absurd hD (decs_ne m)
    | cons D Ds => exact accO_some Ds (.rcd D)
  rw [e] at a
  exact a

/-! ## Applications and projections of images -/

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- A path at a non-dependent function type applied to a term: `let x = u in p↑ x : R`. -/
def pathAppLet {p : Path s} {u : Tm s} {S R : Ty s} (hp : STy G Δ (.path p) (.all S R.weaken))
    (hu : STy G Δ u S) : STy G Δ (.lett u (.app p.weaken (.var .here))) R :=
  .ty_let hu
    (retype (open_lift R.weaken)
      (.ty_all_elim (S := S.weaken) (T := R.weaken.rename (Rename.succ (k := .var)).lift)
        (weaken_path S (fun _ _ => none) hp) (.ty_var rfl)))

/-- The image of an application at a path. -/
def appPathTy : {t₁ : Tm s} → {q : Path s} → {S : Ty s} → {T : Ty (s,x)} →
    STy G Δ t₁ (.all S T) → STy G Δ (.path q) S → STy G Δ (App t₁ (.path q)) (T.substPath q)
  | .path _, _, _, _, h₁, h₂ => .ty_all_elim h₁ h₂
  | .val _, _, _, _, h₁, h₂ => app_let h₁ h₂
  | .app _ _, _, _, _, h₁, h₂ => app_let h₁ h₂
  | .lett _ _, _, _, _, h₁, h₂ => app_let h₁ h₂

/-- The image of a non-dependent application. -/
def appTmTy : {t₁ t₂ : Tm s} → {S R : Ty s} →
    STy G Δ t₁ (.all S R.weaken) → STy G Δ t₂ S → STy G Δ (App t₁ t₂) R
  | .path _, .path q, _, R, h₁, h₂ => retype (Ty.weaken_substPath R q) (.ty_all_elim h₁ h₂)
  | .path _, .val _, _, _, h₁, h₂ => pathAppLet h₁ h₂
  | .path _, .app _ _, _, _, h₁, h₂ => pathAppLet h₁ h₂
  | .path _, .lett _ _, _, _, h₁, h₂ => pathAppLet h₁ h₂
  | .val _, .path q, _, R, h₁, h₂ => retype (Ty.weaken_substPath R q) (app_let h₁ h₂)
  | .app _ _, .path q, _, R, h₁, h₂ => retype (Ty.weaken_substPath R q) (app_let h₁ h₂)
  | .lett _ _, .path q, _, R, h₁, h₂ => retype (Ty.weaken_substPath R q) (app_let h₁ h₂)
  | .val _, .val _, _, _, h₁, h₂ => TermWeaken.app2_let h₁ h₂
  | .val _, .app _ _, _, _, h₁, h₂ => TermWeaken.app2_let h₁ h₂
  | .val _, .lett _ _, _, _, h₁, h₂ => TermWeaken.app2_let h₁ h₂
  | .app _ _, .val _, _, _, h₁, h₂ => TermWeaken.app2_let h₁ h₂
  | .app _ _, .app _ _, _, _, h₁, h₂ => TermWeaken.app2_let h₁ h₂
  | .app _ _, .lett _ _, _, _, h₁, h₂ => TermWeaken.app2_let h₁ h₂
  | .lett _ _, .val _, _, _, h₁, h₂ => TermWeaken.app2_let h₁ h₂
  | .lett _ _, .app _ _, _, _, h₁, h₂ => TermWeaken.app2_let h₁ h₂
  | .lett _ _, .lett _ _, _, _, h₁, h₂ => TermWeaken.app2_let h₁ h₂

/-- The image of a projection. -/
def projTmTy : {t : Tm s} → {a : Label} → {T : Ty s} →
    STy G Δ t (.rcd (.trm a T)) → STy G Δ (Proj t a) T
  | .path _, _, _, h => .ty_new_elim h
  | .val _, _, _, h => .ty_let h (.ty_new_elim (.ty_var rfl))
  | .app _ _, _, _, h => .ty_let h (.ty_new_elim (.ty_var rfl))
  | .lett _ _, _, _, h => .ty_let h (.ty_new_elim (.ty_var rfl))

end

/-! ## The parts of the object rules that do not recurse into bodies -/

section
variable {s : Sig} {n : Nat} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {ub : Av (s,x)}
  {ΘO : GCl (s,x)} {l : Label} {d : GDm (s,x)} {ds : GDms (s,x)} {T : GTy (s,x)}
  {I : List (GDecl (s,x))} {ks : GTrees (s,x)}

/-- The relation for the premises of the definitions of a root object: its self is not read. -/
def objInvD (m : Mems n (Γ.consSelf (.later T)) u.self ub ΘO
      (Θ.cons (GTree.anch (.node I ks))) (.cons l d ds) T I ks) {Θ' : GCl (s,x)}
    (G : Ctx s) (Δ : SCl s) (inv : Inv Γ u Θ G Δ)
    (hA : AnchLe Θ' (Δ.cons (claims m.itree.flat))) :
    Inv (Γ.consSelf (.later T)) u.self Θ' (G.consSelf m.prec) (Δ.cons (claims m.itree.flat)) :=
  invUnderSelf inv (.later T) m.prec _ u.self (fun _ h => h)
    (fun h => Bool.noConfusion (h : true = false)) hA

/-- **The self of a root object at its declared type** (step 2). -/
def objSelf (m : Mems n (Γ.consSelf (.later T)) u.self ub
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
def objInvB (m : Mems n (Γ.consSelf (.later T)) u.self u.lift
      (Θ.cons (GTree.anch (.node I ks))) (Θ.cons (GTree.anch (.node I ks))) (.cons l d ds) T I
      ks) (G : Ctx s) (Δ : SCl s) (inv : Inv Γ u Θ G Δ) :
    Inv (Γ.consSelf (.later T)) u.lift (Θ.cons (GTree.anch (.node I ks)))
      (G.consSelf m.prec) (Δ.cons (claims m.itree.flat)) :=
  invUnderSelf inv (.later T) m.prec _ u.lift (fun _ h => h)
    (fun _ => objSelf m G Δ inv) (anchNode inv.anch (.node I ks))

/-- **The allocation variable of a root object at its declared recursive type** (step 4, before
the subsumption). -/
def objAlloc (m : Mems n (Γ.consSelf (.later T)) u.self ub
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
    (m' : Mems n (Γ.consSelf (.later T')) ud.self ub' ΘO.lift ΘJ' (.cons l' d' ds') T' I' ks')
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
/-- **C1g, by recursion on the marked derivation.** -/
def trF1 {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    (D : F1 Γ u Θ e T) → (G : Ctx s) → (Δ : SCl s) → Inv Γ u Θ G Δ → STy G Δ D.img T.erase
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
    (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) → (Gs : Ctx t) → (Δs : SCl t) → (r : Path t) →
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

/-- **C1g.** -/
def c1g : C1g := fun _ _ _ _ _ D G Δ inv => trF1 D G Δ inv

/-- The ordinary relation at the erased context: every variable by the variable rule. -/
def invTop {s : Sig} (Γ : GCtx s) (Δ : SCl s) : Inv Γ Av.none GCl.empty Γ.erase Δ where
  wit := fun _ _ => .ty_var rfl
  anch := fun _ _ _ _ h => nomatch h

/-- **C1.** -/
def c1 : C1 := fun Γ _ _ D Δ => trF1 D Γ.erase Δ (invTop Γ Δ)

/-- **C3.** -/
theorem c3 : C3 := fun _ _ D => safeImage_of_sty (c1 .nil _ _ D SCl.empty)

end CovProof

import CovProof

/-!
# Inversion of a marked derivation along its image (GDOT-69, new)

General facts about the frozen image `Coverage.F1.img`, read backwards.  No rule, image or
contract is changed here; every statement is about the frozen definitions.

* `ofDefs_toDefs`, `unAnd_andL`: a list of definitions is recovered from `toDefs` of it, and a
  list of declarations from `andL` of it.  So the image of an object determines the lists
  `Mems.defs` and `Mems.decs` of its derivation: `mems_defs_eq`, `mems_decs_eq`.
* `App_ne_val`, `Proj_ne_val`, `App_let_val_app`: the shapes of the images of applications and
  projections.
* `inv_lam`: a derivation whose image is a function literal is, under subsumptions and skips,
  the rule `lam`.
* `inv_new`: a derivation whose image is an object literal is, under subsumptions and skips,
  the rule `obj`; the allocation variable of the image has the erased type of the derivation.
* `inv_let_new`: a derivation whose image is `let x = ν(..) in let y = a in b`, where `b` is not
  the application of the two bound variables in the order of `App`, is the rule `letobj`, or the
  rule `lett` over an object.  In both cases the body has a derivation in a context related by
  `Inv` to the target context with the allocation variable at the recursive precise type and
  the claims of the tree of the object.
* `inv_app_lam`: a derivation whose image is `let f = λ(..) in f q` contains a derivation whose
  image is the function literal, in the same context.
* `mems_head_stored`, `mems_head_typ`, `mems_head_fn`: the first member of an object from the
  first definition of its image.
-/

namespace Bench

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovProof
open SrcWeaken
open SrcSubst
open NestedRel (retype)

/-! ## Lists of definitions and declarations from their images -/

/-- The definitions of pinned `Defs`, oldest first, before an accumulator. -/
def ofDefsAux {t : Sig} : Defs t → List (Def t) → List (Def t)
  | .nil, acc => acc
  | .cons ds d, acc => ofDefsAux ds (d :: acc)

/-- The definitions of pinned `Defs`, oldest first. -/
def ofDefs {t : Sig} (ds : Defs t) : List (Def t) := ofDefsAux ds []

theorem ofDefsAux_foldl {t : Sig} : ∀ (L : List (Def t)) (ds : Defs t) (acc : List (Def t)),
    ofDefsAux (L.foldl (fun ds d => Defs.cons ds d) ds) acc = ofDefsAux ds (L ++ acc)
  | [], _, _ => rfl
  | d :: L, ds, acc => by
      show ofDefsAux (L.foldl (fun ds d => Defs.cons ds d) (.cons ds d)) acc = _
      rw [ofDefsAux_foldl L (.cons ds d) acc]
      rfl

/-- **A list of definitions is recovered from its image.** -/
theorem ofDefs_toDefs {t : Sig} (L : List (Def t)) : ofDefs (toDefs L) = L := by
  show ofDefsAux (L.foldl (fun ds d => Defs.cons ds d) .nil) [] = L
  rw [ofDefsAux_foldl L .nil []]
  show L ++ [] = L
  exact List.append_nil L

/-- The declarations of a left-nested intersection of records, before an accumulator. -/
def unAnd {t : Sig} : Ty t → List (Dec t) → List (Dec t)
  | .and T (.rcd D), acc => unAnd T (D :: acc)
  | .rcd D, acc => D :: acc
  | _, acc => acc

theorem unAnd_foldl {t : Sig} : ∀ (Ds : List (Dec t)) (T : Ty t) (acc : List (Dec t)),
    unAnd (Ds.foldl (fun T D => Ty.and T (.rcd D)) T) acc = unAnd T (Ds ++ acc)
  | [], _, _ => rfl
  | D :: Ds, T, acc => by
      show unAnd (Ds.foldl (fun T D => Ty.and T (.rcd D)) (.and T (.rcd D))) acc = _
      rw [unAnd_foldl Ds (.and T (.rcd D)) acc]
      rfl

/-- **A list of declarations is recovered from its left-nested intersection.** -/
theorem unAnd_andL {t : Sig} : ∀ (Ds : List (Dec t)), unAnd (andL Ds) [] = Ds
  | [] => rfl
  | D :: Ds => by
      show unAnd (Ds.foldl (fun T D => Ty.and T (.rcd D)) (.rcd D)) [] = D :: Ds
      rw [unAnd_foldl Ds (.rcd D) []]
      show D :: (Ds ++ []) = D :: Ds
      rw [List.append_nil]

section
variable {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
  {T : GTy t} {I : List (GDecl t)} {ks : GTrees t}

/-- The definitions of a derivation of an object, from the definitions of its image. -/
theorem mems_defs_eq (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) {ds₀ : Defs t}
    (h : toDefs m.defs = ds₀) : m.defs = ofDefs ds₀ := by
  rw [← h, ofDefs_toDefs]

/-- The precise declarations of a derivation of an object, from the annotation of its image. -/
theorem mems_decs_eq (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) {Tp : Ty t}
    (h : m.prec = Tp) : m.decs = unAnd Tp [] := by
  rw [← h]
  exact (unAnd_andL m.decs).symm

end

/-! ## Shapes of applications and projections -/

theorem App_ne_val {s : Sig} (t₁ t₂ : Tm s) (v : Val s) : App t₁ t₂ ≠ .val v := by
  cases t₁ <;> cases t₂ <;> intro h <;> cases h

theorem Proj_ne_val {s : Sig} (t : Tm s) (a : Label) (v : Val s) : Proj t a ≠ .val v := by
  cases t <;> intro h <;> cases h

theorem weaken_ne_here {s : Sig} (p : Path s) : (p.weaken (k := .var)) ≠ .var .here := by
  cases p <;> intro h <;> cases h

/-- An application whose image binds a value and applies the bound variable to a path: the
function is that value. -/
theorem App_let_val_app {s : Sig} {t₁ t₂ : Tm s} {v : Val s} {q : Path (s,x)}
    (h : App t₁ t₂ = .lett (.val v) (.app (.var .here) q)) : t₁ = .val v := by
  cases t₁ with
  | path p =>
      cases t₂ with
      | path q' => cases h
      | val v' =>
          have h' : Tm.lett (.val v') (.app p.weaken (.var .here))
              = .lett (.val v) (.app (.var .here) q) := h
          exact absurd (Tm.app.inj (Tm.lett.inj h').2).1 (weaken_ne_here p)
      | app _ _ => cases h
      | lett _ _ => cases h
  | val v' =>
      cases t₂ with
      | path q' =>
          have h' : Tm.lett (.val v') (.app (.var .here) q'.weaken)
              = .lett (.val v) (.app (.var .here) q) := h
          exact (Tm.lett.inj h').1
      | val _ => cases h
      | app _ _ => cases h
      | lett _ _ => cases h
  | app _ _ => cases t₂ <;> cases h
  | lett _ _ => cases t₂ <;> cases h

/-- An application whose image is two nested `let`s: the innermost body applies the two bound
variables, in the order of `App`. -/
theorem App_let_let {s : Sig} {t₁ t₂ c : Tm s} {a : Tm (s,x)} {b : Tm ((s,x),x)}
    (h : App t₁ t₂ = .lett c (.lett a b)) : b = .app (.var (.there .here)) (.var .here) := by
  cases t₁ with
  | path p => cases t₂ <;> cases h
  | val v₁ =>
      cases t₂ with
      | path q => cases h
      | val v₂ => exact ((Tm.lett.inj (Tm.lett.inj h).2).2).symm
      | app _ _ => exact ((Tm.lett.inj (Tm.lett.inj h).2).2).symm
      | lett _ _ => exact ((Tm.lett.inj (Tm.lett.inj h).2).2).symm
  | app _ _ =>
      cases t₂ with
      | path q => cases h
      | val v₂ => exact ((Tm.lett.inj (Tm.lett.inj h).2).2).symm
      | app _ _ => exact ((Tm.lett.inj (Tm.lett.inj h).2).2).symm
      | lett _ _ => exact ((Tm.lett.inj (Tm.lett.inj h).2).2).symm
  | lett _ _ =>
      cases t₂ with
      | path q => cases h
      | val v₂ => exact ((Tm.lett.inj (Tm.lett.inj h).2).2).symm
      | app _ _ => exact ((Tm.lett.inj (Tm.lett.inj h).2).2).symm
      | lett _ _ => exact ((Tm.lett.inj (Tm.lett.inj h).2).2).symm

theorem Proj_ne_let_let {s : Sig} (t : Tm s) (l : Label) (c : Tm s) (a : Tm (s,x))
    (b : Tm ((s,x),x)) : Proj t l ≠ .lett c (.lett a b) := by
  cases t <;> intro h <;> cases h

theorem Proj_ne_let_app {s : Sig} (t : Tm s) (l : Label) (c : Tm s) (p q : Path (s,x)) :
    Proj t l ≠ .lett c (.app p q) := by
  cases t <;> intro h <;> cases h

/-! ## Function literals -/

/-- **A derivation whose image is a function literal** is the rule `lam`, under subsumptions
and skips. -/
theorem inv_lam : ∀ {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s}
    (D : F1 Γ u Θ e T) {S : Ty s} {t : Tm (s,x)}, D.img = .val (.lam S t) →
    ∃ (Γ' : GCtx s) (T₁ : GTy s) (T₂ : GTy (s,x)) (e' : GTm (s,x)) (_ : CtxStrip Γ Γ')
      (d : F1 (Γ'.cons T₁) u.lift Θ.lift e' T₂), T₁.erase = S ∧ d.img = t
  | _, _, _, _, _, _, .path _, _, _, h => nomatch h
  | _, _, _, _, _, _, .appP _ _, _, _, h => absurd h (App_ne_val _ _ _)
  | _, _, _, _, _, _, .app _ _, _, _, h => absurd h (App_ne_val _ _ _)
  | _, _, _, _, _, _, .proj _, _, _, h => absurd h (Proj_ne_val _ _ _)
  | _, _, _, _, _, _, .lam hs d, _, _, h =>
      ⟨_, _, _, _, hs, d, (Val.lam.inj (Tm.val.inj h)).1, (Val.lam.inj (Tm.val.inj h)).2⟩
  | _, _, _, _, _, _, .sub _ d, _, _, h => inv_lam d h
  | _, _, _, _, _, _, .skip d, _, _, h => inv_lam d h
  | _, _, _, _, _, _, .obj _ _, _, _, h => nomatch h
  | _, _, _, _, _, _, .lett _ _ _, _, _, h => nomatch h
  | _, _, _, _, _, _, .letobj _ _ _, _, _, h => nomatch h

/-! ## Object literals -/

/-- **A derivation whose image is an object literal** is the rule `obj`, under subsumptions and
skips.  The allocation variable of the image, at the recursive precise type and with the claims
of the tree of the object, has the erased type of the derivation. -/
theorem inv_new : ∀ {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s}
    (D : F1 Γ u Θ e T) {Tp : Ty (s,x)} {ds₀ : Defs (s,x)}, D.img = .val (.new Tp ds₀) →
    ∃ (l : Label) (d : GDm (s,x)) (ds : GDms (s,x)) (T' : GTy (s,x)) (I : List (GDecl (s,x)))
      (ks : GTrees (s,x))
      (m : Mems s.length (Γ.consSelf (.later T')) u.self u.lift
        (Θ.cons (GTree.anch (.node I ks))) (Θ.cons (GTree.anch (.node I ks))) (.cons l d ds) T'
        I ks),
      m.prec = Tp ∧ toDefs m.defs = ds₀ ∧
      ∀ (G : Ctx s) (Δ : SCl s), Inv Γ u Θ G Δ →
        Nonempty (STy (G.cons (.mu m.prec)) (Δ.cons (claims m.itree.flat))
          (.path (.var .here)) (T.erase.rename Rename.succ))
  | _, _, _, _, _, _, .path _, _, _, h => nomatch h
  | _, _, _, _, _, _, .appP _ _, _, _, h => absurd h (App_ne_val _ _ _)
  | _, _, _, _, _, _, .app _ _, _, _, h => absurd h (App_ne_val _ _ _)
  | _, _, _, _, _, _, .proj _, _, _, h => absurd h (Proj_ne_val _ _ _)
  | _, _, _, _, _, _, .lam _ _, _, _, h => nomatch h
  | _, _, _, _, _, _, .sub c d, _, _, h => by
      obtain ⟨l, d', ds, T', I, ks, m, h1, h2, h3⟩ := inv_new d h
      exact ⟨l, d', ds, T', I, ks, m, h1, h2, fun G Δ inv => by
        obtain ⟨w⟩ := h3 G Δ inv
        exact ⟨.ty_sub w (rn_sub (trOS c G Δ inv) Rename.succ (CtxRen.succ_cons G _)
          (ClRen.succ_cons Δ _))⟩⟩
  | _, _, _, _, _, _, .skip d, _, _, h => inv_new d h
  | _, _, _, _, _, _, .obj m c, _, _, h =>
      ⟨_, _, _, _, _, _, m, (Val.new.inj (Tm.val.inj h)).1, (Val.new.inj (Tm.val.inj h)).2,
        fun G Δ inv => ⟨trOSp c G Δ inv Rename.succ (CtxRen.succ_cons G _) (ClRen.succ_cons Δ _)
          (objAlloc m G Δ inv)⟩⟩
  | _, _, _, _, _, _, .lett _ _ _, _, _, h => nomatch h
  | _, _, _, _, _, _, .letobj _ _ _, _, _, h => nomatch h

/-! ## A `let` of an object literal -/

/-- **A derivation whose image is `let x = ν(..) in let y = a in b`**, where `b` is not the
application of the two bound variables in the order of `App`: the rule `letobj`, or the rule
`lett` over an object, under subsumptions and skips.  The body has a derivation in a context
related by `Inv` to the target context with the allocation variable at the recursive precise
type and the claims of the tree of the object. -/
theorem inv_let_new : ∀ {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s}
    (D : F1 Γ u Θ e T) {Tp : Ty (s,x)} {ds₀ : Defs (s,x)} {a : Tm (s,x)} {b : Tm ((s,x),x)},
    D.img = .lett (.val (.new Tp ds₀)) (.lett a b) →
    b ≠ .app (.var (.there .here)) (.var .here) →
    ∃ (l : Label) (d : GDm (s,x)) (ds : GDms (s,x)) (T' : GTy (s,x)) (I : List (GDecl (s,x)))
      (ks : GTrees (s,x))
      (m : Mems s.length (Γ.consSelf (.later T')) u.self u.lift
        (Θ.cons (GTree.anch (.node I ks))) (Θ.cons (GTree.anch (.node I ks))) (.cons l d ds) T'
        I ks)
      (Γ₁ : GCtx (s,x)) (Θ₁ : GCl (s,x)) (e₁ : GTm (s,x)) (T₁ : GTy (s,x))
      (db : F1 Γ₁ u.lift Θ₁ e₁ T₁),
      m.prec = Tp ∧ toDefs m.defs = ds₀ ∧ db.img = .lett a b ∧
      ∀ (G : Ctx s) (Δ : SCl s), Inv Γ u Θ G Δ →
        Nonempty (Inv Γ₁ u.lift Θ₁ (G.cons (.mu m.prec)) (Δ.cons (claims m.itree.flat)))
  | _, _, _, _, _, _, .path _, _, _, _, _, h, _ => nomatch h
  | _, _, _, _, _, _, .appP _ _, _, _, _, _, h, hb => absurd (App_let_let h) hb
  | _, _, _, _, _, _, .app _ _, _, _, _, _, h, hb => absurd (App_let_let h) hb
  | _, _, _, _, _, _, .proj _, _, _, _, _, h, _ => absurd h (Proj_ne_let_let _ _ _ _ _)
  | _, _, _, _, _, _, .lam _ _, _, _, _, _, h, _ => nomatch h
  | _, _, _, _, _, _, .sub _ d, _, _, _, _, h, hb => inv_let_new d h hb
  | _, _, _, _, _, _, .skip d, _, _, _, _, h, hb => inv_let_new d h hb
  | _, _, _, _, _, _, .obj _ _, _, _, _, _, h, _ => nomatch h
  | _, _, _, _, _, _, .lett (u := u) hs db d₂, _, _, _, _, h, _ => by
      obtain ⟨l, d', ds, T', I, ks, m, e1, e2, e3⟩ := inv_new d₂ (Tm.lett.inj h).1
      exact ⟨l, d', ds, T', I, ks, m, _, _, _, _, db, e1, e2, (Tm.lett.inj h).2,
        fun G Δ inv => by
          obtain ⟨w⟩ := e3 G Δ inv
          exact ⟨invUnderVar (invStrip hs inv) _ (.mu m.prec) (claims m.itree.flat) u.lift
            (fun _ h => h) (fun _ => w) (anchLiftCons inv.anch _)⟩⟩
  | _, _, _, _, _, _, .letobj (u := u) (T := T) (I := I) (ks := ks) m hs db, _, _, _, _, h, _ =>
      ⟨_, _, _, _, _, _, m, _, _, _, _, db,
        (Val.new.inj (Tm.val.inj (Tm.lett.inj h).1)).1,
        (Val.new.inj (Tm.val.inj (Tm.lett.inj h).1)).2, (Tm.lett.inj h).2,
        fun G Δ inv => ⟨invUnderVar (invStrip hs inv) (.mu T) (.mu m.prec) _ u.lift
          (fun _ h => h) (fun _ => objAlloc m G Δ inv) (anchNode inv.anch (.node I ks))⟩⟩

/-! ## A `let` of a function literal applied to a path -/

/-- **A derivation whose image is `let f = λ(..) in f q`** contains a derivation whose image is
the function literal, in the same context: the function of an application, or the bound term of
a `let`. -/
theorem inv_app_lam : ∀ {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s}
    (D : F1 Γ u Θ e T) {S : Ty s} {t : Tm (s,x)} {q : Path (s,x)},
    D.img = .lett (.val (.lam S t)) (.app (.var .here) q) →
    ∃ (e' : GTm s) (T' : GTy s) (d : F1 Γ u Θ e' T'), d.img = .val (.lam S t)
  | _, _, _, _, _, _, .path _, _, _, _, h => nomatch h
  | _, _, _, _, _, _, .appP d₁ _, _, _, _, h => ⟨_, _, d₁, App_let_val_app h⟩
  | _, _, _, _, _, _, .app d₁ _, _, _, _, h => ⟨_, _, d₁, App_let_val_app h⟩
  | _, _, _, _, _, _, .proj _, _, _, _, h => absurd h (Proj_ne_let_app _ _ _ _ _)
  | _, _, _, _, _, _, .lam _ _, _, _, _, h => nomatch h
  | _, _, _, _, _, _, .sub _ d, _, _, _, h => inv_app_lam d h
  | _, _, _, _, _, _, .skip d, _, _, _, h => inv_app_lam d h
  | _, _, _, _, _, _, .obj _ _, _, _, _, h => nomatch h
  | _, _, _, _, _, _, .lett _ _ d₂, _, _, _, h => ⟨_, _, d₂, (Tm.lett.inj h).1⟩
  | _, _, _, _, _, _, .letobj _ _ _, _, _, _, h => nomatch (Tm.val.inj (Tm.lett.inj h).1)

/-! ## The first member of an object -/

section
variable {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
  {T : GTy t} {I : List (GDecl t)} {ks : GTrees t}

/-- The first definition of the image is an object literal: the first member is a stored
object. -/
theorem mems_head_stored (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) {b₀ : Label} {Tp : Ty (t,x)}
    {ds₀ : Defs (t,x)} {rest : List (Def t)}
    (h : m.defs = .trm b₀ (.defv (.new Tp ds₀)) :: rest) :
    ∃ (l' : Label) (d' : GDm (t,x)) (ds' : GDms (t,x)) (T' : GTy (t,x))
      (I' : List (GDecl (t,x))) (ks' : GTrees (t,x))
      (m' : Mems n (Γ.consSelf (.later T')) ud.self (keep (GTree.sealed (.node I' ks')) ub)
        ΘO.lift (ΘJ.cons (GTree.anch (.node I' ks'))) (.cons l' d' ds') T' I' ks'),
      m'.prec = Tp ∧ toDefs m'.defs = ds₀ := by
  cases m with
  | nil => cases h
  | sealed _ _ _ _ => cases h
  | plain _ _ _ _ => cases h
  | fn _ _ _ _ _ => cases h
  | stored m' _ _ _ =>
      have h1 := (List.cons.inj h).1
      have h2 := Rhs.defv.inj (Def.trm.inj h1).2
      exact ⟨_, _, _, _, _, _, m', (Val.new.inj h2).1, (Val.new.inj h2).2⟩
  | pathm _ _ _ _ => cases h

/-- The first definition of the image is a type definition: the first member is a type member,
sealed or plain, and the rest is a derivation in the same context. -/
theorem mems_head_typ (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) {A₀ : Label} {V₀ : Ty t}
    {rest : List (Def t)} (h : m.defs = .typ A₀ V₀ :: rest) :
    ∃ (ds' : GDms t) (T' : GTy t) (I' : List (GDecl t)) (ks' : GTrees t)
      (m₁ : Mems n Γ ud ub ΘO ΘJ ds' T' I' ks') (D : Dec t),
      m₁.defs = rest ∧ m.decs = D :: m₁.decs := by
  cases m with
  | nil => cases h
  | sealed _ _ m₁ _ => exact ⟨_, _, _, _, m₁, _, (List.cons.inj h).2, rfl⟩
  | plain _ _ m₁ _ => exact ⟨_, _, _, _, m₁, _, (List.cons.inj h).2, rfl⟩
  | fn _ _ _ _ _ => cases h
  | stored _ _ _ _ => cases h
  | pathm _ _ _ _ => cases h

/-- The first definition of the image is a function literal: the first member is a function,
and the rest is a derivation in the same context. -/
theorem mems_head_fn (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) {a₀ : Label} {S₀ : Ty t}
    {t₀ : Tm (t,x)} {rest : List (Def t)}
    (h : m.defs = .trm a₀ (.defv (.lam S₀ t₀)) :: rest) :
    ∃ (Γ' : GCtx t) (T₁ : GTy t) (T₂ : GTy (t,x)) (e : GTm (t,x)) (_ : CtxStrip Γ Γ')
      (db : F1 (Γ'.cons T₁) ub.lift ΘO.lift e T₂) (ds' : GDms t) (T' : GTy t)
      (I' : List (GDecl t)) (ks' : GTrees t) (m₁ : Mems n Γ ud ub ΘO ΘJ ds' T' I' ks'),
      T₁.erase = S₀ ∧ db.img = t₀ ∧ m₁.defs = rest ∧
        m.decs = .trm a₀ (.all T₁.erase T₂.erase) :: m₁.decs := by
  cases m with
  | nil => cases h
  | sealed _ _ _ _ => cases h
  | plain _ _ _ _ => cases h
  | fn hs db _ m₁ _ =>
      have h1 := (List.cons.inj h).1
      have h2 := Rhs.defv.inj (Def.trm.inj h1).2
      have ha : _ = a₀ := (Def.trm.inj h1).1
      subst ha
      exact ⟨_, _, _, _, hs, db, _, _, _, _, m₁, (Val.lam.inj h2).1, (Val.lam.inj h2).2,
        (List.cons.inj h).2, rfl⟩
  | stored _ _ _ _ => cases h
  | pathm _ _ _ _ => cases h

end

end Bench

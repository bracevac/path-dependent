import LetDecomp.Boundary

/-!
# The parts of a typing of a `let` and of a value (GDOT-57, new)

**A `let`.**  The judgment has two rules that conclude a `let`: the ordinary rule `ty_let` and
the allocation rule `ty_let_tree`; and subsumption.  `LetView G Δ t₀ u U` is the faithful sum:

```text
ordinary di du w        w.app (ty_let di du)                 di : t₀ : T,   du : u : V↑ under z : T
tree M hds hM hu w      w.app (ty_let_tree M hds hM hu)      t₀ = ν(T) ds
```

with the actual premises and the actual comparisons around the rule, in their order.

* `letView d`: the view of an actual derivation, by structural recursion (`letViewAt`, total on
  all typings, with a result type computed from the term).  `letView_let`, `letView_tree`,
  `letView_sub`: its three equations.
* **Reconstruction** (`letView_typing`): `(letView d).typing = d`.  No premise is replaced, no
  comparison is removed, no decomposition equation is assumed.
* `letView_wraps`, `letView_tree_wraps`: the view of a rule under given comparisons is those
  data.

**The allocation rule has no certificate** (`tree_not_tm`): `tmOK` of it is `False`, and
comparisons around a `let` are not read, so the same under any comparisons.  This is about
this certificate.  It is not a statement about typability, and no inversion of an uncertified
derivation of a `let` into the ordinary rule is stated.

**The parts of a certified typing of a `let`** (`LetParts`, `letParts d hd`): the type of the
initializer, the result type of the rule, the two premises and the comparisons.  The tree
branch is discharged by `hd`.

* `letParts_typing`: `(letParts d hd).typing = d`, where `typing` is
  `wraps.app (ty_let init cont)`.
* `letParts_wraps`, `letParts_of_eq`: at a derivation of the displayed form the parts are the
  displayed data.
* `LetParts.typing_tm`: `tmOK P.typing ↔ tmOK P.init ∧ tmOK P.cont`.  The comparisons are data
  and carry no condition here.  `letParts_tm`: both certificates, from `hd`.

**A value.**  `ValView G Δ v U`: the function introduction or the literal introduction, under
comparisons.  `valView d`, `valView_typing` (reconstruction), `valView_fn_wraps`.

* **A literal has no certificate** (`lit_not_tm`, `val_lit_not_tm`): no derivation at a
  literal value is certified.  **A `let` of a literal has no certificate**
  (`let_lit_not_tm`), by the ordinary rule (its initializer typing is a typing of a literal),
  by the allocation rule, and under any comparisons.
* **The parts of a typing of a function value** (`LamParts`, `lamParts d`): the codomain, the
  actual typing of the body, and the comparisons from the function type to the type of the
  derivation.  Total: at a function value the literal rule does not apply.
  `lamParts_typing`: reconstruction.  `lamParts_wraps`.  `LamParts.typing_tm`,
  `lamParts_tm`: the certificate of the derivation is that of the body.
* `noWraps w`: the list of comparisons is empty.
-/

namespace StoppedBase

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl LStep Lookups)
open SealSource
open SelfAlloc (IsPath)
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore
open PreciseSel
open DeclSub
open ClassSubst
open TermClass
open FnStore
open FnAlloc
open DeclCall
open FnCompare
open SubCall
open SubAlloc
open PathLet
open LetInit
open LetAlloc
open LetFrames
open LetDecomp

/-! ## The view of a typing of a `let` -/

/-- **The form of a typing of a `let`**: the ordinary rule or the allocation rule, with the
actual premises, under the actual comparisons. -/
inductive LetView {s : Sig} (G : Ctx s) (Δ : SCl s) : Tm s → Tm (s,x) → Ty s → Type where
  | ordinary {t₀ : Tm s} {u : Tm (s,x)} {T V U : Ty s} :
      GTy G Δ t₀ T → GTy (G.cons T) Δ.lift u V.weaken → Wraps G Δ V U → LetView G Δ t₀ u U
  | tree {T : Ty (s,x)} {ds : Defs (s,x)} {u : Tm (s,x)} {V U : Ty s} (M : STree s) :
      GDefs (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T →
      TreeTy s.length G Δ T ds M →
      GTy (G.cons (.mu T)) (Δ.cons (claims M.flat)) u V.weaken →
      Wraps G Δ V U → LetView G Δ (.val (.new T ds)) u U

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- **The typing that a view makes.** -/
def LetView.typing : {t₀ : Tm s} → {u : Tm (s,x)} → {U : Ty s} → LetView G Δ t₀ u U →
    GTy G Δ (.lett t₀ u) U
  | _, _, _, .ordinary di du w => w.app (.ty_let di du)
  | _, _, _, .tree M hds hM hu w => w.app (.ty_let_tree M hds hM hu)

/-- One more comparison around a view. -/
def LetView.sub : {t₀ : Tm s} → {u : Tm (s,x)} → {U U' : Ty s} → LetView G Δ t₀ u U →
    GSub G Δ U U' → LetView G Δ t₀ u U'
  | _, _, _, _, .ordinary di du w, c => .ordinary di du (.snoc w c)
  | _, _, _, _, .tree M hds hM hu w, c => .tree M hds hM hu (.snoc w c)

/-- The type of the view of a typing, by its term: at a `let` the view, at any other term
nothing. -/
def LetViewAt (G : Ctx s) (Δ : SCl s) : Tm s → Ty s → Type
  | .lett t₀ u, U => LetView G Δ t₀ u U
  | .path _, _ => PUnit
  | .val _, _ => PUnit
  | .app _ _, _ => PUnit

end

/-- **The view of a typing**, by structural recursion on the derivation. -/
def letViewAt : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    GTy G Δ e U → LetViewAt G Δ e U
  | _, _, _, _, _, .ty_var _ => PUnit.unit
  | _, _, _, _, _, .ty_all_intro _ => PUnit.unit
  | _, _, _, _, _, .ty_all_elim _ _ => PUnit.unit
  | _, _, _, _, _, .ty_new_intro _ => PUnit.unit
  | _, _, _, _, _, .ty_new_elim _ => PUnit.unit
  | _, _, _, _, _, .ty_rcd_intro _ => PUnit.unit
  | _, _, _, _, _, .ty_let d₁ du => LetView.ordinary d₁ du .nil
  | _, _, _, _, _, .ty_sngl _ _ => PUnit.unit
  | _, _, _, _, _, .ty_path_elim _ _ => PUnit.unit
  | _, _, _, _, _, .ty_rec_intro _ => PUnit.unit
  | _, _, _, _, _, .ty_rec_elim _ => PUnit.unit
  | _, _, _, _, _, .ty_and_intro _ _ => PUnit.unit
  | _, _, _, .path _, _, .ty_sub _ _ => PUnit.unit
  | _, _, _, .val _, _, .ty_sub _ _ => PUnit.unit
  | _, _, _, .app _ _, _, .ty_sub _ _ => PUnit.unit
  | _, G, Δ, .lett t₀ u, _, .ty_sub (T := T) d c => (letViewAt d : LetView G Δ t₀ u T).sub c
  | _, _, _, _, _, .ty_claim _ => PUnit.unit
  | _, _, _, _, _, .ty_let_tree M hds hM hu => LetView.tree M hds hM hu .nil

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- **The view of an actual typing of a `let`.** -/
def letView {t₀ : Tm s} {u : Tm (s,x)} {U : Ty s} (d : GTy G Δ (.lett t₀ u) U) :
    LetView G Δ t₀ u U :=
  letViewAt d

/-- At the ordinary rule: its premises, and no comparison. -/
theorem letView_let {t₀ : Tm s} {u : Tm (s,x)} {T V : Ty s} (di : GTy G Δ t₀ T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) :
    letView (.ty_let di du) = .ordinary di du .nil := rfl

/-- At the allocation rule: its tree, its premises, and no comparison. -/
theorem letView_tree {T : Ty (s,x)} {ds : Defs (s,x)} {u : Tm (s,x)} {V : Ty s} (M : STree s)
    (hds : GDefs (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T)
    (hM : TreeTy s.length G Δ T ds M)
    (hu : GTy (G.cons (.mu T)) (Δ.cons (claims M.flat)) u V.weaken) :
    letView (.ty_let_tree M hds hM hu) = .tree M hds hM hu .nil := rfl

/-- At subsumption: the view of the premise, with one more comparison. -/
theorem letView_sub {t₀ : Tm s} {u : Tm (s,x)} {T U : Ty s} (d : GTy G Δ (.lett t₀ u) T)
    (c : GSub G Δ T U) : letView (.ty_sub d c) = (letView d).sub c := rfl

/-- One more comparison is the subsumption rule on the typing of the view. -/
theorem view_sub_typing : {t₀ : Tm s} → {u : Tm (s,x)} → {U U' : Ty s} →
    (v : LetView G Δ t₀ u U) → (c : GSub G Δ U U') → (v.sub c).typing = .ty_sub v.typing c
  | _, _, _, _, .ordinary _ _ _, _ => rfl
  | _, _, _, _, .tree _ _ _ _ _, _ => rfl

/-- **Reconstruction**: the view gives back the derivation. -/
theorem letView_typing {t₀ : Tm s} {u : Tm (s,x)} :
    {U : Ty s} → (d : GTy G Δ (.lett t₀ u) U) → (letView d).typing = d
  | _, .ty_let _ _ => rfl
  | _, .ty_sub d c =>
      (view_sub_typing (letView d) c).trans
        (congrArg (fun z => GTy.ty_sub z c) (letView_typing d))
  | _, .ty_let_tree _ _ _ _ => rfl

/-- **The view of the ordinary rule under given comparisons is those data.** -/
theorem letView_wraps {t₀ : Tm s} {u : Tm (s,x)} {T V : Ty s} (di : GTy G Δ t₀ T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) :
    {U : Ty s} → (w : Wraps G Δ V U) → letView (w.app (.ty_let di du)) = .ordinary di du w
  | _, .nil => rfl
  | _, .snoc w c => by
      rw [app_snoc, letView_sub, letView_wraps di du w]
      rfl

/-- The view of the allocation rule under given comparisons is those data. -/
theorem letView_tree_wraps {T : Ty (s,x)} {ds : Defs (s,x)} {u : Tm (s,x)} {V : Ty s}
    (M : STree s) (hds : GDefs (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T)
    (hM : TreeTy s.length G Δ T ds M)
    (hu : GTy (G.cons (.mu T)) (Δ.cons (claims M.flat)) u V.weaken) :
    {U : Ty s} → (w : Wraps G Δ V U) →
      letView (w.app (.ty_let_tree M hds hM hu)) = .tree M hds hM hu w
  | _, .nil => rfl
  | _, .snoc w c => by
      rw [app_snoc, letView_sub, letView_tree_wraps M hds hM hu w]
      rfl

/-! ## The allocation rule has no certificate -/

/-- **The allocation rule is not certified, under any comparisons.** -/
theorem tree_not_tm {T : Ty (s,x)} {ds : Defs (s,x)} {u : Tm (s,x)} {V U : Ty s} (M : STree s)
    (hds : GDefs (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T)
    (hM : TreeTy s.length G Δ T ds M)
    (hu : GTy (G.cons (.mu T)) (Δ.cons (claims M.flat)) u V.weaken) (w : Wraps G Δ V U) :
    ¬ tmOK (w.app (.ty_let_tree M hds hM hu)) :=
  fun h => (tmOK_wraps_let w (.ty_let_tree M hds hM hu)).mp h

/-! ## The parts of a certified typing of a `let` -/

/-- **The parts of an ordinary `let` under comparisons**: the type of the initializer, the
result type of the rule, the two premises, the comparisons. -/
structure LetParts (G : Ctx s) (Δ : SCl s) (t₀ : Tm s) (u : Tm (s,x)) (U : Ty s) : Type where
  /-- The type of the initializer. -/
  T : Ty s
  /-- The result type of the `let` rule. -/
  V : Ty s
  /-- The initializer typing. -/
  init : GTy G Δ t₀ T
  /-- The continuation typing. -/
  cont : GTy (G.cons T) Δ.lift u V.weaken
  /-- The subsumptions around the `let` rule, in their order. -/
  wraps : Wraps G Δ V U

/-- The typing that the parts make. -/
def LetParts.typing {t₀ : Tm s} {u : Tm (s,x)} {U : Ty s} (P : LetParts G Δ t₀ u U) :
    GTy G Δ (.lett t₀ u) U :=
  P.wraps.app (.ty_let P.init P.cont)

/-- **The certificate of the typing of the parts**: those of the two premises.  The
comparisons carry no condition. -/
theorem LetParts.typing_tm {t₀ : Tm s} {u : Tm (s,x)} {U : Ty s} (P : LetParts G Δ t₀ u U) :
    tmOK P.typing ↔ tmOK P.init ∧ tmOK P.cont :=
  let_init_input P.init P.cont P.wraps

/-- The parts of a certified view: the tree branch has no certificate. -/
def LetView.parts : {t₀ : Tm s} → {u : Tm (s,x)} → {U : Ty s} → (v : LetView G Δ t₀ u U) →
    tmOK v.typing → LetParts G Δ t₀ u U
  | _, _, _, .ordinary di du w, _ => ⟨_, _, di, du, w⟩
  | _, _, _, .tree M hds hM hu w, h => False.elim (tree_not_tm M hds hM hu w h)

theorem view_parts_typing : {t₀ : Tm s} → {u : Tm (s,x)} → {U : Ty s} →
    (v : LetView G Δ t₀ u U) → (h : tmOK v.typing) → (v.parts h).typing = v.typing
  | _, _, _, .ordinary _ _ _, _ => rfl
  | _, _, _, .tree M hds hM hu w, h => False.elim (tree_not_tm M hds hM hu w h)

theorem view_parts_of_eq {t₀ : Tm s} {u : Tm (s,x)} {T V U : Ty s} (v : LetView G Δ t₀ u U)
    (h : tmOK v.typing) (di : GTy G Δ t₀ T) (du : GTy (G.cons T) Δ.lift u V.weaken)
    (w : Wraps G Δ V U) (e : v = .ordinary di du w) : v.parts h = ⟨T, V, di, du, w⟩ := by
  subst e
  rfl

/-- **The parts of a certified actual typing of a `let`.** -/
def letParts {t₀ : Tm s} {u : Tm (s,x)} {U : Ty s} (d : GTy G Δ (.lett t₀ u) U) (hd : tmOK d) :
    LetParts G Δ t₀ u U :=
  (letView d).parts ((congrArg tmOK (letView_typing d)).mpr hd)

/-- **Reconstruction**: the comparisons around the `let` rule on the two premises are the
derivation. -/
theorem letParts_typing {t₀ : Tm s} {u : Tm (s,x)} {U : Ty s} (d : GTy G Δ (.lett t₀ u) U)
    (hd : tmOK d) : (letParts d hd).typing = d :=
  (view_parts_typing (letView d) _).trans (letView_typing d)

/-- **At the ordinary rule under given comparisons the parts are those data.** -/
theorem letParts_wraps {t₀ : Tm s} {u : Tm (s,x)} {T V U : Ty s} (di : GTy G Δ t₀ T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) (w : Wraps G Δ V U)
    (hd : tmOK (w.app (.ty_let di du))) :
    letParts (w.app (.ty_let di du)) hd = ⟨T, V, di, du, w⟩ :=
  view_parts_of_eq _ _ di du w (letView_wraps di du w)

/-- **For a derivation equal to the displayed form.** -/
theorem letParts_of_eq {t₀ : Tm s} {u : Tm (s,x)} {T V U : Ty s}
    (d : GTy G Δ (.lett t₀ u) U) (hd : tmOK d) (di : GTy G Δ t₀ T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) (w : Wraps G Δ V U)
    (he : d = w.app (.ty_let di du)) : letParts d hd = ⟨T, V, di, du, w⟩ := by
  subst he
  exact letParts_wraps di du w hd

/-- **The certificates of the two premises**, from the certificate of the derivation. -/
theorem letParts_tm {t₀ : Tm s} {u : Tm (s,x)} {U : Ty s} (d : GTy G Δ (.lett t₀ u) U)
    (hd : tmOK d) : tmOK (letParts d hd).init ∧ tmOK (letParts d hd).cont :=
  (letParts d hd).typing_tm.mp ((congrArg tmOK (letParts_typing d hd)).mpr hd)

end

/-! ## The view of a typing of a value -/

/-- **The form of a typing of a value**: the function introduction or the literal introduction,
with the actual premise, under the actual comparisons. -/
inductive ValView {s : Sig} (G : Ctx s) (Δ : SCl s) : Val s → Ty s → Type where
  | fn {S : Ty s} {b : Tm (s,x)} {B : Ty (s,x)} {U : Ty s} :
      GTy (G.cons S) Δ.lift b B → Wraps G Δ (.all S B) U → ValView G Δ (.lam S b) U
  | lit {T : Ty (s,x)} {ds : Defs (s,x)} {U : Ty s} :
      GDefs (G.consSelf T) Δ.lift (.var .here) ds T → Wraps G Δ (.mu T) U →
      ValView G Δ (.new T ds) U

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- **The typing that a view makes.** -/
def ValView.typing : {v : Val s} → {U : Ty s} → ValView G Δ v U → GTy G Δ (.val v) U
  | _, _, .fn db w => w.app (.ty_all_intro db)
  | _, _, .lit h w => w.app (.ty_new_intro h)

/-- One more comparison around a view. -/
def ValView.sub : {v : Val s} → {U U' : Ty s} → ValView G Δ v U → GSub G Δ U U' →
    ValView G Δ v U'
  | _, _, _, .fn db w, c => .fn db (.snoc w c)
  | _, _, _, .lit h w, c => .lit h (.snoc w c)

/-- The type of the view of a typing, by its term: at a value the view, at any other term
nothing. -/
def ValViewAt (G : Ctx s) (Δ : SCl s) : Tm s → Ty s → Type
  | .val v, U => ValView G Δ v U
  | .path _, _ => PUnit
  | .lett _ _, _ => PUnit
  | .app _ _, _ => PUnit

end

/-- **The view of a typing**, by structural recursion on the derivation. -/
def valViewAt : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {e : Tm s} → {U : Ty s} →
    GTy G Δ e U → ValViewAt G Δ e U
  | _, _, _, _, _, .ty_var _ => PUnit.unit
  | _, _, _, _, _, .ty_all_intro d => ValView.fn d .nil
  | _, _, _, _, _, .ty_all_elim _ _ => PUnit.unit
  | _, _, _, _, _, .ty_new_intro h => ValView.lit h .nil
  | _, _, _, _, _, .ty_new_elim _ => PUnit.unit
  | _, _, _, _, _, .ty_rcd_intro _ => PUnit.unit
  | _, _, _, _, _, .ty_let _ _ => PUnit.unit
  | _, _, _, _, _, .ty_sngl _ _ => PUnit.unit
  | _, _, _, _, _, .ty_path_elim _ _ => PUnit.unit
  | _, _, _, _, _, .ty_rec_intro _ => PUnit.unit
  | _, _, _, _, _, .ty_rec_elim _ => PUnit.unit
  | _, _, _, _, _, .ty_and_intro _ _ => PUnit.unit
  | _, _, _, .path _, _, .ty_sub _ _ => PUnit.unit
  | _, G, Δ, .val v, _, .ty_sub (T := T) d c => (valViewAt d : ValView G Δ v T).sub c
  | _, _, _, .app _ _, _, .ty_sub _ _ => PUnit.unit
  | _, _, _, .lett _ _, _, .ty_sub _ _ => PUnit.unit
  | _, _, _, _, _, .ty_claim _ => PUnit.unit
  | _, _, _, _, _, .ty_let_tree _ _ _ _ => PUnit.unit

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- **The view of an actual typing of a value.** -/
def valView {v : Val s} {U : Ty s} (d : GTy G Δ (.val v) U) : ValView G Δ v U :=
  valViewAt d

theorem valView_fn {S : Ty s} {b : Tm (s,x)} {B : Ty (s,x)} (db : GTy (G.cons S) Δ.lift b B) :
    valView (.ty_all_intro db) = .fn db .nil := rfl

theorem valView_lit {T : Ty (s,x)} {ds : Defs (s,x)}
    (h : GDefs (G.consSelf T) Δ.lift (.var .here) ds T) :
    valView (.ty_new_intro h) = .lit h .nil := rfl

theorem valView_sub {v : Val s} {T U : Ty s} (d : GTy G Δ (.val v) T) (c : GSub G Δ T U) :
    valView (.ty_sub d c) = (valView d).sub c := rfl

theorem val_sub_typing : {v : Val s} → {U U' : Ty s} → (vv : ValView G Δ v U) →
    (c : GSub G Δ U U') → (vv.sub c).typing = .ty_sub vv.typing c
  | _, _, _, .fn _ _, _ => rfl
  | _, _, _, .lit _ _, _ => rfl

/-- **Reconstruction**: the view gives back the derivation. -/
theorem valView_typing {v : Val s} :
    {U : Ty s} → (d : GTy G Δ (.val v) U) → (valView d).typing = d
  | _, .ty_all_intro _ => rfl
  | _, .ty_new_intro _ => rfl
  | _, .ty_sub d c =>
      (val_sub_typing (valView d) c).trans
        (congrArg (fun z => GTy.ty_sub z c) (valView_typing d))

/-- The view of a function introduction under given comparisons is those data. -/
theorem valView_fn_wraps {S : Ty s} {b : Tm (s,x)} {B : Ty (s,x)}
    (db : GTy (G.cons S) Δ.lift b B) :
    {U : Ty s} → (w : Wraps G Δ (.all S B) U) →
      valView (w.app (.ty_all_intro db)) = .fn db w
  | _, .nil => rfl
  | _, .snoc w c => by
      rw [app_snoc, valView_sub, valView_fn_wraps db w]
      rfl

/-! ## Certificates at a value -/

/-- **Comparisons around a typing of a value are not read.** -/
theorem tmOK_wraps_val {v : Val s} {T U : Ty s} (w : Wraps G Δ T U) (d : GTy G Δ (.val v) T) :
    tmOK (w.app d) ↔ tmOK d :=
  ⟨fun h => ((tmOK_wraps_iff w d).mp h).1,
    fun h => (tmOK_wraps_iff w d).mpr ⟨h, fun hp => False.elim hp⟩⟩

/-- **The literal introduction is not certified, under any comparisons.** -/
theorem lit_not_tm {T : Ty (s,x)} {ds : Defs (s,x)} {U : Ty s}
    (h : GDefs (G.consSelf T) Δ.lift (.var .here) ds T) (w : Wraps G Δ (.mu T) U) :
    ¬ tmOK (w.app (.ty_new_intro h)) :=
  fun ht => (tmOK_wraps_val w (.ty_new_intro h)).mp ht

theorem view_lit_not_tm {T : Ty (s,x)} {ds : Defs (s,x)} {U : Ty s} :
    (vv : ValView G Δ (.new T ds) U) → ¬ tmOK vv.typing
  | .lit h w => lit_not_tm h w

/-- **No derivation at a literal value is certified.** -/
theorem val_lit_not_tm {T : Ty (s,x)} {ds : Defs (s,x)} {U : Ty s}
    (d : GTy G Δ (.val (.new T ds)) U) : ¬ tmOK d :=
  fun h => view_lit_not_tm (valView d) ((congrArg tmOK (valView_typing d)).mpr h)

theorem view_let_lit_not_tm {T : Ty (s,x)} {ds : Defs (s,x)} {u : Tm (s,x)} {U : Ty s} :
    (v : LetView G Δ (.val (.new T ds)) u U) → ¬ tmOK v.typing
  | .ordinary di du w => fun h => val_lit_not_tm di ((let_init_input di du w).mp h).1
  | .tree M hds hM hu w => tree_not_tm M hds hM hu w

/-- **No derivation at a `let` of a literal value is certified**: by the ordinary rule, by the
allocation rule, under any comparisons. -/
theorem let_lit_not_tm {T : Ty (s,x)} {ds : Defs (s,x)} {u : Tm (s,x)} {U : Ty s}
    (d : GTy G Δ (.lett (.val (.new T ds)) u) U) : ¬ tmOK d :=
  fun h => view_let_lit_not_tm (letView d) ((congrArg tmOK (letView_typing d)).mpr h)

/-! ## The parts of a typing of a function value -/

/-- **The parts of a function introduction under comparisons**: the codomain, the actual typing
of the body, and the comparisons from the function type to the type of the derivation. -/
structure LamParts (G : Ctx s) (Δ : SCl s) (S : Ty s) (b : Tm (s,x)) (U : Ty s) : Type where
  /-- The codomain of the function type before the comparisons. -/
  cod : Ty (s,x)
  /-- The typing of the body. -/
  body : GTy (G.cons S) Δ.lift b cod
  /-- The subsumptions around the introduction rule, in their order. -/
  wraps : Wraps G Δ (.all S cod) U

/-- The typing that the parts make. -/
def LamParts.typing {S : Ty s} {b : Tm (s,x)} {U : Ty s} (L : LamParts G Δ S b U) :
    GTy G Δ (.val (.lam S b)) U :=
  L.wraps.app (.ty_all_intro L.body)

/-- **The certificate of the typing of the parts is that of the body.** -/
theorem LamParts.typing_tm {S : Ty s} {b : Tm (s,x)} {U : Ty s} (L : LamParts G Δ S b U) :
    tmOK L.typing ↔ tmOK L.body :=
  tmOK_wraps_val L.wraps (.ty_all_intro L.body)

/-- The parts of a view at a function value. -/
def ValView.lam {S : Ty s} {b : Tm (s,x)} {U : Ty s} : ValView G Δ (.lam S b) U →
    LamParts G Δ S b U
  | .fn db w => ⟨_, db, w⟩

theorem view_lam_typing {S : Ty s} {b : Tm (s,x)} {U : Ty s} :
    (vv : ValView G Δ (.lam S b) U) → vv.lam.typing = vv.typing
  | .fn _ _ => rfl

/-- **The parts of an actual typing of a function value.** -/
def lamParts {S : Ty s} {b : Tm (s,x)} {U : Ty s} (d : GTy G Δ (.val (.lam S b)) U) :
    LamParts G Δ S b U :=
  (valView d).lam

/-- **Reconstruction**: the comparisons around the introduction rule on the body are the
derivation. -/
theorem lamParts_typing {S : Ty s} {b : Tm (s,x)} {U : Ty s}
    (d : GTy G Δ (.val (.lam S b)) U) : (lamParts d).typing = d :=
  (view_lam_typing (valView d)).trans (valView_typing d)

/-- At the introduction rule under given comparisons the parts are those data. -/
theorem lamParts_wraps {S : Ty s} {b : Tm (s,x)} {B : Ty (s,x)} {U : Ty s}
    (db : GTy (G.cons S) Δ.lift b B) (w : Wraps G Δ (.all S B) U) :
    lamParts (w.app (.ty_all_intro db)) = ⟨B, db, w⟩ := by
  unfold lamParts
  rw [valView_fn_wraps db w]
  rfl

/-- **The certificate of a typing of a function value is that of its body.** -/
theorem lamParts_tm {S : Ty s} {b : Tm (s,x)} {U : Ty s} (d : GTy G Δ (.val (.lam S b)) U) :
    tmOK d ↔ tmOK (lamParts d).body :=
  ⟨fun h => (lamParts d).typing_tm.mp ((congrArg tmOK (lamParts_typing d)).mpr h),
    fun h => (congrArg tmOK (lamParts_typing d)).mp ((lamParts d).typing_tm.mpr h)⟩

/-- **The list of comparisons is empty.** -/
def noWraps {T : Ty s} : {U : Ty s} → Wraps G Δ T U → Prop
  | _, .nil => True
  | _, .snoc _ _ => False

end

end StoppedBase

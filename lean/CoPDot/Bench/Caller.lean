import Bench.Inversion
import GDOT69Contracts

/-!
# The opened-body caller is not the image of a marked derivation (GDOT-69, new)

* `caller_not_image`: no derivation of the frozen marked fragment `F1`, at the empty context,
  of any gDOT term at any gDOT type, has the image `ReachSubst.P`.
* `caller_not_member : ¬ Nonempty GDOT69.CallerMembership`: the frozen contract, whose witness
  has such a derivation, is not inhabited.  This is `caller_not_image` at the witness.

**The argument.**  Let `D` be a marked derivation with image `P`,

```text
P = let o = ν(o : {B : o.B..o.B}) { B = o.B } in
    let h = λ(x : {B : ⊤..⊤}).
              ν(z : {g : μ(w. W_x)}) { g = ν(w : W_x) { C = w.C; f = λ(u : z.g.C). u; a = … } }
    in h o
```

where `W_x` declares `f : ∀(u : z.g.C) w.C`.  The image is read backwards with the lemmas of
`Bench/Inversion.lean`: the outer `let` is `letobj`, or `lett` over `obj`; the inner `let` is an
application or a `let` whose function is a derivation with the function literal as image; that
is `lam`; its body is `obj`; the only member of that object is a stored object; its second
member is a function whose body `db` has the image `u`, a parameter type that erases to
`z.g.C` and a result type that erases to `w.C`.  Here `w` is the self of the stored object: the
frozen rule `Mems.stored` types a stored object at its own self.

Along the way the relation `Inv` is built with the accepted functions of GDOT-68, exactly as
`trF1` builds it, over the target context with the precise types of the image:

```text
o : μ(o. {B : o.B..o.B}),  x : {B : ⊤..⊤},  z :ˢ {g : μ(w. W_x)},  w :ˢ W_x,  u : z.g.C
```

with the claims of the trees of the two root objects, whatever the sealings of `D` are.  The
accepted coverage theorem `trF1` then gives a target derivation of `u : w.C` there, and the
accepted soundness theorem `sty_sound` refutes it in the accepted model `M1` (the members of the
value `w` are empty, all other members are full), at `o, x ↦ o; z ↦ z; w ↦ w; u ↦ o`:
`z.g.C` denotes all values and `w.C` none.

**The claims.**  The sealings of `D` are not inspected.  The accepted `treeNode` gives the tree
judgment of the target for each root object, and the claims of every fitting tree of the two
literals are true in the model (`o_tree_satCl`, `z_tree_satCl`): a lower bound holds because the
member at the anchor is full, and an upper bound by the accepted soundness of justification
mode, since it is above a definition `o.B` or `w.C` at an anchor whose member is full.  This is
the argument of the accepted `SubstBoundary/Trees.lean`, in the contexts of this program.
-/

namespace Bench.Caller

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovProof
open SubstBoundary
open ReachSubst (OBody dO vO lamV erevX callTm P)
open TermSubst (x4 TB lC)
open SelfAlloc (lg lB)
open SrcWeaken (la)

/-! ## The environments -/

abbrev r1 : Env M1 (([] : Sig),x) := econs (e0 M1) Vl.o
abbrev r2 : Env M1 ((([] : Sig),x),x) := econs r1 Vl.o
abbrev r3 : Env M1 (((([] : Sig),x),x),x) := econs r2 Vl.z
/-- The self of the stored literal at the value of `z.g`. -/
abbrev rt : Env M1 ((((([] : Sig),x),x),x),x) := econs r3 Vl.g
/-- The self of the stored literal at the fresh value. -/
abbrev r4 : Env M1 ((((([] : Sig),x),x),x),x) := econs r3 Vl.w

theorem full_r1 : Full r1 := full_econs full_e0 (v := Vl.o) (by intro h; cases h)
theorem full_r2 : Full r2 := full_econs full_r1 (v := Vl.o) (by intro h; cases h)
theorem full_r3 : Full r3 := full_econs full_r2 (v := Vl.z) (by intro h; cases h)
theorem full_rt : Full rt := full_econs full_r3 (v := Vl.g) (by intro h; cases h)

theorem sat0 : Sat (e0 M1) Ctx.nil := fun y => nomatch y

/-! ## The initializer: every fitting tree -/

/-- The type member that the initializer defines is `B = o.B`. -/
theorem dO_get_typ {t : Sig} {A A' : Label} {V : Ty (t,x)}
    (h : (dO (t := t)).get A = some (.typ A' V)) : V = .sel (.var .here) lB := by
  simp only [Defs.get, Def.label] at h
  split at h
  · cases h
    rfl
  · cases h

/-- The initializer stores no literal. -/
theorem dO_get_new {t : Sig} {b b' : Label} {T' : Ty ((t,x),x)} {ds' : Defs ((t,x),x)}
    (h : (dO (t := t)).get b = some (.trm b' (.defv (.new T' ds')))) : False := by
  simp only [Defs.get, Def.label] at h
  split at h <;> cases h

theorem no_kids_o {n : Nat} {t : Sig} {G : Ctx (t,x)} {Δ : SCl (t,x)} {p : Path (t,x)} :
    ∀ {ks : STrees (t,x)}, KidsTy n G Δ (dO (t := t)) ks → ∀ f, f ∈ STrees.flatWith p ks → False
  | _, .nil, _, hf => by cases hf
  | _, .cons _ hb _, _, _ => dO_get_new hb

/-- What justification mode reads is true at `(o)`, at the boundary of the initializer. -/
theorem jvalid_o (N : Path (([] : Sig),x) → Label → Option (Ty (([] : Sig),x) × Ty (([] : Sig),x))) :
    JValid (M := M1) 0 r1 (Ctx.nil.consSelf OBody) (SCl.empty.cons N) where
  root := fun y _ => by
    cases y with
    | here => exact ⟨fun _ h => h, fun _ h => h⟩
    | there y => exact nomatch y
  lower := fun l _ _ _ _ _ _ => full_eval full_r1 l
  upper := fun _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)

/-- Every declaration of a fitting tree of the initializer has an upper bound that denotes all
values, at `(o)`. -/
theorem o_flat_full : ∀ {M : STree ([] : Sig)}, TreeTy 0 Ctx.nil SCl.empty OBody dO M →
    ∀ f, f ∈ M.flat → ∀ v, den (M := M1) f.2.U r1 v
  | _, .node (I := I) (kids := kids) hget _ _ hup hk, f, hf, v => by
      have hf' : f ∈ I.map (fun e => (([] : List Label), e))
          ++ STrees.flatWith (.var .here) kids := hf
      rcases List.mem_append.mp hf' with h | h
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        have hV := dO_get_typ (hget e he)
        have hs := jsub_sound (hup e he) r1 (jvalid_o _) v
        apply hs
        rw [hV]
        exact full_r1 .here
      · exact (no_kids_o hk f h).elim

/-- **The claims of every fitting tree of the initializer are true at `(o)`.** -/
theorem o_tree_satCl {Tp : Ty (([] : Sig),x)} {ds : Defs (([] : Sig),x)} {M : STree ([] : Sig)}
    (h1 : Tp = OBody) (h2 : ds = dO) (dt : TreeTy 0 Ctx.nil SCl.empty Tp ds M) :
    SatCl (M := M1) r1 (SCl.empty.cons (claims M.flat)) := by
  subst h1
  subst h2
  exact satCl_cons (satCl_empty (e0 M1)) Vl.o _ (fun l A L U h => by
    obtain ⟨f, hf, _, rfl⟩ := claims_mem _ l A L U h
    exact ⟨fun _ _ => full_eval full_r1 l, fun v _ => o_flat_full dt f hf v⟩)

/-! ## The returned literal: every fitting tree -/

/-- `z` is in the denotation of its precise type `{g : μ(w. W_x)}`: its field is `g`. -/
theorem z_ok : den (M := M1) (TrrAt x4) r3 Vl.z :=
  ⟨⟨⟨fun _ h => h, fun _ h => h⟩, fun a r _ happ => (no_app1 _ _ a r happ).elim⟩,
    fun a r _ happ => (no_app1 _ _ a r happ).elim⟩

/-- The fresh self `w` is in the denotation of `W_x`. -/
theorem w_ok : den (M := M1) (WrAt x4) r4 Vl.w :=
  ⟨⟨⟨fun _ h => h, fun _ h => h⟩, fun a r _ happ => (no_app1 _ _ a r happ).elim⟩,
    fun a r _ happ => (no_app1 _ _ a r happ).elim⟩

/-- The variable of level two in the scope of the stored self is the enclosing self. -/
theorem level_two : ∀ (y : BVar ((((([] : Sig),x),x),x),x) .var), level y = 2 →
    y = .there .here
  | .here, h => absurd h (by decide)
  | .there .here, _ => rfl
  | .there (.there .here), h => absurd h (by decide)
  | .there (.there (.there .here)), h => absurd h (by decide)
  | .there (.there (.there (.there y))), _ => nomatch y

section
variable {G₂ : Ctx ((([] : Sig),x),x)}

/-- What justification mode reads is true at `(o, x, z, g)`, at the boundary of the returned
literal. -/
theorem jvalid_child {Δ' : SCl (((([] : Sig),x),x),x)} (hU : Upper (M := M1) 2 r3 Δ')
    (N : Path ((((([] : Sig),x),x),x),x) → Label →
      Option (Ty ((((([] : Sig),x),x),x),x) × Ty ((((([] : Sig),x),x),x),x))) :
    JValid (M := M1) 2 rt ((G₂.consSelf (TrrAt x4)).consSelf (WrAt x4)) (Δ'.cons N) where
  root := fun y hy => by
    rw [level_two y hy]
    exact (den_weaken (TrrAt x4) r3 Vl.g Vl.z).mpr z_ok
  lower := fun l _ _ _ _ _ _ => full_eval full_rt l
  upper := upper_cons hU (by decide) Vl.g N

/-- Every declaration of a fitting tree of the stored literal has an upper bound that denotes
all values, at `(o, x, z, g)`. -/
theorem child_full {Δ' : SCl (((([] : Sig),x),x),x)} (hU : Upper (M := M1) 2 r3 Δ') :
    ∀ {M' : STree (((([] : Sig),x),x),x)},
      TreeTy 2 (G₂.consSelf (TrrAt x4)) Δ' (WrAt x4) dnr M' →
      ∀ f, f ∈ M'.flat → ∀ v, den (M := M1) f.2.U rt v
  | _, .node (I := I) (kids := kids) hget _ _ hup hk, f, hf, v => by
      have hf' : f ∈ I.map (fun e => (([] : List Label), e))
          ++ STrees.flatWith (.var .here) kids := hf
      rcases List.mem_append.mp hf' with h | h
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        have hV := dnr_get_typ (hget e he)
        have hs := jsub_sound (hup e he) rt (jvalid_child hU _) v
        apply hs
        rw [hV]
        exact full_rt .here
      · exact (no_grandkids hk f h).elim

/-- The same for the children of the root, flattened at `(o, x, z)`. -/
theorem kids_full {Δ' : SCl (((([] : Sig),x),x),x)} (hU : Upper (M := M1) 2 r3 Δ') :
    ∀ {ks : STrees (((([] : Sig),x),x),x)},
      KidsTy 2 (G₂.consSelf (TrrAt x4)) Δ' (drrAt x4) ks →
      ∀ f, f ∈ STrees.flatWith (.var .here) ks → ∀ v, den (M := M1) f.2.U r3 v
  | _, .nil, _, hf, _ => by cases hf
  | _, .cons (ks := ks) (b := b) (M := M') hk hb dt, f, hf, v => by
      have hf' : f ∈ STrees.flatWith (.var .here) ks
          ++ (STree.flat M').map (fun f => (b :: f.1, instDecl f.2 ((Path.var .here).sel b))) :=
        hf
      rcases List.mem_append.mp hf' with h | h
      · exact kids_full hU hk f h v
      · obtain ⟨f', hf'', rfl⟩ := List.mem_map.mp h
        obtain ⟨rfl, rfl⟩ := drr_get_new hb
        exact (den_substPath f'.2.U ((Path.var .here).sel b) r3 v).mpr
          (child_full hU dt f' hf'' v)

/-- Every flattened declaration of a fitting tree of the returned literal has an upper bound
that denotes all values, at `(o, x, z)`. -/
theorem z_flat_full {Δ₂ : SCl ((([] : Sig),x),x)} (h2 : SatCl (M := M1) r2 Δ₂) :
    ∀ {M : STree ((([] : Sig),x),x)}, TreeTy 2 G₂ Δ₂ (TrrAt x4) (drrAt x4) M →
      ∀ f, f ∈ M.flat → ∀ v, den (M := M1) f.2.U r3 v
  | _, .node (I := I) (kids := kids) hget _ _ _ hk, f, hf, v => by
      have hf' : f ∈ I.map (fun e => (([] : List Label), e))
          ++ STrees.flatWith (.var .here) kids := hf
      rcases List.mem_append.mp hf' with h | h
      · obtain ⟨e, he, _⟩ := List.mem_map.mp h
        exact (drr_get_typ (hget e he)).elim
      · exact kids_full (upper_cons (upper_of_satCl h2 2) (Nat.le_refl 2) Vl.z _) hk f h v

/-- **The claims of every fitting tree of the returned literal are true at `(o, x, z)`**, over
any true claim environment at `(o, x)`. -/
theorem z_tree_satCl {Δ₂ : SCl ((([] : Sig),x),x)} (h2 : SatCl (M := M1) r2 Δ₂)
    {Tp : Ty (((([] : Sig),x),x),x)} {ds : Defs (((([] : Sig),x),x),x)}
    {M : STree ((([] : Sig),x),x)} (h1 : Tp = TrrAt x4) (h3 : ds = drrAt x4)
    (dt : TreeTy 2 G₂ Δ₂ Tp ds M) : SatCl (M := M1) r3 (Δ₂.cons (claims M.flat)) := by
  subst h1
  subst h3
  exact satCl_cons h2 Vl.z _ (fun l A L U h => by
    obtain ⟨f, hf, _, rfl⟩ := claims_mem _ l A L U h
    exact ⟨fun _ _ => full_eval full_r3 l, fun v _ => z_flat_full h2 dt f hf v⟩)

end

/-! ## The theorem -/

/-- **The opened-body caller is not the image of a marked derivation**, of any term at any
type. -/
theorem caller_not_image {e : GTm []} {T : GTy []} (D : F1top .nil e T) : D.img ≠ P := by
  intro himg
  -- the outer `let`: the initializer and the body
  have hb : callTm ≠ Tm.app (.var (.there .here)) (.var .here) := by
    intro h
    cases h
  obtain ⟨_, _, _, _, Io, kso, mo, Γ₁, Θ₁, e₁, T₁', db₁, hpo, hdo, himg₁, hInv⟩ :=
    inv_let_new D himg hb
  have inv₀ := invTop GCtx.nil SCl.empty
  obtain ⟨inv₁⟩ := hInv Ctx.nil SCl.empty inv₀
  have hcl1 : SatCl (M := M1) r1 (SCl.empty.cons (claims mo.itree.flat)) :=
    o_tree_satCl hpo hdo (treeNode mo Ctx.nil SCl.empty inv₀.anch)
  have hsat1 : Sat (M := M1) r1 (Ctx.nil.cons (.mu mo.prec)) := by
    rw [hpo]
    exact sat_cons sat0 ⟨fun _ h => h, fun _ h => h⟩
  -- the inner `let`: the function literal
  obtain ⟨_, _, dh, hdh⟩ := inv_app_lam db₁ himg₁
  obtain ⟨Γ₁', T₁x, T₂x, ex, hs₁, dx, hT₁x, hdx⟩ := inv_lam dh hdh
  have inv₂ := invParam (invStrip hs₁ inv₁) T₁x T₁x.erase rfl
  have hsat2 : Sat (M := M1) r2 ((Ctx.nil.cons (.mu mo.prec)).cons T₁x.erase) := by
    rw [hT₁x]
    exact sat_cons hsat1 ⟨fun _ _ => (fun h => nomatch h), fun _ _ => trivial⟩
  have hcl2 : SatCl (M := M1) r2 (SCl.empty.cons (claims mo.itree.flat)).lift :=
    satCl_lift hcl1 Vl.o
  -- its body: the returned literal
  obtain ⟨_, _, _, Tz, Iz, ksz, mz, hpz, hdz, _⟩ := inv_new dx hdx
  have hcl3 := z_tree_satCl hcl2 hpz hdz
    (treeNode mz ((Ctx.nil.cons (.mu mo.prec)).cons T₁x.erase) _ inv₂.anch)
  have hsat3 : Sat (M := M1) r3
      (((Ctx.nil.cons (.mu mo.prec)).cons T₁x.erase).consSelf mz.prec) := by
    rw [hpz]
    exact sat_consSelf hsat2 z_ok
  have invD₃ := objInvD mz _ _ inv₂ (anchNode inv₂.anch (.node Iz ksz))
  have invB₃ := objInvB mz _ _ inv₂
  -- its only member: the stored literal
  have hdz' : mz.defs = [.trm lg (.defv (.new (WrAt x4) dnr))] := mems_defs_eq mz hdz
  obtain ⟨_, _, _, Tw, Iw, ksw, mw, hpw, hdw⟩ := mems_head_stored mz hdz'
  have invB₄ := invUnderSelf invB₃ (.later Tw) mw.prec (fun _ _ => none)
    (keep (GTree.sealed (.node Iw ksw)) _)
    (fun y h => (keep_there _ _ y).symm.trans h)
    (fun h => childSelf mw ((keep_here _ _).symm.trans h) _ _ invD₃)
    (anchLift invB₃.anch)
  have hsat4 : Sat (M := M1) r4
      ((((Ctx.nil.cons (.mu mo.prec)).cons T₁x.erase).consSelf mz.prec).consSelf mw.prec) := by
    rw [hpw]
    exact sat_consSelf hsat3 w_ok
  have hcl4 := satCl_lift hcl3 Vl.w
  -- the members of the stored literal: the type member, then the function `f`
  have hdw' : mw.defs =
      [.typ lC (.sel (.var .here) lC),
       .trm lf (.defv (.lam (.sel ((Path.var (.there .here)).sel lg) lC) (.path (.var .here)))),
       .trm la (.defv (.lam .top (.path (.var .here))))] := mems_defs_eq mw hdw
  obtain ⟨_, _, _, _, m₁, D₁, hd₁, hdecs_w⟩ := mems_head_typ mw hdw'
  obtain ⟨Γ₄', T₁, T₂, eb, hs₄, db, _, _, _, _, m₂, hT₁, hdb, _, hdecs₁⟩ := mems_head_fn m₁ hd₁
  have hdecs : D₁ :: Dec.trm lf (.all T₁.erase T₂.erase) :: m₂.decs =
      [.typ lC (.sel (.var .here) lC) (.sel (.var .here) lC),
       .trm lf (.all (.sel ((Path.var (.there .here)).sel lg) lC)
         (.sel (.var (.there .here)) lC)),
       .trm la (.all .top (.sel x4 lB))] := by
    rw [← hdecs₁, ← hdecs_w]
    exact mems_decs_eq mw hpw
  have hT₂ : T₂.erase = .sel (.var (.there .here)) lC :=
    (Ty.all.inj (Dec.trm.inj (List.cons.inj (List.cons.inj hdecs).2).1).2).2
  -- the body of `f`: `u : w.C`, refuted in the model
  have inv₅ := invParam (invStrip hs₄ invB₄) T₁ T₁.erase rfl
  have hty := trF1 db _ _ inv₅
  have hu : den (M := M1) T₁.erase r4 Vl.o := by
    rw [hT₁]
    exact fun h => nomatch h
  have hden := sty_sound hty (.var .here) hdb (econs r4 Vl.o) (sat_cons hsat4 hu)
    (satCl_lift hcl4 Vl.o)
  rw [hT₂] at hden
  have hden' : Vl.w ≠ Vl.w := hden
  exact hden' rfl

/-- **The frozen caller contract is not inhabited.** -/
theorem caller_not_member : ¬ Nonempty GDOT69.CallerMembership := by
  rintro ⟨⟨_, _, D, himg, _⟩⟩
  exact caller_not_image D himg

end Bench.Caller

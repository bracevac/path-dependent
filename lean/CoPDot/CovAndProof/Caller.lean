import CovAndProof.Inversion

/-!
# Ported from `Bench/Caller.lean` (GDOT-71, new)

Generated.  The declarations of the accepted module `Bench/Caller.lean` that mention a marked family the
extension replaces, or a declaration ported before, with the names of the families replaced
(`OP`, `OS`, `OSp`, `F1`, `F1top`, `Mems` by `OPa`, `OSa`, `OSpa`, `F1a`, `F1atop`, `Memsa`) and
the names of the contracts and of their inhabitants given the suffix `a`.  The statements and
the proofs are otherwise the accepted text.  The other declarations of that module are used as
they are, from the namespace `Bench`.

Ported: `caller_not_image`.

`caller_not_member`, which is about the frozen contract `GDOT69.CallerMembership`, is not
ported.  The model facts of `Bench/Caller.lean` (the environments, the claims of every fitting
tree) do not mention a marked family and are used as they are; `z_ok` and `w_ok` are written
with their namespace, since the opened `SubstBoundary` has declarations of the same names.
-/



namespace CovAndProof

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
open CovProof
open CovAnd
open Bench
open Bench.Caller


/-! ## The theorem -/

/-- **The opened-body caller is not the image of a marked derivation**, of any term at any
type. -/
theorem caller_not_image {e : GTm []} {T : GTy []} (D : F1atop .nil e T) : D.img ≠ P := by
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
    exact sat_consSelf hsat2 Bench.Caller.z_ok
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
    exact sat_consSelf hsat3 Bench.Caller.w_ok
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

end CovAndProof

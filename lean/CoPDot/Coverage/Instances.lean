import Coverage.Contracts
import SealSourceOld.Examples
import ResultSource.Candidate

/-!
# Two marked derivations and their images (GDOT-67, new)

The two instances of `coverage-contract.md` 4.1, 4.2 and 5.1, as marked `F1` derivations, with
their forgetting images and **the equalities of their computed images with the accepted
programs**, checked by the kernel.

* `D_cyc`: the cyclic-method program.  gDOT term `cyc_e`, at the type `⊤`.  The member `A` of
  its object is **sealed**; the application is read as a `let` of a root object (`letobj`).
  `D_cyc_img : D_cyc.img = SealSourceOld.Examples.cyc_prog`, the accepted definition, imported
  unchanged.
* `D_ret`: the nested returned cyclic object.  gDOT term `ret_e`, at the type `⊤`.  The root
  object has no type member; the object stored at `n` has its member `A` **sealed**, so its
  self is unreadable in the body of its method, (S).  Both applications of a function literal
  are read as `let`s; the object is typed by `F1.obj`.
  `D_ret_img : D_ret.img = NestedValues.Interface.ret_prog`, the accepted definition
  (`ResultCore/Target.lean`), which is the program of the accepted
  `ResultSource.Candidate.ret_src`.
* `cycMems`: the definitions `{A = z.A; m = λ(v : z.A). v}` at
  `{A : ▷⊤..▷⊤} ∧ ({m : ∀(v : z.A) z.A} ∧ ⊤)`, with `A` sealed, for any parameters of the object
  discipline whose anchors for bounds are those of the object's own sealing; used for the root
  of `D_cyc` and for the stored object of `D_ret`.
* `D_cyc_forget`, `D_ret_forget`: the transcribed derivations.
* `D_ret_img_safe`: the image of `D_ret` is safe, from the accepted `ret_src` and the accepted
  safety theorems, through the equality of terms.  The accepted derivation of the cyclic-method
  program in the current judgment (`NestedSource.Retained.cyc_src`) is in another accepted
  project and is not copied; no such statement is made here for `D_cyc`.

These are instances.  They prove none of the general contracts.
-/

namespace Coverage.Instances

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage

/-! ## Labels, types, terms -/

abbrev LA : Label := .typ 0
abbrev lm : Label := .trm 0
abbrev ln : Label := .trm 1

/-- `z.A`, under the self. -/
abbrev zA {t : Sig} : GTy (t,x) := .sel (.var .here) LA

/-- `∀(v : z.A) z.A`, under the self. -/
abbrev Fm {t : Sig} : GTy (t,x) := .all zA (.sel (.var (.there .here)) LA)

/-- The object type of the cyclic object, under its self: `{A : ▷⊤..▷⊤} ∧ ({m : ∀(v : z.A) z.A}
∧ ⊤)`.  The member is in the paper's notation, `GDec.typL`. -/
abbrev Tc {t : Sig} : GTy (t,x) :=
  .and (.rcd (GDec.typL LA .top .top)) (.and (.rcd (.trm lm Fm)) .top)

/-- `{A = z.A; m = λ(v : z.A). v}`. -/
abbrev dsc {t : Sig} : GDms (t,x) :=
  .cons LA (.tysyn zA) (.cons lm (.fn (.tv (.var .here))) .nil)

/-- The sealed members of the cyclic object: `A`, with definition `z.A` and bounds `▷⊤..▷⊤`. -/
abbrev Ic {t : Sig} : List (GDecl (t,x)) := [⟨LA, zA, .later .top, .later .top⟩]

/-- `Γ ≫▷ Γ`. -/
theorem ctxStrip_refl : ∀ {s : Sig} (Γ : GCtx s), CtxStrip Γ Γ
  | _, .nil => .nil
  | _, .cons Γ _ => .cons (ctxStrip_refl Γ) .id
  | _, .consSelf Γ _ => .consSelf (ctxStrip_refl Γ) .id

/-! ## The cyclic object, for any parameters -/

/-- The anchor of the sealed member at the self of the object. -/
theorem cyc_anchor {t : Sig} (X : GCl t) :
    (X.cons (GTree.anch (.node Ic .nil))) (.var .here) LA = some (.later .top, .later .top) :=
  rfl

/-- The leaf of the bounds check: the delayed self at `{A : ▷⊤..▷⊤}`, at index 1. -/
def cyc_leaf {t : Sig} (Γ : GCtx t) :
    GPath (Γ.consSelf (.later Tc)) (.var .here) (.rcd (.typ LA (.later .top) (.later .top))) 1 :=
  .iP_ISub .iAnd1_Stp (.iP_Later (.iP_Var rfl))

/-- **The definitions of the cyclic object**, with `A` sealed. -/
def cycMems {t : Sig} (n : Nat) (Γ : GCtx t) (ud ub : Av (t,x)) (ΘO : GCl (t,x)) (X : GCl t) :
    Mems n (Γ.consSelf (.later Tc)) ud ub ΘO (X.cons (GTree.anch (.node Ic .nil))) dsc Tc Ic
      .nil :=
  .sealed (A := LA) (V := zA) (L := .later .top) (U := .later .top)
    (.laterIdx (.trans .addLater (.low (cyc_anchor X) (cyc_leaf Γ))))
    (.laterIdx .top)
    (.fn (a := lm) (Γ' := Γ.consSelf Tc) (T₁ := zA) (T₂ := .sel (.var (.there .here)) LA)
      (.consSelf (ctxStrip_refl Γ) .later)
      (.path (p := .var .here) (.var rfl rfl))
      .refl
      .nil
      rfl)
    rfl

/-! ## The cyclic-method program -/

/-- The gDOT term: `(λ x. x.m x) (ν {A = z.A; m = λ v. v})`. -/
abbrev cyc_e : GTm [] :=
  .app (.tv (.abs (.app (.proj (.tv (.var .here)) lm) (.tv (.var .here))))) (.tv (.obj dsc))

abbrev S1 : Sig := ([] : Sig),x

/-- The context of the continuation: `x : μ(z. Tc)`. -/
abbrev Γx : GCtx S1 := GCtx.nil.cons (.mu Tc)

/-- `x.A`. -/
abbrev xA : GTy S1 := .sel (.var .here) LA

section
variable (u : Av S1) (hu : u .here = false) (Θ : GCl S1)

/-- `x : Tc[x]`, by the declared type of `x`. -/
def x_open : OP Γx u Θ (.var .here) (Tc.substPath (.var .here)) 0 := .muE (.var hu rfl)

/-- `x.m : ∀(v : x.A) x.A`. -/
def x_m : OP Γx u Θ ((Path.var .here).sel lm) (.all xA xA.weaken) 0 :=
  .fldE (.isub (.ofO (.trans .and2 .and1)) (x_open u hu Θ))

/-- `x : x.A`, by the lower bound of the declared member. -/
def x_at_A : OP Γx u Θ (.var .here) xA 0 :=
  .isub (.ofO (.trans .top (.trans .addLater (.stpSel (.isub (.ofO .and1) (x_open u hu Θ))))))
    (.var hu rfl)

/-- The continuation `x.m x`, at `⊤`. -/
def cyc_body : F1 Γx u Θ (.app (.proj (.tv (.var .here)) lm) (.tv (.var .here))) .top :=
  .sub .top (.app (T₁ := xA) (T₂ := xA) (.path (x_m u hu Θ)) (.path (x_at_A u hu Θ)))

end

/-- **The marked derivation of the cyclic-method program**, at `⊤`. -/
def D_cyc : F1top .nil cyc_e .top :=
  .letobj (T := Tc) (I := Ic) (ks := .nil) (T₂ := .top)
    (cycMems _ .nil _ _ _ GCl.empty) .nil (cyc_body _ rfl _)

/-- The transcribed gDOT derivation that `D_cyc` stands for. -/
def D_cyc_forget : GTyp .nil cyc_e .top := D_cyc.forget

/-- **The image of `D_cyc` is the accepted cyclic-method program.** -/
theorem D_cyc_img : D_cyc.img = SealSourceOld.Examples.cyc_prog := rfl

/-! ## The nested returned cyclic object -/

/-- The type of the root object, under its self: `{n : μ(w. Tc)} ∧ ⊤`. -/
abbrev To {t : Sig} : GTy (t,x) := .and (.rcd (.trm ln (.mu Tc))) .top

/-- `{n = ν {A = w.A; m = λ v. v}}`. -/
abbrev dso {t : Sig} : GDms (t,x) := .cons ln (.ob dsc) .nil

/-- **The candidate object**, in any context, at `μ(z. To)`: no type member at the root, the
stored object with `A` sealed. -/
def candObj {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) :
    F1 Γ u Θ (.tv (.obj dso)) (.mu To) :=
  .obj (T := To) (I := []) (ks := GTrees.nil.cons ln (.node Ic .nil))
    (.stored (b := ln) (T' := Tc) (T'' := .mu Tc) (I' := Ic) (ks' := .nil)
      (cycMems _ _ _ _ _ _) (.ofO .refl) .nil rfl)
    (.ofO .refl)

/-- The type of `g`: `∀(u : ⊤) μ(z. To)`. -/
abbrev Tg : GTy [] := .all .top (.mu To)

abbrev S2 : Sig := S1,x

/-- `μ(z. To)` under `g`. -/
abbrev Pub1 : GTy S1 := .mu To

abbrev Γg : GCtx S1 := GCtx.nil.cons Tg
abbrev Γo : GCtx S2 := Γg.cons Pub1

abbrev po : Path S2 := .var .here
abbrev pon : Path S2 := po.sel ln
abbrev ponm : Path S2 := pon.sel lm

/-- `o.n.A`. -/
abbrev onA : GTy S2 := .sel pon LA

section
variable (u : Av S2) (hu : u .here = false) (Θ : GCl S2)

/-- `o : To[o]`, by the declared type of `o`. -/
def o_open : OP Γo u Θ po (To.substPath po) 0 := .muE (.var hu rfl)

/-- `o.n : μ(w. Tc)`. -/
def on_mu : OP Γo u Θ pon (.mu Tc) 0 :=
  .fldE (.isub (.ofO .and1) (o_open u hu Θ))

/-- `o.n : Tc[o.n]`. -/
def on_open : OP Γo u Θ pon (Tc.substPath pon) 0 := .muE (on_mu u hu Θ)

/-- `o.n.m : ∀(v : o.n.A) o.n.A`. -/
def on_m : OP Γo u Θ ponm (.all onA onA.weaken) 0 :=
  .fldE (.isub (.ofO (.trans .and2 .and1)) (on_open u hu Θ))

/-- `o.n : o.n.A`, by the lower bound of the declared member. -/
def on_at_A : OP Γo u Θ pon onA 0 :=
  .isub (.ofO (.trans .top (.trans .addLater (.stpSel (.isub (.ofO .and1) (on_open u hu Θ))))))
    (on_mu u hu Θ)

/-- The caller `o.n.m (o.n)`, at `⊤`. -/
def ret_caller : F1 Γo u Θ (.app (path2tm ponm) (path2tm pon)) .top :=
  .sub .top (.app (T₁ := onA) (T₂ := onA) (.path (on_m u hu Θ)) (.path (on_at_A u hu Θ)))

end

/-- The gDOT term:
`(λ g. (λ o. o.n.m (o.n)) (g g)) (λ u. ν {n = ν {A = w.A; m = λ v. v}})`. -/
abbrev ret_e : GTm [] :=
  .app
    (.tv (.abs (.app (.tv (.abs (.app (path2tm ponm) (path2tm pon))))
      (.app (.tv (.var .here)) (.tv (.var .here))))))
    (.tv (.abs (.tv (.obj dso))))

/-- `g g : μ(z. To)`, under `g`. -/
def ret_gg (u : Av S1) (hu : u .here = false) (Θ : GCl S1) :
    F1 Γg u Θ (.app (.tv (.var .here)) (.tv (.var .here))) Pub1 :=
  .app (T₁ := .top) (T₂ := Pub1)
    (.path (p := .var .here) (.var hu rfl))
    (.sub .top (.path (p := .var .here) (.var hu rfl)))

/-- **The marked derivation of the nested returned cyclic object**, at `⊤`. -/
def D_ret : F1top .nil ret_e .top :=
  .lett (T₁ := Tg) (T₂ := .top) .nil
    (.lett (T₁ := Pub1) (T₂ := .top) (ctxStrip_refl Γg) (ret_caller _ rfl _) (ret_gg _ rfl _))
    (.lam (T₁ := .top) (T₂ := .mu To) .nil (candObj _ _ _))

/-- The transcribed gDOT derivation that `D_ret` stands for. -/
def D_ret_forget : GTyp .nil ret_e .top := D_ret.forget

/-- **The image of `D_ret` is the accepted program of the nested returned cyclic object.** -/
theorem D_ret_img : D_ret.img = NestedValues.Interface.ret_prog := rfl

/-- The image of `D_ret` has `SafeImage` at `⊤`, **from the accepted derivation `ret_src`** of
that program and the accepted safety theorems.  It is not obtained from `C1`, which is not
proved. -/
theorem D_ret_img_safe : SafeImage D_ret.img .top :=
  D_ret_img ▸ safeImage_of_sty ResultSource.Candidate.ret_src

end Coverage.Instances

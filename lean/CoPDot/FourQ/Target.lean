import FourQ.Program

/-!
# GDOT-87: the image is typed at the erased interface, in ordinary mode

`fourTyped Δ : OptW.STyw .nil Δ PFour IFaceE`, for every claim environment `Δ`, by the accepted
rule `ty_new_pub` with the **empty** interface tree `M0`.

* The definitions are typed at the precise body by `ty_def_typ` (premise 1).
* `TreeTy` at the empty tree has no declaration, so **no judgment in justification mode** (`JSub`)
  is used (premise 2).
* The allocation variable `x : μ PrecFour` has the interface by an **ordinary** derivation
  (premise 3): `x` is opened (`ty_rec_elim`), its members are read at `x` (`subtyp_sel1`,
  `subtyp_sel2` with `ty_var`), and the opened interface is closed again (`ty_rec_intro`).  This
  reads the **precise** type of the allocated value, `S <: x.B <: x.A` and `x.B <: S <: x.C`;
  the gDOT derivation `rawFour` reads the declared type of the delayed self.

The recursive-type rule `subtyp_mu` is a different route: it compares the bodies with the self
**avoided** (`NSub … Av.none.self`), so it cannot read `z.B`'s bounds.
-/

namespace FourQ

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx Tm Val Def Defs)
open SealSourceW
open OptW

/-- The empty interface tree. -/
abbrev M0 : STree [] := .node [] .nil

/-- Premise 1: the definitions at the precise body. -/
def fourDefs (Δ : SCl ([],x)) :
    SDefsw (Ctx.nil.consSelf PrecFour) Δ (.var .here) DefsFour PrecFour :=
  .ty_defs_cons (.ty_defs_cons (.ty_defs_cons (.ty_defs_one .ty_def_typ) .ty_def_typ rfl)
    .ty_def_typ rfl) .ty_def_typ rfl

/-- Premise 2: the empty tree fits the literal; no justification judgment. -/
def fourTree (Δ : SCl []) : TreeTy 0 Ctx.nil Δ PrecFour DefsFour M0 :=
  .node (fun _ h => nomatch h) (by simp [STree.flat, STrees.flatWith])
    (fun _ h => nomatch h) (fun _ h => nomatch h) .nil

section alloc
variable (Δ : SCl ([],x))

/-- The allocation variable, at its precise type opened at itself. -/
abbrev xa : Path ([],x) := .var .here

def hx : STyw (Ctx.nil.cons (.mu PrecFour)) Δ (.path xa)
    (.and (.and (.and (.rcd (.typ lB Se Se)) (.rcd (.typ lC Se Se)))
      (.rcd (.typ lA (.sel xa lB) (.sel xa lB)))) (.rcd (.typ lD Se Se))) :=
  .ty_rec_elim (T := PrecFour.rename Rename.succ.lift) (.ty_var rfl)

def hB : STyw (Ctx.nil.cons (.mu PrecFour)) Δ (.path xa) (.rcd (.typ lB Se Se)) :=
  .ty_sub (hx Δ) (.subtyp_trans .subtyp_and11 (.subtyp_trans .subtyp_and11 .subtyp_and11))
def hC : STyw (Ctx.nil.cons (.mu PrecFour)) Δ (.path xa) (.rcd (.typ lC Se Se)) :=
  .ty_sub (hx Δ) (.subtyp_trans .subtyp_and11 (.subtyp_trans .subtyp_and11 .subtyp_and12))
def hA : STyw (Ctx.nil.cons (.mu PrecFour)) Δ (.path xa) (.rcd (.typ lA (.sel xa lB) (.sel xa lB))) :=
  .ty_sub (hx Δ) (.subtyp_trans .subtyp_and11 .subtyp_and12)
def hD : STyw (Ctx.nil.cons (.mu PrecFour)) Δ (.path xa) (.rcd (.typ lD Se Se)) :=
  .ty_sub (hx Δ) .subtyp_and12

/-- Premise 3: the allocation variable has the interface, in ordinary mode. -/
def fourAlloc : STyw (Ctx.nil.cons (.mu PrecFour)) Δ (.path xa) IFaceE.weaken :=
  .ty_rec_intro (T := (Ty.and (.rcd (.typ lB Se Se)) (.and (.rcd (.typ lC Se .top))
    (.and (.rcd (.typ lA Se (.sel ze lC))) (.and (.rcd (.typ lD .bot (.sel ze lA))) .top)))).rename
      Rename.succ.lift)
    (.ty_and_intro (hB Δ)
      (.ty_and_intro (.ty_sub (hC Δ) (.subtyp_typ .subtyp_refl .subtyp_top))
        (.ty_and_intro
          (.ty_sub (hA Δ) (.subtyp_typ (.subtyp_sel2 (hB Δ))
            (.subtyp_trans (.subtyp_sel1 (hB Δ)) (.subtyp_sel2 (hC Δ)))))
          (.ty_and_intro
            (.ty_sub (hD Δ) (.subtyp_typ .subtyp_bot
              (.subtyp_trans (.subtyp_sel2 (hB Δ)) (.subtyp_sel2 (hA Δ)))))
            (.ty_sub (hx Δ) .subtyp_top)))))

end alloc

/-- **The image at the erased interface**, in every claim environment, by `ty_new_pub` with the
empty tree. -/
def fourTyped (Δ : SCl []) : STyw Ctx.nil Δ PFour IFaceE :=
  .ty_new_pub M0 (fourDefs _) (fourTree Δ) (fourAlloc _)

end FourQ

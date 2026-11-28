import CovProof.Terms

/-!
# The general results at the two frozen derivations (GDOT-68, new)

The coverage, recovery and safety theorems of this project applied to the frozen marked
derivations `Coverage.Instances.D_cyc` and `D_ret`.  Every statement here is an instance of a
general contract; none uses the accepted derivations `cyc_src` or `ret_src` of the two
programs.

* Typing, by `c1`: `cyc_img_typed`, `ret_img_typed`, in every claim environment; and, along
  the frozen equalities of images, the accepted programs themselves: `cyc_prog_typed`,
  `ret_prog_typed`.
* Safety of the image, by `c3`: `cyc_img_safe`, `ret_img_safe`; and `cyc_prog_safe`,
  `ret_prog_safe`.
* The image is the given program, by `c2`: `cyc_tr`, `ret_tr`.
* Recovery, by `c2R` and `r2₀`: `cyc_back`, `ret_back` (the readback of the image is the
  observable source, up to `≈`), and `cyc_recovered`, `ret_recovered`: the readback of the
  accepted program is the gDOT term itself, up to `≈`, since neither term has a `skip` or a
  later inside a type definition.
-/

namespace CovProof.Instances

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open Coverage.Instances
open CovProof

/-! ## Typing -/

/-- The image of `D_cyc` is typed at `⊤`, in every claim environment: `C1` at `D_cyc`. -/
def cyc_img_typed (Δ : SCl []) : STy .nil Δ D_cyc.img .top := c1 .nil cyc_e .top D_cyc Δ

/-- The image of `D_ret` is typed at `⊤`, in every claim environment: `C1` at `D_ret`. -/
def ret_img_typed (Δ : SCl []) : STy .nil Δ D_ret.img .top := c1 .nil ret_e .top D_ret Δ

/-- **The accepted cyclic-method program is typed, through the coverage theorem.** -/
def cyc_prog_typed (Δ : SCl []) : STy .nil Δ SealSourceOld.Examples.cyc_prog .top :=
  D_cyc_img ▸ cyc_img_typed Δ

/-- **The accepted program of the nested returned cyclic object is typed, through the coverage
theorem.** -/
def ret_prog_typed (Δ : SCl []) : STy .nil Δ NestedValues.Interface.ret_prog .top :=
  D_ret_img ▸ ret_img_typed Δ

/-! ## Safety of the image -/

/-- `C3` at `D_cyc`. -/
theorem cyc_img_safe : SafeImage D_cyc.img .top := c3 cyc_e .top D_cyc

/-- `C3` at `D_ret`. -/
theorem ret_img_safe : SafeImage D_ret.img .top := c3 ret_e .top D_ret

/-- **The accepted cyclic-method program is safe, through the coverage theorem.** -/
theorem cyc_prog_safe : SafeImage SealSourceOld.Examples.cyc_prog .top :=
  D_cyc_img ▸ cyc_img_safe

/-- **The accepted program of the nested returned cyclic object is safe, through the coverage
theorem.** -/
theorem ret_prog_safe : SafeImage NestedValues.Interface.ret_prog .top :=
  D_ret_img ▸ ret_img_safe

/-! ## The image is the given program -/

/-- `C2` at `D_cyc`. -/
theorem cyc_tr : Tr cyc_e.eraseSkip D_cyc.img := c2 _ _ _ _ _ D_cyc

/-- `C2` at `D_ret`. -/
theorem ret_tr : Tr ret_e.eraseSkip D_ret.img := c2 _ _ _ _ _ D_ret

/-- `C2R` at `D_cyc`. -/
theorem cyc_back : Eqv (back D_cyc.img) cyc_e.eraseSkip.down := c2R _ _ _ _ _ D_cyc

/-- `C2R` at `D_ret`. -/
theorem ret_back : Eqv (back D_ret.img) ret_e.eraseSkip.down := c2R _ _ _ _ _ D_ret

/-- The gDOT term of the cyclic-method program has no `skip`. -/
theorem cyc_e_eraseSkip : cyc_e.eraseSkip = cyc_e := rfl

/-- The gDOT term of the nested returned cyclic object has no `skip`. -/
theorem ret_e_eraseSkip : ret_e.eraseSkip = ret_e := rfl

/-- **The readback of the accepted cyclic-method program is the gDOT term, up to `≈`**: `R2₀`
at the relation of `C2`. -/
theorem cyc_recovered : Eqv (back SealSourceOld.Examples.cyc_prog) cyc_e :=
  D_cyc_img ▸ r2₀ cyc_e D_cyc.img rfl (show Tr cyc_e D_cyc.img from cyc_tr)

/-- **The readback of the accepted program of the nested returned cyclic object is the gDOT
term, up to `≈`.** -/
theorem ret_recovered : Eqv (back NestedValues.Interface.ret_prog) ret_e :=
  D_ret_img ▸ r2₀ ret_e D_ret.img rfl (show Tr ret_e D_ret.img from ret_tr)

end CovProof.Instances

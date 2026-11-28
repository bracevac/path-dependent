import SurfQ.Checker

/-! A claim-scope test on the original cyclic term with all source annotations fixed. -/
namespace CoPDot.ClaimScope

open Paths.FCdot (Sig Path)
open PDotU (Ctx Ty)
open SealSourceW (SCl)
open OptW (STyw)
open SurfQ (LA lm zA T1 cycDefs cycM cycTree cycDefsTy cycW)

/-- The public type retains the dependent method and publishes the justified bounds of A. -/
abbrev publicBody {s : Sig} : Ty (s,x) :=
  .and (.rcd (.typ LA .top .top)) (.rcd (.trm lm (.all zA (.sel (.var (.there .here)) LA))))

def exportCyclic : STyw .nil SCl.empty (.val (.new T1 cycDefs)) (.mu publicBody) := by
  apply STyw.ty_new_pub cycM cycDefsTy cycTree
  apply STyw.ty_rec_intro
  exact .ty_and_intro (.ty_claim rfl)
    (.ty_sub (.ty_rec_elim (T := T1) (.ty_var rfl)) .subtyp_and12)

/-- The caller reads the A bounds from the ordinary type of x in every claim environment. -/
def callCyclic (Δ : SCl ([],x)) :
    STyw (Ctx.nil.cons (.mu publicBody)) Δ (.app ((Path.var .here).sel lm) (.var .here)) .top :=
  .ty_sub
    (.ty_all_elim (S := zA) (T := .sel (.var (.there .here)) LA)
      (.ty_new_elim (.ty_sub (.ty_rec_elim (T := publicBody) (.ty_var rfl)) .subtyp_and12))
      (.ty_sub (.ty_var rfl) (.subtyp_trans .subtyp_top
        (.subtyp_sel2 (T := .top)
          (.ty_sub (.ty_rec_elim (T := publicBody) (.ty_var rfl)) .subtyp_and11)))))
    .subtyp_top

/-- The original literal and call type at their original result using an ordinary let. -/
def cyclic_via_public_let : STyw .nil SCl.empty cycW .top :=
  .ty_let exportCyclic (callCyclic _)

end CoPDot.ClaimScope

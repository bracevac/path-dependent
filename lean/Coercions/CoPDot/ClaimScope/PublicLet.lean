import Coercions.CoPDot.Core.Review.Absorbed
import Coercions.CoPDot.PDot.Embed
import Coercions.CoPDot.Separation.Positive

/-!
# Public-type packaging of the cyclic method via an ordinary `let`

Shows that the separating cyclic method can be typed using `ty_new_pub` and an ordinary `let`
(without `ty_let_tree`), by publishing the justified claim `A : ⊤..⊤` inside the ordinary recursive
interface type.
-/

namespace CoPDot.ClaimScope

open Paths.FCdot (Sig Path)
open PDotU (Ctx Ty Defs Tm)
open SealSourceW
open CoPDot.CoreReview (STyA SDefsA)

abbrev LA : Paths.FCdot.Label := SourceSeparation.LA
abbrev lm : Paths.FCdot.Label := SourceSeparation.lm
abbrev zA {s : Sig} : Ty (s,x) := .sel (.var .here) LA

abbrev cycT1 {s : Sig} : Ty (s,x) :=
  .and (.rcd (.typ LA zA zA)) (.rcd (.trm lm (.all zA (.sel (.var (.there .here)) LA))))

abbrev cycDefs : Defs ([],x) :=
  .cons (.cons .nil (.typ LA zA)) (.trm lm (.defv (.lam zA (.path (.var .here)))))

abbrev cycM : STree [] := .node [⟨LA, zA, .top, .top⟩] .nil

/-- The public type retains the dependent method and publishes the justified bounds of `A`. -/
abbrev publicBody {s : Sig} : Ty (s,x) :=
  .and (.rcd (.typ LA .top .top)) (.rcd (.trm lm (.all zA (.sel (.var (.there .here)) LA))))

def cycDefsTy : SDefsA (Ctx.nil.consSelf cycT1) (SCl.empty.cons (claims cycM.flat))
    (.var .here) cycDefs cycT1 :=
  .ty_defs_cons (.ty_defs_one .ty_def_typ) (.ty_def_all (.ty_all_intro (.ty_var rfl))) rfl

def cycTree : TreeTy 0 Ctx.nil SCl.empty cycT1 cycDefs cycM :=
  .node
    (fun e he => by cases List.mem_singleton.mp he; rfl)
    (by decide)
    (fun e he => by cases List.mem_singleton.mp he; exact .inj rfl)
    (fun e he => by cases List.mem_singleton.mp he; exact .top)
    .nil

def exportCyclic : STyA .nil SCl.empty (.val (.new cycT1 cycDefs)) (.mu publicBody) := by
  apply STyA.ty_new_pub cycM cycDefsTy cycTree
  apply STyA.ty_rec_intro
  exact .ty_and_intro (.ty_claim rfl)
    (.ty_sub (.ty_rec_elim (T := cycT1) (.ty_var rfl)) .subtyp_and12)

/-- The caller reads the `A` bounds from the ordinary type of `x` in every claim environment. -/
def callCyclic (Δ : SCl ([],x)) :
    STyA (Ctx.nil.cons (.mu publicBody)) Δ (.app ((Path.var .here).sel lm) (.var .here)) .top :=
  .ty_sub
    (.ty_all_elim (S := zA) (T := .sel (.var (.there .here)) LA)
      (.ty_new_elim (.ty_sub (.ty_rec_elim (T := publicBody) (.ty_var rfl)) .subtyp_and12))
      (.ty_sub (.ty_var rfl) (.subtyp_trans .subtyp_top
        (.subtyp_sel2 (T := .top)
          (.ty_sub (.ty_rec_elim (T := publicBody) (.ty_var rfl)) .subtyp_and11)))))
    .subtyp_top

/-- The separating cyclic program typed using `ty_new_pub` and an ordinary `let`. -/
def cyclic_via_public_let :
    STyA .nil SCl.empty (PDotU.ofTm SourceSeparation.cyc_prog) .top :=
  .ty_let exportCyclic (callCyclic _)

end CoPDot.ClaimScope

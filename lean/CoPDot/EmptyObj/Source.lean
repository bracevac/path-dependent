import FullModule

/-!
# The empty object: the fixed programs (GDOT-78)

**Generated.**  From `namespace EmptyQ` to `end EmptyQ`, this file is the text of the reviewed
query file `notes-gdot/empty-object-query/EmptySource.lean` (sha256
d44dc1a27277e67119eecfece02f240af92ad1ebe5df53687cb69e556b5386d5), unchanged.  The empty target literal; the target programs with the body of `newTypeTop`
as a parameter, their agreement with the pinned programs at the pinned body, and the variants
at the empty literal; the gDOT sources of the variants.  No rule is defined here.
-/

namespace EmptyQ

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open Fig2Q.Module
open Fig2Q.Figure2
open Fig2C

/-! ## 1. The empty literal -/

/-- **The empty target literal** `ν(x : ⊤){}`. -/
abbrev emptyV {s : Sig} : Val s := .new .top .nil
/-- The empty literal as a term. -/
abbrev emptyT {s : Sig} : Tm s := .val emptyV

/-! ## 2. The target programs, with the body of `newTypeTop` as a parameter -/

/-- The pinned body of `newTypeTop`: `let r = ν(r : {X : ⊤..⊤}){X = ⊤} in r`. -/
abbrev oldTopBody : Tm ((Sp,x),x) :=
  .lett (.val (.new (.rcd (.typ LX .top .top)) (.cons .nil (.typ LX .top))))
    (.path (.var .here))

/-- The definitions of `types`, with the body of `newTypeTop` given. -/
abbrev ktSWith (body : Tm ((Sp,x),x)) : Defs (Sp,x) :=
  .cons (.cons (.cons (.cons (.cons .nil
    (.typ LType .top))
    (.typ LTypeTop (.sel (.var .here) LType)))
    (.trm lnewTypeTop (.defv (.lam .top body))))
    (.typ LTypeRef (DR (.var .here) (wk qy))))
    (.trm lnewTypeRef (.defv (.lam (.sel (wk qy) LSymbol)
      (.lett (.val (.new (.rcd (.trm lsymb (.sngl (.var (.there .here)))))
          (.cons .nil (.trm lsymb (.defp (.var (.there .here)))))))
        (.path (.var .here))))))

theorem ktSWith_old : ktSWith oldTopBody = ktS := rfl

/-- The module literal of the full adaptation, with that body. -/
abbrev modFSWith (body : Tm ((Sp,x),x)) : Val So :=
  .new TP0 (.cons (.cons .nil (.trm ltypes (.defv (.new TT (ktSWith body)))))
    (.trm lsymbols (.defv (.new TS0 kyS0))))
abbrev innerFSWith (body : Tm ((Sp,x),x)) : Tm So := .lett (.val (modFSWith body)) (.path pP)
abbrev progFSWith (body : Tm ((Sp,x),x)) : Tm [] := .lett (.val litOS) (innerFSWith body)

theorem modFSWith_old : modFSWith oldTopBody = modFS := rfl
theorem innerFSWith_old : innerFSWith oldTopBody = innerFS := rfl
theorem progFSWith_old : progFSWith oldTopBody = progFS := rfl

/-- The module literal of the diagnostic program, with that body. -/
abbrev modSWith (body : Tm ((Sp,x),x)) : Val So :=
  .new TP (.cons (.cons .nil (.trm ltypes (.defv (.new TT (ktSWith body)))))
    (.trm lsymbols (.defv (.new TS kyS))))
abbrev innerSWith (body : Tm ((Sp,x),x)) : Tm So := .lett (.val (modSWith body)) clientS
abbrev progSWith (body : Tm ((Sp,x),x)) : Tm [] := .lett (.val litOS) (innerSWith body)

theorem modSWith_old : modSWith oldTopBody = modS := rfl
theorem innerSWith_old : innerSWith oldTopBody = innerS := rfl
theorem progSWith_old : progSWith oldTopBody = progS := rfl

/-- **The full adaptation with the empty constructor body**: `newTypeTop = λ(u : ⊤). ν(x : ⊤){}`.
The interface of the module, `TP0` and `IP0`, is unchanged. -/
abbrev progPaperS : Tm [] := progFSWith emptyT
/-- Its part under the binder of `o`: `let pcore = ν(p : TP0){…} in pcore`. -/
abbrev innerPaperS : Tm So := innerFSWith emptyT
/-- **The diagnostic program with the empty constructor body**: the client
`pcore.symbols.fresh pcore` now returns the empty object. -/
abbrev progPaperD : Tm [] := progSWith emptyT
abbrev innerPaperD : Tm So := innerSWith emptyT

/-- The variants differ from the pinned programs. -/
theorem progPaperS_ne : progPaperS ≠ progFS := by decide
theorem progPaperD_ne : progPaperD ≠ progS := by decide

/-! ## 3. The gDOT sources -/

/-- The definitions of the module with the paper's `newTypeTop`. -/
abbrev gdPPaper : GDms Sp := .cons ltypes (.ob gdTPaper) (.cons lsymbols (.ob gdS0) .nil)
/-- `let pcore = ν{…} in pcore`, with the paper's `newTypeTop`, in the scope of `o`. -/
abbrev gInnerPaper : GTm So := letE (.tv (.obj gdPPaper)) (.tv (.var .here))

/-- The frozen `gProgPaper` is the supplied `options` module around `gInnerPaper`. -/
theorem gProgPaper_split :
    gProgPaper = letE (.tv (.obj (.cons LOption (.tysyn .top) .nil))) gInnerPaper := rfl

/-- The diagnostic module with the paper's `newTypeTop`. -/
abbrev gdPPaperD : GDms Sp := .cons ltypes (.ob gdTPaper) (.cons lsymbols (.ob gdS) .nil)
abbrev gInnerPaperD : GTm So := letE (.tv (.obj gdPPaperD)) gClient
/-- The closed gDOT source of the diagnostic program with the paper's `newTypeTop`. -/
abbrev gProgPaperD : GTm [] := letE (.tv (.obj (.cons LOption (.tysyn .top) .nil))) gInnerPaperD

/-- Both sources contain an empty object (`emT` of the frozen `FullModule/Limits.lean`), so the
frozen `f1o_noEmpty` excludes both from `F1o`. -/
theorem gProgPaperD_empty : emT gProgPaperD = true := rfl
theorem paperD_source_outside {u : Av []} {Θ : GCl []} {T : GTy []}
    (D : CovOpen.F1o GCtx.nil u Θ gProgPaperD T) : False := by
  have h := f1o_noEmpty D
  rw [gProgPaperD_empty] at h
  exact Bool.noConfusion h

end EmptyQ

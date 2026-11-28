import Coercions.CoPDot.PDot.Syntax

/-!
# The source-only definitions of the two module benchmarks (GDOT-76)

**Generated.**  From `namespace Fig2Q.Module` to the end, this file is the text of the reviewed
query file `notes-gdot/figure2-query/Fig2Source.lean` (sha256
494d746db76288d1c31efb4536a18e299c2f0eb14b26b8d83ed5a9211e57b3ee), unchanged.  That text is, between the markers, the text of 53 `abbrev`s of the pinned files

    probes/views/CoPDotViews/Module.lean    sha256 2783d900836959f593d5dc747106e29b70c46e063080e25ca1967c0293541deb
    probes/views/CoPDotViews/Figure2.lean   sha256 9a3270555a6588ef71c21d557a72a068c0749936a15e3a520723b30182a8bacc

with their comments, and four definitions that the pinned files state only as erasures.  The
definitions are over the pinned pDOT syntax only.  **No annotated term, coercion, evidence, view
or typing rule of `probes/views/` is here.**

This module imports the vendored syntax and nothing else, so the same file compiles in the
environment of `probes/views/`.  `agreement/Agree.lean` proves there, by `rfl`, that each
definition is the pinned one; `agreement/agree.sh` runs that check.  "This query" in a copied
comment is the query of GDOT-75.
-/

namespace Fig2Q.Module

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs)

-- BEGIN copied from CoPDotViews/Module.lean

abbrev S0 : Sig := []

/-- The scope of `o`. -/
abbrev So : Sig := S0,x

/-- The scope of `o` and `p`: under the self of the module, and after the module is let-bound. -/
abbrev Sp : Sig := So,x

abbrev LOption : Label := .typ 0

abbrev LType : Label := .typ 1

abbrev LTypeTop : Label := .typ 2

abbrev LTypeRef : Label := .typ 3

abbrev LSymbol : Label := .typ 4

abbrev LA : Label := .typ 5

abbrev LX : Label := .typ 6

abbrev ltypes : Label := .trm 0

abbrev lsymbols : Label := .trm 1

abbrev lnewTypeTop : Label := .trm 2

abbrev lnewTypeRef : Label := .trm 3

abbrev lnewSymbol : Label := .trm 4

abbrev lsymb : Label := .trm 5

abbrev ltpe : Label := .trm 6

abbrev lid : Label := .trm 7

abbrev ln : Label := .trm 8

abbrev lfresh : Label := .trm 9

abbrev wk {s : Sig} (p : Path s) : Path (s,x) := p.rename Rename.succ

/-- `{n : ⊤}`, in place of the paper's primitive `Nat`. -/
abbrev NatT {s : Sig} : Ty s := .rcd (.trm ln .top)

/-- `o.Option ∧ {A : ⊥..qt.Type}`. -/
abbrev Opt {s : Sig} (o qt : Path s) : Ty s :=
  .and (.sel o LOption) (.rcd (.typ LA .bot (.sel qt LType)))

/-- `t.Type ∧ {symb : qy.Symbol}`, the definition of `TypeRef`. -/
abbrev DR {s : Sig} (t qy : Path s) : Ty s :=
  .and (.sel t LType) (.rcd (.trm lsymb (.sel qy LSymbol)))

/-- `{tpe : Opt} ∧ {id : Nat}`, the definition of `Symbol`. -/
abbrev DS {s : Sig} (o qt : Path s) : Ty s :=
  .and (.rcd (.trm ltpe (Opt o qt))) (.rcd (.trm lid NatT))

/-- The implementation type of `types`, at the self path `t`, with `qy` the sibling's path. -/
abbrev TtAt {s : Sig} (t qy : Path s) : Ty s :=
  .and (.and (.and (.and
    (.rcd (.typ LType .top .top))
    (.rcd (.typ LTypeTop (.sel t LType) (.sel t LType))))
    (.rcd (.trm lnewTypeTop (.all .top (.sel (wk t) LTypeTop)))))
    (.rcd (.typ LTypeRef (DR t qy) (DR t qy))))
    (.rcd (.trm lnewTypeRef (.all (.sel qy LSymbol) (.sel (wk t) LTypeRef))))

/-- The interface of `types`: every type member's lower bound is `⊥`. -/
abbrev ItAt {s : Sig} (t qy : Path s) : Ty s :=
  .and (.and (.and (.and
    (.rcd (.typ LType .bot .top))
    (.rcd (.typ LTypeTop .bot (.sel t LType))))
    (.rcd (.trm lnewTypeTop (.all .top (.sel (wk t) LTypeTop)))))
    (.rcd (.typ LTypeRef .bot (DR t qy))))
    (.rcd (.trm lnewTypeRef (.all (.sel qy LSymbol) (.sel (wk t) LTypeRef))))

/-- The implementation type of `symbols`, at the self path `y`, with `qt` the sibling's path. -/
abbrev TyAt {s : Sig} (o qt y : Path s) : Ty s :=
  .and (.and
    (.rcd (.typ LSymbol (DS o qt) (DS o qt)))
    (.rcd (.trm lnewSymbol (.all (Opt o qt) (.all NatT (.sel (wk (wk y)) LSymbol))))))
    (.rcd (.trm lfresh (.all .top (.sel (wk qt) LTypeTop))))

/-- The interface of `symbols`. -/
abbrev IyAt {s : Sig} (o qt y : Path s) : Ty s :=
  .and (.and
    (.rcd (.typ LSymbol .bot (DS o qt)))
    (.rcd (.trm lnewSymbol (.all (Opt o qt) (.all NatT (.sel (wk (wk y)) LSymbol))))))
    (.rcd (.trm lfresh (.all .top (.sel (wk qt) LTypeTop))))

/-- `o`, `p`, `p.types`, `p.symbols`, in the scope of `o` and `p`. -/
abbrev oP : Path Sp := .var (.there .here)

abbrev pP : Path Sp := .var .here

abbrev qt : Path Sp := pP.sel ltypes

abbrev qy : Path Sp := pP.sel lsymbols

/-- The bodies of the four recursive types, under the nested self. -/
abbrev TT : Ty (Sp,x) := TtAt (.var .here) (wk qy)

abbrev IT : Ty (Sp,x) := ItAt (.var .here) (wk qy)

abbrev TS : Ty (Sp,x) := TyAt (wk oP) (wk qt) (.var .here)

abbrev IS : Ty (Sp,x) := IyAt (wk oP) (wk qt) (.var .here)

/-- The implementation type of the module: the annotation of the literal. -/
abbrev TP : Ty Sp := .and (.rcd (.trm ltypes (.mu TT))) (.rcd (.trm lsymbols (.mu TS)))

/-- The interface of the module. -/
abbrev IP : Ty Sp := .and (.rcd (.trm ltypes (.mu IT))) (.rcd (.trm lsymbols (.mu IS)))

/-- The source definitions of `types`, under its self `t`. -/
abbrev ktS : Defs (Sp,x) :=
  .cons (.cons (.cons (.cons (.cons .nil
    (.typ LType .top))
    (.typ LTypeTop (.sel (.var .here) LType)))
    (.trm lnewTypeTop (.defv (.lam .top
      (.lett (.val (.new (.rcd (.typ LX .top .top)) (.cons .nil (.typ LX .top))))
        (.path (.var .here)))))))
    (.typ LTypeRef (DR (.var .here) (wk qy))))
    (.trm lnewTypeRef (.defv (.lam (.sel (wk qy) LSymbol)
      (.lett (.val (.new (.rcd (.trm lsymb (.sngl (.var (.there .here)))))
          (.cons .nil (.trm lsymb (.defp (.var (.there .here)))))))
        (.path (.var .here))))))

/-- The source definitions of `symbols`, under its self `y`. -/
abbrev kyS : Defs (Sp,x) :=
  .cons (.cons (.cons .nil
    (.typ LSymbol (DS (wk oP) (wk qt))))
    (.trm lnewSymbol (.defv (.lam (Opt (wk oP) (wk qt)) (.val (.lam NatT
      (.lett
        (.val (.new
          (.and (.rcd (.trm ltpe (.sngl (.var (.there (.there .here))))))
            (.rcd (.trm lid (.sngl (.var (.there .here))))))
          (.cons (.cons .nil (.trm ltpe (.defp (.var (.there (.there .here))))))
            (.trm lid (.defp (.var (.there .here)))))))
        (.path (.var .here)))))))))
    (.trm lfresh (.defv (.lam .top (.app ((wk (wk qt)).sel lnewTypeTop) (.var .here)))))

/-- The source module, written out. -/
abbrev modS : Val So :=
  .new TP (.cons (.cons .nil (.trm ltypes (.defv (.new TT ktS))))
    (.trm lsymbols (.defv (.new TS kyS))))

abbrev OT : Ty S0 := .mu (.rcd (.typ LOption .top .top))

/-- The source program, written out. -/
abbrev progS : Tm S0 :=
  .lett (.val (.new (.rcd (.typ LOption .top .top)) (.cons .nil (.typ LOption .top))))
    (.lett (.val modS) (.app (qy.sel lfresh) pP))

-- END copied from CoPDotViews/Module.lean

end Fig2Q.Module

namespace Fig2Q.Figure2

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs)
open Fig2Q.Module

-- BEGIN copied from CoPDotViews/Figure2.lean

abbrev TyAt0 {s : Sig} (o qt y : Path s) : Ty s :=
  .and (.rcd (.typ LSymbol (DS o qt) (DS o qt)))
    (.rcd (.trm lnewSymbol (.all (Opt o qt) (.all NatT (.sel (wk (wk y)) LSymbol)))))

abbrev IyAt0 {s : Sig} (o qt y : Path s) : Ty s :=
  .and (.rcd (.typ LSymbol .bot (DS o qt)))
    (.rcd (.trm lnewSymbol (.all (Opt o qt) (.all NatT (.sel (wk (wk y)) LSymbol)))))

abbrev TS0 : Ty (Sp,x) := TyAt0 (wk oP) (wk qt) (.var .here)

abbrev IS0 : Ty (Sp,x) := IyAt0 (wk oP) (wk qt) (.var .here)

/-- The implementation type of the module. -/
abbrev TP0 : Ty Sp := .and (.rcd (.trm ltypes (.mu TT))) (.rcd (.trm lsymbols (.mu TS0)))

/-- The interface of the module. -/
abbrev IP0 : Ty Sp := .and (.rcd (.trm ltypes (.mu IT))) (.rcd (.trm lsymbols (.mu IS0)))

/-- The source definitions of `symbols`, under its self `y`. -/
abbrev kyS0 : Defs (Sp,x) :=
  .cons (.cons .nil
    (.typ LSymbol (DS (wk oP) (wk qt))))
    (.trm lnewSymbol (.defv (.lam (Opt (wk oP) (wk qt)) (.val (.lam NatT
      (.lett
        (.val (.new
          (.and (.rcd (.trm ltpe (.sngl (.var (.there (.there .here))))))
            (.rcd (.trm lid (.sngl (.var (.there .here))))))
          (.cons (.cons .nil (.trm ltpe (.defp (.var (.there (.there .here))))))
            (.trm lid (.defp (.var (.there .here)))))))
        (.path (.var .here))))))))

/-- The source module, written out. -/
abbrev modFS : Val So :=
  .new TP0 (.cons (.cons .nil (.trm ltypes (.defv (.new TT ktS))))
    (.trm lsymbols (.defv (.new TS0 kyS0))))

/-- The source program, written out. -/
abbrev progFS : Tm S0 :=
  .lett (.val (.new (.rcd (.typ LOption .top .top)) (.cons .nil (.typ LOption .top))))
    (.lett (.val modFS) (.path pP))

-- END copied from CoPDotViews/Figure2.lean

/-! ## Named here: the programs under the binder of `o`

The pinned files state these as erasures of annotated terms.  `Fig2Agree.lean` proves the
agreement. -/

/-- `let pcore = ν(p : TP0){…} in pcore`, in the scope of `o`: the erasure of the pinned
`Figure2.inner`, the subject of the pinned interface statement `inner_typed`. -/
abbrev innerFS : Tm So := .lett (.val modFS) (.path pP)

/-- `ν(o : {Option : ⊤..⊤}) {Option = ⊤}`: the erasure of the pinned `Module.litO`. -/
abbrev litOS : Val S0 :=
  .new (.rcd (.typ LOption .top .top)) (.cons .nil (.typ LOption .top))

/-- `pcore.symbols.fresh pcore`: the erasure of the pinned `Module.client`. -/
abbrev clientS : Tm Sp := .app (qy.sel lfresh) pP

/-- `let pcore = ν(p : TP){…} in pcore.symbols.fresh pcore`, in the scope of `o`. -/
abbrev innerS : Tm So := .lett (.val modS) clientS

end Fig2Q.Figure2

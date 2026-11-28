import Coercions.CoPDot.PDot.Union
import Coercions.CoPDot.Benchmarks.Figure2

/-!
# Option module benchmark (pDOT∨)

The Scala-style `Option` library with Church Booleans (`none` and `mkSome`), written directly in
the later-free pDOT∨ syntax (`PDotU`), together with its concrete, intermediate, and exported
interfaces.
-/

namespace CoPDot.Benchmarks.OptionMod

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Tm Val Def Defs Rhs)
open Fig2Q.Module (LOption LA)

abbrev LT : Label := .typ 7
abbrev LU : Label := .typ 8
abbrev lisEmpty : Label := .trm 10
abbrev lpmatch : Label := .trm 11
abbrev lget : Label := .trm 12
abbrev lnone : Label := .trm 13
abbrev lmkSome : Label := .trm 14

abbrev v0 {s : Sig} : Path (s,x) := .var .here
abbrev v1 {s : Sig} : Path ((s,x),x) := .var (.there .here)
abbrev v2 {s : Sig} : Path (((s,x),x),x) := .var (.there (.there .here))
abbrev v3 {s : Sig} : Path ((((s,x),x),x),x) := .var (.there (.there (.there .here)))

abbrev arr {s : Sig} (S T : Ty s) : Ty s := .all S T.weaken
abbrev tparam {s : Sig} (A : Label) : Ty s := .rcd (.typ A .bot .top)
abbrev typeEq {s : Sig} (l : Label) (T : Ty s) : Ty s := .rcd (.typ l T T)
abbrev typeB {s : Sig} (l : Label) (L U : Ty s) : Ty s := .rcd (.typ l L U)
abbrev valT {s : Sig} (l : Label) (T : Ty s) : Ty s := .rcd (.trm l T)

def andLU {t : Sig} : List (Dec t) → Ty t
  | [] => .top
  | D :: Ds => Ds.foldl (fun T D => .and T (.rcd D)) (.rcd D)

def toDefsU {t : Sig} (L : List (Def t)) : Defs t := L.foldl (fun ds d => .cons ds d) .nil

def AppU {s : Sig} : Tm s → Tm s → Tm s
  | .path p, .path q => .app p q
  | .path p, t₂ => .lett t₂ (.app p.weaken (.var .here))
  | t₁, .path q => .lett t₁ (.app (.var .here) q.weaken)
  | t₁, t₂ => .lett t₁ (.lett t₂.weaken (.app (.var (.there .here)) (.var .here)))

def ProjU {s : Sig} : Tm s → Label → Tm s
  | .path p, a => .path (p.sel a)
  | t, a => .lett t (.path ((Path.var .here).sel a))

/-! ## Booleans and Option types -/

abbrev hIFT {s : Sig} : Ty s :=
  .all (tparam LA) (arr (.sel v0 LA) (arr (.sel v0 LA) (.sel v0 LA)))

abbrev hIFTTrueT {s : Sig} : Ty s :=
  .all (tparam LA) (.all (.sel v0 LA) (.all (.sel v1 LA) (.sngl v1)))

abbrev hIFTFalseT {s : Sig} : Ty s :=
  .all (tparam LA) (.all (.sel v0 LA) (.all (.sel v1 LA) (.sngl v0)))

abbrev hpmatchT {s : Sig} (self : Path s) : Ty s :=
  .all (tparam LU)
    (arr (.sel v0 LU) (arr (arr (.sel (self.rename Rename.succ) LT) (.sel v0 LU)) (.sel v0 LU)))

abbrev hoptionTGen {s : Sig} (L U : Ty s) : Ty s :=
  .mu (.and (typeB LT L.weaken U.weaken)
    (.and (valT lisEmpty hIFT) (.and (valT lpmatch (hpmatchT v0)) .top)))

abbrev hnoneSingTBody {s : Sig} (self : Path s) : Ty s :=
  .and (typeEq LT .bot) (.and (valT lisEmpty hIFTTrueT) (.and (valT lpmatch (hpmatchT self)) .top))

abbrev hnoneSingT {s : Sig} : Ty s := .mu (hnoneSingTBody v0)

abbrev hsomeSingT {s : Sig} (L U : Ty s) : Ty s :=
  .mu (.and (typeB LT L.weaken U.weaken)
    (.and (valT lisEmpty hIFTFalseT)
    (.and (valT lpmatch (hpmatchT v0)) (.and (valT lget (.sel v0 LT)) .top))))

abbrev hmkSomeTGen {s : Sig} (res : Ty (s,x) → Ty (s,x) → Ty (s,x)) : Ty s :=
  .all (tparam LA) (arr (.sel v0 LA) (res (.sel v0 LA) (.sel v0 LA)))

abbrev hmkSomeTSing {s : Sig} : Ty s := hmkSomeTGen hsomeSingT
abbrev hoptionTSing {s : Sig} : Ty s := .or hnoneSingT (hsomeSingT .bot .top)

/-! ## Concrete, intermediate, and exported interfaces -/

abbrev hoptionModTConcrBody {s : Sig} : Ty s :=
  .and (typeEq LOption hoptionTSing)
    (.and (valT lnone hnoneSingT) (.and (valT lmkSome hmkSomeTSing) .top))

abbrev hoptionT {s : Sig} : Ty s := hoptionTGen .bot .top

abbrev hnoneT {s : Sig} (self : Path s) : Ty s :=
  .and (.sel self LOption) (.and (typeEq LT .bot) .top)

abbrev hsomeT {s : Sig} (self : Path s) (L U : Ty s) : Ty s :=
  .and (.and (.sel self LOption) (.mu (valT lget (.sel v0 LT)))) (typeB LT L U)

abbrev hmkSomeT {s : Sig} (self : Path s) : Ty s :=
  hmkSomeTGen (hsomeT (self.rename Rename.succ))

abbrev hoptionModTInvBody {s : Sig} (self : Path s) : Ty s :=
  .and (typeB LOption .bot hoptionTSing)
    (.and (valT lnone (hnoneT self)) (.and (valT lmkSome (hmkSomeT self)) .top))

abbrev hoptionModT {s : Sig} : Ty s :=
  .mu (.and (typeB LOption .bot hoptionT)
    (.and (valT lnone (hnoneT v0)) (.and (valT lmkSome (hmkSomeT v0)) .top)))

/-! ## Module implementation -/

abbrev iftTrueP {s : Sig} : Val s :=
  .lam (tparam LA) (.val (.lam (.sel v0 LA) (.val (.lam (.sel v1 LA) (.path v1)))))

abbrev iftFalseP {s : Sig} : Val s :=
  .lam (tparam LA) (.val (.lam (.sel v0 LA) (.val (.lam (.sel v1 LA) (.path v0)))))

abbrev pmatchNoneP {t : Sig} : Val (t,x) :=
  .lam (tparam LU) (.val (.lam (.sel v0 LU)
    (.val (.lam (arr (.sel v2 LT) (.sel v1 LU)) (.path v1)))))

abbrev pmatchSomeP {t : Sig} : Val (t,x) :=
  .lam (tparam LU) (.val (.lam (.sel v0 LU)
    (.val (.lam (arr (.sel v2 LT) (.sel v1 LU)) (AppU (.path v0) (ProjU (.path v3) lget))))))

abbrev nonePrecP {t : Sig} : Ty (t,x) :=
  andLU [.typ LT .bot .bot, .trm lisEmpty hIFTTrueT, .trm lpmatch (hpmatchT v0)]

abbrev noneDefsP {t : Sig} : Defs (t,x) :=
  toDefsU [.typ LT .bot, .trm lisEmpty (.defv iftTrueP), .trm lpmatch (.defv pmatchNoneP)]

abbrev somePrecP {t : Sig} : Ty (((t,x),x),x) :=
  andLU [.typ LT (.sel v2 LA) (.sel v2 LA), .trm lisEmpty hIFTFalseT,
    .trm lpmatch (hpmatchT v0), .trm lget (.sngl v1)]

abbrev someDefsP {t : Sig} : Defs (((t,x),x),x) :=
  toDefsU [.typ LT (.sel v2 LA), .trm lisEmpty (.defv iftFalseP), .trm lpmatch (.defv pmatchSomeP),
    .trm lget (.defp v1)]

abbrev mkSomeP {t : Sig} : Val t :=
  .lam (tparam LA) (.val (.lam (.sel v0 LA) (.val (.new somePrecP someDefsP))))

abbrev modPrecP {t : Sig} : Ty (t,x) :=
  andLU [.typ LOption hoptionTSing hoptionTSing, .trm lnone (.mu nonePrecP),
    .trm lmkSome hmkSomeTSing]

abbrev modDefsP {t : Sig} : Defs (t,x) :=
  toDefsU [.typ LOption hoptionTSing, .trm lnone (.defv (.new nonePrecP noneDefsP)),
    .trm lmkSome (.defv mkSomeP)]

/-- The Option module value. -/
abbrev modP {t : Sig} : Val t := .new modPrecP modDefsP

end CoPDot.Benchmarks.OptionMod

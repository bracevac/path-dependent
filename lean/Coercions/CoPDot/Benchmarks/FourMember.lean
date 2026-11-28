import Coercions.CoPDot.Core.Rules

/-! The later-free four-member object, its precise body and requested public interface. -/
namespace FourQ
open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx Tm Val Def Defs)

abbrev lB : Label := .typ 201
abbrev lC : Label := .typ 202
abbrev lA : Label := .typ 203
abbrev lD : Label := .typ 204

abbrev Se {s : Sig} : Ty s := .all .top .top

abbrev ze : Path ([],x) := .var .here

/-- The precise body of the literal: the declarations of its definitions, left-nested, no `⊤`. -/
abbrev PrecFour : Ty ([],x) :=
  .and (.and (.and (.rcd (.typ lB Se Se)) (.rcd (.typ lC Se Se)))
    (.rcd (.typ lA (.sel ze lB) (.sel ze lB)))) (.rcd (.typ lD Se Se))

/-- The definitions of the literal, in order. -/
abbrev DefsFour : Defs ([],x) :=
  .cons (.cons (.cons (.cons .nil (.typ lB Se)) (.typ lC Se)) (.typ lA (.sel ze lB))) (.typ lD Se)

/-- **The fixed image** `ν(z : PrecFour) DefsFour`. -/
abbrev PFour : Tm [] := .val (.new PrecFour DefsFour)

/-- The erased interface, right-nested with its terminal `⊤`. -/
abbrev IFaceE : Ty [] :=
  .mu (.and (.rcd (.typ lB Se Se)) (.and (.rcd (.typ lC Se .top))
    (.and (.rcd (.typ lA Se (.sel ze lC))) (.and (.rcd (.typ lD .bot (.sel ze lA))) .top))))


end FourQ

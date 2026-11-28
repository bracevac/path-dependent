import FourQ.Target

/-! # GDOT-88: the choice rule and the fragment of the surface checker -/

namespace SurfQ

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx Tm Val Def Defs)
open SealSourceW
open OptW

/-! ## 1. The choice rule -/

/-- A type definition is **self-cyclic** when its body is the selection of its own label on the
self: `A = z.A`. -/
def selfCyclic {s : Sig} : Def (s,x) → Bool
  | .typ A (.sel (.var .here) B) => A == B
  | _ => false

/-- **The sealing rule**: the self-cyclic type definitions, each with the claim `⊤..⊤`, in the
order of the definitions. -/
def sealRule {s : Sig} : Defs (s,x) → List (SDecl (s,x))
  | .nil => []
  | .cons ds d =>
      sealRule ds ++ (match d with
        | .typ A V => if selfCyclic (.typ A V) then [⟨A, V, .top, .top⟩] else []
        | _ => [])

/-- **The interface tree** of a literal with definitions `ds`: no stored literal is sealed. -/
def treeOf {s : Sig} (ds : Defs (s,x)) : STree s := .node (sealRule ds) .nil

/-! ## 2. The fragment -/

/-- A client: a path, or a path applied to a path. -/
def clientOK {s : Sig} : Tm s → Bool
  | .path _ => true
  | .app _ _ => true
  | _ => false

/-- A definition of the fragment: a type definition, or a function whose body is a path. -/
def defOK {s : Sig} : Def s → Bool
  | .typ _ _ => true
  | .trm _ (.defv (.lam _ (.path _))) => true
  | _ => false

def defsOK {s : Sig} : Defs s → Bool
  | .nil => true
  | .cons ds d => defsOK ds && defOK d

/-- **The fragment**: a literal, or a `let` of a literal with a client. -/
def inFrag : Tm [] → Bool
  | .val (.new _ ds) => defsOK ds
  | .lett (.val (.new _ ds)) c => defsOK ds && clientOK c
  | _ => false

end SurfQ

import SurfQ.Rule

/-!
# GDOT-88: the procedure, as a syntax-directed algorithmic judgment `Alg`

`Alg t T` is the acceptance of the proposed checker: rules on the syntax of the fragment, with
the tree chosen by `treeOf`.

* **Bounds** (`bndX`): at the allocation variable `x`, a sealed member has its claim `⊤..⊤`;
  every other member has the bounds of the opened precise annotation.  No other path has bounds.
* **Subtyping** (`ASub`): top, bottom, reflexivity, the two sides of an intersection, a type
  member and a field componentwise, and a selection through its bounds.  **No transitivity**: a
  selection is crossed once, by its bound.
* **Definitions** (`AnnOK`): the annotation is the declarations of the definitions, in order; a
  type definition is precise; a function returns its parameter, whose type is below the declared
  result.
* **Requested type**: at a literal, the opened precise type is below the opened interface
  (`ASub`); at `let x = literal in c`, the client has its type at the variable's precise type,
  below the requested one.
-/

namespace SurfQ

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSourceW
open OptW

/-! ## Bounds and member types -/

/-- The bounds of a type member in an intersection of declarations. -/
def findTyp {s : Sig} : Ty s → Label → Option (Ty s × Ty s)
  | .rcd (.typ B L U), A => if B = A then some (L, U) else none
  | .and T U, A => match findTyp T A with
    | some b => some b
    | none => findTyp U A
  | _, _ => none

/-- The type of a field in an intersection of declarations. -/
def findTrm {s : Sig} : Ty s → Label → Option (Ty s)
  | .rcd (.trm b T), a => if b = a then some T else none
  | .and T U, a => match findTrm T a with
    | some t => some t
    | none => findTrm U a
  | _, _ => none

/-- The precise annotation, at the allocation variable: what `ty_rec_elim` of `ty_var` gives. -/
def openAt (P : Ty ([],x)) : Ty ([],x) := (P.rename Rename.succ.lift).substPath (.var .here)

/-- The claim of a sealed member, if any. -/
def claimOf {s : Sig} (I : List (SDecl (s,x))) (A : Label) : Option (Ty (s,x) × Ty (s,x)) :=
  (I.find? (fun e => e.A == A)).map (fun e => (e.L, e.U))

/-- **The bounds at the allocation variable**: the claim of a sealed member, else the precise
bounds. -/
def bndX (I : List (SDecl ([],x))) (Px : Ty ([],x)) : Path ([],x) → Label → Option (Ty ([],x) × Ty ([],x))
  | .var .here, A => match claimOf I A with
    | some b => some b
    | none => findTyp Px A
  | _, _ => none

/-! ## Algorithmic subtyping -/

/-- **Syntax-directed subtyping**, with the bounds `B`. -/
inductive ASub {s : Sig} (B : Path s → Label → Option (Ty s × Ty s)) : Ty s → Ty s → Prop where
  | top {S : Ty s} : ASub B S .top
  | bot {U : Ty s} : ASub B .bot U
  | refl {T : Ty s} : ASub B T T
  | andR {S U₁ U₂ : Ty s} : ASub B S U₁ → ASub B S U₂ → ASub B S (.and U₁ U₂)
  | andL1 {S₁ S₂ U : Ty s} : ASub B S₁ U → ASub B (.and S₁ S₂) U
  | andL2 {S₁ S₂ U : Ty s} : ASub B S₂ U → ASub B (.and S₁ S₂) U
  /-- A selection on the right, by its lower bound. -/
  | selR {S L U : Ty s} {p : Path s} {A : Label} : B p A = some (L, U) → ASub B S L →
      ASub B S (.sel p A)
  /-- A selection on the left, by its upper bound. -/
  | selL {L U V : Ty s} {p : Path s} {A : Label} : B p A = some (L, U) → ASub B U V →
      ASub B (.sel p A) V
  | typ {L₁ L₂ U₁ U₂ : Ty s} {A : Label} : ASub B L₂ L₁ → ASub B U₁ U₂ →
      ASub B (.rcd (.typ A L₁ U₁)) (.rcd (.typ A L₂ U₂))
  | fld {T U : Ty s} {a : Label} : ASub B T U → ASub B (.rcd (.trm a T)) (.rcd (.trm a U))

/-! ## Definitions and clients -/

/-- A definition at its declaration: a type definition precise; a function that returns its
parameter, at a declared result above the parameter's type. -/
inductive DefAnn : Def ([],x) → Dec ([],x) → Prop where
  | typ {A : Label} {V : Ty ([],x)} : DefAnn (.typ A V) (.typ A V V)
  | ret {m : Label} {S : Ty ([],x)} {R : Ty (([],x),x)} :
      ASub (fun _ _ => none) S.weaken R →
      DefAnn (.trm m (.defv (.lam S (.path (.var .here))))) (.trm m (.all S R))

/-- **The annotation is the declarations of the definitions**, left-nested, in order. -/
inductive AnnOK : Ty ([],x) → Defs ([],x) → Prop where
  | one {d : Def ([],x)} {D : Dec ([],x)} : DefAnn d D → AnnOK (.rcd D) (.cons .nil d)
  | cons {T : Ty ([],x)} {ds : Defs ([],x)} {d : Def ([],x)} {D : Dec ([],x)} :
      AnnOK T ds → DefAnn d D → AnnOK (.and T (.rcd D)) (.cons ds d)

/-- The type of a path of a client: the variable at its opened precise type, or one of its
fields. -/
def typeOfP (Px : Ty ([],x)) : Path ([],x) → Option (Ty ([],x))
  | .var .here => some Px
  | .sel (.var .here) m => findTrm Px m
  | _ => none

/-- **A client at a type**: a path below it, or an application whose argument is below the
parameter type and whose result, at the argument, is below it. -/
inductive ClientOK (B : Path ([],x) → Label → Option (Ty ([],x) × Ty ([],x))) (Px : Ty ([],x)) :
    Tm ([],x) → Ty ([],x) → Prop where
  | path {p : Path ([],x)} {U T : Ty ([],x)} : typeOfP Px p = some U → ASub B U T →
      ClientOK B Px (.path p) T
  | app {p q : Path ([],x)} {S Uq T : Ty ([],x)} {R : Ty (([],x),x)} :
      typeOfP Px p = some (.all S R) → typeOfP Px q = some Uq → ASub B Uq S →
      ASub B (R.substPath q) T → ClientOK B Px (.app p q) T

/-- Distinct labels, so that the tree's declarations are found and its keys are distinct. -/
def labels {s : Sig} : Defs s → List Label
  | .nil => []
  | .cons ds d => labels ds ++ [match d with | .typ A _ => A | .trm a _ => a]

/-! ## The acceptance judgment -/

/-- **`Alg t T`: the input is accepted.** -/
inductive Alg : Tm [] → Ty [] → Prop where
  /-- A literal at a recursive interface: its opened precise type is below the opened interface,
  with the bounds of the rule's tree. -/
  | lit {P : Ty ([],x)} {ds : Defs ([],x)} {W : Ty ([],x)} :
      defsOK ds = true → (labels ds).Nodup → AnnOK P ds →
      ASub (bndX (sealRule ds) (openAt P)) (openAt P) ((W.rename Rename.succ.lift).substPath (.var .here)) →
      Alg (.val (.new P ds)) (.mu W)
  /-- `let x = literal in c`: the client at the requested type, weakened. -/
  | lett {P : Ty ([],x)} {ds : Defs ([],x)} {c : Tm ([],x)} {T : Ty []} :
      defsOK ds = true → clientOK c = true → (labels ds).Nodup → AnnOK P ds →
      ClientOK (bndX (sealRule ds) (openAt P)) (openAt P) c T.weaken →
      Alg (.lett (.val (.new P ds)) c) T

/-- An accepted input is in the fragment (checked). -/
theorem Alg.inFrag {t : Tm []} {T : Ty []} : Alg t T → inFrag t = true
  | .lit h _ _ _ => h
  | .lett h₁ h₂ _ _ _ => by show (defsOK _ && clientOK _) = true; rw [h₁, h₂]; rfl

end SurfQ

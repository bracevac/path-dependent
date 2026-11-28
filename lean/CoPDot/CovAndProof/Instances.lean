import CovAndProof.Caller

/-!
# The contracts of the extended fragment, their inhabitants, and the three programs (GDOT-71, new)

Written by hand; nothing is generated here.

* `contracts : Contracts`: **all thirteen coverage contracts of the extended fragment**, in one
  record.  Seven are proved in this project, by the ported modules: `c1a`, `c1ga`, `c1gOPa`,
  `c1gOSa` (`CovAndProof/Terms.lean`, `Modes.lean`), `c2a`, `c2Ra` (`Image.lean`), `c3a`
  (`Terms.lean`).  Six have the frozen types and the accepted inhabitants, exposed by the frozen
  scaffold: `CovAnd.c1gNPa`, `c1gNSa`, `c1gJa`, `r1a`, `r2a`, `r2₀a`.
* `callerBoundary : CovAnd.CallerBoundary`: no top-level derivation of the extended fragment has
  the opened-body caller as image.  It is `caller_not_image` of `CovAndProof/Caller.lean`, the
  argument of GDOT-69 with the coverage function of the extended fragment; it does not use the
  accepted theorem about the frozen fragment.
* **The list client**, through the general results and the frozen witness `CovAnd.listWitness`:
  `list_typed : ListTyped`, `list_tr : ListTr`, `list_back : ListBack`, `list_safe : ListSafe`.
  Recovery is the form with the erasure of laters in type definitions.
* **The two frozen example programs**, through the general results and the derivations
  `CovAnd.D_cyc_a`, `CovAnd.D_ret_a`: typing in every claim environment, safety of the image,
  correspondence, and recovery without erasure (neither term has a `skip` or a later inside a
  type definition).

None of these uses an accepted typing or safety fact of the three programs: each is an instance
of a general contract of the extended fragment at a frozen derivation.
-/

namespace CovAndProof

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open Coverage.Instances (cyc_e ret_e)
open CovAnd

/-! ## The thirteen contracts -/

/-- The thirteen coverage contracts of the extended fragment. -/
structure Contracts : Type where
  c1 : C1a
  c1g : C1ga
  c1gOP : C1gOPa
  c1gOS : C1gOSa
  c1gNP : C1gNPa
  c1gNS : C1gNSa
  c1gJ : C1gJa
  c2 : C2a
  c2R : C2Ra
  r1 : R1a
  r2 : R2a
  r2₀ : R2₀a
  c3 : C3a

/-- **All thirteen contracts are inhabited.** -/
def contracts : Contracts where
  c1 := c1a
  c1g := c1ga
  c1gOP := c1gOPa
  c1gOS := c1gOSa
  c1gNP := CovAnd.c1gNPa
  c1gNS := CovAnd.c1gNSa
  c1gJ := CovAnd.c1gJa
  c2 := c2a
  c2R := c2Ra
  r1 := CovAnd.r1a
  r2 := CovAnd.r2a
  r2₀ := CovAnd.r2₀a
  c3 := c3a

/-! ## The caller boundary -/

/-- **The caller boundary of the extended fragment.** -/
theorem callerBoundary : CallerBoundary := fun _ _ D => caller_not_image D

/-! ## The list client -/

/-- **The list client is typed at its exact result type, in every claim environment**: `C1a` at
the frozen witness. -/
def list_typed : ListTyped := CovAnd.listTyped c1a listWitness

/-- **The list client is the image of its gDOT term**: `C2a` at the frozen witness. -/
theorem list_tr : ListTr := CovAnd.listTr c2a listWitness

/-- **Recovery for the list client**, with the erasure of laters in type definitions: `C2Ra` at
the frozen witness. -/
theorem list_back : ListBack := CovAnd.listBack c2Ra listWitness

/-- **The list client is safe**: `C3a` at the frozen witness. -/
theorem list_safe : ListSafe := CovAnd.listSafe c3a listWitness

/-! ## The two frozen example programs -/

def cyc_typed (Δ : SCl []) : STy Ctx.nil Δ SealSourceOld.Examples.cyc_prog .top :=
  CovAnd.cycTyped c1a Δ

def ret_typed (Δ : SCl []) : STy Ctx.nil Δ NestedValues.Interface.ret_prog .top :=
  CovAnd.retTyped c1a Δ

theorem cyc_safe : SafeImage SealSourceOld.Examples.cyc_prog .top := CovAnd.cycSafe c3a

theorem ret_safe : SafeImage NestedValues.Interface.ret_prog .top := CovAnd.retSafe c3a

theorem cyc_tr : Tr cyc_e SealSourceOld.Examples.cyc_prog := CovAnd.cycTr c2a

theorem ret_tr : Tr ret_e NestedValues.Interface.ret_prog := CovAnd.retTr c2a

/-- Recovery without erasure, as for the frozen fragment. -/
theorem cyc_recovered : Eqv (back SealSourceOld.Examples.cyc_prog) cyc_e :=
  CovAnd.cycRecovered c2a

theorem ret_recovered : Eqv (back NestedValues.Interface.ret_prog) ret_e :=
  CovAnd.retRecovered c2a

end CovAndProof

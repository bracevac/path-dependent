import CovOpenProof
import FullModule.Source

/-!
# The gDOT sources and the coverage contract types (GDOT-76)

**Generated.**  The two sections below are sections 1 and 2 of the reviewed query file
`notes-gdot/figure2-query/Fig2Contracts.lean` (sha256
7c7d49c9ed933a0ef16b59db8e46ab8b215c24a1f0e6c18460932f2e3f84d3ce), unchanged: the gDOT sources of the two programs and of their parts under the binder of
`o`, with their interfaces; and the contract types `MemberIn`, `MemberAt`, Q1 to Q4 in both
forms, the negations, `ClosedGain`, `MemberIn.gain`, `MemberIn.typed`.  "This query" in a
copied comment is the query of GDOT-75.

The marked domain is the frozen `CovOpen.F1o`/`F1otop` and the target is the frozen
`CovOpen.STyo`, from the frozen project `probes/opened-self-proof/`, which this project
depends on and does not copy.
-/

namespace Fig2C

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovAnd
open CovOpen
open Coverage.Instances (ctxStrip_refl)
open Fig2Q.Module
open Fig2Q.Figure2

/-! ## 1. The gDOT sources -/

/-- `let x = e in b`, as the fragment has it: `(λ x. b) e`. -/
abbrev letE {s : Sig} (e : GTm s) (b : GTm (s,x)) : GTm s := .app (.tv (.abs b)) e

/-- `{n : ⊤}`. -/
abbrev gNat {s : Sig} : GTy s := .rcd (.trm ln .top)
/-- `o.Option ∧ {A >: ⊥ <: qt.Type}`, the bounds under a later as the artifact's `type`. -/
abbrev gOpt {s : Sig} (o qt : Path s) : GTy s :=
  .and (.sel o LOption) (.rcd (.typ LA (.later .bot) (.later (.sel qt LType))))
/-- `t.Type ∧ {symb : qy.Symbol}`. -/
abbrev gDR {s : Sig} (t qy : Path s) : GTy s :=
  .and (.sel t LType) (.rcd (.trm lsymb (.sel qy LSymbol)))
/-- `{tpe : Opt} ∧ {id : Nat}`. -/
abbrev gDS {s : Sig} (o qt : Path s) : GTy s :=
  .and (.rcd (.trm ltpe (gOpt o qt))) (.rcd (.trm lid gNat))

/-- **The precise body of `types`**, as a declared gDOT type: every type member at equal
bounds. -/
abbrev gTt {s : Sig} (t qy : Path s) : GTy s :=
  .and (.rcd (.typ LType (.later .top) (.later .top)))
  (.and (.rcd (.typ LTypeTop (.later (.sel t LType)) (.later (.sel t LType))))
  (.and (.rcd (.trm lnewTypeTop (.all .top (.sel (wk t) LTypeTop))))
  (.and (.rcd (.typ LTypeRef (.later (gDR t qy)) (.later (gDR t qy))))
  (.and (.rcd (.trm lnewTypeRef (.all (.sel qy LSymbol) (.sel (wk t) LTypeRef)))) .top))))
/-- **The interface of `types`**, with the shape of the pinned `ItAt`. -/
abbrev gIt {s : Sig} (t qy : Path s) : GTy s :=
  .and (.and (.and (.and
    (.rcd (.typ LType (.later .bot) (.later .top)))
    (.rcd (.typ LTypeTop (.later .bot) (.later (.sel t LType)))))
    (.rcd (.trm lnewTypeTop (.all .top (.sel (wk t) LTypeTop)))))
    (.rcd (.typ LTypeRef (.later .bot) (.later (gDR t qy)))))
    (.rcd (.trm lnewTypeRef (.all (.sel qy LSymbol) (.sel (wk t) LTypeRef))))
/-- The precise body of `symbols` of the full adaptation. -/
abbrev gTy0 {s : Sig} (o qt y : Path s) : GTy s :=
  .and (.rcd (.typ LSymbol (.later (gDS o qt)) (.later (gDS o qt))))
  (.and (.rcd (.trm lnewSymbol (.all (gOpt o qt) (.all gNat (.sel (wk (wk y)) LSymbol))))) .top)
/-- The interface of `symbols` of the full adaptation, with the shape of the pinned `IyAt0`. -/
abbrev gIy0 {s : Sig} (o qt y : Path s) : GTy s :=
  .and (.rcd (.typ LSymbol (.later .bot) (.later (gDS o qt))))
    (.rcd (.trm lnewSymbol (.all (gOpt o qt) (.all gNat (.sel (wk (wk y)) LSymbol)))))

theorem gIt_erase {s : Sig} (t qy : Path s) : (gIt t qy).erase = ItAt t qy := rfl
theorem gIy0_erase {s : Sig} (o qt y : Path s) : (gIy0 o qt y).erase = IyAt0 o qt y := rfl

abbrev gTT : GTy (Sp,x) := gTt (.var .here) (wk qy)
abbrev gIT : GTy (Sp,x) := gIt (.var .here) (wk qy)
abbrev gTS0 : GTy (Sp,x) := gTy0 (wk oP) (wk qt) (.var .here)
abbrev gIS0 : GTy (Sp,x) := gIy0 (wk oP) (wk qt) (.var .here)

/-- **The declared body of the module**: both nested modules at their **interfaces**. -/
abbrev gTP0 : GTy Sp :=
  .and (.rcd (.trm ltypes (.mu gIT))) (.and (.rcd (.trm lsymbols (.mu gIS0))) .top)
/-- **The interface of the module**, with the shape of the pinned `IP0`. -/
abbrev gIP0 : GTy Sp := .and (.rcd (.trm ltypes (.mu gIT))) (.rcd (.trm lsymbols (.mu gIS0)))

/-- **The gDOT interface erases to the pinned interface.** -/
theorem gIP0_erase : (GTy.mu gIP0).erase = .mu IP0 := rfl

/-- `ν {X = ⊤}`, let-bound and returned. -/
abbrev gNewTop {s : Sig} : GTm s :=
  letE (.tv (.obj (.cons LX (.tysyn .top) .nil))) (.tv (.var .here))

/-- The definitions of `types`, under its self. -/
abbrev gdT : GDms (Sp,x) :=
  .cons LType (.tysyn .top)
  (.cons LTypeTop (.tysyn (.sel (.var .here) LType))
  (.cons lnewTypeTop (.fn gNewTop)
  (.cons LTypeRef (.tysyn (gDR (.var .here) (wk qy)))
  (.cons lnewTypeRef
    (.fn (letE (.tv (.obj (.cons lsymb (.pt (.var (.there .here))) .nil))) (.tv (.var .here))))
    .nil))))

/-- The definitions of `symbols` of the full adaptation, under its self. -/
abbrev gdS0 : GDms (Sp,x) :=
  .cons LSymbol (.tysyn (gDS (wk oP) (wk qt)))
  (.cons lnewSymbol
    (.fn (.tv (.abs (letE
      (.tv (.obj (.cons ltpe (.pt (.var (.there (.there .here))))
        (.cons lid (.pt (.var (.there .here))) .nil))))
      (.tv (.var .here))))))
    .nil)

/-- The definitions of the module. -/
abbrev gdP0 : GDms Sp := .cons ltypes (.ob gdT) (.cons lsymbols (.ob gdS0) .nil)

/-- `let pcore = ν{…} in pcore`, in the scope of `o`. -/
abbrev gInnerF : GTm So := letE (.tv (.obj gdP0)) (.tv (.var .here))

/-- The closed gDOT source of the full adaptation. -/
abbrev gProgF : GTm [] := letE (.tv (.obj (.cons LOption (.tysyn .top) .nil))) gInnerF

/-! ### The diagnostic program -/

/-- The precise body of `symbols` with the diagnostic member. -/
abbrev gTy {s : Sig} (o qt y : Path s) : GTy s :=
  .and (.rcd (.typ LSymbol (.later (gDS o qt)) (.later (gDS o qt))))
  (.and (.rcd (.trm lnewSymbol (.all (gOpt o qt) (.all gNat (.sel (wk (wk y)) LSymbol)))))
  (.and (.rcd (.trm lfresh (.all .top (.sel (wk qt) LTypeTop)))) .top))
/-- The interface of `symbols` with the diagnostic member, with the shape of the pinned
`IyAt`. -/
abbrev gIy {s : Sig} (o qt y : Path s) : GTy s :=
  .and (.and
    (.rcd (.typ LSymbol (.later .bot) (.later (gDS o qt))))
    (.rcd (.trm lnewSymbol (.all (gOpt o qt) (.all gNat (.sel (wk (wk y)) LSymbol))))))
    (.rcd (.trm lfresh (.all .top (.sel (wk qt) LTypeTop))))

theorem gIy_erase {s : Sig} (o qt y : Path s) : (gIy o qt y).erase = IyAt o qt y := rfl

abbrev gTS : GTy (Sp,x) := gTy (wk oP) (wk qt) (.var .here)
abbrev gIS : GTy (Sp,x) := gIy (wk oP) (wk qt) (.var .here)

/-- The declared body of the diagnostic module: both nested modules at their interfaces. -/
abbrev gTP : GTy Sp :=
  .and (.rcd (.trm ltypes (.mu gIT))) (.and (.rcd (.trm lsymbols (.mu gIS))) .top)
/-- The interface of the diagnostic module, with the shape of the pinned `IP`. -/
abbrev gIP : GTy Sp := .and (.rcd (.trm ltypes (.mu gIT))) (.rcd (.trm lsymbols (.mu gIS)))

theorem gIP_erase : (GTy.mu gIP).erase = .mu IP := rfl

/-- `p.types.newTypeTop u`, under the parameter `u` of `fresh`. -/
abbrev gFresh : GTm ((Sp,x),x) :=
  .app (path2tm ((wk (wk qt)).sel lnewTypeTop)) (.tv (.var .here))

/-- The definitions of `symbols` with the diagnostic member. -/
abbrev gdS : GDms (Sp,x) :=
  .cons LSymbol (.tysyn (gDS (wk oP) (wk qt)))
  (.cons lnewSymbol
    (.fn (.tv (.abs (letE
      (.tv (.obj (.cons ltpe (.pt (.var (.there (.there .here))))
        (.cons lid (.pt (.var (.there .here))) .nil))))
      (.tv (.var .here))))))
  (.cons lfresh (.fn gFresh) .nil))

abbrev gdP : GDms Sp := .cons ltypes (.ob gdT) (.cons lsymbols (.ob gdS) .nil)

/-- `pcore.symbols.fresh pcore`. -/
abbrev gClient : GTm Sp := .app (path2tm (qy.sel lfresh)) (.tv (.var .here))

/-- `let pcore = ν{…} in pcore.symbols.fresh pcore`, in the scope of `o`. -/
abbrev gInner : GTm So := letE (.tv (.obj gdP)) gClient

/-- The closed gDOT source of the diagnostic program. -/
abbrev gProg : GTm [] := letE (.tv (.obj (.cons LOption (.tysyn .top) .nil))) gInner

/-! ## 2. The contract types

Closed types over the frozen families.  None of them is a theorem of an accepted project.
A witness fixes the image **by equality** and keeps the erased interface: it cannot choose
another program, and it cannot return `⊤` where an interface is asked. -/

/-- **Membership at any source**: the fixed term `P` is the exact image of a top-level
derivation in the context `Γ`, of some gDOT source at some gDOT type whose erasure is the fixed
interface `R`. -/
structure MemberIn {s : Sig} (Γ : GCtx s) (P : Tm s) (R : Ty s) : Type where
  e : GTm s
  T : GTy s
  derivation : F1otop Γ e T
  image_eq : derivation.img = P
  result_eq : T.erase = R

/-- **Membership at a specified source**: the fixed gDOT term `e` has a top-level derivation at
the fixed gDOT type `T` whose image is the fixed term `P`. -/
structure MemberAt {s : Sig} (Γ : GCtx s) (e : GTm s) (T : GTy s) (P : Tm s) : Type where
  derivation : F1otop Γ e T
  image_eq : derivation.img = P

/-- A witness at a specified source is a witness at any source, at the erased type. -/
def MemberAt.toIn {s : Sig} {Γ : GCtx s} {e : GTm s} {T : GTy s} {P : Tm s}
    (w : MemberAt Γ e T P) : MemberIn Γ P T.erase := ⟨e, T, w.derivation, w.image_eq, rfl⟩

/-- **Q1.**  The closed full adaptation `progFS`, at `⊤`: its pinned closed statement
`progF_typed` is at `⊤`, because the interface names `o`. -/
abbrev Fig2Closed : Type := MemberIn GCtx.nil progFS .top
/-- **Q1 at the source of this query.** -/
abbrev Fig2ClosedAt : Type := MemberAt GCtx.nil gProgF .top progFS

/-- **Q2, the open interface question.**  In **every** gDOT context for `o`, the term
`let pcore = ν(p : TP0){…} in pcore` at the abstract interface `μ(p. IP0)`.  This is the subject
and the result type of the pinned `inner_typed`, whose context is every `Γ : Ctx So`. -/
abbrev Fig2Open : Type := (Γo : GCtx So) → MemberIn Γo innerFS (.mu IP0)
/-- **Q2 at the source of this query.** -/
abbrev Fig2OpenAt : Type := (Γo : GCtx So) → MemberAt Γo gInnerF (.mu gIP0) innerFS

/-- **Q3.**  The closed diagnostic program `progS`, at `⊤`. -/
abbrev DiagClosed : Type := MemberIn GCtx.nil progS .top
/-- **Q3 at the source of this query.** -/
abbrev DiagClosedAt : Type := MemberAt GCtx.nil gProg .top progS

/-- **Q4.**  The diagnostic program under `o`, in every gDOT context for `o`, at `⊤`: the type
of the client's call names the let-bound module. -/
abbrev DiagOpen : Type := (Γo : GCtx So) → MemberIn Γo innerS .top
/-- **Q4 at the source of this query.** -/
abbrev DiagOpenAt : Type := (Γo : GCtx So) → MemberAt Γo gInner .top innerS

/-- **The negations**, for a claim of non-membership.  None is claimed in this query. -/
abbrev NotFig2Closed : Prop := Fig2Closed → False
abbrev NotFig2Open : Prop := Fig2Open → False
abbrev NotDiagClosed : Prop := DiagClosed → False

/-- **What a closed witness gives through the frozen record**: the four results of
`CovOpenProof.closedResult`, at the fixed program and the fixed interface. -/
structure ClosedGain (P : Tm []) (R : Ty []) (src : GTm []) : Type where
  typed : (Δ : SCl []) → STyo Ctx.nil Δ P R
  tr : Tr src.eraseSkip P
  back : Eqv (back P) src.eraseSkip.down
  safe : SafeImage P R

/-- The gain, from any inhabitant of the frozen record and any witness. -/
def MemberIn.gain (c : Contracts) {P : Tm []} {R : Ty []} (w : MemberIn GCtx.nil P R) :
    ClosedGain P R w.e where
  typed := fun Δ => by
    have h := c.c1 .nil w.e w.T w.derivation Δ
    rw [w.image_eq, w.result_eq] at h
    exact h
  tr := by
    have h := c.c2 .nil _ _ w.e w.T w.derivation
    rw [w.image_eq] at h
    exact h
  back := by
    have h := c.c2R .nil _ _ w.e w.T w.derivation
    rw [w.image_eq] at h
    exact h
  safe := by
    have h := c.c3 w.e w.T w.derivation
    rw [w.image_eq, w.result_eq] at h
    exact h

/-- **What an open witness gives through the frozen `C1o`**: the fixed term at the fixed
interface in the extended target, in the erased context and every claim environment. -/
def MemberIn.typed (c1 : C1o) {s : Sig} {Γ : GCtx s} {P : Tm s} {R : Ty s}
    (w : MemberIn Γ P R) (Δ : SCl s) : STyo Γ.erase Δ P R := by
  have h := c1 Γ w.e w.T w.derivation Δ
  rw [w.image_eq, w.result_eq] at h
  exact h

end Fig2C

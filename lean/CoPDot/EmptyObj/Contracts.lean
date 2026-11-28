import EmptyObj.Candidate

/-!
# Retention and the contract types of the candidate (GDOT-78)

**Generated.**  Sections 3 and 4 of the reviewed query file
`notes-gdot/empty-object-query/EmptyCandidate.lean` (sha256
b1b8a86039513384d8c88e1f138578f1391cae924dccd44f53f28ff0b1ae3f8a), unchanged.

* `TargetRetention`, `MarkedRetention` with their inhabitants; the seven accepted programs with
  their images.
* The contract types `TElabE`, `TAdmE`, `TSafetyE`, `TLiftE`, `C1e`, `C1ge`, `C1gMe`, `C2e`,
  `C2Re`, `C3e`; the record `ContractsE` and `ContractsE.ofOpen`; `EmptyAnn`, `EmptySafe`;
  `MemberInE`, `MemberAtE`, the membership types E0 to E4; `ClosedGainE`, `MemberInE.gain`,
  `MemberInE.typed`; `DiagRun`, `DiagSafe`.

A copied comment that says a contract "is not inhabited in this file" is about this file; the
record is inhabited in `EmptyObj/Instances.lean`.
-/

namespace EmptyC

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl Conf Reds NormForm
  PathSafe Store)
open CoPDotProbe (PRel)
open CoPDotAnn
open CoPDotEval (SealTab)
open CoPDotMach
open CoPDotBridge
open SealPaths
open SealStore
open SealSource
open OpenedRec (FTy FSub FDef FDefs)
open RuleAudit
open Coverage
open CovAnd
open CovOpen
open Fig2Q.Module
open Fig2Q.Figure2
open Fig2C
open EmptyQ

/-! ## 3. Retention, checked -/

/-- **Retention of the accepted target**: total maps into the candidate, at the same subject,
type, context and claims. -/
structure TargetRetention : Type where
  fromO : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {t : Tm s} → {T : Ty s} →
    STyo G Δ t T → STye G Δ t T
  fromODef : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {r : Path s} → {d : Def s} → {D : Dec s} →
    SDefo G Δ r d D → SDefe G Δ r d D
  fromODefs : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {r : Path s} → {ds : Defs s} →
    {T : Ty s} → SDefso G Δ r ds T → SDefse G Δ r ds T
  fromOSub : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {S T : Ty s} →
    SSubo G Δ S T → SSube G Δ S T
  /-- The accepted public judgment `STy`, through its frozen inclusion. -/
  fromS : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {t : Tm s} → {T : Ty s} →
    STy G Δ t T → STye G Δ t T
  /-- The accepted allocation judgment with the opened rule, through its frozen inclusion. -/
  fromG : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {t : Tm s} → {T : Ty s} →
    OpenedAlloc.GTy G Δ t T → STye G Δ t T

def targetRetention : TargetRetention where
  fromO := eincl
  fromODef := einclDef
  fromODefs := einclDefs
  fromOSub := einclSub
  fromS := fun d => eincl (sincl d)
  fromG := fun d => eincl (gincl d)

/-- **Retention of the marked domain F1°**: a total map into the candidate, at the same source
term, type, context, unreadable set and anchors, **with the same image**. -/
structure MarkedRetention : Type where
  incl : {s : Sig} → {Γ : GCtx s} → {u : Av s} → {Θ : GCl s} → {e : GTm s} → {T : GTy s} →
    F1o Γ u Θ e T → F1e Γ u Θ e T
  img_eq : ∀ {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s}
    (D : F1o Γ u Θ e T), (incl D).img = D.img

def markedRetention : MarkedRetention where
  incl := inclE
  img_eq := inclE_img

/-- **The seven accepted programs**, in the candidate family: the same source and type by the
typing of the inclusion, and the same image. -/
theorem reg_list : (inclETop CovOpen.D_list_o).img = ListIface.prog :=
  (inclETop_img _).trans CovOpen.D_list_o_img
theorem reg_cyc : (inclETop CovOpen.D_cyc_o).img = SealSourceOld.Examples.cyc_prog :=
  (inclETop_img _).trans CovOpen.D_cyc_o_img
theorem reg_ret : (inclETop CovOpen.D_ret_o).img = NestedValues.Interface.ret_prog :=
  (inclETop_img _).trans CovOpen.D_ret_o_img
theorem reg_mod : (inclETop CovOpen.Module.D_mod).img = CovOpen.Module.prog :=
  (inclETop_img _).trans CovOpen.Module.D_mod_img
theorem reg_caller : (inclETop CovOpen.Caller.D_caller).img = ReachSubst.P :=
  (inclETop_img _).trans CovOpen.Caller.D_caller_img
theorem reg_fig2 : (inclETop Fig2C.D_fig2).img = progFS :=
  (inclETop_img _).trans Fig2C.D_fig2_img
theorem reg_diag : (inclETop Fig2C.D_diag).img = progS :=
  (inclETop_img _).trans Fig2C.D_diag_img

/-! ## 4. The contract types of the candidate

Closed types.  **None is inhabited in this file.**  Each is the frozen contract of
`CovOpen/Contracts.lean` with the candidate judgment or family in place of the frozen one; the
quantifiers, the result types and the invariant premise are the frozen ones. -/

/-- **Annotation.**  The frozen `TElab`, for `STye`: one annotation with **exact** erasure, the
same type, and backing.  `TTy` is the annotated typing of the environment in which the file is
compiled.  In the frozen environment this contract is **false** (`EmptyObstruction.lean`): the
annotated definition lists have no empty case.  It is the obligation of the annotated calculus
with that case (`annotated.patch`). -/
def TElabE : Prop :=
  ∀ {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s}, STye G Δ t T → ∀ (J : PRel s),
    ∃ a, TTy J G a T ∧ a.erase = t ∧ ∀ Ξ, Matches Δ Ξ → a.Backed Ξ

/-- **Admissibility.**  The frozen `TAdm`, for `STye`. -/
def TAdmE : Prop :=
  ∀ {t : Tm []} {T : Ty []}, STye .nil SCl.empty t T →
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a T ∧ a.erase = t

/-- **Closed safety.**  The frozen `TSafety`, for `STye`. -/
def TSafetyE : Prop :=
  ∀ {t : Tm []} {T : Ty []}, STye .nil SCl.empty t T → ∀ {c : Conf}, Reds ⟨[], .nil, t⟩ c →
    (NormForm c.tm ∨ ∃ c', PDot.Source.Step c c') ∧
      (∀ p, c.tm = .path p → PathSafe c.store p)

/-- **Execution lifting.**  The frozen `TLift`, for `STye`: every execution of the erased
program is the erasure of a run of the one fixed annotation. -/
def TLiftE : Prop :=
  ∀ {t : Tm []} {T : Ty []}, STye .nil SCl.empty t T →
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a T ∧ a.erase = t ∧
      ∀ {c : Conf}, Reds ⟨[], .nil, t⟩ c →
        ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
          MSteps (Cfg.init a) st ρ ∧ Ok st (T.rename ρ) ∧ st.erase = c

/-- The frozen `SafeImage` from the two contracts, as `CovOpen.safeImage_of_styo`. -/
theorem safeImage_of_stye (hs : TSafetyE) (hl : TLiftE) {t : Tm []} {T : Ty []}
    (d : STye .nil SCl.empty t T) : SafeImage t T :=
  ⟨fun hc => hs d hc, hl d⟩

/-- **C1e.**  The frozen `C1o`, for `F1etop` and `STye`.  No hypothesis. -/
def C1e : Type :=
  {s : Sig} → (Γ : GCtx s) → (e : GTm s) → (T : GTy s) → (D : F1etop Γ e T) → (Δ : SCl s) →
    STye Γ.erase Δ D.img T.erase

/-- **C1ge.**  The frozen `C1go`: its one invariant premise is the frozen `Coverage.Inv`. -/
def C1ge : Type :=
  {s : Sig} → (Γ : GCtx s) → (u : Av s) → (Θ : GCl s) → (e : GTm s) → (T : GTy s) →
    (D : F1e Γ u Θ e T) → (G : Ctx s) → (Δ : SCl s) → Inv Γ u Θ G Δ → STye G Δ D.img T.erase

/-- **C1gMe.**  The frozen contract function `C1gM` at the candidate families: the definitions
of a **non-empty** outer object, at its self, from the two invariants and the precise body. -/
abbrev C1gMe : Type := C1gM Memse SDefse Memse.decs Memse.defs

/-- **C2e.**  The frozen `C2o`, for `F1e`. -/
def C2e : Prop :=
  ∀ {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (e : GTm s) (T : GTy s)
    (D : F1e Γ u Θ e T), Tr e.eraseSkip D.img

/-- **C2Re.**  The frozen `C2Ro`, for `F1e`. -/
def C2Re : Prop :=
  ∀ {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (e : GTm s) (T : GTy s)
    (D : F1e Γ u Θ e T), Eqv (back D.img) e.eraseSkip.down

/-- **C3e.**  The frozen `C3o`, for `F1etop`. -/
def C3e : Prop := ∀ (e : GTm []) (T : GTy []) (D : F1etop .nil e T), SafeImage D.img T.erase

/-- **The contracts of the candidate, in one record**: the 24 fields of the frozen
`CovOpen.Contracts`.  Ten have a new type.  Fourteen have the frozen type: the classes O, N and
J, the five inner contracts with W°, and the three syntax-only ones. -/
structure ContractsE : Type where
  tElab : TElabE
  tAdm : TAdmE
  tSafety : TSafetyE
  tLift : TLiftE
  c1 : C1e
  c1g : C1ge
  c1gOP : C1gOPo
  c1gOS : C1gOSo
  c1gNP : C1gNPo
  c1gNS : C1gNSo
  c1gJ : C1gJo
  c1gIP : C1gIPo
  c1gIS : C1gISo
  c1gISp : C1gISpo
  c1gIF : C1gIFo
  wI : WIo
  c1gIM : C1gIMo
  c1gM : C1gMe
  c2 : C2e
  c2R : C2Re
  r1 : R1o
  r2 : R2o
  r2₀ : R2₀o
  c3 : C3e

/-- **Which fields are open.**  The record from the ten changed obligations: the other fourteen
are the accepted inhabitants of the frozen record `CovOpenProof.contracts`. -/
def ContractsE.ofOpen (tElab : TElabE) (tAdm : TAdmE) (tSafety : TSafetyE) (tLift : TLiftE)
    (c1 : C1e) (c1g : C1ge) (c1gM : C1gMe) (c2 : C2e) (c2R : C2Re) (c3 : C3e) : ContractsE where
  tElab := tElab
  tAdm := tAdm
  tSafety := tSafety
  tLift := tLift
  c1 := c1
  c1g := c1g
  c1gOP := CovOpenProof.contracts.c1gOP
  c1gOS := CovOpenProof.contracts.c1gOS
  c1gNP := CovOpenProof.contracts.c1gNP
  c1gNS := CovOpenProof.contracts.c1gNS
  c1gJ := CovOpenProof.contracts.c1gJ
  c1gIP := CovOpenProof.contracts.c1gIP
  c1gIS := CovOpenProof.contracts.c1gIS
  c1gISp := CovOpenProof.contracts.c1gISp
  c1gIF := CovOpenProof.contracts.c1gIF
  wI := CovOpenProof.contracts.wI
  c1gIM := CovOpenProof.contracts.c1gIM
  c1gM := c1gM
  c2 := c2
  c2R := c2R
  r1 := CovOpenProof.contracts.r1
  r2 := CovOpenProof.contracts.r2
  r2₀ := CovOpenProof.contracts.r2₀
  c3 := c3

/-! ### The additional obligations of the empty case -/

/-- **The annotation of the empty literal**, at its recursive type, in every context and at
every alias relation, with exact erasure.  The instance of `TElabE` at the empty literal
without the backing clause. -/
def EmptyAnn : Prop :=
  ∀ {s : Sig} (J : PRel s) (G : Ctx s), ∃ a : ATm s, TTy J G a (.mu .top) ∧ a.erase = emptyT

/-- **The empty literal is safe**, as a closed program at its recursive type. -/
def EmptySafe : Prop := SafeImage (emptyT : Tm []) (.mu .top)

/-! ### Membership of the fixed variants -/

/-- Membership at any source, in the candidate family: the type of `Fig2C.MemberIn`, for
`F1etop`. -/
structure MemberInE {s : Sig} (Γ : GCtx s) (P : Tm s) (R : Ty s) : Type where
  e : GTm s
  T : GTy s
  derivation : F1etop Γ e T
  image_eq : derivation.img = P
  result_eq : T.erase = R

/-- Membership at a specified source, in the candidate family. -/
structure MemberAtE {s : Sig} (Γ : GCtx s) (e : GTm s) (T : GTy s) (P : Tm s) : Type where
  derivation : F1etop Γ e T
  image_eq : derivation.img = P

def MemberAtE.toIn {s : Sig} {Γ : GCtx s} {e : GTm s} {T : GTy s} {P : Tm s}
    (w : MemberAtE Γ e T P) : MemberInE Γ P T.erase := ⟨e, T, w.derivation, w.image_eq, rfl⟩

/-- **E0.**  The empty literal, in every gDOT context, at `μ(x. ⊤)`, from the source `ν{}`. -/
abbrev EmptyLitAt : Type :=
  {s : Sig} → (Γ : GCtx s) → MemberAtE Γ (.tv (.obj .nil)) (.mu .top) emptyT
/-- **E1.**  The closed variant `progPaperS`, at `⊤`, from the frozen source `gProgPaper`. -/
abbrev PaperClosedAt : Type := MemberAtE GCtx.nil gProgPaper .top progPaperS
/-- **E1 at any source.** -/
abbrev PaperClosed : Type := MemberInE GCtx.nil progPaperS .top
/-- **E2, the open interface.**  In every gDOT context for `o`, the variant under `o` at the
unchanged interface `μ(p. IP0)`. -/
abbrev PaperOpenAt : Type := (Γo : GCtx So) → MemberAtE Γo gInnerPaper (.mu gIP0) innerPaperS
/-- **E2 at any source.** -/
abbrev PaperOpen : Type := (Γo : GCtx So) → MemberInE Γo innerPaperS (.mu IP0)
/-- **E3.**  The closed diagnostic variant `progPaperD`, at `⊤`. -/
abbrev PaperDiagClosedAt : Type := MemberAtE GCtx.nil gProgPaperD .top progPaperD
/-- **E3 at any source.** -/
abbrev PaperDiagClosed : Type := MemberInE GCtx.nil progPaperD .top
/-- **E4.**  The diagnostic variant under `o`, in every gDOT context for `o`, at `⊤`. -/
abbrev PaperDiagOpenAt : Type := (Γo : GCtx So) → MemberAtE Γo gInnerPaperD .top innerPaperD

/-- **What a closed witness gives through the candidate contracts**: the four results, with
the typing in the candidate target. -/
structure ClosedGainE (P : Tm []) (R : Ty []) (src : GTm []) : Type where
  typed : (Δ : SCl []) → STye Ctx.nil Δ P R
  tr : Tr src.eraseSkip P
  back : Eqv (back P) src.eraseSkip.down
  safe : SafeImage P R

def MemberInE.gain (c : ContractsE) {P : Tm []} {R : Ty []} (w : MemberInE GCtx.nil P R) :
    ClosedGainE P R w.e where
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

def MemberInE.typed (c1 : C1e) {s : Sig} {Γ : GCtx s} {P : Tm s} {R : Ty s}
    (w : MemberInE Γ P R) (Δ : SCl s) : STye Γ.erase Δ P R := by
  have h := c1 Γ w.e w.T w.derivation Δ
  rw [w.image_eq, w.result_eq] at h
  exact h

/-! ### The operational obligation of the diagnostic variant -/

/-- The store at the end of the diagnostic run: `o`, then `pcore`. -/
abbrev γD : Store Sp := (Store.nil.cons litOS).cons (modSWith emptyT)

/-- **The diagnostic variant returns the empty object**: in the pinned reduction it runs to the
empty literal, as a value, in the store with `o` and `pcore`.  A statement about the pinned
semantics; it mentions no typing. -/
def DiagRun : Prop := Reds ⟨[], .nil, progPaperD⟩ ⟨Sp, γD, emptyT⟩

/-- **The diagnostic variant is safe**, at `⊤`: the conclusion that the candidate contracts are
to give at a witness of E3. -/
def DiagSafe : Prop := SafeImage progPaperD .top

end EmptyC

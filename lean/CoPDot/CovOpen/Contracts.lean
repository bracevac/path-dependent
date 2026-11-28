import CovOpen.Include

/-!
# The contracts of opened-self coverage, as closed types (GDOT-73, new)

**Statements.  No general coverage contract, no target-safety contract and no statement about
the inner family is inhabited in this module or in this project.**  Each is a closed
declaration, in the sort of what it promises.  No contract is an axiom, a hypothesis of
another contract, or a `Nonempty` of a derivation.

| obligation | type | status in this project |
|---|---|---|
| target inclusions | `TargetInclusion` | inhabited by structural maps (`CovOpen/Instances.lean`) |
| raw inclusion | `RawInclusion` | inhabited by structural maps |
| source fidelity | `SourceFidelity` | inhabited by the forgetting maps |
| inclusion of F1∧ | `Inclusion` | inhabited by structural maps, with the equations |
| target elaboration and safety | `TElab`, `TAdm`, `TSafety`, `TLift` | **unproved** |
| top-level and outer coverage | `C1o`, `C1go` | **unproved** |
| path typing and subtyping, outer | `C1gOPo`, `C1gOSo` | the accepted types; the accepted inhabitants |
| classes N and J | `C1gNPo`, `C1gNSo`, `C1gJo` | the frozen types; the accepted inhabitants |
| inner path typing, subtyping, class `ISp`, terms | `C1gIPo`, `C1gISo`, `C1gISpo`, `C1gIFo` | **unproved** |
| the declared body of an opened object | `WIo` | **unproved** |
| members, inner and outer | `C1gIMo`, `C1gMo` | **unproved** |
| the image is the given program | `C2o`, `C2Ro` | **unproved** |
| syntax only | `R1o`, `R2o`, `R2₀o` | the frozen types; the accepted proofs |
| closed safety of the image | `C3o` | **unproved** |
| the opened-body caller | `CallerWitness` | inhabited by one derivation (`CovOpen/Caller.lean`) |

The module example has its own contracts in `CovOpen/Module.lean`: `Module.ModWitness`,
inhabited by one derivation, and its consequences `Module.ModTyped`, `ModTr`, `ModBack`,
`ModSafe`, with the maps from the general contracts.  `ModTyped` has a direct inhabitant, by
a derivation written by hand (`CovOpen/ModuleTyped.lean`); the three others are **unproved**.

**The seven inner and member contracts** are instances of the contract functions of the
reviewed query `notes-gdot/opened-self-query/Q72R1.lean` (SHA-256
`c8456eb911d0fe41e8604127bbd24bf8fafc012731b53e9ceec0618101ba5e71`).  The section "The contract
types, over abstract families" of this module is the text of the section of the same name of
that query, unchanged.  Each function is then applied to the families of
`CovOpen/Marked.lean` and to the image functions of `CovOpen/Image.lean`.

**What is and is not a hypothesis of the headline statements.**  `C1o` and `C3o` have no
hypothesis.  `C1go` has the frozen `Coverage.Inv` and nothing else.  `InvΩ`, the typing of a
self at its **precise** body, and the two invariants of the member statements are inputs of
the general inner and member statements `C1gIPo` … `C1gMo` only.

* `WIo` takes the invariant for the **definitions** and the self at the substituted precise
  body, and returns the self at the substituted **declared** body.
* `C1gIMo` takes both invariants and the same precise evidence.
* `C1gMo` is the statement of the accepted `trDefs` with `accDone` **at the self variable of a
  non-empty scope**, with **one added premise**: the self at its precise body.  It is a more
  restricted helper than the accepted one, which is stated for every path and has no such
  premise; the accepted helper is not changed and is not claimed to have this statement.

**The contracts of the target** are the statements of the accepted `galloc_elab`
(`OpenedAlloc/Elab.lean`) and of `source_adm`, `source_safety`, `source_lift`
(`SealSource/Elab.lean`), with `STyo` in place of the accepted judgment.
-/

namespace CovOpen

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Conf Reds NormForm PathSafe)
open CoPDotProbe (PRel)
open CoPDotAnn
open CoPDotEval (SealTab)
open CoPDotMach
open CoPDotBridge
open SealPaths
open SealStore
open SealSource
open RuleAudit
open Coverage
open CovAnd
open OpenedRec (FTy FSub FDef FDefs)
open OpenedAlloc (GTy GSub GDef GDefs)

/-! ## Structural contracts -/

/-- **T-incl and T-ginc.**  Total maps from the two accepted target judgments, for all four
components each, with no predicate on the derivation. -/
structure TargetInclusion : Type where
  sty : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {t : Tm s} → {T : Ty s} →
    STy G Δ t T → STyo G Δ t T
  sdef : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {r : Path s} → {d : Def s} → {D : Dec s} →
    SDef G Δ r d D → SDefo G Δ r d D
  sdefs : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {r : Path s} → {ds : Defs s} → {T : Ty s} →
    SDefs G Δ r ds T → SDefso G Δ r ds T
  ssub : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {S T : Ty s} → SSub G Δ S T → SSubo G Δ S T
  gty : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {t : Tm s} → {T : Ty s} →
    GTy G Δ t T → STyo G Δ t T
  gdef : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {r : Path s} → {d : Def s} → {D : Dec s} →
    GDef G Δ r d D → SDefo G Δ r d D
  gdefs : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {r : Path s} → {ds : Defs s} → {T : Ty s} →
    GDefs G Δ r ds T → SDefso G Δ r ds T
  gsub : {s : Sig} → {G : Ctx s} → {Δ : SCl s} → {S T : Ty s} → GSub G Δ S T → SSubo G Δ S T

/-- **S-raw.**  A total map from each accepted transcribed judgment, at the same indices. -/
structure RawInclusion : Type where
  path : {s : Sig} → {Γ : GCtx s} → {p : Path s} → {T : GTy s} → {i : Nat} →
    GPath Γ p T i → GPatho Γ p T i
  sub : {s : Sig} → {Γ : GCtx s} → {i : Nat} → {T₁ T₂ : GTy s} →
    GSub Γ i T₁ T₂ → GSubo Γ i T₁ T₂
  typ : {s : Sig} → {Γ : GCtx s} → {e : GTm s} → {T : GTy s} → GTyp Γ e T → GTypo Γ e T
  dms : {s : Sig} → {Γ : GCtx s} → {ds : GDms s} → {T : GTy s} →
    GDmsTy Γ ds T → GDmsTyo Γ ds T
  dm : {s : Sig} → {Γ : GCtx s} → {l : Label} → {d : GDm s} → {T : GTy s} →
    GDmTy Γ l d T → GDmTyo Γ l d T

/-- **S-forget.**  Every derivation of the seven new marked families gives a derivation of the
extended transcription of the same sequent, at the same indices. -/
structure SourceFidelity : Type where
  ip : {s : Sig} → {Γ : GCtx s} → {u : Av s} → {Θ : GCl s} → {Ω : Op s} → {p : Path s} →
    {T : GTy s} → {i : Nat} → IP Γ u Θ Ω p T i → GPatho Γ p T i
  is : {s : Sig} → {Γ : GCtx s} → {u : Av s} → {Θ : GCl s} → {Ω : Op s} → {i : Nat} →
    {T₁ T₂ : GTy s} → IS Γ u Θ Ω i T₁ T₂ → GSubo Γ i T₁ T₂
  isp : {s : Sig} → {Γ : GCtx s} → {u : Av s} → {Θ : GCl s} → {Ω : Op s} → {i : Nat} →
    {T₁ T₂ : GTy s} → ISp Γ u Θ Ω i T₁ T₂ → GSubo Γ i T₁ T₂
  iterm : {s : Sig} → {Γ : GCtx s} → {u : Av s} → {Θ : GCl s} → {Ω : Op s} → {e : GTm s} →
    {T : GTy s} → IF Γ u Θ Ω e T → GTypo Γ e T
  imems : {t : Sig} → {Γ : GCtx t} → {ud ub : Av t} → {Θ : GCl t} → {Ω : Op t} →
    {ds : GDms t} → {T : GTy t} → IMems Γ ud ub Θ Ω ds T → GDmsTyo Γ ds T
  f1 : {s : Sig} → {Γ : GCtx s} → {u : Av s} → {Θ : GCl s} → {e : GTm s} → {T : GTy s} →
    F1o Γ u Θ e T → GTypo Γ e T
  mems : {t : Sig} → {n : Nat} → {Γ : GCtx t} → {ud ub : Av t} → {ΘO ΘJ : GCl t} →
    {ds : GDms t} → {T : GTy t} → {I : List (GDecl t)} → {ks : GTrees t} →
    Memso n Γ ud ub ΘO ΘJ ds T I ks → GDmsTyo Γ ds T

/-- **S-incl.**  A transport of every derivation of the accepted term and member families of
F1∧, at the same indices and with no premise.  The image of a transported term derivation is
the image of the given one; the precise declarations, the definitions and the sealing of a
transported object are those of the given one; and the transported derivation forgets to the
raw inclusion of what the given one forgets to. -/
structure Inclusion : Type where
  f1 : {s : Sig} → {Γ : GCtx s} → {u : Av s} → {Θ : GCl s} → {e : GTm s} → {T : GTy s} →
    F1a Γ u Θ e T → F1o Γ u Θ e T
  mems : {t : Sig} → {n : Nat} → {Γ : GCtx t} → {ud ub : Av t} → {ΘO ΘJ : GCl t} →
    {ds : GDms t} → {T : GTy t} → {I : List (GDecl t)} → {ks : GTrees t} →
    Memsa n Γ ud ub ΘO ΘJ ds T I ks → Memso n Γ ud ub ΘO ΘJ ds T I ks
  img : ∀ {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s}
    (D : F1a Γ u Θ e T), (f1 D).img = D.img
  decs : ∀ {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks),
    (mems m).decs = m.decs
  defs : ∀ {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks),
    (mems m).defs = m.defs
  tree : ∀ {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)} {ΘO ΘJ : GCl (s,x)}
    {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)}
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks), (mems m).tree = m.tree
  forgetF1 : ∀ {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s}
    (D : F1a Γ u Θ e T), (f1 D).forget = rawTyp D.forget
  forgetMems : ∀ {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t}
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks), (mems m).forget = rawDms m.forget

/-! ## The target: elaboration and closed safety -/

/-- **T-elab.**  The statement of the accepted `OpenedAlloc.galloc_elab`, for `STyo`: one
annotation in the accepted annotated calculus, typed at the same type at every alias relation,
with exact erasure, backed by every table that matches the claim environment. -/
def TElab : Prop :=
  ∀ {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s}, STyo G Δ t T → ∀ (J : PRel s),
    ∃ a, TTy J G a T ∧ a.erase = t ∧ ∀ Ξ, Matches Δ Ξ → a.Backed Ξ

/-- **T-safe, 1.**  The statement of the accepted `source_adm`, for `STyo`. -/
def TAdm : Prop :=
  ∀ {t : Tm []} {T : Ty []}, STyo .nil SCl.empty t T →
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a T ∧ a.erase = t

/-- **T-safe, 2.**  The statement of the accepted `source_safety`, for `STyo`. -/
def TSafety : Prop :=
  ∀ {t : Tm []} {T : Ty []}, STyo .nil SCl.empty t T → ∀ {c : Conf}, Reds ⟨[], .nil, t⟩ c →
    (NormForm c.tm ∨ ∃ c', PDot.Source.Step c c') ∧
      (∀ p, c.tm = .path p → PathSafe c.store p)

/-- **T-safe, 3.**  The statement of the accepted `source_lift`, for `STyo`. -/
def TLift : Prop :=
  ∀ {t : Tm []} {T : Ty []}, STyo .nil SCl.empty t T →
    ∃ a : ATm [], Adm (Eq : PRel []) .nil SealTab.empty a T ∧ a.erase = t ∧
      ∀ {c : Conf}, Reds ⟨[], .nil, t⟩ c →
        ∃ (st : Cfg c.s) (ρ : Rename [] c.s),
          MSteps (Cfg.init a) st ρ ∧ Ok st (T.rename ρ) ∧ st.erase = c

/-- The frozen `SafeImage` is the conjunction of the conclusions of `TSafety` and `TLift`: a
closed `STyo` derivation would give it, **from those two contracts**.  No contract is proved
by this. -/
theorem safeImage_of_styo (hs : TSafety) (hl : TLift) {t : Tm []} {T : Ty []}
    (d : STyo .nil SCl.empty t T) : SafeImage t T :=
  ⟨fun hc => hs d hc, hl d⟩

/-! ## Top level and outer terms -/

/-- **C1o.**  The image of a top-level derivation is typed by `STyo`, in the erased context, at
the erased type, in every claim environment.  No hypothesis. -/
def C1o : Type :=
  {s : Sig} → (Γ : GCtx s) → (e : GTm s) → (T : GTy s) → (D : F1otop Γ e T) → (Δ : SCl s) →
    STyo Γ.erase Δ D.img T.erase

/-- **C1go**: at any unreadable set and anchors, in any target context and claims related to
the gDOT context by the **frozen** `Coverage.Inv`.  That is its only hypothesis. -/
def C1go : Type :=
  {s : Sig} → (Γ : GCtx s) → (u : Av s) → (Θ : GCl s) → (e : GTm s) → (T : GTy s) →
    (D : F1o Γ u Θ e T) → (G : Ctx s) → (Δ : SCl s) → Inv Γ u Θ G Δ → STyo G Δ D.img T.erase

/-- C1g, class O, path typing: the accepted type.  The family `OPa` is reused. -/
abbrev C1gOPo : Type := CovAnd.C1gOPa

/-- C1g, class O, subtyping: the accepted type.  The family `OSa` is reused. -/
abbrev C1gOSo : Type := CovAnd.C1gOSa

/-- C1g, class N, path typing: the frozen type. -/
abbrev C1gNPo : Type := Coverage.C1gNP

/-- C1g, class N, subtyping: the frozen type. -/
abbrev C1gNSo : Type := Coverage.C1gNS

/-- C1g, class J: the frozen type. -/
abbrev C1gJo : Type := Coverage.C1gJ

/-! ## The image is the given program -/

/-- **C2o.**  The image is related by `⇝` to the source with its `skip` deleted. -/
def C2o : Prop :=
  ∀ {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (e : GTm s) (T : GTy s)
    (D : F1o Γ u Θ e T), Tr e.eraseSkip D.img

/-- **C2Ro**, with recovery: the readback of the image is the observable source, up to `≈`. -/
def C2Ro : Prop :=
  ∀ {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (e : GTm s) (T : GTy s)
    (D : F1o Γ u Θ e T), Eqv (back D.img) e.eraseSkip.down

/-- R1: the frozen type.  It mentions no marked family. -/
abbrev R1o : Prop := Coverage.R1

/-- R2: the frozen type. -/
abbrev R2o : Prop := Coverage.R2

/-- R2₀: the frozen type. -/
abbrev R2₀o : Prop := Coverage.R2₀

/-! ## Closed safety of the image -/

/-- **C3o.**  For a top-level derivation of a closed term, the image has the frozen
`SafeImage` at the erased type.  No hypothesis. -/
def C3o : Prop := ∀ (e : GTm []) (T : GTy []) (D : F1otop .nil e T), SafeImage D.img T.erase

/-! ## The contract types, over abstract families -/

/-- The index type of an inner path-typing family. -/
abbrev IPFam : Type 1 :=
  {s : Sig} → GCtx s → Av s → GCl s → Op s → Path s → GTy s → Nat → Type
/-- The index type of an inner subtyping family (`IS` and `ISp`). -/
abbrev ISFam : Type 1 :=
  {s : Sig} → GCtx s → Av s → GCl s → Op s → Nat → GTy s → GTy s → Type
/-- The index type of the inner term family. -/
abbrev IFFam : Type 1 :=
  {s : Sig} → GCtx s → Av s → GCl s → Op s → GTm s → GTy s → Type
/-- The index type of the inner member family: definitions and function bodies have their own
unreadable sets. -/
abbrev IMFam : Type 1 :=
  {t : Sig} → GCtx t → Av t → Av t → GCl t → Op t → GDms t → GTy t → Type
/-- The index type of the outer member family, that of the frozen `Memsa`. -/
abbrev MFam : Type 1 :=
  {t : Sig} → Nat → GCtx t → Av t → Av t → GCl t → GCl t → GDms t → GTy t →
    List (GDecl t) → GTrees t → Type
/-- The index type of a target judgment for definition lists. -/
abbrev DefsJ : Type 1 := {s : Sig} → Ctx s → SCl s → Path s → Defs s → Ty s → Type

/-- **C1gIP°**: inner path typing, into the unchanged `STy`, at the substituted path and type. -/
def C1gIP (IP : IPFam) : Type :=
  {s s' : Sig} → (Γ : GCtx s) → (u : Av s) → (Θ : GCl s) → (Ω : Op s) → (p : Path s) →
    (T : GTy s) → (i : Nat) → IP Γ u Θ Ω p T i →
    (σ : PathSubst s s') → (G : Ctx s') → (Δ : SCl s') → InvΩ Γ u Θ Ω σ G Δ →
    STy G Δ (.path (p.subst σ)) (T.erase.subst σ)

/-- **C1gIS°**: inner subtyping, into the unchanged `SSub`, at the substituted types. -/
def C1gIS (IS : ISFam) : Type :=
  {s s' : Sig} → (Γ : GCtx s) → (u : Av s) → (Θ : GCl s) → (Ω : Op s) → (i : Nat) →
    (T₁ T₂ : GTy s) → IS Γ u Θ Ω i T₁ T₂ →
    (σ : PathSubst s s') → (G : Ctx s') → (Δ : SCl s') → InvΩ Γ u Θ Ω σ G Δ →
    SSub G Δ (T₁.erase.subst σ) (T₂.erase.subst σ)

/-- **C1gISp°**: the class `ISp` is **not** translated to a target subtyping.  It carries a
typing of a target path from the substituted first type to the substituted second type. -/
def C1gISp (ISp : ISFam) : Type :=
  {s s' : Sig} → (Γ : GCtx s) → (u : Av s) → (Θ : GCl s) → (Ω : Op s) → (i : Nat) →
    (T₁ T₂ : GTy s) → ISp Γ u Θ Ω i T₁ T₂ →
    (σ : PathSubst s s') → (G : Ctx s') → (Δ : SCl s') → InvΩ Γ u Θ Ω σ G Δ →
    (p : Path s') → STy G Δ (.path p) (T₁.erase.subst σ) → STy G Δ (.path p) (T₂.erase.subst σ)

/-- **C1gIF°**: an inner term, into the frozen fragment, at the substituted image and type. -/
def C1gIF (IF : IFFam)
    (img : {s : Sig} → {Γ : GCtx s} → {u : Av s} → {Θ : GCl s} → {Ω : Op s} → {e : GTm s} →
      {T : GTy s} → IF Γ u Θ Ω e T → Tm s) : Type :=
  {s s' : Sig} → (Γ : GCtx s) → (u : Av s) → (Θ : GCl s) → (Ω : Op s) → (e : GTm s) →
    (T : GTy s) → (D : IF Γ u Θ Ω e T) →
    (σ : PathSubst s s') → (G : Ctx s') → (Δ : SCl s') → InvΩ Γ u Θ Ω σ G Δ →
    FTy G Δ ((img D).subst σ) (T.erase.subst σ)

/-- **W°**, the declared body of an opened object.  The object's self is the head of the scope;
its image is the path `σ.var .here`.  From the invariant **for its definitions** (`ud`) and the
typing of that path at the substituted **precise** body, the typing of that path at the
substituted **declared** body.  No typing at the declared body is an input. -/
def WI (IM : IMFam)
    (decs : {t : Sig} → {Γ : GCtx t} → {ud ub : Av t} → {Θ : GCl t} → {Ω : Op t} →
      {ds : GDms t} → {T : GTy t} → IM Γ ud ub Θ Ω ds T → List (Dec t)) : Type :=
  {t₀ t' : Sig} → (Γ : GCtx (t₀,x)) → (ud ub : Av (t₀,x)) → (Θ : GCl (t₀,x)) →
    (Ω : Op (t₀,x)) → (ds : GDms (t₀,x)) → (T : GTy (t₀,x)) → (m : IM Γ ud ub Θ Ω ds T) →
    (σ : PathSubst (t₀,x) t') → (G : Ctx t') → (Δ : SCl t') → InvΩ Γ ud Θ Ω σ G Δ →
    STy G Δ (.path (σ.var .here)) ((andL (decs m)).subst σ) →
    STy G Δ (.path (σ.var .here)) (T.erase.subst σ)

/-- **C1gIM°**, the members of an opened object, which is not empty.  From the invariant for its
definitions (`ud`), the invariant for its function bodies (`ub`) and the typing of the image of
its self at the substituted precise body: the substituted image definitions, in the frozen
fragment, at the path that is the image of the self, at the substituted precise body.  This is
the premise of `ty_def_open`. -/
def C1gIM (IM : IMFam)
    (decs : {t : Sig} → {Γ : GCtx t} → {ud ub : Av t} → {Θ : GCl t} → {Ω : Op t} →
      {ds : GDms t} → {T : GTy t} → IM Γ ud ub Θ Ω ds T → List (Dec t))
    (defs : {t : Sig} → {Γ : GCtx t} → {ud ub : Av t} → {Θ : GCl t} → {Ω : Op t} →
      {ds : GDms t} → {T : GTy t} → IM Γ ud ub Θ Ω ds T → List (Def t)) : Type :=
  {t₀ t' : Sig} → (Γ : GCtx (t₀,x)) → (ud ub : Av (t₀,x)) → (Θ : GCl (t₀,x)) →
    (Ω : Op (t₀,x)) → (l : Label) → (d : GDm (t₀,x)) → (ds : GDms (t₀,x)) → (T : GTy (t₀,x)) →
    (m : IM Γ ud ub Θ Ω (.cons l d ds) T) →
    (σ : PathSubst (t₀,x) t') → (G : Ctx t') → (Δ : SCl t') →
    InvΩ Γ ud Θ Ω σ G Δ → InvΩ Γ ub Θ Ω σ G Δ →
    STy G Δ (.path (σ.var .here)) ((andL (decs m)).subst σ) →
    FDefs G Δ (σ.var .here) ((toDefs (defs m)).subst σ) ((andL (decs m)).subst σ)

/-- **C1gM°**, the members of an outer object, which is not empty: the statement of the accepted
`trDefs` with `accDone`, at the self of the object, with **one more hypothesis**: the self at
the precise body.  The target judgment for definition lists is a parameter. -/
def C1gM (M : MFam) (SDefs' : DefsJ)
    (decs : {t : Sig} → {n : Nat} → {Γ : GCtx t} → {ud ub : Av t} → {ΘO ΘJ : GCl t} →
      {ds : GDms t} → {T : GTy t} → {I : List (GDecl t)} → {ks : GTrees t} →
      M n Γ ud ub ΘO ΘJ ds T I ks → List (Dec t))
    (defs : {t : Sig} → {n : Nat} → {Γ : GCtx t} → {ud ub : Av t} → {ΘO ΘJ : GCl t} →
      {ds : GDms t} → {T : GTy t} → {I : List (GDecl t)} → {ks : GTrees t} →
      M n Γ ud ub ΘO ΘJ ds T I ks → List (Def t)) : Type :=
  {t₀ : Sig} → {n : Nat} → (Γ : GCtx (t₀,x)) → (ud ub : Av (t₀,x)) → (ΘO ΘJ : GCl (t₀,x)) →
    (l : Label) → (d : GDm (t₀,x)) → (ds : GDms (t₀,x)) → (T : GTy (t₀,x)) →
    (I : List (GDecl (t₀,x))) → (ks : GTrees (t₀,x)) →
    (m : M n Γ ud ub ΘO ΘJ (.cons l d ds) T I ks) → (Gs : Ctx (t₀,x)) → (Δs : SCl (t₀,x)) →
    Inv Γ ud ΘO Gs Δs → Inv Γ ub ΘO Gs Δs →
    STy Gs Δs (.path (.var .here)) (andL (decs m)) →
    SDefs' Gs Δs (.var .here) (toDefs (defs m)) (andL (decs m))

/-! ## The seven inner and member contracts, at the families of this project -/

/-- **C1gIPo**: inner path typing, into the unchanged `STy`, at the substituted path and
type. -/
def C1gIPo : Type := C1gIP IP

/-- **C1gISo**: inner subtyping, into the unchanged `SSub`, at the substituted types. -/
def C1gISo : Type := C1gIS IS

/-- **C1gISpo**: the inner class `ISp`, as a transformation of a typing of a target path. -/
def C1gISpo : Type := C1gISp ISp

/-- **C1gIFo**: an inner term, into the frozen fragment, at the substituted image and type. -/
def C1gIFo : Type := C1gIF IF IF.img

/-- **WIo**, the declared body of an opened object: from the invariant for its definitions and
its self at the substituted precise body. -/
def WIo : Type := WI IMems IMems.decs

/-- **C1gIMo**, the members of an opened object, which is not empty: the premise of
`ty_def_open`. -/
def C1gIMo : Type := C1gIM IMems IMems.decs IMems.defs

/-- **C1gMo**, the members of an outer object, which is not empty, at its self, with the added
premise that the self has the precise body; into `SDefso`. -/
def C1gMo : Type := C1gM Memso SDefso Memso.decs Memso.defs

/-! ## The contracts in one record -/

/-- The contracts of opened-self coverage.  **No inhabitant of this record is given in this
project.** -/
structure Contracts : Type where
  tElab : TElab
  tAdm : TAdm
  tSafety : TSafety
  tLift : TLift
  c1 : C1o
  c1g : C1go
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
  c1gM : C1gMo
  c2 : C2o
  c2R : C2Ro
  r1 : R1o
  r2 : R2o
  r2₀ : R2₀o
  c3 : C3o

/-! ## The opened-body caller -/

/-- **The caller question for this fragment.**  A top-level derivation whose image is the exact
accepted program `ReachSubst.P`. -/
structure CallerWitness : Type where
  e : GTm []
  T : GTy []
  derivation : F1otop GCtx.nil e T
  image_eq : derivation.img = ReachSubst.P

end CovOpen

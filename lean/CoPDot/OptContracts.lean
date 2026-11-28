import OptRun
import OptUnion

/-!
# Query for GDOT-79: the contract types that the candidate syntaxes can state now

Not a module of a project.  Written by hand.  **Closed types; none is inhabited here**, except
where a declaration below says so.  They are stated over the separately named candidate
syntaxes and the candidate raw judgments (`OptPDot.lean`, `OptGdot.lean`), over the frozen
accepted definitions, and over the fixed programs of `OptPrimary.lean` and `OptTarget.lean`.

The contracts of the recommended milestone that speak of the **sealed target, the annotated
calculus and the marked family with union** are not here: those judgments exist over the pinned
type syntax only, and the union variant of that syntax is the first deliverable of the milestone
(`option-design.md`, section 8).  This file does not stand in for them.

* **Retention.**  `RawRetentionU`: every accepted transcribed derivation is a gDOT∨ derivation
  at the embedded sequent.  `RedRetentionU`, `RedReflectionU`: the pinned reduction is the
  pDOT∨ reduction on the pinned configurations, step for step in both directions.
* **The specified source at its interfaces**, in the transcription: the module at the
  artifact's concrete, intermediate and exported interfaces (`OptConcrRaw`, `OptInvRaw`,
  `OptExportRaw`); the inner module of the linking variant at the full open interface
  `μ(p. IP0)` under `o : hoptionModT` (`OptOpenRaw`); the closed linking variant and the two
  clients at `⊤`.  These are the artifact's own typings, transcribed; the artifact proves the
  first three for its old typing (`optionModConcrTyp`, `optionModInvTyp`, `optionModTyp`,
  `scala_lib.v:398-454`) and converts old typing to the current one (`renew_typed`,
  `old_unstamped_typing_to_typing.v`).  `OptQ.union_sub_option` is the union step of
  `OptExportRaw`, checked.
* **The target and operational obligations**: `OptRunNone` (checked: `OptQ.runNone`),
  `OptRunSome`, `OptSafeP`.
* `OptGoalA`: all of the above in one record: the part of the final goal that is stated over
  the candidate syntaxes.
-/

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

namespace OptQ

open RuleAudit (GTy GDec GCtx)
open Coverage (GTm GVl GDm GDms)
open Fig2Q.Module (So)

/-! ## Retention -/

/-- **The accepted transcription inside gDOT∨**: every derivation of the five accepted raw
judgments (`CovOpen/Raw.lean`) is a derivation of the candidate ones, at the embedded context,
subject and type, and at the same index. -/
structure RawRetentionU : Type where
  path : ∀ {s : Sig} {Γ : GCtx s} {p : Path s} {T : GTy s} {i : Nat},
    CovOpen.GPatho Γ p T i → GPathU (ofGCtx Γ) p (ofG T) i
  sub : ∀ {s : Sig} {Γ : GCtx s} {i : Nat} {T₁ T₂ : GTy s},
    CovOpen.GSubo Γ i T₁ T₂ → GSubU (ofGCtx Γ) i (ofG T₁) (ofG T₂)
  typ : ∀ {s : Sig} {Γ : GCtx s} {e : GTm s} {T : GTy s},
    CovOpen.GTypo Γ e T → GTypU (ofGCtx Γ) (ofGTm e) (ofG T)
  dms : ∀ {s : Sig} {Γ : GCtx s} {ds : GDms s} {T : GTy s},
    CovOpen.GDmsTyo Γ ds T → GDmsTyU (ofGCtx Γ) (ofGDms ds) (ofG T)
  dm : ∀ {s : Sig} {Γ : GCtx s} {l : Label} {d : GDm s} {T : GTy s},
    CovOpen.GDmTyo Γ l d T → GDmTyU (ofGCtx Γ) l (ofGDm d) (ofG T)

/-- **The pinned reduction inside pDOT∨**: every step of a pinned configuration is a step of its
embedding, with the same renaming of the store. -/
def RedRetentionU : Prop :=
  ∀ {c c' : PDot.Source.Conf} {ρ : Rename c.s c'.s}, PDot.Source.Red c c' ρ →
    PDotU.Red (PDotU.ofConf c) (PDotU.ofConf c') ρ

/-- **And back**: a step of an embedded pinned configuration is the embedding of a pinned step. -/
def RedReflectionU : Prop :=
  ∀ {c : PDot.Source.Conf} {d : PDotU.Conf}, PDotU.Step (PDotU.ofConf c) d →
    ∃ c' : PDot.Source.Conf, PDot.Source.Step c c' ∧ PDotU.ofConf c' = d

/-! ## The specified source at its interfaces, in the transcription -/

/-- The module at the artifact's concrete interface, `μ(hoptionModTConcrBody)` (the artifact's
`optionModConcrTyp`). -/
abbrev OptConcrRaw : Type := GTypU GCtxU.nil (.tv hoptionModV) (.mu hoptionModTConcrBody)
/-- At the intermediate interface, whose upper bound of `Option` is the union
(`optionModInvTyp`). -/
abbrev OptInvRaw : Type := GTypU GCtxU.nil (.tv hoptionModV) (.mu (hoptionModTInvBody v0))
/-- **At the exported interface** `hoptionModT` (`optionModTyp`). -/
abbrev OptExportRaw : Type := GTypU GCtxU.nil (.tv hoptionModV) hoptionModT
/-- **The linking variant, open**: the frozen inner module under `o : hoptionModT`, at the full
abstract interface `μ(p. IP0)` of GDOT-76 and GDOT-78. -/
abbrev OptOpenRaw : Type :=
  GTypU (GCtxU.nil.cons hoptionModT) (ofGTm EmptyQ.gInnerPaper) (ofG (.mu Fig2C.gIP0))
/-- The linking variant, closed, at `⊤` (the artifact's `pCoreTyp` is at `⊤` too,
`from_pdot_mutual_rec.v:154`). -/
abbrev ProgOptRaw : Type := GTypU GCtxU.nil gProgOpt .top
abbrev ClientNoneRaw : Type := GTypU GCtxU.nil gClientNone .top
abbrev ClientSomeRaw : Type := GTypU GCtxU.nil gClientSome .top

/-! ## The part of the final goal stated over the candidate syntaxes -/

/-- **`OptGoalA`**: retention, the specified source at its interfaces, and the target and
operational obligations of the fixed programs. -/
structure OptGoalA : Type where
  raw : RawRetentionU
  red : RedRetentionU
  redBack : RedReflectionU
  concr : OptConcrRaw
  inv : OptInvRaw
  exported : OptExportRaw
  opened : OptOpenRaw
  prog : ProgOptRaw
  clientNone : ClientNoneRaw
  clientSome : ClientSomeRaw
  runNone : OptRunNone
  runSome : OptRunSome
  safe : OptSafeP

/-- What is checked of it in this query: the none run, and the union step of the export. -/
theorem goalA_checked :
    OptRunNone ∧ Nonempty (GSubU GCtxU.nil 0 (hoptionTSing : GTyU []) hoptionT) :=
  ⟨runNone, ⟨union_sub_option _ _⟩⟩

end OptQ

#print axioms OptQ.goalA_checked

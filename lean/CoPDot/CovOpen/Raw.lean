import CovOpen.Target

/-!
# The transcribed gDOT judgments, with the opened self (GDOT-73, new)

Definitions and structural maps only.

**The judgments** `GPatho`, `GSubo`, `GTypo`, `GDmsTyo`, `GDmTyo`: the two mutual blocks of the
accepted `Coverage/Rules.lean` (its lines 44-185), with the five names replaced, and **six
added constructors**, each from the constructor of the same name of the pinned artifact
(`theories/Dot/typing/subtyping.v`, `typing.v`, revision
`203d45ea4be590e9dfca84ed83374494af0a3db4`):

| added | artifact | judgment |
|---|---|---|
| `iP_Sngl_Refl` | `subtyping.v:48-50` | path typing |
| `iP_Sngl_Inv` | `subtyping.v:51-54` | path typing |
| `iSngl_pq_Stp` | `subtyping.v:112-115` | subtyping |
| `iSngl_Stp_Sym` | `subtyping.v:116-119` | subtyping |
| `iSngl_Stp_Self` | `subtyping.v:120-122` | subtyping |
| `iD_Val_New` | `typing.v:97-99` | definition typing |

The text of the copied rules is generated from the accepted file.  So the new judgments have 48
selected rules as 50 constructors.

**The replacement** (`theories/Dot/syn/path_repl.v:24-112`), on the syntax of the accepted
transcription.  `PRepl p q p₁ p₂` is `p1 ~pp[ p := q ] p2`: the prefix `p` of a path replaced by
`q`.  `TRepl p q T₁ T₂` is `T1 ~Tp[ p := q ] T2`, **one** occurrence replaced: a rule for each
side of an intersection, for a later, for the domain and the codomain of a function type, for
a recursive type, for the type of a field, for each bound of a type member, for a selection
and for a singleton.  Under the codomain of a function type and under a recursive type the two
paths are weakened, as the artifact shifts them.  `ReplStar p q T₁ T₂` is the artifact's
`T1 ~Tp[ p := q ]* T2`, the reflexive-transitive closure, with the constructors of its `rtc`.
The artifact's rules for unions, for type-level functions and applications and for the kinds
`kpi` have no counterpart: this syntax has none of these.  The relations are in `Prop`, as in
the artifact.

**Two boundaries of the representation.**  `iP_Sngl_Inv` has no premise for
`atomic_path_root`.  `iD_Val_New` is stated for a non-empty scope: the artifact's rule at the
empty context mentions a variable that the context does not bind.

**The inclusion** `rawPath`, `rawSub`, `rawTyp`, `rawDms`, `rawDm`: every derivation of the
accepted transcribed judgments, constructor to constructor, at the same indices.
-/

namespace CovOpen

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage

/-! ## The replacement of a path in a type -/

/-- `p1 ~pp[ p := q ] p2` (`path_repl.v:24-29`). -/
inductive PRepl {s : Sig} (p q : Path s) : Path s → Path s → Prop where
  /-- `path_path_repl_base`. -/
  | base : PRepl p q p q
  /-- `path_path_repl_self`. -/
  | sel {p₁ p₂ : Path s} {l : Label} : PRepl p q p₁ p₂ → PRepl p q (p₁.sel l) (p₂.sel l)

mutual
/-- `T1 ~Tp[ p := q ] T2` (`path_repl.v:45-91`), one occurrence. -/
inductive TRepl : {s : Sig} → Path s → Path s → GTy s → GTy s → Prop where
  /-- `ty_path_repl_TAnd1`. -/
  | and1 {s : Sig} {p q : Path s} {T₁ T₂ U : GTy s} :
      TRepl p q T₁ T₂ → TRepl p q (.and T₁ U) (.and T₂ U)
  /-- `ty_path_repl_TAnd2`. -/
  | and2 {s : Sig} {p q : Path s} {T₁ T₂ U : GTy s} :
      TRepl p q T₁ T₂ → TRepl p q (.and U T₁) (.and U T₂)
  /-- `ty_path_repl_TLater`. -/
  | later {s : Sig} {p q : Path s} {T₁ T₂ : GTy s} :
      TRepl p q T₁ T₂ → TRepl p q (.later T₁) (.later T₂)
  /-- `ty_path_repl_TAll1`. -/
  | all1 {s : Sig} {p q : Path s} {S₁ S₂ : GTy s} {T : GTy (s,x)} :
      TRepl p q S₁ S₂ → TRepl p q (.all S₁ T) (.all S₂ T)
  /-- `ty_path_repl_TAll2`: the paths shifted under the binder. -/
  | all2 {s : Sig} {p q : Path s} {S : GTy s} {T₁ T₂ : GTy (s,x)} :
      TRepl p.weaken q.weaken T₁ T₂ → TRepl p q (.all S T₁) (.all S T₂)
  /-- `ty_path_repl_TMu`: the paths shifted under the binder. -/
  | mu {s : Sig} {p q : Path s} {T₁ T₂ : GTy (s,x)} :
      TRepl p.weaken q.weaken T₁ T₂ → TRepl p q (.mu T₁) (.mu T₂)
  /-- `ty_path_repl_TVMem` and `ty_path_repl_kTTMem`: a declaration. -/
  | rcd {s : Sig} {p q : Path s} {D₁ D₂ : GDec s} :
      DRepl p q D₁ D₂ → TRepl p q (.rcd D₁) (.rcd D₂)
  /-- `ty_path_repl_kTSel`. -/
  | sel {s : Sig} {p q : Path s} {p₁ p₂ : Path s} {A : Label} :
      PRepl p q p₁ p₂ → TRepl p q (.sel p₁ A) (.sel p₂ A)
  /-- `ty_path_repl_TSing`. -/
  | sngl {s : Sig} {p q : Path s} {p₁ p₂ : Path s} :
      PRepl p q p₁ p₂ → TRepl p q (.sngl p₁) (.sngl p₂)
/-- The replacement in a declaration: `ty_path_repl_TVMem` for a field, and
`kind_path_repl_kintv1`, `kind_path_repl_kintv2` (`path_repl.v:92-98`) for the two bounds of a
type member. -/
inductive DRepl : {s : Sig} → Path s → Path s → GDec s → GDec s → Prop where
  | trm {s : Sig} {p q : Path s} {a : Label} {T₁ T₂ : GTy s} :
      TRepl p q T₁ T₂ → DRepl p q (.trm a T₁) (.trm a T₂)
  | typ1 {s : Sig} {p q : Path s} {A : Label} {L₁ L₂ U : GTy s} :
      TRepl p q L₁ L₂ → DRepl p q (.typ A L₁ U) (.typ A L₂ U)
  | typ2 {s : Sig} {p q : Path s} {A : Label} {L U₁ U₂ : GTy s} :
      TRepl p q U₁ U₂ → DRepl p q (.typ A L U₁) (.typ A L U₂)
end

/-- `T1 ~Tp[ p := q ]* T2` (`path_repl.v:111-112`): the reflexive-transitive closure, with the
two constructors of the artifact's `rtc`. -/
inductive ReplStar {s : Sig} (p q : Path s) : GTy s → GTy s → Prop where
  | refl {T : GTy s} : ReplStar p q T T
  | step {T₁ T₂ T₃ : GTy s} : TRepl p q T₁ T₂ → ReplStar p q T₂ T₃ → ReplStar p q T₁ T₃

/-- One step is in the closure. -/
theorem ReplStar.one {s : Sig} {p q : Path s} {T₁ T₂ : GTy s} (h : TRepl p q T₁ T₂) :
    ReplStar p q T₁ T₂ := .step h .refl

/-! ## The judgments -/

mutual
/-- `Γ t⊢ₚ p : T, i` (`subtyping.v:15-63`). -/
inductive GPatho : {s : Sig} → GCtx s → Path s → GTy s → Nat → Type where
  /-- `subtyping.v:16-19`. -/
  | iP_Var {s : Sig} {Γ : GCtx s} {x : BVar s .var} {T : GTy s} :
      Γ.lookup x = T → GPatho Γ (.var x) T 0
  /-- `subtyping.v:24-26`. -/
  | iP_Fld_E {s : Sig} {Γ : GCtx s} {p : Path s} {T : GTy s} {i : Nat} {l : Label} :
      GPatho Γ p (.rcd (.trm l T)) i → GPatho Γ (p.sel l) T i
  /-- `subtyping.v:27-31`. -/
  | iP_ISub {s : Sig} {Γ : GCtx s} {p : Path s} {T₁ T₂ : GTy s} {i : Nat} :
      GSubo Γ i T₁ T₂ → GPatho Γ p T₁ i → GPatho Γ p T₂ i
  /-- `subtyping.v:32-35`. -/
  | iP_Later {s : Sig} {Γ : GCtx s} {p : Path s} {T : GTy s} {i : Nat} :
      GPatho Γ p (.later T) i → GPatho Γ p T (i + 1)
  /-- `subtyping.v:36-39`. -/
  | iP_Mu_I {s : Sig} {Γ : GCtx s} {p : Path s} {T : GTy (s,x)} {i : Nat} :
      GPatho Γ p (T.substPath p) i → GPatho Γ p (.mu T) i
  /-- `subtyping.v:40-43`. -/
  | iP_Mu_E {s : Sig} {Γ : GCtx s} {p : Path s} {T : GTy (s,x)} {i : Nat} :
      GPatho Γ p (.mu T) i → GPatho Γ p (T.substPath p) i
  /-- `subtyping.v:44-47`. -/
  | iP_Fld_I {s : Sig} {Γ : GCtx s} {p : Path s} {T : GTy s} {i : Nat} {l : Label} :
      GPatho Γ (p.sel l) T i → GPatho Γ p (.rcd (.trm l T)) i
  /-- `subtyping.v:48-50`.  **Added** (GDOT-73). -/
  | iP_Sngl_Refl {s : Sig} {Γ : GCtx s} {p : Path s} {T : GTy s} {i : Nat} :
      GPatho Γ p T i → GPatho Γ p (.sngl p) i
  /-- `subtyping.v:51-54`.  **Added** (GDOT-73).  The artifact's side condition
  `atomic_path_root q` has no premise here: every path of this syntax is rooted at a
  variable. -/
  | iP_Sngl_Inv {s : Sig} {Γ : GCtx s} {p q : Path s} {i : Nat} :
      GPatho Γ p (.sngl q) i → GPatho Γ q .top i
  /-- `subtyping.v:55-58`. -/
  | iP_Sngl_Trans {s : Sig} {Γ : GCtx s} {p q : Path s} {T : GTy s} {i : Nat} :
      GPatho Γ p (.sngl q) i → GPatho Γ q T i → GPatho Γ p T i
  /-- `subtyping.v:59-62`. -/
  | iP_Sngl_E {s : Sig} {Γ : GCtx s} {p q : Path s} {T : GTy s} {l : Label} {i : Nat} :
      GPatho Γ p (.sngl q) i → GPatho Γ (q.sel l) T i → GPatho Γ (p.sel l) (.sngl (q.sel l)) i
/-- `Γ t⊢ₜ T1 <:[i] T2` (`subtyping.v:64-189`). -/
inductive GSubo : {s : Sig} → GCtx s → Nat → GTy s → GTy s → Type where
  /-- `subtyping.v:65-66`. -/
  | iStp_Refl {s : Sig} {Γ : GCtx s} {i : Nat} {T : GTy s} : GSubo Γ i T T
  /-- `subtyping.v:67-70`. -/
  | iStp_Trans {s : Sig} {Γ : GCtx s} {i : Nat} {T₁ T₂ T₃ : GTy s} :
      GSubo Γ i T₁ T₂ → GSubo Γ i T₂ T₃ → GSubo Γ i T₁ T₃
  /-- `subtyping.v:71-73`. -/
  | iLater_Idx_Stp {s : Sig} {Γ : GCtx s} {i : Nat} {T₁ T₂ : GTy s} :
      GSubo Γ (i + 1) T₁ T₂ → GSubo Γ i (.later T₁) (.later T₂)
  /-- `subtyping.v:74-76`. -/
  | iIdx_Later_Stp {s : Sig} {Γ : GCtx s} {i : Nat} {T₁ T₂ : GTy s} :
      GSubo Γ i (.later T₁) (.later T₂) → GSubo Γ (i + 1) T₁ T₂
  /-- `subtyping.v:79-80`. -/
  | iStp_Add_Later {s : Sig} {Γ : GCtx s} {i : Nat} {T : GTy s} : GSubo Γ i T (.later T)
  /-- `subtyping.v:83-84`. -/
  | iStp_Top {s : Sig} {Γ : GCtx s} {i : Nat} {T : GTy s} : GSubo Γ i T .top
  /-- `subtyping.v:85-86`. -/
  | iBot_Stp {s : Sig} {Γ : GCtx s} {i : Nat} {T : GTy s} : GSubo Γ i .bot T
  /-- `subtyping.v:87-88`. -/
  | iAnd1_Stp {s : Sig} {Γ : GCtx s} {i : Nat} {T₁ T₂ : GTy s} : GSubo Γ i (.and T₁ T₂) T₁
  /-- `subtyping.v:89-90`. -/
  | iAnd2_Stp {s : Sig} {Γ : GCtx s} {i : Nat} {T₁ T₂ : GTy s} : GSubo Γ i (.and T₁ T₂) T₂
  /-- `subtyping.v:91-94`. -/
  | iStp_And {s : Sig} {Γ : GCtx s} {i : Nat} {T U₁ U₂ : GTy s} :
      GSubo Γ i T U₁ → GSubo Γ i T U₂ → GSubo Γ i T (.and U₁ U₂)
  /-- `subtyping.v:105-107`. -/
  | iSel_Stp {s : Sig} {Γ : GCtx s} {i : Nat} {p : Path s} {l : Label} {L U : GTy s} :
      GPatho Γ p (.rcd (.typ l L U)) i → GSubo Γ i (.sel p l) U
  /-- `subtyping.v:108-110`. -/
  | iStp_Sel {s : Sig} {Γ : GCtx s} {i : Nat} {p : Path s} {l : Label} {L U : GTy s} :
      GPatho Γ p (.rcd (.typ l L U)) i → GSubo Γ i L (.sel p l)
  /-- `subtyping.v:112-115`.  **Added** (GDOT-73).  `T1 ~Tp[ p := q ]* T2` is `ReplStar`. -/
  | iSngl_pq_Stp {s : Sig} {Γ : GCtx s} {i : Nat} {p q : Path s} {T₁ T₂ : GTy s} :
      ReplStar p q T₁ T₂ → GPatho Γ p (.sngl q) i → GSubo Γ i T₁ T₂
  /-- `subtyping.v:116-119`.  **Added** (GDOT-73). -/
  | iSngl_Stp_Sym {s : Sig} {Γ : GCtx s} {i : Nat} {p q : Path s} {T : GTy s} :
      GPatho Γ p T i → GSubo Γ i (.sngl p) (.sngl q) → GSubo Γ i (.sngl q) (.sngl p)
  /-- `subtyping.v:120-122`.  **Added** (GDOT-73). -/
  | iSngl_Stp_Self {s : Sig} {Γ : GCtx s} {i : Nat} {p : Path s} {T : GTy s} :
      GPatho Γ p T i → GSubo Γ i (.sngl p) T
  /-- `subtyping.v:125-127`.  The self of the recursive type enters at `▷ⁱ T₁`. -/
  | iMu_Stp_Mu {s : Sig} {Γ : GCtx s} {i : Nat} {T₁ T₂ : GTy (s,x)} :
      GSubo (Γ.consSelf (GTy.laterN i T₁)) i T₁ T₂ → GSubo Γ i (.mu T₁) (.mu T₂)
  /-- `subtyping.v:128-129`. -/
  | iMu_Stp {s : Sig} {Γ : GCtx s} {i : Nat} {T : GTy s} : GSubo Γ i (.mu T.weaken) T
  /-- `subtyping.v:130-131`. -/
  | iStp_Mu {s : Sig} {Γ : GCtx s} {i : Nat} {T : GTy s} : GSubo Γ i T (.mu T.weaken)
  /-- `subtyping.v:134-137`.  The parameter enters at `▷ⁱ⁺¹ T₂`. -/
  | iAll_Stp_All {s : Sig} {Γ : GCtx s} {i : Nat} {T₁ T₂ : GTy s} {U₁ U₂ : GTy (s,x)} :
      GSubo Γ i (.later T₂) (.later T₁) →
      GSubo (Γ.cons (GTy.laterN (i + 1) T₂)) i (.later U₁) (.later U₂) →
      GSubo Γ i (.all T₁ U₁) (.all T₂ U₂)
  /-- `subtyping.v:138-140`. -/
  | iFld_Stp_Fld {s : Sig} {Γ : GCtx s} {i : Nat} {l : Label} {T₁ T₂ : GTy s} :
      GSubo Γ i T₁ T₂ → GSubo Γ i (.rcd (.trm l T₁)) (.rcd (.trm l T₂))
  /-- `subtyping.v:141-144`. -/
  | iTyp_Stp_Typ {s : Sig} {Γ : GCtx s} {i : Nat} {l : Label} {L₁ L₂ U₁ U₂ : GTy s} :
      GSubo Γ i L₂ L₁ → GSubo Γ i U₁ U₂ →
      GSubo Γ i (.rcd (.typ l L₁ U₁)) (.rcd (.typ l L₂ U₂))
  /-- `subtyping.v:177-179`. -/
  | iStp_Eq {s : Sig} {Γ : GCtx s} {i : Nat} {T₁ T₂ : GTy s} : GEq T₁ T₂ → GSubo Γ i T₁ T₂
end

mutual
/-- `Γ t⊢ₜ e : T` (`typing.v:17-74`). -/
inductive GTypo : {s : Sig} → GCtx s → GTm s → GTy s → Type where
  /-- `typing.v:20-25`. -/
  | iT_All_E_p {s : Sig} {Γ : GCtx s} {e₁ : GTm s} {p₂ : Path s} {T₁ : GTy s}
      {T₂ : GTy (s,x)} :
      GTypo Γ e₁ (.all T₁ T₂) → GPatho Γ p₂ T₁ 0 →
      GTypo Γ (.app e₁ (path2tm p₂)) (T₂.substPath p₂)
  /-- `typing.v:27-30`. -/
  | iT_All_E {s : Sig} {Γ : GCtx s} {e₁ e₂ : GTm s} {T₁ T₂ : GTy s} :
      GTypo Γ e₁ (.all T₁ T₂.weaken) → GTypo Γ e₂ T₁ → GTypo Γ (.app e₁ e₂) T₂
  /-- `typing.v:31-34`. -/
  | iT_Obj_E {s : Sig} {Γ : GCtx s} {e : GTm s} {T : GTy s} {l : Label} :
      GTypo Γ e (.rcd (.trm l T)) → GTypo Γ (.proj e l) T
  /-- `typing.v:36-41`. -/
  | iT_All_I_Strong {s : Sig} {Γ Γ' : GCtx s} {e : GTm (s,x)} {T₁ : GTy s} {T₂ : GTy (s,x)} :
      CtxStrip Γ Γ' → GTypo (Γ'.cons T₁) e T₂ → GTypo Γ (.tv (.abs e)) (.all T₁ T₂)
  /-- `typing.v:42-45`. -/
  | iT_Obj_I {s : Sig} {Γ : GCtx s} {ds : GDms (s,x)} {T : GTy (s,x)} :
      GDmsTyo (Γ.consSelf (.later T)) ds T → GTypo Γ (.tv (.obj ds)) (.mu T)
  /-- `typing.v:48-51`. -/
  | iT_ISub {s : Sig} {Γ : GCtx s} {e : GTm s} {T₁ T₂ : GTy s} :
      GSubo Γ 0 T₁ T₂ → GTypo Γ e T₁ → GTypo Γ e T₂
  /-- `typing.v:52-55`. -/
  | iT_Skip {s : Sig} {Γ : GCtx s} {e : GTm s} {T : GTy s} :
      GTypo Γ e (.later T) → GTypo Γ (.skip e) T
  /-- `typing.v:56-59`. -/
  | iT_Path {s : Sig} {Γ : GCtx s} {p : Path s} {T : GTy s} :
      GPatho Γ p T 0 → GTypo Γ (path2tm p) T
/-- `Γ t⊢ds ds : T` (`typing.v:75-84`). -/
inductive GDmsTyo : {s : Sig} → GCtx s → GDms s → GTy s → Type where
  /-- `typing.v:76`. -/
  | iD_Nil {s : Sig} {Γ : GCtx s} : GDmsTyo Γ .nil .top
  /-- `typing.v:78-83`. -/
  | iD_Cons {s : Sig} {Γ : GCtx s} {l : Label} {d : GDm s} {ds : GDms s} {T₁ T₂ : GTy s} :
      GDmTyo Γ l d T₁ → GDmsTyo Γ ds T₂ → ds.hasnt l → GDmsTyo Γ (.cons l d ds) (.and T₁ T₂)
/-- `Γ t⊢{ l := d } : T` (`typing.v:85-104`). -/
inductive GDmTyo : {s : Sig} → GCtx s → Label → GDm s → GTy s → Type where
  /-- `typing.v:86-90`. -/
  | iD_Typ_Abs {s : Sig} {Γ : GCtx s} {l : Label} {T L U : GTy s} :
      GSubo Γ 0 L (.later T) → GSubo Γ 0 (.later T) U → GDmTyo Γ l (.tysyn T) (.rcd (.typ l L U))
  /-- `typing.v:91-93`, at a function. -/
  | iD_Val_fn {s : Sig} {Γ : GCtx s} {l : Label} {e : GTm (s,x)} {T : GTy s} :
      GTypo Γ (.tv (.abs e)) T → GDmTyo Γ l (.fn e) (.rcd (.trm l T))
  /-- `typing.v:91-93`, at an object. -/
  | iD_Val_ob {s : Sig} {Γ : GCtx s} {l : Label} {ds : GDms (s,x)} {T : GTy s} :
      GTypo Γ (.tv (.obj ds)) T → GDmTyo Γ l (.ob ds) (.rcd (.trm l T))
  /-- `typing.v:91-93`, at a variable. -/
  | iD_Val_var {s : Sig} {Γ : GCtx s} {l : Label} {x : BVar s .var} {T : GTy s} :
      GTypo Γ (.tv (.var x)) T → GDmTyo Γ l (.pt (.var x)) (.rcd (.trm l T))
  /-- `typing.v:94-96`. -/
  | iD_Path {s : Sig} {Γ : GCtx s} {l : Label} {p : Path s} {T : GTy s} :
      GPatho Γ p T 0 → GDmTyo Γ l (.pt p) (.rcd (.trm l T))
  /-- `typing.v:97-99`.  **Added** (GDOT-73).  The self of the stored object is declared at
  `▷T` **and at the singleton of the path `x₁.l`**, where `x₁` is the newest variable of `Γ`;
  the singleton is not under the later.  The rule is stated for a non-empty scope.  It has **no
  premise on the body**: the list `ds` may be empty, as in the artifact. -/
  | iD_Val_New {s : Sig} {Γ : GCtx (s,x)} {l : Label} {ds : GDms ((s,x),x)}
      {T : GTy ((s,x),x)} :
      GDmsTyo (Γ.consSelf (.and (.later T) (.sngl ((Path.var (.there .here)).sel l)))) ds T →
      GDmTyo Γ l (.ob ds) (.rcd (.trm l (.mu T)))
  /-- `typing.v:100-103`. -/
  | iD_Path_Sub {s : Sig} {Γ : GCtx s} {l : Label} {d : GDm s} {T₁ T₂ : GTy s} :
      GSubo Γ 0 T₁ T₂ → GDmTyo Γ l d (.rcd (.trm l T₁)) → GDmTyo Γ l d (.rcd (.trm l T₂))
end

/-! ## Every derivation of the accepted transcription is a derivation here

**S-raw.**  Constructor to constructor, at the same indices. -/

mutual
def rawPath {s : Sig} {Γ : GCtx s} {p : Path s} {T : GTy s} {i : Nat} :
    GPath Γ p T i → GPatho Γ p T i
  | .iP_Var h => .iP_Var h
  | .iP_Fld_E d => .iP_Fld_E (rawPath d)
  | .iP_ISub c d => .iP_ISub (rawSub c) (rawPath d)
  | .iP_Later d => .iP_Later (rawPath d)
  | .iP_Mu_I d => .iP_Mu_I (rawPath d)
  | .iP_Mu_E d => .iP_Mu_E (rawPath d)
  | .iP_Fld_I d => .iP_Fld_I (rawPath d)
  | .iP_Sngl_Trans d₁ d₂ => .iP_Sngl_Trans (rawPath d₁) (rawPath d₂)
  | .iP_Sngl_E d₁ d₂ => .iP_Sngl_E (rawPath d₁) (rawPath d₂)
def rawSub {s : Sig} {Γ : GCtx s} {i : Nat} {T₁ T₂ : GTy s} :
    GSub Γ i T₁ T₂ → GSubo Γ i T₁ T₂
  | .iStp_Refl => .iStp_Refl
  | .iStp_Trans c₁ c₂ => .iStp_Trans (rawSub c₁) (rawSub c₂)
  | .iLater_Idx_Stp c => .iLater_Idx_Stp (rawSub c)
  | .iIdx_Later_Stp c => .iIdx_Later_Stp (rawSub c)
  | .iStp_Add_Later => .iStp_Add_Later
  | .iStp_Top => .iStp_Top
  | .iBot_Stp => .iBot_Stp
  | .iAnd1_Stp => .iAnd1_Stp
  | .iAnd2_Stp => .iAnd2_Stp
  | .iStp_And c₁ c₂ => .iStp_And (rawSub c₁) (rawSub c₂)
  | .iSel_Stp d => .iSel_Stp (rawPath d)
  | .iStp_Sel d => .iStp_Sel (rawPath d)
  | .iMu_Stp_Mu c => .iMu_Stp_Mu (rawSub c)
  | .iMu_Stp => .iMu_Stp
  | .iStp_Mu => .iStp_Mu
  | .iAll_Stp_All c₁ c₂ => .iAll_Stp_All (rawSub c₁) (rawSub c₂)
  | .iFld_Stp_Fld c => .iFld_Stp_Fld (rawSub c)
  | .iTyp_Stp_Typ c₁ c₂ => .iTyp_Stp_Typ (rawSub c₁) (rawSub c₂)
  | .iStp_Eq h => .iStp_Eq h
end

mutual
def rawTyp {s : Sig} {Γ : GCtx s} {e : GTm s} {T : GTy s} : GTyp Γ e T → GTypo Γ e T
  | .iT_All_E_p d₁ d₂ => .iT_All_E_p (rawTyp d₁) (rawPath d₂)
  | .iT_All_E d₁ d₂ => .iT_All_E (rawTyp d₁) (rawTyp d₂)
  | .iT_Obj_E d => .iT_Obj_E (rawTyp d)
  | .iT_All_I_Strong h d => .iT_All_I_Strong h (rawTyp d)
  | .iT_Obj_I m => .iT_Obj_I (rawDms m)
  | .iT_ISub c d => .iT_ISub (rawSub c) (rawTyp d)
  | .iT_Skip d => .iT_Skip (rawTyp d)
  | .iT_Path d => .iT_Path (rawPath d)
def rawDms {s : Sig} {Γ : GCtx s} {ds : GDms s} {T : GTy s} : GDmsTy Γ ds T → GDmsTyo Γ ds T
  | .iD_Nil => .iD_Nil
  | .iD_Cons d m h => .iD_Cons (rawDm d) (rawDms m) h
def rawDm {s : Sig} {Γ : GCtx s} {l : Label} {d : GDm s} {T : GTy s} :
    GDmTy Γ l d T → GDmTyo Γ l d T
  | .iD_Typ_Abs c₁ c₂ => .iD_Typ_Abs (rawSub c₁) (rawSub c₂)
  | .iD_Val_fn d => .iD_Val_fn (rawTyp d)
  | .iD_Val_ob d => .iD_Val_ob (rawTyp d)
  | .iD_Val_var d => .iD_Val_var (rawTyp d)
  | .iD_Path d => .iD_Path (rawPath d)
  | .iD_Path_Sub c d => .iD_Path_Sub (rawSub c) (rawDm d)
end

/-! ## Two derived forms used by the forgetting maps -/

/-- A path typing at a later index: `iP_ISub` with `iStp_Add_Later`, then `iP_Later`. -/
def GPatho.up {s : Sig} {Γ : GCtx s} {p : Path s} {T : GTy s} {i : Nat}
    (d : GPatho Γ p T i) : GPatho Γ p T (i + 1) :=
  .iP_Later (.iP_ISub .iStp_Add_Later d)

/-- A path typing from index 0 to any index. -/
def GPatho.upTo {s : Sig} {Γ : GCtx s} {p : Path s} {T : GTy s}
    (d : GPatho Γ p T 0) : (i : Nat) → GPatho Γ p T i
  | 0 => d
  | i + 1 => (d.upTo i).up

/-- **The symmetric singleton**: from `p : q.type` at an index, `q : p.type` at that index.
`iP_Sngl_Inv`, `iP_Sngl_Refl`, `iSngl_Stp_Self`, `iSngl_Stp_Sym`, `iP_ISub`.  The artifact has
this construction for its old judgment (`old_subtyping_derived_rules.v:122-131`,
`iP_Sngl_Sym`). -/
def GPatho.sym {s : Sig} {Γ : GCtx s} {p q : Path s} {i : Nat}
    (h : GPatho Γ p (.sngl q) i) : GPatho Γ q (.sngl p) i :=
  .iP_ISub (.iSngl_Stp_Sym h (.iSngl_Stp_Self h)) (.iP_Sngl_Refl (.iP_Sngl_Inv h))

end CovOpen

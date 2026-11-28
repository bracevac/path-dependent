import OptPDot
import CovOpen.Raw

/-!
# Query for GDOT-79: gDOT∨, the transcribed gDOT with a union type (candidate syntax and rules)

Not a module of a project.  **Generated** by a scratch script from three accepted files of the
frozen tower (`probes/empty-object-proof/tower/`):

* `RuleAudit/Erasure.lean`, sha256 `17a4b0591ad110861ffb506eb25869d52bca76bc21428481e80ce6c9880e7634`: from its first `mutual` to `all_intro_strip`, which is about the accepted target and is left out
* `Coverage/Syntax.lean`, sha256 `b0784160fc5651508ca8a529b27dd4dfdc8b13b6bcb02541b7daa283353cba61`: from `mutual` (the terms) to the anchor environments, which are left out
* `CovOpen/Raw.lean`, sha256 `4ab15aeff03f59aca87bb95f6349752dd27c7f35efd82776b7ef4740eadee71d`: the replacement relations and the five judgments; the inclusion maps of that file are left out

The text is copied into the namespace `OptQ` with these changes and nothing else:

1. **The names are new**: every one of `GTy`, `GDec`, `GTm`, `GVl`, `GDm`, `GDms`, `GCtx`, `GEq`,
   `Strip`, `CtxStrip`, `TRepl`, `DRepl`, `ReplStar`, `GPatho`, `GSubo`, `GTypo`, `GDmsTyo`,
   `GDmTyo`, `path2tm`, `embed`, `embedDec`, `erase_embed`, `erase_embedDec`,
   `erase_self_later` gets the suffix `U` (and the three `…o` judgments lose their `o`).  The
   accepted declarations are not changed and not opened here.
2. **The erasure goes to pDOT∨** (`OptPDot.lean`): the accepted `GTy.erase` into the pinned
   `Ty` becomes `GTyU.erase` into `PDotU.Ty`.
3. **The union.**  `GTyU.or` (the artifact's `TOr`, `theories/Dot/syn/syn.v:64`).  Every match
   arm on `.and` is followed by a copy on `.or` (7 arms; and 1 tactic cases of `StripU.erase`).
   Added constructors, each from the artifact's rule of the given name, revision
   `203d45ea4be590e9dfca84ed83374494af0a3db4`: `StripU.or` (`ty_strip_cong_TOr_syn`,
   `typing_aux_defs.v:58-59`); `GEqU.later_or`, `GEqU.or` (`type_equiv_later_or`,
   `type_equiv_or`, `type_eq.v:13-14`, `22`); `TReplU.or1`, `TReplU.or2` (`ty_path_repl_TOr1`,
   `ty_path_repl_TOr2`, `path_repl.v:52-57`); **`GSubU.iStp_Or1`, `GSubU.iStp_Or2`,
   `GSubU.iOr_Stp`** (`subtyping.v:95-102`).
4. The path relation `PRepl` is the accepted `CovOpen.PRepl`: it is about paths only.

**Not transcribed**, as in the accepted transcription, which has none of the distribution
rules: the four rules of `subtyping.v` that distribute over unions, `iAnd_All_2_Stp_Distr`
(166), `iAnd_Typ_Stp_Distr` (170), `iOr_Fld_Stp_Distr` (172-173), `iDistr_And_Or_Stp` (175-176);
and the auxiliary `ty_sub_syn` of `typing_aux_defs.v`, which the accepted transcription does
not use either.
-/

namespace OptQ

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx)
open CovOpen (PRepl)

/-! ## Types, erasure, contexts and stripping (from `RuleAudit/Erasure.lean`) -/

mutual
/-- Types of the common fragment, with `later`. -/
inductive GTyU : Sig → Type where
  | top : GTyU s
  | bot : GTyU s
  | rcd : GDecU s → GTyU s
  | and : GTyU s → GTyU s → GTyU s
  | or : GTyU s → GTyU s → GTyU s          -- TOr (syn.v:64), the added constructor
  | sel : Path s → Label → GTyU s
  | mu : GTyU (s,x) → GTyU s
  | all : GTyU s → GTyU (s,x) → GTyU s
  | sngl : Path s → GTyU s
  | later : GTyU s → GTyU s
inductive GDecU : Sig → Type where
  | typ : Label → GTyU s → GTyU s → GDecU s
  | trm : Label → GTyU s → GDecU s
end

mutual
/-- **Erasure**: every `later` is deleted. -/
def GTyU.erase : GTyU s → Ty s
  | .top => .top
  | .bot => .bot
  | .rcd D => .rcd D.erase
  | .and T U => .and T.erase U.erase
  | .or T U => .or T.erase U.erase
  | .sel p A => .sel p A
  | .mu T => .mu T.erase
  | .all S T => .all S.erase T.erase
  | .sngl p => .sngl p
  | .later T => T.erase
def GDecU.erase : GDecU s → Dec s
  | .typ A S U => .typ A S.erase U.erase
  | .trm a T => .trm a T.erase
end

mutual
def GTyU.rename : GTyU s₁ → Rename s₁ s₂ → GTyU s₂
  | .top, _ => .top
  | .bot, _ => .bot
  | .rcd D, ρ => .rcd (D.rename ρ)
  | .and T U, ρ => .and (T.rename ρ) (U.rename ρ)
  | .or T U, ρ => .or (T.rename ρ) (U.rename ρ)
  | .sel p A, ρ => .sel (p.rename ρ) A
  | .mu T, ρ => .mu (T.rename ρ.lift)
  | .all S T, ρ => .all (S.rename ρ) (T.rename ρ.lift)
  | .sngl p, ρ => .sngl (p.rename ρ)
  | .later T, ρ => .later (T.rename ρ)
def GDecU.rename : GDecU s₁ → Rename s₁ s₂ → GDecU s₂
  | .typ A S U, ρ => .typ A (S.rename ρ) (U.rename ρ)
  | .trm a T, ρ => .trm a (T.rename ρ)
end

mutual
def GTyU.subst : GTyU s₁ → PathSubst s₁ s₂ → GTyU s₂
  | .top, _ => .top
  | .bot, _ => .bot
  | .rcd D, σ => .rcd (D.subst σ)
  | .and T U, σ => .and (T.subst σ) (U.subst σ)
  | .or T U, σ => .or (T.subst σ) (U.subst σ)
  | .sel p A, σ => .sel (p.subst σ) A
  | .mu T, σ => .mu (T.subst σ.lift)
  | .all S T, σ => .all (S.subst σ) (T.subst σ.lift)
  | .sngl p, σ => .sngl (p.subst σ)
  | .later T, σ => .later (T.subst σ)
def GDecU.subst : GDecU s₁ → PathSubst s₁ s₂ → GDecU s₂
  | .typ A S U, σ => .typ A (S.subst σ) (U.subst σ)
  | .trm a T, σ => .trm a (T.subst σ)
end

/-- Weakening past one new variable: the artifact's `shift`. -/
def GTyU.weaken (T : GTyU s) : GTyU (s,x) := T.rename Rename.succ

/-- Opening at a path: the artifact's `T .Tp[ p /]`. -/
def GTyU.substPath (T : GTyU (s,x)) (p : Path s) : GTyU s := T.subst (PathSubst.one p)

/-! ## Erasure and the binder operations -/

mutual
/-- **Erasure commutes with renaming.** -/
theorem GTyU.erase_rename : ∀ {s₁ s₂ : Sig} (T : GTyU s₁) (ρ : Rename s₁ s₂),
    (T.rename ρ).erase = T.erase.rename ρ
  | _, _, .top, _ => rfl
  | _, _, .bot, _ => rfl
  | _, _, .rcd D, ρ => by
      simp only [GTyU.rename, GTyU.erase, Ty.rename, GDecU.erase_rename D ρ]
  | _, _, .and T U, ρ => by
      simp only [GTyU.rename, GTyU.erase, Ty.rename, GTyU.erase_rename T ρ, GTyU.erase_rename U ρ]
  | _, _, .or T U, ρ => by
      simp only [GTyU.rename, GTyU.erase, Ty.rename, GTyU.erase_rename T ρ, GTyU.erase_rename U ρ]
  | _, _, .sel _ _, _ => rfl
  | _, _, .mu T, ρ => by
      simp only [GTyU.rename, GTyU.erase, Ty.rename, GTyU.erase_rename T ρ.lift]
  | _, _, .all S T, ρ => by
      simp only [GTyU.rename, GTyU.erase, Ty.rename, GTyU.erase_rename S ρ,
        GTyU.erase_rename T ρ.lift]
  | _, _, .sngl _, _ => rfl
  | _, _, .later T, ρ => by
      simp only [GTyU.rename, GTyU.erase, GTyU.erase_rename T ρ]
theorem GDecU.erase_rename : ∀ {s₁ s₂ : Sig} (D : GDecU s₁) (ρ : Rename s₁ s₂),
    (D.rename ρ).erase = D.erase.rename ρ
  | _, _, .typ A S U, ρ => by
      simp only [GDecU.rename, GDecU.erase, Dec.rename, GTyU.erase_rename S ρ,
        GTyU.erase_rename U ρ]
  | _, _, .trm a T, ρ => by
      simp only [GDecU.rename, GDecU.erase, Dec.rename, GTyU.erase_rename T ρ]
end

mutual
/-- **Erasure commutes with path substitution.** -/
theorem GTyU.erase_subst : ∀ {s₁ s₂ : Sig} (T : GTyU s₁) (σ : PathSubst s₁ s₂),
    (T.subst σ).erase = T.erase.subst σ
  | _, _, .top, _ => rfl
  | _, _, .bot, _ => rfl
  | _, _, .rcd D, σ => by
      simp only [GTyU.subst, GTyU.erase, Ty.subst, GDecU.erase_subst D σ]
  | _, _, .and T U, σ => by
      simp only [GTyU.subst, GTyU.erase, Ty.subst, GTyU.erase_subst T σ, GTyU.erase_subst U σ]
  | _, _, .or T U, σ => by
      simp only [GTyU.subst, GTyU.erase, Ty.subst, GTyU.erase_subst T σ, GTyU.erase_subst U σ]
  | _, _, .sel _ _, _ => rfl
  | _, _, .mu T, σ => by
      simp only [GTyU.subst, GTyU.erase, Ty.subst, GTyU.erase_subst T σ.lift]
  | _, _, .all S T, σ => by
      simp only [GTyU.subst, GTyU.erase, Ty.subst, GTyU.erase_subst S σ, GTyU.erase_subst T σ.lift]
  | _, _, .sngl _, _ => rfl
  | _, _, .later T, σ => by
      simp only [GTyU.subst, GTyU.erase, GTyU.erase_subst T σ]
theorem GDecU.erase_subst : ∀ {s₁ s₂ : Sig} (D : GDecU s₁) (σ : PathSubst s₁ s₂),
    (D.subst σ).erase = D.erase.subst σ
  | _, _, .typ A S U, σ => by
      simp only [GDecU.subst, GDecU.erase, Dec.subst, GTyU.erase_subst S σ, GTyU.erase_subst U σ]
  | _, _, .trm a T, σ => by
      simp only [GDecU.subst, GDecU.erase, Dec.subst, GTyU.erase_subst T σ]
end

/-- Erasure commutes with weakening. -/
theorem GTyU.erase_weaken {s : Sig} (T : GTyU s) : T.weaken.erase = T.erase.weaken :=
  GTyU.erase_rename T _

/-- Erasure commutes with opening at a path. -/
theorem GTyU.erase_substPath {s : Sig} (T : GTyU (s,x)) (p : Path s) :
    (T.substPath p).erase = T.erase.substPath p :=
  GTyU.erase_subst T _

/-! ## Laters -/

/-- **A later erases to nothing.** -/
theorem GTyU.erase_later {s : Sig} (T : GTyU s) : (GTyU.later T).erase = T.erase := rfl

/-- `▷ⁿ T`. -/
def GTyU.laterN {s : Sig} : Nat → GTyU s → GTyU s
  | 0, T => T
  | n + 1, T => .later (GTyU.laterN n T)

theorem GTyU.erase_laterN {s : Sig} : ∀ (n : Nat) (T : GTyU s), (GTyU.laterN n T).erase = T.erase
  | 0, _ => rfl
  | n + 1, T => GTyU.erase_laterN n T

/-- The two sides of the artifact's `iAnd_Later_Sub_Distr` have equal erasures. -/
theorem GTyU.erase_and_later {s : Sig} (T U : GTyU s) :
    (GTyU.and (.later T) (.later U)).erase = (GTyU.later (.and T U)).erase := rfl

/-- The two sides of the artifact's `iMu_Later_Sub_Distr` have equal erasures. -/
theorem GTyU.erase_mu_later {s : Sig} (T : GTyU (s,x)) :
    (GTyU.mu (.later T)).erase = (GTyU.later (.mu T)).erase := rfl

/-- The artifact's `type l >: L <: U`: bounds under a later. -/
def GDecU.typL {s : Sig} (A : Label) (L U : GTyU s) : GDecU s := .typ A (.later L) (.later U)

theorem GDecU.erase_typL {s : Sig} (A : Label) (L U : GTyU s) :
    (GDecU.typL A L U).erase = .typ A L.erase U.erase := rfl

/-! ## Every type is an erasure -/

mutual
/-- A type of the pinned syntax, in the syntax with laters. -/
def embedU : Ty s → GTyU s
  | .top => .top
  | .bot => .bot
  | .rcd D => .rcd (embedDecU D)
  | .and T U => .and (embedU T) (embedU U)
  | .or T U => .or (embedU T) (embedU U)
  | .sel p A => .sel p A
  | .mu T => .mu (embedU T)
  | .all S T => .all (embedU S) (embedU T)
  | .sngl p => .sngl p
def embedDecU : Dec s → GDecU s
  | .typ A S U => .typ A (embedU S) (embedU U)
  | .trm a T => .trm a (embedU T)
end

mutual
theorem erase_embedU : ∀ {s : Sig} (T : Ty s), (embedU T).erase = T
  | _, .top => rfl
  | _, .bot => rfl
  | _, .rcd D => by simp only [embedU, GTyU.erase, erase_embedDecU D]
  | _, .and T U => by simp only [embedU, GTyU.erase, erase_embedU T, erase_embedU U]
  | _, .or T U => by simp only [embedU, GTyU.erase, erase_embedU T, erase_embedU U]
  | _, .sel _ _ => rfl
  | _, .mu T => by simp only [embedU, GTyU.erase, erase_embedU T]
  | _, .all S T => by simp only [embedU, GTyU.erase, erase_embedU S, erase_embedU T]
  | _, .sngl _ => rfl
theorem erase_embedDecU : ∀ {s : Sig} (D : Dec s), (embedDecU D).erase = D
  | _, .typ A S U => by simp only [embedDecU, GDecU.erase, erase_embedU S, erase_embedU U]
  | _, .trm a T => by simp only [embedDecU, GDecU.erase, erase_embedU T]
end

/-! ## Stripping laters from a context -/

/-- The artifact's `⊢T T1 >>▷ T2`, on this fragment (here with its rule for unions, `or`). -/
inductive StripU : {s : Sig} → GTyU s → GTyU s → Prop where
  | id {s : Sig} {T : GTyU s} : StripU T T
  | later {s : Sig} {T : GTyU s} : StripU (.later T) T
  | and {s : Sig} {T₁ T₂ U₁ U₂ : GTyU s} :
      StripU T₁ U₁ → StripU T₂ U₂ → StripU (.and T₁ T₂) (.and U₁ U₂)
  /-- `ty_strip_cong_TOr_syn` (`typing_aux_defs.v:58-59`), the added constructor. -/
  | or {s : Sig} {T₁ T₂ U₁ U₂ : GTyU s} :
      StripU T₁ U₁ → StripU T₂ U₂ → StripU (.or T₁ T₂) (.or U₁ U₂)
  | cong {s : Sig} {T₁ T₂ : GTyU s} : StripU T₁ T₂ → StripU (.later T₁) (.later T₂)

/-- **Stripped types have equal erasures.** -/
theorem StripU.erase {s : Sig} {T U : GTyU s} (h : StripU T U) : T.erase = U.erase := by
  induction h with
  | id => rfl
  | later => rfl
  | and _ _ ih₁ ih₂ => simp only [GTyU.erase, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp only [GTyU.erase, ih₁, ih₂]
  | cong _ ih => simpa only [GTyU.erase] using ih

/-- Contexts with laters, with the two binders of the pinned syntax. -/
inductive GCtxU : Sig → Type where
  | nil : GCtxU []
  | cons : GCtxU s → GTyU s → GCtxU (s,x)
  | consSelf : GCtxU s → GTyU (s,x) → GCtxU (s,x)

def GCtxU.erase : GCtxU s → Ctx s
  | .nil => .nil
  | .cons Γ T => .cons Γ.erase T.erase
  | .consSelf Γ T => .consSelf Γ.erase T.erase

/-- **A self at `▷ⁿ T` erases to a self at the erasure of `T`**: the delayed self of the
artifact's object rule and of its `iMu_Sub_Mu` is the precise self after erasure. -/
theorem erase_self_laterU {s : Sig} (Γ : GCtxU s) (n : Nat) (T : GTyU (s,x)) :
    (Γ.consSelf (GTyU.laterN n T)).erase = Γ.erase.consSelf T.erase := by
  simp only [GCtxU.erase, GTyU.erase_laterN]

/-- The artifact's `⊢G Γ >>▷* Γ'`, entry by entry. -/
inductive CtxStripU : {s : Sig} → GCtxU s → GCtxU s → Prop where
  | nil : CtxStripU .nil .nil
  | cons {s : Sig} {Γ Γ' : GCtxU s} {T T' : GTyU s} :
      CtxStripU Γ Γ' → StripU T T' → CtxStripU (Γ.cons T) (Γ'.cons T')
  | consSelf {s : Sig} {Γ Γ' : GCtxU s} {T T' : GTyU (s,x)} :
      CtxStripU Γ Γ' → StripU T T' → CtxStripU (Γ.consSelf T) (Γ'.consSelf T')

/-- **Stripped contexts have equal erasures.** -/
theorem CtxStripU.erase {s : Sig} {Γ Γ' : GCtxU s} (h : CtxStripU Γ Γ') : Γ.erase = Γ'.erase := by
  induction h with
  | nil => rfl
  | cons _ hT ih => simp only [GCtxU.erase, ih, hT.erase]
  | consSelf _ hT ih => simp only [GCtxU.erase, ih, hT.erase]

/-! ## Terms, lookup and type equivalence (from `Coverage/Syntax.lean`) -/

mutual
/-- gDOT terms of the fragment (`syn.v:35-39`). -/
inductive GTmU : Sig → Type where
  | tv : GVlU s → GTmU s                       -- tv v
  | app : GTmU s → GTmU s → GTmU s              -- tapp e₁ e₂
  | proj : GTmU s → Label → GTmU s             -- tproj e l
  | skip : GTmU s → GTmU s                     -- tskip e
/-- gDOT values of the fragment (`syn.v:45-49`). -/
inductive GVlU : Sig → Type where
  | var : BVar s .var → GVlU s                -- vvar x
  | abs : GTmU (s,x) → GVlU s                  -- vabs e
  | obj : GDmsU (s,x) → GVlU s                 -- vobj ds
/-- gDOT definitions of the fragment (`syn.v:51-54`). -/
inductive GDmU : Sig → Type where
  | tysyn : GTyU s → GDmU s                    -- dtysyn T
  | fn : GTmU (s,x) → GDmU s                   -- dpt (pv (vabs e))
  | ob : GDmsU (s,x) → GDmU s                  -- dpt (pv (vobj ds))
  | pt : Path s → GDmU s                      -- dpt p, p rooted at a variable
/-- gDOT definition lists (`syn.v:83`), the first definition first. -/
inductive GDmsU : Sig → Type where
  | nil : GDmsU s                             -- []
  | cons : Label → GDmU s → GDmsU s → GDmsU s   -- (l, d) :: ds
end

/-- A path as a term (`syn.v:440-444`). -/
def path2tmU : Path s → GTmU s
  | .var x => .tv (.var x)
  | .sel p l => .proj (path2tmU p) l

mutual
def GTmU.rename : GTmU s₁ → Rename s₁ s₂ → GTmU s₂
  | .tv v, ρ => .tv (v.rename ρ)
  | .app e₁ e₂, ρ => .app (e₁.rename ρ) (e₂.rename ρ)
  | .proj e l, ρ => .proj (e.rename ρ) l
  | .skip e, ρ => .skip (e.rename ρ)
def GVlU.rename : GVlU s₁ → Rename s₁ s₂ → GVlU s₂
  | .var x, ρ => .var (ρ.var x)
  | .abs e, ρ => .abs (e.rename ρ.lift)
  | .obj ds, ρ => .obj (ds.rename ρ.lift)
def GDmU.rename : GDmU s₁ → Rename s₁ s₂ → GDmU s₂
  | .tysyn T, ρ => .tysyn (T.rename ρ)
  | .fn e, ρ => .fn (e.rename ρ.lift)
  | .ob ds, ρ => .ob (ds.rename ρ.lift)
  | .pt p, ρ => .pt (p.rename ρ)
def GDmsU.rename : GDmsU s₁ → Rename s₁ s₂ → GDmsU s₂
  | .nil, _ => .nil
  | .cons l d ds, ρ => .cons l (d.rename ρ) (ds.rename ρ)
end

/-- Weakening past one new variable. -/
def GTmU.weaken (e : GTmU s) : GTmU (s,x) := e.rename Rename.succ

/-- The first definition at a label (`dms_lookup`, `syn.v:487`). -/
def GDmsU.lookup : GDmsU s → Label → Option (GDmU s)
  | .nil, _ => none
  | .cons l' d ds, l => if l = l' then some d else ds.lookup l

/-- No definition at a label (`dms_hasnt`, `lr_syn_aux.v:214`). -/
def GDmsU.hasnt (ds : GDmsU s) (l : Label) : Prop := ds.lookup l = none

/-! ## Contexts -/

/-- The declaration of a variable, in the scope of the context: the artifact's `shiftN x T`
(`subtyping.v:16-19`). -/
def GCtxU.lookup : GCtxU s → BVar s .var → GTyU s
  | .cons _ T, .here => T.weaken
  | .consSelf _ T, .here => T
  | .cons Γ _, .there y => (Γ.lookup y).weaken
  | .consSelf Γ _, .there y => (Γ.lookup y).weaken

/-! ## Type equivalence -/

/-- The artifact's `|- T1 == T2` (`type_eq.v:10-37`), on the fragment. -/
inductive GEqU : {s : Sig} → GTyU s → GTyU s → Prop where
  | later_and {s : Sig} {T₁ T₂ : GTyU s} : GEqU (.later (.and T₁ T₂)) (.and (.later T₁) (.later T₂))
  /-- `type_equiv_later_or` (`type_eq.v:13-14`), added. -/
  | later_or {s : Sig} {T₁ T₂ : GTyU s} : GEqU (.later (.or T₁ T₂)) (.or (.later T₁) (.later T₂))
  | later_mu {s : Sig} {T : GTyU (s,x)} : GEqU (.later (.mu T)) (.mu (.later T))
  | top {s : Sig} : GEqU (.top : GTyU s) .top
  | bot {s : Sig} : GEqU (.bot : GTyU s) .bot
  | and {s : Sig} {T₁ T₂ U₁ U₂ : GTyU s} : GEqU T₁ T₂ → GEqU U₁ U₂ → GEqU (.and T₁ U₁) (.and T₂ U₂)
  /-- `type_equiv_or` (`type_eq.v:22`), added. -/
  | or {s : Sig} {T₁ T₂ U₁ U₂ : GTyU s} : GEqU T₁ T₂ → GEqU U₁ U₂ → GEqU (.or T₁ U₁) (.or T₂ U₂)
  | later {s : Sig} {T₁ T₂ : GTyU s} : GEqU T₁ T₂ → GEqU (.later T₁) (.later T₂)
  | all {s : Sig} {S₁ S₂ : GTyU s} {T₁ T₂ : GTyU (s,x)} :
      GEqU S₁ S₂ → GEqU T₁ T₂ → GEqU (.all S₁ T₁) (.all S₂ T₂)
  | mu {s : Sig} {T₁ T₂ : GTyU (s,x)} : GEqU T₁ T₂ → GEqU (.mu T₁) (.mu T₂)
  | vmem {s : Sig} {l : Label} {T₁ T₂ : GTyU s} :
      GEqU T₁ T₂ → GEqU (.rcd (.trm l T₁)) (.rcd (.trm l T₂))
  | tmem {s : Sig} {l : Label} {L₁ L₂ U₁ U₂ : GTyU s} :
      GEqU L₁ L₂ → GEqU U₁ U₂ → GEqU (.rcd (.typ l L₁ U₁)) (.rcd (.typ l L₂ U₂))
  | sel {s : Sig} {p : Path s} {l : Label} : GEqU (.sel p l) (.sel p l)
  | sing {s : Sig} {p : Path s} : GEqU (.sngl p) (.sngl p)
  | symm {s : Sig} {T₁ T₂ : GTyU s} : GEqU T₁ T₂ → GEqU T₂ T₁
  | trans {s : Sig} {T₁ T₂ T₃ : GTyU s} : GEqU T₁ T₂ → GEqU T₂ T₃ → GEqU T₁ T₃

/-! ## Replacement of a path in a type (from `CovOpen/Raw.lean`) -/

mutual
/-- `T1 ~Tp[ p := q ] T2` (`path_repl.v:45-91`), one occurrence. -/
inductive TReplU : {s : Sig} → Path s → Path s → GTyU s → GTyU s → Prop where
  /-- `ty_path_repl_TAnd1`. -/
  | and1 {s : Sig} {p q : Path s} {T₁ T₂ U : GTyU s} :
      TReplU p q T₁ T₂ → TReplU p q (.and T₁ U) (.and T₂ U)
  /-- `ty_path_repl_TAnd2`. -/
  | and2 {s : Sig} {p q : Path s} {T₁ T₂ U : GTyU s} :
      TReplU p q T₁ T₂ → TReplU p q (.and U T₁) (.and U T₂)
  /-- `ty_path_repl_TOr1` (`path_repl.v:52-54`), added. -/
  | or1 {s : Sig} {p q : Path s} {T₁ T₂ U : GTyU s} :
      TReplU p q T₁ T₂ → TReplU p q (.or T₁ U) (.or T₂ U)
  /-- `ty_path_repl_TOr2` (`path_repl.v:55-57`), added. -/
  | or2 {s : Sig} {p q : Path s} {T₁ T₂ U : GTyU s} :
      TReplU p q T₁ T₂ → TReplU p q (.or U T₁) (.or U T₂)
  /-- `ty_path_repl_TLater`. -/
  | later {s : Sig} {p q : Path s} {T₁ T₂ : GTyU s} :
      TReplU p q T₁ T₂ → TReplU p q (.later T₁) (.later T₂)
  /-- `ty_path_repl_TAll1`. -/
  | all1 {s : Sig} {p q : Path s} {S₁ S₂ : GTyU s} {T : GTyU (s,x)} :
      TReplU p q S₁ S₂ → TReplU p q (.all S₁ T) (.all S₂ T)
  /-- `ty_path_repl_TAll2`: the paths shifted under the binder. -/
  | all2 {s : Sig} {p q : Path s} {S : GTyU s} {T₁ T₂ : GTyU (s,x)} :
      TReplU p.weaken q.weaken T₁ T₂ → TReplU p q (.all S T₁) (.all S T₂)
  /-- `ty_path_repl_TMu`: the paths shifted under the binder. -/
  | mu {s : Sig} {p q : Path s} {T₁ T₂ : GTyU (s,x)} :
      TReplU p.weaken q.weaken T₁ T₂ → TReplU p q (.mu T₁) (.mu T₂)
  /-- `ty_path_repl_TVMem` and `ty_path_repl_kTTMem`: a declaration. -/
  | rcd {s : Sig} {p q : Path s} {D₁ D₂ : GDecU s} :
      DReplU p q D₁ D₂ → TReplU p q (.rcd D₁) (.rcd D₂)
  /-- `ty_path_repl_kTSel`. -/
  | sel {s : Sig} {p q : Path s} {p₁ p₂ : Path s} {A : Label} :
      PRepl p q p₁ p₂ → TReplU p q (.sel p₁ A) (.sel p₂ A)
  /-- `ty_path_repl_TSing`. -/
  | sngl {s : Sig} {p q : Path s} {p₁ p₂ : Path s} :
      PRepl p q p₁ p₂ → TReplU p q (.sngl p₁) (.sngl p₂)
/-- The replacement in a declaration: `ty_path_repl_TVMem` for a field, and
`kind_path_repl_kintv1`, `kind_path_repl_kintv2` (`path_repl.v:92-98`) for the two bounds of a
type member. -/
inductive DReplU : {s : Sig} → Path s → Path s → GDecU s → GDecU s → Prop where
  | trm {s : Sig} {p q : Path s} {a : Label} {T₁ T₂ : GTyU s} :
      TReplU p q T₁ T₂ → DReplU p q (.trm a T₁) (.trm a T₂)
  | typ1 {s : Sig} {p q : Path s} {A : Label} {L₁ L₂ U : GTyU s} :
      TReplU p q L₁ L₂ → DReplU p q (.typ A L₁ U) (.typ A L₂ U)
  | typ2 {s : Sig} {p q : Path s} {A : Label} {L U₁ U₂ : GTyU s} :
      TReplU p q U₁ U₂ → DReplU p q (.typ A L U₁) (.typ A L U₂)
end

/-- `T1 ~Tp[ p := q ]* T2` (`path_repl.v:111-112`): the reflexive-transitive closure, with the
two constructors of the artifact's `rtc`. -/
inductive ReplStarU {s : Sig} (p q : Path s) : GTyU s → GTyU s → Prop where
  | refl {T : GTyU s} : ReplStarU p q T T
  | step {T₁ T₂ T₃ : GTyU s} : TReplU p q T₁ T₂ → ReplStarU p q T₂ T₃ → ReplStarU p q T₁ T₃

/-- One step is in the closure. -/
theorem ReplStarU.one {s : Sig} {p q : Path s} {T₁ T₂ : GTyU s} (h : TReplU p q T₁ T₂) :
    ReplStarU p q T₁ T₂ := .step h .refl

/-! ## The judgments -/

mutual
/-- `Γ t⊢ₚ p : T, i` (`subtyping.v:15-63`). -/
inductive GPathU : {s : Sig} → GCtxU s → Path s → GTyU s → Nat → Type where
  /-- `subtyping.v:16-19`. -/
  | iP_Var {s : Sig} {Γ : GCtxU s} {x : BVar s .var} {T : GTyU s} :
      Γ.lookup x = T → GPathU Γ (.var x) T 0
  /-- `subtyping.v:24-26`. -/
  | iP_Fld_E {s : Sig} {Γ : GCtxU s} {p : Path s} {T : GTyU s} {i : Nat} {l : Label} :
      GPathU Γ p (.rcd (.trm l T)) i → GPathU Γ (p.sel l) T i
  /-- `subtyping.v:27-31`. -/
  | iP_ISub {s : Sig} {Γ : GCtxU s} {p : Path s} {T₁ T₂ : GTyU s} {i : Nat} :
      GSubU Γ i T₁ T₂ → GPathU Γ p T₁ i → GPathU Γ p T₂ i
  /-- `subtyping.v:32-35`. -/
  | iP_Later {s : Sig} {Γ : GCtxU s} {p : Path s} {T : GTyU s} {i : Nat} :
      GPathU Γ p (.later T) i → GPathU Γ p T (i + 1)
  /-- `subtyping.v:36-39`. -/
  | iP_Mu_I {s : Sig} {Γ : GCtxU s} {p : Path s} {T : GTyU (s,x)} {i : Nat} :
      GPathU Γ p (T.substPath p) i → GPathU Γ p (.mu T) i
  /-- `subtyping.v:40-43`. -/
  | iP_Mu_E {s : Sig} {Γ : GCtxU s} {p : Path s} {T : GTyU (s,x)} {i : Nat} :
      GPathU Γ p (.mu T) i → GPathU Γ p (T.substPath p) i
  /-- `subtyping.v:44-47`. -/
  | iP_Fld_I {s : Sig} {Γ : GCtxU s} {p : Path s} {T : GTyU s} {i : Nat} {l : Label} :
      GPathU Γ (p.sel l) T i → GPathU Γ p (.rcd (.trm l T)) i
  /-- `subtyping.v:48-50`.  **Added** (GDOT-73). -/
  | iP_Sngl_Refl {s : Sig} {Γ : GCtxU s} {p : Path s} {T : GTyU s} {i : Nat} :
      GPathU Γ p T i → GPathU Γ p (.sngl p) i
  /-- `subtyping.v:51-54`.  **Added** (GDOT-73).  The artifact's side condition
  `atomic_path_root q` has no premise here: every path of this syntax is rooted at a
  variable. -/
  | iP_Sngl_Inv {s : Sig} {Γ : GCtxU s} {p q : Path s} {i : Nat} :
      GPathU Γ p (.sngl q) i → GPathU Γ q .top i
  /-- `subtyping.v:55-58`. -/
  | iP_Sngl_Trans {s : Sig} {Γ : GCtxU s} {p q : Path s} {T : GTyU s} {i : Nat} :
      GPathU Γ p (.sngl q) i → GPathU Γ q T i → GPathU Γ p T i
  /-- `subtyping.v:59-62`. -/
  | iP_Sngl_E {s : Sig} {Γ : GCtxU s} {p q : Path s} {T : GTyU s} {l : Label} {i : Nat} :
      GPathU Γ p (.sngl q) i → GPathU Γ (q.sel l) T i → GPathU Γ (p.sel l) (.sngl (q.sel l)) i
/-- `Γ t⊢ₜ T1 <:[i] T2` (`subtyping.v:64-189`). -/
inductive GSubU : {s : Sig} → GCtxU s → Nat → GTyU s → GTyU s → Type where
  /-- `subtyping.v:65-66`. -/
  | iStp_Refl {s : Sig} {Γ : GCtxU s} {i : Nat} {T : GTyU s} : GSubU Γ i T T
  /-- `subtyping.v:67-70`. -/
  | iStp_Trans {s : Sig} {Γ : GCtxU s} {i : Nat} {T₁ T₂ T₃ : GTyU s} :
      GSubU Γ i T₁ T₂ → GSubU Γ i T₂ T₃ → GSubU Γ i T₁ T₃
  /-- `subtyping.v:71-73`. -/
  | iLater_Idx_Stp {s : Sig} {Γ : GCtxU s} {i : Nat} {T₁ T₂ : GTyU s} :
      GSubU Γ (i + 1) T₁ T₂ → GSubU Γ i (.later T₁) (.later T₂)
  /-- `subtyping.v:74-76`. -/
  | iIdx_Later_Stp {s : Sig} {Γ : GCtxU s} {i : Nat} {T₁ T₂ : GTyU s} :
      GSubU Γ i (.later T₁) (.later T₂) → GSubU Γ (i + 1) T₁ T₂
  /-- `subtyping.v:79-80`. -/
  | iStp_Add_Later {s : Sig} {Γ : GCtxU s} {i : Nat} {T : GTyU s} : GSubU Γ i T (.later T)
  /-- `subtyping.v:83-84`. -/
  | iStp_Top {s : Sig} {Γ : GCtxU s} {i : Nat} {T : GTyU s} : GSubU Γ i T .top
  /-- `subtyping.v:85-86`. -/
  | iBot_Stp {s : Sig} {Γ : GCtxU s} {i : Nat} {T : GTyU s} : GSubU Γ i .bot T
  /-- `subtyping.v:87-88`. -/
  | iAnd1_Stp {s : Sig} {Γ : GCtxU s} {i : Nat} {T₁ T₂ : GTyU s} : GSubU Γ i (.and T₁ T₂) T₁
  /-- `subtyping.v:89-90`. -/
  | iAnd2_Stp {s : Sig} {Γ : GCtxU s} {i : Nat} {T₁ T₂ : GTyU s} : GSubU Γ i (.and T₁ T₂) T₂
  /-- `subtyping.v:91-94`. -/
  | iStp_And {s : Sig} {Γ : GCtxU s} {i : Nat} {T U₁ U₂ : GTyU s} :
      GSubU Γ i T U₁ → GSubU Γ i T U₂ → GSubU Γ i T (.and U₁ U₂)
  /-- `subtyping.v:95-96`, `iStp_Or1`: added. -/
  | iStp_Or1 {s : Sig} {Γ : GCtxU s} {i : Nat} {T₁ T₂ : GTyU s} : GSubU Γ i T₁ (.or T₁ T₂)
  /-- `subtyping.v:97-98`, `iStp_Or2`: added. -/
  | iStp_Or2 {s : Sig} {Γ : GCtxU s} {i : Nat} {T₁ T₂ : GTyU s} : GSubU Γ i T₂ (.or T₁ T₂)
  /-- `subtyping.v:99-102`, `iOr_Stp`: added. -/
  | iOr_Stp {s : Sig} {Γ : GCtxU s} {i : Nat} {T₁ T₂ U : GTyU s} :
      GSubU Γ i T₁ U → GSubU Γ i T₂ U → GSubU Γ i (.or T₁ T₂) U
  /-- `subtyping.v:105-107`. -/
  | iSel_Stp {s : Sig} {Γ : GCtxU s} {i : Nat} {p : Path s} {l : Label} {L U : GTyU s} :
      GPathU Γ p (.rcd (.typ l L U)) i → GSubU Γ i (.sel p l) U
  /-- `subtyping.v:108-110`. -/
  | iStp_Sel {s : Sig} {Γ : GCtxU s} {i : Nat} {p : Path s} {l : Label} {L U : GTyU s} :
      GPathU Γ p (.rcd (.typ l L U)) i → GSubU Γ i L (.sel p l)
  /-- `subtyping.v:112-115`.  **Added** (GDOT-73).  `T1 ~Tp[ p := q ]* T2` is `ReplStarU`. -/
  | iSngl_pq_Stp {s : Sig} {Γ : GCtxU s} {i : Nat} {p q : Path s} {T₁ T₂ : GTyU s} :
      ReplStarU p q T₁ T₂ → GPathU Γ p (.sngl q) i → GSubU Γ i T₁ T₂
  /-- `subtyping.v:116-119`.  **Added** (GDOT-73). -/
  | iSngl_Stp_Sym {s : Sig} {Γ : GCtxU s} {i : Nat} {p q : Path s} {T : GTyU s} :
      GPathU Γ p T i → GSubU Γ i (.sngl p) (.sngl q) → GSubU Γ i (.sngl q) (.sngl p)
  /-- `subtyping.v:120-122`.  **Added** (GDOT-73). -/
  | iSngl_Stp_Self {s : Sig} {Γ : GCtxU s} {i : Nat} {p : Path s} {T : GTyU s} :
      GPathU Γ p T i → GSubU Γ i (.sngl p) T
  /-- `subtyping.v:125-127`.  The self of the recursive type enters at `▷ⁱ T₁`. -/
  | iMu_Stp_Mu {s : Sig} {Γ : GCtxU s} {i : Nat} {T₁ T₂ : GTyU (s,x)} :
      GSubU (Γ.consSelf (GTyU.laterN i T₁)) i T₁ T₂ → GSubU Γ i (.mu T₁) (.mu T₂)
  /-- `subtyping.v:128-129`. -/
  | iMu_Stp {s : Sig} {Γ : GCtxU s} {i : Nat} {T : GTyU s} : GSubU Γ i (.mu T.weaken) T
  /-- `subtyping.v:130-131`. -/
  | iStp_Mu {s : Sig} {Γ : GCtxU s} {i : Nat} {T : GTyU s} : GSubU Γ i T (.mu T.weaken)
  /-- `subtyping.v:134-137`.  The parameter enters at `▷ⁱ⁺¹ T₂`. -/
  | iAll_Stp_All {s : Sig} {Γ : GCtxU s} {i : Nat} {T₁ T₂ : GTyU s} {U₁ U₂ : GTyU (s,x)} :
      GSubU Γ i (.later T₂) (.later T₁) →
      GSubU (Γ.cons (GTyU.laterN (i + 1) T₂)) i (.later U₁) (.later U₂) →
      GSubU Γ i (.all T₁ U₁) (.all T₂ U₂)
  /-- `subtyping.v:138-140`. -/
  | iFld_Stp_Fld {s : Sig} {Γ : GCtxU s} {i : Nat} {l : Label} {T₁ T₂ : GTyU s} :
      GSubU Γ i T₁ T₂ → GSubU Γ i (.rcd (.trm l T₁)) (.rcd (.trm l T₂))
  /-- `subtyping.v:141-144`. -/
  | iTyp_Stp_Typ {s : Sig} {Γ : GCtxU s} {i : Nat} {l : Label} {L₁ L₂ U₁ U₂ : GTyU s} :
      GSubU Γ i L₂ L₁ → GSubU Γ i U₁ U₂ →
      GSubU Γ i (.rcd (.typ l L₁ U₁)) (.rcd (.typ l L₂ U₂))
  /-- `subtyping.v:177-179`. -/
  | iStp_Eq {s : Sig} {Γ : GCtxU s} {i : Nat} {T₁ T₂ : GTyU s} : GEqU T₁ T₂ → GSubU Γ i T₁ T₂
end

mutual
/-- `Γ t⊢ₜ e : T` (`typing.v:17-74`). -/
inductive GTypU : {s : Sig} → GCtxU s → GTmU s → GTyU s → Type where
  /-- `typing.v:20-25`. -/
  | iT_All_E_p {s : Sig} {Γ : GCtxU s} {e₁ : GTmU s} {p₂ : Path s} {T₁ : GTyU s}
      {T₂ : GTyU (s,x)} :
      GTypU Γ e₁ (.all T₁ T₂) → GPathU Γ p₂ T₁ 0 →
      GTypU Γ (.app e₁ (path2tmU p₂)) (T₂.substPath p₂)
  /-- `typing.v:27-30`. -/
  | iT_All_E {s : Sig} {Γ : GCtxU s} {e₁ e₂ : GTmU s} {T₁ T₂ : GTyU s} :
      GTypU Γ e₁ (.all T₁ T₂.weaken) → GTypU Γ e₂ T₁ → GTypU Γ (.app e₁ e₂) T₂
  /-- `typing.v:31-34`. -/
  | iT_Obj_E {s : Sig} {Γ : GCtxU s} {e : GTmU s} {T : GTyU s} {l : Label} :
      GTypU Γ e (.rcd (.trm l T)) → GTypU Γ (.proj e l) T
  /-- `typing.v:36-41`. -/
  | iT_All_I_Strong {s : Sig} {Γ Γ' : GCtxU s} {e : GTmU (s,x)} {T₁ : GTyU s} {T₂ : GTyU (s,x)} :
      CtxStripU Γ Γ' → GTypU (Γ'.cons T₁) e T₂ → GTypU Γ (.tv (.abs e)) (.all T₁ T₂)
  /-- `typing.v:42-45`. -/
  | iT_Obj_I {s : Sig} {Γ : GCtxU s} {ds : GDmsU (s,x)} {T : GTyU (s,x)} :
      GDmsTyU (Γ.consSelf (.later T)) ds T → GTypU Γ (.tv (.obj ds)) (.mu T)
  /-- `typing.v:48-51`. -/
  | iT_ISub {s : Sig} {Γ : GCtxU s} {e : GTmU s} {T₁ T₂ : GTyU s} :
      GSubU Γ 0 T₁ T₂ → GTypU Γ e T₁ → GTypU Γ e T₂
  /-- `typing.v:52-55`. -/
  | iT_Skip {s : Sig} {Γ : GCtxU s} {e : GTmU s} {T : GTyU s} :
      GTypU Γ e (.later T) → GTypU Γ (.skip e) T
  /-- `typing.v:56-59`. -/
  | iT_Path {s : Sig} {Γ : GCtxU s} {p : Path s} {T : GTyU s} :
      GPathU Γ p T 0 → GTypU Γ (path2tmU p) T
/-- `Γ t⊢ds ds : T` (`typing.v:75-84`). -/
inductive GDmsTyU : {s : Sig} → GCtxU s → GDmsU s → GTyU s → Type where
  /-- `typing.v:76`. -/
  | iD_Nil {s : Sig} {Γ : GCtxU s} : GDmsTyU Γ .nil .top
  /-- `typing.v:78-83`. -/
  | iD_Cons {s : Sig} {Γ : GCtxU s} {l : Label} {d : GDmU s} {ds : GDmsU s} {T₁ T₂ : GTyU s} :
      GDmTyU Γ l d T₁ → GDmsTyU Γ ds T₂ → ds.hasnt l → GDmsTyU Γ (.cons l d ds) (.and T₁ T₂)
/-- `Γ t⊢{ l := d } : T` (`typing.v:85-104`). -/
inductive GDmTyU : {s : Sig} → GCtxU s → Label → GDmU s → GTyU s → Type where
  /-- `typing.v:86-90`. -/
  | iD_Typ_Abs {s : Sig} {Γ : GCtxU s} {l : Label} {T L U : GTyU s} :
      GSubU Γ 0 L (.later T) → GSubU Γ 0 (.later T) U → GDmTyU Γ l (.tysyn T) (.rcd (.typ l L U))
  /-- `typing.v:91-93`, at a function. -/
  | iD_Val_fn {s : Sig} {Γ : GCtxU s} {l : Label} {e : GTmU (s,x)} {T : GTyU s} :
      GTypU Γ (.tv (.abs e)) T → GDmTyU Γ l (.fn e) (.rcd (.trm l T))
  /-- `typing.v:91-93`, at an object. -/
  | iD_Val_ob {s : Sig} {Γ : GCtxU s} {l : Label} {ds : GDmsU (s,x)} {T : GTyU s} :
      GTypU Γ (.tv (.obj ds)) T → GDmTyU Γ l (.ob ds) (.rcd (.trm l T))
  /-- `typing.v:91-93`, at a variable. -/
  | iD_Val_var {s : Sig} {Γ : GCtxU s} {l : Label} {x : BVar s .var} {T : GTyU s} :
      GTypU Γ (.tv (.var x)) T → GDmTyU Γ l (.pt (.var x)) (.rcd (.trm l T))
  /-- `typing.v:94-96`. -/
  | iD_Path {s : Sig} {Γ : GCtxU s} {l : Label} {p : Path s} {T : GTyU s} :
      GPathU Γ p T 0 → GDmTyU Γ l (.pt p) (.rcd (.trm l T))
  /-- `typing.v:97-99`.  **Added** (GDOT-73).  The self of the stored object is declared at
  `▷T` **and at the singleton of the path `x₁.l`**, where `x₁` is the newest variable of `Γ`;
  the singleton is not under the later.  The rule is stated for a non-empty scope.  It has **no
  premise on the body**: the list `ds` may be empty, as in the artifact. -/
  | iD_Val_New {s : Sig} {Γ : GCtxU (s,x)} {l : Label} {ds : GDmsU ((s,x),x)}
      {T : GTyU ((s,x),x)} :
      GDmsTyU (Γ.consSelf (.and (.later T) (.sngl ((Path.var (.there .here)).sel l)))) ds T →
      GDmTyU Γ l (.ob ds) (.rcd (.trm l (.mu T)))
  /-- `typing.v:100-103`. -/
  | iD_Path_Sub {s : Sig} {Γ : GCtxU s} {l : Label} {d : GDmU s} {T₁ T₂ : GTyU s} :
      GSubU Γ 0 T₁ T₂ → GDmTyU Γ l d (.rcd (.trm l T₁)) → GDmTyU Γ l d (.rcd (.trm l T₂))
end

end OptQ

import SealSource.Rules

/-!
# Erasing laters, on the common fragment of types (GDOT-26, new)

An auxiliary syntax and an erasure, to make the statements of the rule audit exact.  It is not a
translation of derivations: nothing here relates a gDOT derivation to a derivation of the
accepted judgment.

**The fragment.**  `GTy` is the pinned type syntax with one more former, `later`.  It has the
formers that gDOT's types and ours share: `⊤`, `⊥`, intersection, function types, recursive
types, records with a field or a type member, selections `p.A` and singletons `p.type`, **over
the paths of the pinned syntax**, whose root is a variable.  It has no union type, no primitive
type, no higher kind and no path rooted at a value: those formers of the artifact have no image
here, and the erasure is not defined on them.

**The erasure.**  `GTy.erase` deletes every `later` and keeps every other former and binder.

* `erase_rename`, `erase_subst`: **erasure commutes with renaming and with path substitution**,
  so with weakening (`erase_weaken`: the artifact's `shift`) and with opening at a path
  (`erase_substPath`: the artifact's `T .Tp[ p /]`, and `T.|[x/]` for a variable).
* `erase_later`, `erase_laterN`: `▷T` and `▷ⁿ T` erase to the erasure of `T`.  So the two sides
  of each index rule of the artifact (`iLater_Sub`, `iSub_Later`, `iSub_Add_Later`) and of its
  derived distribution rules (`erase_and_later`, `erase_mu_later`) have **equal** erasures.
* `GDec.typL`, `erase_typL`: the artifact's `type l >: L <: U` is `TTMem l (▷L) (▷U)`; it erases
  to `{l : L..U}`.
* `embed`, `erase_embed`: every type of the pinned syntax is the erasure of itself.
* `Strip`, `Strip.erase`: the artifact's `⊢T T1 >>▷ T2`, the relation that strips laters from a
  context entry, on this fragment: **stripped types have equal erasures.**
* `GCtx`, `GCtx.erase`, `CtxStrip`, `CtxStrip.erase`: contexts with the two binders of the pinned
  syntax; `⊢G Γ >>▷* Γ'` relates contexts with equal erasures.  `erase_self_later`: a self at
  `▷ⁿ T` erases to a self at the erasure of `T`.
* `all_intro_strip`: the erased form of the artifact's `iT_All_I_Strong`, with its stripping
  premise kept: it is the accepted `ty_all_intro`, the premise being an equality of contexts
  after erasure.
-/

namespace RuleAudit

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val)
open SealSource

/-! ## Types with laters -/

mutual
/-- Types of the common fragment, with `later`. -/
inductive GTy : Sig → Type where
  | top : GTy s
  | bot : GTy s
  | rcd : GDec s → GTy s
  | and : GTy s → GTy s → GTy s
  | sel : Path s → Label → GTy s
  | mu : GTy (s,x) → GTy s
  | all : GTy s → GTy (s,x) → GTy s
  | sngl : Path s → GTy s
  | later : GTy s → GTy s
inductive GDec : Sig → Type where
  | typ : Label → GTy s → GTy s → GDec s
  | trm : Label → GTy s → GDec s
end

mutual
/-- **Erasure**: every `later` is deleted. -/
def GTy.erase : GTy s → Ty s
  | .top => .top
  | .bot => .bot
  | .rcd D => .rcd D.erase
  | .and T U => .and T.erase U.erase
  | .sel p A => .sel p A
  | .mu T => .mu T.erase
  | .all S T => .all S.erase T.erase
  | .sngl p => .sngl p
  | .later T => T.erase
def GDec.erase : GDec s → Dec s
  | .typ A S U => .typ A S.erase U.erase
  | .trm a T => .trm a T.erase
end

mutual
def GTy.rename : GTy s₁ → Rename s₁ s₂ → GTy s₂
  | .top, _ => .top
  | .bot, _ => .bot
  | .rcd D, ρ => .rcd (D.rename ρ)
  | .and T U, ρ => .and (T.rename ρ) (U.rename ρ)
  | .sel p A, ρ => .sel (p.rename ρ) A
  | .mu T, ρ => .mu (T.rename ρ.lift)
  | .all S T, ρ => .all (S.rename ρ) (T.rename ρ.lift)
  | .sngl p, ρ => .sngl (p.rename ρ)
  | .later T, ρ => .later (T.rename ρ)
def GDec.rename : GDec s₁ → Rename s₁ s₂ → GDec s₂
  | .typ A S U, ρ => .typ A (S.rename ρ) (U.rename ρ)
  | .trm a T, ρ => .trm a (T.rename ρ)
end

mutual
def GTy.subst : GTy s₁ → PathSubst s₁ s₂ → GTy s₂
  | .top, _ => .top
  | .bot, _ => .bot
  | .rcd D, σ => .rcd (D.subst σ)
  | .and T U, σ => .and (T.subst σ) (U.subst σ)
  | .sel p A, σ => .sel (p.subst σ) A
  | .mu T, σ => .mu (T.subst σ.lift)
  | .all S T, σ => .all (S.subst σ) (T.subst σ.lift)
  | .sngl p, σ => .sngl (p.subst σ)
  | .later T, σ => .later (T.subst σ)
def GDec.subst : GDec s₁ → PathSubst s₁ s₂ → GDec s₂
  | .typ A S U, σ => .typ A (S.subst σ) (U.subst σ)
  | .trm a T, σ => .trm a (T.subst σ)
end

/-- Weakening past one new variable: the artifact's `shift`. -/
def GTy.weaken (T : GTy s) : GTy (s,x) := T.rename Rename.succ

/-- Opening at a path: the artifact's `T .Tp[ p /]`. -/
def GTy.substPath (T : GTy (s,x)) (p : Path s) : GTy s := T.subst (PathSubst.one p)

/-! ## Erasure and the binder operations -/

mutual
/-- **Erasure commutes with renaming.** -/
theorem GTy.erase_rename : ∀ {s₁ s₂ : Sig} (T : GTy s₁) (ρ : Rename s₁ s₂),
    (T.rename ρ).erase = T.erase.rename ρ
  | _, _, .top, _ => rfl
  | _, _, .bot, _ => rfl
  | _, _, .rcd D, ρ => by
      simp only [GTy.rename, GTy.erase, Ty.rename, GDec.erase_rename D ρ]
  | _, _, .and T U, ρ => by
      simp only [GTy.rename, GTy.erase, Ty.rename, GTy.erase_rename T ρ, GTy.erase_rename U ρ]
  | _, _, .sel _ _, _ => rfl
  | _, _, .mu T, ρ => by
      simp only [GTy.rename, GTy.erase, Ty.rename, GTy.erase_rename T ρ.lift]
  | _, _, .all S T, ρ => by
      simp only [GTy.rename, GTy.erase, Ty.rename, GTy.erase_rename S ρ,
        GTy.erase_rename T ρ.lift]
  | _, _, .sngl _, _ => rfl
  | _, _, .later T, ρ => by
      simp only [GTy.rename, GTy.erase, GTy.erase_rename T ρ]
theorem GDec.erase_rename : ∀ {s₁ s₂ : Sig} (D : GDec s₁) (ρ : Rename s₁ s₂),
    (D.rename ρ).erase = D.erase.rename ρ
  | _, _, .typ A S U, ρ => by
      simp only [GDec.rename, GDec.erase, Dec.rename, GTy.erase_rename S ρ,
        GTy.erase_rename U ρ]
  | _, _, .trm a T, ρ => by
      simp only [GDec.rename, GDec.erase, Dec.rename, GTy.erase_rename T ρ]
end

mutual
/-- **Erasure commutes with path substitution.** -/
theorem GTy.erase_subst : ∀ {s₁ s₂ : Sig} (T : GTy s₁) (σ : PathSubst s₁ s₂),
    (T.subst σ).erase = T.erase.subst σ
  | _, _, .top, _ => rfl
  | _, _, .bot, _ => rfl
  | _, _, .rcd D, σ => by
      simp only [GTy.subst, GTy.erase, Ty.subst, GDec.erase_subst D σ]
  | _, _, .and T U, σ => by
      simp only [GTy.subst, GTy.erase, Ty.subst, GTy.erase_subst T σ, GTy.erase_subst U σ]
  | _, _, .sel _ _, _ => rfl
  | _, _, .mu T, σ => by
      simp only [GTy.subst, GTy.erase, Ty.subst, GTy.erase_subst T σ.lift]
  | _, _, .all S T, σ => by
      simp only [GTy.subst, GTy.erase, Ty.subst, GTy.erase_subst S σ, GTy.erase_subst T σ.lift]
  | _, _, .sngl _, _ => rfl
  | _, _, .later T, σ => by
      simp only [GTy.subst, GTy.erase, GTy.erase_subst T σ]
theorem GDec.erase_subst : ∀ {s₁ s₂ : Sig} (D : GDec s₁) (σ : PathSubst s₁ s₂),
    (D.subst σ).erase = D.erase.subst σ
  | _, _, .typ A S U, σ => by
      simp only [GDec.subst, GDec.erase, Dec.subst, GTy.erase_subst S σ, GTy.erase_subst U σ]
  | _, _, .trm a T, σ => by
      simp only [GDec.subst, GDec.erase, Dec.subst, GTy.erase_subst T σ]
end

/-- Erasure commutes with weakening. -/
theorem GTy.erase_weaken {s : Sig} (T : GTy s) : T.weaken.erase = T.erase.weaken :=
  GTy.erase_rename T _

/-- Erasure commutes with opening at a path. -/
theorem GTy.erase_substPath {s : Sig} (T : GTy (s,x)) (p : Path s) :
    (T.substPath p).erase = T.erase.substPath p :=
  GTy.erase_subst T _

/-! ## Laters -/

/-- **A later erases to nothing.** -/
theorem GTy.erase_later {s : Sig} (T : GTy s) : (GTy.later T).erase = T.erase := rfl

/-- `▷ⁿ T`. -/
def GTy.laterN {s : Sig} : Nat → GTy s → GTy s
  | 0, T => T
  | n + 1, T => .later (GTy.laterN n T)

theorem GTy.erase_laterN {s : Sig} : ∀ (n : Nat) (T : GTy s), (GTy.laterN n T).erase = T.erase
  | 0, _ => rfl
  | n + 1, T => GTy.erase_laterN n T

/-- The two sides of the artifact's `iAnd_Later_Sub_Distr` have equal erasures. -/
theorem GTy.erase_and_later {s : Sig} (T U : GTy s) :
    (GTy.and (.later T) (.later U)).erase = (GTy.later (.and T U)).erase := rfl

/-- The two sides of the artifact's `iMu_Later_Sub_Distr` have equal erasures. -/
theorem GTy.erase_mu_later {s : Sig} (T : GTy (s,x)) :
    (GTy.mu (.later T)).erase = (GTy.later (.mu T)).erase := rfl

/-- The artifact's `type l >: L <: U`: bounds under a later. -/
def GDec.typL {s : Sig} (A : Label) (L U : GTy s) : GDec s := .typ A (.later L) (.later U)

theorem GDec.erase_typL {s : Sig} (A : Label) (L U : GTy s) :
    (GDec.typL A L U).erase = .typ A L.erase U.erase := rfl

/-! ## Every type is an erasure -/

mutual
/-- A type of the pinned syntax, in the syntax with laters. -/
def embed : Ty s → GTy s
  | .top => .top
  | .bot => .bot
  | .rcd D => .rcd (embedDec D)
  | .and T U => .and (embed T) (embed U)
  | .sel p A => .sel p A
  | .mu T => .mu (embed T)
  | .all S T => .all (embed S) (embed T)
  | .sngl p => .sngl p
def embedDec : Dec s → GDec s
  | .typ A S U => .typ A (embed S) (embed U)
  | .trm a T => .trm a (embed T)
end

mutual
theorem erase_embed : ∀ {s : Sig} (T : Ty s), (embed T).erase = T
  | _, .top => rfl
  | _, .bot => rfl
  | _, .rcd D => by simp only [embed, GTy.erase, erase_embedDec D]
  | _, .and T U => by simp only [embed, GTy.erase, erase_embed T, erase_embed U]
  | _, .sel _ _ => rfl
  | _, .mu T => by simp only [embed, GTy.erase, erase_embed T]
  | _, .all S T => by simp only [embed, GTy.erase, erase_embed S, erase_embed T]
  | _, .sngl _ => rfl
theorem erase_embedDec : ∀ {s : Sig} (D : Dec s), (embedDec D).erase = D
  | _, .typ A S U => by simp only [embedDec, GDec.erase, erase_embed S, erase_embed U]
  | _, .trm a T => by simp only [embedDec, GDec.erase, erase_embed T]
end

/-! ## Stripping laters from a context -/

/-- The artifact's `⊢T T1 >>▷ T2`, on this fragment (it has one more rule, for unions). -/
inductive Strip : {s : Sig} → GTy s → GTy s → Prop where
  | id {s : Sig} {T : GTy s} : Strip T T
  | later {s : Sig} {T : GTy s} : Strip (.later T) T
  | and {s : Sig} {T₁ T₂ U₁ U₂ : GTy s} :
      Strip T₁ U₁ → Strip T₂ U₂ → Strip (.and T₁ T₂) (.and U₁ U₂)
  | cong {s : Sig} {T₁ T₂ : GTy s} : Strip T₁ T₂ → Strip (.later T₁) (.later T₂)

/-- **Stripped types have equal erasures.** -/
theorem Strip.erase {s : Sig} {T U : GTy s} (h : Strip T U) : T.erase = U.erase := by
  induction h with
  | id => rfl
  | later => rfl
  | and _ _ ih₁ ih₂ => simp only [GTy.erase, ih₁, ih₂]
  | cong _ ih => simpa only [GTy.erase] using ih

/-- Contexts with laters, with the two binders of the pinned syntax. -/
inductive GCtx : Sig → Type where
  | nil : GCtx []
  | cons : GCtx s → GTy s → GCtx (s,x)
  | consSelf : GCtx s → GTy (s,x) → GCtx (s,x)

def GCtx.erase : GCtx s → Ctx s
  | .nil => .nil
  | .cons Γ T => .cons Γ.erase T.erase
  | .consSelf Γ T => .consSelf Γ.erase T.erase

/-- **A self at `▷ⁿ T` erases to a self at the erasure of `T`**: the delayed self of the
artifact's object rule and of its `iMu_Sub_Mu` is the precise self after erasure. -/
theorem erase_self_later {s : Sig} (Γ : GCtx s) (n : Nat) (T : GTy (s,x)) :
    (Γ.consSelf (GTy.laterN n T)).erase = Γ.erase.consSelf T.erase := by
  simp only [GCtx.erase, GTy.erase_laterN]

/-- The artifact's `⊢G Γ >>▷* Γ'`, entry by entry. -/
inductive CtxStrip : {s : Sig} → GCtx s → GCtx s → Prop where
  | nil : CtxStrip .nil .nil
  | cons {s : Sig} {Γ Γ' : GCtx s} {T T' : GTy s} :
      CtxStrip Γ Γ' → Strip T T' → CtxStrip (Γ.cons T) (Γ'.cons T')
  | consSelf {s : Sig} {Γ Γ' : GCtx s} {T T' : GTy (s,x)} :
      CtxStrip Γ Γ' → Strip T T' → CtxStrip (Γ.consSelf T) (Γ'.consSelf T')

/-- **Stripped contexts have equal erasures.** -/
theorem CtxStrip.erase {s : Sig} {Γ Γ' : GCtx s} (h : CtxStrip Γ Γ') : Γ.erase = Γ'.erase := by
  induction h with
  | nil => rfl
  | cons _ hT ih => simp only [GCtx.erase, ih, hT.erase]
  | consSelf _ hT ih => simp only [GCtx.erase, ih, hT.erase]

/-- **The erased `iT_All_I_Strong`**, with its stripping premise: a function is typed from its
body in the stripped context extended by the parameter.  After erasure the two contexts are
equal, and the rule is the accepted `ty_all_intro`.  The claim environment is arbitrary, lifted
under the parameter. -/
def all_intro_strip {s : Sig} {Γ Γ' : GCtx s} (h : CtxStrip Γ Γ') {Δ : SCl s} {T₁ : GTy s}
    {T₂ : GTy (s,x)} {e : Tm (s,x)}
    (d : STy (Γ'.cons T₁).erase Δ.lift e T₂.erase) :
    STy Γ.erase Δ (.val (.lam T₁.erase e)) (GTy.all T₁ T₂).erase :=
  have d' : STy (Γ'.erase.cons T₁.erase) Δ.lift e T₂.erase := d
  .ty_all_intro (h.erase ▸ d')

end RuleAudit

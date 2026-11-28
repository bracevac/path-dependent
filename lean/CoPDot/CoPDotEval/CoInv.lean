import CoPDotEval.Resolution

/-!
# Inversion of coercion typing under `C-Conv`

A derivation of `CTy J Γ c S T` ends in any number of `C-Conv`.  `CTyH J Γ c S' T'` is the
judgment whose last rule is not a conversion (one constructor per other rule of probe 2's `CTy`,
with the same premises), and `CTy.peel` says that every derivation is one of those followed by
conversions of the two endpoints, at an admissible relation.  The inversions for the fourteen
coercion formers follow by `cases`.  They are for the full rules of probe 2 and extend the three
of probe 1.

Extended copy (probe 9): one more head rule and one more inversion, `inv_mu`, for the coercion
between recursive types.
-/

namespace CoPDotEval

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv)
open CoPDotAnn (PEv Co PTy CTy)

/-- Coercion typing whose last rule is not `C-Conv`. -/
inductive CTyH {s : Sig} (J : PRel s) (Γ : Ctx s) : Co s → Ty s → Ty s → Prop where
  | id {T : Ty s} : CTyH J Γ .id T T
  | top {T : Ty s} : CTyH J Γ .top T .top
  | bot {T : Ty s} : CTyH J Γ .bot .bot T
  | seq {c d : Co s} {S M T : Ty s} : CTy J Γ c S M → CTy J Γ d M T → CTyH J Γ (.seq c d) S T
  | p1 {T U : Ty s} : CTyH J Γ .p1 (.and T U) T
  | p2 {T U : Ty s} : CTyH J Γ .p2 (.and T U) U
  | pair {c d : Co s} {S T U : Ty s} :
      CTy J Γ c S T → CTy J Γ d S U → CTyH J Γ (.pair c d) S (.and T U)
  | fld {c : Co s} {a : Label} {T U : Ty s} :
      CTy J Γ c T U → CTyH J Γ (.fld a c) (.rcd (.trm a T)) (.rcd (.trm a U))
  | typ {c d : Co s} {A : Label} {S₁ S₂ T₁ T₂ : Ty s} :
      CTy J Γ c S₂ S₁ → CTy J Γ d T₁ T₂ →
      CTyH J Γ (.typ A c d) (.rcd (.typ A S₁ T₁)) (.rcd (.typ A S₂ T₂))
  | all {c : Co s} {d : Co (s,x)} {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)} :
      CTy J Γ c S₂ S₁ → CTy J.lift (Γ.cons S₂) d T₁ T₂ →
      CTyH J Γ (.all c d) (.all S₁ T₁) (.all S₂ T₂)
  | dn {R : PEv s} {A : Label} {S T : Ty s} :
      PTy J Γ R (.rcd (.typ A S T)) → CTyH J Γ (.dn R A) S (.sel R.path A)
  | up {R : PEv s} {A : Label} {S T : Ty s} :
      PTy J Γ R (.rcd (.typ A S T)) → CTyH J Γ (.up R A) (.sel R.path A) T
  | rp {P Q : PEv s} {q : Path s} {U : Ty s} {H : Ty (s,x)} :
      PTy J Γ P (.sngl q) → PTy J Γ Q U → Q.path = q →
      CTyH J Γ (.rp P Q H) (H.substPath P.path) (H.substPath q)
  | rq {P Q : PEv s} {q : Path s} {U : Ty s} {H : Ty (s,x)} :
      PTy J Γ P (.sngl q) → PTy J Γ Q U → Q.path = q →
      CTyH J Γ (.rq P Q H) (H.substPath q) (H.substPath P.path)
  | mu {c : Co (s,x)} {T₁ T₂ : Ty (s,x)} :
      CTy J.lift (Γ.consSelf T₁) c T₁ T₂ → CoPDotAnn.NoSelf c →
      CTyH J Γ (.mu c) (.mu T₁) (.mu T₂)
  | dnS {p : Path s} {A : Label} {L : Ty s} : CTyH J Γ (.dnS p A L) L (.sel p A)

/-- Every coercion typing is a head rule between converted endpoints. -/
theorem CTy.peel {s : Sig} {J : PRel s} (hJ : J.Admissible) {Γ : Ctx s} {c : Co s} {S T : Ty s}
    (h : CTy J Γ c S T) : ∃ S' T', CTyH J Γ c S' T' ∧ Conv J S S' ∧ Conv J T' T := by
  match h with
  | .id => exact ⟨_, _, .id, Conv.refl hJ _, Conv.refl hJ _⟩
  | .top => exact ⟨_, _, .top, Conv.refl hJ _, Conv.refl hJ _⟩
  | .bot => exact ⟨_, _, .bot, Conv.refl hJ _, Conv.refl hJ _⟩
  | .seq h₁ h₂ => exact ⟨_, _, .seq h₁ h₂, Conv.refl hJ _, Conv.refl hJ _⟩
  | .p1 => exact ⟨_, _, .p1, Conv.refl hJ _, Conv.refl hJ _⟩
  | .p2 => exact ⟨_, _, .p2, Conv.refl hJ _, Conv.refl hJ _⟩
  | .pair h₁ h₂ => exact ⟨_, _, .pair h₁ h₂, Conv.refl hJ _, Conv.refl hJ _⟩
  | .fld h₁ => exact ⟨_, _, .fld h₁, Conv.refl hJ _, Conv.refl hJ _⟩
  | .typ h₁ h₂ => exact ⟨_, _, .typ h₁ h₂, Conv.refl hJ _, Conv.refl hJ _⟩
  | .all h₁ h₂ => exact ⟨_, _, .all h₁ h₂, Conv.refl hJ _, Conv.refl hJ _⟩
  | .dn h₁ => exact ⟨_, _, .dn h₁, Conv.refl hJ _, Conv.refl hJ _⟩
  | .up h₁ => exact ⟨_, _, .up h₁, Conv.refl hJ _, Conv.refl hJ _⟩
  | .rp h₁ h₂ h₃ => exact ⟨_, _, .rp h₁ h₂ h₃, Conv.refl hJ _, Conv.refl hJ _⟩
  | .rq h₁ h₂ h₃ => exact ⟨_, _, .rq h₁ h₂ h₃, Conv.refl hJ _, Conv.refl hJ _⟩
  | .mu h₁ h₂ => exact ⟨_, _, .mu h₁ h₂, Conv.refl hJ _, Conv.refl hJ _⟩
  | .dnS => exact ⟨_, _, .dnS, Conv.refl hJ _, Conv.refl hJ _⟩
  | .conv h' hS hT =>
      obtain ⟨S', T', hh, h₁, h₂⟩ := CTy.peel hJ h'
      exact ⟨S', T', hh, Conv.trans hJ hS h₁, Conv.trans hJ h₂ hT⟩

section Inversions

variable {s : Sig} {J : PRel s} (hJ : J.Admissible) {Γ : Ctx s}
include hJ

theorem inv_id {S T : Ty s} (h : CTy J Γ .id S T) : Conv J S T := by
  obtain ⟨S', T', hh, hS, hT⟩ := CTy.peel hJ h
  cases hh with
  | id => exact Conv.trans hJ hS hT

theorem inv_top {S T : Ty s} (h : CTy J Γ .top S T) : Conv J .top T := by
  obtain ⟨S', T', hh, _, hT⟩ := CTy.peel hJ h
  cases hh with
  | top => exact hT

theorem inv_bot {S T : Ty s} (h : CTy J Γ .bot S T) : Conv J S .bot := by
  obtain ⟨S', T', hh, hS, _⟩ := CTy.peel hJ h
  cases hh with
  | bot => exact hS

theorem inv_seq {c d : Co s} {S T : Ty s} (h : CTy J Γ (.seq c d) S T) :
    ∃ M, CTy J Γ c S M ∧ CTy J Γ d M T := by
  obtain ⟨S', T', hh, hS, hT⟩ := CTy.peel hJ h
  cases hh with
  | seq h₁ h₂ => exact ⟨_, .conv h₁ hS (Conv.refl hJ _), .conv h₂ (Conv.refl hJ _) hT⟩

theorem inv_p1 {S T : Ty s} (h : CTy J Γ .p1 S T) :
    ∃ T' U', Conv J S (.and T' U') ∧ Conv J T' T := by
  obtain ⟨S', T', hh, hS, hT⟩ := CTy.peel hJ h
  cases hh with
  | p1 => exact ⟨_, _, hS, hT⟩

theorem inv_p2 {S T : Ty s} (h : CTy J Γ .p2 S T) :
    ∃ T' U', Conv J S (.and T' U') ∧ Conv J U' T := by
  obtain ⟨S', T', hh, hS, hT⟩ := CTy.peel hJ h
  cases hh with
  | p2 => exact ⟨_, _, hS, hT⟩

theorem inv_pair {c d : Co s} {S N : Ty s} (h : CTy J Γ (.pair c d) S N) :
    ∃ T U, Conv J (.and T U) N ∧ CTy J Γ c S T ∧ CTy J Γ d S U := by
  obtain ⟨S', T', hh, hS, hT⟩ := CTy.peel hJ h
  cases hh with
  | pair h₁ h₂ =>
      exact ⟨_, _, hT, .conv h₁ hS (Conv.refl hJ _), .conv h₂ hS (Conv.refl hJ _)⟩

theorem inv_fld {c : Co s} {a : Label} {S N : Ty s} (h : CTy J Γ (.fld a c) S N) :
    ∃ T U, Conv J S (.rcd (.trm a T)) ∧ Conv J (.rcd (.trm a U)) N ∧ CTy J Γ c T U := by
  obtain ⟨S', T', hh, hS, hT⟩ := CTy.peel hJ h
  cases hh with
  | fld h₁ => exact ⟨_, _, hS, hT, h₁⟩

theorem inv_typ {c d : Co s} {A : Label} {S N : Ty s} (h : CTy J Γ (.typ A c d) S N) :
    ∃ S₁ S₂ T₁ T₂, Conv J S (.rcd (.typ A S₁ T₁)) ∧ Conv J (.rcd (.typ A S₂ T₂)) N ∧
      CTy J Γ c S₂ S₁ ∧ CTy J Γ d T₁ T₂ := by
  obtain ⟨S', T', hh, hS, hT⟩ := CTy.peel hJ h
  cases hh with
  | typ h₁ h₂ => exact ⟨_, _, _, _, hS, hT, h₁, h₂⟩

theorem inv_all {c : Co s} {d : Co (s,x)} {S N : Ty s} (h : CTy J Γ (.all c d) S N) :
    ∃ (S₁ S₂ : Ty s) (T₁ T₂ : Ty (s,x)), Conv J S (.all S₁ T₁) ∧ Conv J (.all S₂ T₂) N := by
  obtain ⟨S', T', hh, hS, hT⟩ := CTy.peel hJ h
  cases hh with
  | all _ _ => exact ⟨_, _, _, _, hS, hT⟩

theorem inv_dn {R : PEv s} {A : Label} {S T : Ty s} (h : CTy J Γ (.dn R A) S T) :
    ∃ S₀ T₀, PTy J Γ R (.rcd (.typ A S₀ T₀)) ∧ Conv J S S₀ ∧ Conv J (.sel R.path A) T := by
  obtain ⟨S', T', hh, hS, hT⟩ := CTy.peel hJ h
  cases hh with
  | dn h₁ => exact ⟨_, _, h₁, hS, hT⟩

theorem inv_up {R : PEv s} {A : Label} {S T : Ty s} (h : CTy J Γ (.up R A) S T) :
    ∃ S₀ T₀, PTy J Γ R (.rcd (.typ A S₀ T₀)) ∧ Conv J S (.sel R.path A) ∧ Conv J T₀ T := by
  obtain ⟨S', T', hh, hS, hT⟩ := CTy.peel hJ h
  cases hh with
  | up h₁ => exact ⟨_, _, h₁, hS, hT⟩

theorem inv_rp {P Q : PEv s} {H : Ty (s,x)} {S T : Ty s} (h : CTy J Γ (.rp P Q H) S T) :
    ∃ (q : Path s) (U : Ty s), PTy J Γ P (.sngl q) ∧ PTy J Γ Q U ∧ Q.path = q ∧
      Conv J S (H.substPath P.path) ∧ Conv J (H.substPath q) T := by
  obtain ⟨S', T', hh, hS, hT⟩ := CTy.peel hJ h
  cases hh with
  | rp h₁ h₂ h₃ => exact ⟨_, _, h₁, h₂, h₃, hS, hT⟩

theorem inv_rq {P Q : PEv s} {H : Ty (s,x)} {S T : Ty s} (h : CTy J Γ (.rq P Q H) S T) :
    ∃ (q : Path s) (U : Ty s), PTy J Γ P (.sngl q) ∧ PTy J Γ Q U ∧ Q.path = q ∧
      Conv J S (H.substPath q) ∧ Conv J (H.substPath P.path) T := by
  obtain ⟨S', T', hh, hS, hT⟩ := CTy.peel hJ h
  cases hh with
  | rq h₁ h₂ h₃ => exact ⟨_, _, h₁, h₂, h₃, hS, hT⟩

/-- Inversion of `C-Mu` under conversion.  Both endpoints are recursive types up to conversion;
the body is typed under the self declared at the **source body** `T₁`, at the lifted relation,
and it does not read the self. -/
theorem inv_mu {c : Co (s,x)} {S N : Ty s} (h : CTy J Γ (.mu c) S N) :
    ∃ (T₁ T₂ : Ty (s,x)), Conv J S (.mu T₁) ∧ Conv J (.mu T₂) N ∧ CoPDotAnn.NoSelf c ∧
      CTy J.lift (Γ.consSelf T₁) c T₁ T₂ := by
  obtain ⟨S', T', hh, hS, hT⟩ := CTy.peel hJ h
  cases hh with
  | mu h₁ h₂ => exact ⟨_, _, hS, hT, h₂, h₁⟩

/-- Inversion of `C-DnS` under conversion (GDOT-4): the source converts to the carried lower
bound, and the selection at the carried path converts to the target. -/
theorem inv_dnS {p : Path s} {A : Label} {L S N : Ty s} (h : CTy J Γ (.dnS p A L) S N) :
    Conv J S L ∧ Conv J (.sel p A) N := by
  obtain ⟨S', T', hh, hS, hT⟩ := CTy.peel hJ h
  cases hh with
  | dnS => exact ⟨hS, hT⟩

end Inversions

end CoPDotEval

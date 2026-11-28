import Coercions.CoPDot.Core.Rules
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Relation
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Conversion
import Coercions.CoPDot.PDot.ReplU
import Coercions.CoPDot.PDot.TypingU
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Evidence
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Terms
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Reskel
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Occurs
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Typing
import Coercions.CoPDot.Core.Proof.CoPDotEval.Shape
import Coercions.CoPDot.Core.Proof.CoPDotEval.Lookup
import Coercions.CoPDot.Core.Proof.CoPDotEval.Resolution

/-! *Ported for GDOT-80-R2* from `OptProof/CoPDotEval/CoInv.lean` of the frozen GDOT-80 package (sha256 `fcfa2356a4d94d8de7a8168d6c339ad6d60e5748dd5496b8d0074711af1244ef`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `CoPDotEval.CoInv` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/probe3/CoPDotEval/CoInv.lean` (sha256 `1846dadc5e9ac8e1c05478c3b5bc7ef14c212514d63be4b48eb9f0ff1bcf13b0`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace CoPDotEvalW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW (PEv Co PTy CTy)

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
      CTy J.lift (Γ.consSelf T₁) c T₁ T₂ → CoPDotAnnW.NoSelf c →
      CTyH J Γ (.mu c) (.mu T₁) (.mu T₂)
  | dnS {p : Path s} {A : Label} {L : Ty s} : CTyH J Γ (.dnS p A L) L (.sel p A)
  /-- **GDOT-80**: the union and singleton coercions. -/
  | inl {T U : Ty s} : CTyH J Γ .inl T (.or T U)
  | inr {T U : Ty s} : CTyH J Γ .inr U (.or T U)
  | case {c d : Co s} {T U V : Ty s} :
      CTy J Γ c T V → CTy J Γ d U V → CTyH J Γ (.case c d) (.or T U) V
  | sself {P : PEv s} {T : Ty s} : PTy J Γ P T → CTyH J Γ (.sself P) (.sngl P.path) T
  /-- **GDOT-80-R2**: recursive-type elimination. -/
  | unmu {T : Ty s} : CTyH J Γ .unmu (.mu T.weaken) T


/-- Every coercion typing is a head rule between converted endpoints. -/
theorem CTy.peel {s : Sig} {J : PRel s} (hJ : J.Admissible) {Γ : Ctx s} {c : Co s} {S T : Ty s}
    (h : CTy J Γ c S T) : ∃ S' T', CTyH J Γ c S' T' ∧ Conv J S S' ∧ Conv J T' T := by
  match h with
  | .id => exact ⟨_, _, .id, Conv.refl hJ _, Conv.refl hJ _⟩
  | .top => exact ⟨_, _, .top, Conv.refl hJ _, Conv.refl hJ _⟩
  | .bot => exact ⟨_, _, .bot, Conv.refl hJ _, Conv.refl hJ _⟩
  | .seq h₁ h₂ => exact ⟨_, _, .seq h₁ h₂, Conv.refl hJ _, Conv.refl hJ _⟩
  | .case h₁ h₂ => exact ⟨_, _, .case h₁ h₂, Conv.refl hJ _, Conv.refl hJ _⟩
  | .p1 => exact ⟨_, _, .p1, Conv.refl hJ _, Conv.refl hJ _⟩
  | .unmu => exact ⟨_, _, .unmu, Conv.refl hJ _, Conv.refl hJ _⟩  -- **GDOT-80-R2**
  | .inl => exact ⟨_, _, .inl, Conv.refl hJ _, Conv.refl hJ _⟩
  | .p2 => exact ⟨_, _, .p2, Conv.refl hJ _, Conv.refl hJ _⟩
  | .inr => exact ⟨_, _, .inr, Conv.refl hJ _, Conv.refl hJ _⟩
  | .pair h₁ h₂ => exact ⟨_, _, .pair h₁ h₂, Conv.refl hJ _, Conv.refl hJ _⟩
  | .fld h₁ => exact ⟨_, _, .fld h₁, Conv.refl hJ _, Conv.refl hJ _⟩
  | .typ h₁ h₂ => exact ⟨_, _, .typ h₁ h₂, Conv.refl hJ _, Conv.refl hJ _⟩
  | .all h₁ h₂ => exact ⟨_, _, .all h₁ h₂, Conv.refl hJ _, Conv.refl hJ _⟩
  | .dn h₁ => exact ⟨_, _, .dn h₁, Conv.refl hJ _, Conv.refl hJ _⟩
  | .sself h₁ => exact ⟨_, _, .sself h₁, Conv.refl hJ _, Conv.refl hJ _⟩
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


/-- **GDOT-80-R2**: inversion of the elimination. -/
theorem inv_unmu {S T : Ty s} (h : CTy J Γ .unmu S T) :
    ∃ X, Conv J S (.mu X.weaken) ∧ Conv J X T := by
  obtain ⟨S', T', hh, hS, hT⟩ := CTy.peel hJ h
  cases hh with
  | unmu => exact ⟨_, hS, hT⟩  -- **GDOT-80-R2**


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


/-- **GDOT-80.** -/
theorem inv_inl {S T : Ty s} (h : CTy J Γ .inl S T) :
    ∃ T' U', Conv J S T' ∧ Conv J (.or T' U') T := by
  obtain ⟨S', T', hh, hS, hT⟩ := CTy.peel hJ h
  cases hh with
  | inl => exact ⟨_, _, hS, hT⟩


/-- **GDOT-80.** -/
theorem inv_inr {S T : Ty s} (h : CTy J Γ .inr S T) :
    ∃ T' U', Conv J S U' ∧ Conv J (.or T' U') T := by
  obtain ⟨S', T', hh, hS, hT⟩ := CTy.peel hJ h
  cases hh with
  | inr => exact ⟨_, _, hS, hT⟩


/-- **GDOT-80.** -/
theorem inv_case {c d : Co s} {S V : Ty s} (h : CTy J Γ (.case c d) S V) :
    ∃ T U, Conv J S (.or T U) ∧ CTy J Γ c T V ∧ CTy J Γ d U V := by
  obtain ⟨S', T', hh, hS, hT⟩ := CTy.peel hJ h
  cases hh with
  | case h₁ h₂ =>
      exact ⟨_, _, hS, .conv h₁ (Conv.refl hJ _) hT, .conv h₂ (Conv.refl hJ _) hT⟩


/-- **GDOT-80.** -/
theorem inv_sself {P : PEv s} {S T : Ty s} (h : CTy J Γ (.sself P) S T) :
    ∃ T', Conv J S (.sngl P.path) ∧ PTy J Γ P T' ∧ Conv J T' T := by
  obtain ⟨S', T', hh, hS, hT⟩ := CTy.peel hJ h
  cases hh with
  | sself hP => exact ⟨_, hS, hP, hT⟩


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
    ∃ (T₁ T₂ : Ty (s,x)), Conv J S (.mu T₁) ∧ Conv J (.mu T₂) N ∧ CoPDotAnnW.NoSelf c ∧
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


end CoPDotEvalW

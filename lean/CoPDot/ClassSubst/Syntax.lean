import DeclSub.Param

/-!
# The syntactic side conditions under substitution, and derivations at equal indices (GDOT-44, new)

The class predicates of GDOT-43 (`DeclSub.dclTy`, `dclSub`, `declOK`, `typOK`, `dclApp`) and of
GDOT-42 (`PreciseSel.precTy`, `isAndProj`, `noMuSel`, `replOK`) are unchanged.  This file proves
what the transport of the classes needs about their three syntactic side conditions, under the
operations that the accepted substitution and renaming perform, and about the equality casts
that the accepted definitions insert.

**The alias restriction** `noMuSel` (no recursive type and no selection on the record spine):

* `noMuSel_subst`: kept by every path substitution.  A substitution changes paths only, and the
  restriction reads type constructors only.  No condition on the substitution: an image may be
  a path with fields, and two variables may have the same image.
* `noMuSel_rename`: and by every renaming.

**The replacement restriction** `replOK`:

* `replOK_subst`: kept by the vendored `Repl.subst` at every path substitution.  The two cases
  of `Repl.subst` that insert an equality cast are the replacement in a singleton type and the
  replacement under a function binder; there the restriction is `True` and is read from the
  type that the replacement is at (`replOK_at_sngl`, `replOK_at_all`), with no inspection of the
  cast.  The cases at a selection and under a recursive type are excluded by the restriction
  itself.
* `replOK_rename`: kept by the accepted `SrcWeaken.repl_rename`, which is `Repl.subst` at a
  renaming under four rewritings of its indices.

**The projection of an intersection** `isAndProj`: `isAndProj_subst`.  The accepted `sb_gsub`
sends each projection to the same projection.

**Equal indices.**  The accepted definitions move derivations along equations between their
indices (`gretype`, `gtm_cast`, and rewritings inside tactic blocks).  A class predicate holds of
the moved derivation exactly when it holds of the original one: `dclTy_gretype`,
`declOK_gretype`, `precTy_gretype`, `dclApp_gretype`, their forms `…_gtm_cast`, and the forms
for a heterogeneous equality `dclTy_heq`, `declOK_heq`, `precTy_heq`, `dclApp_heq`, `dclSub_heq`,
`replOK_heq`; `heq_mp`, `heq_mpr`: a rewritten derivation is heterogeneously equal to the
original one.
-/

namespace ClassSubst

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl ReplDec)
open SealSource
open SrcWeaken (repl_rename)
open SrcSubst (ClSub)
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore
open PreciseSel
open DeclSub

/-! ## The alias restriction -/

mutual
/-- **The alias restriction is kept by every path substitution.** -/
theorem noMuSel_subst : {s t : Sig} → (T : Ty s) → (σ : PathSubst s t) → noMuSel T →
    noMuSel (T.subst σ)
  | _, _, .top, _, _ => trivial
  | _, _, .bot, _, _ => trivial
  | _, _, .rcd D, σ, h => noMuSelDec_subst D σ h
  | _, _, .and T U, σ, h => ⟨noMuSel_subst T σ h.1, noMuSel_subst U σ h.2⟩
  | _, _, .sel _ _, _, h => h.elim
  | _, _, .mu _, _, h => h.elim
  | _, _, .all _ _, _, _ => trivial
  | _, _, .sngl _, _, _ => trivial
theorem noMuSelDec_subst : {s t : Sig} → (D : Dec s) → (σ : PathSubst s t) → noMuSelDec D →
    noMuSelDec (D.subst σ)
  | _, _, .typ _ _ _, _, _ => trivial
  | _, _, .trm _ T, σ, h => noMuSel_subst T σ h
end

/-- **And by every renaming.** -/
theorem noMuSel_rename {s t : Sig} (T : Ty s) (ρ : Rename s t) (h : noMuSel T) :
    noMuSel (T.rename ρ) := by
  rw [← PDot.Source.Ty.subst_ofRename]
  exact noMuSel_subst T _ h

/-! ## The replacement restriction -/

/-- A replacement in a singleton type satisfies the restriction. -/
theorem replOK_at_sngl {s : Sig} {p q : Path s} {T T' : Ty s} (r : Repl p q T T') {a : Path s}
    (e : T = .sngl a) : replOK r := by
  cases r with
  | rsngl => trivial
  | _ => cases e

/-- A replacement in a function type satisfies the restriction. -/
theorem replOK_at_all {s : Sig} {p q : Path s} {T T' : Ty s} (r : Repl p q T T') {S : Ty s}
    {U : Ty (s,x)} (e : T = .all S U) : replOK r := by
  cases r with
  | rall1 _ => trivial
  | rall2 _ => trivial
  | _ => cases e

mutual
/-- **The replacement restriction is kept by the vendored substitution of a replacement.** -/
theorem replOK_subst : {s t : Sig} → {p q : Path s} → {T T' : Ty s} → (r : Repl p q T T') →
    (σ : PathSubst s t) → replOK r → replOK (r.subst σ)
  | _, _, _, _, _, _, .rrcd rd, σ, h => replDecOK_subst rd σ h
  | _, _, _, _, _, _, .rand1 r, σ, h => replOK_subst r σ h
  | _, _, _, _, _, _, .rand2 r, σ, h => replOK_subst r σ h
  | _, _, _, _, _, _, .rpath, _, h => h.elim
  | _, _, _, _, _, _, .rbnd _, _, h => h.elim
  | _, _, _, _, _, _, .rall1 r, σ, _ => replOK_at_all ((Repl.rall1 r).subst σ) rfl
  | _, _, _, _, _, _, .rall2 r, σ, _ => replOK_at_all ((Repl.rall2 r).subst σ) rfl
  | _, _, _, _, _, _, .rsngl, σ, _ => replOK_at_sngl (Repl.rsngl.subst σ) rfl
theorem replDecOK_subst : {s t : Sig} → {p q : Path s} → {D D' : Dec s} →
    (rd : ReplDec p q D D') → (σ : PathSubst s t) → replDecOK rd → replDecOK (rd.subst σ)
  | _, _, _, _, _, _, .rdtyp1 _, _, _ => trivial
  | _, _, _, _, _, _, .rdtyp2 _, _, _ => trivial
  | _, _, _, _, _, _, .rdtrm r, σ, h => replOK_subst r σ h
end

/-! ## Rewritten derivations -/

/-- A term moved forward along an equation of types is heterogeneously equal to itself. -/
theorem heq_mp {α β : Sort u} (h : α = β) (a : α) : HEq (Eq.mp h a) a := by
  subst h
  exact HEq.rfl

/-- A term moved backward along an equation of types is heterogeneously equal to itself. -/
theorem heq_mpr {α β : Sort u} (h : α = β) (b : β) : HEq (Eq.mpr h b) b := by
  subst h
  exact HEq.rfl

/-- The replacement restriction at heterogeneously equal replacements. -/
theorem replOK_heq {s : Sig} {p q p' q' : Path s} {T U T' U' : Ty s} {r : Repl p q T U}
    {r' : Repl p' q' T' U'} (hp : p = p') (hq : q = q') (hT : T = T') (hU : U = U')
    (h : HEq r r') : replOK r ↔ replOK r' := by
  subst hp
  subst hq
  subst hT
  subst hU
  cases h
  exact Iff.rfl

/-- **The replacement restriction is kept by the accepted renaming of a replacement.** -/
theorem replOK_rename {s t : Sig} {p q : Path s} {T T' : Ty s} (r : Repl p q T T')
    (ρ : Rename s t) (h : replOK r) : replOK (repl_rename r ρ) := by
  have e : HEq (repl_rename r ρ) (r.subst (PathSubst.ofRename ρ)) := by
    unfold repl_rename
    repeat (first | exact HEq.rfl | apply HEq.trans (heq_mp _ _))
  exact (replOK_heq (Path.subst_ofRename p ρ).symm (Path.subst_ofRename q ρ).symm
    (PDot.Source.Ty.subst_ofRename T ρ).symm (PDot.Source.Ty.subst_ofRename T' ρ).symm e).mpr
    (replOK_subst r _ h)

/-! ## The projection of an intersection -/

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- A projection of an intersection is at an intersection. -/
theorem isAndProj_and {S U : Ty s} (c : GSub G Δ S U) (h : isAndProj c) :
    ∃ T₁ T₂ : Ty s, S = .and T₁ T₂ := by
  cases c with
  | subtyp_and11 => exact ⟨_, _, rfl⟩
  | subtyp_and12 => exact ⟨_, _, rfl⟩
  | _ => exact h.elim

/-- A projection of an intersection is a comparison in the class. -/
theorem isAndProj_dcl {S U : Ty s} (c : GSub G Δ S U) (h : isAndProj c) : dclSub c := by
  cases c with
  | subtyp_and11 => trivial
  | subtyp_and12 => trivial
  | _ => exact h.elim

/-- **The accepted substitution sends a projection of an intersection to a projection.** -/
theorem isAndProj_subst {S U : Ty s} (c : GSub G Δ S U) (h : isAndProj c) {t : Sig}
    (σ : PathSubst s t) {G₂ : Ctx t} {Δ₂ : SCl t} (hG : GCtxSub σ G G₂ Δ₂)
    (hΔ : ClSub σ Δ Δ₂) : isAndProj (sb_gsub c σ hG hΔ) := by
  cases c with
  | subtyp_and11 => trivial
  | subtyp_and12 => trivial
  | _ => exact h.elim

end

/-! ## Derivations at equal indices -/

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

theorem dclTy_gretype {u : Tm s} {T U : Ty s} (e : T = U) (d : GTy G Δ u T) :
    dclTy (gretype e d) ↔ dclTy d := by
  subst e
  exact Iff.rfl

theorem declOK_gretype {u : Tm s} {T U : Ty s} (e : T = U) (d : GTy G Δ u T) :
    declOK (gretype e d) ↔ declOK d := by
  subst e
  exact Iff.rfl

theorem precTy_gretype {u : Tm s} {T U : Ty s} (e : T = U) (d : GTy G Δ u T) :
    precTy (gretype e d) ↔ precTy d := by
  subst e
  exact Iff.rfl

theorem dclApp_gretype {u : Tm s} {T U : Ty s} (e : T = U) (d : GTy G Δ u T) :
    dclApp (gretype e d) ↔ dclApp d := by
  subst e
  exact Iff.rfl

theorem dclTy_gtm_cast {u u' : Tm s} {T T' : Ty s} (e₁ : u = u') (e₂ : T = T')
    (d : GTy G Δ u T) : dclTy (gtm_cast e₁ e₂ d) ↔ dclTy d := by
  subst e₁
  subst e₂
  exact Iff.rfl

theorem declOK_gtm_cast {u u' : Tm s} {T T' : Ty s} (e₁ : u = u') (e₂ : T = T')
    (d : GTy G Δ u T) : declOK (gtm_cast e₁ e₂ d) ↔ declOK d := by
  subst e₁
  subst e₂
  exact Iff.rfl

theorem precTy_gtm_cast {u u' : Tm s} {T T' : Ty s} (e₁ : u = u') (e₂ : T = T')
    (d : GTy G Δ u T) : precTy (gtm_cast e₁ e₂ d) ↔ precTy d := by
  subst e₁
  subst e₂
  exact Iff.rfl

theorem dclApp_gtm_cast {u u' : Tm s} {T T' : Ty s} (e₁ : u = u') (e₂ : T = T')
    (d : GTy G Δ u T) : dclApp (gtm_cast e₁ e₂ d) ↔ dclApp d := by
  subst e₁
  subst e₂
  exact Iff.rfl

theorem dclSub_gsubCast {S S' U U' : Ty s} (e₁ : S = S') (e₂ : U = U') (c : GSub G Δ S U) :
    dclSub (gsubCast e₁ e₂ c) ↔ dclSub c := by
  subst e₁
  subst e₂
  exact Iff.rfl

end

/-! ## Heterogeneously equal derivations -/

section
variable {s : Sig} {G G' : Ctx s} {Δ Δ' : SCl s}

theorem dclTy_heq {u u' : Tm s} {T T' : Ty s} {d : GTy G Δ u T} {d' : GTy G' Δ' u' T'}
    (hG : G = G') (hΔ : Δ = Δ') (hu : u = u') (hT : T = T') (h : HEq d d') :
    dclTy d ↔ dclTy d' := by
  subst hG
  subst hΔ
  subst hu
  subst hT
  cases h
  exact Iff.rfl

theorem declOK_heq {u u' : Tm s} {T T' : Ty s} {d : GTy G Δ u T} {d' : GTy G' Δ' u' T'}
    (hG : G = G') (hΔ : Δ = Δ') (hu : u = u') (hT : T = T') (h : HEq d d') :
    declOK d ↔ declOK d' := by
  subst hG
  subst hΔ
  subst hu
  subst hT
  cases h
  exact Iff.rfl

theorem precTy_heq {u u' : Tm s} {T T' : Ty s} {d : GTy G Δ u T} {d' : GTy G' Δ' u' T'}
    (hG : G = G') (hΔ : Δ = Δ') (hu : u = u') (hT : T = T') (h : HEq d d') :
    precTy d ↔ precTy d' := by
  subst hG
  subst hΔ
  subst hu
  subst hT
  cases h
  exact Iff.rfl

theorem dclApp_heq {u u' : Tm s} {T T' : Ty s} {d : GTy G Δ u T} {d' : GTy G' Δ' u' T'}
    (hG : G = G') (hΔ : Δ = Δ') (hu : u = u') (hT : T = T') (h : HEq d d') :
    dclApp d ↔ dclApp d' := by
  subst hG
  subst hΔ
  subst hu
  subst hT
  cases h
  exact Iff.rfl

theorem dclSub_heq {S S' U U' : Ty s} {c : GSub G Δ S U} {c' : GSub G' Δ' S' U'}
    (hG : G = G') (hΔ : Δ = Δ') (hS : S = S') (hU : U = U') (h : HEq c c') :
    dclSub c ↔ dclSub c' := by
  subst hG
  subst hΔ
  subst hS
  subst hU
  cases h
  exact Iff.rfl

end

end ClassSubst

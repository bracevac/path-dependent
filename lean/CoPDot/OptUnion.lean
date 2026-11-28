import OptPrimary

/-!
# Query for GDOT-79: the union steps of the artifact, in the transcribed gDOT∨ rules (exploratory)

Not a module of a project.  Written by hand.  Derivations of the candidate raw judgment `GSubU`
(`OptGdot.lean`: the accepted transcription with `iStp_Or1`, `iStp_Or2`, `iOr_Stp`), in every
context and at every index:

* `none_in_union`, `some_in_union`: the two disjuncts below the union (`iStp_Or1`, `iStp_Or2`):
  the steps by which `none` and `mkSome`'s results enter `self.Option` in the artifact's
  `optionModInvTyp` (`scala_lib.v:425-434`).
* `trueT_sub`, `falseT_sub`: `hIFTTrueT <: hIFT`, `hIFTFalseT <: hIFT`.  Each ends with
  **`iSngl_Stp_Self`**: the singleton result `t.type` is below `x.A` because `t : x.A`.
* `none_sub_option`, `some_sub_option`: each disjunct below the exported `hoptionT`.
* **`union_sub_option`**: `hoptionTSing <: hoptionT`, by **`iOr_Stp`**.  It is the step that
  `optionModTypSub` (`scala_lib.v:448-450`) needs for the upper bound of `Option` when the module
  is given its exported interface.

So the union elimination of the export is derivable with the three union rules and the
singleton rule `iSngl_Stp_Self`, and the four distribution rules are not used.  A derivation in
the transcription, not a replay of the artifact's tactics.  The marked classes of the accepted
fragment have neither union nor singleton rules (`option-design.md`).
-/

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

namespace OptQ

open Fig2Q.Module (LOption LA)

/-- Laters commute with renaming. -/
theorem laterN_rename {s₁ s₂ : Sig} : ∀ (n : Nat) (T : GTyU s₁) (ρ : Rename s₁ s₂),
    (GTyU.laterN n T).rename ρ = GTyU.laterN n (T.rename ρ)
  | 0, _, _ => rfl
  | n + 1, T, ρ => by simp only [GTyU.laterN, GTyU.rename, laterN_rename n T ρ]

/-- From `▷ⁿ T` at index `j` to `T` at index `j + n`, by `iP_Later`. -/
def laterN_path {s : Sig} {Γ : GCtxU s} {p : Path s} :
    (n : Nat) → {T : GTyU s} → {j : Nat} → GPathU Γ p (GTyU.laterN n T) j → GPathU Γ p T (j + n)
  | 0, _, _, d => d
  | n + 1, T, j, d =>
      have h : GPathU Γ p T (j + 1 + n) := laterN_path n (GPathU.iP_Later d)
      (show j + 1 + n = j + (n + 1) by omega) ▸ h

/-- From `▷ⁿ T` at index `0` to `T` at index `n`. -/
def laterN_path0 {s : Sig} {Γ : GCtxU s} {p : Path s} (n : Nat) {T : GTyU s}
    (d : GPathU Γ p (GTyU.laterN n T) 0) : GPathU Γ p T n :=
  (Nat.zero_add n) ▸ laterN_path n d

/-- One index up: `T` at `j` gives `T` at `j + 1`. -/
def up_path {s : Sig} {Γ : GCtxU s} {p : Path s} {T : GTyU s} {j : Nat}
    (d : GPathU Γ p T j) : GPathU Γ p T (j + 1) :=
  .iP_Later (.iP_ISub .iStp_Add_Later d)

/-- The parameters of the Booleans, in the context that the three function congruences make:
`t` (the second) and `f` (the third) are declared at `▷ⁿ x.A`. -/
abbrev ctx3 {s : Sig} (Γ : GCtxU s) (i : Nat) : GCtxU (((s,x),x),x) :=
  ((Γ.cons (GTyU.laterN (i + 1) (tparam LA))).cons (GTyU.laterN (i + 1 + 1) (.sel v0 LA))).cons
    (GTyU.laterN (i + 1 + 1 + 1) ((GTyU.sel v0 LA).rename Rename.succ))

def var_t {s : Sig} (Γ : GCtxU s) (i : Nat) :
    GPathU (ctx3 Γ i) v1 (GTyU.laterN (i + 1 + 1) (.sel v2 LA)) 0 :=
  .iP_Var (by simp only [ctx3, GCtxU.lookup, GTyU.weaken, laterN_rename]; rfl)

def var_f {s : Sig} (Γ : GCtxU s) (i : Nat) :
    GPathU (ctx3 Γ i) v0 (GTyU.laterN (i + 1 + 1 + 1) (.sel v2 LA)) 0 :=
  .iP_Var (by simp only [ctx3, GCtxU.lookup, GTyU.weaken, laterN_rename]; rfl)

/-! ## The two disjuncts enter the union -/

def none_in_union {s : Sig} (Γ : GCtxU s) (i : Nat) :
    GSubU Γ i (hnoneSingT : GTyU s) hoptionTSing := .iStp_Or1
def some_in_union {s : Sig} (Γ : GCtxU s) (i : Nat) :
    GSubU Γ i (hsomeSingT .bot .top : GTyU s) hoptionTSing := .iStp_Or2

/-! ## The Booleans with singleton results are below `hIFT` -/

/-- `hIFTTrueT <: hIFT`: three function congruences, then `iSngl_Stp_Self` at `t : x.A`. -/
def trueT_sub {s : Sig} (Γ : GCtxU s) (i : Nat) : GSubU Γ i (hIFTTrueT : GTyU s) hIFT :=
  .iAll_Stp_All .iStp_Refl
    (.iLater_Idx_Stp (.iAll_Stp_All .iStp_Refl
      (.iLater_Idx_Stp (.iAll_Stp_All .iStp_Refl
        (.iLater_Idx_Stp (.iSngl_Stp_Self
          (up_path (laterN_path0 (i + 1 + 1) (var_t Γ i)))))))))

/-- `hIFTFalseT <: hIFT`: the same, at `f : x.A`. -/
def falseT_sub {s : Sig} (Γ : GCtxU s) (i : Nat) : GSubU Γ i (hIFTFalseT : GTyU s) hIFT :=
  .iAll_Stp_All .iStp_Refl
    (.iLater_Idx_Stp (.iAll_Stp_All .iStp_Refl
      (.iLater_Idx_Stp (.iAll_Stp_All .iStp_Refl
        (.iLater_Idx_Stp (.iSngl_Stp_Self
          (laterN_path0 (i + 1 + 1 + 1) (var_f Γ i))))))))

/-! ## Each disjunct is below the exported `hoptionT`, and so is the union -/

def none_sub_option {s : Sig} (Γ : GCtxU s) (i : Nat) :
    GSubU Γ i (hnoneSingT : GTyU s) hoptionT :=
  .iMu_Stp_Mu
    (.iStp_And
      (.iStp_Trans .iAnd1_Stp (.iTyp_Stp_Typ .iStp_Refl (.iLater_Idx_Stp .iBot_Stp)))
    (.iStp_And
      (.iStp_Trans (.iStp_Trans .iAnd2_Stp .iAnd1_Stp) (.iFld_Stp_Fld (trueT_sub _ _)))
    (.iStp_And
      (.iStp_Trans (.iStp_Trans .iAnd2_Stp (.iStp_Trans .iAnd2_Stp .iAnd1_Stp)) .iStp_Refl)
      .iStp_Top)))

def some_sub_option {s : Sig} (Γ : GCtxU s) (i : Nat) :
    GSubU Γ i (hsomeSingT .bot .top : GTyU s) hoptionT :=
  .iMu_Stp_Mu
    (.iStp_And
      .iAnd1_Stp
    (.iStp_And
      (.iStp_Trans (.iStp_Trans .iAnd2_Stp .iAnd1_Stp) (.iFld_Stp_Fld (falseT_sub _ _)))
    (.iStp_And
      (.iStp_Trans (.iStp_Trans .iAnd2_Stp (.iStp_Trans .iAnd2_Stp .iAnd1_Stp)) .iStp_Refl)
      .iStp_Top)))

/-- **The union elimination of the export**: `hoptionTSing <: hoptionT`, in every context and at
every index. -/
def union_sub_option {s : Sig} (Γ : GCtxU s) (i : Nat) :
    GSubU Γ i (hoptionTSing : GTyU s) hoptionT :=
  .iOr_Stp (none_sub_option Γ i) (some_sub_option Γ i)

end OptQ

#print axioms OptQ.none_in_union
#print axioms OptQ.some_in_union
#print axioms OptQ.trueT_sub
#print axioms OptQ.falseT_sub
#print axioms OptQ.none_sub_option
#print axioms OptQ.some_sub_option
#print axioms OptQ.union_sub_option

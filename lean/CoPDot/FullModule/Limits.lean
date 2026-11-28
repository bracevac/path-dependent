import FullModule.Contracts

/-!
# Two limits (GDOT-76)

**Generated.**  From `namespace Fig2C` to the end, this file is the text of the reviewed query
file `notes-gdot/figure2-query/Fig2Limits.lean` (sha256
863d4316cbe665cfd4db21f44880fa42bb2a25900476804d09114c0edbd6c4af), unchanged.

1. **The empty object.**  The paper's Figure 2 and the artifact's `fromPDotPaperTypesV` return
   the empty object from `newTypeTop`.  `emT e` says that the gDOT term `e` contains an object
   with no member.  `f1o_noEmpty`: **no derivation of `F1o` has such a source**, in any context,
   at any type.  `paper_source_outside`: the source `gProgPaper`, which is the source of the
   full adaptation with `newTypeTop = λ_. ν{}`, is the source of no derivation.  These two are
   statements about **sources** of the frozen family.  `empty_literal_untyped_o`: the pinned
   literal with no definition, **as a whole term**, has no typing in the extended target.
   None of the three says that a target program which contains an empty literal is no image,
   and none says that no rule could type the empty object.
2. **The artifact's `TypeTop = ⊤`.**  `typesAbsArtMu`: the upcast of the precise body with
   `TypeTop = ⊤` to the interface with `TypeTop <: t.Type` is in class O⁺, under the readable
   self of the frozen `OSpa.muMu`.  It is a **subtyping** result.  No program with that
   definition is fixed, and no image is claimed for one.
-/

namespace Fig2C

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovAnd
open CovOpen
open Fig2Q.Module
open Fig2Q.Figure2

/-! ## 1. The empty object -/

mutual
/-- The term contains an object with no member. -/
def emT {s : Sig} : GTm s → Bool
  | .tv v => emV v
  | .app e₁ e₂ => emT e₁ || emT e₂
  | .proj e _ => emT e
  | .skip e => emT e
def emV {s : Sig} : GVl s → Bool
  | .var _ => false
  | .abs e => emT e
  | .obj ds => emO ds
def emD {s : Sig} : GDm s → Bool
  | .tysyn _ => false
  | .fn e => emT e
  | .ob ds => emO ds
  | .pt _ => false
/-- The list of an object: empty, or with a member that contains an empty object. -/
def emO {s : Sig} : GDms s → Bool
  | .nil => true
  | .cons _ d ds => emD d || emDs ds
/-- A tail of members contains an empty object. -/
def emDs {s : Sig} : GDms s → Bool
  | .nil => false
  | .cons _ d ds => emD d || emDs ds
end

theorem emO_cons {s : Sig} (l : Label) (d : GDm s) (ds : GDms s) :
    emO (.cons l d ds) = emDs (.cons l d ds) := by
  simp only [emO, emDs]

theorem path_noEmpty {s : Sig} : ∀ p : Path s, emT (path2tm p) = false
  | .var _ => rfl
  | .sel p _ => by
      show emT (.proj (path2tm p) _) = false
      simp only [emT, path_noEmpty p]

/-- An inner term contains no empty object. -/
theorem if_noEmpty {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {Ω : Op s} {e : GTm s}
    {T : GTy s} : IF Γ u Θ Ω e T → emT e = false
  | .path (p := p) _ => path_noEmpty p
  | .appP (p₂ := p₂) d₁ _ => by simp only [emT, if_noEmpty d₁, path_noEmpty p₂, Bool.or_false]
  | .app d₁ d₂ => by simp only [emT, if_noEmpty d₁, if_noEmpty d₂, Bool.or_false]
  | .proj d => by simp only [emT, if_noEmpty d]
  | .lam _ d => by simp only [emT, emV, if_noEmpty d]
  | .sub _ d => if_noEmpty d
  | .skip d => by simp only [emT, if_noEmpty d]
  | .lett _ db d₂ => by simp only [emT, emV, if_noEmpty db, if_noEmpty d₂, Bool.or_false]

/-- The members of an opened object contain no empty object. -/
theorem imems_noEmpty {t : Sig} {Γ : GCtx t} {ud ub : Av t} {Θ : GCl t} {Ω : Op t}
    {ds : GDms t} {T : GTy t} : IMems Γ ud ub Θ Ω ds T → emDs ds = false
  | .nil => rfl
  | .plain _ _ m _ => by simp only [emDs, emD, imems_noEmpty m, Bool.or_false]
  | .fn _ db _ m _ => by simp only [emDs, emD, if_noEmpty db, imems_noEmpty m, Bool.or_false]
  | .pathm _ _ m _ => by simp only [emDs, emD, imems_noEmpty m, Bool.or_false]
  | .opened m' _ m _ => by
      have h' := imems_noEmpty m'
      simp only [emDs] at h'
      simp only [emDs, emD, emO, h', imems_noEmpty m, Bool.or_false]

mutual
/-- **No derivation of `F1o` has a source that contains an empty object**, in any context, at
any unreadable set and anchors, at any type. -/
theorem f1o_noEmpty {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    F1o Γ u Θ e T → emT e = false
  | .path (p := p) _ => path_noEmpty p
  | .appP (p₂ := p₂) d₁ _ => by simp only [emT, f1o_noEmpty d₁, path_noEmpty p₂, Bool.or_false]
  | .app d₁ d₂ => by simp only [emT, f1o_noEmpty d₁, f1o_noEmpty d₂, Bool.or_false]
  | .proj d => by simp only [emT, f1o_noEmpty d]
  | .lam _ d => by simp only [emT, emV, f1o_noEmpty d]
  | .sub _ d => f1o_noEmpty d
  | .skip d => by simp only [emT, f1o_noEmpty d]
  | .obj m _ => by simp only [emT, emV, emO_cons, memso_noEmpty m]
  | .lett _ db d₂ => by simp only [emT, emV, f1o_noEmpty db, f1o_noEmpty d₂, Bool.or_false]
  | .letobj m _ db => by
      simp only [emT, emV, emO_cons, f1o_noEmpty db, memso_noEmpty m, Bool.or_false]
theorem memso_noEmpty {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    Memso n Γ ud ub ΘO ΘJ ds T I ks → emDs ds = false
  | .nil => rfl
  | .sealed _ _ m _ => by simp only [emDs, emD, memso_noEmpty m, Bool.or_false]
  | .plain _ _ m _ => by simp only [emDs, emD, memso_noEmpty m, Bool.or_false]
  | .fn _ db _ m _ => by simp only [emDs, emD, f1o_noEmpty db, memso_noEmpty m, Bool.or_false]
  | .stored m' _ m _ => by
      have h' := memso_noEmpty m'
      simp only [emDs] at h'
      simp only [emDs, emD, emO, h', memso_noEmpty m, Bool.or_false]
  | .pathm _ _ m _ => by simp only [emDs, emD, memso_noEmpty m, Bool.or_false]
  | .opened m' _ m _ => by
      have h' := imems_noEmpty m'
      simp only [emDs] at h'
      simp only [emDs, emD, emO, h', memso_noEmpty m, Bool.or_false]
end

/-- The definitions of `types` as the paper and the artifact have `newTypeTop`: it returns the
empty object.  The other four members are those of `gdT`. -/
abbrev gdTPaper : GDms (Sp,x) :=
  .cons LType (.tysyn .top)
  (.cons LTypeTop (.tysyn (.sel (.var .here) LType))
  (.cons lnewTypeTop (.fn (.tv (.obj .nil)))
  (.cons LTypeRef (.tysyn (gDR (.var .here) (wk qy)))
  (.cons lnewTypeRef
    (.fn (letE (.tv (.obj (.cons lsymb (.pt (.var (.there .here))) .nil))) (.tv (.var .here))))
    .nil))))

/-- The source of the full adaptation with that one change. -/
abbrev gProgPaper : GTm [] :=
  letE (.tv (.obj (.cons LOption (.tysyn .top) .nil)))
    (letE (.tv (.obj (.cons ltypes (.ob gdTPaper) (.cons lsymbols (.ob gdS0) .nil))))
      (.tv (.var .here)))

theorem gProgPaper_empty : emT gProgPaper = true := rfl

/-- The sources of the two benchmarks contain no empty object. -/
theorem gProgF_noEmpty : emT gProgF = false := rfl
theorem gProg_noEmpty : emT gProg = false := rfl

/-- **The source with the paper's `newTypeTop = λ_. ν{}` is the source of no derivation of
`F1o`**: at no type, in the empty context, at no unreadable set and anchors. -/
theorem paper_source_outside {u : Av []} {Θ : GCl []} {T : GTy []}
    (D : F1o GCtx.nil u Θ gProgPaper T) : False := by
  have h := f1o_noEmpty D
  rw [gProgPaper_empty] at h
  exact Bool.noConfusion h

/-- **The empty literal has no typing in the extended target**, at any annotation and any
type, in any context and claim environment.  The accepted `RuleAudit.empty_literal_untyped` is
this statement for the accepted target `STy`; the added rule `ty_def_open` is a rule for
definitions and adds no case. -/
theorem empty_literal_untyped_o {s : Sig} {G : Ctx s} {Δ : SCl s} {T : Ty (s,x)} {V : Ty s}
    (d : STyo G Δ (.val (.new T .nil)) V) : False := by
  match d with
  | .ty_new_intro d₁ => exact nomatch d₁
  | .ty_new_pub _ d₁ _ _ => exact nomatch d₁
  | .ty_sub d₁ _ => exact empty_literal_untyped_o d₁

/-! ## 2. The artifact's `TypeTop = ⊤` -/

/-- The precise body of `types` with the artifact's definition `TypeTop = ⊤`. -/
abbrev gTtArt {s : Sig} (t qy : Path s) : GTy s :=
  .and (.rcd (.typ LType (.later .top) (.later .top)))
  (.and (.rcd (.typ LTypeTop (.later .top) (.later .top)))
  (.and (.rcd (.trm lnewTypeTop (.all .top (.sel (wk t) LTypeTop))))
  (.and (.rcd (.typ LTypeRef (.later (gDR t qy)) (.later (gDR t qy))))
  (.and (.rcd (.trm lnewTypeRef (.all (.sel qy LSymbol) (.sel (wk t) LTypeRef)))) .top))))

/-- **The artifact's upcast**: under the self `t` at the precise body with `TypeTop = ⊤`,
readable, the precise body is below the interface whose bound is `TypeTop <: t.Type`.  The
step `▷⊤ <: ▷ t.Type` reads the bounds of `t.Type` at the self, one index later. -/
def typesAbsArt {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (qy : Path (s,x)) :
    OSa (Γ.consSelf (gTtArt (.var .here) qy)) u.lift Θ.lift 0
      (gTtArt (.var .here) qy) (gIt (.var .here) qy) :=
  .and (.and (.and (.and
    (.trans .and1 (.typ (.laterIdx .bot) .refl))
    (.trans (.trans .and2 .and1)
      (.typ (.laterIdx .bot)
        (.laterIdx (.trans .addLater
          (.stpSel (l := LType) (L := .later .top) (U := .later .top)
            (.later (.isub (.ofO (.trans .and1 .addLater)) (.var rfl rfl)))))))))
    (.trans .and2 (.trans .and2 .and1)))
    (.trans (.trans .and2 (.trans .and2 (.trans .and2 .and1))) (.typ (.laterIdx .bot) .refl)))
    (.trans .and2 (.trans .and2 (.trans .and2 (.trans .and2 .and1))))

/-- The same step, as the premise of the frozen rule for two recursive types in class O⁺. -/
def typesAbsArtMu {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (qy : Path (s,x)) :
    OSpa Γ u Θ 0 (.mu (gTtArt (.var .here) qy)) (.mu (gIt (.var .here) qy)) :=
  .muMu (typesAbsArt Γ u Θ qy)

end Fig2C

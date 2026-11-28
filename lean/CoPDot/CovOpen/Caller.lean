import CovOpen.Module

/-!
# The opened-body caller in the new fragment (GDOT-73, new)

**A closed witness of `CallerWitness`**: a top-level derivation of the new fragment whose image
is **exactly** the accepted program `ReachSubst.P`,

```text
P = let o = ν(o : {B : o.B..o.B}) {B = o.B} in
    let h = λ(x : {B : ⊤..⊤}). ν(z) { g = ν(w) { C = w.C; f = λ(u : z.g.C). u; a = λ(u : ⊤). u } } in
    h o
```

The program, its parts and its labels are the accepted ones (`ReachSubst/Closed.lean`,
`SubstBoundary/Instance.lean`); nothing of them is changed.  The gDOT source is

```text
(λ o. (λ h. h o) (λ x. ν(z) { g = ν(w) { C = w.C; f = λ u. u; a = λ u. u } })) (ν(o) { B = o.B })
```

at `⊤`.

* `o` is a `let`-bound root object whose member `B` is sealed at `▷⊤..▷⊤`, as in the accepted
  derivation of the cyclic initializer (`Coverage/Instances.lean`, `cycMems`).
* The stored object `g` is typed by the added rule **`opened`**: its self `w` is declared at
  the delayed body and at the singleton of `z.g`.  `C` is a type member at `▷(w.C)..▷(w.C)`.
  The body of `f` is its parameter, with **`z.g.C <: w.C` by `oreplR`**.  The body of `a` is its
  parameter, with `⊤ <: x.B` by the declared lower bound of the parameter `x`.
* The argument `o` has `{B : ⊤..⊤}` from its declared type `{B >: ▷⊤ <: ▷⊤}`, by subtyping of
  the bounds.  No anchor is read outside the bounds check of `B`.

`D_caller` is the derivation, `D_caller_forget` the derivation of the extended transcription
that it stands for, `D_caller_img : D_caller.img = ReachSubst.P` the equation, by computation,
and `callerWitness` the witness.

**What this is and is not.**  It is membership of the exact accepted program in the image of
the new fragment, and with `D_caller_forget` it is gDOT typability of this source in the
extended transcription.  The accepted exclusions `Bench.Caller.caller_not_image` (for `F1`)
and `CovAndProof.callerBoundary` (for F1∧) are statements about those fragments and stay
true.  No typing, correspondence or safety of `P` is obtained here through the new general
contracts, which are not proved; `P` has its accepted typing `ReachSubst.P_typed`.
-/

namespace CovOpen.Caller

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovAnd
open Coverage.Instances (ctxStrip_refl)
open SelfAlloc (lg lB)
open SrcWeaken (la)
open TermSubst (lC)

/-! ## The initializer `o` -/

/-- `o.B`, under the self `o`. -/
abbrev oB {t : Sig} : GTy (t,x) := .sel (.var .here) lB

/-- The declared body of `o`: `{B >: ▷⊤ <: ▷⊤} ∧ ⊤`. -/
abbrev To {t : Sig} : GTy (t,x) := .and (.rcd (.typ lB (.later .top) (.later .top))) .top

/-- `{B = o.B}`. -/
abbrev dso {t : Sig} : GDms (t,x) := .cons lB (.tysyn oB) .nil

/-- The sealed member of `o`: `B`, with definition `o.B` and bounds `▷⊤..▷⊤`. -/
abbrev Io {t : Sig} : List (GDecl (t,x)) := [⟨lB, oB, .later .top, .later .top⟩]

/-- The anchor of the sealed member at the self of `o`. -/
theorem o_anchor {t : Sig} (X : GCl t) :
    (X.cons (GTree.anch (.node Io .nil))) (.var .here) lB = some (.later .top, .later .top) :=
  rfl

/-- The leaf of the bounds check: the delayed self at `{B : ▷⊤..▷⊤}`, at index 1. -/
def o_leaf {t : Sig} (Γ : GCtx t) :
    GPath (Γ.consSelf (.later To)) (.var .here) (.rcd (.typ lB (.later .top) (.later .top))) 1 :=
  .iP_ISub .iAnd1_Stp (.iP_Later (.iP_Var rfl))

/-- **The definitions of `o`**, with `B` sealed. -/
def oMems {t : Sig} (n : Nat) (Γ : GCtx t) (ud ub : Av (t,x)) (ΘO : GCl (t,x)) (X : GCl t) :
    Memso n (Γ.consSelf (.later To)) ud ub ΘO (X.cons (GTree.anch (.node Io .nil))) dso To Io
      .nil :=
  .sealed (A := lB) (V := oB) (L := .later .top) (U := .later .top)
    (.laterIdx (.trans .addLater (.low (o_anchor X) (o_leaf Γ))))
    (.laterIdx .top) .nil rfl

/-! ## The stored object `g`, opened

The scope is `x`, then the self `z` of the enclosing object, then the self `w` of `g`. -/

/-- `{B : ⊤..⊤}`, the declared type of the parameter `x`. -/
abbrev TBg {s : Sig} : GTy s := .rcd (.typ lB .top .top)

/-- `w.C`, under `w`. -/
abbrev wC {s : Sig} : GTy (s,x) := .sel (.var .here) lC

/-- The declared body of `g`, under `x`, `z`, `w`:
`{C >: ▷(w.C) <: ▷(w.C)} ∧ {f : ∀(u : z.g.C) w.C} ∧ {a : ∀(u : ⊤) x.B} ∧ ⊤`. -/
abbrev Twc {t : Sig} : GTy (((t,x),x),x) :=
  .and (.rcd (.typ lC (.later wC) (.later wC)))
    (.and (.rcd (.trm RuleAudit.lf (.all (.sel ((Path.var (.there .here)).sel lg) lC)
        (.sel (.var (.there .here)) lC))))
      (.and (.rcd (.trm la (.all .top (.sel (.var (.there (.there (.there .here)))) lB))))
        .top))

/-- The declared body of the enclosing object, under `x`, `z`: `{g : μ(w. …)} ∧ ⊤`. -/
abbrev Tzc {t : Sig} : GTy ((t,x),x) := .and (.rcd (.trm lg (.mu Twc))) .top

/-- `{C = w.C; f = λ u. u; a = λ u. u}`. -/
abbrev dg {t : Sig} : GDms (((t,x),x),x) :=
  .cons lC (.tysyn wC)
    (.cons RuleAudit.lf (.fn (.tv (.var .here))) (.cons la (.fn (.tv (.var .here))) .nil))

/-- `{g = ν dg}`. -/
abbrev dzc {t : Sig} : GDms ((t,x),x) := .cons lg (.ob dg) .nil

/-- The literal `ν(z) {g = ν(w) …}`, under `x`. -/
abbrev erevE {t : Sig} : GTm (t,x) := .tv (.obj dzc)

section
variable {t : Sig} (Γ₀ : GCtx t)

/-- The context of the definitions of `g`. -/
abbrev Γg : GCtx (((t,x),x),x) :=
  ((Γ₀.cons TBg).consSelf (.later Tzc)).consSelf
    (.and (.later Twc) (.sngl ((Path.var (.there .here)).sel lg)))

/-- The same, stripped. -/
abbrev Γg' : GCtx (((t,x),x),x) :=
  ((Γ₀.cons TBg).consSelf Tzc).consSelf
    (.and Twc (.sngl ((Path.var (.there .here)).sel lg)))

theorem Γg_strip : CtxStrip (Γg Γ₀) (Γg' Γ₀) :=
  .consSelf (.consSelf (.cons (ctxStrip_refl Γ₀) .id) .later) (.and .later .id)

/-- The opening environment in a function body of `g`: `w` is opened at `z.g`. -/
abbrev Ωf : Op ((((t,x),x),x),x) := (Op.none.opened ((Path.var .here).sel lg)).lift

variable (u : Av ((((t,x),x),x),x)) (hx : u (.there (.there (.there .here))) = false)
  (hs : u .here = false) (Θ : GCl ((((t,x),x),x),x))

/-- **The body of `f`**: its parameter, at `w.C`, by the replacement of `z.g` by `w`. -/
def f_body :
    IF ((Γg' Γ₀).cons (.sel ((Path.var (.there .here)).sel lg) lC)) u Θ Ωf (.tv (.var .here))
      (.sel (.var (.there .here)) lC) :=
  .sub
    (.oreplR (w := .there .here) (q := (Path.var (.there (.there .here))).sel lg) rfl rfl
      (ReplStar.one (.sel .base)))
    (.path (p := .var .here) (.var rfl hs rfl))

/-- **The body of `a`**: its parameter, at `x.B`, by the lower bound of the parameter `x`. -/
def a_body :
    IF ((Γg' Γ₀).cons .top) u Θ Ωf (.tv (.var .here))
      (.sel (.var (.there (.there (.there .here)))) lB) :=
  .sub
    (.stpSel (p := .var (.there (.there (.there .here)))) (l := lB) (L := .top) (U := .top)
      (.var rfl hx rfl))
    (.path (p := .var .here) (.var rfl hs rfl))

end

/-- **The definitions of `g`**, in the inner family. -/
def gMems {t : Sig} (Γ₀ : GCtx t) (ud ub : Av (((t,x),x),x))
    (hx : ub (.there (.there .here)) = false) (Θ : GCl (((t,x),x),x)) :
    IMems (Γg Γ₀) ud ub Θ (Op.none.opened ((Path.var .here).sel lg)) dg Twc :=
  .plain (A := lC) (V := wC) (L := .later wC) (U := .later wC) .refl .refl
    (.fn (a := RuleAudit.lf) (Γ' := Γg' Γ₀) (T₁ := .sel ((Path.var (.there .here)).sel lg) lC)
      (T₂ := .sel (.var (.there .here)) lC)
      (Γg_strip Γ₀) (f_body Γ₀ ub.lift rfl Θ.lift) .refl
      (.fn (a := la) (Γ' := Γg' Γ₀) (T₁ := .top)
        (T₂ := .sel (.var (.there (.there (.there .here)))) lB)
        (Γg_strip Γ₀) (a_body Γ₀ ub.lift hx rfl Θ.lift) .refl .nil rfl)
      rfl)
    rfl

/-- **The literal under `x`**, at `μ(z. {g : μ(w. …)} ∧ ⊤)`: a root object whose member `g` is
opened. -/
def erev_obj {t : Sig} (Γ₀ : GCtx t) (u : Av (t,x)) (hx : u .here = false) (Θ : GCl (t,x)) :
    F1o (Γ₀.cons TBg) u Θ erevE (.mu Tzc) :=
  .obj (T := Tzc) (I := []) (ks := .nil)
    (.opened (b := lg) (T' := Twc) (T'' := .mu Twc) (gMems Γ₀ _ _ hx _) (.ofO .refl) .nil rfl)
    (.ofO .refl)

/-! ## The program -/

abbrev S1 : Sig := ([] : Sig),x
abbrev S2 : Sig := S1,x

/-- The type of `h`: `∀(x : {B : ⊤..⊤}) μ(z. {g : μ(w. …)} ∧ ⊤)`. -/
abbrev Thg : GTy S1 := .all TBg (.mu Tzc)

/-- The context of the body of the outer `let`: `o : μ(o. {B >: ▷⊤ <: ▷⊤} ∧ ⊤)`. -/
abbrev Γo : GCtx S1 := GCtx.nil.cons (.mu To)

/-- The context of the call: `o`, then `h`. -/
abbrev Γh : GCtx S2 := Γo.cons Thg

/-- **The gDOT term.** -/
abbrev callerE : GTm [] :=
  .app
    (.tv (.abs (.app
      (.tv (.abs (.app (.tv (.var .here)) (.tv (.var (.there .here))))))
      (.tv (.abs erevE)))))
    (.tv (.obj dso))

/-- `o : {B : ⊤..⊤}`, from its declared type, by subtyping of the two bounds. -/
def o_TB (u : Av S2) (ho : u (.there .here) = false) (Θ : GCl S2) :
    OPa Γh u Θ (.var (.there .here)) TBg 0 :=
  .isub (.ofO (.typ .addLater .top)) (.isub (.ofO .and1) (.muE (T := To) (.var ho rfl)))

/-- The call `h o`, at `⊤`. -/
def call (u : Av S2) (hh : u .here = false) (ho : u (.there .here) = false) (Θ : GCl S2) :
    F1o Γh u Θ (.app (.tv (.var .here)) (.tv (.var (.there .here)))) .top :=
  .sub .top
    (.appP (T₁ := TBg) (T₂ := .mu Tzc) (p₂ := .var (.there .here))
      (.path (p := .var .here) (.var hh rfl)) (o_TB u ho Θ))

/-- **The marked derivation of the caller**, at `⊤`. -/
def D_caller : F1otop .nil callerE .top :=
  .letobj (T := To) (I := Io) (ks := .nil) (T₂ := .top)
    (oMems _ .nil _ _ _ GCl.empty) .nil
    (.lett (T₁ := Thg) (T₂ := .top) (ctxStrip_refl Γo) (call _ rfl rfl _)
      (.lam (T₁ := TBg) (T₂ := .mu Tzc) (ctxStrip_refl Γo) (erev_obj Γo _ rfl _)))

/-- The derivation of the extended transcription that `D_caller` stands for: **the source is
typed by the transcribed gDOT rules**, with `iD_Val_New` and the singleton rules. -/
def D_caller_forget : GTypo .nil callerE .top := D_caller.forget

/-- **The image of `D_caller` is the accepted program `ReachSubst.P`**, exactly. -/
theorem D_caller_img : D_caller.img = ReachSubst.P := rfl

/-- **The caller witness.**  Closed: it has no hypothesis. -/
def callerWitness : CallerWitness := ⟨callerE, .top, D_caller, D_caller_img⟩

end CovOpen.Caller

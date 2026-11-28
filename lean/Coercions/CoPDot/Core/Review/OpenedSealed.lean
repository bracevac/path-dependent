import Coercions.CoPDot.Core.Review.Elab

/-!
# M1: an opened nested literal whose body has a sealed literal and reads the opened self

```text
ν(z : {b : μ(w. Tw)}) {
  b = ν(w : Tw) {
        A = w.A
        m = λ(v : ⊤). ν(y : {C : y.C..y.C} ∧ {k : ∀(u : y.C) y.C}) { C = y.C; k = λ(u : y.C). u }
      }
}
Tw = {A : w.A..w.A} ∧ {m : ∀(v : ⊤) {k : ∀(u : ⊤) w.A}}
```

The outer literal is sealed by `ty_new_pub` with a tree whose only declaration is at the stored
literal `b`: `A : ⊤..⊤ as w.A`.  Its claim is at the path `z.b.A`.

* `openedPremise` (checked): the definitions of `b`, **opened at `z.b`**, in `SDefsA`.  The method
  `m` returns a literal sealed by **`ty_new_pub`** (inner tree `C : ⊤..⊤ as y.C`), at the
  ordinary type `{k : ∀(u : ⊤) z.b.A}`.  Its certificate reads **both** the inner claim at `x.C`
  and the outer claim at **`z.b.A`**, the opened self path.
* `openedSealed` (checked): the whole program at `μ(z. {b : μ(w. Tw)})`, through `ty_def_open`.
* `openedSealed_safe`, `openedSealed_lift` (checked): `tSafetyA`, `tLiftA` at it.  Its admissible
  annotation stores the body of `b` as the fixed re-skeleton of `CoPDot/CoreReview/Fix.lean`.

**What is checked and what is not.**  The derivation is checked.  `OpenedRecW.FTy` has no
`ty_new_pub` constructor, and the fresh route (`ty_def_new_fresh`) types the body under a fresh
self that has no claim.  Neither fact proves that `OptW.STyw` has no derivation of this program:
that needs a model of ordinary mode and is not proved here.
-/

namespace CoPDot.CoreReview

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSourceW

namespace OpenedSealed

abbrev LA : Label := .typ 410
abbrev LC : Label := .typ 411
abbrev lb : Label := .trm 410
abbrev lm : Label := .trm 411
abbrev lk : Label := .trm 412

/-! ## The inner sealed literal (the cyclic method shape) -/

abbrev yC {s : Sig} : Ty (s,x) := .sel (.var .here) LC

/-- `{C : y.C..y.C} ∧ {k : ∀(u : y.C) y.C}`. -/
abbrev Ty1 {s : Sig} : Ty (s,x) :=
  .and (.rcd (.typ LC yC yC)) (.rcd (.trm lk (.all yC (.sel (.var (.there .here)) LC))))

/-- `{ C = y.C; k = λ(u : y.C). u }`. -/
abbrev dsy {s : Sig} : Defs (s,x) :=
  .cons (.cons .nil (.typ LC yC)) (.trm lk (.defv (.lam yC (.path (.var .here)))))

/-- `C : ⊤..⊤ as y.C`. -/
abbrev My {s : Sig} : STree s := .node [⟨LC, yC, .top, .top⟩] .nil

/-! ## The stored literal and the outer literal -/

abbrev wA : Ty (([],x),x) := .sel (.var .here) LA

/-- `{k : ∀(u : ⊤) w.A}`, under `v`. -/
abbrev Kw : Ty ((([],x),x),x) := .rcd (.trm lk (.all .top (.sel (.var (.there (.there .here))) LA)))

/-- `{A : w.A..w.A} ∧ {m : ∀(v : ⊤) {k : ∀(u : ⊤) w.A}}`. -/
abbrev Tw : Ty (([],x),x) := .and (.rcd (.typ LA wA wA)) (.rcd (.trm lm (.all .top Kw)))

abbrev dsw : Defs (([],x),x) :=
  .cons (.cons .nil (.typ LA wA)) (.trm lm (.defv (.lam .top (.val (.new Ty1 dsy)))))

abbrev Tz : Ty ([],x) := .rcd (.trm lb (.mu Tw))

abbrev dsz : Defs ([],x) := .cons .nil (.trm lb (.defv (.new Tw dsw)))

/-- The program: the outer literal. -/
abbrev prog : Tm [] := .val (.new Tz dsz)

/-- The tree of the outer literal: no declaration at the root, `A : ⊤..⊤ as w.A` at `b`. -/
abbrev Mz : STree [] := .node [] (.cons .nil lb (.node [⟨LA, wA, .top, .top⟩] .nil))

abbrev Gz : Ctx ([],x) := Ctx.nil.consSelf Tz

abbrev Δz : SCl ([],x) := SCl.empty.cons (claims Mz.flat)

/-- The opened self path `z.b`. -/
abbrev zb : Path ([],x) := (Path.var .here).sel lb

/-- `{k : ∀(u : ⊤) z.b.A}`, under `v`. -/
abbrev Kzb : Ty (([],x),x) := .rcd (.trm lk (.all .top (.sel ((Path.var (.there (.there .here))).sel lb) LA)))

/-! ## The derivation -/

/-- The inner definitions, with the inner claim. -/
def dsyTy : SDefsA ((Gz.cons .top).consSelf Ty1) (Δz.lift.cons (claims My.flat)) (.var .here)
    dsy Ty1 :=
  .ty_defs_cons (.ty_defs_one .ty_def_typ) (.ty_def_all (.ty_all_intro (.ty_var rfl))) rfl

/-- The inner tree: `⊤ <: y.C` by the claim's own lower bound, `y.C <: ⊤`. -/
def treeY : TreeTy 2 (Gz.cons .top) Δz.lift Ty1 dsy My :=
  .node
    (fun e he => by cases List.mem_singleton.mp he; rfl)
    (by decide)
    (fun e he => by cases List.mem_singleton.mp he; exact .inj rfl)
    (fun e he => by cases List.mem_singleton.mp he; exact .top)
    .nil

/-- **The certificate**: `x : {k : ∀(u : ⊤) z.b.A}`, from `x.k : ∀(u : x.C) x.C`, with
`⊤ <: x.C` by the inner claim and `x.C <: ⊤ <: z.b.A` by the outer claim at the opened path. -/
def cert : STyA ((Gz.cons .top).cons (.mu Ty1)) (Δz.lift.cons (claims My.flat))
    (.path (.var .here)) Kzb.weaken :=
  .ty_sub (.ty_sub (.ty_rec_elim (T := Ty1) (.ty_var rfl)) .subtyp_and12)
    (.subtyp_fld (.subtyp_all (.subtyp_sel2 (T := .top) (.ty_claim rfl))
      (.subtyp_trans .subtyp_top (.subtyp_sel2 (T := .top) (.ty_claim rfl)))))

/-- **The opened definitions of `b`** at `z.b`: the method returns the sealed literal. -/
def openedPremise : SDefsA Gz Δz zb (dsw.substPath zb) (Tw.substPath zb) :=
  .ty_defs_cons (.ty_defs_one .ty_def_typ)
    (.ty_def_all (.ty_all_intro (.ty_new_pub My dsyTy treeY cert))) rfl

/-- The tree of the stored literal: `⊤ <: w.A` by its own claim, `w.A <: ⊤`. -/
def treeB : TreeTy 0 Gz Δz Tw dsw (.node [⟨LA, wA, .top, .top⟩] .nil) :=
  .node
    (fun e he => by cases List.mem_singleton.mp he; rfl)
    (by decide)
    (fun e he => by cases List.mem_singleton.mp he; exact .inj rfl)
    (fun e he => by cases List.mem_singleton.mp he; exact .top)
    .nil

/-- The tree of the outer literal. -/
def treeZ : TreeTy 0 Ctx.nil SCl.empty Tz dsz Mz :=
  .node (fun e he => nomatch he) (by decide) (fun e he => nomatch he) (fun e he => nomatch he)
    (.cons .nil rfl treeB)

/-- **The program, through the opened rule** (checked). -/
def openedSealed : STyA .nil SCl.empty prog (.mu Tz) :=
  .ty_new_pub Mz (.ty_defs_one (.ty_def_open rfl openedPremise)) treeZ (.ty_var rfl)

/-- **Safety**, from `tSafetyA` (checked). -/
theorem openedSealed_safe {c : PDotU.Conf} (hc : PDotU.Reds ⟨[], .nil, prog⟩ c) :
    (PDotU.NormForm c.tm ∨ ∃ c', PDotU.Step c c') ∧
      (∀ p, c.tm = .path p → PDotU.PathSafe c.store p) :=
  tSafetyA openedSealed hc

/-- **Execution lifting**, from `tLiftA` (checked). -/
theorem openedSealed_lift :
    ∃ a : CoPDotAnnW.ATm [], SealStoreW.Adm (Eq : CoPDotProbeW.PRel []) .nil
      CoPDotEvalW.SealTab.empty a (.mu Tz) ∧ a.erase = prog ∧
      ∀ {c : PDotU.Conf}, PDotU.Reds ⟨[], .nil, prog⟩ c →
        ∃ (st : CoPDotMachW.Cfg c.s) (ρ : Rename [] c.s),
          CoPDotMachW.MSteps (CoPDotMachW.Cfg.init a) st ρ ∧
            CoPDotMachW.Ok st ((Ty.mu Tz).rename ρ) ∧ st.erase = c :=
  tLiftA openedSealed

end OpenedSealed

end CoPDot.CoreReview

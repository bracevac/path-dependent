import CovOpen.Instances

/-!
# The image of the module example, typed in the extended target (GDOT-73, new)

**One derivation, written by hand, not an instance of a general contract.**  The program
`Module.prog` is typed by `STyo` at the erasure of the source interface `Module.R`, in every
claim environment: `prog_typed`.  This is the conclusion that the unproved contract `C1o`
has at the module witness; here it is established for this one program, directly.

* The literal is typed by the public rule `ty_new_pub`, with the empty tree.
* The stored object `types` is typed by **the added rule `ty_def_open`**.  Its opened body is a
  derivation of the frozen fragment: the body of `get` is typed at `z.types.Type`, which is
  what `w.Type` is after the opening; the bound `z.symbols.Symbol <: {tpe : z.types.Type}`
  comes from the precise type of the self `z`.
* The stored object `symbols` is typed by the accepted rule `ty_def_new_fresh`.
* The interface is reached at the allocation variable, from its precise recursive type, by
  the path rules.

No safety statement follows here: the safety of `STyo` derivations is the unproved contract
`TSafety`.
-/

namespace CovOpen.Module

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open OpenedRec (FTy FSub FDef FDefs)

/-! ## The opened body of `types`, in the frozen fragment -/

/-- The target context of the definitions: the self `z` at the precise body. -/
abbrev Gz : Ctx (([] : Sig),x) := Ctx.nil.consSelf tTz

/-- `z.symbols.Symbol`, under `z`. -/
abbrev tSym1 : Ty (([] : Sig),x) := .sel ((Path.var .here).sel lSymbols) LSymbol

/-- `z.types.Type`, under `z` and the parameter. -/
abbrev tType2 : Ty ((([] : Sig),x),x) := .sel ((Path.var (.there .here)).sel lTypes) LType

/-- `{tpe : z.types.Type}`, under `z` and the parameter. -/
abbrev tV2 : Ty ((([] : Sig),x),x) := .rcd (.trm lTpe tType2)

/-- The precise body of `symbols`, for the path `z`: `tTv` is its case at the self. -/
abbrev tTvAt {s : Sig} (z : Path s) : Ty (s,x) :=
  .rcd (.typ LSymbol (.rcd (.trm lTpe (.sel (z.weaken.sel lTypes) LType)))
    (.rcd (.trm lTpe (.sel (z.weaken.sel lTypes) LType))))

section
variable (Δ : SCl ((([] : Sig),x),x))

/-- `z.symbols : {Symbol : V..V}`, from the precise type of `z`. -/
def zsym : FTy (Gz.cons tSym1) Δ (.path ((Path.var (.there .here)).sel lSymbols))
    (.rcd (.typ LSymbol tV2 tV2)) :=
  .ty_rec_elim (T := tTvAt (.var (.there .here)))
    (.ty_new_elim (.ty_sub (.ty_var rfl) .subtyp_and12))

/-- The body of `get`: `s.tpe : z.types.Type`. -/
def get_typed : FTy (Gz.cons tSym1) Δ (.path ((Path.var .here).sel lTpe)) tType2 :=
  .ty_new_elim (.ty_sub (.ty_var rfl) (.subtyp_sel1 (zsym Δ)))

end

/-- **The definitions of `types`, opened at `z.types`**, in the frozen fragment. -/
def types_opened (Δ : SCl (([] : Sig),x)) :
    FDefs Gz Δ ((Path.var .here).sel lTypes) (tdw.substPath ((Path.var .here).sel lTypes))
      (tTw.substPath ((Path.var .here).sel lTypes)) :=
  .ty_defs_cons (.ty_defs_one .ty_def_typ)
    (.ty_def_all (.ty_all_intro (get_typed Δ.lift))) rfl

/-! ## The definitions of the root -/

/-- **The definitions of the root**, under its self at the precise body: `types` by the added
rule, `symbols` by the fresh-self rule. -/
def root_defs (Δ : SCl (([] : Sig),x)) : SDefso Gz Δ (.var .here) tdz tTz :=
  .ty_defs_cons
    (.ty_defs_one (.ty_def_open (b := lTypes) (T := tTw) (ds := tdw) rfl (types_opened Δ)))
    (.ty_def_new_fresh (b := lSymbols) (T := tTv) (ds := tdv) rfl (.ty_defs_one .ty_def_typ))
    rfl

/-! ## The interface, at the allocation variable -/

/-- The erased declared body of `types`, for the path `z`. -/
abbrev AwAt {s : Sig} (z : Path s) : Ty (s,x) :=
  .and (.rcd (.typ LType .bot .top))
    (.and (.rcd (.trm lGet (.all (.sel (z.weaken.sel lSymbols) LSymbol)
      (.sel (.var (.there .here)) LType)))) .top)

/-- The erased declared body of `symbols`, for the path `z`. -/
abbrev AvAt {s : Sig} (z : Path s) : Ty (s,x) :=
  .and (.rcd (.typ LSymbol .bot (.rcd (.trm lTpe (.sel (z.weaken.sel lTypes) LType))))) .top

/-- The erased declared body of the root, for the path `z`. -/
abbrev RzAt {s : Sig} (z : Path s) : Ty s :=
  .and (.rcd (.trm lTypes (.mu (AwAt z)))) (.and (.rcd (.trm lSymbols (.mu (AvAt z)))) .top)

/-- The erased interface is the recursive type of `RzAt` at the self. -/
theorem R_erase_at : (R : GTy []).erase = .mu (RzAt (.var .here)) := rfl

abbrev S1 : Sig := ([] : Sig),x

/-- The context of the allocation variable: `x : μ(z. precise body)`. -/
abbrev Gx : Ctx S1 := Ctx.nil.cons (.mu tTz)

abbrev px : Path S1 := .var .here

section
variable (Δ : SCl S1)

/-- `x` at its opened precise body. -/
def x_open : STyo Gx Δ (.path px) (tTz.substPath px) := .ty_rec_elim (T := tTz) (.ty_var rfl)

/-- `x.types` at its opened precise body. -/
def xt_open : STyo Gx Δ (.path (px.sel lTypes)) (tTw.substPath (px.sel lTypes)) :=
  .ty_rec_elim (T := tTw) (.ty_new_elim (.ty_sub (x_open Δ) .subtyp_and11))

/-- `x.symbols` at its opened precise body. -/
def xs_open : STyo Gx Δ (.path (px.sel lSymbols)) (tTv.substPath (px.sel lSymbols)) :=
  .ty_rec_elim (T := tTv) (.ty_new_elim (.ty_sub (x_open Δ) .subtyp_and12))

/-- `x.types` at the recursive type of the abstract body. -/
def xt_abs : STyo Gx Δ (.path (px.sel lTypes)) (.mu (AwAt px)) :=
  .ty_rec_intro (T := AwAt px)
    (.ty_and_intro
      (.ty_sub (xt_open Δ) (.subtyp_trans .subtyp_and11 (.subtyp_typ .subtyp_bot .subtyp_top)))
      (.ty_and_intro (.ty_sub (xt_open Δ) .subtyp_and12) (.ty_sub (xt_open Δ) .subtyp_top)))

/-- `x.symbols` at the recursive type of the abstract body. -/
def xs_abs : STyo Gx Δ (.path (px.sel lSymbols)) (.mu (AvAt px)) :=
  .ty_rec_intro (T := AvAt px)
    (.ty_and_intro
      (.ty_sub (xs_open Δ) (.subtyp_typ .subtyp_bot .subtyp_refl))
      (.ty_sub (xs_open Δ) .subtyp_top))

/-- **The allocation variable at the erased interface.** -/
def x_iface : STyo Gx Δ (.path px) (.mu (RzAt (.var .here))) :=
  .ty_rec_intro (T := RzAt (.var .here))
    (.ty_and_intro (.ty_rcd_intro (xt_abs Δ))
      (.ty_and_intro (.ty_rcd_intro (xs_abs Δ)) (.ty_sub (x_open Δ) .subtyp_top)))

end

/-! ## The program -/

/-- **The image of the module example is typed by the extended target at the erased source
interface, in every claim environment.**  A direct derivation: public literal, the added
opened rule for `types`, the fresh-self rule for `symbols`. -/
def prog_typed : ModTyped := fun _ =>
  .ty_new_pub (T := tTz) (ds := tdz) (V := (R : GTy []).erase) STree.empty
    (root_defs _) (ListIface.empty_fits _ _ _ _ _) (x_iface _)

/-- The closed instance, at the empty claim environment. -/
def prog_typed_closed : STyo Ctx.nil SCl.empty prog (R : GTy []).erase := prog_typed SCl.empty

end CovOpen.Module

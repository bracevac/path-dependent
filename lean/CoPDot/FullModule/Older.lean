import FullModule.Gain

/-!
# The same derivations in the two older fragments (GDOT-76)

**Generated.**  The text of `FullModule/Witness.lean` from "The self of `types`" to its end,
twice, as in the reviewed query file `notes-gdot/figure2-query/Fig2Older.lean` (sha256
80423b4d1c05e3d1928070c22023ba8d66cfe5e84a22a069784ccc0c91183bd0):

* in the namespace `Fig2C.InF1`, with the families of the **first** fragment `F1` of
  `Coverage/Marked.lean` (GDOT-64 to GDOT-68): `F1o`, `F1otop`, `Memso`, `OPa`, `OSa`, `OSpa`
  replaced by `F1`, `F1top`, `Mems`, `OP`, `OS`, `OSp`;
* in the namespace `Fig2C.InF1a`, with the families of the **second** fragment F1∧ of
  `CovAnd/Marked.lean` (GDOT-70, GDOT-71): `F1o`, `F1otop`, `Memso` replaced by `F1a`, `F1atop`,
  `Memsa`.

Nothing else is changed.  The gDOT sources and types are those of `FullModule/Contracts.lean`.

**What this records.**  The derivations of both benchmarks use no rule that the two extensions
added: not the intersection in class O⁺ of F1∧, and not the opened object of F1°.  Both pinned
programs are images of the first fragment, whose general contracts were accepted in GDOT-68.
This is membership in a domain that already existed.  **It is not a gain of either extension.**

**Added for GDOT-76**, after the reviewer's query: `fig2_open_typed_old` and
`diag_open_typed_old`, the two programs under the binder of `o` in the **accepted target
`STy`**, in every context of the pinned syntax for `o`, by the accepted `CovProof.c1`.
-/

namespace Fig2C.InF1

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovAnd
open CovOpen
open Coverage.Instances (ctxStrip_refl)
open Fig2Q.Module
open Fig2Q.Figure2
open Fig2C

/-! ### The self of `types`, at its precise body -/

section
variable {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (t : BVar s .var) (qy : Path s)
  (ht : u t = false) (hΓ : Γ.lookup t = gTt (.var t) qy)

def tDecl : OP Γ u Θ (.var t) (gTt (.var t) qy) 0 := .var ht hΓ

def tType : OP Γ u Θ (.var t) (.rcd (.typ LType (.later .top) (.later .top))) 0 :=
  .isub (.ofO .and1) (tDecl Γ u Θ t qy ht hΓ)

def tTypeTop : OP Γ u Θ (.var t)
    (.rcd (.typ LTypeTop (.later (.sel (.var t) LType)) (.later (.sel (.var t) LType)))) 0 :=
  .isub (.ofO (.trans .and2 .and1)) (tDecl Γ u Θ t qy ht hΓ)

def tTypeRef : OP Γ u Θ (.var t)
    (.rcd (.typ LTypeRef (.later (gDR (.var t) qy)) (.later (gDR (.var t) qy)))) 0 :=
  .isub (.ofO (.trans .and2 (.trans .and2 (.trans .and2 .and1)))) (tDecl Γ u Θ t qy ht hΓ)

/-- `T <: t.Type`, for every `T`: `Type = ⊤` in the precise body. -/
def toType (T : GTy s) : OS Γ u Θ 0 T (.sel (.var t) LType) :=
  .trans .top (.trans .addLater (.stpSel (tType Γ u Θ t qy ht hΓ)))

/-- `T <: t.TypeTop`, for every `T`: `TypeTop = t.Type`. -/
def toTypeTop (T : GTy s) : OS Γ u Θ 0 T (.sel (.var t) LTypeTop) :=
  .trans (toType Γ u Θ t qy ht hΓ T) (.trans .addLater (.stpSel (tTypeTop Γ u Θ t qy ht hΓ)))

/-- `t.Type ∧ {symb : qy.Symbol} <: t.TypeRef`. -/
def toTypeRef : OS Γ u Θ 0 (gDR (.var t) qy) (.sel (.var t) LTypeRef) :=
  .trans .addLater (.stpSel (tTypeRef Γ u Θ t qy ht hΓ))

end

/-! ### `types` -/

/-- `{X >: ⊤ <: ⊤} ∧ ⊤`, the declared body of the object that `newTypeTop` returns. -/
abbrev gTX {s : Sig} : GTy s := .and (.rcd (.typ LX (.later .top) (.later .top))) .top

/-- `{symb : S} ∧ ⊤`, the declared body of the object that `newTypeRef` returns. -/
abbrev gTBox {s : Sig} (S : GTy s) : GTy s := .and (.rcd (.trm lsymb S)) .top

section
variable (Γo : GCtx So) (B : GTy Sp)

/-- The context of the definitions of the module: any context `Γo` for `o`, then `p :ˢ ▷B`, for
a declared module body `B`. -/
abbrev Γp : GCtx Sp := Γo.consSelf (.later B)
/-- The same, stripped. -/
abbrev Γp' : GCtx Sp := Γo.consSelf B
/-- The context of the definitions of `types`: the self `t` at `▷(precise body)`. -/
abbrev Γt : GCtx (Sp,x) := (Γp Γo B).consSelf (.later gTT)
/-- The same, stripped: the context of the function bodies of `types`. -/
abbrev Γt' : GCtx (Sp,x) := (Γp' Γo B).consSelf gTT

theorem Γt_strip : CtxStrip (Γt Γo B) (Γt' Γo B) :=
  .consSelf (.consSelf (ctxStrip_refl _) .later) .later

/-- **The body of `newTypeTop`**: `let r = ν{X = ⊤} in r`, at `t.TypeTop`. -/
def topBody (u : Av ((Sp,x),x)) (ht : u (.there .here) = false) (Θ : GCl ((Sp,x),x)) :
    F1 ((Γt' Γo B).cons .top) u Θ gNewTop (.sel (.var (.there .here)) LTypeTop) :=
  .letobj (T := gTX) (I := []) (ks := .nil) (T₂ := .sel (.var (.there .here)) LTypeTop)
    (.plain (A := LX) (V := .top) (L := .later .top) (U := .later .top) .refl .refl .nil rfl)
    (ctxStrip_refl _)
    (.path (p := .var .here)
      (.isub (.ofO (toTypeTop _ _ _ (.there (.there .here)) _ ht rfl _)) (.var rfl rfl)))

end

section
variable (Γo : GCtx So) (B : GTy Sp)

/-- `p.symbols.Symbol`, in the scope of the definitions of `types`. -/
abbrev symT : GTy (Sp,x) := .sel (wk qy) LSymbol

/-- **The body of `newTypeRef`**: `let r = ν{symb = s} in r`, at `t.TypeRef`.  The object is
declared at `{symb : p.symbols.Symbol}`; its precise declaration is `{symb : s.type}`. -/
def refBody (u : Av ((Sp,x),x)) (ht : u (.there .here) = false) (hs : u .here = false)
    (Θ : GCl ((Sp,x),x)) :
    F1 ((Γt' Γo B).cons symT) u Θ
      (letE (.tv (.obj (.cons lsymb (.pt (.var (.there .here))) .nil))) (.tv (.var .here)))
      (.sel (.var (.there .here)) LTypeRef) :=
  .letobj (T := gTBox (.sel (wk (wk (wk qy))) LSymbol)) (I := []) (ks := .nil)
    (T₂ := .sel (.var (.there .here)) LTypeRef)
    (.pathm (a := lsymb) (p := .var (.there .here))
      (T₀ := .sel (wk (wk (wk qy))) LSymbol) (Tx := .sel (wk (wk (wk qy))) LSymbol)
      (.var hs rfl) .refl .nil rfl)
    (ctxStrip_refl _)
    (.path (p := .var .here)
      (.isub
        (.ofO (.trans
          (.and (toType _ _ _ (.there (.there .here)) _ ht rfl _) .and1)
          (toTypeRef _ _ _ (.there (.there .here)) _ ht rfl)))
        (.muE (T := gTBox (.sel (wk (wk (wk (wk qy)))) LSymbol)) (.var rfl rfl))))

/-- **The definitions of `types`**, at the precise body: three plain type members at equal
bounds and the two constructors.  No member is sealed, and nothing is stored. -/
def typesMems (n : Nat) (ud ub : Av (Sp,x)) (ht : ub .here = false) (ΘO ΘJ : GCl (Sp,x)) :
    Mems n (Γt Γo B) ud ub ΘO ΘJ gdT gTT [] .nil :=
  .plain (A := LType) (V := .top) (L := .later .top) (U := .later .top) .refl .refl
    (.plain (A := LTypeTop) (V := .sel (.var .here) LType) .refl .refl
      (.fn (a := lnewTypeTop) (Γ' := Γt' Γo B) (T₁ := .top)
        (T₂ := .sel (.var (.there .here)) LTypeTop)
        (Γt_strip Γo B) (topBody Γo B ub.lift ht ΘO.lift) .refl
        (.plain (A := LTypeRef) (V := gDR (.var .here) (wk qy)) .refl .refl
          (.fn (a := lnewTypeRef) (Γ' := Γt' Γo B) (T₁ := symT)
            (T₂ := .sel (.var (.there .here)) LTypeRef)
            (Γt_strip Γo B) (refBody Γo B ub.lift ht rfl ΘO.lift) .refl .nil rfl)
          rfl)
        rfl)
      rfl)
    rfl

/-- **The precise body of `types` is below its interface**, in class O: projections, and the
lower bound of each type member replaced by `⊥`. -/
def typesAbs {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (t qy : Path s) :
    OS Γ u Θ 0 (gTt t qy) (gIt t qy) :=
  .and (.and (.and (.and
    (.trans .and1 (.typ (.laterIdx .bot) .refl))
    (.trans (.trans .and2 .and1) (.typ (.laterIdx .bot) .refl)))
    (.trans .and2 (.trans .and2 .and1)))
    (.trans (.trans .and2 (.trans .and2 (.trans .and2 .and1))) (.typ (.laterIdx .bot) .refl)))
    (.trans .and2 (.trans .and2 (.trans .and2 (.trans .and2 .and1))))

end

/-! ### `symbols` of the full adaptation -/

section
variable {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (y : BVar s .var) (o qt : Path s)
  (R : GTy s) (hy : u y = false)
  (hΓ : Γ.lookup y = .and (.rcd (.typ LSymbol (.later (gDS o qt)) (.later (gDS o qt)))) R)

def ySymbol : OP Γ u Θ (.var y)
    (.rcd (.typ LSymbol (.later (gDS o qt)) (.later (gDS o qt)))) 0 :=
  .isub (.ofO .and1) (.var hy hΓ)

/-- `{tpe : Opt} ∧ {id : Nat} <: y.Symbol`. -/
def toSymbol : OS Γ u Θ 0 (gDS o qt) (.sel (.var y) LSymbol) :=
  .trans .addLater (.stpSel (ySymbol Γ u Θ y o qt R hy hΓ))

end

/-- `{tpe : A} ∧ {id : B} ∧ ⊤`, the declared body of the object that `newSymbol` returns. -/
abbrev gTBox2 {s : Sig} (A B : GTy s) : GTy s :=
  .and (.rcd (.trm ltpe A)) (.and (.rcd (.trm lid B)) .top)

/-- A precise body of `symbols`: the member `Symbol` at equal bounds, then `R`. -/
abbrev gSymHead (R : GTy (Sp,x)) : GTy (Sp,x) :=
  .and (.rcd (.typ LSymbol (.later (gDS (wk oP) (wk qt))) (.later (gDS (wk oP) (wk qt))))) R

section
variable (Γo : GCtx So) (B : GTy Sp) (R : GTy (Sp,x))

/-- The context of the definitions of `symbols`: the self `y` at `▷(precise body)`. -/
abbrev Γy : GCtx (Sp,x) := (Γp Γo B).consSelf (.later (gSymHead R))
/-- The same, stripped. -/
abbrev Γy' : GCtx (Sp,x) := (Γp' Γo B).consSelf (gSymHead R)

theorem Γy_strip : CtxStrip (Γy Γo B R) (Γy' Γo B R) :=
  .consSelf (.consSelf (ctxStrip_refl _) .later) .later

/-- `Opt`, in the scope of the definitions of `symbols`. -/
abbrev optT : GTy (Sp,x) := gOpt (wk oP) (wk qt)

/-- **The body of `newSymbol`**, under both parameters: `let r = ν{tpe = u; id = i} in r`, at
`y.Symbol`. -/
def symBody (u : Av (((Sp,x),x),x)) (hy : u (.there (.there .here)) = false)
    (hu : u (.there .here) = false) (hi : u .here = false) (Θ : GCl (((Sp,x),x),x)) :
    F1 (((Γy' Γo B R).cons optT).cons gNat) u Θ
      (letE
        (.tv (.obj (.cons ltpe (.pt (.var (.there (.there .here))))
          (.cons lid (.pt (.var (.there .here))) .nil))))
        (.tv (.var .here)))
      (.sel (.var (.there (.there .here))) LSymbol) :=
  .letobj
    (T := gTBox2 (gOpt (wk (wk (wk (wk oP)))) (wk (wk (wk (wk qt))))) gNat) (I := [])
    (ks := .nil) (T₂ := .sel (.var (.there (.there .here))) LSymbol)
    (.pathm (a := ltpe) (p := .var (.there (.there .here)))
      (T₀ := gOpt (wk (wk (wk (wk oP)))) (wk (wk (wk (wk qt)))))
      (Tx := gOpt (wk (wk (wk (wk oP)))) (wk (wk (wk (wk qt)))))
      (.var hu rfl) .refl
      (.pathm (a := lid) (p := .var (.there .here)) (T₀ := gNat) (Tx := gNat)
        (.var hi rfl) .refl .nil rfl)
      rfl)
    (ctxStrip_refl _)
    (.path (p := .var .here)
      (.isub
        (.ofO (.trans (.and .and1 (.trans .and2 .and1))
          (toSymbol _ _ _ (.there (.there (.there .here))) _ _ _ hy rfl)))
        (.muE (T := gTBox2 (gOpt (wk (wk (wk (wk (wk oP))))) (wk (wk (wk (wk (wk qt)))))) gNat)
          (.var rfl rfl))))

/-- **The member `newSymbol`**, before any tail `ds` of members typed at `T`. -/
def newSymbolMem (n : Nat) (ud ub : Av (Sp,x)) (hy : ub .here = false) (ΘO ΘJ : GCl (Sp,x))
    {ds : GDms (Sp,x)} {T : GTy (Sp,x)} (m : Mems n (Γy Γo B R) ud ub ΘO ΘJ ds T [] .nil)
    (h : ds.hasnt lnewSymbol) :
    Mems n (Γy Γo B R) ud ub ΘO ΘJ
      (.cons lnewSymbol
        (.fn (.tv (.abs (letE
          (.tv (.obj (.cons ltpe (.pt (.var (.there (.there .here))))
            (.cons lid (.pt (.var (.there .here))) .nil))))
          (.tv (.var .here))))))
        ds)
      (.and (.rcd (.trm lnewSymbol (.all optT
        (.all gNat (.sel (.var (.there (.there .here))) LSymbol))))) T) [] .nil :=
  .fn (a := lnewSymbol) (Γ' := Γy' Γo B R) (T₁ := optT)
    (T₂ := .all gNat (.sel (.var (.there (.there .here))) LSymbol))
    (Γy_strip Γo B R)
    (.lam (T₁ := gNat) (T₂ := .sel (.var (.there (.there .here))) LSymbol) (ctxStrip_refl _)
      (symBody Γo B R ub.lift.lift hy rfl rfl ΘO.lift.lift))
    .refl m h

end

/-- The rest of the precise body of `symbols` of the full adaptation, after `Symbol`. -/
abbrev rest0 : GTy (Sp,x) :=
  .and (.rcd (.trm lnewSymbol (.all optT (.all gNat (.sel (.var (.there (.there .here))) LSymbol)))))
    .top

theorem gTS0_head : gTS0 = gSymHead rest0 := rfl

section
variable (Γo : GCtx So)

/-- **The definitions of `symbols`** of the full adaptation, at the precise body. -/
def symMems0 (n : Nat) (ud ub : Av (Sp,x)) (hy : ub .here = false) (ΘO ΘJ : GCl (Sp,x)) :
    Mems n (Γy Γo gTP0 rest0) ud ub ΘO ΘJ gdS0 gTS0 [] .nil :=
  .plain (A := LSymbol) (V := gDS (wk oP) (wk qt)) .refl .refl
    (newSymbolMem Γo gTP0 rest0 n ud ub hy ΘO ΘJ .nil rfl)
    rfl

/-- The precise body of `symbols` is below its interface, in class O. -/
def symAbs0 {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (o qt y : Path s) :
    OS Γ u Θ 0 (gTy0 o qt y) (gIy0 o qt y) :=
  .and (.trans .and1 (.typ (.laterIdx .bot) .refl)) (.trans .and2 .and1)

/-! ### The module, its interface, the closed program -/

/-- **The definitions of the module**: both nested modules are **stored** objects, each typed
under its own fresh self at its precise body, and declared in the module at its interface. -/
def modMems0 (n : Nat) (ud ub : Av Sp) (ΘO ΘJ : GCl Sp) :
    Mems n (Γp Γo gTP0) ud ub ΘO ΘJ gdP0 gTP0 []
      ((GTrees.nil.cons lsymbols (.node [] .nil)).cons ltypes (.node [] .nil)) :=
  .stored (b := ltypes) (T' := gTT) (T'' := .mu gIT) (I' := []) (ks' := .nil)
    (typesMems Γo gTP0 n _ _ rfl _ _) (.muMu (typesAbs _ _ _ _ _))
    (.stored (b := lsymbols) (T' := gTS0) (T'' := .mu gIS0) (I' := []) (ks' := .nil)
      (symMems0 Γo n _ _ rfl _ _) (.muMu (symAbs0 _ _ _ _ _ _)) .nil rfl)
    rfl

/-- **The open interface derivation.**  In **every** gDOT context `Γo` for `o`, at every
unreadable set and anchor environment: `let pcore = ν{…} in pcore` has the interface
`μ(p. {types : μ IT} ∧ {symbols : μ IS0})`. -/
def innerD0 (u : Av So) (Θ : GCl So) : F1 Γo u Θ gInnerF (.mu gIP0) :=
  .letobj (T := gTP0) (I := [])
    (ks := (GTrees.nil.cons lsymbols (.node [] .nil)).cons ltypes (.node [] .nil))
    (T₂ := .mu gIP0)
    (modMems0 Γo _ _ _ _ _) (ctxStrip_refl _)
    (.path (p := .var .here)
      (.muI (T := gIP0.rename Rename.succ.lift)
        (.isub (.ofO (.and .and1 (.trans .and2 .and1)))
          (.muE (T := gTP0.rename Rename.succ.lift) (.var rfl rfl)))))

end

/-- `{Option >: ⊤ <: ⊤} ∧ ⊤`, the declared body of the supplied `options` module. -/
abbrev gTO {s : Sig} : GTy s := .and (.rcd (.typ LOption (.later .top) (.later .top))) .top

/-- **The closed derivation of the full adaptation**, at `⊤`: the interface names `o`. -/
def D_fig2 : F1top .nil gProgF .top :=
  .letobj (T := gTO) (I := []) (ks := .nil) (T₂ := .top)
    (.plain (A := LOption) (V := .top) (L := .later .top) (U := .later .top) .refl .refl .nil
      rfl)
    .nil
    (.sub .top (innerD0 (GCtx.nil.cons (.mu gTO)) _ _))

/-- **Its image is the pinned program `progFS`**, by computation. -/
theorem D_fig2_img : D_fig2.img = progFS := rfl

/-- **The image of the open interface derivation is the pinned `innerFS`**, for every `Γo`. -/
theorem innerD0_img (Γo : GCtx So) (u : Av So) (Θ : GCl So) : (innerD0 Γo u Θ).img = innerFS :=
  rfl

/-! ### The diagnostic program: `symbols.fresh` and the client -/

/-- The rest of the precise body of `symbols` with the diagnostic member, after `Symbol`. -/
abbrev restD : GTy (Sp,x) :=
  .and (.rcd (.trm lnewSymbol (.all optT (.all gNat (.sel (.var (.there (.there .here))) LSymbol)))))
    (.and (.rcd (.trm lfresh (.all .top (.sel (wk (wk qt)) LTypeTop)))) .top)

theorem gTS_head : gTS = gSymHead restD := rfl

section
variable (Γo : GCtx So)

/-- **The body of `fresh`**: `p.types.newTypeTop u`, at `p.types.TypeTop`.  The head is read
through the **outer self `p` at the declared module body**, where `types` has its
**interface**: `p : {types : μ IT} ∧ …`, `p.types : μ IT`, opened at `p.types`, third
member. -/
def freshBody (u : Av ((Sp,x),x)) (hp : u (.there (.there .here)) = false)
    (hu : u .here = false) (Θ : GCl ((Sp,x),x)) :
    F1 ((Γy' Γo gTP restD).cons .top) u Θ gFresh (.sel (wk (wk qt)) LTypeTop) :=
  .appP (T₁ := .top) (T₂ := .sel (wk (wk (wk qt))) LTypeTop) (p₂ := .var .here)
    (.path (p := (wk (wk qt)).sel lnewTypeTop)
      (.fldE (.isub (.ofO (.trans .and1 (.trans .and1 .and2)))
        (.muE (T := gIt (.var .here) (wk (wk (wk qy))))
          (.fldE (.isub (.ofO .and1) (.var hp rfl)))))))
    (.var hu rfl)

/-- **The definitions of `symbols`** with the diagnostic member, at the precise body. -/
def symMems (n : Nat) (ud ub : Av (Sp,x)) (hy : ub .here = false)
    (hp : ub (.there .here) = false) (ΘO ΘJ : GCl (Sp,x)) :
    Mems n (Γy Γo gTP restD) ud ub ΘO ΘJ gdS gTS [] .nil :=
  .plain (A := LSymbol) (V := gDS (wk oP) (wk qt)) .refl .refl
    (newSymbolMem Γo gTP restD n ud ub hy ΘO ΘJ
      (.fn (a := lfresh) (Γ' := Γy' Γo gTP restD) (T₁ := .top)
        (T₂ := .sel (wk (wk qt)) LTypeTop)
        (Γy_strip Γo gTP restD) (freshBody Γo ub.lift hp rfl ΘO.lift) .refl .nil rfl)
      rfl)
    rfl

/-- The precise body of `symbols` with the diagnostic member is below its interface. -/
def symAbs {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (o qt y : Path s) :
    OS Γ u Θ 0 (gTy o qt y) (gIy o qt y) :=
  .and (.and (.trans .and1 (.typ (.laterIdx .bot) .refl)) (.trans .and2 .and1))
    (.trans .and2 (.trans .and2 .and1))

/-- **The definitions of the diagnostic module**: two stored objects.  The outer self is
readable in the function bodies (`hp`): `fresh` reads it. -/
def modMems (n : Nat) (ud ub : Av Sp) (hp : ub .here = false) (ΘO ΘJ : GCl Sp) :
    Mems n (Γp Γo gTP) ud ub ΘO ΘJ gdP gTP []
      ((GTrees.nil.cons lsymbols (.node [] .nil)).cons ltypes (.node [] .nil)) :=
  .stored (b := ltypes) (T' := gTT) (T'' := .mu gIT) (I' := []) (ks' := .nil)
    (typesMems Γo gTP n _ _ rfl _ _) (.muMu (typesAbs _ _ _ _ _))
    (.stored (b := lsymbols) (T' := gTS) (T'' := .mu gIS) (I' := []) (ks' := .nil)
      (symMems Γo n _ _ rfl hp _ _) (.muMu (symAbs _ _ _ _ _ _)) .nil rfl)
    rfl

/-- **The client**, under `pcore : μ(declared module body)`, at `⊤`: the head
`pcore.symbols.fresh` is read through the declared body, where `symbols` has its interface. -/
def clientD (u : Av Sp) (hp : u .here = false) (Θ : GCl Sp) :
    F1 (Γo.cons (.mu gTP)) u Θ gClient .top :=
  .sub .top
    (.appP (T₁ := .top) (T₂ := .sel (wk qt) LTypeTop) (p₂ := .var .here)
      (.path (p := qy.sel lfresh)
        (.fldE (.isub (.ofO .and2)
          (.muE (T := gIS)
            (.fldE (.isub (.ofO (.trans .and2 .and1))
              (.muE (T := gTP.rename Rename.succ.lift) (.var hp rfl))))))))
      (.isub (.ofO .top) (.var hp rfl)))

/-- **The diagnostic program under `o`**, in every gDOT context `Γo` for `o`, at `⊤`. -/
def innerD (u : Av So) (Θ : GCl So) : F1 Γo u Θ gInner .top :=
  .letobj (T := gTP) (I := [])
    (ks := (GTrees.nil.cons lsymbols (.node [] .nil)).cons ltypes (.node [] .nil))
    (T₂ := .top)
    (modMems Γo _ _ _ rfl _ _) (ctxStrip_refl _) (clientD Γo _ rfl _)

end

/-- **The closed derivation of the diagnostic program**, at `⊤`. -/
def D_diag : F1top .nil gProg .top :=
  .letobj (T := gTO) (I := []) (ks := .nil) (T₂ := .top)
    (.plain (A := LOption) (V := .top) (L := .later .top) (U := .later .top) .refl .refl .nil
      rfl)
    .nil
    (innerD (GCtx.nil.cons (.mu gTO)) _ _)

/-- **Its image is the pinned program `progS`**, by computation. -/
theorem D_diag_img : D_diag.img = progS := rfl

theorem innerD_img (Γo : GCtx So) (u : Av So) (Θ : GCl So) : (innerD Γo u Θ).img = innerS := rfl

/-- **The first fragment's accepted contracts at these derivations** (GDOT-68): the pinned
programs typed by the accepted target `STy`, in every claim environment, and safe. -/
def fig2_typed_old (Δ : SCl []) : STy Ctx.nil Δ progFS .top := by
  have h := CovProof.c1 .nil _ _ D_fig2 Δ
  rw [D_fig2_img] at h
  exact h
theorem fig2_safe_old : SafeImage progFS .top := by
  have h := CovProof.c3 _ _ D_fig2
  rw [D_fig2_img] at h
  exact h
def diag_typed_old (Δ : SCl []) : STy Ctx.nil Δ progS .top := by
  have h := CovProof.c1 .nil _ _ D_diag Δ
  rw [D_diag_img] at h
  exact h
theorem diag_safe_old : SafeImage progS .top := by
  have h := CovProof.c3 _ _ D_diag
  rw [D_diag_img] at h
  exact h

/-- **The abstract interface of the full adaptation in the accepted target `STy`**, in every
context of the pinned syntax for `o` and every claim environment, by the accepted coverage of
the first fragment. -/
def fig2_open_typed_old (G : Ctx So) (Δ : SCl So) : STy G Δ innerFS (.mu IP0) := by
  have h := CovProof.c1 (ctxOf G).1 _ _ (innerD0 (ctxOf G).1 Av.none GCl.empty) Δ
  change STy (ctxOf G).1.erase Δ innerFS (.mu IP0) at h
  rw [(ctxOf G).2] at h
  exact h

/-- **The diagnostic program under `o` in the accepted target `STy`**, in every context of the
pinned syntax for `o`, at `⊤`. -/
def diag_open_typed_old (G : Ctx So) (Δ : SCl So) : STy G Δ innerS .top := by
  have h := CovProof.c1 (ctxOf G).1 _ _ (innerD (ctxOf G).1 Av.none GCl.empty) Δ
  change STy (ctxOf G).1.erase Δ innerS .top at h
  rw [(ctxOf G).2] at h
  exact h

end Fig2C.InF1

namespace Fig2C.InF1a

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovAnd
open CovOpen
open Coverage.Instances (ctxStrip_refl)
open Fig2Q.Module
open Fig2Q.Figure2
open Fig2C

/-! ### The self of `types`, at its precise body -/

section
variable {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (t : BVar s .var) (qy : Path s)
  (ht : u t = false) (hΓ : Γ.lookup t = gTt (.var t) qy)

def tDecl : OPa Γ u Θ (.var t) (gTt (.var t) qy) 0 := .var ht hΓ

def tType : OPa Γ u Θ (.var t) (.rcd (.typ LType (.later .top) (.later .top))) 0 :=
  .isub (.ofO .and1) (tDecl Γ u Θ t qy ht hΓ)

def tTypeTop : OPa Γ u Θ (.var t)
    (.rcd (.typ LTypeTop (.later (.sel (.var t) LType)) (.later (.sel (.var t) LType)))) 0 :=
  .isub (.ofO (.trans .and2 .and1)) (tDecl Γ u Θ t qy ht hΓ)

def tTypeRef : OPa Γ u Θ (.var t)
    (.rcd (.typ LTypeRef (.later (gDR (.var t) qy)) (.later (gDR (.var t) qy)))) 0 :=
  .isub (.ofO (.trans .and2 (.trans .and2 (.trans .and2 .and1)))) (tDecl Γ u Θ t qy ht hΓ)

/-- `T <: t.Type`, for every `T`: `Type = ⊤` in the precise body. -/
def toType (T : GTy s) : OSa Γ u Θ 0 T (.sel (.var t) LType) :=
  .trans .top (.trans .addLater (.stpSel (tType Γ u Θ t qy ht hΓ)))

/-- `T <: t.TypeTop`, for every `T`: `TypeTop = t.Type`. -/
def toTypeTop (T : GTy s) : OSa Γ u Θ 0 T (.sel (.var t) LTypeTop) :=
  .trans (toType Γ u Θ t qy ht hΓ T) (.trans .addLater (.stpSel (tTypeTop Γ u Θ t qy ht hΓ)))

/-- `t.Type ∧ {symb : qy.Symbol} <: t.TypeRef`. -/
def toTypeRef : OSa Γ u Θ 0 (gDR (.var t) qy) (.sel (.var t) LTypeRef) :=
  .trans .addLater (.stpSel (tTypeRef Γ u Θ t qy ht hΓ))

end

/-! ### `types` -/

/-- `{X >: ⊤ <: ⊤} ∧ ⊤`, the declared body of the object that `newTypeTop` returns. -/
abbrev gTX {s : Sig} : GTy s := .and (.rcd (.typ LX (.later .top) (.later .top))) .top

/-- `{symb : S} ∧ ⊤`, the declared body of the object that `newTypeRef` returns. -/
abbrev gTBox {s : Sig} (S : GTy s) : GTy s := .and (.rcd (.trm lsymb S)) .top

section
variable (Γo : GCtx So) (B : GTy Sp)

/-- The context of the definitions of the module: any context `Γo` for `o`, then `p :ˢ ▷B`, for
a declared module body `B`. -/
abbrev Γp : GCtx Sp := Γo.consSelf (.later B)
/-- The same, stripped. -/
abbrev Γp' : GCtx Sp := Γo.consSelf B
/-- The context of the definitions of `types`: the self `t` at `▷(precise body)`. -/
abbrev Γt : GCtx (Sp,x) := (Γp Γo B).consSelf (.later gTT)
/-- The same, stripped: the context of the function bodies of `types`. -/
abbrev Γt' : GCtx (Sp,x) := (Γp' Γo B).consSelf gTT

theorem Γt_strip : CtxStrip (Γt Γo B) (Γt' Γo B) :=
  .consSelf (.consSelf (ctxStrip_refl _) .later) .later

/-- **The body of `newTypeTop`**: `let r = ν{X = ⊤} in r`, at `t.TypeTop`. -/
def topBody (u : Av ((Sp,x),x)) (ht : u (.there .here) = false) (Θ : GCl ((Sp,x),x)) :
    F1a ((Γt' Γo B).cons .top) u Θ gNewTop (.sel (.var (.there .here)) LTypeTop) :=
  .letobj (T := gTX) (I := []) (ks := .nil) (T₂ := .sel (.var (.there .here)) LTypeTop)
    (.plain (A := LX) (V := .top) (L := .later .top) (U := .later .top) .refl .refl .nil rfl)
    (ctxStrip_refl _)
    (.path (p := .var .here)
      (.isub (.ofO (toTypeTop _ _ _ (.there (.there .here)) _ ht rfl _)) (.var rfl rfl)))

end

section
variable (Γo : GCtx So) (B : GTy Sp)

/-- `p.symbols.Symbol`, in the scope of the definitions of `types`. -/
abbrev symT : GTy (Sp,x) := .sel (wk qy) LSymbol

/-- **The body of `newTypeRef`**: `let r = ν{symb = s} in r`, at `t.TypeRef`.  The object is
declared at `{symb : p.symbols.Symbol}`; its precise declaration is `{symb : s.type}`. -/
def refBody (u : Av ((Sp,x),x)) (ht : u (.there .here) = false) (hs : u .here = false)
    (Θ : GCl ((Sp,x),x)) :
    F1a ((Γt' Γo B).cons symT) u Θ
      (letE (.tv (.obj (.cons lsymb (.pt (.var (.there .here))) .nil))) (.tv (.var .here)))
      (.sel (.var (.there .here)) LTypeRef) :=
  .letobj (T := gTBox (.sel (wk (wk (wk qy))) LSymbol)) (I := []) (ks := .nil)
    (T₂ := .sel (.var (.there .here)) LTypeRef)
    (.pathm (a := lsymb) (p := .var (.there .here))
      (T₀ := .sel (wk (wk (wk qy))) LSymbol) (Tx := .sel (wk (wk (wk qy))) LSymbol)
      (.var hs rfl) .refl .nil rfl)
    (ctxStrip_refl _)
    (.path (p := .var .here)
      (.isub
        (.ofO (.trans
          (.and (toType _ _ _ (.there (.there .here)) _ ht rfl _) .and1)
          (toTypeRef _ _ _ (.there (.there .here)) _ ht rfl)))
        (.muE (T := gTBox (.sel (wk (wk (wk (wk qy)))) LSymbol)) (.var rfl rfl))))

/-- **The definitions of `types`**, at the precise body: three plain type members at equal
bounds and the two constructors.  No member is sealed, and nothing is stored. -/
def typesMems (n : Nat) (ud ub : Av (Sp,x)) (ht : ub .here = false) (ΘO ΘJ : GCl (Sp,x)) :
    Memsa n (Γt Γo B) ud ub ΘO ΘJ gdT gTT [] .nil :=
  .plain (A := LType) (V := .top) (L := .later .top) (U := .later .top) .refl .refl
    (.plain (A := LTypeTop) (V := .sel (.var .here) LType) .refl .refl
      (.fn (a := lnewTypeTop) (Γ' := Γt' Γo B) (T₁ := .top)
        (T₂ := .sel (.var (.there .here)) LTypeTop)
        (Γt_strip Γo B) (topBody Γo B ub.lift ht ΘO.lift) .refl
        (.plain (A := LTypeRef) (V := gDR (.var .here) (wk qy)) .refl .refl
          (.fn (a := lnewTypeRef) (Γ' := Γt' Γo B) (T₁ := symT)
            (T₂ := .sel (.var (.there .here)) LTypeRef)
            (Γt_strip Γo B) (refBody Γo B ub.lift ht rfl ΘO.lift) .refl .nil rfl)
          rfl)
        rfl)
      rfl)
    rfl

/-- **The precise body of `types` is below its interface**, in class O: projections, and the
lower bound of each type member replaced by `⊥`. -/
def typesAbs {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (t qy : Path s) :
    OSa Γ u Θ 0 (gTt t qy) (gIt t qy) :=
  .and (.and (.and (.and
    (.trans .and1 (.typ (.laterIdx .bot) .refl))
    (.trans (.trans .and2 .and1) (.typ (.laterIdx .bot) .refl)))
    (.trans .and2 (.trans .and2 .and1)))
    (.trans (.trans .and2 (.trans .and2 (.trans .and2 .and1))) (.typ (.laterIdx .bot) .refl)))
    (.trans .and2 (.trans .and2 (.trans .and2 (.trans .and2 .and1))))

end

/-! ### `symbols` of the full adaptation -/

section
variable {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (y : BVar s .var) (o qt : Path s)
  (R : GTy s) (hy : u y = false)
  (hΓ : Γ.lookup y = .and (.rcd (.typ LSymbol (.later (gDS o qt)) (.later (gDS o qt)))) R)

def ySymbol : OPa Γ u Θ (.var y)
    (.rcd (.typ LSymbol (.later (gDS o qt)) (.later (gDS o qt)))) 0 :=
  .isub (.ofO .and1) (.var hy hΓ)

/-- `{tpe : Opt} ∧ {id : Nat} <: y.Symbol`. -/
def toSymbol : OSa Γ u Θ 0 (gDS o qt) (.sel (.var y) LSymbol) :=
  .trans .addLater (.stpSel (ySymbol Γ u Θ y o qt R hy hΓ))

end

/-- `{tpe : A} ∧ {id : B} ∧ ⊤`, the declared body of the object that `newSymbol` returns. -/
abbrev gTBox2 {s : Sig} (A B : GTy s) : GTy s :=
  .and (.rcd (.trm ltpe A)) (.and (.rcd (.trm lid B)) .top)

/-- A precise body of `symbols`: the member `Symbol` at equal bounds, then `R`. -/
abbrev gSymHead (R : GTy (Sp,x)) : GTy (Sp,x) :=
  .and (.rcd (.typ LSymbol (.later (gDS (wk oP) (wk qt))) (.later (gDS (wk oP) (wk qt))))) R

section
variable (Γo : GCtx So) (B : GTy Sp) (R : GTy (Sp,x))

/-- The context of the definitions of `symbols`: the self `y` at `▷(precise body)`. -/
abbrev Γy : GCtx (Sp,x) := (Γp Γo B).consSelf (.later (gSymHead R))
/-- The same, stripped. -/
abbrev Γy' : GCtx (Sp,x) := (Γp' Γo B).consSelf (gSymHead R)

theorem Γy_strip : CtxStrip (Γy Γo B R) (Γy' Γo B R) :=
  .consSelf (.consSelf (ctxStrip_refl _) .later) .later

/-- `Opt`, in the scope of the definitions of `symbols`. -/
abbrev optT : GTy (Sp,x) := gOpt (wk oP) (wk qt)

/-- **The body of `newSymbol`**, under both parameters: `let r = ν{tpe = u; id = i} in r`, at
`y.Symbol`. -/
def symBody (u : Av (((Sp,x),x),x)) (hy : u (.there (.there .here)) = false)
    (hu : u (.there .here) = false) (hi : u .here = false) (Θ : GCl (((Sp,x),x),x)) :
    F1a (((Γy' Γo B R).cons optT).cons gNat) u Θ
      (letE
        (.tv (.obj (.cons ltpe (.pt (.var (.there (.there .here))))
          (.cons lid (.pt (.var (.there .here))) .nil))))
        (.tv (.var .here)))
      (.sel (.var (.there (.there .here))) LSymbol) :=
  .letobj
    (T := gTBox2 (gOpt (wk (wk (wk (wk oP)))) (wk (wk (wk (wk qt))))) gNat) (I := [])
    (ks := .nil) (T₂ := .sel (.var (.there (.there .here))) LSymbol)
    (.pathm (a := ltpe) (p := .var (.there (.there .here)))
      (T₀ := gOpt (wk (wk (wk (wk oP)))) (wk (wk (wk (wk qt)))))
      (Tx := gOpt (wk (wk (wk (wk oP)))) (wk (wk (wk (wk qt)))))
      (.var hu rfl) .refl
      (.pathm (a := lid) (p := .var (.there .here)) (T₀ := gNat) (Tx := gNat)
        (.var hi rfl) .refl .nil rfl)
      rfl)
    (ctxStrip_refl _)
    (.path (p := .var .here)
      (.isub
        (.ofO (.trans (.and .and1 (.trans .and2 .and1))
          (toSymbol _ _ _ (.there (.there (.there .here))) _ _ _ hy rfl)))
        (.muE (T := gTBox2 (gOpt (wk (wk (wk (wk (wk oP))))) (wk (wk (wk (wk (wk qt)))))) gNat)
          (.var rfl rfl))))

/-- **The member `newSymbol`**, before any tail `ds` of members typed at `T`. -/
def newSymbolMem (n : Nat) (ud ub : Av (Sp,x)) (hy : ub .here = false) (ΘO ΘJ : GCl (Sp,x))
    {ds : GDms (Sp,x)} {T : GTy (Sp,x)} (m : Memsa n (Γy Γo B R) ud ub ΘO ΘJ ds T [] .nil)
    (h : ds.hasnt lnewSymbol) :
    Memsa n (Γy Γo B R) ud ub ΘO ΘJ
      (.cons lnewSymbol
        (.fn (.tv (.abs (letE
          (.tv (.obj (.cons ltpe (.pt (.var (.there (.there .here))))
            (.cons lid (.pt (.var (.there .here))) .nil))))
          (.tv (.var .here))))))
        ds)
      (.and (.rcd (.trm lnewSymbol (.all optT
        (.all gNat (.sel (.var (.there (.there .here))) LSymbol))))) T) [] .nil :=
  .fn (a := lnewSymbol) (Γ' := Γy' Γo B R) (T₁ := optT)
    (T₂ := .all gNat (.sel (.var (.there (.there .here))) LSymbol))
    (Γy_strip Γo B R)
    (.lam (T₁ := gNat) (T₂ := .sel (.var (.there (.there .here))) LSymbol) (ctxStrip_refl _)
      (symBody Γo B R ub.lift.lift hy rfl rfl ΘO.lift.lift))
    .refl m h

end

/-- The rest of the precise body of `symbols` of the full adaptation, after `Symbol`. -/
abbrev rest0 : GTy (Sp,x) :=
  .and (.rcd (.trm lnewSymbol (.all optT (.all gNat (.sel (.var (.there (.there .here))) LSymbol)))))
    .top

theorem gTS0_head : gTS0 = gSymHead rest0 := rfl

section
variable (Γo : GCtx So)

/-- **The definitions of `symbols`** of the full adaptation, at the precise body. -/
def symMems0 (n : Nat) (ud ub : Av (Sp,x)) (hy : ub .here = false) (ΘO ΘJ : GCl (Sp,x)) :
    Memsa n (Γy Γo gTP0 rest0) ud ub ΘO ΘJ gdS0 gTS0 [] .nil :=
  .plain (A := LSymbol) (V := gDS (wk oP) (wk qt)) .refl .refl
    (newSymbolMem Γo gTP0 rest0 n ud ub hy ΘO ΘJ .nil rfl)
    rfl

/-- The precise body of `symbols` is below its interface, in class O. -/
def symAbs0 {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (o qt y : Path s) :
    OSa Γ u Θ 0 (gTy0 o qt y) (gIy0 o qt y) :=
  .and (.trans .and1 (.typ (.laterIdx .bot) .refl)) (.trans .and2 .and1)

/-! ### The module, its interface, the closed program -/

/-- **The definitions of the module**: both nested modules are **stored** objects, each typed
under its own fresh self at its precise body, and declared in the module at its interface. -/
def modMems0 (n : Nat) (ud ub : Av Sp) (ΘO ΘJ : GCl Sp) :
    Memsa n (Γp Γo gTP0) ud ub ΘO ΘJ gdP0 gTP0 []
      ((GTrees.nil.cons lsymbols (.node [] .nil)).cons ltypes (.node [] .nil)) :=
  .stored (b := ltypes) (T' := gTT) (T'' := .mu gIT) (I' := []) (ks' := .nil)
    (typesMems Γo gTP0 n _ _ rfl _ _) (.muMu (typesAbs _ _ _ _ _))
    (.stored (b := lsymbols) (T' := gTS0) (T'' := .mu gIS0) (I' := []) (ks' := .nil)
      (symMems0 Γo n _ _ rfl _ _) (.muMu (symAbs0 _ _ _ _ _ _)) .nil rfl)
    rfl

/-- **The open interface derivation.**  In **every** gDOT context `Γo` for `o`, at every
unreadable set and anchor environment: `let pcore = ν{…} in pcore` has the interface
`μ(p. {types : μ IT} ∧ {symbols : μ IS0})`. -/
def innerD0 (u : Av So) (Θ : GCl So) : F1a Γo u Θ gInnerF (.mu gIP0) :=
  .letobj (T := gTP0) (I := [])
    (ks := (GTrees.nil.cons lsymbols (.node [] .nil)).cons ltypes (.node [] .nil))
    (T₂ := .mu gIP0)
    (modMems0 Γo _ _ _ _ _) (ctxStrip_refl _)
    (.path (p := .var .here)
      (.muI (T := gIP0.rename Rename.succ.lift)
        (.isub (.ofO (.and .and1 (.trans .and2 .and1)))
          (.muE (T := gTP0.rename Rename.succ.lift) (.var rfl rfl)))))

end

/-- `{Option >: ⊤ <: ⊤} ∧ ⊤`, the declared body of the supplied `options` module. -/
abbrev gTO {s : Sig} : GTy s := .and (.rcd (.typ LOption (.later .top) (.later .top))) .top

/-- **The closed derivation of the full adaptation**, at `⊤`: the interface names `o`. -/
def D_fig2 : F1atop .nil gProgF .top :=
  .letobj (T := gTO) (I := []) (ks := .nil) (T₂ := .top)
    (.plain (A := LOption) (V := .top) (L := .later .top) (U := .later .top) .refl .refl .nil
      rfl)
    .nil
    (.sub .top (innerD0 (GCtx.nil.cons (.mu gTO)) _ _))

/-- **Its image is the pinned program `progFS`**, by computation. -/
theorem D_fig2_img : D_fig2.img = progFS := rfl

/-- **The image of the open interface derivation is the pinned `innerFS`**, for every `Γo`. -/
theorem innerD0_img (Γo : GCtx So) (u : Av So) (Θ : GCl So) : (innerD0 Γo u Θ).img = innerFS :=
  rfl

/-! ### The diagnostic program: `symbols.fresh` and the client -/

/-- The rest of the precise body of `symbols` with the diagnostic member, after `Symbol`. -/
abbrev restD : GTy (Sp,x) :=
  .and (.rcd (.trm lnewSymbol (.all optT (.all gNat (.sel (.var (.there (.there .here))) LSymbol)))))
    (.and (.rcd (.trm lfresh (.all .top (.sel (wk (wk qt)) LTypeTop)))) .top)

theorem gTS_head : gTS = gSymHead restD := rfl

section
variable (Γo : GCtx So)

/-- **The body of `fresh`**: `p.types.newTypeTop u`, at `p.types.TypeTop`.  The head is read
through the **outer self `p` at the declared module body**, where `types` has its
**interface**: `p : {types : μ IT} ∧ …`, `p.types : μ IT`, opened at `p.types`, third
member. -/
def freshBody (u : Av ((Sp,x),x)) (hp : u (.there (.there .here)) = false)
    (hu : u .here = false) (Θ : GCl ((Sp,x),x)) :
    F1a ((Γy' Γo gTP restD).cons .top) u Θ gFresh (.sel (wk (wk qt)) LTypeTop) :=
  .appP (T₁ := .top) (T₂ := .sel (wk (wk (wk qt))) LTypeTop) (p₂ := .var .here)
    (.path (p := (wk (wk qt)).sel lnewTypeTop)
      (.fldE (.isub (.ofO (.trans .and1 (.trans .and1 .and2)))
        (.muE (T := gIt (.var .here) (wk (wk (wk qy))))
          (.fldE (.isub (.ofO .and1) (.var hp rfl)))))))
    (.var hu rfl)

/-- **The definitions of `symbols`** with the diagnostic member, at the precise body. -/
def symMems (n : Nat) (ud ub : Av (Sp,x)) (hy : ub .here = false)
    (hp : ub (.there .here) = false) (ΘO ΘJ : GCl (Sp,x)) :
    Memsa n (Γy Γo gTP restD) ud ub ΘO ΘJ gdS gTS [] .nil :=
  .plain (A := LSymbol) (V := gDS (wk oP) (wk qt)) .refl .refl
    (newSymbolMem Γo gTP restD n ud ub hy ΘO ΘJ
      (.fn (a := lfresh) (Γ' := Γy' Γo gTP restD) (T₁ := .top)
        (T₂ := .sel (wk (wk qt)) LTypeTop)
        (Γy_strip Γo gTP restD) (freshBody Γo ub.lift hp rfl ΘO.lift) .refl .nil rfl)
      rfl)
    rfl

/-- The precise body of `symbols` with the diagnostic member is below its interface. -/
def symAbs {s : Sig} (Γ : GCtx s) (u : Av s) (Θ : GCl s) (o qt y : Path s) :
    OSa Γ u Θ 0 (gTy o qt y) (gIy o qt y) :=
  .and (.and (.trans .and1 (.typ (.laterIdx .bot) .refl)) (.trans .and2 .and1))
    (.trans .and2 (.trans .and2 .and1))

/-- **The definitions of the diagnostic module**: two stored objects.  The outer self is
readable in the function bodies (`hp`): `fresh` reads it. -/
def modMems (n : Nat) (ud ub : Av Sp) (hp : ub .here = false) (ΘO ΘJ : GCl Sp) :
    Memsa n (Γp Γo gTP) ud ub ΘO ΘJ gdP gTP []
      ((GTrees.nil.cons lsymbols (.node [] .nil)).cons ltypes (.node [] .nil)) :=
  .stored (b := ltypes) (T' := gTT) (T'' := .mu gIT) (I' := []) (ks' := .nil)
    (typesMems Γo gTP n _ _ rfl _ _) (.muMu (typesAbs _ _ _ _ _))
    (.stored (b := lsymbols) (T' := gTS) (T'' := .mu gIS) (I' := []) (ks' := .nil)
      (symMems Γo n _ _ rfl hp _ _) (.muMu (symAbs _ _ _ _ _ _)) .nil rfl)
    rfl

/-- **The client**, under `pcore : μ(declared module body)`, at `⊤`: the head
`pcore.symbols.fresh` is read through the declared body, where `symbols` has its interface. -/
def clientD (u : Av Sp) (hp : u .here = false) (Θ : GCl Sp) :
    F1a (Γo.cons (.mu gTP)) u Θ gClient .top :=
  .sub .top
    (.appP (T₁ := .top) (T₂ := .sel (wk qt) LTypeTop) (p₂ := .var .here)
      (.path (p := qy.sel lfresh)
        (.fldE (.isub (.ofO .and2)
          (.muE (T := gIS)
            (.fldE (.isub (.ofO (.trans .and2 .and1))
              (.muE (T := gTP.rename Rename.succ.lift) (.var hp rfl))))))))
      (.isub (.ofO .top) (.var hp rfl)))

/-- **The diagnostic program under `o`**, in every gDOT context `Γo` for `o`, at `⊤`. -/
def innerD (u : Av So) (Θ : GCl So) : F1a Γo u Θ gInner .top :=
  .letobj (T := gTP) (I := [])
    (ks := (GTrees.nil.cons lsymbols (.node [] .nil)).cons ltypes (.node [] .nil))
    (T₂ := .top)
    (modMems Γo _ _ _ rfl _ _) (ctxStrip_refl _) (clientD Γo _ rfl _)

end

/-- **The closed derivation of the diagnostic program**, at `⊤`. -/
def D_diag : F1atop .nil gProg .top :=
  .letobj (T := gTO) (I := []) (ks := .nil) (T₂ := .top)
    (.plain (A := LOption) (V := .top) (L := .later .top) (U := .later .top) .refl .refl .nil
      rfl)
    .nil
    (innerD (GCtx.nil.cons (.mu gTO)) _ _)

/-- **Its image is the pinned program `progS`**, by computation. -/
theorem D_diag_img : D_diag.img = progS := rfl

theorem innerD_img (Γo : GCtx So) (u : Av So) (Θ : GCl So) : (innerD Γo u Θ).img = innerS := rfl

end Fig2C.InF1a

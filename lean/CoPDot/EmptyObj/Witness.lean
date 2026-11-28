import EmptyObj.Contracts

/-!
# The fixed variants in the candidate family; the boundary (GDOT-78)

**Generated.**  Section 5 of the reviewed query file
`notes-gdot/empty-object-query/EmptyCandidate.lean` (sha256
b1b8a86039513384d8c88e1f138578f1391cae924dccd44f53f28ff0b1ae3f8a), unchanged.

* `Fig2C.Paper`: the marked derivations of the variants, with their images:
  `D_paper`, `innerD0`, `D_paperD`, `innerD`.
* `EmptyC`: the membership types inhabited (`emptyLitAt`, `paperClosedAt`, `paperOpen`, …); the
  sources typed by the transcribed rules; the empty literal in the candidate target
  (`empty_typed`, `empty_typed_top`, `empty_pub`, `empty_stored`, `emptyTree`);
  `empty_tr`, `empty_back`; the boundary `f1e_noEmptyMember`, `marked_boundary_changes`,
  `empty_boundary_changes`.

The copied comments call these "exploratory": that was their status in the query.  Here they
are part of the default build, and `EmptyObj/Instances.lean` applies the proved contracts to
them.
-/

/-! ## 5. Exploratory: the fixed variants in the candidate family

**Scope.**  Derivations of the **candidate** family `F1e`, checked by Lean.  They show that the
one added rule covers the fixed constructor, with the exact images of `EmptySource.lean`.  They
are not accepted, and no coverage or safety contract of the candidate is applied to them: those
contracts are not proved.

**Generated**: the section below is the derivation text of the frozen
`FullModule/Witness.lean` with the families renamed to `F1e`, `Memse`, the sources and images
renamed to the variants, and **the body of `newTypeTop` replaced** by the added rule.  Nothing
else differs: `types` is still a stored object, `newTypeRef`, `newSymbol`, `fresh`, the client
and both interfaces are the reviewed derivations. -/

namespace Fig2C.Paper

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
open EmptyQ
open EmptyC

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

/-- **The body of `newTypeTop`**: the empty object `ν{}`, at `t.TypeTop`, by the added rule
`objEmpty`.  Its recursive type `μ(x. ⊤)` is below `⊤`, and `⊤ <: t.Type <: t.TypeTop` by the
lower bounds at the precise self, in class O. -/
def topBody (u : Av ((Sp,x),x)) (ht : u (.there .here) = false) (Θ : GCl ((Sp,x),x)) :
    F1e ((Γt' Γo B).cons .top) u Θ (.tv (.obj .nil)) (.sel (.var (.there .here)) LTypeTop) :=
  .objEmpty (.ofO (toTypeTop _ _ _ (.there .here) _ ht rfl _))

end

section
variable (Γo : GCtx So) (B : GTy Sp)

/-- `p.symbols.Symbol`, in the scope of the definitions of `types`. -/
abbrev symT : GTy (Sp,x) := .sel (wk qy) LSymbol

/-- **The body of `newTypeRef`**: `let r = ν{symb = s} in r`, at `t.TypeRef`.  The object is
declared at `{symb : p.symbols.Symbol}`; its precise declaration is `{symb : s.type}`. -/
def refBody (u : Av ((Sp,x),x)) (ht : u (.there .here) = false) (hs : u .here = false)
    (Θ : GCl ((Sp,x),x)) :
    F1e ((Γt' Γo B).cons symT) u Θ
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
    Memse n (Γt Γo B) ud ub ΘO ΘJ gdTPaper gTT [] .nil :=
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
    F1e (((Γy' Γo B R).cons optT).cons gNat) u Θ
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
    {ds : GDms (Sp,x)} {T : GTy (Sp,x)} (m : Memse n (Γy Γo B R) ud ub ΘO ΘJ ds T [] .nil)
    (h : ds.hasnt lnewSymbol) :
    Memse n (Γy Γo B R) ud ub ΘO ΘJ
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
    Memse n (Γy Γo gTP0 rest0) ud ub ΘO ΘJ gdS0 gTS0 [] .nil :=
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
    Memse n (Γp Γo gTP0) ud ub ΘO ΘJ gdPPaper gTP0 []
      ((GTrees.nil.cons lsymbols (.node [] .nil)).cons ltypes (.node [] .nil)) :=
  .stored (b := ltypes) (T' := gTT) (T'' := .mu gIT) (I' := []) (ks' := .nil)
    (typesMems Γo gTP0 n _ _ rfl _ _) (.muMu (typesAbs _ _ _ _ _))
    (.stored (b := lsymbols) (T' := gTS0) (T'' := .mu gIS0) (I' := []) (ks' := .nil)
      (symMems0 Γo n _ _ rfl _ _) (.muMu (symAbs0 _ _ _ _ _ _)) .nil rfl)
    rfl

/-- **The open interface derivation.**  In **every** gDOT context `Γo` for `o`, at every
unreadable set and anchor environment: `let pcore = ν{…} in pcore` has the interface
`μ(p. {types : μ IT} ∧ {symbols : μ IS0})`. -/
def innerD0 (u : Av So) (Θ : GCl So) : F1e Γo u Θ gInnerPaper (.mu gIP0) :=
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
def D_paper : F1etop .nil gProgPaper .top :=
  .letobj (T := gTO) (I := []) (ks := .nil) (T₂ := .top)
    (.plain (A := LOption) (V := .top) (L := .later .top) (U := .later .top) .refl .refl .nil
      rfl)
    .nil
    (.sub .top (innerD0 (GCtx.nil.cons (.mu gTO)) _ _))

/-- **Its image is the pinned program `progPaperS`**, by computation. -/
theorem D_paper_img : D_paper.img = progPaperS := rfl

/-- **The image of the open interface derivation is the pinned `innerPaperS`**, for every `Γo`. -/
theorem innerD0_img (Γo : GCtx So) (u : Av So) (Θ : GCl So) : (innerD0 Γo u Θ).img = innerPaperS :=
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
    F1e ((Γy' Γo gTP restD).cons .top) u Θ gFresh (.sel (wk (wk qt)) LTypeTop) :=
  .appP (T₁ := .top) (T₂ := .sel (wk (wk (wk qt))) LTypeTop) (p₂ := .var .here)
    (.path (p := (wk (wk qt)).sel lnewTypeTop)
      (.fldE (.isub (.ofO (.trans .and1 (.trans .and1 .and2)))
        (.muE (T := gIt (.var .here) (wk (wk (wk qy))))
          (.fldE (.isub (.ofO .and1) (.var hp rfl)))))))
    (.var hu rfl)

/-- **The definitions of `symbols`** with the diagnostic member, at the precise body. -/
def symMems (n : Nat) (ud ub : Av (Sp,x)) (hy : ub .here = false)
    (hp : ub (.there .here) = false) (ΘO ΘJ : GCl (Sp,x)) :
    Memse n (Γy Γo gTP restD) ud ub ΘO ΘJ gdS gTS [] .nil :=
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
    Memse n (Γp Γo gTP) ud ub ΘO ΘJ gdPPaperD gTP []
      ((GTrees.nil.cons lsymbols (.node [] .nil)).cons ltypes (.node [] .nil)) :=
  .stored (b := ltypes) (T' := gTT) (T'' := .mu gIT) (I' := []) (ks' := .nil)
    (typesMems Γo gTP n _ _ rfl _ _) (.muMu (typesAbs _ _ _ _ _))
    (.stored (b := lsymbols) (T' := gTS) (T'' := .mu gIS) (I' := []) (ks' := .nil)
      (symMems Γo n _ _ rfl hp _ _) (.muMu (symAbs _ _ _ _ _ _)) .nil rfl)
    rfl

/-- **The client**, under `pcore : μ(declared module body)`, at `⊤`: the head
`pcore.symbols.fresh` is read through the declared body, where `symbols` has its interface. -/
def clientD (u : Av Sp) (hp : u .here = false) (Θ : GCl Sp) :
    F1e (Γo.cons (.mu gTP)) u Θ gClient .top :=
  .sub .top
    (.appP (T₁ := .top) (T₂ := .sel (wk qt) LTypeTop) (p₂ := .var .here)
      (.path (p := qy.sel lfresh)
        (.fldE (.isub (.ofO .and2)
          (.muE (T := gIS)
            (.fldE (.isub (.ofO (.trans .and2 .and1))
              (.muE (T := gTP.rename Rename.succ.lift) (.var hp rfl))))))))
      (.isub (.ofO .top) (.var hp rfl)))

/-- **The diagnostic program under `o`**, in every gDOT context `Γo` for `o`, at `⊤`. -/
def innerD (u : Av So) (Θ : GCl So) : F1e Γo u Θ gInnerPaperD .top :=
  .letobj (T := gTP) (I := [])
    (ks := (GTrees.nil.cons lsymbols (.node [] .nil)).cons ltypes (.node [] .nil))
    (T₂ := .top)
    (modMems Γo _ _ _ rfl _ _) (ctxStrip_refl _) (clientD Γo _ rfl _)

end

/-- **The closed derivation of the diagnostic program**, at `⊤`. -/
def D_paperD : F1etop .nil gProgPaperD .top :=
  .letobj (T := gTO) (I := []) (ks := .nil) (T₂ := .top)
    (.plain (A := LOption) (V := .top) (L := .later .top) (U := .later .top) .refl .refl .nil
      rfl)
    .nil
    (innerD (GCtx.nil.cons (.mu gTO)) _ _)

/-- **Its image is the pinned program `progPaperD`**, by computation. -/
theorem D_paperD_img : D_paperD.img = progPaperD := rfl

theorem innerD_img (Γo : GCtx So) (u : Av So) (Θ : GCl So) : (innerD Γo u Θ).img = innerPaperD := rfl

end Fig2C.Paper

namespace EmptyC

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovAnd
open CovOpen
open Fig2Q.Module
open Fig2Q.Figure2
open Fig2C
open EmptyQ

/-! ### The membership types, inhabited (exploratory) -/

/-- **E0**: the empty object, in every gDOT context, at `μ(x. ⊤)`; its image is the empty
literal. -/
def emptyLitAt : EmptyLitAt := fun _ => ⟨.objEmpty (.ofO .refl), rfl⟩

def paperClosedAt : PaperClosedAt := ⟨Fig2C.Paper.D_paper, Fig2C.Paper.D_paper_img⟩
def paperClosed : PaperClosed := paperClosedAt.toIn
def paperOpenAt : PaperOpenAt :=
  fun Γo => ⟨Fig2C.Paper.innerD0 Γo _ _, Fig2C.Paper.innerD0_img Γo _ _⟩
def paperOpen : PaperOpen :=
  fun Γo => ⟨gInnerPaper, .mu gIP0, Fig2C.Paper.innerD0 Γo _ _, Fig2C.Paper.innerD0_img Γo _ _,
    gIP0_erase⟩
def paperDiagClosedAt : PaperDiagClosedAt := ⟨Fig2C.Paper.D_paperD, Fig2C.Paper.D_paperD_img⟩
def paperDiagClosed : PaperDiagClosed := paperDiagClosedAt.toIn
def paperDiagOpenAt : PaperDiagOpenAt :=
  fun Γo => ⟨Fig2C.Paper.innerD Γo _ _, Fig2C.Paper.innerD_img Γo _ _⟩

/-- The sources of the variants are typed by the transcribed gDOT rules, through the
forgetting map of the candidate family: the empty object by `iD_Nil` and `iT_Obj_I`. -/
def D_paper_forget : GTypo .nil gProgPaper .top := Fig2C.Paper.D_paper.forget
def innerPaper_forget (Γo : GCtx So) : GTypo Γo gInnerPaper (.mu gIP0) :=
  (Fig2C.Paper.innerD0 Γo Av.none GCl.empty).forget
def D_paperD_forget : GTypo .nil gProgPaperD .top := Fig2C.Paper.D_paperD.forget

/-- No `skip` in the sources of the variants. -/
theorem gProgPaper_noskip : gProgPaper.eraseSkip = gProgPaper := rfl
theorem gProgPaperD_noskip : gProgPaperD.eraseSkip = gProgPaperD := rfl

/-! ### The empty literal in the candidate target (exploratory) -/

/-- **The empty literal is typed by the candidate target** at `μ(x. ⊤)`, in every context and
claim environment: the unchanged rule `ty_new_intro` at the added `ty_defs_nil`. -/
def empty_typed {s : Sig} (G : Ctx s) (Δ : SCl s) : STye G Δ emptyT (.mu .top) :=
  .ty_new_intro .ty_defs_nil

/-- At `⊤`, by subsumption. -/
def empty_typed_top {s : Sig} (G : Ctx s) (Δ : SCl s) : STye G Δ emptyT .top :=
  .ty_sub (empty_typed G Δ) .subtyp_top

/-- The frozen exclusion `Fig2C.empty_literal_untyped_o` is a statement about the frozen
`STyo`.  It is not inherited: `empty_typed` is its negation at the candidate. -/
theorem empty_boundary_changes {s : Sig} (G : Ctx s) (Δ : SCl s) :
    Nonempty (STye G Δ (.val (.new .top .nil)) (.mu .top)) ∧
      (STyo G Δ (.val (.new .top .nil)) (.mu .top) → False) :=
  ⟨⟨empty_typed G Δ⟩, Fig2C.empty_literal_untyped_o⟩

/-- **The translation relation and the readback already have the empty object**: the frozen
`Tr` relates the empty gDOT object to the empty literal, and the accepted recovery theorem
applies.  So `C2e` and `C2Re` ask for no new clause at the added rule. -/
theorem empty_tr {s : Sig} : Tr (.tv (.obj .nil) : GTm s) emptyT := .obj (T := .top) .nil
theorem empty_back {s : Sig} : Eqv (back (emptyT : Tm s)) (GTm.down (.tv (.obj .nil))) :=
  CovProof.r2Tm empty_tr

end EmptyC

/-! ### The boundary of the candidate family (exploratory)

The frozen `Fig2C.f1o_noEmpty` says that no source of `F1o` contains an empty object.  It
is a theorem about `F1o` and stays one.  The candidate family does not inherit it: `emptyLitAt` is
a derivation whose source is the empty object.  What the candidate keeps is narrower and is
stated here for the candidate family: **no source has an empty object as a member**, stored or
opened.  `esT e` says that `e` contains a definition `b = ν{}`. -/

namespace EmptyC

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovAnd
open CovOpen
open Fig2C
open EmptyQ

/-- The list is empty. -/
def GDms.isNil {s : Sig} : GDms s → Bool
  | .nil => true
  | .cons _ _ _ => false

mutual
/-- The term contains a member `b = ν{}`: an empty object as a definition. -/
def esT {s : Sig} : GTm s → Bool
  | .tv v => esV v
  | .app e₁ e₂ => esT e₁ || esT e₂
  | .proj e _ => esT e
  | .skip e => esT e
def esV {s : Sig} : GVl s → Bool
  | .var _ => false
  | .abs e => esT e
  | .obj ds => esDs ds
def esD {s : Sig} : GDm s → Bool
  | .tysyn _ => false
  | .fn e => esT e
  | .ob ds => GDms.isNil ds || esDs ds
  | .pt _ => false
def esDs {s : Sig} : GDms s → Bool
  | .nil => false
  | .cons _ d ds => esD d || esDs ds
end

mutual
/-- A term with no empty object anywhere has none as a member. -/
theorem esT_of_emT {s : Sig} : ∀ e : GTm s, emT e = false → esT e = false
  | .tv v, h => by simp only [emT] at h; simp only [esT, esV_of_emV v h]
  | .app e₁ e₂, h => by
      simp only [emT, Bool.or_eq_false_iff] at h
      simp only [esT, esT_of_emT e₁ h.1, esT_of_emT e₂ h.2, Bool.or_false]
  | .proj e _, h => by simp only [emT] at h; simp only [esT, esT_of_emT e h]
  | .skip e, h => by simp only [emT] at h; simp only [esT, esT_of_emT e h]
theorem esV_of_emV {s : Sig} : ∀ v : GVl s, emV v = false → esV v = false
  | .var _, _ => rfl
  | .abs e, h => by simp only [emV] at h; simp only [esV, esT_of_emT e h]
  | .obj .nil, h => by simp [emV, emO] at h
  | .obj (.cons l d ds), h => by
      simp only [emV, emO, Bool.or_eq_false_iff] at h
      simp only [esV, esDs, esD_of_emD d h.1, esDs_of_emDs ds h.2, Bool.or_false]
theorem esD_of_emD {s : Sig} : ∀ d : GDm s, emD d = false → esD d = false
  | .tysyn _, _ => rfl
  | .fn e, h => by simp only [emD] at h; simp only [esD, esT_of_emT e h]
  | .ob .nil, h => by simp [emD, emO] at h
  | .ob (.cons l d ds), h => by
      simp only [emD, emO, Bool.or_eq_false_iff] at h
      simp only [esD, GDms.isNil, esDs, esD_of_emD d h.1, esDs_of_emDs ds h.2, Bool.or_false]
  | .pt _, _ => rfl
theorem esDs_of_emDs {s : Sig} : ∀ ds : GDms s, emDs ds = false → esDs ds = false
  | .nil, _ => rfl
  | .cons _ d ds, h => by
      simp only [emDs, Bool.or_eq_false_iff] at h
      simp only [esDs, esD_of_emD d h.1, esDs_of_emDs ds h.2, Bool.or_false]
end

theorem path_noEs {s : Sig} (p : Path s) : esT (path2tm p) = false :=
  esT_of_emT _ (path_noEmpty p)

mutual
/-- **No source of the candidate family has an empty object as a member**, stored or opened,
in any context, at any type.  The empty object occurs in a source at term positions only: by
the added rule. -/
theorem f1e_noEmptyMember {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s}
    {T : GTy s} : F1e Γ u Θ e T → esT e = false
  | .path (p := p) _ => path_noEs p
  | .appP (p₂ := p₂) d₁ _ => by
      simp only [esT, f1e_noEmptyMember d₁, path_noEs p₂, Bool.or_false]
  | .app d₁ d₂ => by simp only [esT, f1e_noEmptyMember d₁, f1e_noEmptyMember d₂, Bool.or_false]
  | .proj d => by simp only [esT, f1e_noEmptyMember d]
  | .lam _ d => by simp only [esT, esV, f1e_noEmptyMember d]
  | .sub _ d => f1e_noEmptyMember d
  | .skip d => by simp only [esT, f1e_noEmptyMember d]
  | .obj m _ => by simp only [esT, esV, memse_noEmptyMember m]
  | .objEmpty _ => rfl
  | .lett _ db d₂ => by
      simp only [esT, esV, f1e_noEmptyMember db, f1e_noEmptyMember d₂, Bool.or_false]
  | .letobj m _ db => by
      simp only [esT, esV, f1e_noEmptyMember db, memse_noEmptyMember m, Bool.or_false]
theorem memse_noEmptyMember {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    Memse n Γ ud ub ΘO ΘJ ds T I ks → esDs ds = false
  | .nil => rfl
  | .sealed _ _ m _ => by simp only [esDs, esD, memse_noEmptyMember m, Bool.or_false]
  | .plain _ _ m _ => by simp only [esDs, esD, memse_noEmptyMember m, Bool.or_false]
  | .fn _ db _ m _ => by
      simp only [esDs, esD, f1e_noEmptyMember db, memse_noEmptyMember m, Bool.or_false]
  | .stored m' _ m _ => by
      have h' := memse_noEmptyMember m'
      simp only [esDs] at h'
      simp only [esDs, esD, GDms.isNil, h', memse_noEmptyMember m, Bool.or_false]
  | .pathm _ _ m _ => by simp only [esDs, esD, memse_noEmptyMember m, Bool.or_false]
  | .opened m' _ m _ => by
      have h' := esDs_of_emDs _ (imems_noEmpty m')
      simp only [esDs] at h'
      simp only [esDs, esD, GDms.isNil, h', memse_noEmptyMember m, Bool.or_false]
end

/-- **The boundary change, both sides**: the frozen family has no derivation of the empty
object, and the candidate has one. -/
theorem marked_boundary_changes {s : Sig} (Γ : GCtx s) :
    Nonempty (F1e Γ Av.none GCl.empty (.tv (.obj .nil)) (.mu .top)) ∧
      ∀ {u : Av s} {Θ : GCl s} {T : GTy s}, F1o Γ u Θ (.tv (.obj .nil)) T → False :=
  ⟨⟨(emptyLitAt Γ).derivation⟩, fun D => by
    have h := f1o_noEmpty D
    exact Bool.noConfusion h⟩

/-- The interface tree of the empty literal: no declaration and no child. -/
def emptyTree {s : Sig} (n : Nat) (G : Ctx s) (Δ : SCl s) : TreeTy n G Δ .top .nil STree.empty :=
  .node (fun _ h => nomatch h) List.nodup_nil (fun _ h => nomatch h) (fun _ h => nomatch h) .nil

/-- **The public-literal rule applies to the empty literal**: at any type `V` that the variable
of its allocation has.  This is the shape of the coverage case of the added marked rule, whose
subsumption is in class O⁺ and acts on a path. -/
def empty_pub {s : Sig} {G : Ctx s} {Δ : SCl s} {V : Ty s}
    (hp : STye (G.cons (.mu .top)) (Δ.cons (claims (STree.empty (s := s)).flat))
      (.path (.var .here)) V.weaken) : STye G Δ emptyT V :=
  .ty_new_pub STree.empty .ty_defs_nil (emptyTree _ G Δ) hp

/-- **A stored empty object is typed by the candidate target** (it is outside the candidate
marked family): the unchanged rule `ty_def_new_fresh` at the added `ty_defs_nil`. -/
def empty_stored {s : Sig} (G : Ctx s) (Δ : SCl s) (r : Path s) (b : Label) :
    SDefe G Δ r (.trm b (.defv (.new .top .nil))) (.trm b (.mu .top)) :=
  .ty_def_new_fresh rfl .ty_defs_nil

end EmptyC

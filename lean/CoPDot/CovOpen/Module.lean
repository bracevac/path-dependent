import CovOpen.Contracts

/-!
# The two-module example (GDOT-73, new)

A closed marked derivation of the new fragment, with a fixed source interface, and its image,
which is a term of the pinned syntax defined here independently of the derivation.

```text
M = ν(z) { types   = ν(w) { Type = ⊤;  get = λ(s : z.symbols.Symbol). (skip s).tpe }
           symbols = ν(v) { Symbol = {tpe : z.types.Type} } }

at  μ(z. {types   : μ(w. {Type >: ⊥ <: ⊤} ∧ {get : ∀(s : z.symbols.Symbol) w.Type})}
       ∧ {symbols : μ(v. {Symbol >: ⊥ <: ▷{tpe : z.types.Type}})})
```

The method `get` of the module `types` returns, at the type member `w.Type` of **its own
self**, the field `tpe` of a value of the sibling module, whose type the sibling wrote as
`z.types.Type`, **through the enclosing self**.  The self `w` is declared at the abstract body,
where `Type` has the bounds `⊥..⊤`.

* `types` is typed by the added rule **`opened`**: `w` is declared at `▷T_w` and at the
  singleton of `z.types`.  The last step of the body of `get` is the subsumption
  `z.types.Type <: w.Type` by **`oreplR`**: one replacement step of the path `z.types` by `w`.
* `symbols` is typed by the accepted rule `stored`.  Nothing is sealed.

`D_mod` is the derivation; `D_mod_forget` is the derivation of the extended transcription that
it stands for, which applies the artifact's `iD_Val_New` and, through `oreplR`, its singleton
rules; `prog` is the image, written out; `D_mod_img : D_mod.img = prog`; `modWitness` packs
them.

**This is an adaptation**, with two modules, one type member each and one method.  It is not
the artifact's example `fromPDotPaper`, which has unions, an integer, the empty object and
methods that allocate.  It is an instance of the source discipline.  Typing, correspondence
and safety of `prog` **through the general contracts** are stated as `ModTyped`, `ModTr`,
`ModBack`, `ModSafe`, with the maps from the general contracts; none is obtained through a
general contract.  `ModTyped` alone has a direct inhabitant, a derivation written by hand
(`CovOpen/ModuleTyped.lean`).  No statement says that `prog` is not the image of an F1∧
derivation.
-/

namespace CovOpen.Module

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovAnd
open Coverage.Instances (ctxStrip_refl)

/-! ## Labels -/

abbrev lTypes : Label := .trm 20
abbrev lSymbols : Label := .trm 21
abbrev lGet : Label := .trm 22
abbrev lTpe : Label := .trm 23
abbrev LType : Label := .typ 20
abbrev LSymbol : Label := .typ 21

/-! ## The gDOT source -/

/-- `z.types.Type`, for the path `z`. -/
abbrev TypeAt {s : Sig} (z : Path s) : GTy s := .sel (z.sel lTypes) LType

/-- `z.symbols.Symbol`, for the path `z`. -/
abbrev SymAt {s : Sig} (z : Path s) : GTy s := .sel (z.sel lSymbols) LSymbol

/-- `{tpe : z.types.Type}`. -/
abbrev Vsym {s : Sig} (z : Path s) : GTy s := .rcd (.trm lTpe (TypeAt z))

/-- The declared body of `symbols`, under its self `v`:
`{Symbol >: ⊥ <: ▷{tpe : z.types.Type}} ∧ ⊤`. -/
abbrev TvAt {s : Sig} (z : Path s) : GTy (s,x) :=
  .and (.rcd (.typ LSymbol .bot (.later (Vsym z.weaken)))) .top

/-- The declared body of `types`, under its self `w`:
`{Type >: ⊥ <: ⊤} ∧ {get : ∀(s : z.symbols.Symbol) w.Type} ∧ ⊤`. -/
abbrev TwAt {s : Sig} (z : Path s) : GTy (s,x) :=
  .and (.rcd (.typ LType .bot .top))
    (.and (.rcd (.trm lGet (.all (SymAt z.weaken) (.sel (.var (.there .here)) LType)))) .top)

/-- The declared body of the root, for the path `z` of its self:
`{types : μ(w. T_w)} ∧ {symbols : μ(v. T_v)} ∧ ⊤`. -/
abbrev TzAt {s : Sig} (z : Path s) : GTy s :=
  .and (.rcd (.trm lTypes (.mu (TwAt z)))) (.and (.rcd (.trm lSymbols (.mu (TvAt z)))) .top)

/-- The body of the root, under its self. -/
abbrev Tz {t : Sig} : GTy (t,x) := TzAt (.var .here)

/-- The body of `get`: `(skip s).tpe`. -/
abbrev getBody {t : Sig} : GTm (((t,x),x),x) := .proj (.skip (.tv (.var .here))) lTpe

/-- `{Type = ⊤; get = λ s. (skip s).tpe}`. -/
abbrev dw {t : Sig} : GDms ((t,x),x) :=
  .cons LType (.tysyn .top) (.cons lGet (.fn getBody) .nil)

/-- `{Symbol = {tpe : z.types.Type}}`. -/
abbrev dv {t : Sig} : GDms ((t,x),x) :=
  .cons LSymbol (.tysyn (Vsym (.var (.there .here)))) .nil

/-- `{types = ν dw; symbols = ν dv}`. -/
abbrev dz {t : Sig} : GDms (t,x) := .cons lTypes (.ob dw) (.cons lSymbols (.ob dv) .nil)

/-- **The gDOT term.** -/
abbrev srcE : GTm [] := .tv (.obj dz)

/-- **The source interface.** -/
abbrev R : GTy [] := .mu Tz

/-! ## The body of `get` -/

section
variable {t : Sig} (Γ₀ : GCtx t)

/-- The context of the definitions of `types`: the root self at `▷T_z`, the opened self at
`▷T_w ∧ (z.types).type`. -/
abbrev Γw : GCtx ((t,x),x) :=
  (Γ₀.consSelf (.later Tz)).consSelf
    (.and (.later (TwAt (.var .here))) (.sngl ((Path.var (.there .here)).sel lTypes)))

/-- The same, stripped. -/
abbrev Γw' : GCtx ((t,x),x) :=
  (Γ₀.consSelf Tz).consSelf
    (.and (TwAt (.var .here)) (.sngl ((Path.var (.there .here)).sel lTypes)))

theorem Γw_strip : CtxStrip (Γw Γ₀) (Γw' Γ₀) :=
  .consSelf (.consSelf (ctxStrip_refl Γ₀) .later) (.and .later .id)

/-- The context of the body of `get`: with the parameter `s : z.symbols.Symbol`. -/
abbrev Γb : GCtx (((t,x),x),x) := (Γw' Γ₀).cons (SymAt (.var (.there .here)))

/-- `z`, `w`, `s` in the body. -/
abbrev zB : Path (((t,x),x),x) := .var (.there (.there .here))
abbrev wB : Path (((t,x),x),x) := .var (.there .here)
abbrev sB : Path (((t,x),x),x) := .var .here

/-- The opening environment in the body: `w` is opened at `z.types`. -/
abbrev Ωb : Op (((t,x),x),x) := (Op.none.opened ((Path.var .here).sel lTypes)).lift

variable (u : Av (((t,x),x),x)) (hz : u (.there (.there .here)) = false)
  (hs : u .here = false) (Θ : GCl (((t,x),x),x))

/-- `z : T_z`, the enclosing self at its declared body. -/
def z_decl : IP (Γb Γ₀) u Θ Ωb zB (TzAt zB) 0 := .var rfl hz rfl

/-- `z.symbols : μ(v. T_v)`. -/
def zs_mu : IP (Γb Γ₀) u Θ Ωb (zB.sel lSymbols) (.mu (TvAt zB)) 0 :=
  .fldE (.isub (.ofO (.trans .and2 .and1)) (z_decl Γ₀ u hz Θ))

/-- `z.symbols : {Symbol >: ⊥ <: ▷{tpe : z.types.Type}}`. -/
def zs_sym : IP (Γb Γ₀) u Θ Ωb (zB.sel lSymbols)
    (.rcd (.typ LSymbol .bot (.later (Vsym zB)))) 0 :=
  .isub (.ofO .and1) (.muE (zs_mu Γ₀ u hz Θ))

/-- `s : ▷{tpe : z.types.Type}`, by the upper bound of `z.symbols.Symbol`. -/
def s_later : IF (Γb Γ₀) u Θ Ωb (.tv (.var .here)) (.later (Vsym zB)) :=
  .sub (.selStp (zs_sym Γ₀ u hz Θ)) (.path (p := .var .here) (.var rfl hs rfl))

/-- `(skip s).tpe : z.types.Type`. -/
def s_tpe : IF (Γb Γ₀) u Θ Ωb getBody (TypeAt zB) :=
  .proj (.skip (s_later Γ₀ u hz hs Θ))

/-- **`z.types.Type <: w.Type`**: the path `z.types` replaced by the opened self `w`. -/
def type_repl : IS (Γb Γ₀) u Θ Ωb 0 (TypeAt zB) (.sel wB LType) :=
  .oreplR (w := .there .here) (q := zB.sel lTypes) rfl rfl (ReplStar.one (.sel .base))

/-- **The body of `get`**, at `w.Type`. -/
def get_body : IF (Γb Γ₀) u Θ Ωb getBody (.sel wB LType) :=
  .sub (type_repl Γ₀ u Θ) (s_tpe Γ₀ u hz hs Θ)

end

/-! ## The two stored objects -/

/-- **The definitions of `types`**, in the inner family: `Type` a type member at `⊥..⊤`, `get`
a function member. -/
def typMems {t : Sig} (Γ₀ : GCtx t) (ud ub : Av ((t,x),x)) (hz : ub (.there .here) = false)
    (Θ : GCl ((t,x),x)) :
    IMems (Γw Γ₀) ud ub Θ (Op.none.opened ((Path.var .here).sel lTypes)) dw
      (TwAt (.var .here)) :=
  .plain (A := LType) (V := .top) (L := .bot) (U := .top) .bot .top
    (.fn (a := lGet) (Γ' := Γw' Γ₀) (T₁ := SymAt (.var (.there .here)))
      (T₂ := .sel (.var (.there .here)) LType)
      (Γw_strip Γ₀) (get_body Γ₀ ub.lift hz rfl Θ.lift) .refl .nil rfl)
    rfl

/-- **The definitions of `symbols`**: `Symbol` a plain type member at `⊥..▷{tpe : z.types.Type}`. -/
def symMems {t : Sig} (n : Nat) (Γ : GCtx (t,x)) (ud ub : Av ((t,x),x))
    (ΘO ΘJ : GCl ((t,x),x)) :
    Memso n (Γ.consSelf (.later (TvAt (.var .here)))) ud ub ΘO ΘJ dv (TvAt (.var .here)) []
      .nil :=
  .plain (A := LSymbol) (V := Vsym (.var (.there .here))) (L := .bot)
    (U := .later (Vsym (.var (.there .here)))) .bot .refl .nil rfl

/-! ## The derivation -/

/-- **The marked derivation of the two-module example**, at its source interface. -/
def D_mod : F1otop .nil srcE R :=
  .obj (T := Tz) (I := []) (ks := GTrees.nil.cons lSymbols (.node [] .nil))
    (.opened (b := lTypes) (T' := TwAt (.var .here)) (T'' := .mu (TwAt (.var .here)))
      (typMems .nil _ _ rfl _) (.ofO .refl)
      (.stored (b := lSymbols) (T' := TvAt (.var .here)) (T'' := .mu (TvAt (.var .here)))
        (I' := []) (ks' := .nil) (symMems _ _ _ _ _ _) (.ofO .refl) .nil rfl)
      rfl)
    (.ofO .refl)

/-- The derivation of the extended transcription that `D_mod` stands for. -/
def D_mod_forget : GTypo .nil srcE R := D_mod.forget

/-! ## The image, written out -/

/-- `{tpe : z.types.Type}`, under `z` and a self. -/
abbrev tVsym {t : Sig} : Ty ((t,x),x) :=
  .rcd (.trm lTpe (.sel ((Path.var (.there .here)).sel lTypes) LType))

/-- The precise body of `symbols`: `{Symbol : V..V}`. -/
abbrev tTv {t : Sig} : Ty ((t,x),x) := .rcd (.typ LSymbol tVsym tVsym)

/-- The precise body of `types`: `{Type : ⊤..⊤} ∧ {get : ∀(s : z.symbols.Symbol) w.Type}`. -/
abbrev tTw {t : Sig} : Ty ((t,x),x) :=
  .and (.rcd (.typ LType .top .top))
    (.rcd (.trm lGet (.all (.sel ((Path.var (.there .here)).sel lSymbols) LSymbol)
      (.sel (.var (.there .here)) LType))))

/-- The precise body of the root. -/
abbrev tTz {t : Sig} : Ty (t,x) :=
  .and (.rcd (.trm lTypes (.mu tTw))) (.rcd (.trm lSymbols (.mu tTv)))

/-- `{Type = ⊤; get = λ(s : z.symbols.Symbol). s.tpe}`. -/
abbrev tdw {t : Sig} : Defs ((t,x),x) :=
  .cons (.cons .nil (.typ LType .top))
    (.trm lGet (.defv (.lam (.sel ((Path.var (.there .here)).sel lSymbols) LSymbol)
      (.path ((Path.var .here).sel lTpe)))))

/-- `{Symbol = {tpe : z.types.Type}}`. -/
abbrev tdv {t : Sig} : Defs ((t,x),x) := .cons .nil (.typ LSymbol tVsym)

/-- `{types = ν(w : …) …; symbols = ν(v : …) …}`. -/
abbrev tdz {t : Sig} : Defs (t,x) :=
  .cons (.cons .nil (.trm lTypes (.defv (.new tTw tdw)))) (.trm lSymbols (.defv (.new tTv tdv)))

/-- **The image, as a term of the pinned syntax**, defined without the derivation.  It has no
later and no `skip`. -/
abbrev prog : Tm [] := .val (.new tTz tdz)

/-- **The image of `D_mod` is `prog`.** -/
theorem D_mod_img : D_mod.img = prog := rfl

/-- The source interface erases to the recursive type of the abstract bodies. -/
theorem R_erase : (R : GTy []).erase =
    .mu (.and (.rcd (.trm lTypes (.mu (.and (.rcd (.typ LType .bot .top))
        (.and (.rcd (.trm lGet (.all (.sel ((Path.var (.there .here)).sel lSymbols) LSymbol)
          (.sel (.var (.there .here)) LType)))) .top)))))
      (.and (.rcd (.trm lSymbols (.mu (.and (.rcd (.typ LSymbol .bot tVsym)) .top)))) .top)) :=
  rfl

/-! ## The witness and the consequences that wait for the general contracts -/

/-- **The module witness.**  A top-level derivation of the new fragment of the fixed gDOT term
at the fixed interface, whose image is the fixed program. -/
structure ModWitness : Type where
  derivation : F1otop GCtx.nil srcE R
  image_eq : derivation.img = prog

/-- **The witness.**  Closed: it has no hypothesis. -/
def modWitness : ModWitness := ⟨D_mod, D_mod_img⟩

/-- The program is typed by the extended target at the erased interface, in every claim
environment. -/
def ModTyped : Type := (Δ : SCl []) → STyo Ctx.nil Δ prog (R : GTy []).erase

/-- The program is related by `⇝` to the gDOT term with its `skip` deleted. -/
def ModTr : Prop := Tr srcE.eraseSkip prog

/-- Recovery: the readback of the program is the gDOT term with its `skip` deleted and the
laters of its type definitions erased, up to `≈`. -/
def ModBack : Prop := Eqv (back prog) srcE.eraseSkip.down

/-- The program has the frozen `SafeImage` at the erased interface. -/
def ModSafe : Prop := SafeImage prog (R : GTy []).erase

/-- `ModTyped` from `C1o` and a witness. -/
def modTyped (c1 : C1o) (w : ModWitness) : ModTyped := fun Δ => by
  show STyo Ctx.nil Δ prog (R : GTy []).erase
  rw [← w.image_eq]
  exact c1 .nil srcE R w.derivation Δ

/-- `ModTr` from `C2o` and a witness. -/
theorem modTr (c2 : C2o) (w : ModWitness) : ModTr := by
  show Tr srcE.eraseSkip prog
  rw [← w.image_eq]
  exact c2 .nil _ _ srcE R w.derivation

/-- `ModBack` from `C2Ro` and a witness. -/
theorem modBack (c2r : C2Ro) (w : ModWitness) : ModBack := by
  show Eqv (back prog) srcE.eraseSkip.down
  rw [← w.image_eq]
  exact c2r .nil _ _ srcE R w.derivation

/-- `ModSafe` from `C3o` and a witness. -/
theorem modSafe (c3 : C3o) (w : ModWitness) : ModSafe := by
  show SafeImage prog (R : GTy []).erase
  rw [← w.image_eq]
  exact c3 srcE R w.derivation

end CovOpen.Module

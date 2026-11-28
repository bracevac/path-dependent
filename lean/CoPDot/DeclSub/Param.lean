import DeclSub.Include

/-!
# A parameter interface, after substitution (GDOT-43, new)

```text
F  =  ∀(u : ⊤) ⊤

let o = ν(z : {A : F..F}) {A = F} in             tree  A : F..F
let f = λ(u : ⊤). u in
let h = λ(x : {A : ⊥..F}). λ(y : x.A). y x in
let k = h o in
k f
```

**The body of `h`** (`hBody`) types the call `y x` by reading the type member of the parameter
through its declared interface: `y : x.A <: F`, by `subtyp_sel1` at the variable rule for `x`.

**The argument `o` has that interface by a change of bounds** (`dArgP`, `dArgC`): its own
declaration is `{A : F..F}`, read precisely or by the claim of its tree, and the lower bound is
changed from `F` to `⊥` by `subtyp_typ subtyp_bot subtyp_refl`.

**The stores are built chronologically** from the allocation premises: `store4a` of GDOT-42 for
`o` with its checked tree, then `f`, then `h` with `hBody` (`stP2`, `stP3`).

**The first application `h o`** is typed by `hoP`.  The accepted substitution theorem, at the
argument derivation and at the body of `h`, gives the typing of the function value
`λ(y : o.A). y o` (`kTyP := gsubst_tm dArgP (hBody …)`), and the accepted inversion of a value
typing gives the premise of its introduction (`kBodyP := (valInv kTyP).2.1`), which is the entry
of `k` in the next store (`stP4`).

**The second application `k f`** is typed by `contP`, with `f : F <: o.A` by the lower bound of
the precise declaration.  The accepted substitution theorem again, at the body of `k` weakened
past `k` (as `storeOK` does) and at the argument derivation of `f`, gives the typing of the
last call (`foP := gsubst_tm fArg kBody4`).

**The derivation that substitution produced** (`foP_shape`).  `foP` is, by computation:

```text
f o : ⊤      by      f : F  <:  o.A        (lower bound, precise declaration of o)
                     o.A  <:  F            subtyp_sel1 at   ty_sub (o : {A : F..F}) (subtyp_typ subtyp_bot subtyp_refl)
```

The declaration premise of its upper projection is the argument derivation of the first call:
`ty_sub` with `subtyp_typ`.  So `foP` **is in the class of this project** (`foP_dcl`) **and not
in the class of GDOT-42** (`foP_not_sel`).  This compares derivations.  It does not say that
the term `f o` has no typing in the older class.

**The last reduct, from the store** (`fo_from_store`): `dcl_app_typed` at `foP` and the lookup
of `f` types `o : ⊤`.  `fo_body` is the body of `f` at the function type that `foP` gives it.

**The same with the claim rule as the base** (`dArgC`, `foC`, `foC_shape`, `foC_dcl`,
`foC_not_sel`, `foC_from_store`): the interface of `o` is obtained from `ty_claim` and the same
change of bounds, and `f : F <: o.A` by the claimed lower bound.

**A chain of two subsumptions** (`dChain4`, `chain2_from_store`): `{A : F..F}`, then
`{A : ⊥..F}`, then `{A : ⊥..∀(x : μ(z.{A : F..F})) ⊤}`, the second step changing the upper
bound by the function rule; `f` is called at that upper bound with the argument `o`.

**The program is typed** (`prog_ty`) **and runs to `o`** (`prog_trace`), through the three
applications in the pinned reduction.  The stores are what the accepted extension lemma
`letVal` computes from its derivation (`stores_from_prog`, `stP4_from_let`).

No closure of a class under substitution is claimed: these are the derivations of one program.
-/

namespace DeclSub

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl LStep Lookups Red Reds Step)
open SealSource
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore
open PreciseSel

/-! ## The program -/

/-- The parameter interface `{A : ⊥..F}`. -/
abbrev TI {t : Sig} : Ty t := .rcd (.typ mA4 .bot TopFun)
/-- `x.A`, under the parameter `x`. -/
abbrev xA {t : Sig} : Ty (t,x) := .sel (.var .here) mA4
/-- `y x`. -/
abbrev yx {t : Sig} : Tm ((t,x),x) := .app (.var .here) (.var (.there .here))
/-- `λ(y : x.A). y x`. -/
abbrev innerLam {t : Sig} : Tm (t,x) := .val (.lam xA yx)
/-- `λ(x : {A : ⊥..F}). λ(y : x.A). y x`. -/
abbrev hLam {t : Sig} : Val t := .lam TI innerLam
/-- `∀(x : {A : ⊥..F}) ∀(y : x.A) ⊤`. -/
abbrev Th3 {t : Sig} : Ty t := .all TI (.all xA .top)

/-- **The body of `h`**: `y : x.A <: F` by the upper bound of the declared interface of `x`,
and the call `y x`. -/
def hBody {t : Sig} (G : Ctx t) (Δ : SCl t) : GTy (G.cons TI) Δ.lift innerLam (.all xA .top) :=
  .ty_all_intro
    (.ty_all_elim (S := .top) (T := .top)
      (.ty_sub (.ty_var rfl)
        (.subtyp_sel1 (p := .var (.there .here)) (A := mA4) (S := .bot) (T := TopFun)
          (.ty_var rfl)))
      (.ty_sub (.ty_var rfl) .subtyp_top))

/-! ## The stores before the first application -/

/-- `o ↦ …, f ↦ λ(u : ⊤). u`. -/
abbrev γP2 : Store ((([] : Sig),x),x) := γ4a.cons idLam
abbrev GP2 : Ctx ((([] : Sig),x),x) := G4a.cons TopFun
abbrev ΔP2 : SCl ((([] : Sig),x),x) := Δ4a.lift

def stP2 : GStoreTy γP2 GP2 ΔP2 := .lam store4a (.ty_var rfl)

/-- `o ↦ …, f ↦ …, h ↦ λ(x : {A : ⊥..F}). λ(y : x.A). y x`. -/
abbrev γP3 : Store (((([] : Sig),x),x),x) := γP2.cons hLam
abbrev GP3 : Ctx (((([] : Sig),x),x),x) := GP2.cons Th3
abbrev ΔP3 : SCl (((([] : Sig),x),x),x) := ΔP2.lift

/-- **The store before the first application.** -/
def stP3 : GStoreTy γP3 GP3 ΔP3 := .lam stP2 (hBody GP2 ΔP2)

theorem stP3_plain : stP3.plain := ⟨trivial, trivial⟩

theorem stP3_root : stP3.rootTrees := ⟨trivial, trivial⟩

theorem stP3_j : stP3.jtrees := ⟨trivial, treeA4_j⟩

/-- `o`, `f`, `h` in that scope. -/
abbrev o3 : Path (((([] : Sig),x),x),x) := .var (.there (.there .here))
abbrev f3 : Path (((([] : Sig),x),x),x) := .var (.there .here)
abbrev h3 : Path (((([] : Sig),x),x),x) := .var .here

/-! ## The argument at the parameter interface -/

/-- `o : {A : F..F}`, read precisely. -/
def oDecl3 : GTy GP3 ΔP3 (.path o3) TA4 := .ty_rec_elim (T := TA4) (.ty_var rfl)

/-- **`o : {A : ⊥..F}`, from the precise reading**: the lower bound changed from `F` to `⊥`. -/
def dArgP : GTy GP3 ΔP3 (.path o3) TI := .ty_sub oDecl3 (.subtyp_typ .subtyp_bot .subtyp_refl)

/-- The claim of `o`. -/
theorem o3_claim : ΔP3 o3 mA4 = some (TopFun, TopFun) := rfl

/-- **`o : {A : ⊥..F}`, from the claim rule**, by the same change of bounds. -/
def dArgC : GTy GP3 ΔP3 (.path o3) TI :=
  .ty_sub (.ty_claim o3_claim) (.subtyp_typ .subtyp_bot .subtyp_refl)

/-! ## The first application -/

/-- `λ(y : o.A). y o`. -/
abbrev kLam : Val (((([] : Sig),x),x),x) :=
  .lam (.sel o3 mA4) (.app (.var .here) (.var (.there (.there (.there .here)))))

/-- **`h o`**, at the dependent result type. -/
def hoP : GTy GP3 ΔP3 (.app h3 o3) (.all (.sel o3 mA4) .top) :=
  .ty_all_elim (S := TI) (T := .all xA .top) (.ty_var rfl) dArgP

/-- The same with the claim-typed argument. -/
def hoC : GTy GP3 ΔP3 (.app h3 o3) (.all (.sel o3 mA4) .top) :=
  .ty_all_elim (S := TI) (T := .all xA .top) (.ty_var rfl) dArgC

/-- The lookup of `h`. -/
theorem h3_lookups : Lookups γP3 (.defp h3) (.defv hLam) := Lookups.single .lookup_var

/-- **The reduct of `h o`, from the store**: the function value `λ(y : o.A). y o` at the type of
the call. -/
theorem ho_from_store : Nonempty (GTy GP3 ΔP3 (.val kLam) (.all (.sel o3 mA4) .top)) :=
  dcl_app_typed stP3 stP3_plain stP3_root stP3_j hoP trivial h3_lookups

/-- **The typing of that function value by the accepted substitution theorem**, at the
argument derivation and the body of `h`. -/
def kTyP : GTy GP3 ΔP3 (.val kLam) (.all (.sel o3 mA4) .top) := gsubst_tm dArgP (hBody GP3 ΔP3)

def kTyC : GTy GP3 ΔP3 (.val kLam) (.all (.sel o3 mA4) .top) := gsubst_tm dArgC (hBody GP3 ΔP3)

/-- **The premise of its introduction**: the body of `k` under its parameter. -/
def kBodyP :
    GTy (GP3.cons (.sel o3 mA4)) ΔP3.lift
      (.app (.var .here) (.var (.there (.there (.there .here))))) .top :=
  (valInv kTyP).2.1

def kBodyC :
    GTy (GP3.cons (.sel o3 mA4)) ΔP3.lift
      (.app (.var .here) (.var (.there (.there (.there .here))))) .top :=
  (valInv kTyC).2.1

/-! ## The store after the allocation of `k`, and the second application -/

abbrev γP4 : Store ((((([] : Sig),x),x),x),x) := γP3.cons kLam
abbrev GP4 : Ctx ((((([] : Sig),x),x),x),x) := GP3.cons (.all (.sel o3 mA4) .top)
abbrev ΔP4 : SCl ((((([] : Sig),x),x),x),x) := ΔP3.lift

/-- **The store after the allocation of `k`**: its entry is the body that substitution typed. -/
def stP4 : GStoreTy γP4 GP4 ΔP4 := .lam stP3 kBodyP

def stC4 : GStoreTy γP4 GP4 ΔP4 := .lam stP3 kBodyC

theorem stP4_plain : stP4.plain := stP3_plain

theorem stP4_root : stP4.rootTrees := stP3_root

theorem stP4_j : stP4.jtrees := stP3_j

theorem stC4_plain : stC4.plain := stP3_plain

theorem stC4_root : stC4.rootTrees := stP3_root

theorem stC4_j : stC4.jtrees := stP3_j

/-- `o`, `f`, `k` in that scope. -/
abbrev o4 : Path ((((([] : Sig),x),x),x),x) := .var (.there (.there (.there .here)))
abbrev f4' : Path ((((([] : Sig),x),x),x),x) := .var (.there (.there .here))
abbrev k4 : Path ((((([] : Sig),x),x),x),x) := .var .here

/-- `o : {A : F..F}`, read precisely. -/
def oDecl4 : GTy GP4 ΔP4 (.path o4) TA4 := .ty_rec_elim (T := TA4) (.ty_var rfl)

/-- The claim of `o`. -/
theorem o4_claim : ΔP4 o4 mA4 = some (TopFun, TopFun) := rfl

/-- **`f : F <: o.A`**, by the lower bound of the precise declaration of `o`. -/
def fArg : GTy GP4 ΔP4 (.path f4') (.sel o4 mA4) := .ty_sub (.ty_var rfl) (.subtyp_sel2 oDecl4)

/-- The same by the claimed lower bound. -/
def fArgC : GTy GP4 ΔP4 (.path f4') (.sel o4 mA4) :=
  .ty_sub (.ty_var rfl) (.subtyp_sel2 (.ty_claim o4_claim))

/-- **`k f`.** -/
def contP : GTy GP4 ΔP4 (.app k4 f4') .top :=
  .ty_all_elim (S := .sel o4 mA4) (T := .top) (.ty_var rfl) fArg

def contC : GTy GP4 ΔP4 (.app k4 f4') .top :=
  .ty_all_elim (S := .sel o4 mA4) (T := .top) (.ty_var rfl) fArgC

/-- The lookup of `k`. -/
theorem k4_lookups :
    Lookups γP4 (.defp k4)
      (.defv (.lam (.sel o4 mA4)
        (.app (.var .here) (.var (.there (.there (.there (.there .here)))))))) :=
  Lookups.single .lookup_var

/-- **The reduct of `k f`, from the store**: the call `f o`. -/
theorem kf_from_store : Nonempty (GTy GP4 ΔP4 (.app f4' o4) .top) :=
  dcl_app_typed stP4 stP4_plain stP4_root stP4_j contP trivial k4_lookups

/-! ## The derivation of the last call that substitution produces -/

/-- The body of `k` in the store after its allocation: weakened past `k`, under its parameter,
as `storeOK` weakens an entry. -/
def kBody4 :
    GTy (GP4.cons (.sel o4 mA4)) ΔP4.lift
      (.app (.var .here) (.var (.there (.there (.there (.there .here)))))) .top :=
  gweakenUnder (.all (.sel o3 mA4) .top) (fun _ _ => none) kBodyP

def kBodyC4 :
    GTy (GP4.cons (.sel o4 mA4)) ΔP4.lift
      (.app (.var .here) (.var (.there (.there (.there (.there .here)))))) .top :=
  gweakenUnder (.all (.sel o3 mA4) .top) (fun _ _ => none) kBodyC

/-- **The typing of `f o` by the accepted substitution theorem**, at the argument derivation of
`f` and the body of `k`. -/
def foP : GTy GP4 ΔP4 (.app f4' o4) .top := gsubst_tm fArg kBody4

def foC : GTy GP4 ΔP4 (.app f4' o4) .top := gsubst_tm fArgC kBodyC4

/-- `o : {A : ⊥..F}` in the last store: the argument derivation of the first call. -/
def dArg4 : GTy GP4 ΔP4 (.path o4) TI := .ty_sub oDecl4 (.subtyp_typ .subtyp_bot .subtyp_refl)

def dArgC4 : GTy GP4 ΔP4 (.path o4) TI :=
  .ty_sub (.ty_claim o4_claim) (.subtyp_typ .subtyp_bot .subtyp_refl)

/-- The typing of the function path `f` in the last call: into `o.A` by the lower bound, out of
it by the upper bound of the subsumed declaration. -/
def foFun : GTy GP4 ΔP4 (.path f4') TopFun := .ty_sub fArg (.subtyp_sel1 dArg4)

def foFunC : GTy GP4 ΔP4 (.path f4') TopFun := .ty_sub fArgC (.subtyp_sel1 dArgC4)

/-- The derivation written out. -/
def foExpected : GTy GP4 ΔP4 (.app f4' o4) .top :=
  .ty_all_elim (S := .top) (T := .top) foFun (.ty_sub dArg4 .subtyp_top)

def foCExpected : GTy GP4 ΔP4 (.app f4' o4) .top :=
  .ty_all_elim (S := .top) (T := .top) foFunC (.ty_sub dArgC4 .subtyp_top)

/-- **The derivation that substitution produced is this one.**  By computation. -/
theorem foP_shape : foP = foExpected := rfl

theorem foC_shape : foC = foCExpected := rfl

/-! ## The class of that derivation -/

/-- The declaration of `o` is read precisely. -/
theorem oDecl4_decl : declOK oDecl4 := precTy_var

/-- **The subsumed declaration of `o` is a declaration derivation in the class**: a precise
reading under one comparison of declarations, `⊥ <: F` and `F <: F`. -/
theorem dArg4_decl : declOK dArg4 := Or.inr ⟨oDecl4_decl, trivial, trivial⟩

/-- The same from the claim rule. -/
theorem dArgC4_decl : declOK dArgC4 := Or.inr ⟨trivial, trivial, trivial⟩

theorem foFun_dcl : dclTy foFun := ⟨⟨trivial, oDecl4_decl⟩, dArg4_decl⟩

theorem foFunC_dcl : dclTy foFunC := ⟨⟨trivial, trivial⟩, dArgC4_decl⟩

/-- **The derivation that substitution produced is in the class of this project.** -/
theorem foP_dcl : dclApp foP := foP_shape ▸ foFun_dcl

theorem foC_dcl : dclApp foC := foC_shape ▸ foFunC_dcl

/-- The subsumed declaration is not a precise reading and not the claim rule. -/
theorem dArg4_not_base : ¬ (precTy dArg4 ∨ gisClaim dArg4) :=
  fun h => h.elim (fun hp => (precTy_sub.mp hp).2.elim) (fun hc => hc.elim)

theorem dArgC4_not_base : ¬ (precTy dArgC4 ∨ gisClaim dArgC4) :=
  fun h => h.elim (fun hp => (precTy_sub.mp hp).2.elim) (fun hc => hc.elim)

/-- **It is not in the class of GDOT-42**: the declaration premise of its upper projection is
`ty_sub` with `subtyp_typ`. -/
theorem foP_not_sel : ¬ selApp foP := foP_shape ▸ (fun h => dArg4_not_base h.2)

theorem foC_not_sel : ¬ selApp foC := foC_shape ▸ (fun h => dArgC4_not_base h.2)

/-! ## The last application, from the store -/

/-- The lookup of `f`. -/
theorem f4_lookups' : Lookups γP4 (.defp f4') (.defv idLam) := Lookups.single .lookup_var

/-- **The body of `f` at the function type that the substituted derivation gives it**: through
the two bounds of the subsumed declaration of `o`. -/
theorem fo_body : Nonempty (GTy (GP4.cons .top) ΔP4.lift (.path (.var .here)) .top) :=
  dcl_canon (storeFacts stP4 stP4_plain stP4_root stP4_j) foFun foFun_dcl f4_lookups'

/-- **The reduct of the last call `f o`, from the store, at the derivation that substitution
produced**: `o : ⊤`. -/
theorem fo_from_store : Nonempty (GTy GP4 ΔP4 (.path o4) .top) :=
  dcl_app_typed stP4 stP4_plain stP4_root stP4_j foP foP_dcl f4_lookups'

/-- The same along the claim rule, in the store whose entry of `k` comes from the claim-typed
argument. -/
theorem foC_from_store : Nonempty (GTy GP4 ΔP4 (.path o4) .top) :=
  dcl_app_typed stC4 stC4_plain stC4_root stC4_j foC foC_dcl f4_lookups'

/-! ## A chain of two subsumptions -/

/-- `∀(x : μ(z.{A : F..F})) ⊤`: `F` at the smaller parameter type of `o`. -/
abbrev FO {t : Sig} : Ty t := .all (.mu TA4) .top

/-- **`o : {A : ⊥..∀(x : μ(z.{A : F..F})) ⊤}`, by two comparisons of declarations**: the lower
bound from `F` to `⊥`, then the upper bound from `F` to a function type with a smaller
parameter type. -/
def dChain4 : GTy GP4 ΔP4 (.path o4) (.rcd (.typ mA4 .bot FO)) :=
  .ty_sub dArg4 (.subtyp_typ .subtyp_refl (.subtyp_all .subtyp_top .subtyp_top))

theorem dChain4_decl : declOK dChain4 := Or.inr ⟨dArg4_decl, trivial, trivial⟩

/-- `f : F <: o.A <: ∀(x : μ(z.{A : F..F})) ⊤`. -/
def chainFun4 : GTy GP4 ΔP4 (.path f4') FO := .ty_sub fArg (.subtyp_sel1 dChain4)

theorem chainFun4_dcl : dclTy chainFun4 := ⟨⟨trivial, oDecl4_decl⟩, dChain4_decl⟩

/-- The call `f o` at that function type; `o` is at its own type. -/
def chainCall4 : GTy GP4 ΔP4 (.app f4' o4) .top :=
  .ty_all_elim (S := .mu TA4) (T := .top) chainFun4 (.ty_var rfl)

/-- **The reduct of the call through the chain of two subsumptions, from the store.** -/
theorem chain2_from_store : Nonempty (GTy GP4 ΔP4 (.path o4) .top) :=
  dcl_app_typed stP4 stP4_plain stP4_root stP4_j chainCall4 chainFun4_dcl f4_lookups'

/-! ## The program -/

/-- The program. -/
abbrev prog : Tm ([] : Sig) :=
  .lett (.val (.new TA4 dA4))
    (.lett (.val idLam) (.lett (.val hLam) (.lett (.app h3 o3) (.app k4 f4'))))

/-- **The program is typed**, with the tree of `o` at its allocation, `h` by `hBody`, the first
application by `hoP` and the second by `contP`. -/
def prog_ty : GTy Ctx.nil SCl.empty prog .top :=
  .ty_let_tree IA4 (.ty_defs_one .ty_def_typ) treeA4
    (.ty_let (T := TopFun) (U := .top) (.ty_all_intro (.ty_var rfl))
      (.ty_let (T := Th3) (U := .top) (.ty_all_intro (hBody GP2 ΔP2))
        (.ty_let (U := .top) hoP contP)))

/-- **The program runs to `o`**: three allocations, the application `h o` under the `let`, the
allocation of `k`, the application `k f`, the application `f o`. -/
theorem prog_trace :
    Reds ⟨([] : Sig), Store.nil, prog⟩ ⟨((((([] : Sig),x),x),x),x), γP4, .path o4⟩ :=
  .step ⟨_, .red_let_val⟩
    (.step ⟨_, .red_let_val⟩
      (.step ⟨_, .red_let_val⟩
        (.step ⟨_, .red_let_tgt (.red_app h3_lookups)⟩
          (.step ⟨_, .red_let_val⟩
            (.step ⟨_, .red_app k4_lookups⟩ (.step ⟨_, .red_app f4_lookups'⟩ .refl))))))

/-! ## The stores, from the derivation of the program -/

/-- The extension lemma at the first, the second and the third `let` of the program. -/
def lvO : LetVal Store.nil Ctx.nil SCl.empty (.new TA4 dA4)
    (.lett (.val idLam) (.lett (.val hLam) (.lett (.app h3 o3) (.app k4 f4')))) .top :=
  letVal GStoreTy.nil prog_ty

def lvF := letVal lvO.store lvO.cont

def lvH := letVal lvF.store lvF.cont

/-- **The three stores before the first application are what the accepted extension lemma
computes from the derivation of the program.** -/
theorem stores_from_prog : lvO.store = store4a ∧ lvF.store = stP2 ∧ lvH.store = stP3 :=
  ⟨rfl, rfl, rfl⟩

/-- **The store after the allocation of `k` is what the extension lemma computes** from the
typing of `let k = λ(y : o.A). y o in k f` whose initializer is typed by substitution. -/
theorem stP4_from_let : (letVal stP3 (.ty_let (U := .top) kTyP contP)).store = stP4 := rfl

end DeclSub

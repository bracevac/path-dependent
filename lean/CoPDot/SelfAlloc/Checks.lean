import RuleAudit.Limits
import RelBounds.Narrow
import SelfAlloc.Transport

/-!
# The transport, exercised (GDOT-27, new)

Instances of `SelfAlloc/Transport.lean`.  Each has a comparison derived **under a precise self**
and transported to the allocation variable; four of them go on to type a literal by `pack_self`.

* **The self-reading comparison of GDOT-26.**  `selfread_alloc`: the accepted `selfread_premise`,
  `T1 <: T2` under `z :ˢ T1` where `⊤ <: z.A` is read from the self, transported to the context
  `x : μ(z. T1)`.  `selfread_transported`: that, together with the accepted result that
  `μ(z. T1) <: μ(z. T2)` has no derivation in the empty context.  The transport changes a context;
  it does not make the recursive subtyping derivable, and it types no literal at `T1`, for which
  there is no definitions derivation here.
* **The Boolean module.**  `bool_body_self`: its body comparison under its precise self, where
  `IFT <: b.Boolean` is read from the self.  `bool_via_self`: the accepted literal `boolVal` at
  its accepted public type `BoolT`, by `pack_self`, with the accepted definitions `bool_defs`.
* **Beneath a function binder.**  `fun_premise`: `F1 <: F2` under the self, where the codomain
  `⊤ <: z.A` is compared under the parameter and reads the self one binder up.  `fun_alloc`: its
  transport.  `fun_lit`: the literal `ν(z : F1) {A = ⊤; f = λ(x : ⊤). x}` at
  `μ(z. {f : ∀(x : ⊤) z.A})`.  `changed_at_depth`: under the parameter the two contexts give the
  changed variable different types, the weakened body and the twice weakened recursive type.
* **Beneath a recursive binder, in avoiding mode.**  `rec_inner`: `W1 <: W2` in avoiding mode
  under the outer self `z`, the inner self `w` (avoided) and a parameter: `z.A` is read from the
  outer self, two binders up, which the mode may read.  `rec_premise`, `rec_alloc`.  `rec_lit`:
  the literal with a stored literal, at `μ(z. {g : μ(w. {f : ∀(x : ⊤) z.A})})`.  The avoidance
  sets are `Av.none.self` under `w` and its lift under the parameter (`rec_modes`).
* **A claim environment that is not empty.**  `Δc`: one claim, at the changed variable.
  `claim_premise`, `claim_alloc`: a comparison that reads the self and fetches the claim.
  `claim_avoiding`, `claim_avoiding_alloc`: the same in avoiding mode with the variable readable.
  `claim_self_avoided`, `claim_self_avoided_alloc`: **with the changed variable avoided**, a
  comparison that fetches the claim and reads no variable.
* `pack_self_path`: the literal rule with a path-typing premise under the self.
-/

namespace SelfAlloc

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit (T1 T2 lA lf selfread_premise selfread_conclusion_refuted pack_path)
open ListIface (BoolImplC BoolC BoolT boolVal bool_defs IFT LBool)
open RelBounds.Narrow (oneClaim oneClaim_at)

/-! ## The literal rule with a path-typing premise -/

/-- A literal at `μ(z. V)`, from its self at `V`, by ordinary path typing under the precise
self. -/
def pack_self_path {s : Sig} {G : Ctx s} {Δ : SCl s} {T V : Ty (s,x)} {ds : Defs (s,x)}
    (hd : SDefs (G.consSelf T) Δ.lift (.var .here) ds T)
    (hp : STy (G.consSelf T) Δ.lift (.path (.var .here)) V) :
    STy G Δ (.val (.new T ds)) (.mu V) :=
  pack_path hd (self_to_alloc_path hp)

/-! ## The self-reading comparison of GDOT-26 -/

/-- **`T1 <: T2` at the allocation variable**, transported from the comparison under the self. -/
def selfread_alloc :
    SSub (Ctx.nil.cons (.mu (T1 (t := [])))) SCl.empty.lift (T1 (t := [])) T2 :=
  self_to_alloc_sub selfread_premise

/-- The comparison holds at the allocation variable, and the recursive types are still not
comparable in the empty context. -/
theorem selfread_transported :
    Nonempty (SSub (Ctx.nil.cons (.mu (T1 (t := [])))) SCl.empty.lift (T1 (t := [])) T2) ∧
      ¬ Nonempty (SSub .nil SCl.empty (.mu (T1 (t := []))) (.mu T2)) :=
  ⟨⟨selfread_alloc⟩, selfread_conclusion_refuted⟩

variable {s : Sig}

/-! ## The Boolean module -/

/-- **The body comparison of the Boolean module under its precise self**: `IFT <: b.Boolean` is
read from the self. -/
def bool_body_self (G : Ctx s) (Δ : SCl (s,x)) : SSub (G.consSelf BoolImplC) Δ BoolImplC BoolC :=
  have hB : STy (G.consSelf BoolImplC) Δ (.path (.var .here)) (.rcd (.typ LBool IFT IFT)) :=
    .ty_sub (.ty_var rfl) (.subtyp_trans .subtyp_and11 .subtyp_and11)
  have hsel : SSub (G.consSelf BoolImplC) Δ IFT (.sel (.var .here) LBool) := .subtyp_sel2 hB
  .subtyp_and2
    (.subtyp_and2
      (.subtyp_trans .subtyp_and11
        (.subtyp_trans .subtyp_and11 (.subtyp_typ .subtyp_bot .subtyp_refl)))
      (.subtyp_trans .subtyp_and11 (.subtyp_trans .subtyp_and12 (.subtyp_fld hsel))))
    (.subtyp_trans .subtyp_and12 (.subtyp_fld hsel))

/-- **The Boolean module at its interface, from the comparison under its self.**  The literal,
its annotation and its definitions are the accepted ones. -/
def bool_via_self (G : Ctx s) (Δ : SCl s) : STy G Δ (.val boolVal) BoolT :=
  pack_self (bool_defs _ _) (bool_body_self G _)

/-! ## Beneath a function binder -/

abbrev lg : Label := .trm 1
abbrev lB : Label := .typ 1

/-- `{A : ⊤..⊤} ∧ {f : ∀(x : ⊤) ⊤}`, under the self. -/
abbrev F1 {t : Sig} : Ty (t,x) :=
  .and (.rcd (.typ lA .top .top)) (.rcd (.trm lf (.all .top .top)))

/-- `{f : ∀(x : ⊤) z.A}`, under the self `z`. -/
abbrev F2 {t : Sig} : Ty (t,x) := .rcd (.trm lf (.all .top (.sel (.var (.there .here)) lA)))

/-- `{ A = ⊤; f = λ(x : ⊤). x }`. -/
abbrev fDefs {t : Sig} : Defs (t,x) :=
  .cons (.cons .nil (.typ lA .top)) (.trm lf (.defv (.lam .top (.path (.var .here)))))

def f_defs (G : Ctx (s,x)) (Δ : SCl (s,x)) : SDefs G Δ (.var .here) fDefs F1 :=
  .ty_defs_cons (.ty_defs_one .ty_def_typ) (.ty_def_all (.ty_all_intro (.ty_var rfl))) rfl

/-- **Under the self: `F1 <: F2`**; under the parameter, `⊤ <: z.A` is read from the self, which
is one binder up. -/
def fun_premise (G : Ctx s) (Δ : SCl (s,x)) : SSub (G.consSelf F1) Δ F1 F2 :=
  .subtyp_trans .subtyp_and12
    (.subtyp_fld
      (.subtyp_all .subtyp_refl
        (.subtyp_sel2 (.ty_sub (.ty_var (x := .there .here) rfl) .subtyp_and11))))

/-- Its transport: the changed entry is one binder up in the function case. -/
def fun_alloc (G : Ctx s) (Δ : SCl (s,x)) : SSub (G.cons (.mu F1)) Δ F1 F2 :=
  self_to_alloc_sub (fun_premise G Δ)

/-- **The literal at `μ(z. {f : ∀(x : ⊤) z.A})`.** -/
def fun_lit (G : Ctx s) (Δ : SCl s) : STy G Δ (.val (.new F1 fDefs)) (.mu F2) :=
  pack_self (f_defs _ _) (fun_premise G _)

/-- Under one more binder the changed variable has, on the left, the weakened body and, on the
right, the twice weakened recursive type. -/
theorem changed_at_depth (G : Ctx s) (T S : Ty (s,x)) :
    ((G.consSelf T).cons S).lookup (.there .here) = T.weaken ∧
      ((G.cons (.mu T)).cons S).lookup (.there .here) = (Ty.mu T).weaken.weaken :=
  ⟨rfl, rfl⟩

/-! ## Beneath a recursive binder, in avoiding mode -/

/-- `{f : ∀(x : ⊤) ⊤}`, under the outer self `z` and the inner self `w`. -/
abbrev W1 {t : Sig} : Ty ((t,x),x) := .rcd (.trm lf (.all .top .top))

/-- `{f : ∀(x : ⊤) z.A}`, under `z` and `w`. -/
abbrev W2 {t : Sig} : Ty ((t,x),x) :=
  .rcd (.trm lf (.all .top (.sel (.var (.there (.there .here))) lA)))

/-- `{A : ⊤..⊤} ∧ {g : μ(w. {f : ∀(x : ⊤) ⊤})}`, under `z`. -/
abbrev R1 {t : Sig} : Ty (t,x) := .and (.rcd (.typ lA .top .top)) (.rcd (.trm lg (.mu W1)))

/-- `{g : μ(w. {f : ∀(x : ⊤) z.A})}`, under `z`. -/
abbrev R2 {t : Sig} : Ty (t,x) := .rcd (.trm lg (.mu W2))

/-- The avoidance sets of the comparison: under `w` the inner self is avoided and the outer self
is not; under the parameter the outer self, two binders up, is still readable. -/
theorem rec_modes :
    (Av.none (s := (s,x))).self .here = true ∧
      (Av.none (s := (s,x))).self (.there .here) = false ∧
      ((Av.none (s := (s,x))).self).lift (.there (.there .here)) = false :=
  ⟨rfl, rfl, rfl⟩

/-- **In avoiding mode, under `z`, `w` and a parameter**: `W1 <: W2`; `⊤ <: z.A` is read from the
outer self.  The inner self is avoided. -/
def rec_inner (G : Ctx s) (Δ : SCl ((s,x),x)) :
    NSub ((G.consSelf R1).consSelf W1) Δ Av.none.self W1 W2 :=
  .fld (.all .refl (.sel2 (.sub (.var (x := .there (.there .here)) rfl rfl) .and11)))

/-- **Under the self: `R1 <: R2`**, through the rule for recursive types. -/
def rec_premise (G : Ctx s) (Δ : SCl (s,x)) : SSub (G.consSelf R1) Δ R1 R2 :=
  .subtyp_trans .subtyp_and12 (.subtyp_fld (.subtyp_mu (rec_inner G _)))

/-- Its transport: the changed entry is read in avoiding mode two binders up. -/
def rec_alloc (G : Ctx s) (Δ : SCl (s,x)) : SSub (G.cons (.mu R1)) Δ R1 R2 :=
  self_to_alloc_sub (rec_premise G Δ)

/-- `{ A = ⊤; g = ν(w : W1) { f = λ(x : ⊤). x } }`. -/
abbrev rDefs {t : Sig} : Defs (t,x) :=
  .cons (.cons .nil (.typ lA .top))
    (.trm lg (.defv (.new W1 (.cons .nil (.trm lf (.defv (.lam .top (.path (.var .here)))))))))

def r_defs (G : Ctx (s,x)) (Δ : SCl (s,x)) : SDefs G Δ (.var .here) rDefs R1 :=
  .ty_defs_cons (.ty_defs_one .ty_def_typ)
    (.ty_def_new_fresh rfl (.ty_defs_one (.ty_def_all (.ty_all_intro (.ty_var rfl))))) rfl

/-- **The literal at `μ(z. {g : μ(w. {f : ∀(x : ⊤) z.A})})`.** -/
def rec_lit (G : Ctx s) (Δ : SCl s) : STy G Δ (.val (.new R1 rDefs)) (.mu R2) :=
  pack_self (r_defs _ _) (rec_premise G _)

/-! ## A claim environment that is not empty -/

/-- One claim, at the changed variable: `x.B : ⊤..⊤`. -/
abbrev Δc : SCl (s,x) := oneClaim (.var .here) lB (.top, .top)

theorem claim_present : (Δc (s := s)) (.var .here) lB = some (.top, .top) := oneClaim_at _ _ _

/-- `{f : z.A ∧ z.B}`, under the self. -/
abbrev T3 {t : Sig} : Ty (t,x) :=
  .rcd (.trm lf (.and (.sel (.var .here) lA) (.sel (.var .here) lB)))

/-- **Under the self, with the claim**: `T1 <: T3`; `⊤ <: z.A` is read from the self and
`⊤ <: z.B` is the claim. -/
def claim_premise (G : Ctx s) : SSub (G.consSelf T1) Δc T1 T3 :=
  .subtyp_trans .subtyp_and12
    (.subtyp_fld
      (.subtyp_and2 (.subtyp_sel2 (.ty_sub (.ty_var rfl) .subtyp_and11))
        (.subtyp_sel2 (.ty_claim claim_present))))

/-- Its transport, in the same claim environment. -/
def claim_alloc (G : Ctx s) : SSub (G.cons (.mu T1)) Δc T1 T3 :=
  self_to_alloc_sub (claim_premise G)

/-- The same in avoiding mode, with no variable avoided. -/
def claim_avoiding (G : Ctx s) : NSub (G.consSelf T1) Δc Av.none T1 T3 :=
  .trans .and12
    (.fld (.and2 (.sel2 (.sub (.var (x := .here) rfl rfl) .and11)) (.sel2 (.claim claim_present))))

def claim_avoiding_alloc (G : Ctx s) : NSub (G.cons (.mu T1)) Δc Av.none T1 T3 :=
  self_to_alloc_nsub (claim_avoiding G)

/-- **With the changed variable avoided**: the claim is fetched and no variable is read. -/
def claim_self_avoided (G : Ctx s) :
    NSub (G.consSelf T1) Δc Av.none.self .top (.sel (.var .here) lB) :=
  .sel2 (.claim claim_present)

def claim_self_avoided_alloc (G : Ctx s) :
    NSub (G.cons (.mu T1)) Δc Av.none.self .top (.sel (.var .here) lB) :=
  self_to_alloc_nsub (claim_self_avoided G)

end SelfAlloc

import OuterStore.Canon

/-!
# The stores of the closed caller, and calls through a field and an alias (GDOT-41, new)

**1. The stores of the accepted closed caller, from the empty store.**

```text
P  =  let o = vO in  let h = λ(x : {B : ⊤..⊤}). e_rev(x)  in  h o
```

* `store1 : Gs; Δs ⊢ γ1`: the entry of `o` is the pair of premises of the allocation rule in
  the accepted derivation `P_G`: the definitions `vO_gdefs` with the claims of the nonempty tree
  `IO`, and the justification `vO_tree`.  The context is the precise `o : O`; the claims are
  `o.B : ⊤..⊤`, the claims of `IO`.
* `store2 : Gh; Δh ⊢ γ2`: the entry of `h` is the typing of its body under its parameter, the
  premise of the introduction rule in `lam_G`.  No new claim.
* `stores_from_program`: **they are what the extension lemma computes from the derivation of
  `P`**: `letVal` at the outer `let` gives `γ1` with `O` and the claims of `IO`; `letVal` at
  the continuation it returns gives `γ2` with the function type `Th` and no claim; the typed
  store it returns is `store2`.
* `store2_plain`: the definitions of `vO` have no method.

**2. The call `h o`, by the general result** (`call_from_store`).  `app_typed` at `store2`, at
the accepted derivation `call_G` of the call at its precise dependent type, and at the accepted
lookup `h_lookups`.  The reduct is the accepted `reduct`, with the function binder, both methods
and all annotations.  Its typing comes from the entry of `h` in the store, through the lookup:
`body_G`, `red_by_gsubst` and `red_G` are not used.

**3. A method declared at `⊤`, called at a smaller parameter type, through a field and through
an alias** (`fieldCall_from_store`, `aliasCall_from_store`).

```text
γ3  =  a ↦ ν(z){A = ⊤},   m ↦ ν(z){id = λ(x : ⊤). x},   w ↦ ν(z){al = m}

m.id a       m.id  : ∀(x : ⊤) ⊤  <:  ∀(x : μ(z.{A : ⊤..⊤})) ⊤         γ3 ⊢ m.id ⤳ λ(x : ⊤). x
w.al.id a    w.al  : m.type,   m : {id : ∀(x : ⊤) ⊤}                    γ3 ⊢ w.al.id ⤳ m.id ⤳ λ(x : ⊤). x
```

Both function types are obtained by the function-subtyping rule from the declared type of the
method; the parameter type of the call is the precise type of `a`, which is not the annotation
`⊤` of the stored function.  The second lookup goes through the alias field.  Both reducts,
`a : ⊤`, are typed by the same `app_typed`.

**3b. A function type obtained through a claim** (`claimCall_from_store`).  In the store of the
closed caller after its first allocation, extended by `k ↦ λ(x : o.B). x`:

```text
k : ∀(x : o.B) o.B   <:   ∀(x : ⊤) ⊤          ⊤ <: o.B  by the claim  o.B : ⊤..⊤  of the tree IO
```

The comparison of the parameter types is a lower-bound injection **through the claim** that the
checked tree of `o` generated.  The visible parameter type `⊤` is not the annotation `o.B`.
The reduct `o : ⊤` is typed by `app_typed`: the stored body, typed under `x : o.B`, is narrowed
to `x : ⊤` by that comparison.

**4. A derivation outside the class, whose reduct is typed** (`detour`).

```text
γd  =  a ↦ ν(z){F = ∀(x : ⊤) ⊤},   f ↦ λ(x : ⊤). x

f : ∀(x : ⊤) ⊤   <:   a.F   <:   ∀(x : ⊤) ⊤          (lower bound of a.F, then its upper bound)
```

`detourCall` types `f a` with the function type of `f` sent into the type member `a.F` and
projected out again.  Its spine has an upper-bound projection, so it is **not in the class**,
and `app_typed` does not apply to it.  The reduct `a : ⊤` is typed all the same, and the same
call has the derivation `directCall` in the class.  So this is a derivation that the proved
method does not reach, not a failure of the application step.

**5. The interpretation is not preserved by the upper-bound projection** (`sel1_not_sem`).  In
the typed store `b ↦ ν(z){A = ⊥}` the comparison `b.A <: ⊥` is derivable by `subtyp_sel1`;
`b` satisfies the interpretation of `b.A`, which is `True`, and not that of `⊥`.  So the lemma
`sem_sub` **cannot be extended to that rule with this interpretation**.  This is a fact about
the interpretation `Sem`.  It refutes no typing of a reduct: no function value is involved.
-/

namespace OuterStore

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl LStep Lookups)
open SelfAlloc (lB)
open TermSubst (TB x4)
open SubstBoundary (TrrAt drrAt rev_lit)
open SealSource
open ReachSubst
open OpenedFragment
open OpenedRec
open OpenedSubst
open OpenedAlloc
open AllocSubst

/-! ## 1. The stores of the closed caller -/

/-- **The store after the first allocation**, from the premises of the allocation rule of
`P_G`: the tree `IO` and its claim `o.B : ⊤..⊤`. -/
def store1 : GStoreTy γ1 Gs Δs := GStoreTy.nil.allocTree IO (vO_gdefs _ _) vO_tree

/-- The body of the function under its parameter, as its introduction in `lam_G` types it. -/
def bodyH : GTy (Gs.cons TB) Δs.lift erevX (.mu (TrrAt x4)) :=
  ginc (incl (rev_lit Gs Δs.lift) trivial)

/-- **The store after the second allocation.**  No new claim. -/
def store2 : GStoreTy γ2 Gh Δh := .lam store1 bodyH

/-- The definitions of `vO` have no method: the store is plain. -/
theorem store2_plain : store2.plain := ⟨trivial, trivial⟩

/-- The extension lemma at the outer `let` of `P`. -/
def lvO : LetVal Store.nil Ctx.nil SCl.empty vO (.lett (.val lamV) callTm) .top :=
  letVal .nil P_G

/-- The extension lemma at the inner `let`, in the store and context that the first returns. -/
def lvH : LetVal γ1 (Ctx.nil.cons lvO.W) (SCl.empty.cons lvO.N) lamV callTm (Ty.top).weaken :=
  letVal lvO.store lvO.cont

/-- **The stores are what the extension lemma computes from the derivation of `P`**: the
declarations `O` and `Th`, the claims of `IO` and no claim, and the typed store `store2`. -/
theorem stores_from_program :
    lvO.W = OTy ∧ lvO.N = claims (IO (t := ([] : Sig))).flat ∧ lvH.W = Th ∧
      lvH.N = (fun _ _ => none) ∧ lvO.store = store1 ∧ lvH.store = store2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. The call `h o` -/

/-- The accepted derivation of the call is in the class: its function path is typed by the
variable rule. -/
theorem call_spine : spineApp call_G := trivial

/-- **The reduct of the call of the closed caller, from the store.**  The general result at
`store2`, the accepted derivation of the call at its precise type, and the accepted lookup. -/
theorem call_from_store : Nonempty (GTy Gh Δh reduct (.mu (TrrAt o5))) :=
  app_typed store2 store2_plain call_G call_spine h_lookups

/-- The canonical form of `h` at its precise type, from the store: the stored body under the
parameter type `{B : ⊤..⊤}`. -/
theorem h_canon :
    Nonempty (GTy (Gh.cons TB) Δh.lift
      (.val (.new (TrrAt (x4 (t := ((([] : Sig),x),x)))) (drrAt x4))) (.mu (TrrAt x4))) :=
  canon store2 store2_plain
    (.ty_var rfl : GTy Gh Δh (.path (.var .here)) (.all TB (.mu (TrrAt x4)))) trivial h_lookups

/-! ## 3. A method through a field and through an alias -/

/-- The type member of `a`. -/
abbrev mA : Label := .typ 7
/-- The method. -/
abbrev lid : Label := .trm 5
/-- The alias field. -/
abbrev lal : Label := .trm 6

/-- `{A : ⊤..⊤}`. -/
abbrev TAb {t : Sig} : Ty t := .rcd (.typ mA .top .top)
/-- `ν(z : {A : ⊤..⊤}) {A = ⊤}`. -/
abbrev vA {t : Sig} : Val t := .new TAb (.cons .nil (.typ mA .top))
/-- `∀(x : ⊤) ⊤`. -/
abbrev TopFun {t : Sig} : Ty t := .all .top .top
/-- `{id : ∀(x : ⊤) ⊤}`. -/
abbrev TMb {t : Sig} : Ty t := .rcd (.trm lid TopFun)
/-- `λ(x : ⊤). x`. -/
abbrev idLam {t : Sig} : Val t := .lam .top (.path (.var .here))
/-- `ν(z : {id : ∀(x : ⊤) ⊤}) {id = λ(x : ⊤). x}`. -/
abbrev vM {t : Sig} : Val t := .new TMb (.cons .nil (.trm lid (.defv idLam)))
/-- `{al : m.type}`, under the self of `w`; `m` is the variable below it. -/
abbrev TWb {t : Sig} : Ty ((t,x),x) := .rcd (.trm lal (.sngl (.var (.there .here))))
/-- `ν(z : {al : m.type}) {al = m}`. -/
abbrev vW {t : Sig} : Val (t,x) := .new TWb (.cons .nil (.trm lal (.defp (.var (.there .here)))))

/-- `a ↦ vA, m ↦ vM, w ↦ vW`. -/
abbrev γ3 : Store (((([] : Sig),x),x),x) := ((Store.nil.cons vA).cons vM).cons vW
/-- `a : μ(z.{A : ⊤..⊤}), m : μ(z.{id : ∀(x : ⊤) ⊤}), w : μ(z.{al : m.type})`. -/
abbrev G3 : Ctx (((([] : Sig),x),x),x) :=
  ((Ctx.nil.cons (.mu TAb)).cons (.mu TMb)).cons (.mu TWb)
/-- No claim. -/
abbrev Δ3 : SCl (((([] : Sig),x),x),x) := ((SCl.empty.lift).lift).lift

/-- **The store, by three ordinary allocations.**  The method is typed by its introduction
rule; the alias field by the typing of its path. -/
def store3 : GStoreTy γ3 G3 Δ3 :=
  ((GStoreTy.nil.newPlain (.ty_defs_one .ty_def_typ)).newPlain
    (.ty_defs_one (.ty_def_all (.ty_all_intro (.ty_var rfl))))).newPlain
      (.ty_defs_one (.ty_def_path (T := .mu TMb) (.ty_var rfl)))

theorem store3_plain : store3.plain := ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩

/-- `a`, `m`, `w` in the scope of the store. -/
abbrev pa : Path (((([] : Sig),x),x),x) := .var (.there (.there .here))
abbrev pm : Path (((([] : Sig),x),x),x) := .var (.there .here)
abbrev pw : Path (((([] : Sig),x),x),x) := .var .here

/-- `m : {id : ∀(x : ⊤) ⊤}`, by unfolding its recursive type. -/
def m_rcd : GTy G3 Δ3 (.path pm) TMb := .ty_rec_elim (T := TMb) (.ty_var rfl)

/-- The argument at the parameter type of the calls: the precise type of `a`. -/
def a_arg : GTy G3 Δ3 (.path pa) (.mu TAb) := .ty_var rfl

/-- The comparison of the declared function type with the function type of the calls:
the parameter type is smaller. -/
def funSub : GSub G3 Δ3 (TopFun) (.all (.mu TAb) .top) := .subtyp_all .subtyp_top .subtyp_top

/-- **The call through the field**: `m.id : ∀(x : ⊤) ⊤ <: ∀(x : μ(z.{A : ⊤..⊤})) ⊤`. -/
def fieldCall : GTy G3 Δ3 (.app (pm.sel lid) pa) .top :=
  .ty_all_elim (S := .mu TAb) (T := .top) (.ty_sub (.ty_new_elim m_rcd) funSub) a_arg

theorem fieldCall_spine : spineApp fieldCall := ⟨trivial, trivial⟩

/-- The lookup of `m.id`: the field of the literal at `m`, opened at `m`. -/
theorem m_id_step : LStep γ3 (.defp (pm.sel lid)) (.defv idLam) :=
  LStep.sel_v (T := TMb) (ds := .cons .nil (.trm lid (.defv idLam))) .lookup_var rfl rfl

/-- **The reduct of the call through the field, from the store**: `a : ⊤`. -/
theorem fieldCall_from_store : Nonempty (GTy G3 Δ3 (.path pa) .top) :=
  app_typed store3 store3_plain fieldCall fieldCall_spine (Lookups.single m_id_step)

/-- The body of the type of `w`, in the scope of the store: `{al : m.type}` under the self. -/
abbrev TWb3 : Ty ((((([] : Sig),x),x),x),x) :=
  .rcd (.trm lal (.sngl (.var (.there (.there .here)))))

/-- `w.al : m.type`, by unfolding the recursive type of `w`. -/
def w_al : GTy G3 Δ3 (.path (pw.sel lal)) (.sngl pm) :=
  .ty_new_elim (.ty_rec_elim (T := TWb3) (.ty_var rfl))

/-- **The call through the alias**: `w.al : m.type` and `m : {id : ∀(x : ⊤) ⊤}` give
`w.al : {id : ∀(x : ⊤) ⊤}`; then the field and the same comparison. -/
def aliasCall : GTy G3 Δ3 (.app ((pw.sel lal).sel lid) pa) .top :=
  .ty_all_elim (S := .mu TAb) (T := .top)
    (.ty_sub (.ty_new_elim (.ty_sngl w_al m_rcd)) funSub) a_arg

theorem aliasCall_spine : spineApp aliasCall := ⟨⟨trivial, trivial, trivial⟩, trivial⟩

/-- The lookup of `w.al`: the alias field of the literal at `w`. -/
theorem w_al_step : LStep γ3 (.defp (pw.sel lal)) (.defp pm) :=
  LStep.sel_v (T := TWb3) (ds := .cons .nil (.trm lal (.defp (.var (.there (.there .here))))))
    .lookup_var rfl rfl

/-- The lookup closure of `w.al.id`: through the alias to `m.id`, then to the function. -/
theorem w_al_id_lookups : Lookups γ3 (.defp ((pw.sel lal).sel lid)) (.defv idLam) :=
  .step (.lookup_sel_p w_al_step) (Lookups.single m_id_step)

/-- **The reduct of the call through the alias, from the store**: `a : ⊤`. -/
theorem aliasCall_from_store : Nonempty (GTy G3 Δ3 (.path pa) .top) :=
  app_typed store3 store3_plain aliasCall aliasCall_spine w_al_id_lookups

/-! ## 3b. A function type obtained through a claim -/

/-- `o.B`, in the scope of `o`. -/
abbrev oB : Ty (([] : Sig),x) := .sel (.var .here) lB

/-- `k ↦ λ(x : o.B). x`, after `o`. -/
abbrev γk : Store ((([] : Sig),x),x) := γ1.cons (.lam oB (.path (.var .here)))
/-- `o : O, k : ∀(x : o.B) o.B`. -/
abbrev Gk : Ctx ((([] : Sig),x),x) := Gs.cons (.all oB oB.weaken)

/-- The store: the entry of `o` with its tree, then the function.  No new claim. -/
def storek : GStoreTy γk Gk Δh := .lam store1 (.ty_var rfl)

theorem storek_plain : storek.plain := ⟨trivial, trivial⟩

/-- **`⊤ <: o.B`, by the claim of the tree of `o`.** -/
def top_oB : GSub Gk Δh .top (.sel (.var (.there .here)) lB) :=
  .subtyp_sel2 (.ty_claim Δh_lookup)

/-- **The call `k o` at `∀(x : ⊤) ⊤`**: the parameter types are compared through the claim. -/
def claimCall : GTy Gk Δh (.app (.var .here) (.var (.there .here))) .top :=
  .ty_all_elim (S := .top) (T := .top)
    (.ty_sub (.ty_var rfl) (.subtyp_all top_oB .subtyp_top))
    (.ty_sub (.ty_var rfl) .subtyp_top)

theorem claimCall_spine : spineApp claimCall := ⟨trivial, trivial⟩

/-- The lookup of `k`. -/
theorem k_lookups :
    Lookups γk (.defp (.var .here))
      (.defv (.lam (.sel (.var (.there .here)) lB) (.path (.var .here)))) :=
  Lookups.single .lookup_var

/-- **The reduct of `k o`, from the store**: `o : ⊤`. -/
theorem claimCall_from_store : Nonempty (GTy Gk Δh (.path (.var (.there .here))) .top) :=
  app_typed storek storek_plain claimCall claimCall_spine k_lookups

/-! ## 4. A derivation outside the class -/

/-- `{F : ∀(x : ⊤) ⊤ .. ∀(x : ⊤) ⊤}`. -/
abbrev TFb {t : Sig} : Ty t := .rcd (.typ mA TopFun TopFun)
/-- `ν(z : {F : ∀(x : ⊤) ⊤ .. ∀(x : ⊤) ⊤}) {F = ∀(x : ⊤) ⊤}`. -/
abbrev vF {t : Sig} : Val t := .new TFb (.cons .nil (.typ mA TopFun))

/-- `a ↦ vF, f ↦ λ(x : ⊤). x`. -/
abbrev γd : Store ((([] : Sig),x),x) := (Store.nil.cons vF).cons idLam
abbrev Gd : Ctx ((([] : Sig),x),x) := (Ctx.nil.cons (.mu TFb)).cons TopFun
abbrev Δd : SCl ((([] : Sig),x),x) := (SCl.empty.lift).lift

/-- The store: an ordinary literal, then a function. -/
def stored : GStoreTy γd Gd Δd :=
  .lam (GStoreTy.nil.newPlain (.ty_defs_one .ty_def_typ)) (.ty_var rfl)

theorem stored_plain : stored.plain := ⟨trivial, trivial⟩

abbrev da : Path ((([] : Sig),x),x) := .var (.there .here)
abbrev df : Path ((([] : Sig),x),x) := .var .here

/-- `a : {F : ∀(x : ⊤) ⊤ .. ∀(x : ⊤) ⊤}`. -/
def a_F : GTy Gd Δd (.path da) TFb := .ty_rec_elim (T := TFb) (.ty_var rfl)

/-- The argument, at `⊤`. -/
def a_top : GTy Gd Δd (.path da) .top := .ty_sub (.ty_var rfl) .subtyp_top

/-- **The call with a detour**: the type of `f` is sent into `a.F` by its lower bound and
projected out by its upper bound. -/
def detourCall : GTy Gd Δd (.app df da) .top :=
  .ty_all_elim (S := .top) (T := .top)
    (.ty_sub (.ty_var rfl) (.subtyp_trans (.subtyp_sel2 a_F) (.subtyp_sel1 a_F))) a_top

/-- **The same call without the detour.** -/
def directCall : GTy Gd Δd (.app df da) .top :=
  .ty_all_elim (S := .top) (T := .top) (.ty_var rfl) a_top

/-- The lookup of `f`. -/
theorem f_lookups : Lookups γd (.defp df) (.defv idLam) := Lookups.single .lookup_var

/-- **A derivation outside the class whose reduct is typed.**  The detour is not in the class;
the direct derivation of the same call is, and the general result at it types the reduct of the
application step, `a : ⊤`. -/
theorem detour :
    ¬ spineApp detourCall ∧ spineApp directCall ∧ Nonempty (GTy Gd Δd (.path da) .top) :=
  ⟨fun h => h.2.2, trivial, app_typed stored stored_plain directCall trivial f_lookups⟩

/-! ## 5. The interpretation and the upper-bound projection -/

/-- `{A : ⊥..⊥}`. -/
abbrev TBotb {t : Sig} : Ty t := .rcd (.typ mA .bot .bot)
/-- `b ↦ ν(z : {A : ⊥..⊥}) {A = ⊥}`. -/
abbrev γb : Store (([] : Sig),x) := Store.nil.cons (.new TBotb (.cons .nil (.typ mA .bot)))
abbrev Gb : Ctx (([] : Sig),x) := Ctx.nil.cons (.mu TBotb)

/-- The store is typed. -/
def storeb : GStoreTy γb Gb SCl.empty.lift := GStoreTy.nil.newPlain (.ty_defs_one .ty_def_typ)

/-- `b.A <: ⊥`, by the upper bound of the member. -/
def bA_bot : GSub Gb SCl.empty.lift (.sel (.var .here) mA) .bot :=
  .subtyp_sel1 (.ty_rec_elim (T := TBotb) (.ty_var rfl))

/-- **In a typed store, a derivable comparison by the upper-bound projection that the
interpretation does not follow.** -/
theorem sel1_not_sem :
    Nonempty (GStoreTy γb Gb SCl.empty.lift) ∧
      Nonempty (GSub Gb SCl.empty.lift (.sel (.var .here) mA) .bot) ∧
      Sem γb Gb SCl.empty.lift (.var .here) (.sel (.var .here) mA) ∧
      ¬ Sem γb Gb SCl.empty.lift (.var .here) .bot :=
  ⟨⟨storeb⟩, ⟨bA_bot⟩, sem_sel, sem_bot⟩

end OuterStore

import SealSource.Rules
import ResultCore.OlderTarget
import ResultCore.Candidate

/-!
# The pilot's source derivations at the public interface (generated)

The text below is **extracted verbatim** by a script from
`ResultInterface/Source.lean` of the accepted `probes/result-interface-pilot/`
(sha256 496a2f4c40cd237e44f9233bd662cf2af1a1cf85b72b6f497b7fd7c2f247cfba):
its lines 64 to 277, the whole body of the namespace `ResultInterface.Source`, **without**
the sixteen declarations that `ResultCore/OlderTarget.lean` of this project already has from the
same file (S0, S1, S2, S3, innerDefs, outerDefs, cand, on, onm, p0, pm, g2, older_prog, older_nested_prog, g3, alias_prog).
Only the imports, the namespace and the `open` lines are supplied; `Cp`, `Tp`, `Public` are the
declarations of `ResultCore/Candidate.lean`, which are those of the pilot's `Candidate.lean`.
The 35 declarations kept: declA, Mc, single, cand_defs, cand_tree, yn_src, pubn_var, pub_var, cand_cert, on_pub, client_pub, client_nested, g1, hoisted_prog, hoisted_fun, gg_pub, hoisted_src, Γy, Δy, claim_under_param, older_fun, gg_older, older_src, nested_fun, gg_nested, older_nested_src, alias_init, alias_fun, gg_alias, alias_src, alias_no_claim, hoisted_typed, older_typed, older_nested_typed, alias_typed.

They are derivations in the source judgment `SealSource.STy`.  In the pilot that was the judgment
of GDOT-18; here it is the judgment of this project, and the text is checked against it
unchanged: every rule these derivations use is a rule here.

* `cand_defs`, `cand_tree`, `cand_cert`: the three premises of the rule `ty_new_pub` for the
  candidate at `Public`, in any context and claim environment.
* `pub_var`, `pubn_var`: packaging at a path, from a claim.  `client_pub`, `client_nested`: the
  caller at the two public types, with no claim.
* `hoisted_src`, `older_src`, `older_nested_src`, `alias_src`: the literal bound by a `let`
  inside the function; a function that returns an older sealed object, its nested path, an
  alias.
-/

namespace ResultInterface.Source

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open LocSeals.Witness (LA lm ln C1 To)
open ResultCore.Candidate (Cp Tp Public)

/-! ## The candidate -/

/-- `A : ⊤..⊤ as w.A`. -/
abbrev declA {s : Sig} : SDecl (s,x) := ⟨LA, .sel (.var .here) LA, .top, .top⟩

/-- The interface tree: `A : ⊤..⊤` at the field `n`. -/
abbrev Mc {s : Sig} : STree s := .node [] (.cons .nil ln (.node [declA] .nil))

def single {s : Sig} {e₀ : SDecl s} {X : SDecl s → Type} (f : X e₀) : ∀ e, e ∈ [e₀] → X e :=
  fun _ he => (List.mem_singleton.mp he) ▸ f

section
variable {s : Sig} (G : Ctx s) (Δ : SCl s)

/-- First premise: the definitions, with the claims of the tree. -/
def cand_defs : SDefs (G.consSelf To) (Δ.cons (claims Mc.flat)) (.var .here) outerDefs To :=
  .ty_defs_one (.ty_def_new_fresh rfl
    (.ty_defs_cons (.ty_defs_one .ty_def_typ) (.ty_def_all (.ty_all_intro (.ty_var rfl))) rfl))

/-- Second premise: the tree fits the literal. -/
def cand_tree : TreeTy s.length G Δ To outerDefs Mc :=
  .node (fun _ h => nomatch h)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (.cons .nil rfl
      (.node (fun e he => by cases List.mem_singleton.mp he; rfl)
        (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩)
        (single (.inj (l := .var .here) (A := LA) (L := .top) (U := .top) rfl))
        (single .top) .nil))

end

/-! ## Packaging at a path -/

section
variable {s : Sig} {G : Ctx (s,x)} {Δ : SCl (s,x)} {y : BVar (s,x) .var}

/-- `y.n` at `μ(w. C(w))`. -/
def yn_src (hy : G.lookup y = .mu To) : STy G Δ (.path ((Path.var y).sel ln)) (.mu C1) :=
  .ty_new_elim (.ty_rec_elim (T := To) (.ty_var hy))

/-- **`y.n` at the public interface of the nested object**, from the claim at `y.n`. -/
def pubn_var (hy : G.lookup y = .mu To) (h : Δ ((Path.var y).sel ln) LA = some (.top, .top)) :
    STy G Δ (.path ((Path.var y).sel ln)) (.mu Cp) :=
  .ty_rec_intro (T := Cp)
    (.ty_and_intro (.ty_claim h)
      (.ty_sub (.ty_rec_elim (T := C1) (yn_src hy)) .subtyp_and12))

/-- **`y` at the public interface.** -/
def pub_var (hy : G.lookup y = .mu To) (h : Δ ((Path.var y).sel ln) LA = some (.top, .top)) :
    STy G Δ (.path (.var y)) Public :=
  .ty_rec_intro (T := Tp) (.ty_rcd_intro (pubn_var hy h))

end

/-- Third premise for the candidate: its allocation variable at `Public`, with the claims of the
tree. -/
def cand_cert {s : Sig} (G : Ctx s) (Δ : SCl s) :
    STy (G.cons (.mu To)) (Δ.cons (claims Mc.flat)) (.path (.var .here))
      (Public (s := s)).weaken :=
  pub_var rfl rfl

/-! ## The caller at the public interface -/

section
variable {s : Sig} (G : Ctx s) (Δ : SCl (s,x))

def on_pub : STy (G.cons Public) Δ (.path on) (.mu Cp) :=
  .ty_new_elim (.ty_rec_elim (T := Tp) (.ty_var rfl))

/-- **`o.n.m(o.n)` with `o : Public`**: by pDOT's rules, in any claim environment. -/
def client_pub : STy (G.cons Public) Δ (.app onm on) (.sel on LA) :=
  .ty_all_elim
    (.ty_new_elim (.ty_sub (.ty_rec_elim (T := Cp) (on_pub G Δ)) .subtyp_and12))
    (.ty_sub (.ty_sub (on_pub G Δ) .subtyp_top)
      (.subtyp_sel2 (T := .top) (.ty_sub (.ty_rec_elim (T := Cp) (on_pub G Δ)) .subtyp_and11)))

end

/-- **`p.m(p)` with `p : μ(w. Cp(w))`**, in any context and claim environment. -/
def client_nested {s : Sig} (G : Ctx (s,x)) (Δ : SCl ((s,x),x)) :
    STy (G.cons (.mu Cp)) Δ (.app pm p0) (.sel p0 LA) :=
  .ty_all_elim (S := .sel p0 LA) (T := .sel (.var (.there .here)) LA)
    (.ty_new_elim (.ty_sub (.ty_rec_elim (T := Cp) (.ty_var rfl)) .subtyp_and12))
    (.ty_sub (.ty_sub (.ty_var rfl) .subtyp_top)
      (.subtyp_sel2 (T := .top) (.ty_sub (.ty_rec_elim (T := Cp) (.ty_var rfl)) .subtyp_and11)))

/-! ## The literal bound by a `let` inside the function -/

abbrev g1 : Path S1 := .var .here

/-- `let g = λ(u : ⊤). (let x = cand in x) in let o = g(g) in o.n.m(o.n)`. -/
abbrev hoisted_prog : Tm [] :=
  .lett (.val (.lam .top (.lett cand (.path (.var .here)))))
    (.lett (.app g1 g1) (.app onm on))

/-- The function at `∀(u : ⊤) Public`: the direct `let` gives its variable the public type. -/
def hoisted_fun : STy .nil SCl.empty (.val (.lam .top (.lett cand (.path (.var .here)))))
    (.all .top Public) :=
  .ty_all_intro (.ty_let_tree (U := Public) Mc (cand_defs _ _) (cand_tree _ _) (cand_cert _ _))

/-- The call `g(g)` at `Public`. -/
def gg_pub : STy (Ctx.nil.cons (.all .top Public)) SCl.empty.lift (.app g1 g1) Public :=
  .ty_all_elim (S := .top) (T := Public) (.ty_var rfl) (.ty_sub (.ty_var rfl) .subtyp_top)

/-- **The derivation**, in the accepted rules. -/
def hoisted_src : STy .nil SCl.empty hoisted_prog .top :=
  .ty_let hoisted_fun (.ty_let (U := .top) gg_pub (.ty_sub (client_pub _ _) .subtyp_top))

/-! ## A function returns a path to an older sealed object -/

abbrev Γy : Ctx S1 := Ctx.nil.cons (.mu To)
abbrev Δy : SCl S1 := SCl.empty.cons (claims Mc.flat)

/-- The claim of the tree is at `y.n`; under the parameter it is still at `y.n`. -/
theorem claim_under_param :
    Δy.lift ((Path.var (.there .here)).sel ln) LA = some (.top, .top) := rfl

/-- **The function body packages the older object**: `y : Public`, under the parameter `u`. -/
def older_fun : STy Γy Δy (.val (.lam .top (.path (.var (.there .here))))) (.all .top Public) :=
  .ty_all_intro (pub_var (y := .there .here) rfl claim_under_param)

def gg_older : STy (Γy.cons (.all .top Public)) Δy.lift (.app g2 g2) Public :=
  .ty_all_elim (S := .top) (T := Public) (.ty_var rfl) (.ty_sub (.ty_var rfl) .subtyp_top)

/-- **The derivation**, in the accepted rules. -/
def older_src : STy .nil SCl.empty older_prog .top :=
  .ty_let_tree (U := .top) Mc (cand_defs _ _) (cand_tree _ _)
    (.ty_let older_fun (.ty_let (U := .top) gg_older (.ty_sub (client_pub _ _) .subtyp_top)))

/-! ## The function returns the nested path -/

def nested_fun : STy Γy Δy (.val (.lam .top (.path ((Path.var (.there .here)).sel ln))))
    (.all .top (.mu Cp)) :=
  .ty_all_intro (pubn_var (y := .there .here) rfl claim_under_param)

def gg_nested : STy (Γy.cons (.all .top (.mu Cp))) Δy.lift (.app g2 g2) (.mu Cp) :=
  .ty_all_elim (S := .top) (T := .mu Cp) (.ty_var rfl) (.ty_sub (.ty_var rfl) .subtyp_top)

/-- **The derivation**, in the accepted rules. -/
def older_nested_src : STy .nil SCl.empty older_nested_prog .top :=
  .ty_let_tree (U := .top) Mc (cand_defs _ _) (cand_tree _ _)
    (.ty_let nested_fun (.ty_let (U := .top) gg_nested (.ty_sub (client_nested _ _) .subtyp_top)))

/-! ## Through an alias -/

/-- The alias is bound at the public type of the nested object: the packaging is at `y.n`. -/
def alias_init : STy Γy Δy (.path ((Path.var .here).sel ln)) (.mu Cp) := pubn_var rfl rfl

def alias_fun : STy (Γy.cons (.mu Cp)) Δy.lift (.val (.lam .top (.path (.var (.there .here)))))
    (.all .top (.mu Cp)) :=
  .ty_all_intro (.ty_var rfl)

def gg_alias : STy ((Γy.cons (.mu Cp)).cons (.all .top (.mu Cp))) Δy.lift.lift (.app g3 g3)
    (.mu Cp) :=
  .ty_all_elim (S := .top) (T := .mu Cp) (.ty_var rfl) (.ty_sub (.ty_var rfl) .subtyp_top)

/-- **The derivation**, in the accepted rules. -/
def alias_src : STy .nil SCl.empty alias_prog .top :=
  .ty_let_tree (U := .top) Mc (cand_defs _ _) (cand_tree _ _)
    (.ty_let (U := .top) alias_init
      (.ty_let alias_fun
        (.ty_let (U := .top) gg_alias (.ty_sub (client_nested _ _) .subtyp_top))))

/-- The alias has no claim of its own: its binder is ordinary. -/
theorem alias_no_claim (A : Label) : Δy.lift (.var .here) A = none := rfl

theorem hoisted_typed : Nonempty (STy .nil SCl.empty hoisted_prog .top) := ⟨hoisted_src⟩
theorem older_typed : Nonempty (STy .nil SCl.empty older_prog .top) := ⟨older_src⟩
theorem older_nested_typed : Nonempty (STy .nil SCl.empty older_nested_prog .top) :=
  ⟨older_nested_src⟩
theorem alias_typed : Nonempty (STy .nil SCl.empty alias_prog .top) := ⟨alias_src⟩

end ResultInterface.Source

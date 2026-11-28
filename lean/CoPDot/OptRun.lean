import OptTarget

/-!
# Query for GDOT-79: the two clients run as specified (exploratory)

Not a module of a project.  **Statements about the reduction of pDOT∨**, with no typing.  They
check the independently fixed target programs of `OptTarget.lean` against the specification of
the clients: the none client returns the value given for its `none` branch, the some client the
payload stored by `mkSome`.  The reduction rules are the pinned ones; the programs have unions in
their types, which the reduction does not read.

`OptQ.runNone : OptRunNone`: eleven steps.  The lookup of `o.none.pmatch` is one step of the
lookup relation per field: the module, then `none`, then the method.

`OptQ.runSome : OptRunSome`: sixteen steps.  Its last lookup goes through the object made by
`mkSome`: `m.get` is the path of the payload, and the payload is the marker `ν{Mark = ⊤}`.
**This one declaration has a scoped resource limit** (`set_option maxHeartbeats 4000000 in`):
at the default budget the final lookup times out (GDOT-79 handoff); GDOT-79-R1 allows scoped,
documented limit increases.  The limit changes no axiom and no trust setting.
-/

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

namespace OptQ

open PDotU (Ty Dec Tm Val Def Defs Rhs Conf Store Red Reds Step NormForm Lookups LStep)
open Fig2Q.Module (LA)

/-- The rule `lookup_sel_v`, with its three computations as equations (as in the accepted
`EmptyC.lookup_sel_v'`). -/
theorem lookup_sel_v' {s : Sig} {γ : Store s} {p : Path s} {a : Label} {T : Ty (s,x)}
    {ds : Defs (s,x)} {r : Rhs (s,x)} {R v : Rhs s} (h : LStep γ (.defp p) v)
    (hv : v = .defv (.new T ds)) (hg : ds.get a = some (.trm a r)) (hR : r.substPath p = R) :
    LStep γ (.defp (p.sel a)) R := by
  subst hv
  subst hR
  exact .lookup_sel_v h hg

/-- **The none client returns the value of its `none` branch.** -/
theorem runNone : OptRunNone := by
  unfold OptRunNone RunsTo
  refine ⟨?c, ?p, ?chain, ?eq, ?look⟩
  case chain =>
    -- let o = module; let n = o.none; let u, a, b
    refine .step ⟨_, .red_let_val⟩ ?_
    refine .step ⟨_, .red_let_path⟩ ?_
    refine .step ⟨_, .red_let_val⟩ ?_
    refine .step ⟨_, .red_let_val⟩ ?_
    refine .step ⟨_, .red_let_val⟩ ?_
    -- o.none.pmatch u
    refine .step ⟨_, .red_let_tgt (.red_let_tgt (.red_app (.step
      (lookup_sel_v' (a := lpmatch) (lookup_sel_v' (a := lnone) .lookup_var rfl rfl rfl)
        rfl rfl rfl) .refl)))⟩ ?_
    -- let r₁ = λ none. λ some. none
    refine .step ⟨_, .red_let_tgt .red_let_val⟩ ?_
    -- r₁ a
    refine .step ⟨_, .red_let_tgt (.red_app (.step .lookup_var .refl))⟩ ?_
    -- let r₂ = λ some. a; let h = λ y. b
    refine .step ⟨_, .red_let_val⟩ ?_
    refine .step ⟨_, .red_let_val⟩ ?_
    -- r₂ h
    refine .step ⟨_, .red_app (.step .lookup_var .refl)⟩ ?_
    exact .refl
  case eq => rfl
  case look => exact .step .lookup_var .refl

set_option maxHeartbeats 4000000 in
/-- **The some client returns the stored payload.**  Sixteen steps; the last lookup goes through
the object made by `mkSome`: `m.get` is the path of the payload.

**A scoped resource limit**: this one declaration is elaborated with `maxHeartbeats` raised from
the default 200000 to 4000000.  At the default the final lookup exceeds the budget: the looked-up
path is a long chain of renamings and path substitutions, and the vendored `Rename.lift`, which
matches on de Bruijn variables with dependent indices, unfolds expensively.  The limit changes no
axiom, no trust setting and no checked statement; the kernel checks the proof as always. -/
theorem runSome : OptRunSome := by
  unfold OptRunSome RunsTo
  refine ⟨?c, ?p, ?chain, ?eq, ?look⟩
  case chain =>
    -- let o = module; let w = ν{A = ⊤}; let c = ν{Mark = ⊤}
    refine .step ⟨_, .red_let_val⟩ ?_
    refine .step ⟨_, .red_let_val⟩ ?_
    refine .step ⟨_, .red_let_val⟩ ?_
    -- o.mkSome w
    refine .step ⟨_, .red_let_tgt (.red_let_tgt (.red_app (.step
      (lookup_sel_v' (a := lmkSome) .lookup_var rfl rfl rfl) .refl)))⟩ ?_
    -- let f = λ content. ν(self) …
    refine .step ⟨_, .red_let_tgt .red_let_val⟩ ?_
    -- f c
    refine .step ⟨_, .red_let_tgt (.red_app (.step .lookup_var .refl))⟩ ?_
    -- let m = ν(self) …; let u; let a
    refine .step ⟨_, .red_let_val⟩ ?_
    refine .step ⟨_, .red_let_val⟩ ?_
    refine .step ⟨_, .red_let_val⟩ ?_
    -- m.pmatch u
    refine .step ⟨_, .red_let_tgt (.red_let_tgt (.red_app (.step
      (lookup_sel_v' (a := lpmatch) .lookup_var rfl rfl rfl) .refl)))⟩ ?_
    -- let r₁ = λ none. λ some. some m.get
    refine .step ⟨_, .red_let_tgt .red_let_val⟩ ?_
    -- r₁ a
    refine .step ⟨_, .red_let_tgt (.red_app (.step .lookup_var .refl))⟩ ?_
    -- let r₂ = λ some. some m.get; let h = λ y. y
    refine .step ⟨_, .red_let_val⟩ ?_
    refine .step ⟨_, .red_let_val⟩ ?_
    -- r₂ h, then h m.get
    refine .step ⟨_, .red_app (.step .lookup_var .refl)⟩ ?_
    refine .step ⟨_, .red_app (.step .lookup_var .refl)⟩ ?_
    exact .refl
  case eq => rfl
  case look =>
    -- m.get is the path c; c is the payload
    refine .step (lookup_sel_v' (a := lget) .lookup_var rfl rfl rfl) ?_
    exact .step .lookup_var .refl

end OptQ

#print axioms OptQ.runNone
#print axioms OptQ.runSome

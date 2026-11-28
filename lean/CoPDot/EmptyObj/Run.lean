import EmptyObj.Witness

/-!
# The diagnostic variant returns the empty object (GDOT-78)

**Generated.**  From `namespace EmptyC` to `end EmptyC`, this file is the text of the reviewed
query file `notes-gdot/empty-object-query/EmptyRun.lean` (sha256
a5f3487e9d5a17fec82c5856062066a23da56e6220a918176c5504ae1e850cba), unchanged.  A statement about the pinned reduction, with no typing: `diagRun : DiagRun`.
-/

namespace EmptyC

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Conf Red Reds Step NormForm Store Lookups LStep)
open Fig2Q.Module
open Fig2Q.Figure2
open EmptyQ

/-- The store after the first allocation: `o`. -/
abbrev γ1 : Store So := Store.nil.cons litOS

/-- `pcore.types.newTypeTop pcore`, the term after the first call. -/
abbrev callTop : Tm Sp := .app (qt.sel lnewTypeTop) pP

/-- The pinned rule `lookup_sel_v`, with its three computations as equations. -/
theorem lookup_sel_v' {s : Sig} {γ : Store s} {p : Path s} {a : Label} {T : Ty (s,x)}
    {ds : Defs (s,x)} {r : Rhs (s,x)} {R v : Rhs s} (h : LStep γ (.defp p) v)
    (hv : v = .defv (.new T ds)) (hg : ds.get a = some (.trm a r)) (hR : r.substPath p = R) :
    LStep γ (.defp (p.sel a)) R := by
  subst hv
  subst hR
  exact .lookup_sel_v h hg

/-- The lookup of `pcore.symbols.fresh` ends in the function `λ(u : ⊤). pcore.types.newTypeTop u`. -/
theorem look_fresh :
    Lookups γD (.defp (qy.sel lfresh))
      (.defv (.lam .top (.app ((wk qt).sel lnewTypeTop) (.var .here)))) := by
  have h0 : LStep γD (.defp pP) (.defv (γD.get .here)) := .lookup_var
  have h1 := lookup_sel_v' (a := lsymbols) h0 rfl rfl rfl
  have h2 := lookup_sel_v' (a := lfresh) h1 rfl rfl rfl
  exact .step h2 .refl

/-- The lookup of `pcore.types.newTypeTop` ends in the function `λ(u : ⊤). ν(x : ⊤){}`. -/
theorem look_top : Lookups γD (.defp (qt.sel lnewTypeTop)) (.defv (.lam .top emptyT)) := by
  have h0 : LStep γD (.defp pP) (.defv (γD.get .here)) := .lookup_var
  have h1 := lookup_sel_v' (a := ltypes) h0 rfl rfl rfl
  have h2 := lookup_sel_v' (a := lnewTypeTop) h1 rfl rfl rfl
  exact .step h2 .refl

theorem step1 : Step ⟨[], .nil, progPaperD⟩ ⟨So, γ1, innerPaperD⟩ := ⟨_, .red_let_val⟩
theorem step2 : Step ⟨So, γ1, innerPaperD⟩ ⟨Sp, γD, clientS⟩ := ⟨_, .red_let_val⟩
theorem step3 : Step ⟨Sp, γD, clientS⟩ ⟨Sp, γD, callTop⟩ := ⟨_, .red_app look_fresh⟩
theorem step4 : Step ⟨Sp, γD, callTop⟩ ⟨Sp, γD, emptyT⟩ := ⟨_, .red_app look_top⟩

/-- **The diagnostic variant runs to the empty literal.** -/
theorem diagRun : DiagRun := .step step1 (.step step2 (.step step3 (.step step4 .refl)))

/-- The end of the run is a normal form: the empty literal is a value. -/
theorem diagRun_normal : NormForm (emptyT : Tm Sp) := .nf_val

end EmptyC

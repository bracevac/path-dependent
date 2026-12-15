import Coercions.Direct.CoPDotSimp.Elab
import Coercions.FC.PDot.Source.Programs

/-!
# CoPDotSimp Examples: all 8 `PDot.Source` benchmarks (`E1`–`E8`), cyclic nested-alias
subtyping (`SubFix.fix` + `dnPure` + `convPure`), union distributivity (`distL`), and
concrete `Step` reduction traces
-/

namespace CoPDotSimp.Examples

open Paths.FCdot (Kind Sig BVar Rename Label Path PathSubst)
open CoPDotFix (Ty Dec Repl ReplDec)

/-! ## 1. Type safety for all 8 `PDot.Source.Programs` benchmarks (`E1`–`E8`) -/

theorem E1_safety {c' : PDot.Source.Conf}
    (hreds : PDot.Source.Reds ⟨[], .nil, PDot.Source.E1_prog⟩ c') :
    (∃ c'', PDot.Source.Step c' c'') ∨
    (∃ v, c'.tm = .val v) ∨
    (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p) :=
  pdot_source_safety PDot.Source.E1_d hreds

theorem E2_safety {c' : PDot.Source.Conf}
    (hreds : PDot.Source.Reds ⟨[], .nil, PDot.Source.E2_prog⟩ c') :
    (∃ c'', PDot.Source.Step c' c'') ∨
    (∃ v, c'.tm = .val v) ∨
    (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p) :=
  pdot_source_safety PDot.Source.E2_d hreds

theorem E3_compiler_safety {c' : PDot.Source.Conf}
    (hreds : PDot.Source.Reds ⟨[], .nil, PDot.Source.compiler_t⟩ c') :
    (∃ c'', PDot.Source.Step c' c'') ∨
    (∃ v, c'.tm = .val v) ∨
    (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p) :=
  pdot_source_safety PDot.Source.CP_d hreds

theorem E4_list_safety {c' : PDot.Source.Conf}
    (hreds : PDot.Source.Reds ⟨[], .nil, PDot.Source.list_t⟩ c') :
    (∃ c'', PDot.Source.Step c' c'') ∨
    (∃ v, c'.tm = .val v) ∨
    (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p) :=
  pdot_source_safety PDot.Source.LS_d hreds

theorem E5_singleton_safety {c' : PDot.Source.Conf}
    (hreds : PDot.Source.Reds ⟨[], .nil, PDot.Source.sngl_t⟩ c') :
    (∃ c'', PDot.Source.Step c' c'') ∨
    (∃ v, c'.tm = .val v) ∨
    (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p) :=
  pdot_source_safety PDot.Source.SG_d hreds

theorem E6_safety {c' : PDot.Source.Conf}
    (hreds : PDot.Source.Reds ⟨[], .nil, PDot.Source.E6_prog⟩ c') :
    (∃ c'', PDot.Source.Step c' c'') ∨
    (∃ v, c'.tm = .val v) ∨
    (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p) :=
  pdot_source_safety PDot.Source.F2_d hreds

theorem E7_safety {c' : PDot.Source.Conf}
    (hreds : PDot.Source.Reds ⟨[], .nil, PDot.Source.E7_prog⟩ c') :
    (∃ c'', PDot.Source.Step c' c'') ∨
    (∃ v, c'.tm = .val v) ∨
    (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p) :=
  pdot_source_safety PDot.Source.E7_d hreds

theorem E8_safety {c' : PDot.Source.Conf}
    (hreds : PDot.Source.Reds ⟨[], .nil, PDot.Source.E8_prog⟩ c') :
    (∃ c'', PDot.Source.Step c' c'') ∨
    (∃ v, c'.tm = .val v) ∨
    (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p) :=
  pdot_source_safety PDot.Source.E8_d hreds

theorem E1_ext_safety {c' : PDot.Source.Conf}
    (hreds : PDot.Source.Reds ⟨[], .nil, PDot.Source.E1_prog⟩ c') :
    (∃ v, c'.tm = .val v) ∨ ∃ c'', PDot.Source.ExtRed c' c'' :=
  pdot_source_ext_safety PDot.Source.E1_d hreds

theorem E5_ext_safety {c' : PDot.Source.Conf}
    (hreds : PDot.Source.Reds ⟨[], .nil, PDot.Source.sngl_t⟩ c') :
    (∃ v, c'.tm = .val v) ∨ ∃ c'', PDot.Source.ExtRed c' c'' :=
  pdot_source_ext_safety PDot.Source.SG_d hreds

theorem E8_ext_safety {c' : PDot.Source.Conf}
    (hreds : PDot.Source.Reds ⟨[], .nil, PDot.Source.E8_prog⟩ c') :
    (∃ v, c'.tm = .val v) ∨ ∃ c'', PDot.Source.ExtRed c' c'' :=
  pdot_source_ext_safety PDot.Source.E8_d hreds

/-! ## 2. Concrete syntactic coercion reduction traces (`Step` / `Steps`) -/

/-- Distributivity + union elimination trace:
`((x ▷ inl, x) ▷ distL) ▷ case(andL, andR) ⟼* x`. -/
theorem distL_case_trace {s : Sig} (x : BVar s .var) :
    Steps
      (.snoc (.snoc (.snoc (.var x) (.pair (.one .inl) .id)) .distL) (.case (.one .andL) (.one .andR)))
      (.var x) := by
  have s1 : Step
      (.snoc (.snoc (.var x) (.pair (.one .inl) .id)) .distL)
      (.distBoth (.snoc (.var x) .inl) (.var x)) :=
    .pairDistL (.base .var)
  have s2 : Step
      (.distBoth (.snoc (.var x) .inl) (.var x))
      (.snoc (.both (.var x) (.var x)) .inl) :=
    .distInl (.base .var)
  have s3 : Step
      (.snoc (.snoc (.both (.var x) (.var x)) .inl) (.case (.one .andL) (.one .andR)))
      (.snoc (.both (.var x) (.var x)) .andL) :=
    .inlCase .both
  have s4 : Step (.snoc (.both (.var x) (.var x)) .andL) (.var x) := .bothAndL
  exact .step (.snocL s1) (.step (.snocL s2) (.step s3 (.step s4 .refl)))

/-! ## 3. Cyclic coinductive subtyping across nested paths & singleton aliases (`SubFix`) -/

abbrev lblCore : Label := .trm 0
abbrev lblAlias : Label := .trm 1
abbrev lblStep : Label := .trm 2
abbrev lblA : Label := .typ 0
abbrev lblB : Label := .typ 1

/-- `{ step : ∀(u : ⊤) p.L }`. -/
abbrev streamBody {s : Sig} (p : Path s) (L : Label) : Ty s :=
  .rcd (.trm lblStep (.all .top (.sel p.weaken L)))

/-- Coinductive subtyping `p.LA <: q_alias.LB` across two nested cyclic pDOT modules, where
`q_alias` is a singleton alias for `q`. -/
theorem cyclic_nested_alias_sub {s : Sig} {Γ : Ctx s} {LA LB : Label}
    {p q qAlias : Path s} {kp kq kqA : Co s 0}
    (hkq_pure : PureK Γ.bare kq = true)
    (hkqA_pure : PureK Γ.bare kqA = true)
    (hkp : CoTy false Γ CoEnv.empty (some p) kp (.path p) (.rcd (.typ LA (streamBody p LA) (streamBody p LA))))
    (hkq : CoTy false Γ CoEnv.empty (some q) kq (.path q) (.rcd (.typ LB (streamBody q LB) (streamBody q LB))))
    (hkqA : CoTy false Γ CoEnv.empty (some qAlias) kqA (.path qAlias) (.sngl q)) :
    ∃ c : Co s 0, CoTy false Γ CoEnv.empty none c (.ty (.sel p LA)) (.sel qAlias LB) := by
  let f0 : Fin 0 → Fin 1 := Fin.elim0
  let Φ1 : CoEnv s 1 := CoEnv.empty.cons (none, streamBody p LA, .sel q LB)
  have hfix : SubFix .free Γ CoEnv.empty none (streamBody p LA) (.sel q LB) := by
    refine .fix (o' := none) ?_ (.inl rfl)
    have hkq1 : CoTy false Γ Φ1 (some q) (kq.crename f0) (.path q)
        (.rcd (.typ LB (streamBody q LB) (streamBody q LB))) :=
      hkq.crename (fun i => Fin.elim0 i)
    have hkq1_pure : PureK Γ.bare (kq.crename f0) = true := by
      rw [PureK_crename]; exact hkq_pure
    have hstep : SubFix .pair Γ Φ1 none (streamBody p LA) (streamBody q LB) := by
      refine .fld (.all .id ?_)
      have hkp_wk : CoTy false (Γ.cons .top false) Φ1.weaken (some p.weaken) (kp.weaken.crename f0)
          (.path p.weaken) (.rcd (.typ LA (streamBody p LA).weaken (streamBody p LA).weaken)) := by
        have h1 := hkp.weaken .top false
        exact h1.crename (fun i => Fin.elim0 i)
      have hup : SubFix .free (Γ.cons .top false) Φ1.weaken none
          (.sel p.weaken LA) (streamBody p LA).weaken := .upFree _ hkp_wk
      have hcvar : SubFix .free (Γ.cons .top false) Φ1.weaken none
          (streamBody p LA).weaken (.sel q.weaken LB) :=
        .cvar (i := 0) (o' := none) rfl (.inl rfl) (by decide)
      exact .seq hup hcvar
    exact .dnPure (kq.crename f0) hkq1_pure hkq1 hstep
  have hfull : SubFix .free Γ CoEnv.empty none (.sel p LA) (.sel qAlias LB) :=
    .seq (.upFree kp hkp) (.seq hfix (.convPure kqA hkqA_pure hkqA (.inr ⟨Repl.rpath (bs := [])⟩)))
  obtain ⟨c, hc, _⟩ := hfull.elab
  exact ⟨c, hc⟩

/-- Closed cyclic pDOT program using `cyclic_nested_alias_sub` (`SubFix.fix` + `dnPure` +
`convPure` on nested paths and singleton alias), proved type-safe on unmodified `PDot.Source.Reds`
with `PathSafe`. -/
theorem cyclic_nested_alias_program_safe :
    ∃ (a : Tm []) (T : Ty []),
      TypedTm Ctx.nil a T ∧
      ∀ {c' : PDot.Source.Conf},
        PDot.Source.Reds ⟨[], .nil, a.erase⟩ c' →
        ((∃ c'', PDot.Source.Step c' c'') ∨
         (∃ v, c'.tm = .val v) ∨
         (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p)) := by
  let T_core : Ty (([],x),x) := .rcd (.typ lblA (streamBody (.var .here) lblA) (streamBody (.var .here) lblA))
  let raw_core : PDot.Source.Defs (([],x),x) := .cons .nil (.typ lblA (streamBody (.var .here) lblA).eraseToPDot)
  let p_core : Path ([],x) := .sel (.var .here) lblCore
  let p_alias : Path ([],x) := .sel (.var .here) lblAlias
  let opened_core : Defs ([],x) := .cons .nil (.typ lblA (streamBody p_core lblA))
  let T_mod : Ty ([],x) :=
    .and (.and (.rcd (.trm lblCore (.mu T_core)))
               (.rcd (.trm lblAlias (.sngl p_core))))
         (.rcd (.trm lblStep (.all .top (.sel p_alias.weaken lblA))))
  let Γz : Ctx ([],x) := Ctx.nil.cons (.mu T_mod) true
  let cz_unf : Co ([],x) 0 := .snoc (.var .here) .unfold
  have hcz_unf : CoTy false Γz CoEnv.empty (some (.var .here)) cz_unf (.path (.var .here)) T_mod := by
    have hv : CoTy false Γz CoEnv.empty (some (.var .here)) (.var .here) (.path (.var .here))
        (.mu (T_mod.rename Rename.succ.lift)) := .var
    have hu := CoTy.unfold hv
    have hsub : (T_mod.rename Rename.succ.lift).substPath (.var .here) = T_mod := by
      rw [Ty.substPath, ← Ty.subst_ofRename, Ty.subst_subst]
      have hcomp : (PathSubst.ofRename (Rename.succ (s := [])).lift).comp (PathSubst.one (.var .here)) =
          PathSubst.ofRename Rename.id := by
        apply PathSubst.funext'; intro y; cases y <;> rfl
      rw [hcomp, Ty.subst_ofRename, Ty.rename_id]
    rwa [hsub] at hu
  let k_core : Co ([],x) 0 := .snoc (.snoc (.snoc (.snoc cz_unf .andL) .andL) (.prj lblCore)) .unfold
  let k_alias : Co ([],x) 0 := .snoc (.snoc (.snoc cz_unf .andL) .andR) (.prj lblAlias)
  have htight : (Ty.mu T_core).tight = true := rfl
  have her_core : opened_core.erase = raw_core.substPath p_core := rfl
  have hsub_core : T_core.substPath p_core = .rcd (.typ lblA (streamBody p_core lblA) (streamBody p_core lblA)) := rfl
  have hop_core : TypedDefs Γz p_core opened_core (T_core.substPath p_core) := by
    rw [hsub_core]; exact .one .typ
  have hk_core : CoTy false Γz CoEnv.empty (some p_core) k_core (.path p_core)
      (.rcd (.typ lblA (streamBody p_core lblA) (streamBody p_core lblA))) := by
    have h1 : CoTy false Γz CoEnv.empty (some p_core)
        (.snoc (.snoc (.snoc cz_unf .andL) .andL) (.prj lblCore)) (.path p_core) (.mu T_core) :=
      .prj (.andL (.andL hcz_unf))
    have h2 := CoTy.unfold h1
    rwa [hsub_core] at h2
  have hk_alias : CoTy false Γz CoEnv.empty (some p_alias) k_alias (.path p_alias) (.sngl p_core) :=
    .prj (.andR (.andL hcz_unf))
  have hk_core_pure : PureK Γz.bare k_core = true := rfl
  have hk_alias_pure : PureK Γz.bare k_alias = true := rfl
  obtain ⟨c_cyc0, hc_cyc0⟩ := cyclic_nested_alias_sub hk_core_pure hk_alias_pure hk_core hk_core hk_alias
  let c_cyc : Co ([],x) 0 := (Co.one (.dn lblA k_core .id)).append c_cyc0
  have hc_cyc : CoTy false Γz CoEnv.empty none c_cyc (.ty (streamBody p_core lblA)) (.sel p_alias lblA) :=
    (CoTy.dn .id hk_core .id).append hc_cyc0
  have hk_alias_wk2 : CoTy false ((Γz.cons .top false).cons .top false) CoEnv.empty
      (some p_alias.weaken.weaken) k_alias.weaken.weaken (.path p_alias.weaken.weaken)
      (.sngl p_core.weaken.weaken) := by
    have h1 := hk_alias.weaken .top false; rw [CoEnv.empty_weaken_eq] at h1
    have h2 := h1.weaken .top false; rw [CoEnv.empty_weaken_eq] at h2
    exact h2
  let c_a2c : Co (([],x),x) 0 := .one (.fld lblStep (.one (.all .id (.one (.conv k_alias.weaken.weaken)))))
  have hc_a2c : CoTy false (Γz.cons .top false) CoEnv.empty none c_a2c
      (.ty (.rcd (.trm lblStep (.all .top (.sel p_alias.weaken.weaken lblA)))))
      (streamBody p_core lblA).weaken := by
    refine .fld .id (.all .id .id ?_)
    rw [CoEnv.empty_weaken_eq]
    exact .conv .id hk_alias_wk2 (.inl ⟨Repl.rpath (bs := [])⟩)
  have hc_cyc_wk : CoTy false (Γz.cons .top false) CoEnv.empty none c_cyc.weaken
      (.ty (streamBody p_core lblA).weaken) (.sel p_alias.weaken lblA) := by
    have h := hc_cyc.weaken .top false
    rwa [CoEnv.empty_weaken_eq] at h
  have hcz_step : CoTy false (Γz.cons .top false) CoEnv.empty (some (.var (.there .here)))
      (cz_unf.weaken.snoc .andR) (.path (.var (.there .here)))
      (.rcd (.trm lblStep (.all .top (.sel p_alias.weaken.weaken lblA)))) := by
    have h := (CoTy.andR hcz_unf).weaken .top false
    rw [CoEnv.empty_weaken_eq] at h
    exact h
  let body_step : Tm (([],x),x) :=
    .cast (.cast (.path (.var (.there .here)) (cz_unf.weaken.snoc .andR)) c_a2c) c_cyc.weaken
  have hbody_step : TypedTm (Γz.cons .top false) body_step (.sel p_alias.weaken lblA) :=
    .cast (.cast (.path hcz_step) hc_a2c) hc_cyc_wk
  -- Type the 3 definitions of `ds_mod`:
  have hd_core : TypedDef Γz (.var .here) (.trm lblCore (.defnew T_core raw_core opened_core))
      (.trm lblCore (.mu T_core)) := .new htight her_core hop_core
  have hd_alias : TypedDef Γz (.var .here)
      (.trm lblAlias (.defp p_core (.snoc (.snoc (.snoc cz_unf .andL) .andL) (.prj lblCore))))
      (.trm lblAlias (.sngl p_core)) :=
    .path (.prj (.andL (.andL hcz_unf)))
  have hd_step : TypedDef Γz (.var .here) (.trm lblStep (.deflam .top body_step .id))
      (.trm lblStep (.all .top (.sel p_alias.weaken lblA))) :=
    .all hbody_step .id
  let ds_mod' : Defs ([],x) :=
    .cons (.cons (.cons .nil (.trm lblCore (.defnew T_core raw_core opened_core)))
                 (.trm lblAlias (.defp p_core (.snoc (.snoc (.snoc cz_unf .andL) .andL) (.prj lblCore)))))
          (.trm lblStep (.deflam .top body_step .id))
  have hds_mod : TypedDefs Γz (.var .here) ds_mod' T_mod :=
    .cons (.cons (.one hd_core) hd_alias rfl) hd_step rfl
  let v_mod : Val [] := .new T_mod ds_mod'
  have hv_mod : TypedVal Ctx.nil v_mod (.mu T_mod) := .new hds_mod
  -- Closed program: `let z = v_mod in z.step z`!
  let app_step : Tm ([],x) :=
    .app (.sel (.var .here) lblStep) (.snoc (.snoc cz_unf .andR) (.prj lblStep))
         (.var .here) (.snoc (.var .here) .top)
  have happ_step : TypedTm (Ctx.nil.cons (.mu T_mod) false) app_step (.sel p_alias lblA) := by
    have hcz_f : CoTy false (Ctx.nil.cons (.mu T_mod) false) CoEnv.empty (some (.var .here))
        cz_unf (.path (.var .here)) T_mod := by
      have hv : CoTy false (Ctx.nil.cons (.mu T_mod) false) CoEnv.empty (some (.var .here)) (.var .here)
          (.path (.var .here)) (.mu (T_mod.rename Rename.succ.lift)) := .var
      have hu := CoTy.unfold hv
      have hsub : (T_mod.rename Rename.succ.lift).substPath (.var .here) = T_mod := by
        rw [Ty.substPath, ← Ty.subst_ofRename, Ty.subst_subst]
        have hcomp : (PathSubst.ofRename (Rename.succ (s := [])).lift).comp (PathSubst.one (.var .here)) =
            PathSubst.ofRename Rename.id := by
          apply PathSubst.funext'; intro y; cases y <;> rfl
        rw [hcomp, Ty.subst_ofRename, Ty.rename_id]
      rwa [hsub] at hu
    have hP : CoTy false (Ctx.nil.cons (.mu T_mod) false) CoEnv.empty (some (.sel (.var .here) lblStep))
        (.snoc (.snoc cz_unf .andR) (.prj lblStep)) (.path (.sel (.var .here) lblStep))
        (.all .top (.sel p_alias.weaken lblA)) :=
      .prj (.andR hcz_f)
    have hQ : CoTy false (Ctx.nil.cons (.mu T_mod) false) CoEnv.empty (some (.var .here))
        (.snoc (.var .here) .top) (.path (.var .here)) .top := .top .var
    have h := TypedTm.app hP hQ
    have hsub : (Ty.sel p_alias.weaken lblA).substPath (.var .here) = .sel p_alias lblA := by
      show Ty.sel (p_alias.weaken.subst (PathSubst.one (.var .here))) lblA = _
      rw [Path.weaken, ← Path.subst_ofRename, Path.subst_subst,
        PDot.Source.PathSubst.ofRename_succ_comp_one, Path.subst_ofRename, Path.rename_id]
    rwa [hsub] at h
  let prog : Tm [] := .lett (.val v_mod (.var .here)) (.cast app_step (.one .top))
  have hprog : TypedTm Ctx.nil prog .top :=
    .lett (.val hv_mod .var) (.cast happ_step (.top .id))
  exact ⟨prog, .top, hprog, fun hreds => hprog.safety hreds⟩

end CoPDotSimp.Examples

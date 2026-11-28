import Coercions.CoPDotFix.Safety
import Coercions.PDot.Source.Programs

/-!
# CoPDot-Fix Examples: safety of all 8 pDOT benchmarks (`E1`–`E8`) and cyclic pDOT programs

1. Direct type safety (`PDot.Source.Reds` + `PathSafe` and `ExtRed`) for all eight closed
   pDOT programs in `PDot.Source.Programs`:
   - `E1` (pDOT Fig. 1 / Dotty core)
   - `E2` (length-two cyclic type member paths)
   - `E3` (`compiler_typecheck`, `CompilerExample.v`)
   - `E4` (`list_typing`, `ListExample.v`)
   - `E5` (`typecheck`, `SingletonTypeExample.v`)
   - `E6` (gDOT Fig. 2 in pDOT form)
   - `E7` (module alias used as path prefix)
   - `E8` (`λ(y : x.type)` with singleton replacement at abstract member)
2. Cyclic pDOT examples beyond plain `PDot.Source`: coinductive subtyping (`SubFix.fix` +
   `SubFix.boxDownPure` + `SubFix.convSelF`) between cyclic abstract type members on nested
   pDOT paths with singleton aliases, plus closed executable programs proved safe via `TypedTm.safety`.
-/

namespace CoPDotFix.Examples

open Paths.FCdot (Kind Sig BVar Rename Label Path PathSubst)
open PDot.Source (Ty Dec)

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

/-! ## 2. Cyclic pDOT coinductive subtyping (`SubFix.fix` + `boxDown` + nested paths & singleton aliases)

Two separately defined cyclic abstract type members on nested pDOT paths:
- `m.core.A = { step : ∀(u : ⊤) m.core.A }`
- `n.core.B = { step : ∀(u : ⊤) n.core.B }`, accessed through singleton alias `n.alias : (n.core).type`.

Plain pDOT (`PDot.Source.Sub`) cannot prove `m.core.A <: n.alias.B` because unfolding `m.core.A`
and folding `n.core.B` requires coinductive Park induction (`SubFix.fix` / `Co.fix`) guarded by
`Co.boxDown` and `Co.all`. In `CoPDotFix`, `SubFix` proves `m.core.A <: n.alias.B` directly,
elaborates it into a closed `CoTy` coercion, and executes a complete closed program using that
coercion safely under `PDot.Source.Reds` + `PathSafe`. -/

abbrev lblCore : Label := .trm 0
abbrev lblAlias : Label := .trm 1
abbrev lblStep : Label := .trm 2
abbrev lblA : Label := .typ 0
abbrev lblB : Label := .typ 1

/-- `{ step : ∀(u : ⊤) p.A }`. -/
abbrev streamBody {s : Sig} (p : Path s) (L : Label) : Ty s :=
  .rcd (.trm lblStep (.all .top (.sel p.weaken L)))

/-- Inner module type `μ(c. { L : { step : ∀(u : ⊤) c.L } .. { step : ∀(u : ⊤) c.L } })`. -/
abbrev innerModTy {s : Sig} (L : Label) : Ty s :=
  .mu (.rcd (.typ L (streamBody (.var .here) L) (streamBody (.var .here) L)))

/-- Outer module type `μ(m. { core : innerModTy L } ∧ { alias : (m.core).type })`. -/
abbrev outerModTy {s : Sig} (L : Label) : Ty s :=
  .mu (.and (.rcd (.trm lblCore (innerModTy L)))
            (.rcd (.trm lblAlias (.sngl (.sel (.var .here) lblCore)))))

/-- Coinductive subtyping `p.LA <: q_alias.LB` across two nested cyclic pDOT modules, where
`q_alias` is a singleton alias for `q` (`PathCoTy Γ Φ PqAlias (.sngl q)`). -/
theorem cyclic_nested_alias_sub {s : Sig} {Γ : Ctx s} {LA LB : Label}
    {Pp Pq PqAlias : PathCo s 0}
    (hPq_pure : PurePath Γ.bare Pq = true)
    (hPqA_pure : PurePath Γ.bare PqAlias = true)
    (hPp : PathCoTy Γ CoEnv.empty Pp (.rcd (.typ LA (streamBody Pp.path LA) (streamBody Pp.path LA))))
    (hPq : PathCoTy Γ CoEnv.empty Pq (.rcd (.typ LB (streamBody Pq.path LB) (streamBody Pq.path LB))))
    (hPqA : PathCoTy Γ CoEnv.empty PqAlias (.sngl Pq.path)) :
    ∃ c : Co s 0, CoTy Γ CoEnv.empty none c (.sel Pp.path LA) (.sel PqAlias.path LB) := by
  let f0 : Fin 0 → Fin 1 := Fin.elim0
  let Φ1 : CoEnv s 1 := CoEnv.empty.cons (none, streamBody Pp.path LA, .sel Pq.path LB)
  -- Step 1: coinductively prove `streamBody Pp.path LA <: Pq.path.LB` via `SubFix.fix` + `boxDownPure`.
  have hfix : SubFix .free Γ CoEnv.empty none (streamBody Pp.path LA) (.sel Pq.path LB) := by
    refine .fix (o' := none) ?_ (.inl rfl)
    have hPq1 : PathCoTy Γ Φ1 (Pq.crename f0)
        (.rcd (.typ LB (streamBody Pq.path LB) (streamBody Pq.path LB))) :=
      hPq.crename (fun i => Fin.elim0 i)
    have hPq1_pure : PurePath Γ.bare (Pq.crename f0) = true := by
      rw [PurePath_crename]; exact hPq_pure
    have hPq1_path : (Pq.crename f0).path = Pq.path := PathCo.path_crename Pq f0
    have hstep : SubFix .pair Γ Φ1 none (streamBody Pp.path LA) (streamBody Pq.path LB) := by
      refine .fld (.all .id ?_)
      have hPp_wk : PathCoTy (Γ.cons .top false) Φ1.weaken (Pp.weaken.crename f0)
          (.rcd (.typ LA (streamBody Pp.path LA).weaken (streamBody Pp.path LA).weaken)) := by
        have h1 := hPp.rename (Γ2 := Γ.cons .top false) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx)
        exact h1.crename (fun i => Fin.elim0 i)
      have hPp_path : (Pp.weaken.crename f0).path = Pp.path.weaken := by
        rw [PathCo.path_crename, PathCo.weaken, PathCo.path_rename]; rfl
      have hup : SubFix .free (Γ.cons .top false) Φ1.weaken none
          (.sel Pp.path.weaken LA) (streamBody Pp.path LA).weaken := by
        have h0 : SubFix .free (Γ.cons .top false) Φ1.weaken none
            (.sel (Pp.weaken.crename f0).path LA) (streamBody Pp.path LA).weaken := .upFree hPp_wk
        rw [hPp_path] at h0; exact h0
      have hcvar : SubFix .free (Γ.cons .top false) Φ1.weaken none
          (streamBody Pp.path LA).weaken (.sel Pq.path.weaken LB) :=
        .cvar (i := 0) (o' := none) rfl (.inl rfl) (by decide)
      exact .seq hup hcvar
    have hbd : SubFix .spine Γ Φ1 none (streamBody Pp.path LA) (.sel (Pq.crename f0).path LB) :=
      .boxDownPure hPq1_pure hPq1 hstep
    rw [hPq1_path] at hbd
    exact hbd
  -- Step 2: compose with `upFree` on the left (`Pp.LA <: streamBody Pp.LA`) and `convSelB` on the right (`Pq.LB <: PqAlias.LB`).
  have hfull : SubFix .free Γ CoEnv.empty none (.sel Pp.path LA) (.sel PqAlias.path LB) :=
    .seq (.upFree hPp) (.seq hfix (.convSelB (bs := []) hPqA_pure hPqA))
  obtain ⟨c, hc, _⟩ := hfull.elab
  exact ⟨c, hc⟩

/-- Complete closed executable pDOT program using `cyclic_nested_alias_sub`
(`SubFix.fix` + `SubFix.boxDownPure` + nested pDOT path `z.core.A` + singleton alias `z.alias : (z.core).type`):
allocates a module `z = ν(z) { core = ν(c) { A = { step : ∀(u : ⊤) c.A } }, alias = z.core,
step = λ(u : ⊤) z }`, coerces `z` across the cyclic boundary into `z.alias.A`, and invokes
`z.step z` — proved type-safe under `PDot.Source.Reds` + `PathSafe`. -/
theorem cyclic_nested_alias_program_safe :
    ∃ (a : ATm []) (T : Ty []),
      TypedTm Ctx.empty a T ∧
      ∀ {c' : PDot.Source.Conf},
        PDot.Source.Reds ⟨[], .nil, a.erase⟩ c' →
        ((∃ c'', PDot.Source.Step c' c'') ∨
         (∃ v, c'.tm = .val v) ∨
         (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p)) := by
  let T_core : Ty (([],x),x) := .rcd (.typ lblA (streamBody (.var .here) lblA) (streamBody (.var .here) lblA))
  let raw_core : PDot.Source.Defs (([],x),x) := .cons .nil (.typ lblA (streamBody (.var .here) lblA))
  let p_core : Path ([],x) := .sel (.var .here) lblCore
  let p_alias : Path ([],x) := .sel (.var .here) lblAlias
  let opened_core : ADefs ([],x) := .cons .nil (.typ lblA (streamBody p_core lblA))
  let T_mod : Ty ([],x) :=
    .and (.and (.rcd (.trm lblCore (.mu T_core)))
               (.rcd (.trm lblAlias (.sngl p_core))))
         (.rcd (.trm lblStep (.all .top (.sel p_alias.weaken lblA))))
  let Γz : Ctx ([],x) := Ctx.empty.consSelf T_mod true
  let Pcore_mu : PathCo ([],x) 0 := .sel (.cast (.var .here) (.andL (.andL .id))) lblCore
  let Pcore : PathCo ([],x) 0 := .cast Pcore_mu .unfold
  let Palias : PathCo ([],x) 0 := .sel (.cast (.var .here) (.andL (.andR .id))) lblAlias
  have htight : (Ty.mu T_core).tight = true := rfl
  have her_core : opened_core.erase = raw_core.substPath p_core := rfl
  have hsub_core : T_core.substPath p_core = .rcd (.typ lblA (streamBody p_core lblA) (streamBody p_core lblA)) := rfl
  have hop_core : TypedDefs Γz p_core opened_core (T_core.substPath p_core) := by
    rw [hsub_core]; exact .one .typ
  have hPcore_mu : PathCoTy Γz CoEnv.empty Pcore_mu (.mu T_core) :=
    .sel (.cast .var (.andL (.andL .id)))
  have hPcore_unfold : PathCoTy Γz CoEnv.empty Pcore
      (.rcd (.typ lblA (streamBody Pcore.path lblA) (streamBody Pcore.path lblA))) := by
    have hu := PathCoTy.cast hPcore_mu .unfold
    dsimp only [Pcore_mu, Pcore, PathCo.path] at hu ⊢
    rw [hsub_core] at hu
    exact hu
  have hPalias : PathCoTy Γz CoEnv.empty Palias (.sngl Pcore.path) :=
    .sel (.cast .var (.andL (.andR .id)))
  have hPp_pure : PurePath Γz.bare Pcore = true := by
    simp only [Pcore, Pcore_mu, PurePath, PureK, Γz, Ctx.consSelf, Bool.and_self]
  have hPa_pure : PurePath Γz.bare Palias = true := by
    simp only [Palias, PurePath, PureK, Γz, Ctx.consSelf, Bool.and_self]
  -- Cyclic coercion `z.core.A <: z.alias.A` via `cyclic_nested_alias_sub` (`SubFix.fix` + `boxDownPure` + `convSelB`)!
  obtain ⟨c_cyc0, hc_cyc0⟩ := cyclic_nested_alias_sub hPp_pure hPa_pure hPcore_unfold hPcore_unfold hPalias
  have hc_cyc : CoTy Γz CoEnv.empty none (.seq (.down Pcore lblA) c_cyc0)
      (streamBody p_core lblA) (.sel p_alias lblA) :=
    .seq (.down hPcore_unfold) hc_cyc0
  let c_cyc : Co ([],x) 0 := .seq (.down Pcore lblA) c_cyc0
  have hPalias_wk : PathCoTy ((Γz.cons .top false).cons .top false) CoEnv.empty
      Palias.weaken.weaken (.sngl p_core.weaken.weaken) := by
    have h1 := hPalias.rename (Γ2 := Γz.cons .top false) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx)
    have h2 := h1.rename (Γ2 := (Γz.cons .top false).cons .top false) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx)
    have hΦ : (CoEnv.empty.rename (Rename.succ (s := ([],x)) (k := .var))).rename
        (Rename.succ (s := (([],x),x)) (k := .var)) = CoEnv.empty := funext (fun i => Fin.elim0 i)
    rw [hΦ] at h2
    exact h2
  let c_alias_to_core : Co (([],x),x) 0 :=
    .fld lblStep (.all .id (.convSel true Palias.weaken.weaken p_core.weaken.weaken [] lblA))
  have hc_alias_to_core : CoTy (Γz.cons .top false) CoEnv.empty none c_alias_to_core
      (.rcd (.trm lblStep (.all .top (.sel p_alias.weaken.weaken lblA))))
      (streamBody p_core lblA).weaken := by
    refine .fld (.all .id ?_)
    have hΦ : (CoEnv.empty (s := (([],x),x))).weaken = CoEnv.empty := funext (fun i => Fin.elim0 i)
    rw [hΦ]
    exact .convSelF (bs := []) hPalias_wk
  have hc_cyc_wk : CoTy (Γz.cons .top false) CoEnv.empty none c_cyc.weaken
      (streamBody p_core lblA).weaken (.sel p_alias.weaken lblA) := by
    have h := hc_cyc.rename (Γ2 := Γz.cons .top false) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx)
    have hΦ : CoEnv.empty.rename (Rename.succ (s := ([],x)) (k := .var)) = CoEnv.empty :=
      funext (fun i => Fin.elim0 i)
    rw [hΦ] at h
    exact h
  let body : ATm (([],x),x) :=
    .cast (.path (.cast (.var (.there .here)) (.andR .id))) (.seq c_alias_to_core c_cyc.weaken)
  have hbody : TypedTm (Γz.cons .top false) body (.sel p_alias.weaken lblA) := by
    have hz : PathCoTy (Γz.cons .top false) CoEnv.empty (.cast (.var (.there .here)) (.andR .id))
        (.rcd (.trm lblStep (.all .top (.sel p_alias.weaken.weaken lblA)))) :=
      .cast .var (.andR .id)
    exact .cast (.path hz) (.seq hc_alias_to_core hc_cyc_wk)
  let ds_mod : ADefs ([],x) :=
    .cons (.cons (.cons .nil (.trm lblCore (.defnew T_core raw_core opened_core)))
                 (.trm lblAlias (.defp Pcore_mu)))
          (.trm lblStep (.deflam .top body .id))
  have hds_mod : TypedDefs Γz (.var .here) ds_mod T_mod :=
    .cons (.cons (.one (.new htight her_core hop_core)) (.path hPcore_mu) rfl)
          (.all hbody .id) rfl
  -- Closed program: `let z = ν(z : T_mod) { core = ..., alias = z.core, step = λ(u : ⊤) z } in z.step z`!
  have hval : TypedVal Ctx.empty (.new T_mod ds_mod) (.mu T_mod) := .new hds_mod
  have h_let_body : TypedTm (Ctx.empty.cons (.mu T_mod) false)
      (.cast (.app (.sel (.cast (.cast (.var .here) .unfold) (.andR .id)) lblStep) (.cast (.var .here) .top)) .top)
      .top := by
    have hPstep : PathCoTy (Ctx.empty.cons (.mu T_mod) false) CoEnv.empty
        (.sel (.cast (.cast (.var .here) .unfold) (.andR .id)) lblStep)
        (.all .top (.sel p_alias.weaken lblA)) := by
      have hu : PathCoTy (Ctx.empty.cons (.mu T_mod) false) CoEnv.empty
          (.cast (.var .here) .unfold) T_mod := by
        have h0 : PathCoTy (Ctx.empty.cons (.mu T_mod) false) CoEnv.empty
            (.cast (.var .here) .unfold) ((T_mod.rename Rename.succ.lift).substPath (.var .here)) :=
          .cast .var .unfold
        have heq : (T_mod.rename Rename.succ.lift).substPath (.var .here) = T_mod := by
          rw [Ty.substPath, ← Ty.subst_ofRename, Ty.subst_subst]
          have hc : (PathSubst.ofRename (Rename.succ (s := []) (k := .var)).lift).comp (PathSubst.one (.var .here)) =
              PathSubst.ofRename Rename.id := by apply PathSubst.funext'; intro y; cases y <;> rfl
          rw [hc, Ty.subst_ofRename, Ty.rename_id]
        rw [heq] at h0; exact h0
      exact .sel (.cast hu (.andR .id))
    have happ : TypedTm (Ctx.empty.cons (.mu T_mod) false)
        (.app (.sel (.cast (.cast (.var .here) .unfold) (.andR .id)) lblStep) (.cast (.var .here) .top))
        ((Ty.sel p_alias.weaken lblA).substPath (.var .here)) :=
      .app hPstep (.cast .var .top)
    exact .cast happ .top
  let prog : ATm [] := .lett (.val (.new T_mod ds_mod) .id)
    (.cast (.app (.sel (.cast (.cast (.var .here) .unfold) (.andR .id)) lblStep) (.cast (.var .here) .top)) .top)
  have hprog : TypedTm Ctx.empty prog .top := .lett (.val hval .id) h_let_body
  exact ⟨prog, .top, hprog, fun hreds => hprog.safety hreds⟩

end CoPDotFix.Examples

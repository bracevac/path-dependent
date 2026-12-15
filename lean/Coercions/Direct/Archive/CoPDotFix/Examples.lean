import Coercions.Direct.Archive.CoPDotFix.Safety
import Coercions.FC.PDot.Source.Programs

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
  let raw_core : PDot.Source.Defs (([],x),x) := .cons .nil (.typ lblA (streamBody (.var .here) lblA).eraseToPDot)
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

/-! ## 3. Native Union `Option = None ∨ Some`: covariance & executable safety -/

abbrev lblRun : Label := .trm 3
abbrev lblVal : Label := .trm 4
abbrev lblExtra : Label := .trm 5
abbrev lblTail : Label := .trm 6
abbrev lblListA : Label := .typ 2
abbrev lblListB : Label := .typ 3

/-- `None` branch: `{ run : ∀(u : ⊤) ⊤ }`. -/
abbrev NoneTy {s : Sig} : Ty s :=
  .rcd (.trm lblRun (.all .top .top))

/-- `Some[T]` branch: `{ run : ∀(u : ⊤) ⊤ } ∧ { val : T }`. -/
abbrev SomeTy {s : Sig} (T : Ty s) : Ty s :=
  .and NoneTy (.rcd (.trm lblVal T))

/-- Native union `Option[T] = None ∨ Some[T]`. -/
abbrev OptionTy {s : Sig} (T : Ty s) : Ty s :=
  .or NoneTy (SomeTy T)

/-- Covariant `Option` subtyping via `SubFix.case`, `SubFix.inl`, `SubFix.inr`, `SubFix.fld`:
for any `S <: T`, `Option[S] <: Option[T]`. -/
theorem option_covariant_sub {s : Sig} {Γ : Ctx s} {S T : Ty s}
    (hST : SubFix .free Γ CoEnv.empty none S T) :
    ∃ c : Co s 0, CoTy Γ CoEnv.empty none c (OptionTy S) (OptionTy T) := by
  have h : SubFix .free Γ CoEnv.empty none (OptionTy S) (OptionTy T) :=
    .case (.inl .id) (.inr (.pair (.andL .id) (.andR (.fld hST))))
  obtain ⟨c, hc, _⟩ := h.elab
  exact ⟨c, hc⟩

/-- Closed executable program using native `Option = None ∨ Some`:
allocates a `Some` object with a `Sub` payload (`{ val : ∀(u:⊤) ⊤ } ∧ { extra : ∀(u:⊤) ⊤ }`),
injects it into `Option[Sub]` via `Co.inr`, upcasts covariantly to `Option[Super]` via
`option_covariant_sub`, eliminates the union via `Co.case .id (.andL .id)` into `{ run : ∀(u:⊤) ⊤ }`,
and invokes `o.run o` — proved type-safe under `PDot.Source.Reds` + `PathSafe`. -/
theorem option_program_safe :
    ∃ (a : ATm []) (T : Ty []),
      TypedTm Ctx.empty a T ∧
      ∀ {c' : PDot.Source.Conf},
        PDot.Source.Reds ⟨[], .nil, a.erase⟩ c' →
        ((∃ c'', PDot.Source.Step c' c'') ∨
         (∃ v, c'.tm = .val v) ∨
         (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p)) := by
  let SuperTy : Ty [] := .rcd (.trm lblVal (.all .top .top))
  let SubTy : Ty [] := .and SuperTy (.rcd (.trm lblExtra (.all .top .top)))
  have hSubSuper : SubFix .free Ctx.empty CoEnv.empty none SubTy SuperTy := .andL .id
  obtain ⟨cOpt, hcOpt⟩ := option_covariant_sub hSubSuper
  -- Build a `Some[Sub]` object `ν(o) { run = λ(u:⊤) u, val = ν(v) { val = λ(u:⊤) u, extra = λ(u:⊤) u } }`.
  let T_elem : Ty (([],x),x) := .and (.rcd (.trm lblVal (.all .top .top))) (.rcd (.trm lblExtra (.all .top .top)))
  let raw_elem : PDot.Source.Defs (([],x),x) :=
    .cons (.cons .nil (.trm lblVal (.defv (.lam .top (.path (.var .here))))))
          (.trm lblExtra (.defv (.lam .top (.path (.var .here)))))
  let opened_elem : ADefs ([],x) :=
    .cons (.cons .nil (.trm lblVal (.deflam .top (.path (.var .here)) .id)))
          (.trm lblExtra (.deflam .top (.path (.var .here)) .id))
  let T_obj : Ty ([],x) := .and (.rcd (.trm lblRun (.all .top .top))) (.rcd (.trm lblVal (.mu T_elem)))
  let Γo : Ctx ([],x) := Ctx.empty.consSelf T_obj true
  have hop_elem : TypedDefs Γo (.sel (.var .here) lblVal) opened_elem (T_elem.substPath (.sel (.var .here) lblVal)) :=
    .cons (.one (.all (.path .var) .id)) (.all (.path .var) .id) rfl
  let ds_obj : ADefs ([],x) :=
    .cons (.cons .nil (.trm lblRun (.deflam .top (.path (.var .here)) .id)))
          (.trm lblVal (.defnew T_elem raw_elem opened_elem))
  have hds_obj : TypedDefs Γo (.var .here) ds_obj T_obj :=
    .cons (.one (.all (.path .var) .id)) (.new rfl rfl hop_elem) rfl
  have hval : TypedVal Ctx.empty (.new T_obj ds_obj) (.mu T_obj) := .new hds_obj
  -- Coerce `o : μ T_obj` into `Option[Sub]`, then covariantly into `Option[Super]`, then eliminate to `NoneTy`.
  let Γ1 : Ctx ([],x) := Ctx.empty.cons (.mu T_obj) true
  have hco_unfold : CoTy Γ1 CoEnv.empty (some (.var .here)) .unfold (Ty.mu T_obj).weaken T_obj := by
    have h0 : CoTy Γ1 CoEnv.empty (some (.var .here)) .unfold
        (.mu (T_obj.rename Rename.succ.lift)) ((T_obj.rename Rename.succ.lift).substPath (.var .here)) := .unfold
    have heq : (T_obj.rename Rename.succ.lift).substPath (.var .here) = T_obj := by
      rw [Ty.substPath, ← Ty.subst_ofRename, Ty.subst_subst]
      have hc : (PathSubst.ofRename (Rename.succ (s := []) (k := .var)).lift).comp (PathSubst.one (.var .here)) =
          PathSubst.ofRename Rename.id := by apply PathSubst.funext'; intro y; cases y <;> rfl
      rw [hc, Ty.subst_ofRename, Ty.rename_id]
    rw [heq] at h0; exact h0
  have hco_some : CoTy Γ1 CoEnv.empty (some (.var .here))
      (.pair (.andL .id) (.andR (.fld lblVal .unfold))) T_obj (SomeTy SubTy).weaken :=
    .pair (.andL .id) (.andR (.fld .unfold))
  have hco_inr : CoTy Γ1 CoEnv.empty (some (.var .here)) (.inr .id)
      (SomeTy SubTy).weaken (OptionTy SubTy).weaken := .inr .id
  have hcOpt_wk : CoTy Γ1 CoEnv.empty (some (.var .here)) cOpt.weaken
      (OptionTy SubTy).weaken (OptionTy SuperTy).weaken := by
    have h := hcOpt.rename (Γ2 := Γ1) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx)
    have hΦ : CoEnv.empty.rename (Rename.succ (s := []) (k := .var)) = CoEnv.empty := funext (fun i => Fin.elim0 i)
    rw [hΦ] at h; exact h.anySubject _
  let c_to_opt : Co ([],x) 0 := .seq (.seq (.seq .unfold (.pair (.andL .id) (.andR (.fld lblVal .unfold)))) (.inr .id)) cOpt.weaken
  have hc_to_opt : CoTy Γ1 CoEnv.empty (some (.var .here)) c_to_opt (Ty.mu T_obj).weaken (OptionTy SuperTy).weaken :=
    .seq (.seq (.seq hco_unfold hco_some) hco_inr) hcOpt_wk
  -- Eliminate `Option[Super]` via `Co.case .id (.andL .id)` into `{ run : ∀(u:⊤) ⊤ }` and invoke `o.run o`!
  let c_elim : Co ([],x) 0 := .case .id (.andL .id)
  have hbody : TypedTm (Ctx.empty.cons (OptionTy SuperTy) false)
      (.app (.sel (.cast (.var .here) c_elim) lblRun) (.cast (.var .here) .top)) .top := by
    have hP : PathCoTy (Ctx.empty.cons (OptionTy SuperTy) false) CoEnv.empty
        (.sel (.cast (.var .here) c_elim) lblRun) (.all .top .top) :=
      .sel (.cast .var (.case .id (.andL .id)))
    exact .app hP (.cast .var .top)
  let prog : ATm [] := .lett (.val (.new T_obj ds_obj) c_to_opt)
    (.app (.sel (.cast (.var .here) c_elim) lblRun) (.cast (.var .here) .top))
  have hprog : TypedTm Ctx.empty prog .top := .lett (.val hval hc_to_opt) hbody
  exact ⟨prog, .top, hprog, fun hreds => hprog.safety hreds⟩

/-! ## 4. Covariant Cyclic Recursive Union `List = Nil ∨ Cons` (`m.List[Sub] <: n.List[Super]`)

Recursive linked list represented as a native union inside cyclic pDOT abstract type members:
- `NilTy = { run : ∀(u : ⊤) ⊤ }`
- `ConsTy Elem p L = { run : ∀(u : ⊤) (Elem ∧ { tail : p.L }) }`
- `listBody Elem p L = NilTy ∨ ConsTy Elem p L`

`cyclic_list_covariant_sub` proves **covariant cyclic subtyping `m.List[S] <: n.List[T]`** for
*arbitrary* element subtyping `S <: T` (`CoTy Γ CoEnv.empty none cST S T`), combining:
- `Co.fix` (Park induction) + `Co.boxDown` (sealed recursive folding at `n.List[T]`)
- `Co.inr` / `Co.inl` (lazy union wrappers, guarded in `ProdPair`!)
- `Co.case` (union elimination inside the `Cons` body, switching to `.free` under `Co.all`)!
`cyclic_list_program_safe` executes a closed program that builds a `Cons` cell in `m.List[Sub]`,
coerces it into `m.List[Super]` via `cyclic_list_covariant_sub`, eliminates the union via `Co.case`,
and applies `l.run l` — proved type-safe directly on `PDot.Source.Reds` + `PathSafe`. -/

/-- `Cons[Elem]` cell for a cyclic list `p.L`:
`{ run : ∀(u : ⊤) (Elem ∧ { tail : p.L }) }`. -/
abbrev ConsTy {s : Sig} (Elem : Ty s) (p : Path s) (L : Label) : Ty s :=
  .rcd (.trm lblRun (.all .top (.and Elem.weaken (.rcd (.trm lblTail (.sel p.weaken L))))))

/-- Recursive union body `List[Elem] = Nil ∨ Cons[Elem]`. -/
abbrev listBody {s : Sig} (Elem : Ty s) (p : Path s) (L : Label) : Ty s :=
  .or NoneTy (ConsTy Elem p L)

/-- **Covariant cyclic recursive union subtyping (`m.List[S] <: n.List[T]`):**
for any element coercion `cST : S <: T`, cyclic `Pp.LA = Nil ∨ Cons[S, Pp.LA]`, and
pure cyclic `Pq.LB = Nil ∨ Cons[T, Pq.LB]`, produces a closed coercion `Pp.LA <: Pq.LB`. -/
theorem cyclic_list_covariant_sub {s : Sig} {Γ : Ctx s} {LA LB : Label}
    {S T : Ty s} {cST : Co s 0} {Pp Pq : PathCo s 0}
    (hPq_pure : PurePath Γ.bare Pq = true)
    (hPp : PathCoTy Γ CoEnv.empty Pp (.rcd (.typ LA (listBody S Pp.path LA) (listBody S Pp.path LA))))
    (hPq : PathCoTy Γ CoEnv.empty Pq (.rcd (.typ LB (listBody T Pq.path LB) (listBody T Pq.path LB))))
    (hcST : CoTy Γ CoEnv.empty none cST S T) :
    ∃ c : Co s 0, CoTy Γ CoEnv.empty none c (.sel Pp.path LA) (.sel Pq.path LB) := by
  let f0 : Fin 0 → Fin 1 := Fin.elim0
  let Φ1 : CoEnv s 1 := CoEnv.empty.cons (none, ConsTy S Pp.path LA, .sel Pq.path LB)
  -- Helper: weaken `Pp`, `Pq`, and `cST` into `(Γ.cons .top false, Φ1.weaken)`.
  have hPp_wk : PathCoTy (Γ.cons .top false) Φ1.weaken (Pp.weaken.crename f0)
      (.rcd (.typ LA (listBody S Pp.path LA).weaken (listBody S Pp.path LA).weaken)) := by
    have h1 := hPp.rename (Γ2 := Γ.cons .top false) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx)
    exact h1.crename (fun i => Fin.elim0 i)
  have hPq_wk : PathCoTy (Γ.cons .top false) Φ1.weaken (Pq.weaken.crename f0)
      (.rcd (.typ LB (listBody T Pq.path LB).weaken (listBody T Pq.path LB).weaken)) := by
    have h1 := hPq.rename (Γ2 := Γ.cons .top false) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx)
    exact h1.crename (fun i => Fin.elim0 i)
  have hPp_path : (Pp.weaken.crename f0).path = Pp.path.weaken := by
    rw [PathCo.path_crename, PathCo.weaken, PathCo.path_rename]; rfl
  have hPq_path : (Pq.weaken.crename f0).path = Pq.path.weaken := by
    rw [PathCo.path_crename, PathCo.weaken, PathCo.path_rename]; rfl
  have hcST_wk : CoTy (Γ.cons .top false) Φ1.weaken none (cST.weaken.crename f0) S.weaken T.weaken := by
    have h1 := hcST.rename (Γ2 := Γ.cons .top false) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx)
    exact h1.crename (fun i => Fin.elim0 i)
  -- Step 1: inside `all` (free mode), build `Pp.LA <: Pq.LB` using `up` + `case` (`Nil` via `down`/`inl`, `Cons` via `cvar 0`).
  have hup_wk : CoTy (Γ.cons .top false) Φ1.weaken none (.up (Pp.weaken.crename f0) LA)
      (.sel Pp.path.weaken LA) (listBody S Pp.path LA).weaken := by
    have h0 : CoTy (Γ.cons .top false) Φ1.weaken none (.up (Pp.weaken.crename f0) LA)
        (.sel (Pp.weaken.crename f0).path LA) (listBody S Pp.path LA).weaken := .up hPp_wk
    rw [hPp_path] at h0; exact h0
  have hdown_wk : CoTy (Γ.cons .top false) Φ1.weaken none (.down (Pq.weaken.crename f0) LB)
      (listBody T Pq.path LB).weaken (.sel Pq.path.weaken LB) := by
    have h0 : CoTy (Γ.cons .top false) Φ1.weaken none (.down (Pq.weaken.crename f0) LB)
        (listBody T Pq.path LB).weaken (.sel (Pq.weaken.crename f0).path LB) := .down hPq_wk
    rw [hPq_path] at h0; exact h0
  let c_nil_wk : Co (s,x) 1 := .seq (.inl .id) (.down (Pq.weaken.crename f0) LB)
  have hc_nil_wk : CoTy (Γ.cons .top false) Φ1.weaken none c_nil_wk NoneTy (.sel Pq.path.weaken LB) :=
    .seq (.inl .id) hdown_wk
  have hc_cvar_wk : CoTy (Γ.cons .top false) Φ1.weaken none (.cvar 0)
      (ConsTy S Pp.path LA).weaken (.sel Pq.path.weaken LB) :=
    .cvar (i := 0) (o' := none) rfl (.inl rfl)
  let c_rec_tail : Co (s,x) 1 := .seq (.up (Pp.weaken.crename f0) LA) (.case c_nil_wk (.cvar 0))
  have hc_rec_tail : CoTy (Γ.cons .top false) Φ1.weaken none c_rec_tail
      (.sel Pp.path.weaken LA) (.sel Pq.path.weaken LB) :=
    .seq hup_wk (.case hc_nil_wk hc_cvar_wk)
  let c_pair : Co (s,x) 1 := .pair (.andL (cST.weaken.crename f0)) (.andR (.fld lblTail c_rec_tail))
  have hc_pair : CoTy (Γ.cons .top false) Φ1.weaken none c_pair
      (.and S.weaken (.rcd (.trm lblTail (.sel Pp.path.weaken LA))))
      (.and T.weaken (.rcd (.trm lblTail (.sel Pq.path.weaken LB)))) :=
    .pair (.andL hcST_wk) (.andR (.fld hc_rec_tail))
  -- Step 2: guard with `boxDown` + `inr` + `fld` + `all` to satisfy `ProdSpine Γ.bare` for `Co.fix`!
  have hPq1 : PathCoTy Γ Φ1 (Pq.crename f0)
      (.rcd (.typ LB (listBody T Pq.path LB) (listBody T Pq.path LB))) :=
    hPq.crename (fun i => Fin.elim0 i)
  have hPq1_pure : PurePath Γ.bare (Pq.crename f0) = true := by
    rw [PurePath_crename]; exact hPq_pure
  have hPq1_path : (Pq.crename f0).path = Pq.path := PathCo.path_crename Pq f0
  let c_body : Co s 1 := .boxDown (Pq.crename f0) LB (.inr (.fld lblRun (.all .id c_pair)))
  have hc_body : CoTy Γ Φ1 none c_body (ConsTy S Pp.path LA) (.sel Pq.path LB) := by
    have h0 : CoTy Γ Φ1 none c_body (ConsTy S Pp.path LA) (.sel (Pq.crename f0).path LB) :=
      .boxDown hPq1 (.inr (.fld (.all .id hc_pair)))
    rw [hPq1_path] at h0; exact h0
  have hspine : ProdSpine Γ.bare c_body = true := by
    have hp_pair := hc_pair.prodValid
    have hbare : (Γ.cons .top false).bare = liftCoerced Γ.bare := funext (fun x => by cases x <;> rfl)
    rw [hbare] at hp_pair
    simp only [c_body, ProdSpine, ProdPair, ProdValid, hPq1_pure, hp_pair, Bool.and_self]
  have hc_fix : CoTy Γ CoEnv.empty none (.fix c_body) (ConsTy S Pp.path LA) (.sel Pq.path LB) :=
    .fix hspine hc_body (.inl rfl)
  -- Step 3: outer `up` + `case` (`Nil` → `down`/`inl`, `Cons` → `Co.fix c_body`).
  let c_full : Co s 0 := .seq (.up Pp LA) (.case (.seq (.inl .id) (.down Pq LB)) (.fix c_body))
  have hc_full : CoTy Γ CoEnv.empty none c_full (.sel Pp.path LA) (.sel Pq.path LB) :=
    .seq (.up hPp) (.case (.seq (.inl .id) (.down hPq)) hc_fix)
  exact ⟨c_full, hc_full⟩

/-- Pure source `SubFix` derivation of covariant cyclic `List` width subtyping
(`m.List[A ∧ B] <: n.List[A]`): exercises `SubFix.fix`, `SubFix.boxDownPure`, `SubFix.inr`,
`SubFix.fld`, `SubFix.all`, `SubFix.pair`, `SubFix.andL`, `SubFix.andR`, `SubFix.upFree`,
`SubFix.case`, `SubFix.inl`, `SubFix.downFree`, and `SubFix.cvar`. -/
def cyclic_list_width_subFix {s : Sig} {Γ : Ctx s} {LA LB : Label}
    {A B : Ty s} {Pp Pq : PathCo s 0}
    (hPq_pure : PurePath Γ.bare Pq = true)
    (hPp : PathCoTy Γ CoEnv.empty Pp (.rcd (.typ LA (listBody (.and A B) Pp.path LA) (listBody (.and A B) Pp.path LA))))
    (hPq : PathCoTy Γ CoEnv.empty Pq (.rcd (.typ LB (listBody A Pq.path LB) (listBody A Pq.path LB)))) :
    SubFix .free Γ CoEnv.empty none (.sel Pp.path LA) (.sel Pq.path LB) := by
  let f0 : Fin 0 → Fin 1 := Fin.elim0
  let Φ1 : CoEnv s 1 := CoEnv.empty.cons (none, ConsTy (.and A B) Pp.path LA, .sel Pq.path LB)
  have hfix : SubFix .free Γ CoEnv.empty none (ConsTy (.and A B) Pp.path LA) (.sel Pq.path LB) := by
    refine .fix (o' := none) ?_ (.inl rfl)
    have hPq1 : PathCoTy Γ Φ1 (Pq.crename f0)
        (.rcd (.typ LB (listBody A Pq.path LB) (listBody A Pq.path LB))) :=
      hPq.crename (fun i => Fin.elim0 i)
    have hPq1_pure : PurePath Γ.bare (Pq.crename f0) = true := by
      rw [PurePath_crename]; exact hPq_pure
    have hPq1_path : (Pq.crename f0).path = Pq.path := PathCo.path_crename Pq f0
    have hstep : SubFix .pair Γ Φ1 none (ConsTy (.and A B) Pp.path LA) (listBody A Pq.path LB) := by
      refine .inr (.fld (.all .id (.pair (.andL (.andL .id)) (.andR (.fld ?_)))))
      have hPp_wk : PathCoTy (Γ.cons .top false) Φ1.weaken (Pp.weaken.crename f0)
          (.rcd (.typ LA (listBody (.and A B) Pp.path LA).weaken (listBody (.and A B) Pp.path LA).weaken)) := by
        have h1 := hPp.rename (Γ2 := Γ.cons .top false) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx)
        exact h1.crename (fun i => Fin.elim0 i)
      have hPq_wk : PathCoTy (Γ.cons .top false) Φ1.weaken (Pq.weaken.crename f0)
          (.rcd (.typ LB (listBody A Pq.path LB).weaken (listBody A Pq.path LB).weaken)) := by
        have h1 := hPq.rename (Γ2 := Γ.cons .top false) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx)
        exact h1.crename (fun i => Fin.elim0 i)
      have hPp_path : (Pp.weaken.crename f0).path = Pp.path.weaken := by
        rw [PathCo.path_crename, PathCo.weaken, PathCo.path_rename]; rfl
      have hPq_path : (Pq.weaken.crename f0).path = Pq.path.weaken := by
        rw [PathCo.path_crename, PathCo.weaken, PathCo.path_rename]; rfl
      have hup : SubFix .free (Γ.cons .top false) Φ1.weaken none
          (.sel Pp.path.weaken LA) (listBody (.and A B) Pp.path LA).weaken := by
        have h0 : SubFix .free (Γ.cons .top false) Φ1.weaken none
            (.sel (Pp.weaken.crename f0).path LA) (listBody (.and A B) Pp.path LA).weaken := .upFree hPp_wk
        rw [hPp_path] at h0; exact h0
      have hdown : SubFix .free (Γ.cons .top false) Φ1.weaken none
          (listBody A Pq.path LB).weaken (.sel Pq.path.weaken LB) := by
        have h0 : SubFix .free (Γ.cons .top false) Φ1.weaken none
            (listBody A Pq.path LB).weaken (.sel (Pq.weaken.crename f0).path LB) := .downFree hPq_wk
        rw [hPq_path] at h0; exact h0
      exact .seq hup (.case (.seq (.inl .id) hdown) (.cvar (i := 0) (o' := none) rfl (.inl rfl) (by decide)))
    have hbd : SubFix .spine Γ Φ1 none (ConsTy (.and A B) Pp.path LA) (.sel (Pq.crename f0).path LB) :=
      .boxDownPure hPq1_pure hPq1 hstep
    rw [hPq1_path] at hbd; exact hbd
  exact .seq (.upFree hPp) (.case (.seq (.inl .id) (.downFree hPq)) hfix)

/-- Closed executable program exercising covariant cyclic union `List = Nil ∨ Cons`:
allocates a module `m` defining cyclic `m.ListSub = Nil ∨ Cons[Sub]` and
`m.ListSuper = Nil ∨ Cons[Super]` plus a concrete `nilCell` and 1-element `consCell`,
injects `consCell` into `m.ListSub`, coerces it covariantly into `m.ListSuper` via
`cyclic_list_covariant_sub` (`Co.fix` + `Co.boxDown` + `Co.case` + `Co.inl` + `Co.inr`),
eliminates `m.ListSuper` via `Co.case` into `{ run : ∀(u:⊤) ⊤ }`, and invokes `l.run l` —
proved type-safe directly on `PDot.Source.Reds` + `PathSafe`. -/
theorem cyclic_list_program_safe :
    ∃ (a : ATm []) (T : Ty []),
      TypedTm Ctx.empty a T ∧
      ∀ {c' : PDot.Source.Conf},
        PDot.Source.Reds ⟨[], .nil, a.erase⟩ c' →
        ((∃ c'', PDot.Source.Step c' c'') ∨
         (∃ v, c'.tm = .val v) ∨
         (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p)) := by
  let SuperTy : Ty ([],x) := .rcd (.trm lblVal (.all .top .top))
  let SubTy : Ty ([],x) := .and SuperTy (.rcd (.trm lblExtra (.all .top .top)))
  let p_self : Path ([],x) := .var .here
  let T_mod : Ty ([],x) :=
    .and (.and (.rcd (.typ lblListA (listBody SubTy p_self lblListA) (listBody SubTy p_self lblListA)))
               (.rcd (.typ lblListB (listBody SuperTy p_self lblListB) (listBody SuperTy p_self lblListB))))
         (.rcd (.trm lblRun (.all .top (.sel p_self.weaken lblListB))))
  let Γm : Ctx ([],x) := Ctx.empty.consSelf T_mod true
  let PmA : PathCo ([],x) 0 := .cast (.var .here) (.andL (.andL .id))
  let PmB : PathCo ([],x) 0 := .cast (.var .here) (.andL (.andR .id))
  have hPmA : PathCoTy Γm CoEnv.empty PmA
      (.rcd (.typ lblListA (listBody SubTy PmA.path lblListA) (listBody SubTy PmA.path lblListA))) :=
    .cast .var (.andL (.andL .id))
  have hPmB : PathCoTy Γm CoEnv.empty PmB
      (.rcd (.typ lblListB (listBody SuperTy PmB.path lblListB) (listBody SuperTy PmB.path lblListB))) :=
    .cast .var (.andL (.andR .id))
  have hPmB_pure : PurePath Γm.bare PmB = true := by
    simp only [PmB, PurePath, PureK, Γm, Ctx.consSelf, Bool.and_self]
  -- Obtain the covariant cyclic list coercion `m.ListSub <: m.ListSuper`!
  obtain ⟨c_list, hc_list⟩ := cyclic_list_covariant_sub hPmB_pure hPmA hPmB (.andL .id)
  -- Build `m.run = λ(u : ⊤) (let nilObj = ν(n){ run = λ(w:⊤) w } in (nilObj : m.ListSub) : m.ListSuper)`
  let Γu : Ctx (([],x),x) := Γm.cons .top false
  have hPmA_wk : PathCoTy Γu CoEnv.empty PmA.weaken
      (.rcd (.typ lblListA (listBody SubTy p_self lblListA).weaken (listBody SubTy p_self lblListA).weaken)) := by
    have h := hPmA.rename (Γ2 := Γu) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx)
    have hΦ : CoEnv.empty.rename (Rename.succ (s := ([],x)) (k := .var)) = CoEnv.empty := funext (fun i => Fin.elim0 i)
    rw [hΦ] at h; exact h
  have hc_list_wk : CoTy Γu CoEnv.empty none c_list.weaken
      (.sel p_self.weaken lblListA) (.sel p_self.weaken lblListB) := by
    have h := hc_list.rename (Γ2 := Γu) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx)
    have hΦ : CoEnv.empty.rename (Rename.succ (s := ([],x)) (k := .var)) = CoEnv.empty := funext (fun i => Fin.elim0 i)
    rw [hΦ] at h; exact h
  -- Construct a 1-element `Cons` cell:
  -- `ν(c) { run = λ(w:⊤) (let n = (ν(n){ run = λ(x:⊤) x } : m.ListSub) in let p = ν(p){ val = λ(x:⊤) x, extra = λ(x:⊤) x, tail = n } in p) }`
  -- inject it into `m.ListSub` via `Co.inr`, coerce covariantly via `c_list` (`Co.fix` + `Co.boxDown`), and return `m.ListSuper`!
  let Γw : Ctx ((([],x),x),x) := Γu.cons .top false
  -- 1. Build `nilVal : m.ListSub` in `Γw`.
  let T_nil : Ty (((([],x),x),x),x) := .rcd (.trm lblRun (.all .top .top))
  let ds_nil : ADefs (((([],x),x),x),x) := .cons .nil (.trm lblRun (.deflam .top (.path (.var .here)) .id))
  have hval_nil : TypedVal Γw (.new T_nil ds_nil) (.mu T_nil) :=
    .new (.one (.all (.path .var) .id))
  have hPmA_wk2 : PathCoTy (Γw.cons (.mu T_nil) true) CoEnv.empty PmA.weaken.weaken.weaken
      (.rcd (.typ lblListA (listBody SubTy p_self lblListA).weaken.weaken.weaken (listBody SubTy p_self lblListA).weaken.weaken.weaken)) := by
    have h1 := hPmA_wk.rename (Γ2 := Γw) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx)
    have h2 := h1.rename (Γ2 := Γw.cons (.mu T_nil) true) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx)
    have hΦ : (CoEnv.empty.rename (Rename.succ (s := (([],x),x)) (k := .var))).rename
        (Rename.succ (s := ((([],x),x),x)) (k := .var)) = CoEnv.empty := funext (fun i => Fin.elim0 i)
    rw [hΦ] at h2; exact h2
  let c_nil_to_sub : Co (((([],x),x),x),x) 0 :=
    .seq (.seq .unfold (.inl .id)) (.down PmA.weaken.weaken.weaken lblListA)
  have hc_nil_to_sub : CoTy (Γw.cons (.mu T_nil) true) CoEnv.empty (some (.var .here)) c_nil_to_sub
      (Ty.mu T_nil).weaken (Ty.sel p_self.weaken.weaken lblListA).weaken :=
    .seq (.seq .unfold (.inl .id)) (.down hPmA_wk2)
  -- 2. Given `n : m.ListSub` (`Γn`), build `p = ν(p) { val = ..., extra = ..., tail = n }` and type `p : Sub ∧ { tail : m.ListSub }`.
  let Γn : Ctx (((([],x),x),x),x) := Γw.cons (.sel p_self.weaken.weaken lblListA) false
  let T_pair : Ty ((((([],x),x),x),x),x) :=
    .and (.and (.rcd (.trm lblVal (.all .top .top))) (.rcd (.trm lblExtra (.all .top .top))))
         (.rcd (.trm lblTail (.sngl (.var (.there .here)))))
  let ds_pair : ADefs ((((([],x),x),x),x),x) :=
    .cons (.cons (.cons .nil (.trm lblVal (.deflam .top (.path (.var .here)) .id)))
                 (.trm lblExtra (.deflam .top (.path (.var .here)) .id)))
          (.trm lblTail (.defp (.var (.there .here))))
  have hval_pair : TypedVal Γn (.new T_pair ds_pair) (.mu T_pair) :=
    .new (.cons (.cons (.one (.all (.path .var) .id)) (.all (.path .var) .id) rfl) (.path .var) rfl)
  let Γp : Ctx ((((([],x),x),x),x),x) := Γn.cons (.mu T_pair) false
  have hp_unfold : PathCoTy Γp CoEnv.empty (.cast (.var .here) .unfold) T_pair := by
    have h0 : PathCoTy Γp CoEnv.empty (.cast (.var .here) .unfold)
        ((T_pair.rename Rename.succ.lift).substPath (.var .here)) := .cast .var .unfold
    have heq : (T_pair.rename Rename.succ.lift).substPath (.var .here) = T_pair := by
      rw [Ty.substPath, ← Ty.subst_ofRename, Ty.subst_subst]
      have hc : (PathSubst.ofRename (Rename.succ (s := (((([],x),x),x),x)) (k := .var)).lift).comp (PathSubst.one (.var .here)) =
          PathSubst.ofRename Rename.id := by apply PathSubst.funext'; intro y; cases y <;> rfl
      rw [hc, Ty.subst_ofRename, Ty.rename_id]
    rw [heq] at h0; exact h0
  let P_res : PathCo ((((([],x),x),x),x),x) 0 :=
    .both (.cast (.cast (.var .here) .unfold) (.andL .id))
          (.fldI (.var .here) lblTail (.sngl (.sel (.cast (.cast (.var .here) .unfold) (.andR .id)) lblTail) (.var (.there .here))))
  have hP_res : PathCoTy Γp CoEnv.empty P_res
      (.and SubTy.weaken.weaken.weaken.weaken (.rcd (.trm lblTail (.sel p_self.weaken.weaken.weaken.weaken lblListA)))) :=
    .both (.cast hp_unfold (.andL .id))
          (.fldI (.sngl (.sel (.cast hp_unfold (.andR .id))) .var) rfl) rfl
  let run_body : ATm ((([],x),x),x) :=
    .lett (.val (.new T_nil ds_nil) c_nil_to_sub)
          (.lett (.val (.new T_pair ds_pair) .id) (.path P_res))
  have hrun_body : TypedTm Γw run_body
      (.and SubTy.weaken.weaken (.rcd (.trm lblTail (.sel p_self.weaken.weaken lblListA)))) :=
    .lett (.val hval_nil hc_nil_to_sub) (.lett (.val hval_pair .id) (.path hP_res))
  -- 3. Wrap `run_body` in `consCell = ν(c) { run = λ(w:⊤) run_body }`, inject via `Co.inr`, coerce via `c_list`!
  let T_cons : Ty ((([],x),x),x) := ConsTy SubTy.weaken.weaken p_self.weaken.weaken lblListA
  let ds_cons : ADefs ((([],x),x),x) := .cons .nil (.trm lblRun (.deflam .top (run_body.rename Rename.succ.lift) .id))
  have hval_cons : TypedVal Γu (.new T_cons ds_cons) (.mu T_cons) := by
    refine .new (.one (.all ?_ .id))
    have h := hrun_body.rename (Γ2 := (Γu.consSelf T_cons true).cons .top false) (ρ := Rename.succ.lift)
      (fun x => by
        cases x with
        | here => rfl
        | there y => exact (Ty.weaken_rename (Γu.lookup y) Rename.succ).symm)
      (fun x hx => by cases x with | here => cases hx | there y => exact hx)
    exact h
  let c_cons_to_sub : Co ((([],x),x),x) 0 :=
    .seq (.seq .unfold (.inr .id)) (.down PmA.weaken.weaken lblListA)
  have hc_cons_to_sub : CoTy (Γu.cons (.mu T_cons) true) CoEnv.empty (some (.var .here)) c_cons_to_sub
      (Ty.mu T_cons).weaken (Ty.sel p_self.weaken lblListA).weaken := by
    have hPmA_wk2c : PathCoTy (Γu.cons (.mu T_cons) true) CoEnv.empty PmA.weaken.weaken
        (.rcd (.typ lblListA (listBody SubTy p_self lblListA).weaken.weaken (listBody SubTy p_self lblListA).weaken.weaken)) := by
      have h := hPmA_wk.rename (Γ2 := Γu.cons (.mu T_cons) true) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx)
      have hΦ : CoEnv.empty.rename (Rename.succ (s := (([],x),x)) (k := .var)) = CoEnv.empty := funext (fun i => Fin.elim0 i)
      rw [hΦ] at h; exact h
    have hdown : CoTy (Γu.cons (.mu T_cons) true) CoEnv.empty (some (.var .here))
        (.down PmA.weaken.weaken lblListA)
        (listBody SubTy p_self lblListA).weaken.weaken (.sel p_self.weaken.weaken lblListA) := .down hPmA_wk2c
    have hunf : CoTy (Γu.cons (.mu T_cons) true) CoEnv.empty (some (.var .here)) .unfold
        (Ty.mu T_cons).weaken (ConsTy SubTy p_self lblListA).weaken.weaken := by
      have h0 : CoTy (Γu.cons (.mu T_cons) true) CoEnv.empty (some (.var .here)) .unfold
          (.mu (T_cons.rename Rename.succ.lift)) ((T_cons.rename Rename.succ.lift).substPath (.var .here)) := .unfold
      exact h0
    exact .seq (.seq hunf (.inr .id)) hdown
  let body_run : ATm (([],x),x) := .cast (.val (.new T_cons ds_cons) c_cons_to_sub) c_list.weaken
  have hbody_run : TypedTm Γu body_run (.sel p_self.weaken lblListB) :=
    .cast (.val hval_cons hc_cons_to_sub) hc_list_wk
  let ds_mod : ADefs ([],x) :=
    .cons (.cons (.cons .nil (.typ lblListA (listBody SubTy p_self lblListA)))
                 (.typ lblListB (listBody SuperTy p_self lblListB)))
          (.trm lblRun (.deflam .top body_run .id))
  have hds_mod : TypedDefs Γm (.var .here) ds_mod T_mod :=
    .cons (.cons (.one .typ) .typ rfl) (.all hbody_run .id) rfl
  have hval_mod : TypedVal Ctx.empty (.new T_mod ds_mod) (.mu T_mod) := .new hds_mod
  -- Closed program: `let m = ν(m : T_mod) ... in let l = m.run m in ((l : m.ListSuper -> { run : ∀(u:⊤) ⊤ }).run l)`!
  let Γ1 : Ctx ([],x) := Ctx.empty.cons (.mu T_mod) false
  have hm_unfold : PathCoTy Γ1 CoEnv.empty (.cast (.var .here) .unfold) T_mod := by
    have h0 : PathCoTy Γ1 CoEnv.empty (.cast (.var .here) .unfold)
        ((T_mod.rename Rename.succ.lift).substPath (.var .here)) := .cast .var .unfold
    have heq : (T_mod.rename Rename.succ.lift).substPath (.var .here) = T_mod := by
      rw [Ty.substPath, ← Ty.subst_ofRename, Ty.subst_subst]
      have hc : (PathSubst.ofRename (Rename.succ (s := []) (k := .var)).lift).comp (PathSubst.one (.var .here)) =
          PathSubst.ofRename Rename.id := by apply PathSubst.funext'; intro y; cases y <;> rfl
      rw [hc, Ty.subst_ofRename, Ty.rename_id]
    rw [heq] at h0; exact h0
  have hrun_app : TypedTm Γ1
      (.app (.sel (.cast (.cast (.var .here) .unfold) (.andR .id)) lblRun) (.cast (.var .here) .top))
      (.sel (.var .here) lblListB) :=
    .app (.sel (.cast hm_unfold (.andR .id))) (.cast .var .top)
  let Γ2 : Ctx (([],x),x) := Γ1.cons (.sel (.var .here) lblListB) false
  have hPmB_2 : PathCoTy Γ2 CoEnv.empty (.cast (.cast (.var (.there .here)) .unfold) (.andL (.andR .id)))
      (.rcd (.typ lblListB (listBody SuperTy p_self lblListB).weaken (listBody SuperTy p_self lblListB).weaken)) := by
    have h1 := hm_unfold.rename (Γ2 := Γ2) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx)
    have hΦ : CoEnv.empty.rename (Rename.succ (s := ([],x)) (k := .var)) = CoEnv.empty := funext (fun i => Fin.elim0 i)
    rw [hΦ] at h1
    exact .cast h1 (.andL (.andR .id))
  -- Unseal `l : m.ListSuper`, eliminate `Nil ∨ Cons[Super]` via `Co.case` to `{ run : ∀(u:⊤) ⊤ }`, and call `l.run l`!
  let c_elim_list : Co (([],x),x) 0 :=
    .seq (.up (.cast (.cast (.var (.there .here)) .unfold) (.andL (.andR .id))) lblListB)
         (.case .id (.fld lblRun (.all .id .top)))
  have hcall : TypedTm Γ2
      (.app (.sel (.cast (.var .here) c_elim_list) lblRun) (.cast (.var .here) .top)) .top := by
    have hP : PathCoTy Γ2 CoEnv.empty (.sel (.cast (.var .here) c_elim_list) lblRun) (.all .top .top) :=
      .sel (.cast .var (.seq (.up hPmB_2) (.case .id (.fld (.all .id .top)))))
    exact .app hP (.cast .var .top)
  let prog : ATm [] :=
    .lett (.val (.new T_mod ds_mod) .id)
      (.lett (.app (.sel (.cast (.cast (.var .here) .unfold) (.andR .id)) lblRun) (.cast (.var .here) .top))
             (.app (.sel (.cast (.var .here) c_elim_list) lblRun) (.cast (.var .here) .top)))
  have hprog : TypedTm Ctx.empty prog .top := .lett (.val hval_mod .id) (.lett hrun_app hcall)
  exact ⟨prog, .top, hprog, fun hreds => hprog.safety hreds⟩

/-! ## 5. Union Distributivity (`distL`, derived `distR`) and Free Unfolding (`unfoldFree`) -/

/-- Right-hand union distributivity `U ∧ (S1 ∨ S2) <: (U ∧ S1) ∨ (U ∧ S2)`, derived from
`SubFix.distL` plus intersection commutativity (`pair`/`andL`/`andR`) and `case`. -/
def union_distR_subFix {s : Sig} {Γ : Ctx s} {Φ : CoEnv s n} {o : Option (Path s)}
    (U S1 S2 : Ty s) :
    SubFix .free Γ Φ o (.and U (.or S1 S2)) (.or (.and U S1) (.and U S2)) :=
  .seq (.pair (.andR .id) (.andL .id))
    (.seq .distL
      (.case (.inl (.pair (.andR .id) (.andL .id)))
             (.inr (.pair (.andR .id) (.andL .id)))))

theorem union_distR_typed {s : Sig} {Γ : Ctx s} {Φ : CoEnv s n} {o : Option (Path s)}
    (U S1 S2 : Ty s) :
    CoTy Γ Φ o (union_distR_subFix (Γ := Γ) (Φ := Φ) (o := o) U S1 S2).elabCo
      (.and U (.or S1 S2)) (.or (.and U S1) (.and U S2)) :=
  (union_distR_subFix (Γ := Γ) (Φ := Φ) (o := o) U S1 S2).elabCo_typed.1

/-- Non-dependent recursive unfolding `μ(z. T↑) <: T` at any subject `o` (including `none`). -/
def unfoldFree_subFix {s : Sig} {Γ : Ctx s} {Φ : CoEnv s n} {o : Option (Path s)} (T : Ty s) :
    SubFix .free Γ Φ o (.mu T.weaken) T :=
  .unfoldFree

theorem unfoldFree_typed {s : Sig} {Γ : Ctx s} {Φ : CoEnv s n} {o : Option (Path s)} (T : Ty s) :
    CoTy Γ Φ o (unfoldFree_subFix (Γ := Γ) (Φ := Φ) (o := o) T).elabCo (.mu T.weaken) T :=
  (unfoldFree_subFix (Γ := Γ) (Φ := Φ) (o := o) T).elabCo_typed.1

end CoPDotFix.Examples

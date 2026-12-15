import Coercions.Direct.Archive.CoPDotFix.Term
import Coercions.Direct.Archive.CoPDotFix.Elab
import Coercions.FC.PDot.Source.Reduction

/-!
# CoPDot-Fix Safety: direct Progress, Preservation, `PathSafe`, and Type Safety on `PDot.Source.Red`

Because `CoPDotFix.Eval` proves constructive total termination (`EvTy.eval`) and `TyEq.toCo`
materializes semantic alias equivalences into static coercions, type safety holds directly on
`PDot.Source.Red` / `Reds` / `PathSafe` / `ExtRed` without any intermediate abstract machine.
-/

namespace CoPDotFix

open Paths.FCdot (Kind Sig BVar Rename Label Path PathSubst)

/-! ## 1. Annotated store and store typing -/

inductive AStore : Sig → Type where
  | nil : AStore []
  | cons : AStore s → AVal s → AStore (s,x)

def AStore.erase : AStore s → PDot.Source.Store s
  | .nil => .nil
  | .cons σ v => .cons σ.erase v.erase

def AStore.get : AStore s → BVar s .var → AVal s
  | .cons _ v, .here => v.weaken
  | .cons σ _, .there y => (σ.get y).weaken

theorem AStore.erase_get : ∀ (σ : AStore s) (x : BVar s .var),
    σ.erase.get x = (σ.get x).erase
  | .cons _ v, .here => by
      simp only [AStore.erase, AStore.get, PDot.Source.Store.get,
        PDot.Source.Val.weaken, AVal.weaken, AVal.erase_rename]
  | .cons σ _, .there y => by
      simp only [AStore.erase, AStore.get, PDot.Source.Store.get,
        PDot.Source.Val.weaken, AVal.weaken, AVal.erase_rename, AStore.erase_get σ y]

inductive StoreTy : {s : Sig} → AStore s → Ctx s → Prop where
  | nil : StoreTy .nil Ctx.empty
  | cons : StoreTy σ Γ → TypedVal Γ v P → StoreTy (.cons σ v) (Γ.cons P true)

theorem StoreTy.allBare {σ : AStore s} {Γ : Ctx s} (h : StoreTy σ Γ) :
    ∀ x, Γ.bare x = true := by
  induction h with
  | nil => intro x; nomatch x
  | cons _ _ ih =>
      intro x; cases x with
      | here => rfl
      | there y => exact ih y

theorem StoreTy.lookup {σ : AStore s} {Γ : Ctx s} (h : StoreTy σ Γ) :
    ∀ x, TypedVal Γ (σ.get x) (Γ.lookup x) := by
  induction h with
  | nil => intro x; nomatch x
  | cons _ hv ih =>
      intro x
      cases x with
      | here =>
          exact hv.rename (fun _ => rfl) (fun _ hx => hx)
      | there y =>
          exact (ih y).rename (fun _ => rfl) (fun _ hx => hx)

theorem StoreTy.var_nodeTy {σ : AStore s} {Γ : Ctx s} (h : StoreTy σ Γ) (x : BVar s .var) :
    Γ.nodeTy (.var x) = some (Γ.lookup x) := by
  have hv := h.lookup x
  generalize hv_eq : σ.get x = v at hv
  generalize hlu_eq : Γ.lookup x = T at hv
  cases hv <;> simp only [Ctx.nodeTy, hlu_eq]

theorem StoreTy.varOk {σ : AStore s} {Γ : Ctx s} (h : StoreTy σ Γ) : Γ.VarOk :=
  fun x => .inl (h.var_nodeTy x)

/-! ## 2. `NodeAt`: correspondence between `Γ.nodeTy` and store lookup `LStep` -/

theorem Defs.get_subst : ∀ (ds : PDot.Source.Defs s1) (σ : PathSubst s1 s2) (ℓ : Label),
    (ds.subst σ).get ℓ = (ds.get ℓ).map (·.subst σ)
  | .nil, _, _ => rfl
  | .cons ds d, σ, ℓ => by
      have hlab : (d.subst σ).label = d.label := by cases d <;> rfl
      simp only [PDot.Source.Defs.subst, PDot.Source.Defs.get, hlab]
      by_cases h : d.label = ℓ
      · simp [h]
      · simp [h, Defs.get_subst ds σ ℓ]

theorem TypedDefs.get_of_fieldMember {Γ : Ctx s} {r : Path s} {ds : ADefs s} {T : Ty s} :
    TypedDefs Γ r ds T →
    ∀ {a : Label} {F : Ty s}, fieldMember T a = some F →
      ∃ d, ds.get a = some d ∧ TypedDef Γ r d (.trm a F)
  | .one hd, a, F, hf => by
      cases hd with
      | typ => simp [fieldMember] at hf
      | all ht hc =>
          simp only [fieldMember] at hf
          split at hf
          · next hab => subst hab; cases hf; exact ⟨_, if_pos rfl, .all ht hc⟩
          · cases hf
      | new htight her hop =>
          simp only [fieldMember] at hf
          split at hf
          · next hab => subst hab; cases hf; exact ⟨_, if_pos rfl, .new htight her hop⟩
          · cases hf
      | path hQ =>
          simp only [fieldMember] at hf
          split at hf
          · next hab => subst hab; cases hf; exact ⟨_, if_pos rfl, .path hQ⟩
          · cases hf
  | .cons (d := d) (D := D) hds hd hnt, a, F, hf => by
      simp only [fieldMember] at hf
      cases h2 : fieldMember (.rcd D) a with
      | some F2 =>
          rw [h2] at hf; cases hf
          cases hd with
          | typ => simp [fieldMember] at h2
          | all ht hc =>
              simp only [fieldMember] at h2
              split at h2
              · next hab => subst hab; cases h2; exact ⟨_, if_pos rfl, .all ht hc⟩
              · cases h2
          | new htight her hop =>
              simp only [fieldMember] at h2
              split at h2
              · next hab => subst hab; cases h2; exact ⟨_, if_pos rfl, .new htight her hop⟩
              · cases h2
          | path hQ =>
              simp only [fieldMember] at h2
              split at h2
              · next hab => subst hab; cases h2; exact ⟨_, if_pos rfl, .path hQ⟩
              · cases h2
      | none =>
          rw [h2] at hf
          obtain ⟨d0, hg0, hd0⟩ := hds.get_of_fieldMember hf
          have hne : d.label ≠ a := by
            intro heq; subst heq
            simp only [ADefs.hasnt] at hnt
            rw [hnt] at hg0; cases hg0
          exact ⟨d0, by simp only [ADefs.get, if_neg hne, hg0], hd0⟩

theorem TypedDefs.fieldMember_of_get {Γ : Ctx s} {r : Path s} {ds : ADefs s} {T : Ty s} :
    TypedDefs Γ r ds T →
    ∀ {a : Label} {rh : ARhs s}, ds.get a = some (.trm a rh) →
      ∃ F, fieldMember T a = some F ∧ TypedDef Γ r (.trm a rh) (.trm a F)
  | .one (d := d) hd, a, rh, hg => by
      simp only [ADefs.get] at hg
      by_cases hlab : d.label = a
      · rw [if_pos hlab] at hg; cases hg
        cases hd with
        | all ht hc => exact ⟨_, by simp [fieldMember], .all ht hc⟩
        | new htight her hop => exact ⟨_, by simp [fieldMember], .new htight her hop⟩
        | path hQ => exact ⟨_, by simp [fieldMember], .path hQ⟩
      · rw [if_neg hlab] at hg; cases hg
  | .cons (d := d) (D := D) hds hd _, a, rh, hg => by
      simp only [ADefs.get] at hg
      by_cases hlab : d.label = a
      · rw [if_pos hlab] at hg; cases hg
        cases hd with
        | all ht hc => exact ⟨_, by simp [fieldMember], .all ht hc⟩
        | new htight her hop => exact ⟨_, by simp [fieldMember], .new htight her hop⟩
        | path hQ => exact ⟨_, by simp [fieldMember], .path hQ⟩
      · rw [if_neg hlab] at hg
        obtain ⟨F, hf, hd0⟩ := hds.fieldMember_of_get hg
        have hnone : fieldMember (.rcd D) a = none := by
          cases hd with
          | typ => rfl
          | all | new | path =>
              simp only [ADef.label] at hlab
              simp [fieldMember, Ne.symm hlab]
        exact ⟨F, by simp [fieldMember, hnone, hf], hd0⟩

theorem ESub.Ok.unfoldVar {Γ : Ctx s} {x : BVar s .var} {T : Ty (s,x)}
    (hlu : Γ.lookup x = .mu T) (hb : Γ.bare x = true) :
    ESub.Ok (Γ.consSelf T true) Γ (ESub.one (.cast (.var x) .unfold)) where
  typed y := by
    rw [ESub.one_paths]
    cases y with
    | here =>
        have hx : PathCoTy Γ CoEnv.empty (.var x) (.mu T) := hlu ▸ PathCoTy.var
        exact .cast hx .unfold
    | there z =>
        show PathCoTy Γ CoEnv.empty (.var z) ((Γ.lookup z).weaken.substPath (.var x))
        rw [Ty.weaken_substPath]; exact .var
  barePres y hy := by
    cases y with
    | here => simp only [ESub.one, PurePath, PureK, hb, Bool.and_true]
    | there z => exact hy

/-- Store node invariant: every path `r` with `Γ.nodeTy r = some U` looks up in `σ.erase`
in one `LStep` to a matching typed literal or lambda. -/
inductive NodeAt (σ : AStore s) (Γ : Ctx s) (r : Path s) : Ty s → Prop where
  | new {T : Ty (s,x)} {raw : PDot.Source.Defs (s,x)} {opened : ADefs s} :
      PDot.Source.LStep σ.erase (.defp r) (.defv (.new T.eraseToPDot raw)) →
      opened.erase = raw.substPath r →
      TypedDefs Γ r opened (T.substPath r) →
      Record T →
      NodeAt σ Γ r (.mu T)
  | lam {S0 : Ty s} {t : ATm (s,x)} {T0 : Ty (s,x)} {U0 : Ty s} {V0 : Ty (s,x)} {c : Co s 0} :
      PDot.Source.LStep σ.erase (.defp r) (.defv (.lam S0.eraseToPDot t.erase)) →
      TypedTm (Γ.cons S0 false) t T0 →
      CoTy Γ CoEnv.empty none c (.all S0 T0) (.all U0 V0) →
      NodeAt σ Γ r (.all U0 V0)

theorem StoreTy.nodeAt {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ) :
    ∀ {r : Path s} {U : Ty s}, Γ.nodeTy r = some U → NodeAt σ Γ r U
  | .var x, U, hn => by
      have hvn := hst.var_nodeTy x
      rw [hvn] at hn; cases hn
      have hv := hst.lookup x
      have hstep : PDot.Source.LStep σ.erase (.defp (.var x)) (.defv (σ.get x).erase) :=
        .var_of_get (AStore.erase_get σ x)
      generalize hv_eq : σ.get x = v at hv hstep
      generalize hlu_eq : Γ.lookup x = U' at hv
      cases hv with
      | new hds =>
          rename_i ds T
          have hsub := hds.esubst (ESub.Ok.unfoldVar hlu_eq (hst.allBare x))
          rw [ESub.one_paths] at hsub
          have her : (ds.esubst (ESub.one (.cast (.var x) .unfold))).erase =
              ds.erase.substPath (.var x) := by
            rw [ADefs.erase_esubst, ESub.one_paths]; rfl
          exact .new hstep her hsub hds.record
      | lam ht =>
          exact .lam hstep ht .id
  | .sel p a, U, hn => by
      simp only [Ctx.nodeTy] at hn
      cases hn0 : Γ.nodeTy p with
      | none => rw [hn0] at hn; cases hn
      | some U0 =>
          rw [hn0] at hn
          cases U0 with
          | mu T0 =>
              dsimp only at hn
              cases hnode : hst.nodeAt hn0 with
              | @new _ raw opened hlp her hop _ =>
                  cases hf : fieldMember (T0.substPath p) a with
                  | none => rw [hf] at hn; cases hn
                  | some F =>
                      rw [hf] at hn
                      obtain ⟨d, hg, hd⟩ := hop.get_of_fieldMember hf
                      have her_g : (raw.substPath p).get a = some d.erase := by
                        rw [← her, ADefs.erase_get, hg]; rfl
                      rw [PDot.Source.Defs.substPath, Defs.get_subst] at her_g
                      cases hraw : raw.get a with
                      | none => rw [hraw] at her_g; cases her_g
                      | some d0 =>
                          rw [hraw] at her_g
                          simp only [Option.map, Option.some.injEq] at her_g
                          cases hd with
                          | all ht hc =>
                              dsimp only at hn; cases hn
                              cases d0 with
                              | typ _ _ => simp [PDot.Source.Def.subst, ADef.erase] at her_g
                              | trm b r0 =>
                                  simp only [PDot.Source.Def.subst, ADef.erase, ARhs.erase, PDot.Source.Def.trm.injEq] at her_g
                                  rcases her_g with ⟨rfl, hr0⟩
                                  exact .lam (.sel_v hlp hraw hr0) ht hc
                          | new htight her1 hop1 =>
                              dsimp only at hn; cases hn
                              cases d0 with
                              | typ _ _ => simp [PDot.Source.Def.subst, ADef.erase] at her_g
                              | trm b r0 =>
                                  simp only [PDot.Source.Def.subst, ADef.erase, ARhs.erase, PDot.Source.Def.trm.injEq] at her_g
                                  rcases her_g with ⟨rfl, hr0⟩
                                  exact .new (.sel_v hlp hraw hr0) her1 hop1
                                    (Ty.record_of_tight_substPath _ (p.sel b) htight hop1.record)
                          | path _ => simp at hn
          | _ => cases hn

theorem StoreTy.wf {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ) : Γ.WF := by
  intro r U hn
  cases hst.nodeAt hn with
  | new _ _ hop hrec => exact .inl ⟨_, rfl, hrec, hop.field_shapes⟩
  | lam _ _ _ => exact .inr ⟨_, _, rfl⟩

theorem StoreTy.targetsLive {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ) :
    ∀ r T0 a q, Γ.nodeTy r = some (.mu T0) → fieldMember (T0.substPath r) a = some (.sngl q) → Live Γ q := by
  intro r T0 a q hn hf
  cases hst.nodeAt hn with
  | new _ _ hop _ =>
      obtain ⟨d, _, hd⟩ := hop.get_of_fieldMember hf
      cases hd with
      | path hQ => exact hQ.live hst.wf hst.varOk

/-! ## 3. Correspondence between `AliasStep` / `LStep` and `PathSafe` -/

theorem StoreTy.aliasStep_to_lstep {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ)
    {p q : Path s} (h : AliasStep Γ p q) :
    PDot.Source.LStep σ.erase (.defp p) (.defp q) := by
  induction h with
  | @base r T0 a q0 hn hf =>
      cases hst.nodeAt hn with
      | @new _ raw opened hlp her hop _ =>
          obtain ⟨d, hg, hd⟩ := hop.get_of_fieldMember hf
          have her_g : (raw.substPath r).get a = some d.erase := by
            rw [← her, ADefs.erase_get, hg]; rfl
          rw [PDot.Source.Defs.substPath, Defs.get_subst] at her_g
          cases hraw : raw.get a with
          | none => rw [hraw] at her_g; cases her_g
          | some d0 =>
              rw [hraw] at her_g
              simp only [Option.map, Option.some.injEq] at her_g
              cases hd with
              | path _ =>
                  cases d0 with
                  | typ _ _ => simp [PDot.Source.Def.subst, ADef.erase] at her_g
                  | trm b r0 =>
                      simp only [PDot.Source.Def.subst, ADef.erase, ARhs.erase, PDot.Source.Def.trm.injEq] at her_g
                      rcases her_g with ⟨rfl, hr0⟩
                      exact .sel_v hlp hraw hr0
  | sel _ ih => exact .lookup_sel_p ih

theorem StoreTy.aliasStar_to_lookups {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ)
    {p q : Path s} (h : AliasStar Γ p q) :
    PDot.Source.Lookups σ.erase (.defp p) (.defp q) := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (hst.aliasStep_to_lstep hs) ih

theorem StoreTy.lstep_cases {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ)
    {r1 r2 : PDot.Source.Rhs s} (h : PDot.Source.LStep σ.erase r1 r2) :
    ∀ {p : Path s}, r1 = .defp p →
      (∃ q, r2 = .defp q ∧ AliasStep Γ p q) ∨
      (∃ U v, Γ.nodeTy p = some U ∧ r2 = .defv v) := by
  induction h with
  | @lookup_var x =>
      intro p heq; cases heq
      exact .inr ⟨Γ.lookup x, _, hst.var_nodeTy x, rfl⟩
  | @lookup_sel_p p0 q0 a _ ih =>
      intro p heq; cases heq
      rcases ih rfl with ⟨q', hq', hs⟩ | ⟨_, _, _, hfv⟩
      · cases hq'; exact .inl ⟨q0.sel a, rfl, .sel hs⟩
      · cases hfv
  | @lookup_sel_v p0 T0 ds0 a r0 hlp hraw ih =>
      intro p heq; cases heq
      rcases ih rfl with ⟨_, hfv, _⟩ | ⟨U0, _, hn0, _⟩
      · cases hfv
      · cases hst.nodeAt hn0 with
        | lam hlp' _ _ => cases PDot.Source.LStep.det hlp hlp'
        | @new T1 raw1 opened1 hlp' her1 hop1 _ =>
            cases PDot.Source.LStep.det hlp hlp'
            have hget_er : opened1.erase.get a = some (.trm a (r0.substPath p0)) := by
              rw [her1, PDot.Source.Defs.substPath, Defs.get_subst, hraw]; rfl
            rw [ADefs.erase_get] at hget_er
            cases hg : opened1.get a with
            | none => rw [hg] at hget_er; cases hget_er
            | some d1 =>
                rw [hg] at hget_er
                simp only [Option.map, Option.some.injEq] at hget_er
                cases d1 with
                | typ _ _ => simp [ADef.erase] at hget_er
                | trm b rh1 =>
                    simp only [ADef.erase, PDot.Source.Def.trm.injEq] at hget_er
                    rcases hget_er with ⟨rfl, hr1⟩
                    obtain ⟨F, hf, hd1⟩ := hop1.fieldMember_of_get hg
                    cases hd1 with
                    | path hQ =>
                        simp only [ARhs.erase] at hr1
                        exact .inl ⟨_, hr1.symm, .base hn0 hf⟩
                    | new _ _ _ =>
                        simp only [ARhs.erase] at hr1
                        exact .inr ⟨_, _, by simp only [Ctx.nodeTy, hn0, hf]; rfl, hr1.symm⟩
                    | all _ _ =>
                        simp only [ARhs.erase] at hr1
                        exact .inr ⟨_, _, by simp only [Ctx.nodeTy, hn0, hf]; rfl, hr1.symm⟩

private theorem StoreTy.live_pathSafe {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ)
    {r1 r2 : PDot.Source.Rhs s} (h : PDot.Source.Lookups σ.erase r1 r2) :
    ∀ {p : Path s}, r1 = .defp p → Live Γ p →
      (∃ v, r2 = .defv v) ∨ ∃ r', PDot.Source.LStep σ.erase r2 r' := by
  induction h with
  | refl =>
      intro p heq hlive; subst heq
      right
      rcases hlive.steps hst.wf (fun x => ⟨_, hst.var_nodeTy x⟩) with ⟨U, hn⟩ | ⟨q, hs⟩
      · cases hst.nodeAt hn with
        | new hst' _ _ _ => exact ⟨_, hst'⟩
        | lam hst' _ _ => exact ⟨_, hst'⟩
      · exact ⟨.defp q, hst.aliasStep_to_lstep hs⟩
  | step hst1 hrest ih =>
      intro p heq hlive; subst heq
      rcases hst.lstep_cases hst1 rfl with ⟨q, rfl, has⟩ | ⟨_, v, _, rfl⟩
      · exact ih rfl (Live.step_of_targets hst.targetsLive has hlive)
      · exact .inl ⟨v, PDot.Source.Lookups.from_val hrest⟩

/-- Every typed path in a well-typed store is lookup-safe (`PDot.Source.PathSafe`). -/
theorem StoreTy.path_safe {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ)
    {P : PathCo s 0} {T : Ty s} (hP : PathCoTy Γ CoEnv.empty P T) :
    PDot.Source.PathSafe σ.erase P.path := by
  intro r hlu
  exact hst.live_pathSafe hlu rfl (hP.live hst.wf hst.varOk)

/-! ## 4. Peeling a lambda field coercion `CoTy Γ CoEnv.empty none c (.all S0 T0) (.all U0 V0)` -/

mutual

def Wrap.coOkRoots (ok : BVar s .var → Bool) : Wrap s → Bool
  | .pair c d => c.okRoots ok && d.okRoots ok
  | .inl c | .inr c | .fld _ c | .sealed _ _ c => c.okRoots ok
  | .all c d => c.okRoots ok && d.okRoots (liftAllow ok)
  | .typ _ c d => c.okRoots ok && d.okRoots ok

def View.coOkRoots (ok : BVar s .var → Bool) : View s → Bool
  | .bare _ => true
  | .wrap k w => k.coOkRoots ok && w.coOkRoots ok
  | .both w1 w2 => w1.coOkRoots ok && w2.coOkRoots ok
  | .fldI _ _ w => w.coOkRoots ok

end

def Ev.coOkRoots (ok : BVar s .var → Bool) : Ev s → Bool
  | .ret w => w.coOkRoots ok
  | .app e c => e.coOkRoots ok && c.okRoots ok
  | .proj e _ => e.coOkRoots ok
  | .fldI _ _ e => e.coOkRoots ok
  | .sngl e1 e2 => e1.coOkRoots ok && e2.coOkRoots ok
  | .selS e _ => e.coOkRoots ok
  | .both e1 e2 => e1.coOkRoots ok && e2.coOkRoots ok
  | .distL e1 e2 => e1.coOkRoots ok && e2.coOkRoots ok
  | .up e _ ev => e.coOkRoots ok && ev.coOkRoots ok
  | .down e _ ev => e.coOkRoots ok && ev.coOkRoots ok
  | .box e _ c ev => e.coOkRoots ok && c.okRoots ok && ev.coOkRoots ok
  | .conv e ev => e.coOkRoots ok && ev.coOkRoots ok

theorem PathCo.toEv_coOkRoots (ok : BVar s .var → Bool) :
    ∀ (P : PathCo s 0), P.okRoots ok = true → P.toEv.coOkRoots ok = true
  | .var _, _ => by simp only [PathCo.toEv, Ev.coOkRoots, View.coOkRoots]
  | .sel P _, h => by
      simp only [PathCo.toEv, Ev.coOkRoots]; exact PathCo.toEv_coOkRoots ok P h
  | .fldI _ _ P, h => by
      simp only [PathCo.toEv, Ev.coOkRoots]; exact PathCo.toEv_coOkRoots ok P h
  | .selS P _ _, h => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at h
      simp only [PathCo.toEv, Ev.coOkRoots]; exact PathCo.toEv_coOkRoots ok P h.1
  | .sngl P Q, h => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at h
      simp only [PathCo.toEv, Ev.coOkRoots]
      exact band_intro (PathCo.toEv_coOkRoots ok P h.1) (PathCo.toEv_coOkRoots ok Q h.2)
  | .both P Q, h => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at h
      simp only [PathCo.toEv, Ev.coOkRoots]
      exact band_intro (PathCo.toEv_coOkRoots ok P h.1) (PathCo.toEv_coOkRoots ok Q h.2)
  | .cast P c, h => by
      simp only [PathCo.okRoots, Bool.and_eq_true] at h
      simp only [PathCo.toEv, Ev.coOkRoots]
      exact band_intro (PathCo.toEv_coOkRoots ok P h.1) h.2

theorem Co.okRoots_psubst_one_blockHere {s : Sig} (ok : BVar s .var → Bool) (p : Path s) :
    ∀ {n} (c : Co (s,x) n), c.okRoots (liftAllow ok) = true → c.okRoots blockHere = true →
      (c.psubst (PathSubst.one p)).okRoots ok = true := by
  intro n c h1 h2
  exact Co.okRoots_psubst (VarOnly.one p) (fun x y hx1 hx2 hxy => by
    cases x with
    | here => cases hx1
    | there z => cases hxy; exact hx2) c h2 h1

theorem Step.coOkRoots {O : StoreOracle s} {ok : BVar s .var → Bool} {e e' : Ev s}
    (hst : Step O e e') (h : e.coOkRoots ok = true) : e'.coOkRoots ok = true := by
  induction hst with
  | appCtx _ ih =>
      simp only [Ev.coOkRoots, Bool.and_eq_true] at h ⊢; exact ⟨ih h.1, h.2⟩
  | projCtx _ ih | fldICtx _ ih | selSCtx _ ih => exact ih h
  | snglL _ ih | bothL _ ih | distLCtx _ ih | upSubj _ ih | downSubj _ ih | convSubj _ ih =>
      simp only [Ev.coOkRoots, Bool.and_eq_true] at h ⊢; exact ⟨ih h.1, h.2⟩
  | bothR _ ih | upEv _ ih | downEv _ ih | convEv _ ih =>
      simp only [Ev.coOkRoots, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih h.2⟩
  | boxSubj _ ih =>
      simp only [Ev.coOkRoots, Bool.and_eq_true] at h ⊢; exact ⟨⟨ih h.1.1, h.1.2⟩, h.2⟩
  | boxEv _ ih =>
      simp only [Ev.coOkRoots, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih h.2⟩
  | id | unfold | unfoldFree | fold =>
      simp only [Ev.coOkRoots, Bool.and_eq_true] at h; exact h.1
  | top => rfl
  | seq =>
      simp only [Ev.coOkRoots, Co.okRoots, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  | andLPair =>
      simp only [Ev.coOkRoots, View.coOkRoots, Wrap.coOkRoots, Co.okRoots, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.2, h.1.1.1⟩, h.2⟩
  | andRPair =>
      simp only [Ev.coOkRoots, View.coOkRoots, Wrap.coOkRoots, Co.okRoots, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.2, h.1.1.2⟩, h.2⟩
  | andLBoth =>
      simp only [Ev.coOkRoots, View.coOkRoots, Co.okRoots, Bool.and_eq_true] at h ⊢
      exact ⟨h.1.1, h.2⟩
  | andRBoth =>
      simp only [Ev.coOkRoots, View.coOkRoots, Co.okRoots, Bool.and_eq_true] at h ⊢
      exact ⟨h.1.2, h.2⟩
  | andLOther _ | andROther _ =>
      simp only [Ev.coOkRoots, Co.okRoots, Bool.and_eq_true] at h ⊢; exact h
  | pair | inl | inr | fld | all | typ =>
      simp only [Ev.coOkRoots, View.coOkRoots, Wrap.coOkRoots, Co.okRoots, Bool.and_eq_true] at h ⊢
      exact ⟨h.2, h.1⟩
  | caseInl =>
      simp only [Ev.coOkRoots, View.coOkRoots, Wrap.coOkRoots, Co.okRoots, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2.1⟩
  | caseInr =>
      simp only [Ev.coOkRoots, View.coOkRoots, Wrap.coOkRoots, Co.okRoots, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2.2⟩
  | distLPair =>
      simp only [Ev.coOkRoots, View.coOkRoots, Wrap.coOkRoots, Co.okRoots, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.2, h.1.1.1⟩, ⟨h.1.2, h.1.1.2⟩⟩
  | distLBoth =>
      simp only [Ev.coOkRoots, View.coOkRoots, Co.okRoots, Bool.and_eq_true] at h ⊢
      exact ⟨h.1.1, h.1.2⟩
  | distLInl | distLInr =>
      simp only [Ev.coOkRoots, View.coOkRoots, Wrap.coOkRoots, Co.okRoots, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨h.1.2, h.1.1⟩, h.2⟩, trivial⟩
  | mu hok =>
      simp only [Ev.coOkRoots, Co.okRoots, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1, Co.okRoots_psubst_one_blockHere ok _ _ h.2 hok⟩, trivial⟩
  | fix _ =>
      simp only [Ev.coOkRoots, Co.okRoots, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, Co.okRoots_csubstCo ok _ _ h.2 (fun i => by cases i using Fin.cases with | zero => exact h.2 | succ j => exact Fin.elim0 j)⟩
  | projFld =>
      simp only [Ev.coOkRoots, View.coOkRoots, Wrap.coOkRoots, Bool.and_eq_true] at h ⊢
      exact ⟨h.2, h.1⟩
  | projFldI | fldIDone | bothDone => exact h
  | projObj _ | selSDone => rfl
  | snglDone =>
      simp only [Ev.coOkRoots, Bool.and_eq_true] at h; exact h.2
  | upStart | downStart | convSelStart | convSnglStart =>
      simp only [Ev.coOkRoots, Co.okRoots, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, PathCo.toEv_coOkRoots ok _ h.2⟩
  | boxStart =>
      simp only [Ev.coOkRoots, Co.okRoots, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1, h.2.2⟩, PathCo.toEv_coOkRoots ok _ h.2.1⟩
  | upSeal _ =>
      simp only [Ev.coOkRoots, View.coOkRoots, Wrap.coOkRoots, Bool.and_eq_true] at h ⊢
      exact ⟨h.1.2, h.1.1⟩
  | upObj _ _ | downObj _ | convDone =>
      simp only [Ev.coOkRoots, Bool.and_eq_true] at h; exact h.1
  | upTyp =>
      simp only [Ev.coOkRoots, View.coOkRoots, Wrap.coOkRoots, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1, h.2.2⟩, h.2.1.2⟩
  | downTyp =>
      simp only [Ev.coOkRoots, View.coOkRoots, Wrap.coOkRoots, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1, h.2.1.1⟩, h.2.2⟩
  | boxObj _ =>
      simp only [Ev.coOkRoots, View.coOkRoots, Wrap.coOkRoots, Bool.and_eq_true] at h ⊢
      exact ⟨h.1.2, h.1.1⟩
  | boxTyp =>
      simp only [Ev.coOkRoots, View.coOkRoots, Wrap.coOkRoots, Co.okRoots, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, ⟨h.1.2, h.2.1.1⟩⟩, h.2.2⟩

theorem StepStar.coOkRoots {O : StoreOracle s} {ok : BVar s .var → Bool} {e e' : Ev s}
    (hst : StepStar O e e') (h : e.coOkRoots ok = true) : e'.coOkRoots ok = true := by
  induction hst with
  | refl => exact h
  | step st _ ih => exact ih (st.coOkRoots h)

theorem Ctx.nodeTy_cons_all_inv {Γ : Ctx s} {S0 : Ty s} {T0 : Ty (s,x)} :
    ∀ {r : Path (s,x)} {U : Ty (s,x)},
    (Γ.cons (.all S0 T0) true).nodeTy r = some U →
      (r = .var .here ∧ U = (Ty.all S0 T0).weaken) ∨
      (∃ r0 U0, r = r0.weaken ∧ Γ.nodeTy r0 = some U0 ∧ U = U0.weaken)
  | .var .here, U, hn => by
      simp only [Ctx.nodeTy, Ctx.cons, Ty.weaken, Ty.rename, Option.some.injEq] at hn
      exact .inl ⟨rfl, hn.symm⟩
  | .var (.there y), U, hn => by
      have hw : (Γ.cons (.all S0 T0) true).nodeTy (Path.var y).weaken = (Γ.nodeTy (.var y)).map Ty.weaken :=
        Ctx.nodeTy_weaken (Γ := Γ) (S := .all S0 T0) (b := true) (.var y)
      change (Γ.cons (.all S0 T0) true).nodeTy (Path.var y).weaken = some U at hn
      rw [hw] at hn
      cases hn0 : Γ.nodeTy (.var y) with
      | none => rw [hn0] at hn; cases hn
      | some U0 =>
          rw [hn0] at hn; simp only [Option.map, Option.some.injEq] at hn
          exact .inr ⟨.var y, U0, rfl, hn0, hn.symm⟩
  | .sel p a, U, hn => by
      simp only [Ctx.nodeTy] at hn
      cases hn1 : (Γ.cons (.all S0 T0) true).nodeTy p with
      | none => rw [hn1] at hn; cases hn
      | some U1 =>
          rw [hn1] at hn
          rcases Ctx.nodeTy_cons_all_inv hn1 with ⟨rfl, rfl⟩ | ⟨p0, U0, rfl, hn0, rfl⟩
          · dsimp only [Ty.weaken, Ty.rename] at hn; cases hn
          · have hw : (Γ.cons (.all S0 T0) true).nodeTy (Path.sel p0 a).weaken =
                (Γ.nodeTy (.sel p0 a)).map Ty.weaken :=
              Ctx.nodeTy_weaken (Γ := Γ) (S := .all S0 T0) (b := true) (.sel p0 a)
            have hsel : (Γ.cons (.all S0 T0) true).nodeTy (Path.sel p0.weaken a) = some U := by
              simp only [Ctx.nodeTy, hn1]; exact hn
            rw [show Path.sel p0.weaken a = (Path.sel p0 a).weaken from rfl, hw] at hsel
            cases hna : Γ.nodeTy (.sel p0 a) with
            | none => rw [hna] at hsel; cases hsel
            | some Ua =>
                rw [hna] at hsel; simp only [Option.map, Option.some.injEq] at hsel
                exact .inr ⟨.sel p0 a, Ua, rfl, hna, hsel.symm⟩

theorem Ctx.WF.cons_all {Γ : Ctx s} (wf : Γ.WF) (S0 : Ty s) (T0 : Ty (s,x)) :
    (Γ.cons (.all S0 T0) true).WF := by
  intro r U hn
  rcases Ctx.nodeTy_cons_all_inv hn with ⟨rfl, rfl⟩ | ⟨r0, U0, rfl, hn0, rfl⟩
  · exact .inr ⟨_, _, rfl⟩
  · rcases wf r0 U0 hn0 with ⟨T1, rfl, hrec, hfld⟩ | ⟨S1, T1, rfl⟩
    · refine .inl ⟨T1.rename Rename.succ.lift, rfl, ?_, ?_⟩
      · rw [← Ty.subst_ofRename]; exact hrec.subst _
      · intro a F hf
        have hsub : (T1.rename (Rename.succ (k := .var)).lift).substPath (r0.weaken (k := .var)) =
            (T1.substPath r0).weaken := (Ty.substPath_rename T1 r0 Rename.succ).symm
        rw [hsub, Ty.weaken, ← Ty.subst_ofRename, fieldMember_subst] at hf
        cases hf0 : fieldMember (T1.substPath r0) a with
        | none => rw [hf0] at hf; cases hf
        | some F0 =>
            rw [hf0] at hf; simp only [Option.map, Option.some.injEq] at hf; subst hf
            rcases hfld a F0 hf0 with ⟨T2, rfl⟩ | ⟨S2, T2, rfl⟩ | ⟨q, rfl⟩
            · exact .inl ⟨_, rfl⟩
            · exact .inr (.inl ⟨_, _, rfl⟩)
            · exact .inr (.inr ⟨_, rfl⟩)
    · exact .inr ⟨_, _, rfl⟩

theorem Ctx.VarOk.cons_all {Γ : Ctx s} (h : Γ.VarOk) (S0 : Ty s) (T0 : Ty (s,x)) :
    (Γ.cons (.all S0 T0) true).VarOk := by
  intro x
  cases x with
  | here => exact .inl rfl
  | there y =>
      rcases h y with hn | ht
      · left
        show (Γ.cons (.all S0 T0) true).nodeTy (Path.var y).weaken = some (Γ.lookup y).weaken
        rw [Ctx.nodeTy_weaken, hn]; rfl
      · right
        show (Γ.lookup y).weaken = .top; rw [ht]; rfl

theorem AliasStep.cons_all_inv {Γ : Ctx s} {S0 : Ty s} {T0 : Ty (s,x)}
    {p q : Path (s,x)} (h : AliasStep (Γ.cons (.all S0 T0) true) p q) :
    ∃ p0 q0, p = p0.weaken ∧ q = q0.weaken ∧ AliasStep Γ p0 q0 := by
  induction h with
  | base hn hf =>
      rcases Ctx.nodeTy_cons_all_inv hn with ⟨rfl, heq⟩ | ⟨r0, U0, rfl, hn0, heq⟩
      · dsimp only [Ty.weaken, Ty.rename] at heq; cases heq
      · cases U0 with
        | mu T1 =>
            simp only [Ty.weaken, Ty.rename, Ty.mu.injEq] at heq
            subst heq
            have hsub : (T1.rename (Rename.succ (k := .var)).lift).substPath (r0.weaken (k := .var)) =
                (T1.substPath r0).weaken := (Ty.substPath_rename T1 r0 Rename.succ).symm
            rw [hsub, Ty.weaken, ← Ty.subst_ofRename, fieldMember_subst] at hf
            cases hf0 : fieldMember (T1.substPath r0) _ with
            | none => rw [hf0] at hf; cases hf
            | some F =>
                rw [hf0] at hf
                cases F with
                | sngl q0 =>
                    simp only [Option.map, Ty.subst_ofRename, Ty.rename, Option.some.injEq, Ty.sngl.injEq] at hf
                    subst hf
                    exact ⟨r0.sel _, q0, rfl, rfl, .base hn0 hf0⟩
                | _ => simp [Ty.subst_ofRename, Ty.rename] at hf
        | _ => simp [Ty.weaken, Ty.rename] at heq
  | sel _ ih =>
      obtain ⟨p0, q0, rfl, rfl, hs⟩ := ih
      exact ⟨p0.sel _, q0.sel _, rfl, rfl, .sel hs⟩

theorem TyEq.substPath_cons_all {Γ : Ctx s} {S0 : Ty s} {T0 : Ty (s,x)} (q0 : Path s)
    {A B : Ty (s,x)} (h : TyEq (Γ.cons (.all S0 T0) true) A B) :
    TyEq Γ (A.substPath q0) (B.substPath q0) :=
  TyEq.subst_of_step (fun _ _ hs => by
    obtain ⟨p1, q1, rfl, rfl, hs0⟩ := AliasStep.cons_all_inv hs
    show AliasStep Γ (p1.weaken.subst (PathSubst.one q0)) (q1.weaken.subst (PathSubst.one q0))
    have hw : ∀ p : Path s, p.weaken.subst (PathSubst.one q0) = p := fun p => by
      rw [Path.weaken, ← Path.subst_ofRename, Path.subst_subst,
        PDot.Source.PathSubst.ofRename_succ_comp_one, Path.subst_ofRename, Path.rename_id]
    rw [hw p1, hw q1]; exact hs0) h

theorem TyEq.substPath_cons_all_top {Γ : Ctx s} {S0 : Ty s} {T0 : Ty (s,x)} (q0 : Path s)
    {A B : Ty ((s,x),x)} (h : TyEq ((Γ.cons (.all S0 T0) true).cons .top false) A B) :
    TyEq (Γ.cons .top false) (A.subst (PathSubst.one q0).lift) (B.subst (PathSubst.one q0).lift) :=
  TyEq.subst_of_step (fun _ _ hs =>
    AliasStep.subst_lift (fun _ _ hs0 => by
      obtain ⟨p1, q1, rfl, rfl, hs1⟩ := AliasStep.cons_all_inv hs0
      show AliasStep Γ (p1.weaken.subst (PathSubst.one q0)) (q1.weaken.subst (PathSubst.one q0))
      have hw : ∀ p : Path s, p.weaken.subst (PathSubst.one q0) = p := fun p => by
        rw [Path.weaken, ← Path.subst_ofRename, Path.subst_subst,
          PDot.Source.PathSubst.ofRename_succ_comp_one, Path.subst_ofRename, Path.rename_id]
      rw [hw p1, hw q1]; exact hs1) hs) h

private theorem Ty.rename_succ_lift_subst_one_lift (T : Ty (s,x)) (q : Path s) :
    (T.rename Rename.succ.lift).subst (PathSubst.one q).lift = T := by
  rw [← Ty.subst_ofRename, Ty.subst_subst]
  have hcomp : (PathSubst.ofRename (Rename.succ (s := s) (k := .var)).lift).comp (PathSubst.one q).lift =
      PathSubst.ofRename Rename.id := by
    apply PathSubst.funext'; intro y; cases y <;> rfl
  rw [hcomp, Ty.subst_ofRename, Ty.rename_id]

private theorem CoTy.unweaken_cons_all {Γ : Ctx s} {S0 : Ty s} {T0 : Ty (s,x)} (q0 : Path s)
    {c : Co (s,x) 0} {A B : Ty (s,x)}
    (hc : CoTy (Γ.cons (.all S0 T0) true) CoEnv.empty none c A B)
    (hok : c.okRoots blockHere = true) :
    CoTy Γ CoEnv.empty none (c.psubst (PathSubst.one q0)) (A.substPath q0) (B.substPath q0) := by
  have h := hc.psubst (Γ2 := Γ) (VarOnly.one q0)
    (fun x y hx hxy => by
      cases x with
      | here => cases hx
      | there z =>
          cases hxy
          show Γ.lookup y = (Γ.lookup y).weaken.substPath q0
          exact (Ty.weaken_substPath _ q0).symm)
    (fun x y hx hb hxy => by
      cases x with
      | here => cases hx
      | there z => cases hxy; exact hb)
    hok
  have hΦ : CoEnv.empty.psubst (PathSubst.one q0) = CoEnv.empty := funext (fun i => Fin.elim0 i)
  rw [hΦ] at h
  exact h

private theorem CoTy.unweaken_cons_all_body {Γ : Ctx s} {S0 : Ty s} {T0 : Ty (s,x)} (q0 : Path s)
    {S2 : Ty (s,x)} {d : Co ((s,x),x) 0} {A B : Ty ((s,x),x)}
    (hd : CoTy ((Γ.cons (.all S0 T0) true).cons S2 false) CoEnv.empty.weaken none d A B)
    (hok : d.okRoots (liftAllow blockHere) = true) :
    CoTy (Γ.cons (S2.substPath q0) false) CoEnv.empty none (d.psubst (PathSubst.one q0).lift)
      (A.subst (PathSubst.one q0).lift) (B.subst (PathSubst.one q0).lift) := by
  have h := hd.psubst (Γ2 := Γ.cons (S2.substPath q0) false) (VarOnly.one q0).lift
    (fun x y hx hxy => by
      cases x with
      | here =>
          cases hxy
          show (S2.substPath q0).weaken = S2.weaken.subst (PathSubst.one q0).lift
          exact (Ty.weaken_subst_lift S2 (PathSubst.one q0)).symm
      | there z =>
          cases z with
          | here => cases hx
          | there z0 =>
              cases hxy
              show (Γ.lookup z0).weaken = ((Γ.lookup z0).weaken.weaken).subst (PathSubst.one q0).lift
              rw [Ty.weaken_subst_lift, ← Ty.substPath, Ty.weaken_substPath])
    (fun x y hx hb hxy => by
      cases x with
      | here => cases hb
      | there z =>
          cases z with
          | here => cases hx
          | there z0 => cases hxy; exact hb)
    hok
  have hΦ : (CoEnv.empty.weaken).psubst (PathSubst.one q0).lift = CoEnv.empty :=
    funext (fun i => Fin.elim0 i)
  rw [hΦ] at h
  exact h

private theorem peel_view_all_ext {Γ : Ctx s} (wf : Γ.WF) {S0 : Ty s} {T0 : Ty (s,x)} {t : ATm (s,x)}
    (ht : TypedTm (Γ.cons S0 false) t T0)
    (q0 : Path s) :
    ∀ {w : View (s,x)} {U : Ty (s,x)} {V : Ty ((s,x),x)},
    VTy (Γ.cons (.all S0 T0) true) w (.all U V) →
    AliasEq (Γ.cons (.all S0 T0) true) w.loc (.var .here) →
    w.coOkRoots blockHere = true →
    ∀ {Q : PathCo s 0}, Q.path = q0 → PathCoTy Γ CoEnv.empty Q (U.substPath q0) →
      ∃ t' : ATm s, t'.erase = t.erase.substPath q0 ∧
        TypedTm Γ t' ((V.subst (PathSubst.one q0).lift).substPath q0)
  | .bare r, U, V, hv, ha, _, Q, hq, hQ => by
      rcases VTy.canon_all (wf.cons_all S0 T0) hv with
        ⟨_, S1, T1, h0, hn, hUS, hVT⟩ | ⟨_, _, _, _, _, _, _, h0, _, _, _, _, _⟩
      · cases h0
        have hhere : (Γ.cons (.all S0 T0) true).nodeTy (.var .here) = some (Ty.all S0 T0).weaken := rfl
        have hreq := AliasEq.node_eq ha hn hhere
        subst hreq
        rw [hn] at hhere
        simp only [Ty.weaken, Ty.rename, Option.some.injEq, Ty.all.injEq] at hhere
        rcases hhere with ⟨rfl, rfl⟩
        have hUS0 : TyEq Γ (U.substPath q0) S0 := by
          have h := TyEq.substPath_cons_all q0 hUS
          change TyEq Γ (U.substPath q0) (S0.weaken.substPath q0) at h
          rw [Ty.weaken_substPath] at h; exact h
        have hVT0 : TyEq (Γ.cons .top false) (V.subst (PathSubst.one q0).lift) T0 := by
          have h := TyEq.substPath_cons_all_top q0 hVT
          rw [Ty.rename_succ_lift_subst_one_lift] at h; exact h
        obtain ⟨cS, hcS⟩ := hUS0.toCo
        obtain ⟨cT, hcT⟩ := hVT0.symm.toCo
        have hQ' : PathCoTy Γ CoEnv.empty (.cast Q cS) S0 := .cast hQ (hcS.anySubject _)
        have ht1 := ht.inst hQ'
        have hQtop : PathCoTy Γ CoEnv.empty (.cast Q .top) .top := .cast hQ .top
        have hcT' := hcT.esubst (ESub.Ok.one hQtop)
        have hΦ : CoEnv.empty.psubst (ESub.one (.cast Q .top)).paths = CoEnv.empty :=
          funext (fun i => Fin.elim0 i)
        rw [hΦ, ESub.one_paths] at hcT'
        simp only [PathCo.path] at hQ' ht1 hcT'
        rw [hq] at ht1 hcT'
        refine ⟨.cast (t.esubst (ESub.one (.cast Q cS))) (cT.esubst (ESub.one (.cast Q .top))), ?_,
          .cast ht1 hcT'⟩
        rw [ATm.erase, ATm.erase_esubst, ESub.one_paths]; simp only [PathCo.path, hq]; rfl
      · cases h0
  | .wrap k w', U, V, hv, ha, hok, Q, hq, hQ => by
      rcases VTy.canon_all (wf.cons_all S0 T0) hv with
        ⟨_, _, _, h0, _, _, _⟩ | ⟨c, d, _, S1, T1, S2, T2, h0, hv', hc, hd, hUS2, hVT2⟩
      · cases h0
      · cases h0
        simp only [View.coOkRoots, Wrap.coOkRoots, Bool.and_eq_true] at hok
        have hUS2' := TyEq.substPath_cons_all q0 hUS2
        have hVT2' := TyEq.substPath_cons_all_top q0 hVT2
        obtain ⟨cU, hcU⟩ := hUS2'.toCo
        obtain ⟨cV, hcV⟩ := hVT2'.symm.toCo
        have hc' := CoTy.unweaken_cons_all q0 hc hok.1.1
        have hd' := CoTy.unweaken_cons_all_body q0 hd hok.1.2
        have hQ2 : PathCoTy Γ CoEnv.empty (.cast Q cU) (S2.substPath q0) := .cast hQ (hcU.anySubject _)
        have hQ1 : PathCoTy Γ CoEnv.empty (.cast (.cast Q cU) (c.psubst (PathSubst.one q0))) (S1.substPath q0) :=
          .cast hQ2 (hc'.anySubject _)
        obtain ⟨t', her', ht'⟩ := peel_view_all_ext wf ht q0 hv' ha hok.2
          (Q := .cast (.cast Q cU) (c.psubst (PathSubst.one q0))) hq hQ1
        have hd'' := hd'.esubst (ESub.Ok.one hQ2)
        have hΦ1 : CoEnv.empty.psubst (ESub.one (.cast Q cU)).paths = CoEnv.empty :=
          funext (fun i => Fin.elim0 i)
        rw [hΦ1, ESub.one_paths] at hd''
        simp only [PathCo.path, hq] at hd''
        have hQtop : PathCoTy Γ CoEnv.empty (.cast Q .top) .top := .cast hQ .top
        have hcV' := hcV.esubst (ESub.Ok.one hQtop)
        have hΦ2 : CoEnv.empty.psubst (ESub.one (.cast Q .top)).paths = CoEnv.empty :=
          funext (fun i => Fin.elim0 i)
        rw [hΦ2, ESub.one_paths] at hcV'
        simp only [PathCo.path, hq] at hcV'
        exact ⟨.cast (.cast t' _) _, by simp only [ATm.erase, her'], .cast (.cast ht' hd'') hcV'⟩
  | .both _ _, _, _, hv, _, _, _, _, _ => by
      rcases VTy.canon_all (wf.cons_all S0 T0) hv with
        ⟨_, _, _, h0, _, _, _⟩ | ⟨_, _, _, _, _, _, _, h0, _, _, _, _, _⟩ <;> cases h0
  | .fldI _ _ _, _, _, hv, _, _, _, _, _ => by
      rcases VTy.canon_all (wf.cons_all S0 T0) hv with
        ⟨_, _, _, h0, _, _, _⟩ | ⟨_, _, _, _, _, _, _, h0, _, _, _, _, _⟩ <;> cases h0

theorem peel_co_all {Γ : Ctx s} (wf : Γ.WF) (hvar : Γ.VarOk)
    {S0 : Ty s} {T0 : Ty (s,x)} {U0 : Ty s} {V0 : Ty (s,x)} {t : ATm (s,x)} {c0 : Co s 0}
    (ht : TypedTm (Γ.cons S0 false) t T0)
    (hc0 : CoTy Γ CoEnv.empty none c0 (.all S0 T0) (.all U0 V0))
    {Q : PathCo s 0} (hQ : PathCoTy Γ CoEnv.empty Q U0) :
    ∃ t' : ATm s, t'.erase = t.erase.substPath Q.path ∧ TypedTm Γ t' (V0.substPath Q.path) := by
  let Γ' := Γ.cons (.all S0 T0) true
  have hwf' : Γ'.WF := wf.cons_all S0 T0
  have hvar' : Γ'.VarOk := hvar.cons_all S0 T0
  have hc0' : CoTy Γ' CoEnv.empty none c0.weaken (Ty.all S0 T0).weaken (Ty.all U0 V0).weaken := by
    have h := hc0.rename (Γ2 := Γ') (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx)
    have hΦ : CoEnv.empty.rename (Rename.succ (s := s) (k := .var)) = CoEnv.empty :=
      funext (fun i => Fin.elim0 i)
    rw [hΦ] at h; exact h
  have hv0 : VTy Γ' (.bare (.var .here)) (Ty.all S0 T0).weaken :=
    .self rfl (.refl (TyEq.refl _))
  have hev : EvTy Γ' (.app (.ret (.bare (.var .here))) c0.weaken) (.var .here) (Ty.all U0 V0).weaken :=
    .app (.ret hv0 .refl) (.single (hc0'.anySubject (some (.var .here))) .refl (TyEq.refl _) (TyEq.refl _))
  obtain ⟨w, hst, hw, ha⟩ := EvTy.eval hwf' Γ'.oracleOk hvar'.toVTy hev
  have hok_init : (Ev.app (.ret (.bare (.var .here))) c0.weaken).coOkRoots blockHere = true :=
    Co.okRoots_weaken_blockHere c0
  have hok_w : w.coOkRoots blockHere = true := hst.coOkRoots hok_init
  have hQ' : PathCoTy Γ CoEnv.empty Q (U0.weaken.substPath Q.path) := by
    rw [Ty.weaken_substPath]; exact hQ
  obtain ⟨t', her', ht'⟩ := peel_view_all_ext wf ht Q.path hw ha hok_w rfl hQ'
  rw [Ty.rename_succ_lift_subst_one_lift] at ht'
  exact ⟨t', her', ht'⟩

/-! ## 5. Peeling an evaluated application view `StoreTy.peel_all` -/

theorem StoreTy.peel_all {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ) :
    ∀ {w : View s} {S : Ty s} {T : Ty (s,x)} {p : Path s} {Q : PathCo s 0},
    VTy Γ w (.all S T) →
    AliasEq Γ w.loc p →
    PathCoTy Γ CoEnv.empty Q S →
    ∃ t' : ATm s,
      PDot.Source.Red ⟨s, σ.erase, .app p Q.path⟩ ⟨s, σ.erase, t'.erase⟩ Rename.id ∧
      TypedTm Γ t' (T.substPath Q.path)
  | .bare r, S, T, p, Q, hv, ha, hQ => by
      rcases VTy.canon_all hst.wf hv with
        ⟨_, S0, T0, h0, hn, hSS0, hTT0⟩ | ⟨_, _, _, _, _, _, _, h0, _, _, _, _, _⟩
      · cases h0
        have hstar : AliasStar Γ p r := (ha.symm.reaches_node_iff hn).mpr .refl
        have hlu : PDot.Source.Lookups σ.erase (.defp p) (.defp r) := hst.aliasStar_to_lookups hstar
        cases hst.nodeAt hn with
        | lam hstep ht hc =>
            obtain ⟨cS, hcS⟩ := hSS0.toCo
            obtain ⟨cT, hcT⟩ := hTT0.symm.toCo
            have hQ' : PathCoTy Γ CoEnv.empty (.cast Q cS) S0 := .cast hQ (hcS.anySubject _)
            obtain ⟨t1, her1, ht1⟩ := peel_co_all hst.wf hst.varOk ht hc hQ'
            simp only [PathCo.path] at her1 ht1
            have hQtop : PathCoTy Γ CoEnv.empty (.cast Q .top) .top := .cast hQ .top
            have hcT' := hcT.esubst (ESub.Ok.one hQtop)
            have hΦ : CoEnv.empty.psubst (ESub.one (.cast Q .top)).paths = CoEnv.empty :=
              funext (fun i => Fin.elim0 i)
            rw [hΦ, ESub.one_paths] at hcT'
            simp only [PathCo.path] at hcT'
            have hlu_val : PDot.Source.Lookups σ.erase (.defp p) (.defv (.lam _ _)) :=
              hlu.trans (.single hstep)
            refine ⟨.cast t1 _, ?_, .cast ht1 hcT'⟩
            dsimp only [ATm.erase]
            rw [her1]
            exact .red_app hlu_val
      · cases h0
  | .wrap k w', S, T, p, Q, hv, ha, hQ => by
      rcases VTy.canon_all hst.wf hv with
        ⟨_, _, _, h0, _, _, _⟩ | ⟨c, d, _, S1, T1, S2, T2, h0, hv', hc, hd, hSS2, hTT2⟩
      · cases h0
      · cases h0
        obtain ⟨cS, hcS⟩ := hSS2.toCo
        obtain ⟨cT, hcT⟩ := hTT2.symm.toCo
        have hQ2 : PathCoTy Γ CoEnv.empty (.cast Q cS) S2 := .cast hQ (hcS.anySubject _)
        have hQ1 : PathCoTy Γ CoEnv.empty (.cast (.cast Q cS) c) S1 := .cast hQ2 (hc.anySubject _)
        obtain ⟨t', hred, ht'⟩ := hst.peel_all hv' ha hQ1
        have hd' := hd.esubst (ESub.Ok.one hQ2)
        have hΦ1 : (CoEnv.empty.weaken).psubst (ESub.one (.cast Q cS)).paths = CoEnv.empty :=
          funext (fun i => Fin.elim0 i)
        rw [hΦ1, ESub.one_paths] at hd'
        simp only [PathCo.path] at hd' hred ht'
        have hQtop : PathCoTy Γ CoEnv.empty (.cast Q .top) .top := .cast hQ .top
        have hcT' := hcT.esubst (ESub.Ok.one hQtop)
        have hΦ2 : CoEnv.empty.psubst (ESub.one (.cast Q .top)).paths = CoEnv.empty :=
          funext (fun i => Fin.elim0 i)
        rw [hΦ2, ESub.one_paths] at hcT'
        simp only [PathCo.path] at hcT'
        exact ⟨.cast (.cast t' _) _, by simpa only [ATm.erase] using hred, .cast (.cast ht' hd') hcT'⟩
  | .both _ _, _, _, _, _, hv, _, _ => by
      rcases VTy.canon_all hst.wf hv with
        ⟨_, _, _, h0, _, _, _⟩ | ⟨_, _, _, _, _, _, _, h0, _, _, _, _, _⟩ <;> cases h0
  | .fldI _ _ _, _, _, _, _, hv, _, _ => by
      rcases VTy.canon_all hst.wf hv with
        ⟨_, _, _, h0, _, _, _⟩ | ⟨_, _, _, _, _, _, _, h0, _, _, _, _, _⟩ <;> cases h0

/-! ## 6. Progress, Preservation, and Type Safety directly on `PDot.Source.Red` -/

/-- One-step outcome of a well-typed term in a well-typed store:
either a value, a lookup-safe path, or a well-typed `PDot.Source.Red` step. -/
inductive StepOrNF {s : Sig} (σ : AStore s) (Γ : Ctx s) (t : ATm s) (T : Ty s) : Prop where
  | val {v : AVal s} {P : Ty s} {c : Co (s,x) 0} :
      t.erase = .val v.erase →
      TypedVal Γ v P →
      CoTy (Γ.cons P true) CoEnv.empty (some (.var .here)) c P.weaken T.weaken →
      StepOrNF σ Γ t T
  | path {P : PathCo s 0} :
      t.erase = .path P.path →
      PathCoTy Γ CoEnv.empty P T →
      PDot.Source.PathSafe σ.erase P.path →
      StepOrNF σ Γ t T
  | step {s' : Sig} {σ' : AStore s'} {Γ' : Ctx s'} {t' : ATm s'} {ρ : Rename s s'} :
      PDot.Source.Red ⟨s, σ.erase, t.erase⟩ ⟨s', σ'.erase, t'.erase⟩ ρ →
      StoreTy σ' Γ' →
      (∀ x, Γ'.lookup (ρ.var x) = (Γ.lookup x).rename ρ) →
      (∀ x, Γ.bare x = true → Γ'.bare (ρ.var x) = true) →
      TypedTm Γ' t' (T.rename ρ) →
      StepOrNF σ Γ t T

/-- Direct Progress + Preservation + `PathSafe` on `PDot.Source.Red`. -/
theorem TypedTm.step_or_nf {σ : AStore s} {Γ : Ctx s} (hst : StoreTy σ Γ)
    {t : ATm s} {T : Ty s} :
    TypedTm Γ t T → StepOrNF σ Γ t T
  | .val hv hc => .val rfl hv hc
  | .path hP => .path rfl hP (hst.path_safe hP)
  | .app hP hQ => by
      obtain ⟨w, _, hw, ha⟩ := EvTy.eval hst.wf Γ.oracleOk hst.varOk.toVTy (hP.toEv hst.varOk.toVTy)
      obtain ⟨t', hred, ht'⟩ := hst.peel_all hw ha hQ
      exact .step hred hst (fun _ => (Ty.rename_id _).symm) (fun _ hx => hx)
        (by rw [Ty.rename_id]; exact ht')
  | .lett (u := u) (T := T0) (U := U) ht0 hu => by
      cases ht0.step_or_nf hst with
      | @val v0 P0 c0 her0 hv0 hc0 =>
          have hu' := hu.narrow hc0
          have her_u : (u.esubst (ESub.narrow c0)).erase = u.erase := by
            rw [ATm.erase_esubst, ESub.narrow_paths, PDot.Source.Tm.subst_ofRename, PDot.Source.Tm.rename_id]
          refine .step (s' := (_,x)) (σ' := .cons σ v0) (Γ' := Γ.cons P0 true)
            (t' := u.esubst (ESub.narrow c0)) (ρ := Rename.succ) ?_ (.cons hst hv0)
            (fun _ => rfl) (fun _ hx => hx) hu'
          dsimp only [ATm.erase, AStore.erase]
          rw [her0, her_u]
          exact .red_let_val
      | @path P0 her0 hP0 _ =>
          have hu' := hu.inst hP0
          rw [Ty.weaken_substPath] at hu'
          have her_u : (u.esubst (ESub.one P0)).erase = u.erase.substPath P0.path := by
            rw [ATm.erase_esubst, ESub.one_paths]; rfl
          refine .step (s' := _) (σ' := σ) (Γ' := Γ)
            (t' := u.esubst (ESub.one P0)) (ρ := Rename.id) ?_ hst
            (fun _ => (Ty.rename_id _).symm) (fun _ hx => hx)
            (by rw [Ty.rename_id]; exact hu')
          dsimp only [ATm.erase]
          rw [her0, her_u]
          exact .red_let_path
      | @step s' σ' Γ' t0' ρ hred0 hst' hlu' hb' ht0' =>
          have hu' := hu.rename (Ctx.cons_lookup_rename hlu' T0 false) (Ctx.cons_bare_rename hb' T0 false)
          rw [Ty.weaken_rename] at hu'
          refine .step (t' := .lett t0' (u.rename ρ.lift)) ?_ hst' hlu' hb' (.lett ht0' hu')
          dsimp only [ATm.erase]
          rw [ATm.erase_rename]
          exact .red_let_tgt hred0
  | .cast (S := S) (T := T) (c := c) ht0 hc => by
      cases ht0.step_or_nf hst with
      | @val v0 P0 c0 her0 hv0 hc0 =>
          have hc' : CoTy (Γ.cons P0 true) CoEnv.empty (some (.var .here)) c.weaken S.weaken T.weaken := by
            have h := hc.rename (Γ2 := Γ.cons P0 true) (ρ := Rename.succ) (fun _ => rfl) (fun _ hx => hx)
            have hΦ : CoEnv.empty.rename (Rename.succ (s := s) (k := .var)) = CoEnv.empty :=
              funext (fun i => Fin.elim0 i)
            rw [hΦ] at h
            exact h.anySubject _
          exact .val her0 hv0 (.seq hc0 hc')
      | @path P0 her0 hP0 _ =>
          have hP' : PathCoTy Γ CoEnv.empty (.cast P0 c) T := .cast hP0 (hc.anySubject _)
          exact .path (P := .cast P0 c) her0 hP' (hst.path_safe hP')
      | @step s' σ' Γ' t0' ρ hred0 hst' hlu' hb' ht0' =>
          have hc' := hc.rename hlu' hb'
          have hΦ : CoEnv.empty.rename ρ = CoEnv.empty := funext (fun i => Fin.elim0 i)
          rw [hΦ] at hc'
          exact .step (t' := .cast t0' (c.rename ρ)) hred0 hst' hlu' hb' (.cast ht0' hc')

/-- Multi-step preservation along `PDot.Source.Reds`: every configuration reachable from a
well-typed `(σ, Γ, t)` remains well-typed under some `(σ', Γ', t')`. -/
theorem TypedTm.reds_preservation {c1 c2 : PDot.Source.Conf} (h : PDot.Source.Reds c1 c2) :
    ∀ {σ : AStore c1.s} {Γ : Ctx c1.s} {t : ATm c1.s} {T : Ty c1.s},
    c1.store = σ.erase → c1.tm = t.erase → StoreTy σ Γ → TypedTm Γ t T →
    ∃ (σ' : AStore c2.s) (Γ' : Ctx c2.s) (t' : ATm c2.s) (T' : Ty c2.s),
      c2.store = σ'.erase ∧ c2.tm = t'.erase ∧ StoreTy σ' Γ' ∧ TypedTm Γ' t' T' := by
  induction h with
  | refl =>
      intro σ Γ t T hσ ht hst htm
      exact ⟨σ, Γ, t, T, hσ, ht, hst, htm⟩
  | @step c1 c' c2 hstep _ ih =>
      intro σ Γ t T hσ ht hst htm
      rcases hstep with ⟨ρ1, hred1⟩
      rcases htm.step_or_nf hst with ⟨her, _, _⟩ | ⟨her, _, _⟩ | ⟨hred2, hst2, _, _, ht2⟩
      · have hnf : PDot.Source.NormForm c1.tm := by rw [ht, her]; exact .nf_val
        exact absurd hred1 hnf.no_red
      · have hnf : PDot.Source.NormForm c1.tm := by rw [ht, her]; exact .nf_path
        exact absurd hred1 hnf.no_red
      · have hred1' : PDot.Source.Red ⟨c1.s, σ.erase, t.erase⟩ c' ρ1 := by
          rw [← hσ, ← ht]; exact hred1
        obtain ⟨heq, _⟩ := PDot.Source.Red.det hred1' hred2
        cases heq
        exact ih rfl rfl hst2 ht2

/-- Type safety for any well-typed closed `CoPDotFix` program (including programs using
cyclic `Co.fix` / `Co.boxDown` coercions):
every reachable `PDot.Source` configuration either takes a `PDot.Source.Step`, is a value,
or is a lookup-safe path (`PathSafe`). -/
theorem TypedTm.safety {a : ATm []} {T : Ty []} (ha : TypedTm Ctx.empty a T)
    {c' : PDot.Source.Conf} (hreds : PDot.Source.Reds ⟨[], .nil, a.erase⟩ c') :
    (∃ c'', PDot.Source.Step c' c'') ∨
    (∃ v, c'.tm = .val v) ∨
    (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p) := by
  obtain ⟨σ', Γ', t', T', hσ, ht, hst, htm⟩ := ha.reds_preservation hreds rfl rfl .nil
  cases htm.step_or_nf hst with
  | val her _ _ => exact .inr (.inl ⟨_, ht.trans her⟩)
  | path her _ hps => exact .inr (.inr ⟨_, ht.trans her, hσ ▸ hps⟩)
  | @step s'' σ'' _ t'' ρ hred _ _ _ _ =>
      left
      have hred' : PDot.Source.Red c' ⟨s'', σ''.erase, t''.erase⟩ ρ := by
        rw [← hσ, ← ht] at hred; exact hred
      exact ⟨⟨s'', σ''.erase, t''.erase⟩, ρ, hred'⟩

/-- Extended reduction progress (`PDot.Source.ExtRed`): every reachable configuration from a
well-typed closed `CoPDotFix` program either is a value or takes an `ExtRed` step. -/
theorem TypedTm.ext_safety {a : ATm []} {T : Ty []} (ha : TypedTm Ctx.empty a T)
    {c' : PDot.Source.Conf} (hreds : PDot.Source.Reds ⟨[], .nil, a.erase⟩ c') :
    (∃ v, c'.tm = .val v) ∨ ∃ c'', PDot.Source.ExtRed c' c'' := by
  rcases ha.safety hreds with ⟨c'', hst⟩ | ⟨v, hv⟩ | ⟨p, hp, hps⟩
  · exact .inr ⟨c'', .er_red hst⟩
  · exact .inl ⟨v, hv⟩
  · rcases hps (.defp p) .refl with ⟨_, hcontra⟩ | ⟨r', hl⟩
    · cases hcontra
    · right
      exact ⟨⟨c'.s, c'.store, r'.toTm⟩, by
        have h : PDot.Source.ExtRed ⟨c'.s, c'.store, .path p⟩ ⟨c'.s, c'.store, r'.toTm⟩ := .er_lookup hl
        rw [← hp] at h; exact h⟩

/-- **End-to-end Type Safety for full `PDot.Source`:**
every closed well-typed `PDot.Source` program (`PDot.Source.HasTy .nil t T`) is type-safe
under `PDot.Source.Reds` (with `PathSafe` on path normal forms). -/
theorem pdot_source_safety {t : PDot.Source.Tm []} {T : PDot.Source.Ty []} (h : PDot.Source.HasTy .nil t T)
    {c' : PDot.Source.Conf} (hreds : PDot.Source.Reds ⟨[], .nil, t⟩ c') :
    (∃ c'', PDot.Source.Step c' c'') ∨
    (∃ v, c'.tm = .val v) ∨
    (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p) := by
  obtain ⟨a, ha, her⟩ := elaboration h
  rw [← her] at hreds
  exact ha.safety hreds

/-- End-to-end `ExtRed` safety for full `PDot.Source`. -/
theorem pdot_source_ext_safety {t : PDot.Source.Tm []} {T : PDot.Source.Ty []} (h : PDot.Source.HasTy .nil t T)
    {c' : PDot.Source.Conf} (hreds : PDot.Source.Reds ⟨[], .nil, t⟩ c') :
    (∃ v, c'.tm = .val v) ∨ ∃ c'', PDot.Source.ExtRed c' c'' := by
  obtain ⟨a, ha, her⟩ := elaboration h
  rw [← her] at hreds
  exact ha.ext_safety hreds

end CoPDotFix

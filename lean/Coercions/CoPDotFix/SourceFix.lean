import Coercions.CoPDotFix.Safety

/-!
# Unified Cyclic + Union Source Calculus (`CoPDotFix.SourceFix`) with End-to-End Safety

`HasTyFix`, `DefTyFix`, `DefsTyFix`, and `SubS` type plain, coercion-free `PDot.Source.Tm` /
`PDot.Source.Defs` using `CoPDotFix.Ty` (full pDOT types + native unions `Ty.or`). They include:

* All 13 + 4 + 2 + 14 rules of `PDot.Source.{HasTy, DefTy, DefsTy, Sub}`;
* Native unions and distributivity (`SubS.{subtyp_or_inl, subtyp_or_inr, subtyp_or_case, subtyp_distL}`);
* Non-dependent recursive unfolding (`SubS.subtyp_unfoldFree : μ(z. T↑) <: T`) and non-dependent
  recursive covariance (`SubS.subtyp_mu`);
* Later-free cyclic subtyping (`SubS.subtyp_fix : SubFix .free Γ ∅ none S T → SubS Γ S T`);
* Self-bound packaging of an object literal (`HasTyFix.ty_new_pub`).

Every closed `HasTyFix` derivation elaborates into `CoPDotFix` with literal syntactic erasure
(`a.erase = t`), yielding direct type safety (`pdotfix_source_safety`, `pdotfix_source_ext_safety`)
on `PDot.Source.{Reds, Step, PathSafe, ExtRed}`.

Includes three closed, coercion-free source programs proved safe:
1. `ChurchBool`: cyclic Church-Boolean module exported at `B : R..R` (`ty_new_pub` + `SubFix.fix`);
2. `FlatOption`: WadlerFest 2016 Version-2 `Option` module exported at the **flat** abstract
   interface (`o.Option ∧ {T : A.A..A.A} ∧ {get : x.type}` — no μ-wrapper!) via `SubFix.ofMu` +
   `SubFix.unfoldFree`, with a full closed client calling `mkSome` and `pmatch`;
3. `UnionDist`: union introduction + `distL` distributivity + `or_case` elimination.
-/

namespace CoPDotFix.SourceFix

open Paths.FCdot (Kind Sig BVar Rename Label Path PathSubst)
open CoPDotFix

/-! ## 1. The unified cyclic + union source calculus -/

mutual

/-- `Γ ⊢ t : T` in the unified cyclic + union source calculus. -/
inductive HasTyFix : {s : Sig} → Ctx s → PDot.Source.Tm s → Ty s → Prop where
  | ty_var : Γ.lookup x = T → HasTyFix Γ (.path (.var x)) T
  | ty_all_intro : HasTyFix (Γ.cons S false) t U →
      HasTyFix Γ (.val (.lam S.eraseToPDot t)) (.all S U)
  | ty_all_elim : HasTyFix Γ (.path p) (.all S T) → HasTyFix Γ (.path q) S →
      HasTyFix Γ (.app p q) (T.substPath q)
  | ty_new_intro : DefsTyFix (Γ.consSelf T true) (.var .here) ds T →
      HasTyFix Γ (.val (.new T.eraseToPDot ds)) (.mu T)
  /-- Self-bound packaging of an object literal at its bare self location `z : μ(z. T)`. -/
  | ty_new_pub : DefsTyFix (Γ.consSelf T true) (.var .here) ds T →
      SubFix .free (Γ.cons (.mu T) true) CoEnv.empty (some (.var .here)) (Ty.mu T).weaken U.weaken →
      HasTyFix Γ (.val (.new T.eraseToPDot ds)) U
  | ty_new_elim : HasTyFix Γ (.path p) (.rcd (.trm a T)) → HasTyFix Γ (.path (p.sel a)) T
  | ty_rcd_intro : HasTyFix Γ (.path (p.sel a)) T → HasTyFix Γ (.path p) (.rcd (.trm a T))
  | ty_let : HasTyFix Γ t T → HasTyFix (Γ.cons T false) u U.weaken → HasTyFix Γ (.lett t u) U
  | ty_sngl : HasTyFix Γ (.path p) (.sngl q) → HasTyFix Γ (.path q) T → HasTyFix Γ (.path p) T
  | ty_path_elim : HasTyFix Γ (.path p) (.sngl q) → HasTyFix Γ (.path (q.sel a)) T →
      HasTyFix Γ (.path (p.sel a)) (.sngl (q.sel a))
  | ty_rec_intro : HasTyFix Γ (.path p) (T.substPath p) → HasTyFix Γ (.path p) (.mu T)
  | ty_rec_elim : HasTyFix Γ (.path p) (.mu T) → HasTyFix Γ (.path p) (T.substPath p)
  | ty_and_intro : HasTyFix Γ (.path p) T → HasTyFix Γ (.path p) U →
      HasTyFix Γ (.path p) (.and T U)
  | ty_sub : HasTyFix Γ t T → SubS Γ T U → HasTyFix Γ t U

/-- `Γ ⊢[r] d : D`. -/
inductive DefTyFix : {s : Sig} → Ctx s → Path s → PDot.Source.Def s → Dec s → Prop where
  | ty_def_typ : DefTyFix Γ r (.typ A T.eraseToPDot) (.typ A T T)
  | ty_def_all : HasTyFix Γ (.val (.lam T0 t)) (.all U V) →
      DefTyFix Γ r (.trm b (.defv (.lam T0 t))) (.trm b (.all U V))
  | ty_def_new : (Ty.mu T).tight = true →
      DefsTyFix Γ (r.sel b) (ds.substPath (r.sel b)) (T.substPath (r.sel b)) →
      DefTyFix Γ r (.trm b (.defv (.new T.eraseToPDot ds))) (.trm b (.mu T))
  | ty_def_path : HasTyFix Γ (.path q) T → DefTyFix Γ r (.trm b (.defp q)) (.trm b (.sngl q))

/-- `Γ ⊢[r] ds :: T`. -/
inductive DefsTyFix : {s : Sig} → Ctx s → Path s → PDot.Source.Defs s → Ty s → Prop where
  | ty_defs_one : DefTyFix Γ r d D → DefsTyFix Γ r (.cons .nil d) (.rcd D)
  | ty_defs_cons : DefsTyFix Γ r ds T → DefTyFix Γ r d D → ds.hasnt d.label →
      DefsTyFix Γ r (.cons ds d) (.and T (.rcd D))

/-- `Γ ⊢ S <: T`: the 14 pDOT rules plus native unions, distributivity, non-dependent `μ` rules,
and later-free cyclic subtyping `SubFix`. -/
inductive SubS : {s : Sig} → Ctx s → Ty s → Ty s → Prop where
  | subtyp_top : SubS Γ T .top
  | subtyp_bot : SubS Γ .bot T
  | subtyp_refl : SubS Γ T T
  | subtyp_trans : SubS Γ S T → SubS Γ T U → SubS Γ S U
  | subtyp_and11 : SubS Γ (.and T U) T
  | subtyp_and12 : SubS Γ (.and T U) U
  | subtyp_and2 : SubS Γ S T → SubS Γ S U → SubS Γ S (.and T U)
  | subtyp_or_inl : SubS Γ S (.or S T)
  | subtyp_or_inr : SubS Γ T (.or S T)
  | subtyp_or_case : SubS Γ S U → SubS Γ T U → SubS Γ (.or S T) U
  | subtyp_distL : SubS Γ (.and (.or S1 S2) U) (.or (.and S1 U) (.and S2 U))
  | subtyp_unfoldFree : SubS Γ (.mu T.weaken) T
  | subtyp_fld : SubS Γ T U → SubS Γ (.rcd (.trm a T)) (.rcd (.trm a U))
  | subtyp_typ : SubS Γ S₂ S₁ → SubS Γ T₁ T₂ →
      SubS Γ (.rcd (.typ A S₁ T₁)) (.rcd (.typ A S₂ T₂))
  | subtyp_sngl_pq : HasTyFix Γ (.path p) (.sngl q) → HasTyFix Γ (.path q) U →
      Repl p q T T' → SubS Γ T T'
  | subtyp_sngl_qp : HasTyFix Γ (.path p) (.sngl q) → HasTyFix Γ (.path q) U →
      Repl q p T T' → SubS Γ T T'
  | subtyp_sel2 : HasTyFix Γ (.path p) (.rcd (.typ A S T)) → SubS Γ S (.sel p A)
  | subtyp_sel1 : HasTyFix Γ (.path p) (.rcd (.typ A S T)) → SubS Γ (.sel p A) T
  | subtyp_all : SubS Γ S₂ S₁ → SubS (Γ.cons S₂ false) T₁ T₂ →
      SubS Γ (.all S₁ T₁) (.all S₂ T₂)
  | subtyp_fix : SubFix .free Γ CoEnv.empty none S T → SubS Γ S T

end

/-! ## 2. Elaboration into `CoPDotFix` with exact erasure -/

private theorem CoEnv.empty_weaken_eq' (s : Sig) :
    (CoEnv.empty (s := s)).weaken = CoEnv.empty := funext (fun i => Fin.elim0 i)

mutual

theorem elab_sub {s : Sig} {Γ : Ctx s} {S T : Ty s} :
    SubS Γ S T → ∃ c, CoTy Γ CoEnv.empty none c S T
  | .subtyp_top => ⟨.top, .top⟩
  | .subtyp_bot => ⟨.bot, .bot⟩
  | .subtyp_refl => ⟨.id, .id⟩
  | .subtyp_trans h1 h2 =>
      let ⟨c1, k1⟩ := elab_sub h1
      let ⟨c2, k2⟩ := elab_sub h2
      ⟨.seq c1 c2, .seq k1 k2⟩
  | .subtyp_and11 => ⟨.andL .id, .andL .id⟩
  | .subtyp_and12 => ⟨.andR .id, .andR .id⟩
  | .subtyp_and2 h1 h2 =>
      let ⟨c1, k1⟩ := elab_sub h1
      let ⟨c2, k2⟩ := elab_sub h2
      ⟨.pair c1 c2, .pair k1 k2⟩
  | .subtyp_or_inl => ⟨.inl .id, .inl .id⟩
  | .subtyp_or_inr => ⟨.inr .id, .inr .id⟩
  | .subtyp_or_case h1 h2 =>
      let ⟨c1, k1⟩ := elab_sub h1
      let ⟨c2, k2⟩ := elab_sub h2
      ⟨.case c1 c2, .case k1 k2⟩
  | .subtyp_distL => ⟨.distL, .distL⟩
  | .subtyp_unfoldFree => ⟨.unfoldFree, .unfoldFree⟩
  | .subtyp_fld h =>
      let ⟨c, k⟩ := elab_sub h
      ⟨.fld _ c, .fld k⟩
  | .subtyp_typ h1 h2 =>
      let ⟨c1, k1⟩ := elab_sub h1
      let ⟨c2, k2⟩ := elab_sub h2
      ⟨.typ _ c1 c2, .typ k1 k2⟩
  | .subtyp_sngl_pq hp _ hr => by
      obtain ⟨P, hp_eq, hP⟩ := elab_path hp _ rfl
      rw [← hp_eq] at hr
      obtain ⟨⟨c, hc, _⟩, _⟩ := Repl.elab (PathCo.okRoots_true P) hP hr
      exact ⟨c, hc⟩
  | .subtyp_sngl_qp hp _ hr => by
      obtain ⟨P, hp_eq, hP⟩ := elab_path hp _ rfl
      rw [← hp_eq] at hr
      obtain ⟨_, ⟨c, hc, _⟩⟩ := Repl.elab (PathCo.okRoots_true P) hP hr.swap
      exact ⟨c, hc⟩
  | .subtyp_sel2 hp => by
      obtain ⟨P, hp_eq, hP⟩ := elab_path hp _ rfl
      rw [← hp_eq]
      exact ⟨.down P _, .down hP⟩
  | .subtyp_sel1 hp => by
      obtain ⟨P, hp_eq, hP⟩ := elab_path hp _ rfl
      rw [← hp_eq]
      exact ⟨.up P _, .up hP⟩
  | .subtyp_all h1 h2 => by
      obtain ⟨c1, k1⟩ := elab_sub h1
      obtain ⟨c2, k2⟩ := elab_sub h2
      rw [← CoEnv.empty_weaken_eq'] at k2
      exact ⟨.all c1 c2, .all k1 k2⟩
  | .subtyp_fix h => ⟨h.elabCo, h.elabCo_typed.1⟩

theorem elab_path {s : Sig} {Γ : Ctx s} {t : PDot.Source.Tm s} {T : Ty s} :
    HasTyFix Γ t T → ∀ p, t = .path p →
      ∃ P : PathCo s 0, P.path = p ∧ PathCoTy Γ CoEnv.empty P T
  | .ty_var heq, _, e => by cases e; subst heq; exact ⟨.var _, rfl, .var⟩
  | .ty_all_intro _, _, e => by cases e
  | .ty_all_elim _ _, _, e => by cases e
  | .ty_new_intro _, _, e => by cases e
  | .ty_new_pub _ _, _, e => by cases e
  | .ty_new_elim h, _, e => by
      cases e
      obtain ⟨P, hp, hP⟩ := elab_path h _ rfl
      exact ⟨.sel P _, by simp [PathCo.path, hp], .sel hP⟩
  | .ty_rcd_intro (p := p) h, _, e => by
      cases e
      obtain ⟨Q, hq, hQ⟩ := elab_path h _ rfl
      exact ⟨.fldI p _ Q, rfl, .fldI hQ hq⟩
  | .ty_let _ _, _, e => by cases e
  | .ty_sngl h1 h2, _, e => by
      cases e
      obtain ⟨P, hp, hP⟩ := elab_path h1 _ rfl
      obtain ⟨Q, hq, hQ⟩ := elab_path h2 _ rfl
      rw [← hq] at hP
      exact ⟨.sngl P Q, hp, .sngl hP hQ⟩
  | .ty_path_elim h1 h2, _, e => by
      cases e
      obtain ⟨P, hp, hP⟩ := elab_path h1 _ rfl
      obtain ⟨Q, hq, hQ⟩ := elab_path h2 _ rfl
      exact ⟨.selS P _ Q, by simp [PathCo.path, hp], .selS hP hQ hq⟩
  | .ty_rec_intro (p := p) h, _, e => by
      cases e
      obtain ⟨P, hp, hP⟩ := elab_path h p rfl
      rw [← hp] at hP
      exact ⟨.cast P .fold, hp, .cast hP .fold⟩
  | .ty_rec_elim (p := p) h, _, e => by
      cases e
      obtain ⟨P, hp, hP⟩ := elab_path h p rfl
      have h' : PathCoTy Γ CoEnv.empty (.cast P .unfold) (Ty.substPath _ P.path) := .cast hP .unfold
      rw [hp] at h'
      exact ⟨.cast P .unfold, hp, h'⟩
  | .ty_and_intro (p := p) h1 h2, _, e => by
      cases e
      obtain ⟨P, hp, hP⟩ := elab_path h1 p rfl
      obtain ⟨Q, hq, hQ⟩ := elab_path h2 p rfl
      exact ⟨.both P Q, hp, .both hP hQ (hp.trans hq.symm)⟩
  | .ty_sub h hs, p, e => by
      obtain ⟨P, hp, hP⟩ := elab_path h p e
      obtain ⟨c, hc⟩ := elab_sub hs
      exact ⟨.cast P c, hp, .cast hP (hc.anySubject _)⟩

theorem elab_lam {s : Sig} {Γ : Ctx s} {t : PDot.Source.Tm s} {A : Ty s} :
    HasTyFix Γ t A → ∀ (S0 : PDot.Source.Ty s) (t0 : PDot.Source.Tm (s,x)),
      t = .val (.lam S0 t0) →
      ∃ (S : Ty s) (t' : ATm (s,x)) (T0 : Ty (s,x)) (c : Co s 0),
        S.eraseToPDot = S0 ∧
        TypedTm (Γ.cons S false) t' T0 ∧
        CoTy Γ CoEnv.empty none c (.all S T0) A ∧
        t'.erase = t0
  | .ty_all_intro (S := S) h, _, _, e => by
      cases e
      obtain ⟨t', ht', her⟩ := elab_tm h
      exact ⟨S, t', _, .id, rfl, ht', .id, her⟩
  | .ty_sub h hs, S0, t0, e => by
      obtain ⟨S, t', T0, c1, hS, ht', hc1, her⟩ := elab_lam h S0 t0 e
      obtain ⟨c2, hc2⟩ := elab_sub hs
      exact ⟨S, t', T0, .seq c1 c2, hS, ht', .seq hc1 hc2, her⟩
  | .ty_var _, _, _, e | .ty_all_elim _ _, _, _, e | .ty_new_intro _, _, _, e
  | .ty_new_pub _ _, _, _, e | .ty_new_elim _, _, _, e | .ty_rcd_intro _, _, _, e
  | .ty_let _ _, _, _, e | .ty_sngl _ _, _, _, e | .ty_path_elim _ _, _, _, e
  | .ty_rec_intro _, _, _, e | .ty_rec_elim _, _, _, e | .ty_and_intro _ _, _, _, e => by cases e

theorem elab_tm {s : Sig} {Γ : Ctx s} {t : PDot.Source.Tm s} {T : Ty s} :
    HasTyFix Γ t T → ∃ a : ATm s, TypedTm Γ a T ∧ a.erase = t
  | .ty_var heq => by subst heq; exact ⟨.path (.var _), .path .var, rfl⟩
  | .ty_all_intro h => by
      obtain ⟨t', ht', her⟩ := elab_tm h
      exact ⟨.val (.lam _ t') .id, .val (.lam ht') .id, by simp [ATm.erase, AVal.erase, her]⟩
  | .ty_all_elim h1 h2 => by
      obtain ⟨P, hp, hP⟩ := elab_path h1 _ rfl
      obtain ⟨Q, hq, hQ⟩ := elab_path h2 _ rfl
      have h : TypedTm Γ (.app P Q) (Ty.substPath _ Q.path) := .app hP hQ
      rw [hq] at h
      exact ⟨.app P Q, h, by simp [ATm.erase, hp, hq]⟩
  | .ty_new_intro hds => by
      obtain ⟨ds', hds', her⟩ := elab_defs hds
      exact ⟨.val (.new _ ds') .id, .val (.new hds') .id, by simp [ATm.erase, AVal.erase, her]⟩
  | .ty_new_pub hds hs => by
      obtain ⟨ds', hds', her⟩ := elab_defs hds
      exact ⟨.val (.new _ ds') hs.elabCo, .val (.new hds') hs.elabCo_typed.1,
        by simp [ATm.erase, AVal.erase, her]⟩
  | .ty_new_elim h => by
      obtain ⟨P, hp, hP⟩ := elab_path h _ rfl
      exact ⟨.path (.sel P _), .path (.sel hP), by simp [ATm.erase, PathCo.path, hp]⟩
  | .ty_rcd_intro h => by
      obtain ⟨Q, hq, hQ⟩ := elab_path h _ rfl
      exact ⟨.path (.fldI _ _ Q), .path (.fldI hQ hq), rfl⟩
  | .ty_let h1 h2 => by
      obtain ⟨t', ht', her1⟩ := elab_tm h1
      obtain ⟨u', hu', her2⟩ := elab_tm h2
      exact ⟨.lett t' u', .lett ht' hu', by simp [ATm.erase, her1, her2]⟩
  | .ty_sngl h1 h2 => by
      obtain ⟨P, hp, hP⟩ := elab_path h1 _ rfl
      obtain ⟨Q, hq, hQ⟩ := elab_path h2 _ rfl
      rw [← hq] at hP
      exact ⟨.path (.sngl P Q), .path (.sngl hP hQ), by simp [ATm.erase, PathCo.path, hp]⟩
  | .ty_path_elim h1 h2 => by
      obtain ⟨P, hp, hP⟩ := elab_path h1 _ rfl
      obtain ⟨Q, hq, hQ⟩ := elab_path h2 _ rfl
      exact ⟨.path (.selS P _ Q), .path (.selS hP hQ hq), by simp [ATm.erase, PathCo.path, hp]⟩
  | .ty_rec_intro h => by
      obtain ⟨P, hp, hP⟩ := elab_path h _ rfl
      rw [← hp] at hP
      exact ⟨.path (.cast P .fold), .path (.cast hP .fold), by simp [ATm.erase, PathCo.path, hp]⟩
  | .ty_rec_elim h => by
      obtain ⟨P, hp, hP⟩ := elab_path h _ rfl
      have h' : PathCoTy Γ CoEnv.empty (.cast P .unfold) (Ty.substPath _ P.path) := .cast hP .unfold
      rw [hp] at h'
      exact ⟨.path (.cast P .unfold), .path h', by simp [ATm.erase, PathCo.path, hp]⟩
  | .ty_and_intro h1 h2 => by
      obtain ⟨P, hp, hP⟩ := elab_path h1 _ rfl
      obtain ⟨Q, hq, hQ⟩ := elab_path h2 _ rfl
      exact ⟨.path (.both P Q), .path (.both hP hQ (hp.trans hq.symm)),
        by simp [ATm.erase, PathCo.path, hp]⟩
  | .ty_sub h hs => by
      obtain ⟨a, ha, her⟩ := elab_tm h
      obtain ⟨c, hc⟩ := elab_sub hs
      exact ⟨.cast a c, .cast ha hc, her⟩

theorem elab_def {s : Sig} {Γ : Ctx s} {r : Path s} {d : PDot.Source.Def s} {D : Dec s} :
    DefTyFix Γ r d D → ∃ a : ADef s, TypedDef Γ r a D ∧ a.erase = d
  | .ty_def_typ => ⟨.typ _ _, .typ, rfl⟩
  | .ty_def_all h => by
      obtain ⟨S, t', T0, c, hS, ht', hc, her⟩ := elab_lam h _ _ rfl
      exact ⟨.trm _ (.deflam S t' c), .all ht' hc, by simp [ADef.erase, ARhs.erase, hS, her]⟩
  | .ty_def_new htight hds => by
      obtain ⟨opened, hop, her⟩ := elab_defs hds
      exact ⟨.trm _ (.defnew _ _ opened), .new htight her hop, rfl⟩
  | .ty_def_path h => by
      obtain ⟨Q, hq, hQ⟩ := elab_path h _ rfl
      subst hq
      exact ⟨.trm _ (.defp Q), .path hQ, rfl⟩

theorem elab_defs {s : Sig} {Γ : Ctx s} {r : Path s} {ds : PDot.Source.Defs s} {T : Ty s} :
    DefsTyFix Γ r ds T → ∃ a : ADefs s, TypedDefs Γ r a T ∧ a.erase = ds
  | .ty_defs_one hd => by
      obtain ⟨a, ha, her⟩ := elab_def hd
      exact ⟨.cons .nil a, .one ha, by simp [ADefs.erase, her]⟩
  | .ty_defs_cons hds hd hnt => by
      obtain ⟨as, has, hers⟩ := elab_defs hds
      obtain ⟨a, ha, her⟩ := elab_def hd
      have hnt' : as.hasnt a.label := by
        rw [← ADefs.erase_hasnt, hers, ← ADef.erase_label, her]; exact hnt
      exact ⟨.cons as a, .cons has ha hnt', by simp [ADefs.erase, hers, her]⟩

end

/-- **Elaboration**: every closed `HasTyFix` derivation yields a typed `CoPDotFix` term whose
erasure is the source term, literally. -/
theorem elaborationFix {t : PDot.Source.Tm []} {T : Ty []} (h : HasTyFix Ctx.empty t T) :
    ∃ a : ATm [], TypedTm Ctx.empty a T ∧ a.erase = t :=
  elab_tm h

/-! ## 3. End-to-end safety on `PDot.Source.Red` -/

/-- **Safety of the unified cyclic + union source calculus**: every reachable configuration of a
closed `HasTyFix`-typed program steps, is a value, or is a lookup-safe path. -/
theorem pdotfix_source_safety {t : PDot.Source.Tm []} {T : Ty []} (h : HasTyFix Ctx.empty t T)
    {c' : PDot.Source.Conf} (hreds : PDot.Source.Reds ⟨[], .nil, t⟩ c') :
    (∃ c'', PDot.Source.Step c' c'') ∨
    (∃ v, c'.tm = .val v) ∨
    (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p) := by
  obtain ⟨a, ha, her⟩ := elaborationFix h
  rw [← her] at hreds
  exact ha.safety hreds

/-- **Extended-reduction safety** (`PDot.Source.ExtRed`) of the unified source calculus. -/
theorem pdotfix_source_ext_safety {t : PDot.Source.Tm []} {T : Ty []} (h : HasTyFix Ctx.empty t T)
    {c' : PDot.Source.Conf} (hreds : PDot.Source.Reds ⟨[], .nil, t⟩ c') :
    (∃ v, c'.tm = .val v) ∨ ∃ c'', PDot.Source.ExtRed c' c'' := by
  obtain ⟨a, ha, her⟩ := elaborationFix h
  rw [← her] at hreds
  exact ha.ext_safety hreds

/-! ## 4. Plain pDOT embeds into `SourceFix` -/

mutual

theorem embed_sub {s : Sig} {G : PDot.Source.Ctx s} (b : BVar s .var → Bool)
    {S T : PDot.Source.Ty s} :
    PDot.Source.Sub G S T → SubS (ofPDot G b) (Ty.ofPDot S) (Ty.ofPDot T)
  | .subtyp_top => .subtyp_top
  | .subtyp_bot => .subtyp_bot
  | .subtyp_refl => .subtyp_refl
  | .subtyp_trans h1 h2 => .subtyp_trans (embed_sub b h1) (embed_sub b h2)
  | .subtyp_and11 => .subtyp_and11
  | .subtyp_and12 => .subtyp_and12
  | .subtyp_and2 h1 h2 => .subtyp_and2 (embed_sub b h1) (embed_sub b h2)
  | .subtyp_fld h => .subtyp_fld (embed_sub b h)
  | .subtyp_typ h1 h2 => .subtyp_typ (embed_sub b h1) (embed_sub b h2)
  | .subtyp_sngl_pq h1 h2 hr => .subtyp_sngl_pq (embed_tm b h1) (embed_tm b h2) (Repl.ofPDot hr)
  | .subtyp_sngl_qp h1 h2 hr => .subtyp_sngl_qp (embed_tm b h1) (embed_tm b h2) (Repl.ofPDot hr)
  | .subtyp_sel2 h => .subtyp_sel2 (embed_tm b h)
  | .subtyp_sel1 h => .subtyp_sel1 (embed_tm b h)
  | .subtyp_all h1 h2 => by
      have h2' := embed_sub (extBare b false) h2
      rw [ofPDot_cons] at h2'
      exact .subtyp_all (embed_sub b h1) h2'

theorem embed_tm {s : Sig} {G : PDot.Source.Ctx s} (b : BVar s .var → Bool)
    {t : PDot.Source.Tm s} {T : PDot.Source.Ty s} :
    PDot.Source.HasTy G t T → HasTyFix (ofPDot G b) t (Ty.ofPDot T)
  | .ty_var heq => .ty_var (by simp only [ofPDot, heq])
  | .ty_all_intro (S := S) h => by
      have h' := embed_tm (extBare b false) h
      rw [ofPDot_cons] at h'
      have := HasTyFix.ty_all_intro h'
      rw [Ty.eraseToPDot_ofPDot] at this
      exact this
  | .ty_all_elim (T := T) (q := q) h1 h2 => by
      have := HasTyFix.ty_all_elim (embed_tm b h1) (embed_tm b h2)
      rw [← Ty.ofPDot_substPath] at this
      exact this
  | .ty_new_intro (T := T) h => by
      have h' := embed_defs (extBare b true) h
      rw [ofPDot_consSelf] at h'
      have := HasTyFix.ty_new_intro h'
      rw [Ty.eraseToPDot_ofPDot] at this
      exact this
  | .ty_new_elim h => .ty_new_elim (embed_tm b h)
  | .ty_rcd_intro h => .ty_rcd_intro (embed_tm b h)
  | .ty_let (U := U) h1 h2 => by
      have h2' := embed_tm (extBare b false) h2
      rw [ofPDot_cons, Ty.ofPDot_weaken] at h2'
      exact .ty_let (embed_tm b h1) h2'
  | .ty_sngl h1 h2 => .ty_sngl (embed_tm b h1) (embed_tm b h2)
  | .ty_path_elim h1 h2 => .ty_path_elim (embed_tm b h1) (embed_tm b h2)
  | .ty_rec_intro (T := T) (p := p) h => by
      have h' := embed_tm b h
      rw [Ty.ofPDot_substPath] at h'
      exact .ty_rec_intro h'
  | .ty_rec_elim (T := T) (p := p) h => by
      have := HasTyFix.ty_rec_elim (embed_tm b h)
      rw [← Ty.ofPDot_substPath] at this
      exact this
  | .ty_and_intro h1 h2 => .ty_and_intro (embed_tm b h1) (embed_tm b h2)
  | .ty_sub h hs => .ty_sub (embed_tm b h) (embed_sub b hs)

theorem embed_def {s : Sig} {G : PDot.Source.Ctx s} (b : BVar s .var → Bool)
    {r : Path s} {d : PDot.Source.Def s} {D : PDot.Source.Dec s} :
    PDot.Source.DefTy G r d D → DefTyFix (ofPDot G b) r d (Dec.ofPDot D)
  | .ty_def_typ (A := A) (T := T) => by
      have := DefTyFix.ty_def_typ (Γ := ofPDot G b) (r := r) (A := A) (T := Ty.ofPDot T)
      rw [Ty.eraseToPDot_ofPDot] at this
      exact this
  | .ty_def_all h => .ty_def_all (embed_tm b h)
  | .ty_def_new (T := T) ht h => by
      have h' := embed_defs b h
      rw [Ty.ofPDot_substPath] at h'
      have := DefTyFix.ty_def_new (Ty.ofPDot_tight (.mu T) ht) h'
      rw [Ty.eraseToPDot_ofPDot] at this
      exact this
  | .ty_def_path h => .ty_def_path (embed_tm b h)

theorem embed_defs {s : Sig} {G : PDot.Source.Ctx s} (b : BVar s .var → Bool)
    {r : Path s} {ds : PDot.Source.Defs s} {T : PDot.Source.Ty s} :
    PDot.Source.DefsTy G r ds T → DefsTyFix (ofPDot G b) r ds (Ty.ofPDot T)
  | .ty_defs_one h => .ty_defs_one (embed_def b h)
  | .ty_defs_cons h1 h2 hnt => .ty_defs_cons (embed_defs b h1) (embed_def b h2) hnt

end

/-- **Embedding**: every closed plain pDOT typing is a typing of the unified calculus. -/
theorem embedding {t : PDot.Source.Tm []} {T : PDot.Source.Ty []} (h : PDot.Source.HasTy .nil t T) :
    HasTyFix Ctx.empty t (Ty.ofPDot T) := by
  have h' := embed_tm emptyBare h
  rw [ofPDot_nil] at h'
  exact h'

/-- Plain pDOT safety recovered through the unified calculus (`embedding` + `pdotfix_source_safety`). -/
theorem pdot_source_safety_via_fix {t : PDot.Source.Tm []} {T : PDot.Source.Ty []}
    (h : PDot.Source.HasTy .nil t T) {c' : PDot.Source.Conf}
    (hreds : PDot.Source.Reds ⟨[], .nil, t⟩ c') :
    (∃ c'', PDot.Source.Step c' c'') ∨
    (∃ v, c'.tm = .val v) ∨
    (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p) :=
  pdotfix_source_safety (embedding h) hreds

/-! ## 5. Example 1 (`ChurchBool`): cyclic Church-Boolean module exported at `B : R..R` -/

namespace ChurchBool

abbrev LB : Label := .typ 0
abbrev lpick : Label := .trm 0
abbrev ltt : Label := .trm 1

abbrev R {s : Sig} : Ty s := .rcd (.trm lpick (.all .top (.all .top .top)))
abbrev FT {s : Sig} : Ty s := .all .top (.all .top .top)
abbrev zB {s : Sig} : Ty (s,x) := .sel (.var .here) LB
abbrev ModBody {s : Sig} : Ty (s,x) :=
  .and (.rcd (.typ LB (.and zB R) (.and zB R))) (.rcd (.trm ltt (.all .top (.sel (.var (.there .here)) LB))))
abbrev PubBody {s : Sig} : Ty (s,x) :=
  .and (.rcd (.typ LB R R)) (.rcd (.trm ltt (.all .top (.sel (.var (.there .here)) LB))))

def pickTrue {s : Sig} : PDot.Source.Val s := .lam .top (.val (.lam .top (.path (.var (.there .here)))))
def trueDefs {s : Sig} : PDot.Source.Defs (s,x) := .cons .nil (.trm lpick (.defv pickTrue))
def ttBody {s : Sig} : PDot.Source.Tm s := .val (.new R.eraseToPDot trueDefs)
def boolDefs : PDot.Source.Defs ([],x) :=
  .cons (.cons .nil (.typ LB (Ty.and zB R).eraseToPDot)) (.trm ltt (.defv (.lam .top ttBody)))

/-- Closed, coercion-free cyclic Church-Boolean source program. -/
def prog : PDot.Source.Tm [] :=
  .lett (.val (.new ModBody.eraseToPDot boolDefs))
    (.lett (.val (.lam .top (.path (.var .here))))
      (.lett (.app (.sel (.var (.there .here)) ltt) (.var .here))
        (.path (.sel (.var .here) lpick))))

abbrev Γz : Ctx ([],x) := Ctx.empty.consSelf ModBody true
abbrev Γ1 : Ctx (([],x),x) := Γz.cons .top false
abbrev Γ2 : Ctx ((([],x),x),x) := Γ1.cons (.mu R) true
abbrev Γm : Ctx ([],x) := Ctx.empty.cons (.mu ModBody) true

/-- `R <: z.B` in the body of `tt`, by Park induction through the bare self `z`. -/
def R_sub_zB_tt {o : Option (Path ((([],x),x),x))} :
    SubFix .free Γ2 CoEnv.empty o R (.sel (.var (.there (.there .here))) LB) := by
  refine .fix (o' := none) ?_ (.inl rfl)
  have hP : PathCoTy Γ2 (CoEnv.empty.cons (none, R, .sel (.var (.there (.there .here))) LB))
      (.cast (.var (.there (.there .here))) (.andL .id))
      (.rcd (.typ LB (.and (.sel (.var (.there (.there .here))) LB) R)
        (.and (.sel (.var (.there (.there .here))) LB) R))) :=
    .cast .var (.andL .id)
  exact .seq (.pair (.cvar (i := 0) rfl (.inl rfl) (by decide)) .id) (.downPure rfl hP)

/-- `R <: z.B` at the module's own packaging, by Park induction through the bare literal `z`. -/
def R_sub_zB_mod {o : Option (Path ([],x))} :
    SubFix .free Γm CoEnv.empty o R (.sel (.var .here) LB) := by
  refine .fix (o' := none) ?_ (.inl rfl)
  have hP : PathCoTy Γm (CoEnv.empty.cons (none, R, .sel (.var .here) LB))
      (.cast (.var .here) (.seq .unfold (.andL .id)))
      (.rcd (.typ LB (.and (.sel (.var .here) LB) R) (.and (.sel (.var .here) LB) R))) :=
    .cast .var (.seq (.unfold (T := ModBody.rename Rename.succ.lift)) (.andL .id))
  exact .seq (.pair (.cvar (i := 0) rfl (.inl rfl) (by decide)) .id) (.downPure rfl hP)

theorem tt_typed : HasTyFix Γ1 ttBody (.sel (.var (.there .here)) LB) := by
  have hTrue : DefsTyFix (Γ1.consSelf R true) (.var .here) trueDefs R :=
    .ty_defs_one (.ty_def_all (.ty_all_intro (S := .top) (.ty_all_intro (S := .top) (.ty_var rfl))))
  have hS : SubFix .free Γ2 CoEnv.empty (some (.var .here)) (Ty.mu R).weaken
      (Ty.sel (.var (.there .here)) LB).weaken :=
    .seq (.unfold (T := R)) R_sub_zB_tt
  exact .ty_new_pub hTrue hS

theorem mod_defs : DefsTyFix Γz (.var .here) boolDefs ModBody :=
  .ty_defs_cons (.ty_defs_one .ty_def_typ) (.ty_def_all (.ty_all_intro (S := .top) tt_typed)) rfl

/-- The module packaging `μ(z. ModBody) <: μ(z. PubBody)`, exporting `B : z.B ∧ R` as `B : R..R`. -/
def mod_pub : SubFix .free Γm CoEnv.empty (some (.var .here))
    (Ty.mu ModBody).weaken (Ty.mu PubBody).weaken :=
  .seq (.unfold (T := ModBody.rename Rename.succ.lift))
    (.seq (.pair (.andL (.typ (.pair R_sub_zB_mod .id) (.andR .id))) (.andR .id))
      (.fold (T := PubBody.rename Rename.succ.lift)))

theorem prog_typed : HasTyFix Ctx.empty prog FT := by
  refine .ty_let (T := .mu PubBody) (.ty_new_pub mod_defs mod_pub) ?_
  refine .ty_let (T := .all .top .top) (.ty_all_intro (S := .top) (.ty_var rfl)) ?_
  refine .ty_let (T := .sel (.var (.there .here)) LB) ?_ ?_
  · have hm : HasTyFix ((Ctx.empty.cons (.mu PubBody) false).cons (.all .top .top) false)
        (.path (.sel (.var (.there .here)) ltt)) (.all .top (.sel (.var (.there (.there .here))) LB)) :=
      .ty_new_elim (.ty_sub (.ty_rec_elim (.ty_var rfl)) .subtyp_and12)
    exact .ty_all_elim hm (.ty_sub (.ty_var rfl) .subtyp_top)
  · exact .ty_new_elim (.ty_sub (.ty_var rfl)
      (.subtyp_sel1 (.ty_sub (.ty_rec_elim (.ty_var rfl)) .subtyp_and11)))

theorem prog_safe {c' : PDot.Source.Conf} (hreds : PDot.Source.Reds ⟨[], .nil, prog⟩ c') :
    (∃ c'', PDot.Source.Step c' c'') ∨
    (∃ v, c'.tm = .val v) ∨
    (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p) :=
  pdotfix_source_safety prog_typed hreds

theorem prog_ext_safe {c' : PDot.Source.Conf} (hreds : PDot.Source.Reds ⟨[], .nil, prog⟩ c') :
    (∃ v, c'.tm = .val v) ∨ ∃ c'', PDot.Source.ExtRed c' c'' :=
  pdotfix_source_ext_safety prog_typed hreds

end ChurchBool

/-! ## 6. Example 2 (`FlatOption`): WadlerFest 2016 Version-2 flat `Option` module export

With `Co.unfoldFree` (`SubFix.unfoldFree : μ(z. T↑) <: T`) and `SubFix.ofMu`, the Version-2
`Option` module exports directly at the **flat** abstract interface
```
μ(o. { Option : ⊥..OptMu }
   ∧ { none   : o.Option ∧ { T : ⊥..⊥ } }
   ∧ { mkSome : ∀(A : {A : ⊥..⊤}) ∀(x : A.A) o.Option ∧ { T : A.A..A.A } ∧ { get : x.type } })
```
without any `μ`-wrapper around `mkSome`'s refinements! A closed client creates `some(id)`,
projects `r.T` and `r.get` directly without unfolding a wrapper, runs `pmatch`, and returns
`∀(_ : ⊤) ⊤`. -/

namespace FlatOption

abbrev LOption : Label := .typ 0
abbrev LT : Label := .typ 1
abbrev LU : Label := .typ 2
abbrev LA : Label := .typ 3
abbrev lisEmpty : Label := .trm 0
abbrev lpmatch : Label := .trm 1
abbrev lget : Label := .trm 2
abbrev lnone : Label := .trm 3
abbrev lmkSome : Label := .trm 4

abbrev x0 {s : Sig} : BVar (s,x) .var := .here
abbrev x1 {s : Sig} : BVar (s,x,x) .var := .there .here
abbrev x2 {s : Sig} : BVar (s,x,x,x) .var := .there (.there .here)
abbrev x3 {s : Sig} : BVar (s,x,x,x,x) .var := .there (.there (.there .here))
abbrev x4 {s : Sig} : BVar (s,x,x,x,x,x) .var := .there (.there (.there (.there .here)))
abbrev x5 {s : Sig} : BVar (s,x,x,x,x,x,x) .var := .there x4
abbrev x6 {s : Sig} : BVar (s,x,x,x,x,x,x,x) .var := .there x5
abbrev x7 {s : Sig} : BVar (s,x,x,x,x,x,x,x,x) .var := .there x6
abbrev x8 {s : Sig} : BVar (s,x,x,x,x,x,x,x,x,x) .var := .there x7

abbrev sel {s : Sig} (x : BVar s .var) (A : Label) : Ty s := .sel (.var x) A
abbrev tT {s : Sig} (A : Label) (S U : Ty s) : Ty s := .rcd (.typ A S U)
abbrev tF {s : Sig} (a : Label) (T : Ty s) : Ty s := .rcd (.trm a T)

abbrev F0 {s : Sig} : Ty s := .all .top .top

abbrev IFT {s : Sig} : Ty s :=
  .all (tT LA .bot .top) (.all (sel .here LA) (.all (sel (.there .here) LA)
    (sel (.there (.there .here)) LA)))

abbrev PMAt {s : Sig} (z : Path s) : Ty s :=
  .all (tT LU .bot .top) (.all (sel .here LU)
    (.all (.all (.sel z.weaken.weaken LT) (sel (.there (.there .here)) LU))
      (sel (.there (.there .here)) LU)))

abbrev OptAt {s : Sig} : Ty (s,x) :=
  .and (.and (tT LT .bot .top) (tF lisEmpty IFT)) (tF lpmatch (PMAt (.var .here)))

abbrev OptMu {s : Sig} : Ty s := .mu OptAt

abbrev NAt {s : Sig} : Ty (s,x) :=
  .and (.and (tT LT .bot .bot) (tF lisEmpty IFT)) (tF lpmatch (PMAt (.var .here)))

abbrev SAt {s : Sig} (A y : BVar (s,x) .var) : Ty (s,x) :=
  .and (.and (.and (tT LT (sel A LA) (sel A LA)) (tF lisEmpty IFT)) (tF lpmatch (PMAt (.var .here))))
    (tF lget (.sngl (.var y)))

abbrev MkPreciseT {s : Sig} : Ty s :=
  .all (tT LA .bot .top) (.all (sel .here LA) (.mu (SAt (.there (.there .here)) (.there .here))))

abbrev O2At {s : Sig} : Ty (s,x) :=
  .and (.and (tT LOption OptMu OptMu) (tF lnone (.mu NAt))) (tF lmkSome MkPreciseT)

abbrev NoneT {s : Sig} (o : BVar s .var) : Ty s := .and (sel o LOption) (tT LT .bot .bot)

/-- Flat `o.Option ∧ {T : A.A..A.A} ∧ {get : x.type}` (no `μ`-wrapper). -/
abbrev SomeT {s : Sig} (o A y : BVar s .var) : Ty s :=
  .and (.and (sel o LOption) (tT LT (sel A LA) (sel A LA))) (tF lget (.sngl (.var y)))

abbrev MkT {s : Sig} (o : BVar s .var) : Ty s :=
  .all (tT LA .bot .top) (.all (sel .here LA) (SomeT (.there (.there o)) (.there .here) .here))

/-- The flat abstract interface of the Version-2 `Option` module. -/
abbrev OPubAt {s : Sig} : Ty (s,x) :=
  .and (.and (tT LOption .bot OptMu) (tF lnone (NoneT .here))) (tF lmkSome (MkT .here))

/-! ### Coercion-free `PDot.Source` module literal and client -/

def boolVal {s : Sig} (tt : Bool) : PDot.Source.Val s :=
  .lam (tT LA .bot .top).eraseToPDot
    (.val (.lam (sel .here LA).eraseToPDot
      (.val (.lam (sel (.there .here) LA).eraseToPDot
        (.path (.var (if tt then .there .here else .here)))))))

theorem boolVal_typed {Γ : Ctx s} (tt : Bool) : HasTyFix Γ (.val (boolVal tt)) IFT := by
  refine .ty_all_intro (.ty_all_intro (.ty_all_intro ?_))
  cases tt <;> exact .ty_var rfl

def pmNoneVal {s : Sig} (z : Path s) : PDot.Source.Val s :=
  .lam (tT LU .bot .top).eraseToPDot
    (.val (.lam (sel .here LU).eraseToPDot
      (.val (.lam (Ty.all (.sel z.weaken.weaken LT) (sel (.there (.there .here)) LU)).eraseToPDot
        (.path (.var (.there .here)))))))

def nDefsAt {s : Sig} (z : Path s) : PDot.Source.Defs s :=
  .cons (.cons (.cons .nil (.typ LT (Ty.bot (s := s)).eraseToPDot))
    (.trm lisEmpty (.defv (boolVal true)))) (.trm lpmatch (.defv (pmNoneVal z)))

theorem nDefsAt_typed {Γ : Ctx s} (z : Path s) :
    DefsTyFix Γ z (nDefsAt z) (.and (.and (tT LT .bot .bot) (tF lisEmpty IFT)) (tF lpmatch (PMAt z))) := by
  refine .ty_defs_cons (.ty_defs_cons (.ty_defs_one .ty_def_typ) (.ty_def_all (boolVal_typed true)) rfl) ?_ rfl
  exact .ty_def_all (.ty_all_intro (.ty_all_intro (.ty_all_intro (.ty_var rfl))))

def pmSomeVal {s : Sig} : PDot.Source.Val (s,x,x) :=
  .lam (tT LU .bot .top).eraseToPDot
    (.val (.lam (sel .here LU).eraseToPDot
      (.val (.lam (Ty.all (.sel (Path.var .here).weaken.weaken LT) (sel x2 LU)).eraseToPDot
        (.app (.var .here) (.sel (.var x3) lget))))))

def sDefs {s : Sig} : PDot.Source.Defs (s,x,x,x) :=
  .cons (.cons (.cons (.cons .nil (.typ LT (sel x2 LA).eraseToPDot))
    (.trm lisEmpty (.defv (boolVal false))))
    (.trm lpmatch (.defv pmSomeVal)))
    (.trm lget (.defp (.var x1)))

theorem sDefs_typed {Γ : Ctx (s,x)} :
    DefsTyFix ((Γ.cons (sel .here LA) false).consSelf (SAt x2 x1) true) (.var .here) (sDefs (s := s)) (SAt x2 x1) := by
  refine .ty_defs_cons (.ty_defs_cons (.ty_defs_cons (.ty_defs_one .ty_def_typ)
    (.ty_def_all (boolVal_typed false)) rfl) ?_ rfl) (.ty_def_path (.ty_var rfl)) rfl
  refine .ty_def_all (.ty_all_intro (.ty_all_intro (.ty_all_intro ?_)))
  refine .ty_all_elim (S := .sel (.var x3) LT) (T := sel (.there x2) LU) (.ty_var (x := x0) rfl) ?_
  exact .ty_sub
    (.ty_sngl (.ty_new_elim (.ty_sub (.ty_var (x := x3) rfl) .subtyp_and12)) (.ty_var (x := x4) rfl))
    (.subtyp_sel2 (.ty_sub (.ty_var (x := x3) rfl) (.subtyp_trans .subtyp_and11 (.subtyp_trans .subtyp_and11 .subtyp_and11))))

def mkSomeVal {s : Sig} : PDot.Source.Val (s,x) :=
  .lam (tT LA .bot .top).eraseToPDot
    (.val (.lam (sel .here LA).eraseToPDot
      (.val (.new (SAt x2 x1).eraseToPDot sDefs))))

def oDefs : PDot.Source.Defs ([],x) :=
  .cons (.cons (.cons .nil (.typ LOption (OptMu (s := ([],x))).eraseToPDot))
    (.trm lnone (.defv (.new NAt.eraseToPDot (nDefsAt (.var .here))))))
    (.trm lmkSome (.defv mkSomeVal))

def oVal : PDot.Source.Val [] := .new O2At.eraseToPDot oDefs

theorem oDefs_typed : DefsTyFix (Ctx.empty.consSelf O2At true) (.var .here) oDefs O2At := by
  refine .ty_defs_cons (.ty_defs_cons (.ty_defs_one .ty_def_typ)
    (.ty_def_new rfl ?_) rfl) ?_ rfl
  · have hsub : (nDefsAt (s := (([],x),x)) (.var .here)).substPath (.sel (.var .here) lnone) =
        nDefsAt (.sel (.var .here) lnone) := rfl
    rw [hsub]
    exact nDefsAt_typed _
  · exact .ty_def_all (.ty_all_intro (.ty_all_intro (.ty_new_intro sDefs_typed)))

/-! ### Flat packaging derivation via `SubFix.ofMu` + `SubFix.unfoldFree` -/

abbrev Γe : Ctx ([],x) := Ctx.empty.cons (.mu O2At) true
abbrev Γes : Ctx ([],x,x,x) := (Γe.cons (tT LA .bot .top) false).cons (sel .here LA) false

def Po {s : Sig} (o : BVar s .var) : PathCo s 0 :=
  .cast (.var o) (.seq .unfold (.andL (.andL .id)))

theorem Po_typed {Γ : Ctx s} {o : BVar s .var} (h : Γ.lookup o = Ty.mu (O2At (s := s))) :
    PathCoTy Γ CoEnv.empty (Po o) (tT LOption OptMu OptMu) := by
  refine .cast (S := Γ.lookup o) .var ?_
  rw [h]; exact .seq .unfold (.andL (.andL .id))

def amapSF {Γ : Ctx s} {Φ : CoEnv s n} {o} {S S' T T' : Ty s}
    (h1 : SubFix .free Γ Φ o S S') (h2 : SubFix .free Γ Φ o T T') :
    SubFix .free Γ Φ o (.and S T) (.and S' T') :=
  .pair (.andL h1) (.andR h2)

def ofMuEmpty {Γ : Ctx s} {o : Option (Path s)} {S T : Ty (s,x)}
    (h : SubFix .free (Γ.cons .top false) CoEnv.empty none S T)
    (hok : h.elabCo.okRoots blockHere = true) :
    SubFix .free Γ CoEnv.empty o (.mu S) (.mu T) := by
  let c := h.elabCo
  have hc : CoTy (Γ.cons .top false) CoEnv.empty none c S T := h.elabCo_typed.1
  rw [← CoEnv.empty_weaken_eq'] at hc
  exact .mu c hok rfl hc

/-- `none`'s flat packaging at subject `o.none`. -/
def subNone : SubFix .free Γe CoEnv.empty (some (.sel (.var .here) lnone)) (.mu NAt) (NoneT .here) :=
  .pair
    (.seq
      (ofMuEmpty (amapSF (amapSF (.typ .id .top) .id) .id) rfl)
      (.downFree (Po_typed (o := .here) rfl)))
    (.seq .unfold (.andL (.andL .id)))

/-- `mkSome`'s flat packaging at subject `none`: `Co.mu` + `Co.unfoldFree` discharge BOTH
flat refinements `{T : A.A..A.A}` and `{get : x.type}` directly! -/
def subSomeFlat : SubFix .free Γes CoEnv.empty none (.mu (SAt x2 x1)) (SomeT x2 x1 x0) :=
  .pair
    (.pair
      (.seq
        (ofMuEmpty (.andL (amapSF (amapSF (.typ .bot .top) .id) .id)) rfl)
        (.downFree (Po_typed (o := x2) rfl)))
      (.seq (ofMuEmpty (.andL (.andL (.andL .id))) rfl)
        (.unfoldFree (T := tT LT (sel x1 LA) (sel x1 LA)))))
    (.seq (ofMuEmpty (.andR .id) rfl)
      (.unfoldFree (T := tF lget (.sngl (.var x0)))))

/-- **Flat Version-2 `Option` module export** (`μ(o. O2At) <: μ(o. OPubAt)`). -/
def mod_pub_flat : SubFix .free Γe CoEnv.empty (some (.var .here))
    (Ty.mu O2At).weaken (Ty.mu OPubAt).weaken :=
  .seq .unfold
    (.seq
      (amapSF
        (amapSF (.typ .bot .id) (.fld subNone))
        (.fld (.all .id (by rw [CoEnv.empty_weaken_eq']; exact .all .id (by rw [CoEnv.empty_weaken_eq']; exact subSomeFlat)))))
      (.fold (T := OPubAt.rename Rename.succ.lift)))

/-- The Version-2 `Option` module literal types directly at the flat abstract interface! -/
theorem moduleFlat_typed : HasTyFix Ctx.empty (.val oVal) (.mu OPubAt) :=
  .ty_new_pub oDefs_typed mod_pub_flat

/-- `λ(u : ⊤). u`. -/
def idTop {s : Sig} : PDot.Source.Val s := .lam .top (.path (.var .here))

/-- `ν{L = ∀⊤.⊤}`. -/
def tyObj {s : Sig} (L : Label) : PDot.Source.Val s :=
  .new (tT L F0 F0).eraseToPDot (.cons .nil (.typ L (F0 (s := (s,x))).eraseToPDot))

/-- Closed, coercion-free client of the **flat** `Option` module:
allocates the module at `μ(o. OPubAt)`, constructs `r = o.mkSome ta id` with flat type
`o.Option ∧ {T : ta.A..ta.A} ∧ {get : id.type}`, projects `r.T` directly (no μ-unfold!),
invokes `r.pmatch tu id (λ(w : r.T) w)`, and returns a value of type `∀⊤.⊤`. -/
def prog : PDot.Source.Tm [] :=
  .lett (.val oVal)
  (.lett (.val (tyObj LA))
  (.lett (.app (.sel (.var x1) lmkSome) (.var x0))
  (.lett (.val idTop)
  (.lett (.app (.var x1) (.var x0))
  (.lett (.val (tyObj LU))
  (.lett (.app (.sel (.var x1) lpmatch) (.var x0))
  (.lett (.val idTop)
  (.lett (.app (.var x1) (.var x0))
  (.lett (.val (.lam (sel x4 LT).eraseToPDot (.path (.var .here))))
  (.lett (.app (.var x1) (.var x0))
    (.path (.var x0))))))))))))

private theorem recElim' {Γ : Ctx s} {p : Path s} {T : Ty (s,x)} {U : Ty s}
    (h : HasTyFix Γ (.path p) (.mu T)) (heq : T.substPath p = U) : HasTyFix Γ (.path p) U := by
  subst heq; exact .ty_rec_elim h

private theorem app' {Γ : Ctx s} {p q : Path s} {S : Ty s} {T : Ty (s,x)} {U : Ty s}
    (h1 : HasTyFix Γ (.path p) (.all S T)) (h2 : HasTyFix Γ (.path q) S)
    (heq : T.substPath q = U) : HasTyFix Γ (.app p q) U := by
  subst heq; exact .ty_all_elim h1 h2

theorem prog_typed : HasTyFix Ctx.empty prog F0 := by
  have hId : ∀ {s} {Γ : Ctx s}, HasTyFix Γ (.val idTop) F0 :=
    fun {_ _} => .ty_all_intro (S := .top) (.ty_var rfl)
  have hTyObj : ∀ {s} {Γ : Ctx s} (L : Label), HasTyFix Γ (.val (tyObj L)) (.mu (tT L F0 F0)) :=
    fun {_ _} _ => .ty_new_intro (.ty_defs_one .ty_def_typ)
  refine .ty_let moduleFlat_typed ?_
  refine .ty_let (hTyObj LA) ?_
  -- `m1 = o.mkSome ta : ∀(x : ta.A) o.Option ∧ {T : ta.A..ta.A} ∧ {get : x.type}`
  refine .ty_let (T := .all (sel x0 LA) (SomeT (.there x1) (.there x0) .here)) ?_ ?_
  · refine app' (S := tT LA .bot .top)
        (T := .all (sel .here LA) (SomeT (.there (.there x1)) (.there .here) .here)) ?_ ?_ rfl
    · exact .ty_new_elim (.ty_sub
        (recElim' (U := .and (.and (tT LOption .bot OptMu) (tF lnone (NoneT x1))) (tF lmkSome (MkT x1)))
          (.ty_var (x := x1) (T := .mu OPubAt) rfl) rfl)
        .subtyp_and12)
    · exact .ty_sub (recElim' (U := tT LA F0 F0) (.ty_var (x := x0) (T := .mu (tT LA F0 F0)) rfl) rfl)
        (.subtyp_typ .subtyp_bot .subtyp_top)
  -- `v = idTop : ta.A`
  refine .ty_let (T := sel x1 LA) ?_ ?_
  · exact .ty_sub hId (.subtyp_sel2 (recElim' (U := tT LA F0 F0) (.ty_var (x := x1) (T := .mu (tT LA F0 F0)) rfl) rfl))
  -- `r = m1 v : o.Option ∧ {T : ta.A..ta.A} ∧ {get : v.type}` (FLAT!)
  refine .ty_let (T := SomeT x3 x2 x0) (app' (.ty_var (x := x1) rfl) (.ty_var (x := x0) rfl) rfl) ?_
  -- `tu = ν{U = F0}`
  refine .ty_let (hTyObj LU) ?_
  -- `pm1 = r.pmatch tu`
  refine .ty_let (T := .all (sel x0 LU) (.all (.all (sel x2 LT) (sel x2 LU)) (sel x2 LU))) ?_ ?_
  · refine app' (S := tT LU .bot .top)
        (T := .all (sel .here LU) (.all (.all (sel x3 LT) (sel x2 LU)) (sel x2 LU))) ?_ ?_ rfl
    · refine .ty_new_elim (.ty_sub
        (recElim' (T := OptAt) (U := .and (.and (tT LT .bot .top) (tF lisEmpty IFT)) (tF lpmatch (PMAt (.var x1)))) ?_ rfl)
        .subtyp_and12)
      refine .ty_sub (.ty_sub (.ty_var (x := x1) (T := SomeT x5 x4 x2) rfl) (.subtyp_trans .subtyp_and11 .subtyp_and11))
        (.subtyp_sel1 (S := .bot) ?_)
      exact .ty_sub
        (recElim' (U := .and (.and (tT LOption .bot OptMu) (tF lnone (NoneT x5))) (tF lmkSome (MkT x5)))
          (.ty_var (x := x5) (T := .mu OPubAt) rfl) rfl)
        (.subtyp_trans .subtyp_and11 .subtyp_and11)
    · exact .ty_sub (recElim' (U := tT LU F0 F0) (.ty_var (x := x0) (T := .mu (tT LU F0 F0)) rfl) rfl)
        (.subtyp_typ .subtyp_bot .subtyp_top)
  -- `d = idTop : tu.U`
  refine .ty_let (T := sel x1 LU) ?_ ?_
  · exact .ty_sub hId (.subtyp_sel2 (recElim' (U := tT LU F0 F0) (.ty_var (x := x1) (T := .mu (tT LU F0 F0)) rfl) rfl))
  -- `pm2 = pm1 d : (r.T → tu.U) → tu.U`
  refine .ty_let (T := .all (.all (sel x3 LT) (sel x3 LU)) (sel x3 LU))
    (app' (.ty_var (x := x1) rfl) (.ty_var (x := x0) rfl) rfl) ?_
  -- `fn = λ(w : r.T) w : r.T → tu.U` — uses `r.T` DIRECTLY from the flat intersection!
  refine .ty_let (T := .all (sel x4 LT) (sel x4 LU)) ?_ ?_
  · refine .ty_all_intro ?_
    refine .ty_sub (T := F0) ?_ (.subtyp_sel2 (recElim' (U := tT LU F0 F0) (.ty_var (x := x4) (T := .mu (tT LU F0 F0)) rfl) rfl))
    refine .ty_sub (T := sel x8 LA) ?_ (.subtyp_sel1 (recElim' (U := tT LA F0 F0) (.ty_var (x := x8) (T := .mu (tT LA F0 F0)) rfl) rfl))
    exact .ty_sub (.ty_var (x := x0) rfl)
      (.subtyp_sel1 (.ty_sub (.ty_var (x := x5) (T := SomeT (.there x8) x8 x6) rfl)
        (.subtyp_trans .subtyp_and11 .subtyp_and12)))
  -- `res = pm2 fn : tu.U`
  refine .ty_let (T := sel x4 LU) (app' (.ty_var (x := x1) rfl) (.ty_var (x := x0) rfl) rfl) ?_
  -- `res : F0`
  exact .ty_sub (.ty_var (x := x0) rfl)
    (.subtyp_sel1 (recElim' (U := tT LU F0 F0) (.ty_var (x := x5) (T := .mu (tT LU F0 F0)) rfl) rfl))

theorem prog_safe {c' : PDot.Source.Conf} (hreds : PDot.Source.Reds ⟨[], .nil, prog⟩ c') :
    (∃ c'', PDot.Source.Step c' c'') ∨
    (∃ v, c'.tm = .val v) ∨
    (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p) :=
  pdotfix_source_safety prog_typed hreds

theorem prog_ext_safe {c' : PDot.Source.Conf} (hreds : PDot.Source.Reds ⟨[], .nil, prog⟩ c') :
    (∃ v, c'.tm = .val v) ∨ ∃ c'', PDot.Source.ExtRed c' c'' :=
  pdotfix_source_ext_safety prog_typed hreds

end FlatOption

/-! ## 7. Example 3 (`UnionDist`): native union + `distL` distributivity + `or_case` in `SourceFix` -/

namespace UnionDist

abbrev ltag : Label := .trm 0
abbrev lval : Label := .trm 1
abbrev lalt : Label := .trm 2

abbrev FT {s : Sig} : Ty s := .all .top .top
abbrev TagT {s : Sig} : Ty s := .rcd (.trm ltag FT)
abbrev LeftT {s : Sig} : Ty s := .rcd (.trm lval FT)
abbrev RightT {s : Sig} : Ty s := .rcd (.trm lalt FT)
abbrev BothT {s : Sig} : Ty s := .and LeftT TagT

def idLam {s : Sig} : PDot.Source.Val s := .lam .top (.path (.var .here))
def objDefs {s : Sig} : PDot.Source.Defs (s,x) :=
  .cons (.cons .nil (.trm lval (.defv idLam))) (.trm ltag (.defv idLam))

/-- Closed coercion-free program: allocates `{ val = id, tag = id }`, injects into
`(LeftT ∨ RightT) ∧ TagT`, distributes via `SubS.subtyp_distL` to `(LeftT ∧ TagT) ∨ (RightT ∧ TagT)`,
eliminates via `SubS.subtyp_or_case` to `TagT`, and applies `x.tag x`. -/
def prog : PDot.Source.Tm [] :=
  .lett (.val (.new BothT.eraseToPDot objDefs))
    (.app (.sel (.var .here) ltag) (.var .here))

theorem prog_typed : HasTyFix Ctx.empty prog .top := by
  have hObj : HasTyFix Ctx.empty (.val (.new BothT.eraseToPDot objDefs)) (.mu BothT) :=
    .ty_new_intro (.ty_defs_cons (.ty_defs_one (.ty_def_all (.ty_all_intro (S := .top) (.ty_var rfl))))
      (.ty_def_all (.ty_all_intro (S := .top) (.ty_var rfl))) rfl)
  -- Type the object at `(LeftT ∨ RightT) ∧ TagT` via `subtyp_unfoldFree`, `subtyp_or_inl`
  have hUnion : HasTyFix Ctx.empty (.val (.new BothT.eraseToPDot objDefs))
      (.and (.or LeftT RightT) TagT) :=
    .ty_sub hObj (.subtyp_trans (.subtyp_unfoldFree (T := BothT))
      (.subtyp_and2 (.subtyp_trans .subtyp_and11 .subtyp_or_inl) .subtyp_and12))
  -- Distribute `(LeftT ∨ RightT) ∧ TagT <: (LeftT ∧ TagT) ∨ (RightT ∧ TagT) <: TagT`!
  have hDist : HasTyFix Ctx.empty (.val (.new BothT.eraseToPDot objDefs)) TagT :=
    .ty_sub hUnion (.subtyp_trans .subtyp_distL (.subtyp_or_case .subtyp_and12 .subtyp_and12))
  refine .ty_let hDist ?_
  exact .ty_all_elim (.ty_new_elim (.ty_var (x := .here) (T := TagT) rfl))
    (.ty_sub (.ty_var (x := .here) rfl) .subtyp_top)

theorem prog_safe {c' : PDot.Source.Conf} (hreds : PDot.Source.Reds ⟨[], .nil, prog⟩ c') :
    (∃ c'', PDot.Source.Step c' c'') ∨
    (∃ v, c'.tm = .val v) ∨
    (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p) :=
  pdotfix_source_safety prog_typed hreds

theorem prog_ext_safe {c' : PDot.Source.Conf} (hreds : PDot.Source.Reds ⟨[], .nil, prog⟩ c') :
    (∃ v, c'.tm = .val v) ∨ ∃ c'', PDot.Source.ExtRed c' c'' :=
  pdotfix_source_ext_safety prog_typed hreds

end UnionDist

end CoPDotFix.SourceFix

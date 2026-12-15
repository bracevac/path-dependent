import Coercions.Direct.Archive.CoDotFix.Bridge

/-!
# Later-free cyclic source typing (`HasTyFix`) and `DotMNF` machine safety

`HasTyFix` types plain, **coercion-free** `DotMNF.Tm` terms using `SubFix` (Park induction)
and self-bound object packaging (`HasTyFix.objPub`). Elaboration into `CoDotFix.Typed` +
erasure through `Bridge.lean` yields direct safety (`dot_safety_fix`) on the standard
coercion-free `DotMNF` machine — with zero `▷`, zero seal trees, and strictly
`[propext, Quot.sound]`.
-/

namespace CoDotFix

open FCdot (Kind Sig BVar Rename Label)
open DotMNF (Ty Path)

mutual

/-- Later-free cyclic source typing on plain unannotated `DotMNF.Tm`. -/
inductive HasTyFix : {s : Sig} → Ctx s → DotMNF.Tm s → Ty s → Prop where
  | var : HasTyFix Γ (.path (.var x)) (Γ.lookup x)
  | lam : HasTyFix (Γ.cons S false) t T → HasTyFix Γ (.val (.lam S t)) (.all S T)
  | obj : DefsTyFix (Γ.cons (.mu T) true) d T → DotMNF.Defs.Distinct d →
      HasTyFix Γ (.val (.obj d)) (.mu T)
  /-- Self-bound object packaging: bare self `.here` may be used by `SubFix.fix`
      to export cyclic type members (e.g. `type B = z.B ∧ R` packaged as `B : R..R`). -/
  | objPub : DefsTyFix (Γ.cons (.mu T) true) d T → DotMNF.Defs.Distinct d →
      SubFix .free (Γ.cons (.mu T) true) CoEnv.empty (some .here) (Ty.mu T).weaken U.weaken →
      HasTyFix Γ (.val (.obj d)) U
  | app : HasTyFix Γ (.path (.var x)) (.all S T) → HasTyFix Γ (.path (.var y)) S →
      HasTyFix Γ (.app x y) (T.substVar y)
  | proj : HasTyFix Γ (.path (.var x)) (.fld a T) → HasTyFix Γ (.proj x a) T
  | «let» : HasTyFix Γ t T → HasTyFix (Γ.cons T false) u U.weaken →
      HasTyFix Γ (.let t u) U
  | recI : HasTyFix Γ (.path (.var x)) (T.substVar x) →
      HasTyFix Γ (.path (.var x)) (.mu T)
  | recE : HasTyFix Γ (.path (.var x)) (.mu T) →
      HasTyFix Γ (.path (.var x)) (T.substVar x)
  | andI : HasTyFix Γ (.path (.var x)) S → HasTyFix Γ (.path (.var x)) T →
      HasTyFix Γ (.path (.var x)) (.and S T)
  | sub : HasTyFix Γ t S → SubFix .free Γ CoEnv.empty none S T →
      HasTyFix Γ t T

inductive DefsTyFix : {s : Sig} → Ctx s → DotMNF.Defs s → Ty s → Prop where
  | typ : DefsTyFix Γ (.typ A T) (.typ A T T)
  | trm : HasTyFix Γ t T → DefsTyFix Γ (.trm a t) (.fld a T)
  | and : DefsTyFix Γ d1 T1 → DefsTyFix Γ d2 T2 →
      DefsTyFix Γ (.and d1 d2) (.and T1 T2)

end

/-! ## Elaboration into `CoDotFix.Typed` -/

mutual

theorem elab_var_fix {Γ : Ctx s} {t : DotMNF.Tm s} {T : Ty s} :
    HasTyFix Γ t T → ∀ x, t = .path (.var x) →
      ∃ c, CoTy Γ CoEnv.empty (some x) c (Γ.lookup x) T
  | .var, _, e => by cases e; exact ⟨_, .id⟩
  | .lam _, _, e => by cases e
  | .obj _ _, _, e => by cases e
  | .objPub _ _ _, _, e => by cases e
  | .app _ _, _, e => by cases e
  | .proj _, _, e => by cases e
  | .let _ _, _, e => by cases e
  | .recI h, _, e => by
      cases e
      obtain ⟨_, k⟩ := elab_var_fix h _ rfl
      exact ⟨_, .seq k .fold⟩
  | .recE h, _, e => by
      cases e
      obtain ⟨_, k⟩ := elab_var_fix h _ rfl
      exact ⟨_, .seq k .unfold⟩
  | .andI h1 h2, _, e => by
      cases e
      obtain ⟨_, k1⟩ := elab_var_fix h1 _ rfl
      obtain ⟨_, k2⟩ := elab_var_fix h2 _ rfl
      exact ⟨_, .pair k1 k2⟩
  | .sub h hs, x, e => by
      obtain ⟨_, k1⟩ := elab_var_fix h x e
      obtain ⟨_, k2, _⟩ := hs.elab
      exact ⟨_, .seq k1 (k2.anySubject _)⟩

theorem elab_tm_fix {Γ : Ctx s} {t : DotMNF.Tm s} {T : Ty s} :
    HasTyFix Γ t T → ∃ t', Typed Γ (.tm t' T) ∧ t'.erase = t
  | .var => ⟨_, .ref .id, rfl⟩
  | .recI h => by
      obtain ⟨_, k⟩ := elab_var_fix h _ rfl
      exact ⟨_, .ref (.seq k .fold), rfl⟩
  | .recE h => by
      obtain ⟨_, k⟩ := elab_var_fix h _ rfl
      exact ⟨_, .ref (.seq k .unfold), rfl⟩
  | .andI h1 h2 => by
      obtain ⟨_, k1⟩ := elab_var_fix h1 _ rfl
      obtain ⟨_, k2⟩ := elab_var_fix h2 _ rfl
      exact ⟨_, .ref (.pair k1 k2), rfl⟩
  | .lam h => by
      obtain ⟨t', ht, he⟩ := elab_tm_fix h
      exact ⟨.val (.lam _ t') .id, .val (.lam ht) .id, by simp [Tm.erase, Value.erase, he]⟩
  | .obj h hd => by
      obtain ⟨d', ht, he⟩ := elab_defs_fix h hd
      exact ⟨.val (.obj d') .id, .val (.obj ht) .id, by simp [Tm.erase, Value.erase, he]⟩
  | .objPub h hd hs => by
      obtain ⟨d', ht, he⟩ := elab_defs_fix h hd
      obtain ⟨c, hc, _⟩ := hs.elab
      exact ⟨.val (.obj d') c, .val (.obj ht) hc, by simp [Tm.erase, Value.erase, he]⟩
  | .app hx hy => by
      obtain ⟨_, k1⟩ := elab_var_fix hx _ rfl
      obtain ⟨_, k2⟩ := elab_var_fix hy _ rfl
      exact ⟨_, .app k1 k2, rfl⟩
  | .proj hx => by
      obtain ⟨_, k⟩ := elab_var_fix hx _ rfl
      exact ⟨_, .proj k, rfl⟩
  | .let h1 h2 => by
      obtain ⟨t', ht, he⟩ := elab_tm_fix h1
      obtain ⟨u', hu, hue⟩ := elab_tm_fix h2
      exact ⟨.let t' u', .let ht hu, by simp [Tm.erase, he, hue]⟩
  | .sub h hs => by
      obtain ⟨t', ht, he⟩ := elab_tm_fix h
      obtain ⟨c, kc, _⟩ := hs.elab
      exact ⟨.cast t' c, .cast ht kc, by simp [Tm.erase, he]⟩

theorem elab_defs_fix {Γ : Ctx s} {d : DotMNF.Defs s} {T : Ty s} :
    DefsTyFix Γ d T → DotMNF.Defs.Distinct d →
      ∃ d', Typed Γ (.defs d' T) ∧ d'.erase = d
  | .typ, _ => ⟨.typ _ _, .dtyp, rfl⟩
  | .trm h, _ => by
      obtain ⟨t', ht, he⟩ := elab_tm_fix h
      exact ⟨.trm _ t', .dtrm ht, by simp [Defs.erase, he]⟩
  | .and h1 h2, hd => by
      cases hd with
      | and hd1 hd2 hdis =>
          obtain ⟨d1', ht1, he1⟩ := elab_defs_fix h1 hd1
          obtain ⟨d2', ht2, he2⟩ := elab_defs_fix h2 hd2
          refine ⟨.and d1' d2', .dand ht1 ht2 ?_, by simp [Defs.erase, he1, he2]⟩
          intro ℓ h1 h2
          rw [← Defs.erase_labels, he1] at h1
          rw [← Defs.erase_labels, he2] at h2
          exact hdis ℓ h1 h2

end

/-! ## Direct `DotMNF` machine safety for cyclic source programs -/

/-- **Unannotated cyclic DOT-MNF programs (`HasTyFix`) never get stuck on `DotMNF.Step`!** -/
theorem dot_safety_fix {t : DotMNF.Tm []} {T : Ty []} (h : HasTyFix Ctx.nil t T)
    {s : Sig} {st : DotMNF.State s}
    (run : DotMNF.Steps (⟨.nil, .nil, t⟩ : DotMNF.State []) st) :
    st.Final ∨ ∃ (s' : Sig) (st' : DotMNF.State s'), DotMNF.Step st st' := by
  obtain ⟨t', ht', he⟩ := elab_tm_fix h
  have h0 : ∃ cst : State [], cst.Ok T ∧ cst.erase = ⟨.nil, .nil, t⟩ := by
    refine ⟨⟨.nil, [], .tm t'⟩, State.Ok.init ht', ?_⟩
    show (⟨.nil, .nil, t'.erase⟩ : DotMNF.State []) = _
    rw [he]
  obtain ⟨cst, hok, hce⟩ := source_reach_aux run h0
  subst hce
  exact erase_not_stuck hok

/-! ## Unannotated closed Church Boolean source program (`DotMNF.Tm []`) -/

namespace ChurchBoolSource

abbrev LB : Label := .typ 0
abbrev lpick : Label := .trm 0
abbrev ltt : Label := .trm 1

abbrev R {s : Sig} : Ty s := .fld lpick (.all .top (.all .top .top))
abbrev zB {s : Sig} : Ty (s,x) := .sel (.var .here) LB
abbrev ModBody {s : Sig} : Ty (s,x) :=
  .and (.typ LB (.and zB R) (.and zB R)) (.fld ltt (.all .top (.sel (.var (.there .here)) LB)))
abbrev PubBody {s : Sig} : Ty (s,x) :=
  .and (.typ LB R R) (.fld ltt (.all .top (.sel (.var (.there .here)) LB)))

/-- Completely **coercion-free** `DotMNF.Tm []` implementing Church Booleans (`type B = z.B ∧ R`)! -/
def pickTrue {s : Sig} : DotMNF.Value s :=
  .lam .top (.val (.lam .top (.path (.var (.there .here)))))

def trueRec {s : Sig} : DotMNF.Value s :=
  .obj (.trm lpick (.val pickTrue))

def boolObj : DotMNF.Defs ([],x) :=
  .and (.typ LB (.and zB R))
    (.trm ltt (.val (.lam .top (.let (.val trueRec) (.path (.var .here))))))

def prog : DotMNF.Tm [] :=
  .let (.val (.obj boolObj))
    (.let (.val (.lam .top (.path (.var .here))))
      (.let (.proj (.there .here) ltt)
        (.let (.app .here (.there .here))
          (.proj .here lpick))))

theorem prog_typed : HasTyFix Ctx.nil prog (.all .top (.all .top .top)) := by
  have hDefs : DefsTyFix (Ctx.nil.cons (.mu ModBody) true) boolObj ModBody := by
    refine .and .typ (.trm (.lam (.let (T := R) ?_ ?_)))
    · refine .objPub (T := R) (.trm (.lam (.lam .var))) (by constructor) .unfold
    · refine .sub .var ?_
      refine .fix (o' := none) ?_ (.inl rfl)
      refine .seq (.pair (.cvar (i := (0 : Fin 1)) (by decide) rfl (.inl rfl)) .id) ?_
      exact .downPure rfl (.seq .unfold (.andL .id))
  have hDist : DotMNF.Defs.Distinct boolObj :=
    .and .typ .trm (by intro ℓ h1 h2; simp [DotMNF.Defs.labels] at h1 h2; subst h1; cases h2)
  have hPub : SubFix .free (Ctx.nil.cons (.mu ModBody) true) CoEnv.empty (some .here)
      (Ty.mu ModBody).weaken (Ty.mu PubBody).weaken := by
    refine .seq .unfold (.seq (.pair ?_ (.andR .id)) (.fold (T := PubBody)))
    refine .andL (.typ (.pair ?_ .id) (.andR .id))
    refine .fix (o' := none) ?_ (.inl rfl)
    refine .seq (.pair (.cvar (i := (0 : Fin 1)) (by decide) rfl (.inl rfl)) .id) ?_
    exact .downPure rfl (.seq .unfold (.andL .id))
  refine .let (T := .mu PubBody) (.objPub hDefs hDist hPub) ?_
  refine .let (.lam .var) ?_
  refine .let (.proj (.sub (.recE .var) (.andR .id))) ?_
  refine .let (.app .var (.sub .var .top)) ?_
  refine .proj (.sub .var (.upFree (.seq .unfold (.andL .id))))

/-- **Safety of the unannotated closed Church Boolean program directly on `DotMNF.Step`!** -/
theorem prog_safe {s : Sig} {st : DotMNF.State s}
    (run : DotMNF.Steps (⟨.nil, .nil, prog⟩ : DotMNF.State []) st) :
    st.Final ∨ ∃ (s' : Sig) (st' : DotMNF.State s'), DotMNF.Step st st' :=
  dot_safety_fix prog_typed run

end ChurchBoolSource

end CoDotFix

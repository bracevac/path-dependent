import Coercions.Direct.CoPDotSimp.Term
import Coercions.FC.PDot.Source.Typing

/-!
# CoPDotSimp Elaboration: full `PDot.Source` (all 33 rules) + later-free cyclic `SubFix`

1. Full `PDot.Source` elaboration (`elab_sub`, `elab_path`, `elab_lam`, `elab_tm`, `elab_def`, `elab_defs`):
   - Eliminates `consSelf` via a 1-line context relation `CtxRel G Γ` (self-bound vars elaborate to
     `(.var x).snoc .unfold`).
   - Eliminates `Repl.elab` completely (`subtyp_sngl_pq` / `subtyp_sngl_qp` elaborate in 1 line via `.conv k`).
   - Delivers `pdot_source_safety` and `pdot_source_ext_safety` directly on unmodified `PDot.Source`.
2. Later-free cyclic source subtyping (`SubFix` with 3-mode guard `free`/`spine`/`pair`, unions,
   `distL`, `mu`, `unfoldFree`, `dn`, `conv`, `fix`) elaborates 1-to-1 into `CoPDotSimp.CoTy false`.
-/

namespace CoPDotSimp

open Paths.FCdot (Kind Sig BVar Rename Label Path PathSubst)
open CoPDotFix (Ty Dec Repl ReplDec)

/-! ## 1. Context relation `CtxRel` (no `consSelf` needed!) -/

/-- Every source variable `x` in `G` has a static grounded coercion in `Γ` to `Ty.ofPDot (G.lookup x)`. -/
def CtxRel (G : PDot.Source.Ctx s) (Γ : Ctx s) : Prop :=
  ∀ x, ∃ c : Co s 0, CoTy false Γ CoEnv.empty (some (.var x)) c (.path (.var x)) (Ty.ofPDot (G.lookup x))

theorem CtxRel.nil : CtxRel .nil Ctx.nil := fun x => nomatch x

theorem CtxRel.cons {G : PDot.Source.Ctx s} {Γ : Ctx s} (h : CtxRel G Γ) (S : PDot.Source.Ty s) :
    CtxRel (G.cons S) (Γ.cons (Ty.ofPDot S) false) := by
  intro x; cases x with
  | here =>
      refine ⟨.var .here, ?_⟩
      change CoTy false (Γ.cons (Ty.ofPDot S) false) CoEnv.empty (some (.var .here)) (.var .here)
        (.path (.var .here)) (Ty.ofPDot S.weaken)
      rw [Ty.ofPDot_weaken]; exact .var
  | there y =>
      obtain ⟨c, hc⟩ := h y
      have hw := hc.weaken (Ty.ofPDot S) false
      rw [CoEnv.empty_weaken_eq] at hw
      refine ⟨c.weaken, ?_⟩
      change CoTy false (Γ.cons (Ty.ofPDot S) false) CoEnv.empty (some (.var (.there y))) c.weaken
        (.path (.var (.there y))) (Ty.ofPDot (G.lookup y).weaken)
      rw [Ty.ofPDot_weaken]; exact hw

private theorem Ty.rename_succ_lift_substPath_here (T : Ty (s,x)) :
    (T.rename Rename.succ.lift).substPath (.var .here) = T := by
  rw [Ty.substPath, ← Ty.subst_ofRename, Ty.subst_subst]
  have hcomp : (PathSubst.ofRename (Rename.succ (s := s)).lift).comp (PathSubst.one (.var .here)) =
      PathSubst.ofRename Rename.id := by
    apply PathSubst.funext'; intro y; cases y <;> rfl
  rw [hcomp, Ty.subst_ofRename, Ty.rename_id]

theorem CtxRel.consSelf {G : PDot.Source.Ctx s} {Γ : Ctx s} (h : CtxRel G Γ) (T : PDot.Source.Ty (s,x)) :
    CtxRel (G.consSelf T) (Γ.cons (.mu (Ty.ofPDot T)) true) := by
  intro x; cases x with
  | here =>
      refine ⟨.snoc (.var .here) .unfold, ?_⟩
      have hv : CoTy false (Γ.cons (.mu (Ty.ofPDot T)) true) CoEnv.empty (some (.var .here)) (.var .here)
          (.path (.var .here)) (.mu ((Ty.ofPDot T).rename Rename.succ.lift)) := .var
      have hu := CoTy.unfold hv
      rw [Ty.rename_succ_lift_substPath_here] at hu
      exact hu
  | there y =>
      obtain ⟨c, hc⟩ := h y
      have hw := hc.weaken (.mu (Ty.ofPDot T)) true
      rw [CoEnv.empty_weaken_eq] at hw
      refine ⟨c.weaken, ?_⟩
      change CoTy false (Γ.cons (.mu (Ty.ofPDot T)) true) CoEnv.empty (some (.var (.there y))) c.weaken
        (.path (.var (.there y))) (Ty.ofPDot (G.lookup y).weaken)
      rw [Ty.ofPDot_weaken]; exact hw

/-! ## 2. Elaboration of all 33 rules of unmodified `PDot.Source.{HasTy, DefTy, DefsTy, Sub}` -/

mutual

theorem elab_sub {s : Sig} {G : PDot.Source.Ctx s} {Γ : Ctx s} (hG : CtxRel G Γ)
    {S T : PDot.Source.Ty s} :
    PDot.Source.Sub G S T → ∃ c : Co s 0, CoTy false Γ CoEnv.empty none c (.ty (Ty.ofPDot S)) (Ty.ofPDot T)
  | .subtyp_top => ⟨.one .top, .top .id⟩
  | .subtyp_bot => ⟨.one .bot, .bot .id⟩
  | .subtyp_refl => ⟨.id, .id⟩
  | .subtyp_trans h1 h2 =>
      let ⟨c1, k1⟩ := elab_sub hG h1
      let ⟨c2, k2⟩ := elab_sub hG h2
      ⟨c1.append c2, k1.append k2⟩
  | .subtyp_and11 => ⟨.one .andL, .andL .id⟩
  | .subtyp_and12 => ⟨.one .andR, .andR .id⟩
  | .subtyp_and2 h1 h2 =>
      let ⟨c1, k1⟩ := elab_sub hG h1
      let ⟨c2, k2⟩ := elab_sub hG h2
      ⟨.one (.pair c1 c2), .pair .id k1 k2⟩
  | .subtyp_fld h =>
      let ⟨c, k⟩ := elab_sub hG h
      ⟨.one (.fld _ c), .fld .id k⟩
  | .subtyp_typ h1 h2 =>
      let ⟨c1, k1⟩ := elab_sub hG h1
      let ⟨c2, k2⟩ := elab_sub hG h2
      ⟨.one (.typ _ c1 c2), .typ .id k1 k2⟩
  | .subtyp_sngl_pq hp _ hr => by
      obtain ⟨k, hk⟩ := elab_path hG hp _ rfl
      exact ⟨.one (.conv k), .conv .id hk (.inl ⟨Repl.ofPDot hr⟩)⟩
  | .subtyp_sngl_qp hp _ hr => by
      obtain ⟨k, hk⟩ := elab_path hG hp _ rfl
      exact ⟨.one (.conv k), .conv .id hk (.inr ⟨Repl.ofPDot hr⟩)⟩
  | .subtyp_sel2 hp => by
      obtain ⟨k, hk⟩ := elab_path hG hp _ rfl
      exact ⟨.one (.dn _ k .id), .dn .id hk .id⟩
  | .subtyp_sel1 hp => by
      obtain ⟨k, hk⟩ := elab_path hG hp _ rfl
      exact ⟨.one (.up _ k), .up .id hk⟩
  | .subtyp_all h1 h2 => by
      obtain ⟨c1, k1⟩ := elab_sub hG h1
      obtain ⟨c2, k2⟩ := elab_sub (hG.cons _) h2
      rw [← CoEnv.empty_weaken_eq] at k2
      exact ⟨.one (.all c1 c2), .all .id k1 k2⟩

theorem elab_path {s : Sig} {G : PDot.Source.Ctx s} {Γ : Ctx s} (hG : CtxRel G Γ)
    {t : PDot.Source.Tm s} {T : PDot.Source.Ty s} :
    PDot.Source.HasTy G t T → ∀ p, t = .path p →
      ∃ c : Co s 0, CoTy false Γ CoEnv.empty (some p) c (.path p) (Ty.ofPDot T)
  | .ty_var heq, _, e => by cases e; subst heq; exact hG _
  | .ty_all_intro _, _, e => by cases e
  | .ty_all_elim _ _, _, e => by cases e
  | .ty_new_intro _, _, e => by cases e
  | .ty_new_elim h, _, e => by
      cases e
      obtain ⟨c, hc⟩ := elab_path hG h _ rfl
      exact ⟨.snoc c (.prj _), .prj hc⟩
  | .ty_rcd_intro (p := p) h, _, e => by
      cases e
      obtain ⟨Q, hQ⟩ := elab_path hG h _ rfl
      exact ⟨.fldI p _ Q, .fldI hQ⟩
  | .ty_let _ _, _, e => by cases e
  | .ty_sngl h1 h2, _, e => by
      cases e
      obtain ⟨k, hk⟩ := elab_path hG h1 _ rfl
      obtain ⟨c, hc⟩ := elab_path hG h2 _ rfl
      exact ⟨.sngl k c, .sngl hk hc⟩
  | .ty_path_elim h1 h2, _, e => by
      cases e
      obtain ⟨k, hk⟩ := elab_path hG h1 _ rfl
      obtain ⟨Q, hQ⟩ := elab_path hG h2 _ rfl
      exact ⟨.snoc k (.selS _ Q), .selS hk hQ⟩
  | .ty_rec_intro (p := p) h, _, e => by
      cases e
      obtain ⟨c, hc⟩ := elab_path hG h p rfl
      rw [Ty.ofPDot_substPath] at hc
      exact ⟨.snoc c .fold, .fold hc⟩
  | .ty_rec_elim (p := p) h, _, e => by
      cases e
      obtain ⟨c, hc⟩ := elab_path hG h p rfl
      rw [Ty.ofPDot_substPath]
      exact ⟨.snoc c .unfold, .unfold hc⟩
  | .ty_and_intro (p := p) h1 h2, _, e => by
      cases e
      obtain ⟨c1, hc1⟩ := elab_path hG h1 p rfl
      obtain ⟨c2, hc2⟩ := elab_path hG h2 p rfl
      exact ⟨.both c1 c2, .both hc1 hc2⟩
  | .ty_sub h hs, p, e => by
      obtain ⟨c1, hc1⟩ := elab_path hG h p e
      obtain ⟨c2, hc2⟩ := elab_sub hG hs
      exact ⟨c1.append c2, hc1.append (hc2.subj_mono (.inl rfl))⟩

theorem elab_lam {s : Sig} {G : PDot.Source.Ctx s} {Γ : Ctx s} (hG : CtxRel G Γ)
    {t : PDot.Source.Tm s} {A : PDot.Source.Ty s} :
    PDot.Source.HasTy G t A → ∀ S t0, t = .val (.lam S t0) →
      ∃ (t' : Tm (s,x)) (T0 : Ty (s,x)) (c : Co s 0),
        TypedTm (Γ.cons (Ty.ofPDot S) false) t' T0 ∧
        CoTy false Γ CoEnv.empty none c (.ty (.all (Ty.ofPDot S) T0)) (Ty.ofPDot A) ∧
        t'.erase = t0
  | .ty_all_intro h, _, _, e => by
      cases e
      obtain ⟨t', ht', her⟩ := elab_tm (hG.cons _) h
      exact ⟨t', _, .id, ht', .id, her⟩
  | .ty_sub h hs, S, t0, e => by
      obtain ⟨t', T0, c1, ht', hc1, her⟩ := elab_lam hG h S t0 e
      obtain ⟨c2, hc2⟩ := elab_sub hG hs
      exact ⟨t', T0, c1.append c2, ht', hc1.append hc2, her⟩
  | .ty_var _, _, _, e | .ty_all_elim _ _, _, _, e | .ty_new_intro _, _, _, e
  | .ty_new_elim _, _, _, e | .ty_rcd_intro _, _, _, e | .ty_let _ _, _, _, e
  | .ty_sngl _ _, _, _, e | .ty_path_elim _ _, _, _, e | .ty_rec_intro _, _, _, e
  | .ty_rec_elim _, _, _, e | .ty_and_intro _ _, _, _, e => by cases e

theorem elab_tm {s : Sig} {G : PDot.Source.Ctx s} {Γ : Ctx s} (hG : CtxRel G Γ)
    {t : PDot.Source.Tm s} {T : PDot.Source.Ty s} :
    PDot.Source.HasTy G t T → ∃ a : Tm s, TypedTm Γ a (Ty.ofPDot T) ∧ a.erase = t
  | .ty_var heq => by
      subst heq
      obtain ⟨c, hc⟩ := hG _
      exact ⟨.path (.var _) c, .path hc, rfl⟩
  | .ty_all_intro h => by
      obtain ⟨t', ht', her⟩ := elab_tm (hG.cons _) h
      exact ⟨.val (.lam _ t') (.var .here), .val (.lam ht') .var,
        by simp [Tm.erase, Val.erase, Ty.eraseToPDot_ofPDot, her]⟩
  | .ty_all_elim h1 h2 => by
      obtain ⟨cP, hP⟩ := elab_path hG h1 _ rfl
      obtain ⟨cQ, hQ⟩ := elab_path hG h2 _ rfl
      rw [Ty.ofPDot_substPath]
      exact ⟨.app _ cP _ cQ, .app hP hQ, rfl⟩
  | .ty_new_intro hds => by
      obtain ⟨ds', hds', her⟩ := elab_defs (hG.consSelf _) hds
      exact ⟨.val (.new _ ds') (.var .here), .val (.new hds') .var,
        by simp [Tm.erase, Val.erase, Ty.eraseToPDot_ofPDot, her]⟩
  | .ty_new_elim h => by
      obtain ⟨c, hc⟩ := elab_path hG h _ rfl
      exact ⟨.path (.sel _ _) (.snoc c (.prj _)), .path (.prj hc), rfl⟩
  | .ty_rcd_intro (p := p) h => by
      obtain ⟨Q, hQ⟩ := elab_path hG h _ rfl
      exact ⟨.path p (.fldI p _ Q), .path (.fldI hQ), rfl⟩
  | .ty_let h1 h2 => by
      obtain ⟨t', ht', her1⟩ := elab_tm hG h1
      obtain ⟨u', hu', her2⟩ := elab_tm (hG.cons _) h2
      rw [Ty.ofPDot_weaken] at hu'
      exact ⟨.lett t' u', .lett ht' hu', by simp [Tm.erase, her1, her2]⟩
  | .ty_sngl (p := p) h1 h2 => by
      obtain ⟨k, hk⟩ := elab_path hG h1 _ rfl
      obtain ⟨c, hc⟩ := elab_path hG h2 _ rfl
      exact ⟨.path p (.sngl k c), .path (.sngl hk hc), rfl⟩
  | .ty_path_elim (p := p) (a := a) h1 h2 => by
      obtain ⟨k, hk⟩ := elab_path hG h1 _ rfl
      obtain ⟨Q, hQ⟩ := elab_path hG h2 _ rfl
      exact ⟨.path (.sel p a) (.snoc k (.selS a Q)), .path (.selS hk hQ), rfl⟩
  | .ty_rec_intro (p := p) h => by
      obtain ⟨c, hc⟩ := elab_path hG h p rfl
      rw [Ty.ofPDot_substPath] at hc
      exact ⟨.path p (.snoc c .fold), .path (.fold hc), rfl⟩
  | .ty_rec_elim (p := p) h => by
      obtain ⟨c, hc⟩ := elab_path hG h p rfl
      rw [Ty.ofPDot_substPath]
      exact ⟨.path p (.snoc c .unfold), .path (.unfold hc), rfl⟩
  | .ty_and_intro (p := p) h1 h2 => by
      obtain ⟨c1, hc1⟩ := elab_path hG h1 p rfl
      obtain ⟨c2, hc2⟩ := elab_path hG h2 p rfl
      exact ⟨.path p (.both c1 c2), .path (.both hc1 hc2), rfl⟩
  | .ty_sub h hs => by
      obtain ⟨a, ha, her⟩ := elab_tm hG h
      obtain ⟨c, hc⟩ := elab_sub hG hs
      exact ⟨.cast a c, .cast ha hc, her⟩

theorem elab_def {s : Sig} {G : PDot.Source.Ctx s} {Γ : Ctx s} (hG : CtxRel G Γ)
    {r : Path s} {d : PDot.Source.Def s} {D : PDot.Source.Dec s} :
    PDot.Source.DefTy G r d D → ∃ a : Def s, TypedDef Γ r a (Dec.ofPDot D) ∧ a.erase = d
  | .ty_def_typ => ⟨.typ _ _, .typ, by simp [Def.erase, Ty.eraseToPDot_ofPDot]⟩
  | .ty_def_all h => by
      obtain ⟨t', T0, c, ht', hc, her⟩ := elab_lam hG h _ _ rfl
      exact ⟨.trm _ (.deflam _ t' c), .all ht' hc,
        by simp [Def.erase, Rhs.erase, Ty.eraseToPDot_ofPDot, her]⟩
  | .ty_def_new htight hds => by
      obtain ⟨opened, hop, her⟩ := elab_defs hG hds
      rw [Ty.ofPDot_substPath] at hop
      exact ⟨.trm _ (.defnew _ _ opened), .new (Ty.ofPDot_tight _ htight) her hop,
        by simp [Def.erase, Rhs.erase, Ty.eraseToPDot_ofPDot]⟩
  | .ty_def_path h => by
      obtain ⟨cQ, hQ⟩ := elab_path hG h _ rfl
      exact ⟨.trm _ (.defp _ cQ), .path hQ, rfl⟩

theorem elab_defs {s : Sig} {G : PDot.Source.Ctx s} {Γ : Ctx s} (hG : CtxRel G Γ)
    {r : Path s} {ds : PDot.Source.Defs s} {T : PDot.Source.Ty s} :
    PDot.Source.DefsTy G r ds T → ∃ a : Defs s, TypedDefs Γ r a (Ty.ofPDot T) ∧ a.erase = ds
  | .ty_defs_one hd => by
      obtain ⟨a, ha, her⟩ := elab_def hG hd
      exact ⟨.cons .nil a, .one ha, by simp [Defs.erase, her]⟩
  | .ty_defs_cons hds hd hnt => by
      obtain ⟨as, has, hers⟩ := elab_defs hG hds
      obtain ⟨a, ha, her⟩ := elab_def hG hd
      have hnt' : as.hasnt a.label := by
        rw [← Defs.erase_hasnt, hers, ← Def.erase_label, her]; exact hnt
      exact ⟨.cons as a, .cons has ha hnt', by simp [Defs.erase, hers, her]⟩

end

theorem elaboration {t : PDot.Source.Tm []} {T : PDot.Source.Ty []} (h : PDot.Source.HasTy .nil t T) :
    ∃ a : Tm [], TypedTm Ctx.nil a (Ty.ofPDot T) ∧ a.erase = t :=
  elab_tm CtxRel.nil h

/-- **End-to-end Type Safety for full unmodified `PDot.Source`** via `CoPDotSimp`:
every closed well-typed `PDot.Source` program is type-safe under `PDot.Source.Reds` (with
`PathSafe` on path normal forms). -/
theorem pdot_source_safety {t : PDot.Source.Tm []} {T : PDot.Source.Ty []} (h : PDot.Source.HasTy .nil t T)
    {c' : PDot.Source.Conf} (hreds : PDot.Source.Reds ⟨[], .nil, t⟩ c') :
    (∃ c'', PDot.Source.Step c' c'') ∨
    (∃ v, c'.tm = .val v) ∨
    (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p) := by
  obtain ⟨a, ha, her⟩ := elaboration h
  rw [← her] at hreds
  exact ha.safety hreds

/-- End-to-end extended-reduction safety (`PDot.Source.ExtRed`) for full unmodified `PDot.Source`. -/
theorem pdot_source_ext_safety {t : PDot.Source.Tm []} {T : PDot.Source.Ty []} (h : PDot.Source.HasTy .nil t T)
    {c' : PDot.Source.Conf} (hreds : PDot.Source.Reds ⟨[], .nil, t⟩ c') :
    (∃ v, c'.tm = .val v) ∨ ∃ c'', PDot.Source.ExtRed c' c'' := by
  obtain ⟨a, ha, her⟩ := elaboration h
  rw [← her] at hreds
  exact ha.ext_safety hreds

/-! ## 3. Later-free cyclic source subtyping (`SubFix`) with unions, `distL`, `mu`, `dn`, `conv`, `fix` -/

inductive SubMode : Type where
  | free | spine | pair
  deriving DecidableEq

def SubMode.underPair : SubMode → SubMode
  | .free => .free
  | .spine => .pair
  | .pair => .pair

def modeGuard (m : SubMode) (b : BVar s .var → Bool) (c : Co s n) : Bool :=
  match m with
  | .free => true
  | .spine => ProdSpine b c
  | .pair => ProdPair b c

/-- Later-free cyclic source subtyping with 3-mode guard (`free`/`spine`/`pair`), Park induction
(`fix`), binary unions + distributivity (`inl`/`inr`/`case`/`distL`), recursive covariance (`mu`)
and free unfolding (`unfoldFree`), and type-member / singleton rules (`up`/`dn`/`conv`) on
arbitrary `CoPDotSimp` path coercions. -/
inductive SubFix : SubMode → {s : Sig} → {n : Nat} → Ctx s → CoEnv s n → Option (Path s) →
    Ty s → Ty s → Type where
  | id : SubFix m Γ Φ o S S
  | top : SubFix m Γ Φ o S .top
  | bot : SubFix m Γ Φ o .bot T
  | seq : SubFix m Γ Φ o S T → SubFix m Γ Φ o T U → SubFix m Γ Φ o S U
  | unfold : SubFix m Γ Φ (some p) (.mu T) (T.substPath p)
  | unfoldFree : SubFix m Γ Φ o (.mu T.weaken) T
  | fold : SubFix m Γ Φ (some p) (T.substPath p) (.mu T)
  | andL : SubFix .free Γ Φ o S T → SubFix .free Γ Φ o (.and S U) T
  | andR : SubFix .free Γ Φ o U T → SubFix .free Γ Φ o (.and S U) T
  | pair : SubFix m.underPair Γ Φ o S T → SubFix m.underPair Γ Φ o S U →
      SubFix m Γ Φ o S (.and T U)
  | inl : SubFix m Γ Φ o S T → SubFix m Γ Φ o S (.or T U)
  | inr : SubFix m Γ Φ o S U → SubFix m Γ Φ o S (.or T U)
  | case : SubFix .free Γ Φ o S U → SubFix .free Γ Φ o T U →
      SubFix .free Γ Φ o (.or S T) U
  | distL : SubFix .free Γ Φ o (.and (.or S1 S2) U) (.or (.and S1 U) (.and S2 U))
  | fld {m s n} {Γ : Ctx s} {Φ : CoEnv s n} {o : Option (Path s)} {a : Label} {T U : Ty s} :
      SubFix m.underPair Γ Φ (o.map (fun p => Path.sel p a)) T U →
      SubFix m Γ Φ o (.rcd (.trm a T)) (.rcd (.trm a U))
  | typ : SubFix .free Γ Φ none S2 S1 → SubFix .free Γ Φ none T1 T2 →
      SubFix .free Γ Φ o (.rcd (.typ A S1 T1)) (.rcd (.typ A S2 T2))
  | all : SubFix .free Γ Φ none S2 S1 → SubFix .free (Γ.cons S2 false) Φ.weaken none T1 T2 →
      SubFix m Γ Φ o (.all S1 T1) (.all S2 T2)
  | mu : (c : Co (s,x) n) → c.okRoots blockHere = true →
      modeGuard m (liftCoerced Γ.bare) c = true →
      CoTy false (Γ.cons .top false) Φ.weaken none c (.ty S) T →
      SubFix m Γ Φ o (.mu S) (.mu T)
  | upFree : (k : Co s n) → CoTy false Γ Φ (some p) k (.path p) (.rcd (.typ A S T)) →
      SubFix .free Γ Φ o (.sel p A) T
  | dnFree : (k : Co s n) → CoTy false Γ Φ (some p) k (.path p) (.rcd (.typ A S T)) →
      SubFix .free Γ Φ o S' S →
      SubFix .free Γ Φ o S' (.sel p A)
  | dnPure : (k : Co s n) → PureK Γ.bare k = true →
      CoTy false Γ Φ (some p) k (.path p) (.rcd (.typ A S T)) →
      SubFix m.underPair Γ Φ o S' S →
      SubFix m Γ Φ o S' (.sel p A)
  | convFree : (k : Co s n) → CoTy false Γ Φ (some p) k (.path p) (.sngl q) →
      (Nonempty (Repl p q S T) ∨ Nonempty (Repl q p S T)) →
      SubFix .free Γ Φ o S T
  | convPure : (k : Co s n) → PureK Γ.bare k = true →
      CoTy false Γ Φ (some p) k (.path p) (.sngl q) →
      (Nonempty (Repl p q S T) ∨ Nonempty (Repl q p S T)) →
      SubFix m Γ Φ o S T
  | cvar : Φ i = (o', S, T) → SubjLe o' o →
      m ≠ .spine → SubFix m Γ Φ o S T
  | fix : SubFix .spine Γ (Φ.cons (o', S, T)) o' S T → SubjLe o' o →
      SubFix m Γ Φ o S T

def SubFix.elabCo : {m : SubMode} → {s : Sig} → {n : Nat} → {Γ : Ctx s} → {Φ : CoEnv s n} →
    {o : Option (Path s)} → {S T : Ty s} → SubFix m Γ Φ o S T → Co s n
  | _, _, _, _, _, _, _, _, .id => .id
  | _, _, _, _, _, _, _, _, .top => .one .top
  | _, _, _, _, _, _, _, _, .bot => .one .bot
  | _, _, _, _, _, _, _, _, .seq h1 h2 => h1.elabCo.append h2.elabCo
  | _, _, _, _, _, _, _, _, .unfold => .one .unfold
  | _, _, _, _, _, _, _, _, .unfoldFree => .one .unfoldFree
  | _, _, _, _, _, _, _, _, .fold => .one .fold
  | _, _, _, _, _, _, _, _, .andL h => (Co.one .andL).append h.elabCo
  | _, _, _, _, _, _, _, _, .andR h => (Co.one .andR).append h.elabCo
  | _, _, _, _, _, _, _, _, .pair h1 h2 => .one (.pair h1.elabCo h2.elabCo)
  | _, _, _, _, _, _, _, _, .inl h => .snoc h.elabCo .inl
  | _, _, _, _, _, _, _, _, .inr h => .snoc h.elabCo .inr
  | _, _, _, _, _, _, _, _, .case h1 h2 => .one (.case h1.elabCo h2.elabCo)
  | _, _, _, _, _, _, _, _, .distL => .one .distL
  | _, _, _, _, _, _, _, _, .fld (a := a) h => .one (.fld a h.elabCo)
  | _, _, _, _, _, _, _, _, .typ (A := A) h1 h2 => .one (.typ A h1.elabCo h2.elabCo)
  | _, _, _, _, _, _, _, _, .all h1 h2 => .one (.all h1.elabCo h2.elabCo)
  | _, _, _, _, _, _, _, _, .mu c _ _ _ => .one (.mu c)
  | _, _, _, _, _, _, _, _, .upFree (A := A) k _ => .one (.up A k)
  | _, _, _, _, _, _, _, _, .dnFree (A := A) k _ h => .one (.dn A k h.elabCo)
  | _, _, _, _, _, _, _, _, .dnPure (A := A) k _ _ h => .one (.dn A k h.elabCo)
  | _, _, _, _, _, _, _, _, .convFree k _ _ => .one (.conv k)
  | _, _, _, _, _, _, _, _, .convPure k _ _ _ => .one (.conv k)
  | _, _, _, _, _, _, _, _, .cvar (i := i) _ _ _ => .one (.cvar i)
  | _, _, _, _, _, _, _, _, .fix h _ => .one (.fix h.elabCo)

theorem SubFix.elabCo_typed {m : SubMode} {Γ : Ctx s} {Φ : CoEnv s n} {o} {S T : Ty s}
    (h : SubFix m Γ Φ o S T) :
    CoTy false Γ Φ o h.elabCo (.ty S) T ∧ modeGuard m Γ.bare h.elabCo = true := by
  induction h with
  | id => exact ⟨.id, by cases ‹SubMode› <;> rfl⟩
  | top => exact ⟨.top .id, by cases ‹SubMode› <;> rfl⟩
  | bot => exact ⟨.bot .id, by cases ‹SubMode› <;> rfl⟩
  | seq _ _ ih1 ih2 =>
      refine ⟨ih1.1.append ih2.1, ?_⟩
      cases ‹SubMode› with
      | free => rfl
      | spine => exact ProdSpine_append _ _ _ ih1.2 ih2.2
      | pair => exact ProdPair_append _ _ _ ih1.2 ih2.2
  | unfold => exact ⟨.unfold .id, by cases ‹SubMode› <;> rfl⟩
  | unfoldFree => exact ⟨.unfoldFree .id, by cases ‹SubMode› <;> rfl⟩
  | fold => exact ⟨.fold .id, by cases ‹SubMode› <;> rfl⟩
  | andL _ ih => exact ⟨(CoTy.andL .id).append ih.1, rfl⟩
  | andR _ ih => exact ⟨(CoTy.andR .id).append ih.1, rfl⟩
  | pair _ _ ih1 ih2 =>
      refine ⟨.pair .id ih1.1 ih2.1, ?_⟩
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, SubMode.underPair, Co.one, ProdSpine, ProdSpineElem,
        ProdPair, ProdPairElem] at ih1 ih2 ⊢ <;> exact ⟨ih1.2, ih2.2⟩
  | inl _ ih =>
      refine ⟨.inl ih.1, ?_⟩
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, ProdSpine, ProdSpineElem, ProdPair, ProdPairElem] at ih ⊢ <;> exact ih.2
  | inr _ ih =>
      refine ⟨.inr ih.1, ?_⟩
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, ProdSpine, ProdSpineElem, ProdPair, ProdPairElem] at ih ⊢ <;> exact ih.2
  | case _ _ ih1 ih2 => exact ⟨.case .id ih1.1 ih2.1, rfl⟩
  | distL => exact ⟨.distL .id, rfl⟩
  | fld _ ih =>
      refine ⟨.fld .id ih.1, ?_⟩
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, SubMode.underPair, Co.one, ProdSpine, ProdSpineElem,
        ProdPair, ProdPairElem] at ih ⊢ <;> exact ih.2
  | typ _ _ ih1 ih2 => exact ⟨.typ .id ih1.1 ih2.1, rfl⟩
  | all _ _ ih1 ih2 =>
      refine ⟨.all .id ih1.1 ih2.1, ?_⟩
      have hbare : ∀ {s0} (Γ0 : Ctx s0) (S0 : Ty s0), (Γ0.cons S0 false).bare = liftCoerced Γ0.bare :=
        fun _ _ => funext (fun x => by cases x <;> rfl)
      have hp2 := ih2.1.prodValid_of_typed
      rw [hbare] at hp2
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, Co.one, ProdSpine, ProdSpineElem,
        ProdPair, ProdPairElem, ih1.1.prodValid_of_typed, hp2]
  | mu _ hok hm hc =>
      refine ⟨.mu .id hok hc, ?_⟩
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, Co.one, ProdSpine, ProdSpineElem,
        ProdPair, ProdPairElem] at hm ⊢ <;> exact hm
  | upFree _ hk => exact ⟨.up .id hk, rfl⟩
  | dnFree _ hk _ ih => exact ⟨.dn .id hk ih.1, rfl⟩
  | dnPure _ hp hk _ ih =>
      refine ⟨.dn .id hk ih.1, ?_⟩
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, SubMode.underPair, Co.one, ProdSpine, ProdSpineElem,
        ProdPair, ProdPairElem, hp] at ih ⊢ <;> exact ih.2
  | convFree _ hk hr => exact ⟨.conv .id hk hr, rfl⟩
  | convPure _ hp hk hr =>
      refine ⟨.conv .id hk hr, ?_⟩
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, Co.one, ProdSpine, ProdSpineElem,
        ProdPair, ProdPairElem, hp]
  | cvar heq hor hne =>
      refine ⟨.cvar .id heq hor, ?_⟩
      cases ‹SubMode› with
      | free => rfl
      | spine => exact absurd rfl hne
      | pair => rfl
  | fix _ hor ih =>
      refine ⟨.fix .id ih.2 ih.1 hor, ?_⟩
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, Co.one, ProdSpine, ProdSpineElem,
        ProdPair, ProdPairElem] at ih ⊢ <;> exact ih.2

def SubFix.ofMu {m : SubMode} {Γ : Ctx s} {Φ : CoEnv s n} {o : Option (Path s)} {S T : Ty (s,x)}
    (h : SubFix m (Γ.cons .top false) Φ.weaken none S T)
    (hok : h.elabCo.okRoots blockHere = true) :
    SubFix m Γ Φ o (.mu S) (.mu T) := by
  have hbare : (Γ.cons .top false).bare = liftCoerced Γ.bare := funext (fun x => by cases x <;> rfl)
  have hm := h.elabCo_typed.2
  rw [hbare] at hm
  exact .mu h.elabCo hok hm h.elabCo_typed.1

theorem SubFix.elab {m : SubMode} {Γ : Ctx s} {Φ : CoEnv s n} {o} {S T : Ty s}
    (h : SubFix m Γ Φ o S T) :
    ∃ c : Co s n, CoTy false Γ Φ o c (.ty S) T ∧ modeGuard m Γ.bare c = true :=
  ⟨h.elabCo, h.elabCo_typed⟩

end CoPDotSimp

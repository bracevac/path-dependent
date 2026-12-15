import Coercions.Direct.Archive.CoPDotFix.Term
import Coercions.FC.PDot.Source.Typing

/-!
# Elaboration: full `PDot.Source` (all 33 rules) + later-free cyclic `SubFix` into `CoPDotFix`

1. Plain `PDot.Source` elaboration (`elab_sub`, `elab_path`, `elab_lam`, `elab_tm`, `elab_def`, `elab_defs`):
   every derivation of `PDot.Source.{HasTy, DefTy, DefsTy, Sub}` (all 13 `HasTy` + 4 `DefTy` + 2 `DefsTy` + 14 `Sub` rules)
   elaborates into `CoPDotFix` with exact syntactic erasure (`a.erase = t`).
2. Later-free cyclic source subtyping (`SubFix` with 3-mode productivity guard `free`/`spine`/`pair`,
   Park induction `SubFix.fix`, and `SubFix.boxDown` on arbitrary pDOT paths) elaborates 1-to-1 into `CoPDotFix.CoTy`.
-/

namespace CoPDotFix

open Paths.FCdot (Kind Sig BVar Rename Label Path PathSubst)

/-! ## 1. Context translation `ofPDot` -/

def ofPDot (G : PDot.Source.Ctx s) (b : BVar s .var → Bool) : Ctx s where
  lookup x := Ty.ofPDot (G.lookup x)
  bare := b

def extBare (b : BVar s .var → Bool) (isBare : Bool) : BVar (s,x) .var → Bool
  | .here => isBare
  | .there y => b y

theorem ofPDot_cons (G : PDot.Source.Ctx s) (b : BVar s .var → Bool) (S : PDot.Source.Ty s) (isBare : Bool) :
    ofPDot (G.cons S) (extBare b isBare) = (ofPDot G b).cons (Ty.ofPDot S) isBare := by
  unfold ofPDot Ctx.cons
  congr 1
  funext y; cases y with
  | here => exact Ty.ofPDot_weaken S
  | there z => exact Ty.ofPDot_weaken (G.lookup z)

theorem ofPDot_consSelf (G : PDot.Source.Ctx s) (b : BVar s .var → Bool) (T : PDot.Source.Ty (s,x)) (isBare : Bool) :
    ofPDot (G.consSelf T) (extBare b isBare) = (ofPDot G b).consSelf (Ty.ofPDot T) isBare := by
  unfold ofPDot Ctx.consSelf
  congr 1
  funext y; cases y with
  | here => rfl
  | there z => exact Ty.ofPDot_weaken (G.lookup z)

def emptyBare : BVar [] .var → Bool := fun x => nomatch x

theorem ofPDot_nil : ofPDot .nil emptyBare = Ctx.empty := by
  unfold ofPDot Ctx.empty emptyBare
  congr 1 <;> (funext x; nomatch x)

private theorem CoEnv.empty_weaken_eq (s : Sig) :
    (CoEnv.empty (s := s)).weaken = CoEnv.empty := funext (fun i => Fin.elim0 i)

/-! ## 2. Elaboration of all 33 rules of `PDot.Source.{HasTy, DefTy, DefsTy, Sub}` -/

mutual

theorem elab_sub {s : Sig} {G : PDot.Source.Ctx s} (b : BVar s .var → Bool) {S T : PDot.Source.Ty s} :
    PDot.Source.Sub G S T → ∃ c, CoTy (ofPDot G b) CoEnv.empty none c (Ty.ofPDot S) (Ty.ofPDot T)
  | .subtyp_top => ⟨.top, .top⟩
  | .subtyp_bot => ⟨.bot, .bot⟩
  | .subtyp_refl => ⟨.id, .id⟩
  | .subtyp_trans h1 h2 =>
      let ⟨c1, k1⟩ := elab_sub b h1
      let ⟨c2, k2⟩ := elab_sub b h2
      ⟨.seq c1 c2, .seq k1 k2⟩
  | .subtyp_and11 => ⟨.andL .id, .andL .id⟩
  | .subtyp_and12 => ⟨.andR .id, .andR .id⟩
  | .subtyp_and2 h1 h2 =>
      let ⟨c1, k1⟩ := elab_sub b h1
      let ⟨c2, k2⟩ := elab_sub b h2
      ⟨.pair c1 c2, .pair k1 k2⟩
  | .subtyp_fld h =>
      let ⟨c, k⟩ := elab_sub b h
      ⟨.fld _ c, .fld k⟩
  | .subtyp_typ h1 h2 =>
      let ⟨c1, k1⟩ := elab_sub b h1
      let ⟨c2, k2⟩ := elab_sub b h2
      ⟨.typ _ c1 c2, .typ k1 k2⟩
  | .subtyp_sngl_pq hp _ hr => by
      obtain ⟨P, hp_eq, hP⟩ := elab_path b hp _ rfl
      have hr' := Repl.ofPDot hr
      rw [← hp_eq] at hr'
      obtain ⟨⟨c, hc, _⟩, _⟩ := Repl.elab (PathCo.okRoots_true P) hP hr'
      exact ⟨c, hc⟩
  | .subtyp_sngl_qp hp _ hr => by
      obtain ⟨P, hp_eq, hP⟩ := elab_path b hp _ rfl
      have hr' := (Repl.ofPDot hr).swap
      rw [← hp_eq] at hr'
      obtain ⟨_, ⟨c, hc, _⟩⟩ := Repl.elab (PathCo.okRoots_true P) hP hr'
      exact ⟨c, hc⟩
  | .subtyp_sel2 hp => by
      obtain ⟨P, hp_eq, hP⟩ := elab_path b hp _ rfl
      rw [← hp_eq]
      exact ⟨.down P _, .down hP⟩
  | .subtyp_sel1 hp => by
      obtain ⟨P, hp_eq, hP⟩ := elab_path b hp _ rfl
      rw [← hp_eq]
      exact ⟨.up P _, .up hP⟩
  | .subtyp_all h1 h2 => by
      obtain ⟨c1, k1⟩ := elab_sub b h1
      obtain ⟨c2, k2⟩ := elab_sub (extBare b false) h2
      rw [ofPDot_cons, ← CoEnv.empty_weaken_eq] at k2
      exact ⟨.all c1 c2, .all k1 k2⟩

theorem elab_path {s : Sig} {G : PDot.Source.Ctx s} (b : BVar s .var → Bool) {t : PDot.Source.Tm s} {T : PDot.Source.Ty s} :
    PDot.Source.HasTy G t T → ∀ p, t = .path p →
      ∃ P : PathCo s 0, P.path = p ∧ PathCoTy (ofPDot G b) CoEnv.empty P (Ty.ofPDot T)
  | .ty_var heq, _, e => by cases e; subst heq; exact ⟨.var _, rfl, .var⟩
  | .ty_all_intro _, _, e => by cases e
  | .ty_all_elim _ _, _, e => by cases e
  | .ty_new_intro _, _, e => by cases e
  | .ty_new_elim h, _, e => by
      cases e
      obtain ⟨P, hp, hP⟩ := elab_path b h _ rfl
      exact ⟨.sel P _, by simp [PathCo.path, hp], .sel hP⟩
  | .ty_rcd_intro (p := p) h, _, e => by
      cases e
      obtain ⟨Q, hq, hQ⟩ := elab_path b h _ rfl
      exact ⟨.fldI p _ Q, rfl, .fldI hQ hq⟩
  | .ty_let _ _, _, e => by cases e
  | .ty_sngl h1 h2, _, e => by
      cases e
      obtain ⟨P, hp, hP⟩ := elab_path b h1 _ rfl
      obtain ⟨Q, hq, hQ⟩ := elab_path b h2 _ rfl
      rw [← hq] at hP
      exact ⟨.sngl P Q, hp, .sngl hP hQ⟩
  | .ty_path_elim h1 h2, _, e => by
      cases e
      obtain ⟨P, hp, hP⟩ := elab_path b h1 _ rfl
      obtain ⟨Q, hq, hQ⟩ := elab_path b h2 _ rfl
      exact ⟨.selS P _ Q, by simp [PathCo.path, hp], .selS hP hQ hq⟩
  | .ty_rec_intro (p := p) h, _, e => by
      cases e
      obtain ⟨P, hp, hP⟩ := elab_path b h p rfl
      rw [Ty.ofPDot_substPath, ← hp] at hP
      exact ⟨.cast P .fold, hp, .cast hP .fold⟩
  | .ty_rec_elim (p := p) h, _, e => by
      cases e
      obtain ⟨P, hp, hP⟩ := elab_path b h p rfl
      have h' : PathCoTy (ofPDot G b) CoEnv.empty (.cast P .unfold) ((Ty.ofPDot _).substPath P.path) := .cast hP .unfold
      rw [hp, ← Ty.ofPDot_substPath] at h'
      exact ⟨.cast P .unfold, hp, h'⟩
  | .ty_and_intro (p := p) h1 h2, _, e => by
      cases e
      obtain ⟨P, hp, hP⟩ := elab_path b h1 p rfl
      obtain ⟨Q, hq, hQ⟩ := elab_path b h2 p rfl
      exact ⟨.both P Q, hp, .both hP hQ (hp.trans hq.symm)⟩
  | .ty_sub h hs, p, e => by
      obtain ⟨P, hp, hP⟩ := elab_path b h p e
      obtain ⟨c, hc⟩ := elab_sub b hs
      exact ⟨.cast P c, hp, .cast hP (hc.anySubject _)⟩

theorem elab_lam {s : Sig} {G : PDot.Source.Ctx s} (b : BVar s .var → Bool) {t : PDot.Source.Tm s} {A : PDot.Source.Ty s} :
    PDot.Source.HasTy G t A → ∀ S t0, t = .val (.lam S t0) →
      ∃ (t' : ATm (s,x)) (T0 : Ty (s,x)) (c : Co s 0),
        TypedTm ((ofPDot G b).cons (Ty.ofPDot S) false) t' T0 ∧
        CoTy (ofPDot G b) CoEnv.empty none c (.all (Ty.ofPDot S) T0) (Ty.ofPDot A) ∧
        t'.erase = t0
  | .ty_all_intro h, _, _, e => by
      cases e
      obtain ⟨t', ht', her⟩ := elab_tm (extBare b false) h
      rw [ofPDot_cons] at ht'
      exact ⟨t', _, .id, ht', .id, her⟩
  | .ty_sub h hs, S, t0, e => by
      obtain ⟨t', T0, c1, ht', hc1, her⟩ := elab_lam b h S t0 e
      obtain ⟨c2, hc2⟩ := elab_sub b hs
      exact ⟨t', T0, .seq c1 c2, ht', .seq hc1 hc2, her⟩
  | .ty_var _, _, _, e | .ty_all_elim _ _, _, _, e | .ty_new_intro _, _, _, e
  | .ty_new_elim _, _, _, e | .ty_rcd_intro _, _, _, e | .ty_let _ _, _, _, e
  | .ty_sngl _ _, _, _, e | .ty_path_elim _ _, _, _, e | .ty_rec_intro _, _, _, e
  | .ty_rec_elim _, _, _, e | .ty_and_intro _ _, _, _, e => by cases e

theorem elab_tm {s : Sig} {G : PDot.Source.Ctx s} (b : BVar s .var → Bool) {t : PDot.Source.Tm s} {T : PDot.Source.Ty s} :
    PDot.Source.HasTy G t T → ∃ a : ATm s, TypedTm (ofPDot G b) a (Ty.ofPDot T) ∧ a.erase = t
  | .ty_var heq => by subst heq; exact ⟨.path (.var _), .path .var, rfl⟩
  | .ty_all_intro h => by
      obtain ⟨t', ht', her⟩ := elab_tm (extBare b false) h
      rw [ofPDot_cons] at ht'
      exact ⟨.val (.lam _ t') .id, .val (.lam ht') .id,
        by simp [ATm.erase, AVal.erase, Ty.eraseToPDot_ofPDot, her]⟩
  | .ty_all_elim h1 h2 => by
      obtain ⟨P, hp, hP⟩ := elab_path b h1 _ rfl
      obtain ⟨Q, hq, hQ⟩ := elab_path b h2 _ rfl
      have h : TypedTm (ofPDot G b) (.app P Q) ((Ty.ofPDot _).substPath Q.path) := .app hP hQ
      rw [hq, ← Ty.ofPDot_substPath] at h
      exact ⟨.app P Q, h, by simp [ATm.erase, hp, hq]⟩
  | .ty_new_intro hds => by
      obtain ⟨ds', hds', her⟩ := elab_defs (extBare b true) hds
      rw [ofPDot_consSelf] at hds'
      exact ⟨.val (.new _ ds') .id, .val (.new hds') .id,
        by simp [ATm.erase, AVal.erase, Ty.eraseToPDot_ofPDot, her]⟩
  | .ty_new_elim h => by
      obtain ⟨P, hp, hP⟩ := elab_path b h _ rfl
      exact ⟨.path (.sel P _), .path (.sel hP), by simp [ATm.erase, PathCo.path, hp]⟩
  | .ty_rcd_intro h => by
      obtain ⟨Q, hq, hQ⟩ := elab_path b h _ rfl
      exact ⟨.path (.fldI _ _ Q), .path (.fldI hQ hq), rfl⟩
  | .ty_let h1 h2 => by
      obtain ⟨t', ht', her1⟩ := elab_tm b h1
      obtain ⟨u', hu', her2⟩ := elab_tm (extBare b false) h2
      rw [ofPDot_cons, Ty.ofPDot_weaken] at hu'
      exact ⟨.lett t' u', .lett ht' hu', by simp [ATm.erase, her1, her2]⟩
  | .ty_sngl h1 h2 => by
      obtain ⟨P, hp, hP⟩ := elab_path b h1 _ rfl
      obtain ⟨Q, hq, hQ⟩ := elab_path b h2 _ rfl
      rw [← hq] at hP
      exact ⟨.path (.sngl P Q), .path (.sngl hP hQ), by simp [ATm.erase, PathCo.path, hp]⟩
  | .ty_path_elim h1 h2 => by
      obtain ⟨P, hp, hP⟩ := elab_path b h1 _ rfl
      obtain ⟨Q, hq, hQ⟩ := elab_path b h2 _ rfl
      exact ⟨.path (.selS P _ Q), .path (.selS hP hQ hq), by simp [ATm.erase, PathCo.path, hp]⟩
  | .ty_rec_intro h => by
      obtain ⟨P, hp, hP⟩ := elab_path b h _ rfl
      rw [Ty.ofPDot_substPath, ← hp] at hP
      exact ⟨.path (.cast P .fold), .path (.cast hP .fold), by simp [ATm.erase, PathCo.path, hp]⟩
  | .ty_rec_elim h => by
      obtain ⟨P, hp, hP⟩ := elab_path b h _ rfl
      have h' : PathCoTy (ofPDot G b) CoEnv.empty (.cast P .unfold) ((Ty.ofPDot _).substPath P.path) := .cast hP .unfold
      rw [hp, ← Ty.ofPDot_substPath] at h'
      exact ⟨.path (.cast P .unfold), .path h', by simp [ATm.erase, PathCo.path, hp]⟩
  | .ty_and_intro h1 h2 => by
      obtain ⟨P, hp, hP⟩ := elab_path b h1 _ rfl
      obtain ⟨Q, hq, hQ⟩ := elab_path b h2 _ rfl
      exact ⟨.path (.both P Q), .path (.both hP hQ (hp.trans hq.symm)), by simp [ATm.erase, PathCo.path, hp]⟩
  | .ty_sub h hs => by
      obtain ⟨a, ha, her⟩ := elab_tm b h
      obtain ⟨c, hc⟩ := elab_sub b hs
      exact ⟨.cast a c, .cast ha hc, her⟩

theorem elab_def {s : Sig} {G : PDot.Source.Ctx s} (b : BVar s .var → Bool)
    {r : Path s} {d : PDot.Source.Def s} {D : PDot.Source.Dec s} :
    PDot.Source.DefTy G r d D → ∃ a : ADef s, TypedDef (ofPDot G b) r a (Dec.ofPDot D) ∧ a.erase = d
  | .ty_def_typ => ⟨.typ _ _, .typ, by simp [ADef.erase, Ty.eraseToPDot_ofPDot]⟩
  | .ty_def_all h => by
      obtain ⟨t', T0, c, ht', hc, her⟩ := elab_lam b h _ _ rfl
      exact ⟨.trm _ (.deflam _ t' c), .all ht' hc,
        by simp [ADef.erase, ARhs.erase, Ty.eraseToPDot_ofPDot, her]⟩
  | .ty_def_new htight hds => by
      obtain ⟨opened, hop, her⟩ := elab_defs b hds
      rw [Ty.ofPDot_substPath] at hop
      exact ⟨.trm _ (.defnew _ _ opened), .new (Ty.ofPDot_tight _ htight) her hop,
        by simp [ADef.erase, ARhs.erase, Ty.eraseToPDot_ofPDot]⟩
  | .ty_def_path h => by
      obtain ⟨Q, hq, hQ⟩ := elab_path b h _ rfl
      subst hq
      exact ⟨.trm _ (.defp Q), .path hQ, rfl⟩

theorem elab_defs {s : Sig} {G : PDot.Source.Ctx s} (b : BVar s .var → Bool)
    {r : Path s} {ds : PDot.Source.Defs s} {T : PDot.Source.Ty s} :
    PDot.Source.DefsTy G r ds T → ∃ a : ADefs s, TypedDefs (ofPDot G b) r a (Ty.ofPDot T) ∧ a.erase = ds
  | .ty_defs_one hd => by
      obtain ⟨a, ha, her⟩ := elab_def b hd
      exact ⟨.cons .nil a, .one ha, by simp [ADefs.erase, her]⟩
  | .ty_defs_cons hds hd hnt => by
      obtain ⟨as, has, hers⟩ := elab_defs b hds
      obtain ⟨a, ha, her⟩ := elab_def b hd
      have hnt' : as.hasnt a.label := by
        rw [← ADefs.erase_hasnt, hers, ← ADef.erase_label, her]; exact hnt
      exact ⟨.cons as a, .cons has ha hnt', by simp [ADefs.erase, hers, her]⟩

end

theorem elaboration {t : PDot.Source.Tm []} {T : PDot.Source.Ty []} (h : PDot.Source.HasTy .nil t T) :
    ∃ a : ATm [], TypedTm Ctx.empty a (Ty.ofPDot T) ∧ a.erase = t := by
  obtain ⟨a, ha, her⟩ := elab_tm emptyBare h
  rw [ofPDot_nil] at ha
  exact ⟨a, ha, her⟩

/-! ## 3. Later-free cyclic source subtyping (`SubFix`) for full pDOT -/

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

/-- Later-free coinductive source subtyping with Park induction (`fix`), union distributivity
(`distL`), free recursive unfolding (`unfoldFree`), recursive covariance (`mu` / `ofMu`),
and `boxDown` on arbitrary pDOT paths (`PathCoTy`). Lives in `Type` so `SubFix.elabCo`
computes the target coercion directly for kernel-checked execution (`Ev.run`). -/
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
  | inl : SubFix m.underPair Γ Φ o S T → SubFix m Γ Φ o S (.or T U)
  | inr : SubFix m.underPair Γ Φ o S U → SubFix m Γ Φ o S (.or T U)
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
      CoTy (Γ.cons .top false) Φ.weaken none c S T →
      SubFix m Γ Φ o (.mu S) (.mu T)
  | upFree : PathCoTy Γ Φ P (.rcd (.typ A S T)) →
      SubFix .free Γ Φ o (.sel P.path A) T
  | downFree : PathCoTy Γ Φ P (.rcd (.typ A S T)) →
      SubFix .free Γ Φ o S (.sel P.path A)
  | downPure : PurePath Γ.bare P = true → PathCoTy Γ Φ P (.rcd (.typ A S T)) →
      SubFix m Γ Φ o S (.sel P.path A)
  | boxDownPure : PurePath Γ.bare P = true → PathCoTy Γ Φ P (.rcd (.typ A S T)) →
      SubFix m.underPair Γ Φ o S' S →
      SubFix m Γ Φ o S' (.sel P.path A)
  | boxDownFree : PathCoTy Γ Φ P (.rcd (.typ A S T)) →
      SubFix .free Γ Φ o S' S →
      SubFix .free Γ Φ o S' (.sel P.path A)
  | convSelF : PurePath Γ.bare P = true → PathCoTy Γ Φ P (.sngl q) →
      SubFix m Γ Φ o (.sel (P.path.ext bs) A) (.sel (q.ext bs) A)
  | convSelB : PurePath Γ.bare P = true → PathCoTy Γ Φ P (.sngl q) →
      SubFix m Γ Φ o (.sel (q.ext bs) A) (.sel (P.path.ext bs) A)
  | convSnglF : PurePath Γ.bare P = true → PathCoTy Γ Φ P (.sngl q) →
      SubFix m Γ Φ o (.sngl (P.path.ext bs)) (.sngl (q.ext bs))
  | convSnglB : PurePath Γ.bare P = true → PathCoTy Γ Φ P (.sngl q) →
      SubFix m Γ Φ o (.sngl (q.ext bs)) (.sngl (P.path.ext bs))
  | cvar : Φ i = (o', S, T) → (o' = none ∨ o' = o) →
      m ≠ .spine → SubFix m Γ Φ o S T
  | fix : SubFix .spine Γ (Φ.cons (o', S, T)) o' S T → (o' = none ∨ o' = o) →
      SubFix m Γ Φ o S T

/-- Computable elaboration of a `SubFix` derivation to a concrete `CoPDotFix.Co`. -/
def SubFix.elabCo : {m : SubMode} → {s : Sig} → {n : Nat} → {Γ : Ctx s} → {Φ : CoEnv s n} →
    {o : Option (Path s)} → {S T : Ty s} → SubFix m Γ Φ o S T → Co s n
  | _, _, _, _, _, _, _, _, .id => .id
  | _, _, _, _, _, _, _, _, .top => .top
  | _, _, _, _, _, _, _, _, .bot => .bot
  | _, _, _, _, _, _, _, _, .seq h1 h2 => .seq h1.elabCo h2.elabCo
  | _, _, _, _, _, _, _, _, .unfold => .unfold
  | _, _, _, _, _, _, _, _, .unfoldFree => .unfoldFree
  | _, _, _, _, _, _, _, _, .fold => .fold
  | _, _, _, _, _, _, _, _, .andL h => .andL h.elabCo
  | _, _, _, _, _, _, _, _, .andR h => .andR h.elabCo
  | _, _, _, _, _, _, _, _, .pair h1 h2 => .pair h1.elabCo h2.elabCo
  | _, _, _, _, _, _, _, _, .inl h => .inl h.elabCo
  | _, _, _, _, _, _, _, _, .inr h => .inr h.elabCo
  | _, _, _, _, _, _, _, _, .case h1 h2 => .case h1.elabCo h2.elabCo
  | _, _, _, _, _, _, _, _, .distL => .distL
  | _, _, _, _, _, _, _, _, .fld (a := a) h => .fld a h.elabCo
  | _, _, _, _, _, _, _, _, .typ (A := A) h1 h2 => .typ A h1.elabCo h2.elabCo
  | _, _, _, _, _, _, _, _, .all h1 h2 => .all h1.elabCo h2.elabCo
  | _, _, _, _, _, _, _, _, .mu c _ _ _ => .mu c
  | _, _, _, _, _, _, _, _, .upFree (P := P) (A := A) _ => .up P A
  | _, _, _, _, _, _, _, _, .downFree (P := P) (A := A) _ => .down P A
  | _, _, _, _, _, _, _, _, .downPure (P := P) (A := A) _ _ => .down P A
  | _, _, _, _, _, _, _, _, .boxDownPure (P := P) (A := A) _ _ h => .boxDown P A h.elabCo
  | _, _, _, _, _, _, _, _, .boxDownFree (P := P) (A := A) _ h => .boxDown P A h.elabCo
  | _, _, _, _, _, _, _, _, .convSelF (P := P) (q := q) (bs := bs) (A := A) _ _ => .convSel true P q bs A
  | _, _, _, _, _, _, _, _, .convSelB (P := P) (q := q) (bs := bs) (A := A) _ _ => .convSel false P q bs A
  | _, _, _, _, _, _, _, _, .convSnglF (P := P) (q := q) (bs := bs) _ _ => .convSngl true P q bs
  | _, _, _, _, _, _, _, _, .convSnglB (P := P) (q := q) (bs := bs) _ _ => .convSngl false P q bs
  | _, _, _, _, _, _, _, _, .cvar (i := i) _ _ _ => .cvar i
  | _, _, _, _, _, _, _, _, .fix h _ => .fix h.elabCo

theorem SubFix.elabCo_typed {m : SubMode} {Γ : Ctx s} {Φ : CoEnv s n} {o} {S T : Ty s}
    (h : SubFix m Γ Φ o S T) :
    CoTy Γ Φ o h.elabCo S T ∧ modeGuard m Γ.bare h.elabCo = true := by
  induction h with
  | id => exact ⟨.id, by cases ‹SubMode› <;> rfl⟩
  | top => exact ⟨.top, by cases ‹SubMode› <;> rfl⟩
  | bot => exact ⟨.bot, by cases ‹SubMode› <;> rfl⟩
  | seq _ _ ih1 ih2 =>
      refine ⟨.seq ih1.1 ih2.1, ?_⟩
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, ProdSpine, ProdPair] at ih1 ih2 ⊢ <;> exact ⟨ih1.2, ih2.2⟩
  | unfold => exact ⟨.unfold, by cases ‹SubMode› <;> rfl⟩
  | unfoldFree => exact ⟨.unfoldFree, by cases ‹SubMode› <;> rfl⟩
  | fold => exact ⟨.fold, by cases ‹SubMode› <;> rfl⟩
  | andL _ ih => exact ⟨.andL ih.1, rfl⟩
  | andR _ ih => exact ⟨.andR ih.1, rfl⟩
  | pair _ _ ih1 ih2 =>
      refine ⟨.pair ih1.1 ih2.1, ?_⟩
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, SubMode.underPair, ProdSpine, ProdPair] at ih1 ih2 ⊢ <;> exact ⟨ih1.2, ih2.2⟩
  | inl _ ih =>
      refine ⟨.inl ih.1, ?_⟩
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, SubMode.underPair, ProdSpine, ProdPair] at ih ⊢ <;> exact ih.2
  | inr _ ih =>
      refine ⟨.inr ih.1, ?_⟩
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, SubMode.underPair, ProdSpine, ProdPair] at ih ⊢ <;> exact ih.2
  | case _ _ ih1 ih2 => exact ⟨.case ih1.1 ih2.1, rfl⟩
  | distL => exact ⟨.distL, rfl⟩
  | fld _ ih =>
      refine ⟨.fld ih.1, ?_⟩
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, SubMode.underPair, ProdSpine, ProdPair] at ih ⊢ <;> exact ih.2
  | typ _ _ ih1 ih2 => exact ⟨.typ ih1.1 ih2.1, rfl⟩
  | all _ _ ih1 ih2 =>
      refine ⟨.all ih1.1 ih2.1, ?_⟩
      have hbare : ∀ {s0} (Γ0 : Ctx s0) (S0 : Ty s0), (Γ0.cons S0 false).bare = liftCoerced Γ0.bare :=
        fun _ _ => funext (fun x => by cases x <;> rfl)
      have hp2 := ih2.1.prodValid
      rw [hbare] at hp2
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, ProdSpine, ProdPair, ih1.1.prodValid, hp2]
  | mu _ hok hm hc =>
      refine ⟨.mu hok hc, ?_⟩
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, ProdSpine, ProdPair] at hm ⊢ <;> exact hm
  | upFree hP => exact ⟨.up hP, rfl⟩
  | downFree hP => exact ⟨.down hP, rfl⟩
  | downPure hp hP =>
      refine ⟨.down hP, ?_⟩
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, ProdSpine, ProdPair, hp]
  | boxDownPure hp hP _ ih =>
      refine ⟨.boxDown hP ih.1, ?_⟩
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, SubMode.underPair, ProdSpine, ProdPair] at ih ⊢ <;> exact ⟨hp, ih.2⟩
  | boxDownFree hP _ ih => exact ⟨.boxDown hP ih.1, rfl⟩
  | convSelF hp hP =>
      refine ⟨.convSelF hP, ?_⟩
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, ProdSpine, ProdPair, hp]
  | convSelB hp hP =>
      refine ⟨.convSelB hP, ?_⟩
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, ProdSpine, ProdPair, hp]
  | convSnglF hp hP =>
      refine ⟨.convSnglF hP, ?_⟩
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, ProdSpine, ProdPair, hp]
  | convSnglB hp hP =>
      refine ⟨.convSnglB hP, ?_⟩
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, ProdSpine, ProdPair, hp]
  | cvar heq hor hne =>
      refine ⟨.cvar heq hor, ?_⟩
      cases ‹SubMode› with
      | free => rfl
      | spine => exact absurd rfl hne
      | pair => rfl
  | fix _ hor ih =>
      refine ⟨.fix ih.2 ih.1 hor, ?_⟩
      cases ‹SubMode› <;> simp [SubFix.elabCo, modeGuard, ProdSpine, ProdPair] at ih ⊢ <;> exact ih.2

/-- Source-level smart constructor for `SubFix.mu`: lifts any `SubFix` derivation under `Γ, z : ⊤`
whose elaborated coercion does not reference `z` as a path root. -/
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
    ∃ c, CoTy Γ Φ o c S T ∧ modeGuard m Γ.bare c = true :=
  ⟨h.elabCo, h.elabCo_typed⟩

end CoPDotFix

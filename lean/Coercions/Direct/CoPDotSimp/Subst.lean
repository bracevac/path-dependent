import Coercions.Direct.CoPDotSimp.Core

/-!
# CoPDotSimp Subst: guard lemmas, `AliasEq`/`TyEq` inversion, and `CoTy` substitution laws

Covers:
1. Productivity guard lemmas (`PureK`, `ProdSpine`, `ProdPair`, `ProdValid`) under monotonicity,
   `append`, `rename`, `psubst` (with `VarOnly`), `crename`, `csubstCo`, `subst0`, and `CoSub`.
2. `AliasStep` / `AliasStar` / `AliasEq` / `TyEq` / `Ctx.Defs` transport under `Rename` and
   bare-preserving `PathSubst`, `TyEq.of_repl`, `TyEq.substPath_of_aliasEq`, and constructor
   inversion for `TyEq`.
3. `CoTy` structural laws: `subj_mono`, `append`, `path?_of_typed`, `rename`, `psubst`,
   `crename`, `csubstCo`, `subst0`, and `CoSub` (`csubst`).
-/

namespace CoPDotSimp

open Paths.FCdot (Kind Sig BVar Rename Label Path PathSubst)
open CoPDotFix (Ty Dec Repl ReplDec)

/-! ## 1. Auxiliary path/rename/subst lemmas -/

theorem Path.ext_rename (p : Path s1) (ρ : Rename s1 s2) : ∀ (bs : List Label),
    (p.ext bs).rename ρ = (p.rename ρ).ext bs
  | [] => rfl
  | _ :: bs => by simp only [Path.ext, Path.ext_rename (p.sel _) ρ bs]; rfl

theorem Path.ext_subst (p : Path s1) (σ : PathSubst s1 s2) : ∀ (bs : List Label),
    (p.ext bs).subst σ = (p.subst σ).ext bs
  | [] => rfl
  | _ :: bs => by simp only [Path.ext, Path.ext_subst (p.sel _) σ bs]; rfl

theorem Path.weaken_rename (p : Path s1) (ρ : Rename s1 s2) :
    (p.weaken : Path (s1,x)).rename ρ.lift = (p.rename ρ).weaken := by
  simp only [Path.weaken, Path.rename_comp]
  have h : (Rename.succ (k := .var)).comp ρ.lift = ρ.comp (Rename.succ (k := .var)) := by
    cases ρ; exact congrArg Rename.mk (by funext k v; rfl)
  rw [h]

theorem Path.weaken_subst (p : Path s1) (σ : PathSubst s1 s2) :
    (p.weaken : Path (s1,x)).subst σ.lift = (p.subst σ).weaken := by
  rw [Path.weaken, ← Path.subst_ofRename, Path.subst_subst,
    Path.weaken, ← Path.subst_ofRename, Path.subst_subst]
  congr 1; cases σ
  exact congrArg PathSubst.mk (by funext x; exact (Path.subst_ofRename _ _).symm)

theorem Ty.weaken_rename (T : Ty s1) (ρ : Rename s1 s2) :
    T.weaken.rename ρ.lift = (T.rename ρ).weaken := by
  simp only [Ty.weaken, Ty.rename_rename]
  have h : (Rename.succ (k := .var)).comp ρ.lift = ρ.comp (Rename.succ (k := .var)) := by
    cases ρ; exact congrArg Rename.mk (by funext k v; rfl)
  rw [h]

theorem Ty.weaken_subst (T : Ty s1) (σ : PathSubst s1 s2) :
    T.weaken.subst σ.lift = (T.subst σ).weaken := by
  rw [Ty.weaken, ← Ty.subst_ofRename, Ty.subst_subst,
    Ty.weaken, ← Ty.subst_ofRename, Ty.subst_subst]
  congr 1; cases σ
  exact congrArg PathSubst.mk (by funext x; exact (Path.subst_ofRename _ _).symm)

theorem Ty.substPath_rename (T : Ty (s1,x)) (p : Path s1) (ρ : Rename s1 s2) :
    (T.substPath p).rename ρ = (T.rename ρ.lift).substPath (p.rename ρ) := by
  rw [← Ty.subst_ofRename, Ty.substPath_subst, PathSubst.lift_ofRename,
    Ty.subst_ofRename, Path.subst_ofRename]

theorem CoEnv.weaken_rename (Φ : CoEnv s1 n) (ρ : Rename s1 s2) :
    Φ.weaken.rename ρ.lift = (Φ.rename ρ).weaken := by
  funext i
  simp only [CoEnv.weaken, CoEnv.rename]
  rcases Φ i with ⟨o, S, T⟩
  refine Prod.ext ?_ (Prod.ext (Ty.weaken_rename S ρ) (Ty.weaken_rename T ρ))
  cases o with
  | none => rfl
  | some p => exact congrArg some (Path.weaken_rename p ρ)

theorem CoEnv.weaken_psubst (Φ : CoEnv s1 n) (σ : PathSubst s1 s2) :
    Φ.weaken.psubst σ.lift = (Φ.psubst σ).weaken := by
  funext i
  simp only [CoEnv.weaken, CoEnv.rename, CoEnv.psubst]
  rcases Φ i with ⟨o, S, T⟩
  refine Prod.ext ?_ (Prod.ext (Ty.weaken_subst S σ) (Ty.weaken_subst T σ))
  cases o with
  | none => rfl
  | some p => exact congrArg some (Path.weaken_subst p σ)

theorem CoEnv.cons_rename (Φ : CoEnv s1 n) (o : Option (Path s1)) (S T : Ty s1) (ρ : Rename s1 s2) :
    (Φ.cons (o, S, T)).rename ρ = (Φ.rename ρ).cons (o.map (·.rename ρ), S.rename ρ, T.rename ρ) := by
  funext i; exact Fin.cases rfl (fun _ => rfl) i

theorem CoEnv.cons_psubst (Φ : CoEnv s1 n) (o : Option (Path s1)) (S T : Ty s1) (σ : PathSubst s1 s2) :
    (Φ.cons (o, S, T)).psubst σ = (Φ.psubst σ).cons (o.map (·.subst σ), S.subst σ, T.subst σ) := by
  funext i; exact Fin.cases rfl (fun _ => rfl) i

theorem CoEnv.empty_weaken_eq (s : Sig) :
    (CoEnv.empty (s := s)).weaken = CoEnv.empty := funext (fun i => Fin.elim0 i)

theorem CoEnv.empty_rename_eq (ρ : Rename s1 s2) :
    (CoEnv.empty (s := s1)).rename ρ = CoEnv.empty := funext (fun i => Fin.elim0 i)

theorem CoEnv.empty_psubst_eq (σ : PathSubst s1 s2) :
    (CoEnv.empty (s := s1)).psubst σ = CoEnv.empty := funext (fun i => Fin.elim0 i)

/-! ## 2. `Repl` under `Rename` and `PathSubst` -/

mutual

def replRename {s1 s2 : Sig} {p q : Path s1} {T1 T2 : Ty s1}
    (h : Repl p q T1 T2) (ρ : Rename s1 s2) : Repl (p.rename ρ) (q.rename ρ) (T1.rename ρ) (T2.rename ρ) :=
  match h with
  | .rrcd hd => .rrcd (replDecRename hd ρ)
  | .rand1 h1 => .rand1 (replRename h1 ρ)
  | .rand2 h1 => .rand2 (replRename h1 ρ)
  | .ror1 h1 => .ror1 (replRename h1 ρ)
  | .ror2 h1 => .ror2 (replRename h1 ρ)
  | .rpath (bs := bs) => by
      simp only [Ty.rename, Path.ext_rename]
      exact .rpath
  | .rbnd h1 => by
      have h' := replRename h1 ρ.lift
      rw [Path.weaken_rename, Path.weaken_rename] at h'
      exact .rbnd h'
  | .rall1 h1 => .rall1 (replRename h1 ρ)
  | .rall2 h1 => by
      have h' := replRename h1 ρ.lift
      rw [Path.weaken_rename, Path.weaken_rename] at h'
      exact .rall2 h'
  | .rsngl (bs := bs) => by
      simp only [Ty.rename, Path.ext_rename]
      exact .rsngl

def replDecRename {s1 s2 : Sig} {p q : Path s1} {D1 D2 : Dec s1}
    (h : ReplDec p q D1 D2) (ρ : Rename s1 s2) : ReplDec (p.rename ρ) (q.rename ρ) (D1.rename ρ) (D2.rename ρ) :=
  match h with
  | .rdtyp1 h1 => .rdtyp1 (replRename h1 ρ)
  | .rdtyp2 h1 => .rdtyp2 (replRename h1 ρ)
  | .rdtrm h1 => .rdtrm (replRename h1 ρ)

end

mutual

def replSubst {s1 s2 : Sig} {p q : Path s1} {T1 T2 : Ty s1}
    (h : Repl p q T1 T2) (σ : PathSubst s1 s2) : Repl (p.subst σ) (q.subst σ) (T1.subst σ) (T2.subst σ) :=
  match h with
  | .rrcd hd => .rrcd (replDecSubst hd σ)
  | .rand1 h1 => .rand1 (replSubst h1 σ)
  | .rand2 h1 => .rand2 (replSubst h1 σ)
  | .ror1 h1 => .ror1 (replSubst h1 σ)
  | .ror2 h1 => .ror2 (replSubst h1 σ)
  | .rpath (bs := bs) => by
      simp only [Ty.subst, Path.ext_subst]
      exact .rpath
  | .rbnd h1 => by
      have h' := replSubst h1 σ.lift
      rw [Path.weaken_subst, Path.weaken_subst] at h'
      exact .rbnd h'
  | .rall1 h1 => .rall1 (replSubst h1 σ)
  | .rall2 h1 => by
      have h' := replSubst h1 σ.lift
      rw [Path.weaken_subst, Path.weaken_subst] at h'
      exact .rall2 h'
  | .rsngl (bs := bs) => by
      simp only [Ty.subst, Path.ext_subst]
      exact .rsngl

def replDecSubst {s1 s2 : Sig} {p q : Path s1} {D1 D2 : Dec s1}
    (h : ReplDec p q D1 D2) (σ : PathSubst s1 s2) : ReplDec (p.subst σ) (q.subst σ) (D1.subst σ) (D2.subst σ) :=
  match h with
  | .rdtyp1 h1 => .rdtyp1 (replSubst h1 σ)
  | .rdtyp2 h1 => .rdtyp2 (replSubst h1 σ)
  | .rdtrm h1 => .rdtrm (replSubst h1 σ)

end

/-! ## 3. `Co`/`Elem` renaming, substitution, and guard lemmas -/

def VarOnly (ok : BVar s1 .var → Bool) (σ : PathSubst s1 s2) : Prop :=
  ∀ x, ok x = true → ∃ y, σ.var x = .var y

theorem VarOnly.lift {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2}
    (h : VarOnly ok σ) : VarOnly (liftAllow ok) σ.lift := by
  intro x hok
  cases x with
  | here => exact ⟨.here, rfl⟩
  | there y =>
      obtain ⟨z, hz⟩ := h y hok
      refine ⟨.there z, ?_⟩
      change (σ.var y).weaken = .var (.there z)
      rw [hz]; rfl

theorem VarOnly.one (p : Path s) : VarOnly blockHere (PathSubst.one p) := by
  intro x hok
  cases x with
  | here => cases hok
  | there y => exact ⟨y, rfl⟩

theorem Co.rename_append (c d : Co s1 n) (ρ : Rename s1 s2) :
    (c.append d).rename ρ = (c.rename ρ).append (d.rename ρ) := by
  cases d with
  | id | var _ | both _ _ | distBoth _ _ | fldI _ _ _ | sngl _ _ => rfl
  | snoc d e => simp only [Co.append, Co.rename, Co.rename_append c d ρ]

theorem Co.psubst_append (c d : Co s1 n) (σ : PathSubst s1 s2) :
    (c.append d).psubst σ = (c.psubst σ).append (d.psubst σ) := by
  cases d with
  | id | both _ _ | distBoth _ _ | fldI _ _ _ | sngl _ _ => rfl
  | var x =>
      simp only [Co.append, Co.psubst]
      suffices ∀ p : Path s2, Co.ofPath p = (c.psubst σ).append (Co.ofPath p) from this (σ.var x)
      intro p
      induction p with
      | var _ => rfl
      | sel p a ih => simp only [Co.ofPath, Co.append, ← ih]
  | snoc d e => simp only [Co.append, Co.psubst, Co.psubst_append c d σ]

theorem Co.crename_append (c d : Co s n1) (f : Fin n1 → Fin n2) :
    (c.append d).crename f = (c.crename f).append (d.crename f) := by
  cases d with
  | id | var _ | both _ _ | distBoth _ _ | fldI _ _ _ | sngl _ _ => rfl
  | snoc d e => simp only [Co.append, Co.crename, Co.crename_append c d f]

theorem Co.csubstCo_append (c d : Co s n1) (f : Fin n1 → Co s n2) :
    (c.append d).csubstCo f = (c.csubstCo f).append (d.csubstCo f) := by
  cases d with
  | id | var _ | both _ _ | distBoth _ _ | fldI _ _ _ | sngl _ _ => rfl
  | snoc d e =>
      cases e with
      | cvar i => simp only [Co.append, Co.csubstCo, Co.csubstCo_append c d f, Co.append_assoc]
      | _ => simp only [Co.append, Co.csubstCo, Co.csubstCo_append c d f]

mutual

theorem Co.rename_crename : ∀ (c : Co s1 n1) (ρ : Rename s1 s2) (f : Fin n1 → Fin n2),
    (c.rename ρ).crename f = (c.crename f).rename ρ
  | .id, _, _ | .var _, _, _ => rfl
  | .both c1 c2, ρ, f | .distBoth c1 c2, ρ, f | .sngl c1 c2, ρ, f => by
      simp only [Co.rename, Co.crename, Co.rename_crename c1 ρ f, Co.rename_crename c2 ρ f]
  | .fldI _ _ Q, ρ, f => by simp only [Co.rename, Co.crename, Co.rename_crename Q ρ f]
  | .snoc c e, ρ, f => by
      simp only [Co.rename, Co.crename, Co.rename_crename c ρ f, Elem.rename_crename e ρ f]

theorem Elem.rename_crename : ∀ (e : Elem s1 n1) (ρ : Rename s1 s2) (f : Fin n1 → Fin n2),
    (e.rename ρ).crename f = (e.crename f).rename ρ
  | .top, _, _ | .bot, _, _ | .unfold, _, _ | .unfoldFree, _, _ | .fold, _, _
  | .andL, _, _ | .andR, _, _ | .inl, _, _ | .inr, _, _ | .distL, _, _
  | .prj _, _, _ | .outC _, _, _ | .cvar _, _, _ => rfl
  | .pair c d, ρ, f | .case c d, ρ, f | .typ _ c d, ρ, f | .dn _ c d, ρ, f => by
      simp only [Elem.rename, Elem.crename, Co.rename_crename c ρ f, Co.rename_crename d ρ f]
  | .fld _ c, ρ, f | .selS _ c, ρ, f | .up _ c, ρ, f | .inC _ c, ρ, f | .conv c, ρ, f => by
      simp only [Elem.rename, Elem.crename, Co.rename_crename c ρ f]
  | .all c d, ρ, f => by
      simp only [Elem.rename, Elem.crename, Co.rename_crename c ρ f, Co.rename_crename d ρ.lift f]
  | .mu c, ρ, f => by
      simp only [Elem.rename, Elem.crename, Co.rename_crename c ρ.lift f]
  | .fix body, ρ, f => by
      simp only [Elem.rename, Elem.crename, Co.rename_crename body ρ _]

end

theorem Co.weaken_cweaken (c : Co s n) : c.weaken.cweaken = c.cweaken.weaken :=
  Co.rename_crename c Rename.succ Fin.succ

mutual

theorem PureK_mono : ∀ {s n} {b1 b2 : BVar s .var → Bool},
    (∀ x, b1 x = true → b2 x = true) → (c : Co s n) → PureK b1 c = true → PureK b2 c = true
  | _, _, _, _, _, .id, _ => rfl
  | _, _, _, _, hb, .var x, h => hb x h
  | _, _, _, _, hb, .both c1 c2, h | _, _, _, _, hb, .sngl c1 c2, h => by
      simp only [PureK, Bool.and_eq_true] at h ⊢
      exact ⟨PureK_mono hb c1 h.1, PureK_mono hb c2 h.2⟩
  | _, _, _, _, _, .distBoth _ _, h => by cases h
  | _, _, _, _, hb, .fldI _ _ Q, h => PureK_mono hb Q h
  | _, _, _, _, hb, .snoc c e, h => by
      simp only [PureK, Bool.and_eq_true] at h ⊢
      exact ⟨PureK_mono hb c h.1, PureKElem_mono hb e h.2⟩

theorem PureKElem_mono : ∀ {s n} {b1 b2 : BVar s .var → Bool},
    (∀ x, b1 x = true → b2 x = true) → (e : Elem s n) → PureKElem b1 e = true → PureKElem b2 e = true
  | _, _, _, _, _, .top, _ | _, _, _, _, _, .bot, _ | _, _, _, _, _, .unfold, _
  | _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, .fold, _ | _, _, _, _, _, .andL, _
  | _, _, _, _, _, .andR, _ | _, _, _, _, _, .inl, _ | _, _, _, _, _, .inr, _
  | _, _, _, _, _, .prj _, _ | _, _, _, _, _, .outC _, _ => rfl
  | _, _, _, _, _, .distL, h | _, _, _, _, _, .typ _ _ _, h
  | _, _, _, _, _, .cvar _, h | _, _, _, _, _, .fix _, h => by cases h
  | _, _, _, _, hb, .pair c d, h | _, _, _, _, hb, .case c d, h | _, _, _, _, hb, .dn _ c d, h => by
      simp only [PureKElem, Bool.and_eq_true] at h ⊢
      exact ⟨PureK_mono hb c h.1, PureK_mono hb d h.2⟩
  | _, _, _, _, hb, .fld _ c, h | _, _, _, _, hb, .selS _ c, h | _, _, _, _, hb, .up _ c, h
  | _, _, _, _, hb, .inC _ c, h | _, _, _, _, hb, .conv c, h => PureK_mono hb c h
  | _, _, _, _, hb, .all c d, h => by
      simp only [PureKElem, Bool.and_eq_true] at h ⊢
      refine ⟨PureK_mono hb c h.1, PureK_mono (fun x hx => ?_) d h.2⟩
      cases x with | here => cases hx | there y => exact hb y hx
  | _, _, _, _, hb, .mu c, h =>
      PureK_mono (fun x hx => by cases x with | here => cases hx | there y => exact hb y hx) c h

end

mutual

theorem ProdSpine_mono : ∀ {s n} {b1 b2 : BVar s .var → Bool},
    (∀ x, b1 x = true → b2 x = true) → (c : Co s n) → ProdSpine b1 c = true → ProdSpine b2 c = true
  | _, _, _, _, _, .id, _ => rfl
  | _, _, _, _, _, .var _, h | _, _, _, _, _, .both _ _, h | _, _, _, _, _, .distBoth _ _, h
  | _, _, _, _, _, .fldI _ _ _, h | _, _, _, _, _, .sngl _ _, h => by cases h
  | _, _, _, _, hb, .snoc c e, h => by
      simp only [ProdSpine, Bool.and_eq_true] at h ⊢
      exact ⟨ProdSpine_mono hb c h.1, ProdSpineElem_mono hb e h.2⟩

theorem ProdSpineElem_mono : ∀ {s n} {b1 b2 : BVar s .var → Bool},
    (∀ x, b1 x = true → b2 x = true) → (e : Elem s n) → ProdSpineElem b1 e = true → ProdSpineElem b2 e = true
  | _, _, _, _, _, .top, _ | _, _, _, _, _, .bot, _ | _, _, _, _, _, .unfold, _
  | _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, .fold, _ | _, _, _, _, _, .inl, _
  | _, _, _, _, _, .inr, _ => rfl
  | _, _, _, _, _, .cvar _, h | _, _, _, _, _, .andL, h | _, _, _, _, _, .andR, h
  | _, _, _, _, _, .case _ _, h | _, _, _, _, _, .distL, h | _, _, _, _, _, .prj _, h
  | _, _, _, _, _, .selS _ _, h | _, _, _, _, _, .typ _ _ _, h | _, _, _, _, _, .up _ _, h
  | _, _, _, _, _, .outC _, h => by cases h
  | _, _, _, _, hb, .pair c d, h => by
      simp only [ProdSpineElem, Bool.and_eq_true] at h ⊢
      exact ⟨ProdPair_mono hb c h.1, ProdPair_mono hb d h.2⟩
  | _, _, _, _, hb, .fld _ c, h | _, _, _, _, hb, .inC _ c, h => ProdPair_mono hb c h
  | _, _, _, _, hb, .all c d, h => by
      simp only [ProdSpineElem, Bool.and_eq_true] at h ⊢
      refine ⟨ProdValid_mono hb c h.1, ProdValid_mono (fun x hx => ?_) d h.2⟩
      cases x with | here => cases hx | there y => exact hb y hx
  | _, _, _, _, hb, .mu c, h =>
      ProdSpine_mono (fun x hx => by cases x with | here => cases hx | there y => exact hb y hx) c h
  | _, _, _, _, hb, .dn _ k d, h => by
      simp only [ProdSpineElem, Bool.and_eq_true] at h ⊢
      exact ⟨PureK_mono hb k h.1, ProdPair_mono hb d h.2⟩
  | _, _, _, _, hb, .conv k, h => PureK_mono hb k h
  | _, _, _, _, hb, .fix body, h => ProdSpine_mono hb body h

theorem ProdPair_mono : ∀ {s n} {b1 b2 : BVar s .var → Bool},
    (∀ x, b1 x = true → b2 x = true) → (c : Co s n) → ProdPair b1 c = true → ProdPair b2 c = true
  | _, _, _, _, _, .id, _ => rfl
  | _, _, _, _, _, .var _, h | _, _, _, _, _, .both _ _, h | _, _, _, _, _, .distBoth _ _, h
  | _, _, _, _, _, .fldI _ _ _, h | _, _, _, _, _, .sngl _ _, h => by cases h
  | _, _, _, _, hb, .snoc c e, h => by
      simp only [ProdPair, Bool.and_eq_true] at h ⊢
      exact ⟨ProdPair_mono hb c h.1, ProdPairElem_mono hb e h.2⟩

theorem ProdPairElem_mono : ∀ {s n} {b1 b2 : BVar s .var → Bool},
    (∀ x, b1 x = true → b2 x = true) → (e : Elem s n) → ProdPairElem b1 e = true → ProdPairElem b2 e = true
  | _, _, _, _, _, .top, _ | _, _, _, _, _, .bot, _ | _, _, _, _, _, .unfold, _
  | _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, .fold, _ | _, _, _, _, _, .inl, _
  | _, _, _, _, _, .inr, _ | _, _, _, _, _, .cvar _, _ => rfl
  | _, _, _, _, _, .andL, h | _, _, _, _, _, .andR, h | _, _, _, _, _, .case _ _, h
  | _, _, _, _, _, .distL, h | _, _, _, _, _, .prj _, h | _, _, _, _, _, .selS _ _, h
  | _, _, _, _, _, .typ _ _ _, h | _, _, _, _, _, .up _ _, h | _, _, _, _, _, .outC _, h => by cases h
  | _, _, _, _, hb, .pair c d, h => by
      simp only [ProdPairElem, Bool.and_eq_true] at h ⊢
      exact ⟨ProdPair_mono hb c h.1, ProdPair_mono hb d h.2⟩
  | _, _, _, _, hb, .fld _ c, h | _, _, _, _, hb, .inC _ c, h => ProdPair_mono hb c h
  | _, _, _, _, hb, .all c d, h => by
      simp only [ProdPairElem, Bool.and_eq_true] at h ⊢
      refine ⟨ProdValid_mono hb c h.1, ProdValid_mono (fun x hx => ?_) d h.2⟩
      cases x with | here => cases hx | there y => exact hb y hx
  | _, _, _, _, hb, .mu c, h =>
      ProdPair_mono (fun x hx => by cases x with | here => cases hx | there y => exact hb y hx) c h
  | _, _, _, _, hb, .dn _ k d, h => by
      simp only [ProdPairElem, Bool.and_eq_true] at h ⊢
      exact ⟨PureK_mono hb k h.1, ProdPair_mono hb d h.2⟩
  | _, _, _, _, hb, .conv k, h => PureK_mono hb k h
  | _, _, _, _, hb, .fix body, h => ProdSpine_mono hb body h

theorem ProdValid_mono : ∀ {s n} {b1 b2 : BVar s .var → Bool},
    (∀ x, b1 x = true → b2 x = true) → (c : Co s n) → ProdValid b1 c = true → ProdValid b2 c = true
  | _, _, _, _, _, .id, _ | _, _, _, _, _, .var _, _ => rfl
  | _, _, _, _, hb, .both c1 c2, h | _, _, _, _, hb, .distBoth c1 c2, h
  | _, _, _, _, hb, .sngl c1 c2, h => by
      simp only [ProdValid, Bool.and_eq_true] at h ⊢
      exact ⟨ProdValid_mono hb c1 h.1, ProdValid_mono hb c2 h.2⟩
  | _, _, _, _, hb, .fldI _ _ Q, h => ProdValid_mono hb Q h
  | _, _, _, _, hb, .snoc c e, h => by
      simp only [ProdValid, Bool.and_eq_true] at h ⊢
      exact ⟨ProdValid_mono hb c h.1, ProdValidElem_mono hb e h.2⟩

theorem ProdValidElem_mono : ∀ {s n} {b1 b2 : BVar s .var → Bool},
    (∀ x, b1 x = true → b2 x = true) → (e : Elem s n) → ProdValidElem b1 e = true → ProdValidElem b2 e = true
  | _, _, _, _, _, .top, _ | _, _, _, _, _, .bot, _ | _, _, _, _, _, .unfold, _
  | _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, .fold, _ | _, _, _, _, _, .andL, _
  | _, _, _, _, _, .andR, _ | _, _, _, _, _, .inl, _ | _, _, _, _, _, .inr, _
  | _, _, _, _, _, .distL, _ | _, _, _, _, _, .prj _, _
  | _, _, _, _, _, .outC _, _ | _, _, _, _, _, .cvar _, _ => rfl
  | _, _, _, _, hb, .pair c d, h | _, _, _, _, hb, .case c d, h
  | _, _, _, _, hb, .typ _ c d, h | _, _, _, _, hb, .dn _ c d, h => by
      simp only [ProdValidElem, Bool.and_eq_true] at h ⊢
      exact ⟨ProdValid_mono hb c h.1, ProdValid_mono hb d h.2⟩
  | _, _, _, _, hb, .fld _ c, h | _, _, _, _, hb, .selS _ c, h | _, _, _, _, hb, .up _ c, h
  | _, _, _, _, hb, .inC _ c, h | _, _, _, _, hb, .conv c, h => ProdValid_mono hb c h
  | _, _, _, _, hb, .all c d, h => by
      simp only [ProdValidElem, Bool.and_eq_true] at h ⊢
      refine ⟨ProdValid_mono hb c h.1, ProdValid_mono (fun x hx => ?_) d h.2⟩
      cases x with | here => cases hx | there y => exact hb y hx
  | _, _, _, _, hb, .mu c, h =>
      ProdValid_mono (fun x hx => by cases x with | here => cases hx | there y => exact hb y hx) c h
  | _, _, _, _, hb, .fix body, h => ProdSpine_mono hb body h

end

mutual

theorem PureK_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {ρ : Rename s1 s2}, (∀ x, b1 x = true → b2 (ρ.var x) = true) →
    (c : Co s1 n) → PureK b1 c = true → PureK b2 (c.rename ρ) = true
  | _, _, _, _, _, _, _, .id, _ => rfl
  | _, _, _, _, _, _, hb, .var x, h => hb x h
  | _, _, _, _, _, _, hb, .both c1 c2, h | _, _, _, _, _, _, hb, .sngl c1 c2, h => by
      simp only [Co.rename, PureK, Bool.and_eq_true] at h ⊢
      exact ⟨PureK_rename hb c1 h.1, PureK_rename hb c2 h.2⟩
  | _, _, _, _, _, _, _, .distBoth _ _, h => by cases h
  | _, _, _, _, _, _, hb, .fldI _ _ Q, h => PureK_rename hb Q h
  | _, _, _, _, _, _, hb, .snoc c e, h => by
      simp only [Co.rename, PureK, Bool.and_eq_true] at h ⊢
      exact ⟨PureK_rename hb c h.1, PureKElem_rename hb e h.2⟩

theorem PureKElem_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {ρ : Rename s1 s2}, (∀ x, b1 x = true → b2 (ρ.var x) = true) →
    (e : Elem s1 n) → PureKElem b1 e = true → PureKElem b2 (e.rename ρ) = true
  | _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, .bot, _ | _, _, _, _, _, _, _, .unfold, _
  | _, _, _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, _, _, .fold, _ | _, _, _, _, _, _, _, .andL, _
  | _, _, _, _, _, _, _, .andR, _ | _, _, _, _, _, _, _, .inl, _ | _, _, _, _, _, _, _, .inr, _
  | _, _, _, _, _, _, _, .prj _, _ | _, _, _, _, _, _, _, .outC _, _ => rfl
  | _, _, _, _, _, _, _, .distL, h | _, _, _, _, _, _, _, .typ _ _ _, h
  | _, _, _, _, _, _, _, .cvar _, h | _, _, _, _, _, _, _, .fix _, h => by cases h
  | _, _, _, _, _, _, hb, .pair c d, h | _, _, _, _, _, _, hb, .case c d, h
  | _, _, _, _, _, _, hb, .dn _ c d, h => by
      simp only [Elem.rename, PureKElem, Bool.and_eq_true] at h ⊢
      exact ⟨PureK_rename hb c h.1, PureK_rename hb d h.2⟩
  | _, _, _, _, _, _, hb, .fld _ c, h | _, _, _, _, _, _, hb, .selS _ c, h | _, _, _, _, _, _, hb, .up _ c, h
  | _, _, _, _, _, _, hb, .inC _ c, h | _, _, _, _, _, _, hb, .conv c, h => PureK_rename hb c h
  | _, _, _, _, _, _, hb, .all c d, h => by
      simp only [Elem.rename, PureKElem, Bool.and_eq_true] at h ⊢
      refine ⟨PureK_rename hb c h.1, PureK_rename (fun x hx => ?_) d h.2⟩
      cases x with | here => cases hx | there y => exact hb y hx
  | _, _, _, _, _, _, hb, .mu c, h =>
      PureK_rename (fun x hx => by cases x with | here => cases hx | there y => exact hb y hx) c h

end

mutual

theorem ProdSpine_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {ρ : Rename s1 s2}, (∀ x, b1 x = true → b2 (ρ.var x) = true) →
    (c : Co s1 n) → ProdSpine b1 c = true → ProdSpine b2 (c.rename ρ) = true
  | _, _, _, _, _, _, _, .id, _ => rfl
  | _, _, _, _, _, _, _, .var _, h | _, _, _, _, _, _, _, .both _ _, h
  | _, _, _, _, _, _, _, .distBoth _ _, h | _, _, _, _, _, _, _, .fldI _ _ _, h
  | _, _, _, _, _, _, _, .sngl _ _, h => by cases h
  | _, _, _, _, _, _, hb, .snoc c e, h => by
      simp only [Co.rename, ProdSpine, Bool.and_eq_true] at h ⊢
      exact ⟨ProdSpine_rename hb c h.1, ProdSpineElem_rename hb e h.2⟩

theorem ProdSpineElem_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {ρ : Rename s1 s2}, (∀ x, b1 x = true → b2 (ρ.var x) = true) →
    (e : Elem s1 n) → ProdSpineElem b1 e = true → ProdSpineElem b2 (e.rename ρ) = true
  | _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, .bot, _ | _, _, _, _, _, _, _, .unfold, _
  | _, _, _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, _, _, .fold, _ | _, _, _, _, _, _, _, .inl, _
  | _, _, _, _, _, _, _, .inr, _ => rfl
  | _, _, _, _, _, _, _, .cvar _, h | _, _, _, _, _, _, _, .andL, h | _, _, _, _, _, _, _, .andR, h
  | _, _, _, _, _, _, _, .case _ _, h | _, _, _, _, _, _, _, .distL, h | _, _, _, _, _, _, _, .prj _, h
  | _, _, _, _, _, _, _, .selS _ _, h | _, _, _, _, _, _, _, .typ _ _ _, h | _, _, _, _, _, _, _, .up _ _, h
  | _, _, _, _, _, _, _, .outC _, h => by cases h
  | _, _, _, _, _, _, hb, .pair c d, h => by
      simp only [Elem.rename, ProdSpineElem, Bool.and_eq_true] at h ⊢
      exact ⟨ProdPair_rename hb c h.1, ProdPair_rename hb d h.2⟩
  | _, _, _, _, _, _, hb, .fld _ c, h | _, _, _, _, _, _, hb, .inC _ c, h => ProdPair_rename hb c h
  | _, _, _, _, _, _, hb, .all c d, h => by
      simp only [Elem.rename, ProdSpineElem, Bool.and_eq_true] at h ⊢
      refine ⟨ProdValid_rename hb c h.1, ProdValid_rename (fun x hx => ?_) d h.2⟩
      cases x with | here => cases hx | there y => exact hb y hx
  | _, _, _, _, _, _, hb, .mu c, h =>
      ProdSpine_rename (fun x hx => by cases x with | here => cases hx | there y => exact hb y hx) c h
  | _, _, _, _, _, _, hb, .dn _ k d, h => by
      simp only [Elem.rename, ProdSpineElem, Bool.and_eq_true] at h ⊢
      exact ⟨PureK_rename hb k h.1, ProdPair_rename hb d h.2⟩
  | _, _, _, _, _, _, hb, .conv k, h => PureK_rename hb k h
  | _, _, _, _, _, _, hb, .fix body, h => ProdSpine_rename hb body h

theorem ProdPair_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {ρ : Rename s1 s2}, (∀ x, b1 x = true → b2 (ρ.var x) = true) →
    (c : Co s1 n) → ProdPair b1 c = true → ProdPair b2 (c.rename ρ) = true
  | _, _, _, _, _, _, _, .id, _ => rfl
  | _, _, _, _, _, _, _, .var _, h | _, _, _, _, _, _, _, .both _ _, h
  | _, _, _, _, _, _, _, .distBoth _ _, h | _, _, _, _, _, _, _, .fldI _ _ _, h
  | _, _, _, _, _, _, _, .sngl _ _, h => by cases h
  | _, _, _, _, _, _, hb, .snoc c e, h => by
      simp only [Co.rename, ProdPair, Bool.and_eq_true] at h ⊢
      exact ⟨ProdPair_rename hb c h.1, ProdPairElem_rename hb e h.2⟩

theorem ProdPairElem_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {ρ : Rename s1 s2}, (∀ x, b1 x = true → b2 (ρ.var x) = true) →
    (e : Elem s1 n) → ProdPairElem b1 e = true → ProdPairElem b2 (e.rename ρ) = true
  | _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, .bot, _ | _, _, _, _, _, _, _, .unfold, _
  | _, _, _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, _, _, .fold, _ | _, _, _, _, _, _, _, .inl, _
  | _, _, _, _, _, _, _, .inr, _ | _, _, _, _, _, _, _, .cvar _, _ => rfl
  | _, _, _, _, _, _, _, .andL, h | _, _, _, _, _, _, _, .andR, h | _, _, _, _, _, _, _, .case _ _, h
  | _, _, _, _, _, _, _, .distL, h | _, _, _, _, _, _, _, .prj _, h | _, _, _, _, _, _, _, .selS _ _, h
  | _, _, _, _, _, _, _, .typ _ _ _, h | _, _, _, _, _, _, _, .up _ _, h | _, _, _, _, _, _, _, .outC _, h => by cases h
  | _, _, _, _, _, _, hb, .pair c d, h => by
      simp only [Elem.rename, ProdPairElem, Bool.and_eq_true] at h ⊢
      exact ⟨ProdPair_rename hb c h.1, ProdPair_rename hb d h.2⟩
  | _, _, _, _, _, _, hb, .fld _ c, h | _, _, _, _, _, _, hb, .inC _ c, h => ProdPair_rename hb c h
  | _, _, _, _, _, _, hb, .all c d, h => by
      simp only [Elem.rename, ProdPairElem, Bool.and_eq_true] at h ⊢
      refine ⟨ProdValid_rename hb c h.1, ProdValid_rename (fun x hx => ?_) d h.2⟩
      cases x with | here => cases hx | there y => exact hb y hx
  | _, _, _, _, _, _, hb, .mu c, h =>
      ProdPair_rename (fun x hx => by cases x with | here => cases hx | there y => exact hb y hx) c h
  | _, _, _, _, _, _, hb, .dn _ k d, h => by
      simp only [Elem.rename, ProdPairElem, Bool.and_eq_true] at h ⊢
      exact ⟨PureK_rename hb k h.1, ProdPair_rename hb d h.2⟩
  | _, _, _, _, _, _, hb, .conv k, h => PureK_rename hb k h
  | _, _, _, _, _, _, hb, .fix body, h => ProdSpine_rename hb body h

theorem ProdValid_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {ρ : Rename s1 s2}, (∀ x, b1 x = true → b2 (ρ.var x) = true) →
    (c : Co s1 n) → ProdValid b1 c = true → ProdValid b2 (c.rename ρ) = true
  | _, _, _, _, _, _, _, .id, _ | _, _, _, _, _, _, _, .var _, _ => rfl
  | _, _, _, _, _, _, hb, .both c1 c2, h | _, _, _, _, _, _, hb, .distBoth c1 c2, h
  | _, _, _, _, _, _, hb, .sngl c1 c2, h => by
      simp only [Co.rename, ProdValid, Bool.and_eq_true] at h ⊢
      exact ⟨ProdValid_rename hb c1 h.1, ProdValid_rename hb c2 h.2⟩
  | _, _, _, _, _, _, hb, .fldI _ _ Q, h => ProdValid_rename hb Q h
  | _, _, _, _, _, _, hb, .snoc c e, h => by
      simp only [Co.rename, ProdValid, Bool.and_eq_true] at h ⊢
      exact ⟨ProdValid_rename hb c h.1, ProdValidElem_rename hb e h.2⟩

theorem ProdValidElem_rename : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {ρ : Rename s1 s2}, (∀ x, b1 x = true → b2 (ρ.var x) = true) →
    (e : Elem s1 n) → ProdValidElem b1 e = true → ProdValidElem b2 (e.rename ρ) = true
  | _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, .bot, _ | _, _, _, _, _, _, _, .unfold, _
  | _, _, _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, _, _, .fold, _ | _, _, _, _, _, _, _, .andL, _
  | _, _, _, _, _, _, _, .andR, _ | _, _, _, _, _, _, _, .inl, _ | _, _, _, _, _, _, _, .inr, _
  | _, _, _, _, _, _, _, .distL, _ | _, _, _, _, _, _, _, .prj _, _
  | _, _, _, _, _, _, _, .outC _, _ | _, _, _, _, _, _, _, .cvar _, _ => rfl
  | _, _, _, _, _, _, hb, .pair c d, h | _, _, _, _, _, _, hb, .case c d, h
  | _, _, _, _, _, _, hb, .typ _ c d, h | _, _, _, _, _, _, hb, .dn _ c d, h => by
      simp only [Elem.rename, ProdValidElem, Bool.and_eq_true] at h ⊢
      exact ⟨ProdValid_rename hb c h.1, ProdValid_rename hb d h.2⟩
  | _, _, _, _, _, _, hb, .fld _ c, h | _, _, _, _, _, _, hb, .selS _ c, h | _, _, _, _, _, _, hb, .up _ c, h
  | _, _, _, _, _, _, hb, .inC _ c, h | _, _, _, _, _, _, hb, .conv c, h => ProdValid_rename hb c h
  | _, _, _, _, _, _, hb, .all c d, h => by
      simp only [Elem.rename, ProdValidElem, Bool.and_eq_true] at h ⊢
      refine ⟨ProdValid_rename hb c h.1, ProdValid_rename (fun x hx => ?_) d h.2⟩
      cases x with | here => cases hx | there y => exact hb y hx
  | _, _, _, _, _, _, hb, .mu c, h =>
      ProdValid_rename (fun x hx => by cases x with | here => cases hx | there y => exact hb y hx) c h
  | _, _, _, _, _, _, hb, .fix body, h => ProdSpine_rename hb body h

end

theorem pathOkRoots_rename (ok1 : BVar s1 .var → Bool) (ok2 : BVar s2 .var → Bool)
    (ρ : Rename s1 s2) (h : ∀ x, ok1 x = true → ok2 (ρ.var x) = true) :
    ∀ (p : Path s1), pathOkRoots ok1 p = true → pathOkRoots ok2 (p.rename ρ) = true
  | .var x, hp => h x hp
  | .sel p _, hp => pathOkRoots_rename ok1 ok2 ρ h p hp

mutual

theorem Co.okRoots_rename : ∀ {s1 s2 n} {ok1 : BVar s1 .var → Bool} {ok2 : BVar s2 .var → Bool}
    {ρ : Rename s1 s2}, (∀ x, ok1 x = true → ok2 (ρ.var x) = true) →
    (c : Co s1 n) → c.okRoots ok1 = true → (c.rename ρ).okRoots ok2 = true
  | _, _, _, _, _, _, _, .id, _ => rfl
  | _, _, _, _, _, _, h, .var x, hc => h x hc
  | _, _, _, _, _, _, h, .both c1 c2, hc | _, _, _, _, _, _, h, .distBoth c1 c2, hc
  | _, _, _, _, _, _, h, .sngl c1 c2, hc => by
      simp only [Co.rename, Co.okRoots, Bool.and_eq_true] at hc ⊢
      exact ⟨Co.okRoots_rename h c1 hc.1, Co.okRoots_rename h c2 hc.2⟩
  | _, _, _, _, _, _, h, .fldI p _ Q, hc => by
      simp only [Co.rename, Co.okRoots, Bool.and_eq_true] at hc ⊢
      exact ⟨pathOkRoots_rename _ _ _ h p hc.1, Co.okRoots_rename h Q hc.2⟩
  | _, _, _, _, _, _, h, .snoc c e, hc => by
      simp only [Co.rename, Co.okRoots, Bool.and_eq_true] at hc ⊢
      exact ⟨Co.okRoots_rename h c hc.1, Elem.okRoots_rename h e hc.2⟩

theorem Elem.okRoots_rename : ∀ {s1 s2 n} {ok1 : BVar s1 .var → Bool} {ok2 : BVar s2 .var → Bool}
    {ρ : Rename s1 s2}, (∀ x, ok1 x = true → ok2 (ρ.var x) = true) →
    (e : Elem s1 n) → e.okRoots ok1 = true → (e.rename ρ).okRoots ok2 = true
  | _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, .bot, _ | _, _, _, _, _, _, _, .unfold, _
  | _, _, _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, _, _, .fold, _ | _, _, _, _, _, _, _, .andL, _
  | _, _, _, _, _, _, _, .andR, _ | _, _, _, _, _, _, _, .inl, _ | _, _, _, _, _, _, _, .inr, _
  | _, _, _, _, _, _, _, .distL, _ | _, _, _, _, _, _, _, .prj _, _
  | _, _, _, _, _, _, _, .outC _, _ | _, _, _, _, _, _, _, .cvar _, _ => rfl
  | _, _, _, _, _, _, h, .pair c d, hc | _, _, _, _, _, _, h, .case c d, hc
  | _, _, _, _, _, _, h, .typ _ c d, hc | _, _, _, _, _, _, h, .dn _ c d, hc => by
      simp only [Elem.rename, Elem.okRoots, Bool.and_eq_true] at hc ⊢
      exact ⟨Co.okRoots_rename h c hc.1, Co.okRoots_rename h d hc.2⟩
  | _, _, _, _, _, _, h, .fld _ c, hc | _, _, _, _, _, _, h, .selS _ c, hc | _, _, _, _, _, _, h, .up _ c, hc
  | _, _, _, _, _, _, h, .inC _ c, hc | _, _, _, _, _, _, h, .conv c, hc
  | _, _, _, _, _, _, h, .fix c, hc => Co.okRoots_rename h c hc
  | _, _, _, _, _, _, h, .all c d, hc => by
      simp only [Elem.rename, Elem.okRoots, Bool.and_eq_true] at hc ⊢
      refine ⟨Co.okRoots_rename h c hc.1, Co.okRoots_rename (fun x hx => ?_) d hc.2⟩
      cases x with | here => rfl | there y => exact h y hx
  | _, _, _, _, _, _, h, .mu c, hc =>
      Co.okRoots_rename (fun x hx => by cases x with | here => rfl | there y => exact h y hx) c hc

end

theorem pathOkRoots_psubst {ok1 : BVar s1 .var → Bool} {ok2 : BVar s2 .var → Bool}
    {σ : PathSubst s1 s2} (h : ∀ x, ok1 x = true → pathOkRoots ok2 (σ.var x) = true) :
    ∀ (p : Path s1), pathOkRoots ok1 p = true → pathOkRoots ok2 (p.subst σ) = true
  | .var x, hp => h x hp
  | .sel p _, hp => pathOkRoots_psubst h p hp

mutual

theorem Co.okRoots_psubst : ∀ {s1 s2 n} {ok1 : BVar s1 .var → Bool} {ok2 : BVar s2 .var → Bool}
    {σ : PathSubst s1 s2}, (∀ x, ok1 x = true → ∃ y, σ.var x = .var y ∧ ok2 y = true) →
    (c : Co s1 n) → c.okRoots ok1 = true → (c.psubst σ).okRoots ok2 = true
  | _, _, _, _, _, _, _, .id, _ => rfl
  | _, _, _, _, _, _, h, .var x, hc => by
      obtain ⟨y, hy, hok⟩ := h x hc; simp only [Co.psubst, hy, Co.ofPath, Co.okRoots, hok]
  | _, _, _, _, _, _, h, .both c1 c2, hc | _, _, _, _, _, _, h, .distBoth c1 c2, hc
  | _, _, _, _, _, _, h, .sngl c1 c2, hc => by
      simp only [Co.psubst, Co.okRoots, Bool.and_eq_true] at hc ⊢
      exact ⟨Co.okRoots_psubst h c1 hc.1, Co.okRoots_psubst h c2 hc.2⟩
  | _, _, _, _, _, _, h, .fldI p _ Q, hc => by
      simp only [Co.psubst, Co.okRoots, Bool.and_eq_true] at hc ⊢
      refine ⟨pathOkRoots_psubst (fun x hx => ?_) p hc.1, Co.okRoots_psubst h Q hc.2⟩
      obtain ⟨y, hy, hok⟩ := h x hx; simp only [hy, pathOkRoots, hok]
  | _, _, _, _, _, _, h, .snoc c e, hc => by
      simp only [Co.psubst, Co.okRoots, Bool.and_eq_true] at hc ⊢
      exact ⟨Co.okRoots_psubst h c hc.1, Elem.okRoots_psubst h e hc.2⟩

theorem Elem.okRoots_psubst : ∀ {s1 s2 n} {ok1 : BVar s1 .var → Bool} {ok2 : BVar s2 .var → Bool}
    {σ : PathSubst s1 s2}, (∀ x, ok1 x = true → ∃ y, σ.var x = .var y ∧ ok2 y = true) →
    (e : Elem s1 n) → e.okRoots ok1 = true → (e.psubst σ).okRoots ok2 = true
  | _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, .bot, _ | _, _, _, _, _, _, _, .unfold, _
  | _, _, _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, _, _, .fold, _ | _, _, _, _, _, _, _, .andL, _
  | _, _, _, _, _, _, _, .andR, _ | _, _, _, _, _, _, _, .inl, _ | _, _, _, _, _, _, _, .inr, _
  | _, _, _, _, _, _, _, .distL, _ | _, _, _, _, _, _, _, .prj _, _
  | _, _, _, _, _, _, _, .outC _, _ | _, _, _, _, _, _, _, .cvar _, _ => rfl
  | _, _, _, _, _, _, h, .pair c d, hc | _, _, _, _, _, _, h, .case c d, hc
  | _, _, _, _, _, _, h, .typ _ c d, hc | _, _, _, _, _, _, h, .dn _ c d, hc => by
      simp only [Elem.psubst, Elem.okRoots, Bool.and_eq_true] at hc ⊢
      exact ⟨Co.okRoots_psubst h c hc.1, Co.okRoots_psubst h d hc.2⟩
  | _, _, _, _, _, _, h, .fld _ c, hc | _, _, _, _, _, _, h, .selS _ c, hc | _, _, _, _, _, _, h, .up _ c, hc
  | _, _, _, _, _, _, h, .inC _ c, hc | _, _, _, _, _, _, h, .conv c, hc
  | _, _, _, _, _, _, h, .fix c, hc => Co.okRoots_psubst h c hc
  | _, _, _, _, _, σ, h, .all c d, hc => by
      simp only [Elem.psubst, Elem.okRoots, Bool.and_eq_true] at hc ⊢
      refine ⟨Co.okRoots_psubst h c hc.1, Co.okRoots_psubst (fun x hx => ?_) d hc.2⟩
      cases x with
      | here => exact ⟨.here, rfl, rfl⟩
      | there y =>
          obtain ⟨z, hz, hok⟩ := h y hx
          exact ⟨.there z, by change (σ.var y).weaken = _; rw [hz]; rfl, hok⟩
  | _, _, _, _, _, σ, h, .mu c, hc =>
      Co.okRoots_psubst (fun x hx => by
        cases x with
        | here => exact ⟨.here, rfl, rfl⟩
        | there y =>
            obtain ⟨z, hz, hok⟩ := h y hx
            exact ⟨.there z, by change (σ.var y).weaken = _; rw [hz]; rfl, hok⟩) c hc

end

mutual

theorem PureK_crename : ∀ {s n1 n2} (b : BVar s .var → Bool) (f : Fin n1 → Fin n2) (c : Co s n1),
    PureK b (c.crename f) = PureK b c
  | _, _, _, _, _, .id | _, _, _, _, _, .var _ | _, _, _, _, _, .distBoth _ _ => rfl
  | _, _, _, b, f, .both c1 c2 | _, _, _, b, f, .sngl c1 c2 => by
      simp only [Co.crename, PureK, PureK_crename b f c1, PureK_crename b f c2]
  | _, _, _, b, f, .fldI _ _ Q => PureK_crename b f Q
  | _, _, _, b, f, .snoc c e => by
      simp only [Co.crename, PureK, PureK_crename b f c, PureKElem_crename b f e]

theorem PureKElem_crename : ∀ {s n1 n2} (b : BVar s .var → Bool) (f : Fin n1 → Fin n2) (e : Elem s n1),
    PureKElem b (e.crename f) = PureKElem b e
  | _, _, _, _, _, .top | _, _, _, _, _, .bot | _, _, _, _, _, .unfold
  | _, _, _, _, _, .unfoldFree | _, _, _, _, _, .fold | _, _, _, _, _, .andL
  | _, _, _, _, _, .andR | _, _, _, _, _, .inl | _, _, _, _, _, .inr
  | _, _, _, _, _, .prj _ | _, _, _, _, _, .outC _
  | _, _, _, _, _, .distL | _, _, _, _, _, .typ _ _ _ | _, _, _, _, _, .cvar _
  | _, _, _, _, _, .fix _ => rfl
  | _, _, _, b, f, .pair c d | _, _, _, b, f, .case c d | _, _, _, b, f, .dn _ c d => by
      simp only [Elem.crename, PureKElem, PureK_crename b f c, PureK_crename b f d]
  | _, _, _, b, f, .fld _ c | _, _, _, b, f, .selS _ c | _, _, _, b, f, .up _ c
  | _, _, _, b, f, .inC _ c | _, _, _, b, f, .conv c => PureK_crename b f c
  | _, _, _, b, f, .all c d => by
      simp only [Elem.crename, PureKElem, PureK_crename b f c, PureK_crename (liftCoerced b) f d]
  | _, _, _, b, f, .mu c => PureK_crename (liftCoerced b) f c

end

mutual

theorem ProdSpine_crename : ∀ {s n1 n2} (b : BVar s .var → Bool) (f : Fin n1 → Fin n2) (c : Co s n1),
    ProdSpine b (c.crename f) = ProdSpine b c
  | _, _, _, _, _, .id | _, _, _, _, _, .var _ | _, _, _, _, _, .both _ _
  | _, _, _, _, _, .distBoth _ _ | _, _, _, _, _, .fldI _ _ _ | _, _, _, _, _, .sngl _ _ => rfl
  | _, _, _, b, f, .snoc c e => by
      simp only [Co.crename, ProdSpine, ProdSpine_crename b f c, ProdSpineElem_crename b f e]

theorem ProdSpineElem_crename : ∀ {s n1 n2} (b : BVar s .var → Bool) (f : Fin n1 → Fin n2) (e : Elem s n1),
    ProdSpineElem b (e.crename f) = ProdSpineElem b e
  | _, _, _, _, _, .top | _, _, _, _, _, .bot | _, _, _, _, _, .unfold
  | _, _, _, _, _, .unfoldFree | _, _, _, _, _, .fold | _, _, _, _, _, .inl
  | _, _, _, _, _, .inr | _, _, _, _, _, .cvar _ | _, _, _, _, _, .andL
  | _, _, _, _, _, .andR | _, _, _, _, _, .case _ _ | _, _, _, _, _, .distL
  | _, _, _, _, _, .prj _ | _, _, _, _, _, .selS _ _ | _, _, _, _, _, .typ _ _ _
  | _, _, _, _, _, .up _ _ | _, _, _, _, _, .outC _ => rfl
  | _, _, _, b, f, .pair c d => by
      simp only [Elem.crename, ProdSpineElem, ProdPair_crename b f c, ProdPair_crename b f d]
  | _, _, _, b, f, .fld _ c | _, _, _, b, f, .inC _ c => ProdPair_crename b f c
  | _, _, _, b, f, .all c d => by
      simp only [Elem.crename, ProdSpineElem, ProdValid_crename b f c, ProdValid_crename (liftCoerced b) f d]
  | _, _, _, b, f, .mu c => ProdSpine_crename (liftCoerced b) f c
  | _, _, _, b, f, .dn _ k d => by
      simp only [Elem.crename, ProdSpineElem, PureK_crename b f k, ProdPair_crename b f d]
  | _, _, _, b, f, .conv k => PureK_crename b f k
  | _, _, _, b, f, .fix body => ProdSpine_crename b _ body

theorem ProdPair_crename : ∀ {s n1 n2} (b : BVar s .var → Bool) (f : Fin n1 → Fin n2) (c : Co s n1),
    ProdPair b (c.crename f) = ProdPair b c
  | _, _, _, _, _, .id | _, _, _, _, _, .var _ | _, _, _, _, _, .both _ _
  | _, _, _, _, _, .distBoth _ _ | _, _, _, _, _, .fldI _ _ _ | _, _, _, _, _, .sngl _ _ => rfl
  | _, _, _, b, f, .snoc c e => by
      simp only [Co.crename, ProdPair, ProdPair_crename b f c, ProdPairElem_crename b f e]

theorem ProdPairElem_crename : ∀ {s n1 n2} (b : BVar s .var → Bool) (f : Fin n1 → Fin n2) (e : Elem s n1),
    ProdPairElem b (e.crename f) = ProdPairElem b e
  | _, _, _, _, _, .top | _, _, _, _, _, .bot | _, _, _, _, _, .unfold
  | _, _, _, _, _, .unfoldFree | _, _, _, _, _, .fold | _, _, _, _, _, .inl
  | _, _, _, _, _, .inr | _, _, _, _, _, .cvar _ | _, _, _, _, _, .andL
  | _, _, _, _, _, .andR | _, _, _, _, _, .case _ _ | _, _, _, _, _, .distL
  | _, _, _, _, _, .prj _ | _, _, _, _, _, .selS _ _ | _, _, _, _, _, .typ _ _ _
  | _, _, _, _, _, .up _ _ | _, _, _, _, _, .outC _ => rfl
  | _, _, _, b, f, .pair c d => by
      simp only [Elem.crename, ProdPairElem, ProdPair_crename b f c, ProdPair_crename b f d]
  | _, _, _, b, f, .fld _ c | _, _, _, b, f, .inC _ c => ProdPair_crename b f c
  | _, _, _, b, f, .all c d => by
      simp only [Elem.crename, ProdPairElem, ProdValid_crename b f c, ProdValid_crename (liftCoerced b) f d]
  | _, _, _, b, f, .mu c => ProdPair_crename (liftCoerced b) f c
  | _, _, _, b, f, .dn _ k d => by
      simp only [Elem.crename, ProdPairElem, PureK_crename b f k, ProdPair_crename b f d]
  | _, _, _, b, f, .conv k => PureK_crename b f k
  | _, _, _, b, f, .fix body => ProdSpine_crename b _ body

theorem ProdValid_crename : ∀ {s n1 n2} (b : BVar s .var → Bool) (f : Fin n1 → Fin n2) (c : Co s n1),
    ProdValid b (c.crename f) = ProdValid b c
  | _, _, _, _, _, .id | _, _, _, _, _, .var _ => rfl
  | _, _, _, b, f, .both c1 c2 | _, _, _, b, f, .distBoth c1 c2 | _, _, _, b, f, .sngl c1 c2 => by
      simp only [Co.crename, ProdValid, ProdValid_crename b f c1, ProdValid_crename b f c2]
  | _, _, _, b, f, .fldI _ _ Q => ProdValid_crename b f Q
  | _, _, _, b, f, .snoc c e => by
      simp only [Co.crename, ProdValid, ProdValid_crename b f c, ProdValidElem_crename b f e]

theorem ProdValidElem_crename : ∀ {s n1 n2} (b : BVar s .var → Bool) (f : Fin n1 → Fin n2) (e : Elem s n1),
    ProdValidElem b (e.crename f) = ProdValidElem b e
  | _, _, _, _, _, .top | _, _, _, _, _, .bot | _, _, _, _, _, .unfold
  | _, _, _, _, _, .unfoldFree | _, _, _, _, _, .fold | _, _, _, _, _, .andL
  | _, _, _, _, _, .andR | _, _, _, _, _, .inl | _, _, _, _, _, .inr
  | _, _, _, _, _, .distL | _, _, _, _, _, .prj _
  | _, _, _, _, _, .outC _ | _, _, _, _, _, .cvar _ => rfl
  | _, _, _, b, f, .pair c d | _, _, _, b, f, .case c d | _, _, _, b, f, .typ _ c d
  | _, _, _, b, f, .dn _ c d => by
      simp only [Elem.crename, ProdValidElem, ProdValid_crename b f c, ProdValid_crename b f d]
  | _, _, _, b, f, .fld _ c | _, _, _, b, f, .selS _ c | _, _, _, b, f, .up _ c | _, _, _, b, f, .inC _ c
  | _, _, _, b, f, .conv c => ProdValid_crename b f c
  | _, _, _, b, f, .all c d => by
      simp only [Elem.crename, ProdValidElem, ProdValid_crename b f c, ProdValid_crename (liftCoerced b) f d]
  | _, _, _, b, f, .mu c => ProdValid_crename (liftCoerced b) f c
  | _, _, _, b, f, .fix body => ProdSpine_crename b _ body

end

mutual

theorem Co.okRoots_crename : ∀ {s n1 n2} (ok : BVar s .var → Bool) (f : Fin n1 → Fin n2) (c : Co s n1),
    (c.crename f).okRoots ok = c.okRoots ok
  | _, _, _, _, _, .id | _, _, _, _, _, .var _ => rfl
  | _, _, _, ok, f, .both c1 c2 | _, _, _, ok, f, .distBoth c1 c2 | _, _, _, ok, f, .sngl c1 c2 => by
      simp only [Co.crename, Co.okRoots, Co.okRoots_crename ok f c1, Co.okRoots_crename ok f c2]
  | _, _, _, ok, f, .fldI _ _ Q => by simp only [Co.crename, Co.okRoots, Co.okRoots_crename ok f Q]
  | _, _, _, ok, f, .snoc c e => by
      simp only [Co.crename, Co.okRoots, Co.okRoots_crename ok f c, Elem.okRoots_crename ok f e]

theorem Elem.okRoots_crename : ∀ {s n1 n2} (ok : BVar s .var → Bool) (f : Fin n1 → Fin n2) (e : Elem s n1),
    (e.crename f).okRoots ok = e.okRoots ok
  | _, _, _, _, _, .top | _, _, _, _, _, .bot | _, _, _, _, _, .unfold
  | _, _, _, _, _, .unfoldFree | _, _, _, _, _, .fold | _, _, _, _, _, .andL
  | _, _, _, _, _, .andR | _, _, _, _, _, .inl | _, _, _, _, _, .inr
  | _, _, _, _, _, .distL | _, _, _, _, _, .prj _
  | _, _, _, _, _, .outC _ | _, _, _, _, _, .cvar _ => rfl
  | _, _, _, ok, f, .pair c d | _, _, _, ok, f, .case c d | _, _, _, ok, f, .typ _ c d
  | _, _, _, ok, f, .dn _ c d => by
      simp only [Elem.crename, Elem.okRoots, Co.okRoots_crename ok f c, Co.okRoots_crename ok f d]
  | _, _, _, ok, f, .fld _ c | _, _, _, ok, f, .selS _ c | _, _, _, ok, f, .up _ c | _, _, _, ok, f, .inC _ c
  | _, _, _, ok, f, .conv c => Co.okRoots_crename ok f c
  | _, _, _, ok, f, .all c d => by
      simp only [Elem.crename, Elem.okRoots, Co.okRoots_crename ok f c, Co.okRoots_crename (liftAllow ok) f d]
  | _, _, _, ok, f, .mu c => Co.okRoots_crename (liftAllow ok) f c
  | _, _, _, ok, f, .fix c => Co.okRoots_crename ok _ c

end

theorem Co.okRoots_append (ok : BVar s .var → Bool) (c d : Co s n)
    (hc : c.okRoots ok = true) (hd : d.okRoots ok = true) : (c.append d).okRoots ok = true := by
  cases d with
  | id => exact hc
  | var _ | both _ _ | distBoth _ _ | fldI _ _ _ | sngl _ _ => exact hd
  | snoc d e =>
      simp only [Co.okRoots, Bool.and_eq_true] at hd
      simp only [Co.append, Co.okRoots, Bool.and_eq_true]
      exact ⟨Co.okRoots_append ok c d hc hd.1, hd.2⟩

mutual

theorem Co.okRoots_csubstCo : ∀ {s n1 n2} (ok : BVar s .var → Bool) {f : Fin n1 → Co s n2},
    (∀ i, (f i).okRoots ok = true) → (c : Co s n1) → c.okRoots ok = true →
    (c.csubstCo f).okRoots ok = true
  | _, _, _, _, _, _, .id, _ => rfl
  | _, _, _, _, _, _, .var _, h => h
  | _, _, _, ok, _, hf, .both c1 c2, h | _, _, _, ok, _, hf, .distBoth c1 c2, h
  | _, _, _, ok, _, hf, .sngl c1 c2, h => by
      simp only [Co.csubstCo, Co.okRoots, Bool.and_eq_true] at h ⊢
      exact ⟨Co.okRoots_csubstCo ok hf c1 h.1, Co.okRoots_csubstCo ok hf c2 h.2⟩
  | _, _, _, ok, _, hf, .fldI _ _ Q, h => by
      simp only [Co.csubstCo, Co.okRoots, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, Co.okRoots_csubstCo ok hf Q h.2⟩
  | _, _, _, ok, _, hf, .snoc c (.cvar i), h => by
      simp only [Co.csubstCo, Co.okRoots, Bool.and_eq_true] at h ⊢
      exact Co.okRoots_append ok _ _ (Co.okRoots_csubstCo ok hf c h.1) (hf i)
  | _, _, _, ok, _, hf, .snoc c .top, h | _, _, _, ok, _, hf, .snoc c .bot, h
  | _, _, _, ok, _, hf, .snoc c .unfold, h | _, _, _, ok, _, hf, .snoc c .unfoldFree, h
  | _, _, _, ok, _, hf, .snoc c .fold, h | _, _, _, ok, _, hf, .snoc c .andL, h
  | _, _, _, ok, _, hf, .snoc c .andR, h | _, _, _, ok, _, hf, .snoc c .inl, h
  | _, _, _, ok, _, hf, .snoc c .inr, h | _, _, _, ok, _, hf, .snoc c .distL, h
  | _, _, _, ok, _, hf, .snoc c (.prj _), h
  | _, _, _, ok, _, hf, .snoc c (.outC _), h => by
      simp only [Co.csubstCo, Elem.csubstCo, Co.okRoots, Elem.okRoots, Bool.and_true] at h ⊢
      exact Co.okRoots_csubstCo ok hf c h
  | _, _, _, ok, _, hf, .snoc c (.pair d1 d2), h | _, _, _, ok, _, hf, .snoc c (.case d1 d2), h
  | _, _, _, ok, _, hf, .snoc c (.typ _ d1 d2), h | _, _, _, ok, _, hf, .snoc c (.dn _ d1 d2), h => by
      simp only [Co.csubstCo, Elem.csubstCo, Co.okRoots, Elem.okRoots, Bool.and_eq_true] at h ⊢
      exact ⟨Co.okRoots_csubstCo ok hf c h.1, Co.okRoots_csubstCo ok hf d1 h.2.1, Co.okRoots_csubstCo ok hf d2 h.2.2⟩
  | _, _, _, ok, _, hf, .snoc c (.fld _ d), h | _, _, _, ok, _, hf, .snoc c (.selS _ d), h | _, _, _, ok, _, hf, .snoc c (.up _ d), h
  | _, _, _, ok, _, hf, .snoc c (.inC _ d), h | _, _, _, ok, _, hf, .snoc c (.conv d), h => by
      simp only [Co.csubstCo, Elem.csubstCo, Co.okRoots, Elem.okRoots, Bool.and_eq_true] at h ⊢
      exact ⟨Co.okRoots_csubstCo ok hf c h.1, Co.okRoots_csubstCo ok hf d h.2⟩
  | _, _, _, ok, _, hf, .snoc c (.all d1 d2), h => by
      simp only [Co.csubstCo, Elem.csubstCo, Co.okRoots, Elem.okRoots, Bool.and_eq_true] at h ⊢
      refine ⟨Co.okRoots_csubstCo ok hf c h.1, Co.okRoots_csubstCo ok hf d1 h.2.1,
        Co.okRoots_csubstCo (liftAllow ok) (fun i => ?_) d2 h.2.2⟩
      exact Co.okRoots_rename (fun _ hx => hx) _ (hf i)
  | _, _, _, ok, _, hf, .snoc c (.mu d), h => by
      simp only [Co.csubstCo, Elem.csubstCo, Co.okRoots, Elem.okRoots, Bool.and_eq_true] at h ⊢
      refine ⟨Co.okRoots_csubstCo ok hf c h.1, Co.okRoots_csubstCo (liftAllow ok) (fun i => ?_) d h.2⟩
      exact Co.okRoots_rename (fun _ hx => hx) _ (hf i)
  | _, _, _, ok, _, hf, .snoc c (.fix body), h => by
      simp only [Co.csubstCo, Elem.csubstCo, Co.okRoots, Elem.okRoots, Bool.and_eq_true] at h ⊢
      refine ⟨Co.okRoots_csubstCo ok hf c h.1, Co.okRoots_csubstCo ok (fun i => ?_) body h.2⟩
      refine Fin.cases rfl (fun j => ?_) i
      change Co.okRoots ok ((_ : Co _ _).crename Fin.succ) = true
      rw [Co.okRoots_crename]; exact hf j

end

theorem ProdPair_append (b : BVar s .var → Bool) (c d : Co s n)
    (hc : ProdPair b c = true) (hd : ProdPair b d = true) : ProdPair b (c.append d) = true := by
  cases d with
  | id => exact hc
  | var _ | both _ _ | distBoth _ _ | fldI _ _ _ | sngl _ _ => cases hd
  | snoc d e =>
      simp only [ProdPair, Bool.and_eq_true] at hd
      simp only [Co.append, ProdPair, Bool.and_eq_true]
      exact ⟨ProdPair_append b c d hc hd.1, hd.2⟩

theorem ProdValid_append (b : BVar s .var → Bool) (c d : Co s n)
    (hc : ProdValid b c = true) (hd : ProdValid b d = true) : ProdValid b (c.append d) = true := by
  cases d with
  | id => exact hc
  | var _ | both _ _ | distBoth _ _ | fldI _ _ _ | sngl _ _ => exact hd
  | snoc d e =>
      simp only [ProdValid, Bool.and_eq_true] at hd
      simp only [Co.append, ProdValid, Bool.and_eq_true]
      exact ⟨ProdValid_append b c d hc hd.1, hd.2⟩

theorem ProdSpine_append (b : BVar s .var → Bool) (c d : Co s n)
    (hc : ProdSpine b c = true) (hd : ProdSpine b d = true) : ProdSpine b (c.append d) = true := by
  cases d with
  | id => exact hc
  | var _ | both _ _ | distBoth _ _ | fldI _ _ _ | sngl _ _ => cases hd
  | snoc d e =>
      simp only [ProdSpine, Bool.and_eq_true] at hd
      simp only [Co.append, ProdSpine, Bool.and_eq_true]
      exact ⟨ProdSpine_append b c d hc hd.1, hd.2⟩

theorem pathOkRoots_and (ok1 ok2 : BVar s .var → Bool) : ∀ (p : Path s),
    pathOkRoots ok1 p = true → pathOkRoots ok2 p = true →
    pathOkRoots (fun x => ok1 x && ok2 x) p = true
  | .var _, h1, h2 => band_intro h1 h2
  | .sel p _, h1, h2 => pathOkRoots_and ok1 ok2 p h1 h2

mutual

theorem Co.okRoots_and : ∀ {s n} (ok1 ok2 : BVar s .var → Bool) (c : Co s n),
    c.okRoots ok1 = true → c.okRoots ok2 = true → c.okRoots (fun x => ok1 x && ok2 x) = true
  | _, _, _, _, .id, _, _ => rfl
  | _, _, _, _, .var _, h1, h2 => band_intro h1 h2
  | _, _, ok1, ok2, .both c1 c2, h1, h2 | _, _, ok1, ok2, .distBoth c1 c2, h1, h2
  | _, _, ok1, ok2, .sngl c1 c2, h1, h2 => by
      simp only [Co.okRoots, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨Co.okRoots_and ok1 ok2 c1 h1.1 h2.1, Co.okRoots_and ok1 ok2 c2 h1.2 h2.2⟩
  | _, _, ok1, ok2, .fldI p _ Q, h1, h2 => by
      simp only [Co.okRoots, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨pathOkRoots_and ok1 ok2 p h1.1 h2.1, Co.okRoots_and ok1 ok2 Q h1.2 h2.2⟩
  | _, _, ok1, ok2, .snoc c e, h1, h2 => by
      simp only [Co.okRoots, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨Co.okRoots_and ok1 ok2 c h1.1 h2.1, Elem.okRoots_and ok1 ok2 e h1.2 h2.2⟩

theorem Elem.okRoots_and : ∀ {s n} (ok1 ok2 : BVar s .var → Bool) (e : Elem s n),
    e.okRoots ok1 = true → e.okRoots ok2 = true → e.okRoots (fun x => ok1 x && ok2 x) = true
  | _, _, _, _, .top, _, _ | _, _, _, _, .bot, _, _ | _, _, _, _, .unfold, _, _
  | _, _, _, _, .unfoldFree, _, _ | _, _, _, _, .fold, _, _ | _, _, _, _, .andL, _, _
  | _, _, _, _, .andR, _, _ | _, _, _, _, .inl, _, _ | _, _, _, _, .inr, _, _
  | _, _, _, _, .distL, _, _ | _, _, _, _, .prj _, _, _
  | _, _, _, _, .outC _, _, _ | _, _, _, _, .cvar _, _, _ => rfl
  | _, _, ok1, ok2, .pair c d, h1, h2 | _, _, ok1, ok2, .case c d, h1, h2
  | _, _, ok1, ok2, .typ _ c d, h1, h2 | _, _, ok1, ok2, .dn _ c d, h1, h2 => by
      simp only [Elem.okRoots, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨Co.okRoots_and ok1 ok2 c h1.1 h2.1, Co.okRoots_and ok1 ok2 d h1.2 h2.2⟩
  | _, _, ok1, ok2, .fld _ c, h1, h2 | _, _, ok1, ok2, .selS _ c, h1, h2 | _, _, ok1, ok2, .up _ c, h1, h2
  | _, _, ok1, ok2, .inC _ c, h1, h2 | _, _, ok1, ok2, .conv c, h1, h2
  | _, _, ok1, ok2, .fix c, h1, h2 => Co.okRoots_and ok1 ok2 c h1 h2
  | _, _, ok1, ok2, .all c d, h1, h2 => by
      simp only [Elem.okRoots, Bool.and_eq_true] at h1 h2 ⊢
      refine ⟨Co.okRoots_and ok1 ok2 c h1.1 h2.1, ?_⟩
      have heq : liftAllow (fun x => ok1 x && ok2 x) = fun x => liftAllow ok1 x && liftAllow ok2 x := by
        funext x; cases x <;> rfl
      rw [heq]; exact Co.okRoots_and (liftAllow ok1) (liftAllow ok2) d h1.2 h2.2
  | _, _, ok1, ok2, .mu c, h1, h2 => by
      simp only [Elem.okRoots] at h1 h2 ⊢
      have heq : liftAllow (fun x => ok1 x && ok2 x) = fun x => liftAllow ok1 x && liftAllow ok2 x := by
        funext x; cases x <;> rfl
      rw [heq]; exact Co.okRoots_and (liftAllow ok1) (liftAllow ok2) c h1 h2

end

mutual

theorem PureK_psubst : ∀ {s1 s2 n} {ok : BVar s1 .var → Bool} {b1 : BVar s1 .var → Bool}
    {b2 : BVar s2 .var → Bool} {σ : PathSubst s1 s2},
    (∀ x, ok x = true → ∃ y, σ.var x = .var y ∧ (b1 x = true → b2 y = true)) →
    (c : Co s1 n) → c.okRoots ok = true → PureK b1 c = true → PureK b2 (c.psubst σ) = true
  | _, _, _, _, _, _, _, _, .id, _, _ => rfl
  | _, _, _, _, _, _, _, h, .var x, hok, hp => by
      obtain ⟨y, hy, hb⟩ := h x hok
      simp only [Co.psubst, hy, Co.ofPath, PureK, hb hp]
  | _, _, _, _, _, _, _, h, .both c1 c2, hok, hp | _, _, _, _, _, _, _, h, .sngl c1 c2, hok, hp => by
      simp only [Co.psubst, Co.okRoots, PureK, Bool.and_eq_true] at hok hp ⊢
      exact ⟨PureK_psubst h c1 hok.1 hp.1, PureK_psubst h c2 hok.2 hp.2⟩
  | _, _, _, _, _, _, _, _, .distBoth _ _, _, hp => by cases hp
  | _, _, _, _, _, _, _, h, .fldI _ _ Q, hok, hp => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      exact PureK_psubst h Q hok.2 hp
  | _, _, _, _, _, _, _, h, .snoc c e, hok, hp => by
      simp only [Co.psubst, Co.okRoots, PureK, Bool.and_eq_true] at hok hp ⊢
      exact ⟨PureK_psubst h c hok.1 hp.1, PureKElem_psubst h e hok.2 hp.2⟩

theorem PureKElem_psubst : ∀ {s1 s2 n} {ok : BVar s1 .var → Bool} {b1 : BVar s1 .var → Bool}
    {b2 : BVar s2 .var → Bool} {σ : PathSubst s1 s2},
    (∀ x, ok x = true → ∃ y, σ.var x = .var y ∧ (b1 x = true → b2 y = true)) →
    (e : Elem s1 n) → e.okRoots ok = true → PureKElem b1 e = true → PureKElem b2 (e.psubst σ) = true
  | _, _, _, _, _, _, _, _, .top, _, _ | _, _, _, _, _, _, _, _, .bot, _, _
  | _, _, _, _, _, _, _, _, .unfold, _, _ | _, _, _, _, _, _, _, _, .unfoldFree, _, _
  | _, _, _, _, _, _, _, _, .fold, _, _ | _, _, _, _, _, _, _, _, .andL, _, _
  | _, _, _, _, _, _, _, _, .andR, _, _ | _, _, _, _, _, _, _, _, .inl, _, _
  | _, _, _, _, _, _, _, _, .inr, _, _ | _, _, _, _, _, _, _, _, .prj _, _, _
  | _, _, _, _, _, _, _, _, .outC _, _, _ => rfl
  | _, _, _, _, _, _, _, _, .distL, _, hp | _, _, _, _, _, _, _, _, .typ _ _ _, _, hp
  | _, _, _, _, _, _, _, _, .cvar _, _, hp | _, _, _, _, _, _, _, _, .fix _, _, hp => by cases hp
  | _, _, _, _, _, _, _, h, .pair c d, hok, hp | _, _, _, _, _, _, _, h, .case c d, hok, hp
  | _, _, _, _, _, _, _, h, .dn _ c d, hok, hp => by
      simp only [Elem.psubst, Elem.okRoots, PureKElem, Bool.and_eq_true] at hok hp ⊢
      exact ⟨PureK_psubst h c hok.1 hp.1, PureK_psubst h d hok.2 hp.2⟩
  | _, _, _, _, _, _, _, h, .fld _ c, hok, hp | _, _, _, _, _, _, _, h, .selS _ c, hok, hp | _, _, _, _, _, _, _, h, .up _ c, hok, hp
  | _, _, _, _, _, _, _, h, .inC _ c, hok, hp | _, _, _, _, _, _, _, h, .conv c, hok, hp =>
      PureK_psubst h c hok hp
  | _, _, _, _, _, _, σ, h, .all c d, hok, hp => by
      simp only [Elem.psubst, Elem.okRoots, PureKElem, Bool.and_eq_true] at hok hp ⊢
      refine ⟨PureK_psubst h c hok.1 hp.1, PureK_psubst (fun x hx => ?_) d hok.2 hp.2⟩
      cases x with
      | here => exact ⟨.here, rfl, fun hh => by cases hh⟩
      | there y =>
          obtain ⟨z, hz, hb⟩ := h y hx
          exact ⟨.there z, by change (σ.var y).weaken = _; rw [hz]; rfl, hb⟩
  | _, _, _, _, _, _, σ, h, .mu c, hok, hp =>
      PureK_psubst (fun x hx => by
        cases x with
        | here => exact ⟨.here, rfl, fun hh => by cases hh⟩
        | there y =>
            obtain ⟨z, hz, hb⟩ := h y hx
            exact ⟨.there z, by change (σ.var y).weaken = _; rw [hz]; rfl, hb⟩) c hok hp

end

mutual

theorem ProdSpine_psubst : ∀ {s1 s2 n} {ok : BVar s1 .var → Bool} {b1 : BVar s1 .var → Bool}
    {b2 : BVar s2 .var → Bool} {σ : PathSubst s1 s2},
    (∀ x, ok x = true → ∃ y, σ.var x = .var y ∧ (b1 x = true → b2 y = true)) →
    (c : Co s1 n) → c.okRoots ok = true → ProdSpine b1 c = true → ProdSpine b2 (c.psubst σ) = true
  | _, _, _, _, _, _, _, _, .id, _, _ => rfl
  | _, _, _, _, _, _, _, _, .var _, _, hp | _, _, _, _, _, _, _, _, .both _ _, _, hp
  | _, _, _, _, _, _, _, _, .distBoth _ _, _, hp | _, _, _, _, _, _, _, _, .fldI _ _ _, _, hp
  | _, _, _, _, _, _, _, _, .sngl _ _, _, hp => by cases hp
  | _, _, _, _, _, _, _, h, .snoc c e, hok, hp => by
      simp only [Co.psubst, Co.okRoots, ProdSpine, Bool.and_eq_true] at hok hp ⊢
      exact ⟨ProdSpine_psubst h c hok.1 hp.1, ProdSpineElem_psubst h e hok.2 hp.2⟩

theorem ProdSpineElem_psubst : ∀ {s1 s2 n} {ok : BVar s1 .var → Bool} {b1 : BVar s1 .var → Bool}
    {b2 : BVar s2 .var → Bool} {σ : PathSubst s1 s2},
    (∀ x, ok x = true → ∃ y, σ.var x = .var y ∧ (b1 x = true → b2 y = true)) →
    (e : Elem s1 n) → e.okRoots ok = true → ProdSpineElem b1 e = true → ProdSpineElem b2 (e.psubst σ) = true
  | _, _, _, _, _, _, _, _, .top, _, _ | _, _, _, _, _, _, _, _, .bot, _, _
  | _, _, _, _, _, _, _, _, .unfold, _, _ | _, _, _, _, _, _, _, _, .unfoldFree, _, _
  | _, _, _, _, _, _, _, _, .fold, _, _ | _, _, _, _, _, _, _, _, .inl, _, _
  | _, _, _, _, _, _, _, _, .inr, _, _ => rfl
  | _, _, _, _, _, _, _, _, .cvar _, _, hp | _, _, _, _, _, _, _, _, .andL, _, hp
  | _, _, _, _, _, _, _, _, .andR, _, hp | _, _, _, _, _, _, _, _, .case _ _, _, hp
  | _, _, _, _, _, _, _, _, .distL, _, hp | _, _, _, _, _, _, _, _, .prj _, _, hp
  | _, _, _, _, _, _, _, _, .selS _ _, _, hp | _, _, _, _, _, _, _, _, .typ _ _ _, _, hp
  | _, _, _, _, _, _, _, _, .up _ _, _, hp | _, _, _, _, _, _, _, _, .outC _, _, hp => by cases hp
  | _, _, _, _, _, _, _, h, .pair c d, hok, hp => by
      simp only [Elem.psubst, Elem.okRoots, ProdSpineElem, Bool.and_eq_true] at hok hp ⊢
      exact ⟨ProdPair_psubst h c hok.1 hp.1, ProdPair_psubst h d hok.2 hp.2⟩
  | _, _, _, _, _, _, _, h, .fld _ c, hok, hp | _, _, _, _, _, _, _, h, .inC _ c, hok, hp =>
      ProdPair_psubst h c hok hp
  | _, _, _, _, _, _, σ, h, .all c d, hok, hp => by
      simp only [Elem.psubst, Elem.okRoots, ProdSpineElem, Bool.and_eq_true] at hok hp ⊢
      refine ⟨ProdValid_psubst h c hok.1 hp.1, ProdValid_psubst (fun x hx => ?_) d hok.2 hp.2⟩
      cases x with
      | here => exact ⟨.here, rfl, fun hh => by cases hh⟩
      | there y =>
          obtain ⟨z, hz, hb⟩ := h y hx
          exact ⟨.there z, by change (σ.var y).weaken = _; rw [hz]; rfl, hb⟩
  | _, _, _, _, _, _, σ, h, .mu c, hok, hp =>
      ProdSpine_psubst (fun x hx => by
        cases x with
        | here => exact ⟨.here, rfl, fun hh => by cases hh⟩
        | there y =>
            obtain ⟨z, hz, hb⟩ := h y hx
            exact ⟨.there z, by change (σ.var y).weaken = _; rw [hz]; rfl, hb⟩) c hok hp
  | _, _, _, _, _, _, _, h, .dn _ k d, hok, hp => by
      simp only [Elem.psubst, Elem.okRoots, ProdSpineElem, Bool.and_eq_true] at hok hp ⊢
      exact ⟨PureK_psubst h k hok.1 hp.1, ProdPair_psubst h d hok.2 hp.2⟩
  | _, _, _, _, _, _, _, h, .conv k, hok, hp => PureK_psubst h k hok hp
  | _, _, _, _, _, _, _, h, .fix body, hok, hp => ProdSpine_psubst h body hok hp

theorem ProdPair_psubst : ∀ {s1 s2 n} {ok : BVar s1 .var → Bool} {b1 : BVar s1 .var → Bool}
    {b2 : BVar s2 .var → Bool} {σ : PathSubst s1 s2},
    (∀ x, ok x = true → ∃ y, σ.var x = .var y ∧ (b1 x = true → b2 y = true)) →
    (c : Co s1 n) → c.okRoots ok = true → ProdPair b1 c = true → ProdPair b2 (c.psubst σ) = true
  | _, _, _, _, _, _, _, _, .id, _, _ => rfl
  | _, _, _, _, _, _, _, _, .var _, _, hp | _, _, _, _, _, _, _, _, .both _ _, _, hp
  | _, _, _, _, _, _, _, _, .distBoth _ _, _, hp | _, _, _, _, _, _, _, _, .fldI _ _ _, _, hp
  | _, _, _, _, _, _, _, _, .sngl _ _, _, hp => by cases hp
  | _, _, _, _, _, _, _, h, .snoc c e, hok, hp => by
      simp only [Co.psubst, Co.okRoots, ProdPair, Bool.and_eq_true] at hok hp ⊢
      exact ⟨ProdPair_psubst h c hok.1 hp.1, ProdPairElem_psubst h e hok.2 hp.2⟩

theorem ProdPairElem_psubst : ∀ {s1 s2 n} {ok : BVar s1 .var → Bool} {b1 : BVar s1 .var → Bool}
    {b2 : BVar s2 .var → Bool} {σ : PathSubst s1 s2},
    (∀ x, ok x = true → ∃ y, σ.var x = .var y ∧ (b1 x = true → b2 y = true)) →
    (e : Elem s1 n) → e.okRoots ok = true → ProdPairElem b1 e = true → ProdPairElem b2 (e.psubst σ) = true
  | _, _, _, _, _, _, _, _, .top, _, _ | _, _, _, _, _, _, _, _, .bot, _, _
  | _, _, _, _, _, _, _, _, .unfold, _, _ | _, _, _, _, _, _, _, _, .unfoldFree, _, _
  | _, _, _, _, _, _, _, _, .fold, _, _ | _, _, _, _, _, _, _, _, .inl, _, _
  | _, _, _, _, _, _, _, _, .inr, _, _ | _, _, _, _, _, _, _, _, .cvar _, _, _ => rfl
  | _, _, _, _, _, _, _, _, .andL, _, hp | _, _, _, _, _, _, _, _, .andR, _, hp
  | _, _, _, _, _, _, _, _, .case _ _, _, hp | _, _, _, _, _, _, _, _, .distL, _, hp
  | _, _, _, _, _, _, _, _, .prj _, _, hp | _, _, _, _, _, _, _, _, .selS _ _, _, hp
  | _, _, _, _, _, _, _, _, .typ _ _ _, _, hp | _, _, _, _, _, _, _, _, .up _ _, _, hp
  | _, _, _, _, _, _, _, _, .outC _, _, hp => by cases hp
  | _, _, _, _, _, _, _, h, .pair c d, hok, hp => by
      simp only [Elem.psubst, Elem.okRoots, ProdPairElem, Bool.and_eq_true] at hok hp ⊢
      exact ⟨ProdPair_psubst h c hok.1 hp.1, ProdPair_psubst h d hok.2 hp.2⟩
  | _, _, _, _, _, _, _, h, .fld _ c, hok, hp | _, _, _, _, _, _, _, h, .inC _ c, hok, hp =>
      ProdPair_psubst h c hok hp
  | _, _, _, _, _, _, σ, h, .all c d, hok, hp => by
      simp only [Elem.psubst, Elem.okRoots, ProdPairElem, Bool.and_eq_true] at hok hp ⊢
      refine ⟨ProdValid_psubst h c hok.1 hp.1, ProdValid_psubst (fun x hx => ?_) d hok.2 hp.2⟩
      cases x with
      | here => exact ⟨.here, rfl, fun hh => by cases hh⟩
      | there y =>
          obtain ⟨z, hz, hb⟩ := h y hx
          exact ⟨.there z, by change (σ.var y).weaken = _; rw [hz]; rfl, hb⟩
  | _, _, _, _, _, _, σ, h, .mu c, hok, hp =>
      ProdPair_psubst (fun x hx => by
        cases x with
        | here => exact ⟨.here, rfl, fun hh => by cases hh⟩
        | there y =>
            obtain ⟨z, hz, hb⟩ := h y hx
            exact ⟨.there z, by change (σ.var y).weaken = _; rw [hz]; rfl, hb⟩) c hok hp
  | _, _, _, _, _, _, _, h, .dn _ k d, hok, hp => by
      simp only [Elem.psubst, Elem.okRoots, ProdPairElem, Bool.and_eq_true] at hok hp ⊢
      exact ⟨PureK_psubst h k hok.1 hp.1, ProdPair_psubst h d hok.2 hp.2⟩
  | _, _, _, _, _, _, _, h, .conv k, hok, hp => PureK_psubst h k hok hp
  | _, _, _, _, _, _, _, h, .fix body, hok, hp => ProdSpine_psubst h body hok hp

theorem ProdValid_psubst : ∀ {s1 s2 n} {ok : BVar s1 .var → Bool} {b1 : BVar s1 .var → Bool}
    {b2 : BVar s2 .var → Bool} {σ : PathSubst s1 s2},
    (∀ x, ok x = true → ∃ y, σ.var x = .var y ∧ (b1 x = true → b2 y = true)) →
    (c : Co s1 n) → c.okRoots ok = true → ProdValid b1 c = true → ProdValid b2 (c.psubst σ) = true
  | _, _, _, _, _, _, _, _, .id, _, _ => rfl
  | _, _, _, _, _, _, _, h, .var x, hok, _ => by
      obtain ⟨y, hy, _⟩ := h x hok; simp only [Co.psubst, hy, Co.ofPath, ProdValid]
  | _, _, _, _, _, _, _, h, .both c1 c2, hok, hp | _, _, _, _, _, _, _, h, .distBoth c1 c2, hok, hp
  | _, _, _, _, _, _, _, h, .sngl c1 c2, hok, hp => by
      simp only [Co.psubst, Co.okRoots, ProdValid, Bool.and_eq_true] at hok hp ⊢
      exact ⟨ProdValid_psubst h c1 hok.1 hp.1, ProdValid_psubst h c2 hok.2 hp.2⟩
  | _, _, _, _, _, _, _, h, .fldI _ _ Q, hok, hp => by
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      exact ProdValid_psubst h Q hok.2 hp
  | _, _, _, _, _, _, _, h, .snoc c e, hok, hp => by
      simp only [Co.psubst, Co.okRoots, ProdValid, Bool.and_eq_true] at hok hp ⊢
      exact ⟨ProdValid_psubst h c hok.1 hp.1, ProdValidElem_psubst h e hok.2 hp.2⟩

theorem ProdValidElem_psubst : ∀ {s1 s2 n} {ok : BVar s1 .var → Bool} {b1 : BVar s1 .var → Bool}
    {b2 : BVar s2 .var → Bool} {σ : PathSubst s1 s2},
    (∀ x, ok x = true → ∃ y, σ.var x = .var y ∧ (b1 x = true → b2 y = true)) →
    (e : Elem s1 n) → e.okRoots ok = true → ProdValidElem b1 e = true → ProdValidElem b2 (e.psubst σ) = true
  | _, _, _, _, _, _, _, _, .top, _, _ | _, _, _, _, _, _, _, _, .bot, _, _
  | _, _, _, _, _, _, _, _, .unfold, _, _ | _, _, _, _, _, _, _, _, .unfoldFree, _, _
  | _, _, _, _, _, _, _, _, .fold, _, _ | _, _, _, _, _, _, _, _, .andL, _, _
  | _, _, _, _, _, _, _, _, .andR, _, _ | _, _, _, _, _, _, _, _, .inl, _, _
  | _, _, _, _, _, _, _, _, .inr, _, _ | _, _, _, _, _, _, _, _, .distL, _, _
  | _, _, _, _, _, _, _, _, .prj _, _, _
  | _, _, _, _, _, _, _, _, .outC _, _, _ | _, _, _, _, _, _, _, _, .cvar _, _, _ => rfl
  | _, _, _, _, _, _, _, h, .pair c d, hok, hp | _, _, _, _, _, _, _, h, .case c d, hok, hp
  | _, _, _, _, _, _, _, h, .typ _ c d, hok, hp | _, _, _, _, _, _, _, h, .dn _ c d, hok, hp => by
      simp only [Elem.psubst, Elem.okRoots, ProdValidElem, Bool.and_eq_true] at hok hp ⊢
      exact ⟨ProdValid_psubst h c hok.1 hp.1, ProdValid_psubst h d hok.2 hp.2⟩
  | _, _, _, _, _, _, _, h, .fld _ c, hok, hp | _, _, _, _, _, _, _, h, .selS _ c, hok, hp | _, _, _, _, _, _, _, h, .up _ c, hok, hp
  | _, _, _, _, _, _, _, h, .inC _ c, hok, hp | _, _, _, _, _, _, _, h, .conv c, hok, hp =>
      ProdValid_psubst h c hok hp
  | _, _, _, _, _, _, σ, h, .all c d, hok, hp => by
      simp only [Elem.psubst, Elem.okRoots, ProdValidElem, Bool.and_eq_true] at hok hp ⊢
      refine ⟨ProdValid_psubst h c hok.1 hp.1, ProdValid_psubst (fun x hx => ?_) d hok.2 hp.2⟩
      cases x with
      | here => exact ⟨.here, rfl, fun hh => by cases hh⟩
      | there y =>
          obtain ⟨z, hz, hb⟩ := h y hx
          exact ⟨.there z, by change (σ.var y).weaken = _; rw [hz]; rfl, hb⟩
  | _, _, _, _, _, _, σ, h, .mu c, hok, hp =>
      ProdValid_psubst (fun x hx => by
        cases x with
        | here => exact ⟨.here, rfl, fun hh => by cases hh⟩
        | there y =>
            obtain ⟨z, hz, hb⟩ := h y hx
            exact ⟨.there z, by change (σ.var y).weaken = _; rw [hz]; rfl, hb⟩) c hok hp
  | _, _, _, _, _, _, _, h, .fix body, hok, hp => ProdSpine_psubst h body hok hp

end

/-! ## 4. `PureK` and `Prod*` invariance under `csubstCo` -/

theorem PureK_imp_ProdValid : ∀ {s n} (b : BVar s .var → Bool) (c : Co s n),
    PureK b c = true → ProdValid b c = true
  | _, _, _, .id, _ | _, _, _, .var _, _ => rfl
  | _, _, b, .both c1 c2, h | _, _, b, .sngl c1 c2, h => by
      simp only [PureK, Bool.and_eq_true] at h
      exact band_intro (PureK_imp_ProdValid b c1 h.1) (PureK_imp_ProdValid b c2 h.2)
  | _, _, _, .distBoth _ _, h => by cases h
  | _, _, b, .fldI _ _ Q, h => PureK_imp_ProdValid b Q h
  | _, _, b, .snoc c e, h => by
      simp only [PureK, Bool.and_eq_true] at h
      simp only [ProdValid, Bool.and_eq_true]
      refine ⟨PureK_imp_ProdValid b c h.1, ?_⟩
      cases e with
      | top | bot | unfold | unfoldFree | fold | andL | andR | inl | inr
      | prj _ | outC _ => rfl
      | distL | typ _ _ _ | cvar _ | fix _ => cases h.2
      | pair d1 d2 | case d1 d2 | dn _ d1 d2 =>
          simp only [PureKElem, Bool.and_eq_true] at h
          exact band_intro (PureK_imp_ProdValid b d1 h.2.1) (PureK_imp_ProdValid b d2 h.2.2)
      | fld _ d | selS _ d | up _ d | inC _ d | conv d => exact PureK_imp_ProdValid b d h.2
      | all d1 d2 =>
          simp only [PureKElem, Bool.and_eq_true] at h
          exact band_intro (PureK_imp_ProdValid b d1 h.2.1) (PureK_imp_ProdValid (liftCoerced b) d2 h.2.2)
      | mu d => exact PureK_imp_ProdValid (liftCoerced b) d h.2

theorem ProdPair_imp_ProdValid : ∀ {s n} (b : BVar s .var → Bool) (c : Co s n),
    ProdPair b c = true → ProdValid b c = true
  | _, _, _, .id, _ => rfl
  | _, _, _, .var _, h | _, _, _, .both _ _, h | _, _, _, .distBoth _ _, h
  | _, _, _, .fldI _ _ _, h | _, _, _, .sngl _ _, h => by cases h
  | _, _, b, .snoc c e, h => by
      simp only [ProdPair, Bool.and_eq_true] at h
      simp only [ProdValid, Bool.and_eq_true]
      refine ⟨ProdPair_imp_ProdValid b c h.1, ?_⟩
      cases e with
      | top | bot | unfold | unfoldFree | fold | inl | inr | cvar _ => rfl
      | andL | andR | case _ _ | distL | prj _ | selS _ _ | typ _ _ _ | up _ _ | outC _ => cases h.2
      | pair d1 d2 =>
          simp only [ProdPairElem, Bool.and_eq_true] at h
          exact band_intro (ProdPair_imp_ProdValid b d1 h.2.1) (ProdPair_imp_ProdValid b d2 h.2.2)
      | fld _ d | inC _ d => exact ProdPair_imp_ProdValid b d h.2
      | all d1 d2 => exact h.2
      | mu d => exact ProdPair_imp_ProdValid (liftCoerced b) d h.2
      | dn _ k d =>
          simp only [ProdPairElem, Bool.and_eq_true] at h
          exact band_intro (PureK_imp_ProdValid b k h.2.1) (ProdPair_imp_ProdValid b d h.2.2)
      | conv k => exact PureK_imp_ProdValid b k h.2
      | fix body => exact h.2

theorem PureK_csubstCo : ∀ {s n1 n2} (b : BVar s .var → Bool) (f : Fin n1 → Co s n2) (c : Co s n1),
    PureK b c = true → PureK b (c.csubstCo f) = true
  | _, _, _, _, _, .id, _ => rfl
  | _, _, _, _, _, .var _, h => h
  | _, _, _, b, f, .both c1 c2, h | _, _, _, b, f, .sngl c1 c2, h => by
      simp only [Co.csubstCo, PureK, Bool.and_eq_true] at h ⊢
      exact ⟨PureK_csubstCo b f c1 h.1, PureK_csubstCo b f c2 h.2⟩
  | _, _, _, _, _, .distBoth _ _, h => by cases h
  | _, _, _, b, f, .fldI _ _ Q, h => PureK_csubstCo b f Q h
  | _, _, _, b, f, .snoc c e, h => by
      simp only [PureK, Bool.and_eq_true] at h
      cases e with
      | cvar _ | distL | typ _ _ _ | fix _ => cases h.2
      | top | bot | unfold | unfoldFree | fold | andL | andR | inl | inr
      | prj _ | outC _ =>
          simp only [Co.csubstCo, Elem.csubstCo, PureK, PureKElem, Bool.and_true]
          exact PureK_csubstCo b f c h.1
      | pair d1 d2 | case d1 d2 | dn _ d1 d2 =>
          simp only [PureKElem, Bool.and_eq_true] at h
          simp only [Co.csubstCo, Elem.csubstCo, PureK, PureKElem, Bool.and_eq_true]
          exact ⟨PureK_csubstCo b f c h.1, PureK_csubstCo b f d1 h.2.1, PureK_csubstCo b f d2 h.2.2⟩
      | fld _ d | selS _ d | up _ d | inC _ d | conv d =>
          simp only [Co.csubstCo, Elem.csubstCo, PureK, PureKElem, Bool.and_eq_true]
          exact ⟨PureK_csubstCo b f c h.1, PureK_csubstCo b f d h.2⟩
      | all d1 d2 =>
          simp only [PureKElem, Bool.and_eq_true] at h
          simp only [Co.csubstCo, Elem.csubstCo, PureK, PureKElem, Bool.and_eq_true]
          exact ⟨PureK_csubstCo b f c h.1, PureK_csubstCo b f d1 h.2.1,
            PureK_csubstCo (liftCoerced b) (fun i => (f i).weaken) d2 h.2.2⟩
      | mu d =>
          simp only [Co.csubstCo, Elem.csubstCo, PureK, PureKElem, Bool.and_eq_true]
          exact ⟨PureK_csubstCo b f c h.1,
            PureK_csubstCo (liftCoerced b) (fun i => (f i).weaken) d h.2⟩

theorem ProdAll_csubstCo : ∀ {s n1 n2} (b : BVar s .var → Bool) {f : Fin n1 → Co s n2},
    (∀ i, ProdPair b (f i) = true) → (c : Co s n1) →
    (ProdSpine b c = true → ProdSpine b (c.csubstCo f) = true) ∧
    (ProdPair b c = true → ProdPair b (c.csubstCo f) = true) ∧
    (ProdValid b c = true → ProdValid b (c.csubstCo f) = true)
  | _, _, _, _, _, _, .id => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | _, _, _, _, _, _, .var _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun _ => rfl)⟩
  | _, _, _, b, _, hf, .both c1 c2 | _, _, _, b, _, hf, .distBoth c1 c2
  | _, _, _, b, _, hf, .sngl c1 c2 =>
      ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by
        simp only [Co.csubstCo, ProdValid, Bool.and_eq_true] at h ⊢
        exact ⟨(ProdAll_csubstCo b hf c1).2.2 h.1, (ProdAll_csubstCo b hf c2).2.2 h.2⟩)⟩
  | _, _, _, b, _, hf, .fldI _ _ Q =>
      ⟨(fun h => by cases h), (fun h => by cases h), (fun h => (ProdAll_csubstCo b hf Q).2.2 h)⟩
  | _, _, _, b, f, hf, .snoc c e => by
      have ihc := ProdAll_csubstCo b hf c
      cases e with
      | cvar i =>
          refine ⟨(fun h => by simp only [ProdSpine, ProdSpineElem, Bool.and_false] at h; cases h),
            (fun h => by
              simp only [ProdPair, ProdPairElem, Bool.and_true] at h
              exact ProdPair_append b _ _ (ihc.2.1 h) (hf i)),
            (fun h => by
              simp only [ProdValid, ProdValidElem, Bool.and_true] at h
              exact ProdValid_append b _ _ (ihc.2.2 h) (ProdPair_imp_ProdValid b (f i) (hf i)))⟩
      | top | bot | unfold | unfoldFree | fold | inl | inr =>
          refine ⟨(fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdSpine, ProdSpineElem, Bool.and_true] at h ⊢
              exact ihc.1 h),
            (fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdPair, ProdPairElem, Bool.and_true] at h ⊢
              exact ihc.2.1 h),
            (fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdValid, ProdValidElem, Bool.and_true] at h ⊢
              exact ihc.2.2 h)⟩
      | andL | andR | distL | prj _ | outC _ =>
          refine ⟨(fun h => by simp only [ProdSpine, ProdSpineElem, Bool.and_false] at h; cases h),
            (fun h => by simp only [ProdPair, ProdPairElem, Bool.and_false] at h; cases h),
            (fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdValid, ProdValidElem, Bool.and_true] at h ⊢
              exact ihc.2.2 h)⟩
      | pair d1 d2 =>
          have ih1 := ProdAll_csubstCo b hf d1
          have ih2 := ProdAll_csubstCo b hf d2
          refine ⟨(fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdSpine, ProdSpineElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.1 h.1, ih1.2.1 h.2.1, ih2.2.1 h.2.2⟩),
            (fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdPair, ProdPairElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.2.1 h.1, ih1.2.1 h.2.1, ih2.2.1 h.2.2⟩),
            (fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdValid, ProdValidElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.2.2 h.1, ih1.2.2 h.2.1, ih2.2.2 h.2.2⟩)⟩
      | case d1 d2 | typ _ d1 d2 =>
          have ih1 := ProdAll_csubstCo b hf d1
          have ih2 := ProdAll_csubstCo b hf d2
          refine ⟨(fun h => by simp only [ProdSpine, ProdSpineElem, Bool.and_false] at h; cases h),
            (fun h => by simp only [ProdPair, ProdPairElem, Bool.and_false] at h; cases h),
            (fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdValid, ProdValidElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.2.2 h.1, ih1.2.2 h.2.1, ih2.2.2 h.2.2⟩)⟩
      | fld _ d | inC _ d =>
          have ihd := ProdAll_csubstCo b hf d
          refine ⟨(fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdSpine, ProdSpineElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.1 h.1, ihd.2.1 h.2⟩),
            (fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdPair, ProdPairElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.2.1 h.1, ihd.2.1 h.2⟩),
            (fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdValid, ProdValidElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.2.2 h.1, ihd.2.2 h.2⟩)⟩
      | up _ k | selS _ k =>
          have ihk := ProdAll_csubstCo b hf k
          refine ⟨(fun h => by simp only [ProdSpine, ProdSpineElem, Bool.and_false] at h; cases h),
            (fun h => by simp only [ProdPair, ProdPairElem, Bool.and_false] at h; cases h),
            (fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdValid, ProdValidElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.2.2 h.1, ihk.2.2 h.2⟩)⟩
      | dn _ k d =>
          have ihk := ProdAll_csubstCo b hf k
          have ihd := ProdAll_csubstCo b hf d
          refine ⟨(fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdSpine, ProdSpineElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.1 h.1, PureK_csubstCo b f k h.2.1, ihd.2.1 h.2.2⟩),
            (fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdPair, ProdPairElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.2.1 h.1, PureK_csubstCo b f k h.2.1, ihd.2.1 h.2.2⟩),
            (fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdValid, ProdValidElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.2.2 h.1, ihk.2.2 h.2.1, ihd.2.2 h.2.2⟩)⟩
      | conv k =>
          have ihk := ProdAll_csubstCo b hf k
          refine ⟨(fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdSpine, ProdSpineElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.1 h.1, PureK_csubstCo b f k h.2⟩),
            (fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdPair, ProdPairElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.2.1 h.1, PureK_csubstCo b f k h.2⟩),
            (fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdValid, ProdValidElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.2.2 h.1, ihk.2.2 h.2⟩)⟩
      | all d1 d2 =>
          have ih1 := ProdAll_csubstCo b hf d1
          have ih2 := ProdAll_csubstCo (liftCoerced b)
            (fun i => ProdPair_rename (ρ := Rename.succ) (fun _ hx => hx) (f i) (hf i)) d2
          refine ⟨(fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdSpine, ProdSpineElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.1 h.1, ih1.2.2 h.2.1, ih2.2.2 h.2.2⟩),
            (fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdPair, ProdPairElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.2.1 h.1, ih1.2.2 h.2.1, ih2.2.2 h.2.2⟩),
            (fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdValid, ProdValidElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.2.2 h.1, ih1.2.2 h.2.1, ih2.2.2 h.2.2⟩)⟩
      | mu d =>
          have ihd := ProdAll_csubstCo (liftCoerced b)
            (fun i => ProdPair_rename (ρ := Rename.succ) (fun _ hx => hx) (f i) (hf i)) d
          refine ⟨(fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdSpine, ProdSpineElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.1 h.1, ihd.1 h.2⟩),
            (fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdPair, ProdPairElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.2.1 h.1, ihd.2.1 h.2⟩),
            (fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdValid, ProdValidElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.2.2 h.1, ihd.2.2 h.2⟩)⟩
      | fix body =>
          have hf' : ∀ i, ProdPair b (Fin.cases (.one (.cvar 0)) (fun j => (f j).cweaken) i) = true := by
            intro i; refine Fin.cases rfl (fun j => ?_) i
            change ProdPair b ((f j).crename Fin.succ) = true
            rw [ProdPair_crename]; exact hf j
          have ihb := ProdAll_csubstCo b hf' body
          refine ⟨(fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdSpine, ProdSpineElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.1 h.1, ihb.1 h.2⟩),
            (fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdPair, ProdPairElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.2.1 h.1, ihb.1 h.2⟩),
            (fun h => by
              simp only [Co.csubstCo, Elem.csubstCo, ProdValid, ProdValidElem, Bool.and_eq_true] at h ⊢
              exact ⟨ihc.2.2 h.1, ihb.1 h.2⟩)⟩

theorem ProdSpine_csubstCo {s n1 n2} (b : BVar s .var → Bool) {f : Fin n1 → Co s n2}
    (hf : ∀ i, ProdPair b (f i) = true) (c : Co s n1) (h : ProdSpine b c = true) :
    ProdSpine b (c.csubstCo f) = true := (ProdAll_csubstCo b hf c).1 h

theorem ProdPair_csubstCo {s n1 n2} (b : BVar s .var → Bool) {f : Fin n1 → Co s n2}
    (hf : ∀ i, ProdPair b (f i) = true) (c : Co s n1) (h : ProdPair b c = true) :
    ProdPair b (c.csubstCo f) = true := (ProdAll_csubstCo b hf c).2.1 h

theorem ProdValid_csubstCo {s n1 n2} (b : BVar s .var → Bool) {f : Fin n1 → Co s n2}
    (hf : ∀ i, ProdPair b (f i) = true) (c : Co s n1) (h : ProdValid b c = true) :
    ProdValid b (c.csubstCo f) = true := (ProdAll_csubstCo b hf c).2.2 h

/-! ## 5. `AliasEq`, `TyEq`, `Ctx.Defs` transport and `TyEq` inversion -/

/-- Bare-preserving `PathSubst` between contexts (covers `Rename`, `PathSubst.one p` from `cons _ false`,
and `CoSub`). -/
def BareMap (Γ1 : Ctx s1) (Γ2 : Ctx s2) (σ : PathSubst s1 s2) : Prop :=
  ∀ x, Γ1.bare x = true →
    ∃ y, σ.var x = .var y ∧ Γ2.bare y = true ∧ Γ2.lookup y = (Γ1.lookup x).subst σ

theorem BareMap.lift {Γ1 : Ctx s1} {Γ2 : Ctx s2} {σ : PathSubst s1 s2}
    (hm : BareMap Γ1 Γ2 σ) (U : Ty s1) (V : Ty s2) :
    BareMap (Γ1.cons U false) (Γ2.cons V false) σ.lift := by
  intro x hx
  cases x with
  | here => cases hx
  | there y =>
      obtain ⟨z, hz, hb, hl⟩ := hm y hx
      refine ⟨.there z, ?_, hb, ?_⟩
      · change (σ.var y).weaken = .var (.there z); rw [hz]; rfl
      · simp only [Ctx.cons, hl, Ty.weaken_subst]

theorem BareMap.ofRename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (h : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true ∧ Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ) :
    BareMap Γ1 Γ2 (PathSubst.ofRename ρ) := by
  intro x hx
  obtain ⟨hb, hl⟩ := h x hx
  exact ⟨ρ.var x, rfl, hb, by rw [Ty.subst_ofRename, hl]⟩

theorem BareMap.one_nonbare (Γ : Ctx s) (U : Ty s) (p : Path s) :
    BareMap (Γ.cons U false) Γ (PathSubst.one p) := by
  intro x hx
  cases x with
  | here => cases hx
  | there y =>
      refine ⟨y, rfl, hx, ?_⟩
      simp only [Ctx.cons]
      exact (Ty.weaken_substPath (Γ.lookup y) p).symm

theorem Ctx.nodeTy_bareMap {Γ1 : Ctx s1} {Γ2 : Ctx s2} {σ : PathSubst s1 s2}
    (hm : BareMap Γ1 Γ2 σ) :
    ∀ {p : Path s1} {U : Ty s1}, Γ1.nodeTy p = some U → Γ2.nodeTy (p.subst σ) = some (U.subst σ)
  | .var x, U, h => by
      simp only [Ctx.nodeTy] at h
      cases hbx : Γ1.bare x with
      | false => rw [hbx] at h; cases h
      | true =>
          rw [hbx] at h; simp only [↓reduceIte] at h
          obtain ⟨y, hy, hby, hly⟩ := hm x hbx
          simp only [Path.subst, hy, Ctx.nodeTy, hby, ↓reduceIte, hly]
          cases hl : Γ1.lookup x <;> rw [hl] at h <;> cases h <;> rfl
  | .sel p a, U, h => by
      simp only [Ctx.nodeTy] at h
      cases hnp : Γ1.nodeTy p with
      | none => rw [hnp] at h; cases h
      | some Up =>
          rw [hnp] at h
          have hnp2 := Ctx.nodeTy_bareMap hm hnp
          cases Up with
          | mu T0 =>
              dsimp only at h
              simp only [Path.subst, Ctx.nodeTy, hnp2, Ty.subst]
              have hfm_eq : fieldMember ((T0.subst σ.lift).substPath (p.subst σ)) a =
                  (fieldMember (T0.substPath p) a).map (·.subst σ) := by
                rw [← Ty.substPath_subst, fieldMember_subst]
              rw [hfm_eq]
              cases hfm : fieldMember (T0.substPath p) a with
              | none => rw [hfm] at h; cases h
              | some Tf =>
                  rw [hfm] at h
                  cases Tf <;> cases h <;> rfl
          | _ => cases h

theorem AliasStep.bareMap {Γ1 : Ctx s1} {Γ2 : Ctx s2} {σ : PathSubst s1 s2}
    (hm : BareMap Γ1 Γ2 σ) {p q : Path s1} (h : AliasStep Γ1 p q) :
    AliasStep Γ2 (p.subst σ) (q.subst σ) := by
  induction h with
  | base hn hf =>
      rename_i p0 T0 a q0
      have hn2 := Ctx.nodeTy_bareMap hm hn
      have hf2 : fieldMember ((T0.subst σ.lift).substPath (p0.subst σ)) a = some (Ty.sngl (q0.subst σ)) := by
        rw [← Ty.substPath_subst, fieldMember_subst, hf]; rfl
      exact .base hn2 hf2
  | sel _ ih => exact .sel ih

theorem AliasStar.bareMap {Γ1 : Ctx s1} {Γ2 : Ctx s2} {σ : PathSubst s1 s2}
    (hm : BareMap Γ1 Γ2 σ) {p q : Path s1} (h : AliasStar Γ1 p q) :
    AliasStar Γ2 (p.subst σ) (q.subst σ) := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (hs.bareMap hm) ih

theorem AliasEq.bareMap {Γ1 : Ctx s1} {Γ2 : Ctx s2} {σ : PathSubst s1 s2}
    (hm : BareMap Γ1 Γ2 σ) {p q : Path s1} (h : AliasEq Γ1 p q) :
    AliasEq Γ2 (p.subst σ) (q.subst σ) := by
  induction h with
  | refl => exact .refl
  | step hs => exact .step (hs.bareMap hm)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem TyEq.bareMap {Γ1 : Ctx s1} {Γ2 : Ctx s2} {σ : PathSubst s1 s2}
    (hm : BareMap Γ1 Γ2 σ) {S T : Ty s1} (h : TyEq Γ1 S T) :
    TyEq Γ2 (S.subst σ) (T.subst σ) := by
  induction h generalizing s2 with
  | refl => exact .refl
  | symm _ ih => exact .symm (ih hm)
  | trans _ _ ih1 ih2 => exact .trans (ih1 hm) (ih2 hm)
  | typ _ _ ih1 ih2 => exact .typ (ih1 hm) (ih2 hm)
  | trm _ ih => exact .trm (ih hm)
  | and _ _ ih1 ih2 => exact .and (ih1 hm) (ih2 hm)
  | or _ _ ih1 ih2 => exact .or (ih1 hm) (ih2 hm)
  | sel ha => exact .sel (ha.bareMap hm)
  | sngl ha => exact .sngl (ha.bareMap hm)
  | mu _ ih => exact .mu (ih (hm.lift .top .top))
  | all _ _ ih1 ih2 => exact .all (ih1 hm) (ih2 (hm.lift .top .top))

theorem Ctx.Defs.bareMap {Γ1 : Ctx s1} {Γ2 : Ctx s2} {σ : PathSubst s1 s2}
    (hm : BareMap Γ1 Γ2 σ) {p : Path s1} {A : Label} {T : Ty s1} (h : Γ1.Defs p A T) :
    Γ2.Defs (p.subst σ) A (T.subst σ) := by
  obtain ⟨r, T0, U, hs, hn, hr, hmA, rfl⟩ := h
  refine ⟨r.subst σ, T0.subst σ.lift, U.subst σ.lift, hs.bareMap hm,
    Ctx.nodeTy_bareMap hm hn, hr.subst σ.lift, ?_, Ty.substPath_subst U r σ⟩
  rw [member_subst, hmA]; rfl

theorem AliasEq.rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (h : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true ∧ Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    {p q : Path s1} (ha : AliasEq Γ1 p q) : AliasEq Γ2 (p.rename ρ) (q.rename ρ) := by
  rw [← Path.subst_ofRename, ← Path.subst_ofRename]
  exact ha.bareMap (BareMap.ofRename h)

theorem TyEq.rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (h : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true ∧ Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    {S T : Ty s1} (ht : TyEq Γ1 S T) : TyEq Γ2 (S.rename ρ) (T.rename ρ) := by
  rw [← Ty.subst_ofRename, ← Ty.subst_ofRename]
  exact ht.bareMap (BareMap.ofRename h)

theorem Ctx.Defs.rename {Γ1 : Ctx s1} {Γ2 : Ctx s2} {ρ : Rename s1 s2}
    (h : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true ∧ Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ)
    {p : Path s1} {A : Label} {T : Ty s1} (hd : Γ1.Defs p A T) :
    Γ2.Defs (p.rename ρ) A (T.rename ρ) := by
  rw [← Path.subst_ofRename, ← Ty.subst_ofRename]
  exact hd.bareMap (BareMap.ofRename h)

theorem AliasEq.weaken {Γ : Ctx s} {U : Ty s} {b : Bool} {p q : Path s}
    (ha : AliasEq Γ p q) : AliasEq (Γ.cons U b) p.weaken q.weaken :=
  ha.rename (fun _ hx => ⟨hx, rfl⟩)

theorem AliasEq.ext {Γ : Ctx s} {p q : Path s} (ha : AliasEq Γ p q) :
    ∀ (bs : List Label), AliasEq Γ (p.ext bs) (q.ext bs)
  | [] => ha
  | a :: bs => AliasEq.ext (ha.sel a) bs

mutual

theorem TyEq.of_repl {s : Sig} {Γ : Ctx s} {p q : Path s} {S T : Ty s}
    (ha : AliasEq Γ p q) : Repl p q S T → TyEq Γ S T
  | .rrcd hd => TyEq.of_replDec ha hd
  | .rand1 h => .and (TyEq.of_repl ha h) .refl
  | .rand2 h => .and .refl (TyEq.of_repl ha h)
  | .ror1 h => .or (TyEq.of_repl ha h) .refl
  | .ror2 h => .or .refl (TyEq.of_repl ha h)
  | .rpath (bs := bs) => .sel (ha.ext bs)
  | .rbnd h => .mu (TyEq.of_repl ha.weaken h)
  | .rall1 h => .all (TyEq.of_repl ha h) .refl
  | .rall2 h => .all .refl (TyEq.of_repl ha.weaken h)
  | .rsngl (bs := bs) => .sngl (ha.ext bs)

theorem TyEq.of_replDec {s : Sig} {Γ : Ctx s} {p q : Path s} {D1 D2 : Dec s}
    (ha : AliasEq Γ p q) : ReplDec p q D1 D2 → TyEq Γ (.rcd D1) (.rcd D2)
  | .rdtyp1 h => .typ (TyEq.of_repl ha h) .refl
  | .rdtyp2 h => .typ .refl (TyEq.of_repl ha h)
  | .rdtrm h => .trm (TyEq.of_repl ha h)

end

theorem Path.subst_aliasEq {Γ : Ctx s2} {σ1 σ2 : PathSubst s1 s2}
    (h : ∀ x, AliasEq Γ (σ1.var x) (σ2.var x)) :
    ∀ (p : Path s1), AliasEq Γ (p.subst σ1) (p.subst σ2)
  | .var x => h x
  | .sel p a => (Path.subst_aliasEq h p).sel a

theorem TyEq.subst_aliasEq {Γ : Ctx s2} {σ1 σ2 : PathSubst s1 s2}
    (h : ∀ x, AliasEq Γ (σ1.var x) (σ2.var x)) :
    ∀ (T : Ty s1), TyEq Γ (T.subst σ1) (T.subst σ2)
  | .top | .bot => .refl
  | .rcd (.typ _ S U) => .typ (TyEq.subst_aliasEq h S) (TyEq.subst_aliasEq h U)
  | .rcd (.trm _ T) => .trm (TyEq.subst_aliasEq h T)
  | .and S T => .and (TyEq.subst_aliasEq h S) (TyEq.subst_aliasEq h T)
  | .or S T => .or (TyEq.subst_aliasEq h S) (TyEq.subst_aliasEq h T)
  | .sel p _ => .sel (Path.subst_aliasEq h p)
  | .sngl p => .sngl (Path.subst_aliasEq h p)
  | .mu T =>
      .mu (TyEq.subst_aliasEq (fun x => by
        cases x with
        | here => exact .refl
        | there y => exact (h y).weaken) T)
  | .all S T =>
      .all (TyEq.subst_aliasEq h S) (TyEq.subst_aliasEq (fun x => by
        cases x with
        | here => exact .refl
        | there y => exact (h y).weaken) T)

theorem TyEq.substPath_of_aliasEq {Γ : Ctx s} {p q : Path s} (ha : AliasEq Γ p q) (T : Ty (s,x)) :
    TyEq Γ (T.substPath p) (T.substPath q) :=
  TyEq.subst_aliasEq (fun x => by cases x with | here => exact ha | there _ => exact .refl) T

theorem TyEq.substPath_both {Γ : Ctx s} {p q : Path s} {S T : Ty (s,x)}
    (h : TyEq (Γ.cons .top false) S T) (ha : AliasEq Γ p q) :
    TyEq Γ (S.substPath p) (T.substPath q) :=
  .trans (h.bareMap (BareMap.one_nonbare Γ .top p)) (TyEq.substPath_of_aliasEq ha T)

/-- Structural normal form of `TyEq Γ` (yields all constructor inversions in one shot). -/
def TyEqS {s : Sig} (Γ : Ctx s) : Ty s → Ty s → Prop
  | .top, .top => True
  | .bot, .bot => True
  | .rcd (.typ A1 S1 T1), .rcd (.typ A2 S2 T2) => A1 = A2 ∧ TyEq Γ S1 S2 ∧ TyEq Γ T1 T2
  | .rcd (.trm a1 T1), .rcd (.trm a2 T2) => a1 = a2 ∧ TyEq Γ T1 T2
  | .and S1 T1, .and S2 T2 => TyEq Γ S1 S2 ∧ TyEq Γ T1 T2
  | .or S1 T1, .or S2 T2 => TyEq Γ S1 S2 ∧ TyEq Γ T1 T2
  | .sel p A1, .sel q A2 => A1 = A2 ∧ AliasEq Γ p q
  | .sngl p, .sngl q => AliasEq Γ p q
  | .mu T1, .mu T2 => TyEq (Γ.cons .top false) T1 T2
  | .all S1 T1, .all S2 T2 => TyEq Γ S1 S2 ∧ TyEq (Γ.cons .top false) T1 T2
  | _, _ => False

theorem TyEqS.refl {Γ : Ctx s} : ∀ (T : Ty s), TyEqS Γ T T
  | .top | .bot => trivial
  | .rcd (.typ _ _ _) => ⟨rfl, TyEq.refl, TyEq.refl⟩
  | .rcd (.trm _ _) => ⟨rfl, TyEq.refl⟩
  | .and _ _ | .or _ _ => ⟨TyEq.refl, TyEq.refl⟩
  | .sel _ _ => ⟨rfl, AliasEq.refl⟩
  | .sngl _ => AliasEq.refl
  | .mu _ => TyEq.refl
  | .all _ _ => ⟨TyEq.refl, TyEq.refl⟩

theorem TyEqS.symm {Γ : Ctx s} : ∀ {S T : Ty s}, TyEqS Γ S T → TyEqS Γ T S
  | .top, .top, _ | .bot, .bot, _ => trivial
  | .rcd (.typ _ _ _), .rcd (.typ _ _ _), h => ⟨h.1.symm, TyEq.symm h.2.1, TyEq.symm h.2.2⟩
  | .rcd (.trm _ _), .rcd (.trm _ _), h => ⟨h.1.symm, TyEq.symm h.2⟩
  | .and _ _, .and _ _, h | .or _ _, .or _ _, h => ⟨TyEq.symm h.1, TyEq.symm h.2⟩
  | .sel _ _, .sel _ _, h => ⟨h.1.symm, AliasEq.symm h.2⟩
  | .sngl _, .sngl _, ha => AliasEq.symm ha
  | .mu _, .mu _, h => TyEq.symm h
  | .all _ _, .all _ _, h => ⟨TyEq.symm h.1, TyEq.symm h.2⟩

theorem TyEqS.trans {Γ : Ctx s} : ∀ {S M T : Ty s}, TyEqS Γ S M → TyEqS Γ M T → TyEqS Γ S T
  | .top, .top, .top, _, _ | .bot, .bot, .bot, _, _ => trivial
  | .rcd (.typ _ _ _), .rcd (.typ _ _ _), .rcd (.typ _ _ _), h1, h2 =>
      ⟨h1.1.trans h2.1, TyEq.trans h1.2.1 h2.2.1, TyEq.trans h1.2.2 h2.2.2⟩
  | .rcd (.trm _ _), .rcd (.trm _ _), .rcd (.trm _ _), h1, h2 =>
      ⟨h1.1.trans h2.1, TyEq.trans h1.2 h2.2⟩
  | .and _ _, .and _ _, .and _ _, h1, h2 | .or _ _, .or _ _, .or _ _, h1, h2 =>
      ⟨TyEq.trans h1.1 h2.1, TyEq.trans h1.2 h2.2⟩
  | .sel _ _, .sel _ _, .sel _ _, h1, h2 => ⟨h1.1.trans h2.1, AliasEq.trans h1.2 h2.2⟩
  | .sngl _, .sngl _, .sngl _, ha1, ha2 => AliasEq.trans ha1 ha2
  | .mu _, .mu _, .mu _, h1, h2 => TyEq.trans h1 h2
  | .all _ _, .all _ _, .all _ _, h1, h2 => ⟨TyEq.trans h1.1 h2.1, TyEq.trans h1.2 h2.2⟩

theorem TyEq.toS {Γ : Ctx s} {S T : Ty s} (h : TyEq Γ S T) : TyEqS Γ S T := by
  induction h with
  | refl => exact TyEqS.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | typ h1 h2 => exact ⟨rfl, h1, h2⟩
  | trm h1 => exact ⟨rfl, h1⟩
  | and h1 h2 => exact ⟨h1, h2⟩
  | or h1 h2 => exact ⟨h1, h2⟩
  | sel ha => exact ⟨rfl, ha⟩
  | sngl ha => exact ha
  | mu h => exact h
  | all h1 h2 => exact ⟨h1, h2⟩

/-! ## 6. `CoTy` structural laws (`subj_mono`, `append`, `path?`, `rename`, `psubst`, `crename`, `csubstCo`, `subst0`, `CoSub`) -/

theorem SubjLe.trans {o1 o2 o3 : Option (Path s)} (h1 : SubjLe o1 o2) (h2 : SubjLe o2 o3) :
    SubjLe o1 o3 := by
  rcases h1 with rfl | rfl
  · exact .inl rfl
  · exact h2

theorem CoTy.subj_mono {rt : Bool} {Γ : Ctx s} {Φ : CoEnv s n} {o1 o2 : Option (Path s)}
    {c : Co s n} {S T : Ty s} (hle : SubjLe o1 o2) (hc : CoTy rt Γ Φ o1 c (.ty S) T) :
    CoTy rt Γ Φ o2 c (.ty S) T := by
  rcases hle with rfl | rfl
  · generalize hsrc : Src.ty S = src at hc
    generalize ho : (none : Option (Path s)) = o at hc
    induction hc with
    | id => cases hsrc; exact .id
    | var | both | fldI | sngl | prj | selS | pathEq => cases hsrc
    | bothRT _ _ ih1 ih2 => exact .bothRT (ih1 hsrc ho) (ih2 hsrc ho)
    | distBoth _ _ ih1 ih2 => exact .distBoth (ih1 hsrc ho) (ih2 hsrc ho)
    | unfold | fold => cases ho
    | top _ ih => exact .top (ih hsrc ho)
    | bot _ ih => exact .bot (ih hsrc ho)
    | unfoldFree _ ih => exact .unfoldFree (ih hsrc ho)
    | andL _ ih => exact .andL (ih hsrc ho)
    | andR _ ih => exact .andR (ih hsrc ho)
    | pair _ _ _ ih1 ih2 ih3 => exact .pair (ih1 hsrc ho) (ih2 rfl ho) (ih3 rfl ho)
    | inl _ ih => exact .inl (ih hsrc ho)
    | inr _ ih => exact .inr (ih hsrc ho)
    | case _ _ _ ih1 ih2 ih3 => exact .case (ih1 hsrc ho) (ih2 rfl ho) (ih3 rfl ho)
    | distL _ ih => exact .distL (ih hsrc ho)
    | fld _ _ ih1 ih2 => exact .fld (ih1 hsrc ho) (ih2 rfl (by rw [← ho]; rfl))
    | typ _ hd1 hd2 ih => exact .typ (ih hsrc ho) hd1 hd2
    | all _ hd1 hd2 ih => exact .all (ih hsrc ho) hd1 hd2
    | mu _ hok hd ih => exact .mu (ih hsrc ho) hok hd
    | up _ hk ih => exact .up (ih hsrc ho) hk
    | dn _ hk _ ih1 _ ih3 => exact .dn (ih1 hsrc ho) hk (ih3 rfl ho)
    | inC _ hd _ ih1 ih2 => exact .inC (ih1 hsrc ho) hd (ih2 rfl ho)
    | outC _ hd ih => exact .outC (ih hsrc ho) hd
    | conv _ hk hr ih => exact .conv (ih hsrc ho) hk hr
    | cvar _ hΦ hle' ih =>
        subst ho; exact .cvar (ih hsrc rfl) hΦ (hle'.trans (.inl rfl))
    | fix _ hsp hbody hle' ih =>
        subst ho; exact .fix (ih hsrc rfl) hsp hbody (hle'.trans (.inl rfl))
    | tyEq _ hte ih => exact .tyEq (ih hsrc ho) hte
  · exact hc

theorem CoTy.append {rt : Bool} {Γ : Ctx s} {Φ : CoEnv s n} {o : Option (Path s)}
    {c d : Co s n} {src : Src s} {S T : Ty s}
    (hc : CoTy rt Γ Φ o c src S) (hd : CoTy false Γ Φ o d (.ty S) T) :
    CoTy rt Γ Φ o (c.append d) src T := by
  generalize hsrc : Src.ty S = src' at hd
  generalize hrt : false = rt' at hd
  induction hd with
  | id => cases hsrc; exact hc
  | var | both | fldI | sngl | prj | selS => cases hsrc
  | bothRT | distBoth | pathEq => cases hrt
  | top _ ih => exact .top (ih hc hsrc hrt)
  | bot _ ih => exact .bot (ih hc hsrc hrt)
  | unfold _ ih => exact .unfold (ih hc hsrc hrt)
  | unfoldFree _ ih => exact .unfoldFree (ih hc hsrc hrt)
  | fold _ ih => exact .fold (ih hc hsrc hrt)
  | andL _ ih => exact .andL (ih hc hsrc hrt)
  | andR _ ih => exact .andR (ih hc hsrc hrt)
  | pair _ hd1 hd2 ih _ _ => exact .pair (ih hc hsrc hrt) hd1 hd2
  | inl _ ih => exact .inl (ih hc hsrc hrt)
  | inr _ ih => exact .inr (ih hc hsrc hrt)
  | case _ hd1 hd2 ih _ _ => exact .case (ih hc hsrc hrt) hd1 hd2
  | distL _ ih => exact .distL (ih hc hsrc hrt)
  | fld _ hd' ih _ => exact .fld (ih hc hsrc hrt) hd'
  | typ _ hd1 hd2 ih => exact .typ (ih hc hsrc hrt) hd1 hd2
  | all _ hd1 hd2 ih => exact .all (ih hc hsrc hrt) hd1 hd2
  | mu _ hok hd' ih => exact .mu (ih hc hsrc hrt) hok hd'
  | up _ hk ih => exact .up (ih hc hsrc hrt) (by subst hrt; exact hk.of_false)
  | dn _ hk hd' ih _ _ => exact .dn (ih hc hsrc hrt) (by subst hrt; exact hk.of_false) hd'
  | inC _ hdef hd' ih _ => exact .inC (ih hc hsrc hrt) hdef hd'
  | outC _ hdef ih => exact .outC (ih hc hsrc hrt) hdef
  | conv _ hk hr ih => exact .conv (ih hc hsrc hrt) (by subst hrt; exact hk.of_false) hr
  | cvar _ hΦ hle ih => exact .cvar (ih hc hsrc hrt) hΦ hle
  | fix _ hsp hbody hle ih => exact .fix (ih hc hsrc hrt) hsp hbody hle
  | tyEq _ hte ih => exact .tyEq (ih hc hsrc hrt) hte

theorem CoTy.path?_of_typed {rt : Bool} {Γ : Ctx s} {Φ : CoEnv s n} {p : Path s} {c : Co s n} {T : Ty s}
    (hc : CoTy rt Γ Φ (some p) c (.path p) T) : ∃ p0, c.path? = some p0 ∧ AliasEq Γ p0 p := by
  generalize ho : some p = o at hc
  generalize hsrc : Src.path p = src at hc
  induction hc with
  | id => cases hsrc
  | var => cases hsrc; exact ⟨.var _, rfl, .refl⟩
  | both _ _ ih1 _ =>
      obtain ⟨p0, hp0, ha⟩ := ih1 ho hsrc
      exact ⟨p0, hp0, ha⟩
  | bothRT _ _ ih1 _ =>
      obtain ⟨p0, hp0, ha⟩ := ih1 ho hsrc
      exact ⟨p0, hp0, ha⟩
  | distBoth _ _ ih1 _ =>
      obtain ⟨p0, hp0, ha⟩ := ih1 ho hsrc
      exact ⟨p0, hp0, ha⟩
  | fldI _ _ => cases hsrc; exact ⟨_, rfl, .refl⟩
  | sngl _ _ ih1 _ =>
      obtain ⟨p0, hp0, ha⟩ := ih1 ho hsrc
      exact ⟨p0, hp0, ha⟩
  | prj _ ih =>
      cases hsrc; cases ho
      obtain ⟨p0, hp0, ha⟩ := ih rfl rfl
      exact ⟨.sel p0 _, by simp only [Co.path?, hp0, Option.map_some], ha.sel _⟩
  | selS _ _ ih _ =>
      cases hsrc; cases ho
      obtain ⟨p0, hp0, ha⟩ := ih rfl rfl
      exact ⟨.sel p0 _, by simp only [Co.path?, hp0, Option.map_some], ha.sel _⟩
  | top _ ih | bot _ ih | unfold _ ih | unfoldFree _ ih | fold _ ih
  | andL _ ih | andR _ ih | pair _ _ _ ih _ _ | inl _ ih | inr _ ih
  | case _ _ _ ih _ _ | distL _ ih | fld _ _ ih _ | typ _ _ _ ih
  | all _ _ _ ih | mu _ _ _ ih | up _ _ ih | dn _ _ _ ih _ _
  | inC _ _ _ ih _ | outC _ _ ih | conv _ _ _ ih | cvar _ _ _ ih
  | fix _ _ _ _ ih | tyEq _ _ ih =>
      exact ih ho hsrc
  | pathEq _ ha ih =>
      cases hsrc; cases ho
      obtain ⟨p0, hp0, ha0⟩ := ih rfl rfl
      exact ⟨p0, hp0, ha0.trans ha.symm⟩

theorem CoTy.path?_none {rt : Bool} {Γ : Ctx s} {Φ : CoEnv s n} {c : Co s n} {src : Src s} {T : Ty s}
    (hc : CoTy rt Γ Φ none c src T) : c.path? = none := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o : Option (Path s')} {c' : Co s' n'}
      {src' : Src s'} {T' : Ty s'}, CoTy rt' Γ' Φ' o c' src' T' → o = none → c'.path? = none from
    this hc rfl
  intro _ _ _ _ _ _ _ _ _ hc'
  induction hc' with
  | id => intro _; rfl
  | var | both | fldI | sngl | unfold | fold | prj | selS | pathEq => intro ho; cases ho
  | bothRT _ _ ih1 _ | distBoth _ _ ih1 _ => exact ih1
  | top _ ih | bot _ ih | unfoldFree _ ih | andL _ ih | andR _ ih
  | pair _ _ _ ih _ _ | inl _ ih | inr _ ih | case _ _ _ ih _ _ | distL _ ih
  | fld _ _ ih _ | typ _ _ _ ih _ _ | all _ _ _ ih _ _ | mu _ _ _ ih _
  | up _ _ ih _ | dn _ _ _ ih _ _ | inC _ _ _ ih _ | outC _ _ ih
  | conv _ _ _ ih _ | cvar _ _ _ ih | fix _ _ _ _ ih _ | tyEq _ _ ih =>
      exact ih

theorem CoTy.rename {rt : Bool} {Γ1 : Ctx s1} {Γ2 : Ctx s2} {Φ : CoEnv s1 n} {ρ : Rename s1 s2}
    (hctx : ∀ x, Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ ∧
                 (Γ1.bare x = true → Γ2.bare (ρ.var x) = true))
    {o : Option (Path s1)} {c : Co s1 n} {src : Src s1} {T : Ty s1}
    (hc : CoTy rt Γ1 Φ o c src T) :
    CoTy rt Γ2 (Φ.rename ρ) (o.map (·.rename ρ)) (c.rename ρ) (src.rename ρ) (T.rename ρ) := by
  have hbm : ∀ x, Γ1.bare x = true → Γ2.bare (ρ.var x) = true ∧ Γ2.lookup (ρ.var x) = (Γ1.lookup x).rename ρ :=
    fun x hx => ⟨(hctx x).2 hx, (hctx x).1⟩
  induction hc generalizing s2 with
  | id => exact .id
  | var =>
      simp only [Option.map_some, Co.rename, Src.rename, Path.rename]
      rw [← (hctx _).1]; exact .var
  | both _ _ ih1 ih2 => exact .both (ih1 hctx hbm) (ih2 hctx hbm)
  | bothRT _ _ ih1 ih2 => exact .bothRT (ih1 hctx hbm) (ih2 hctx hbm)
  | distBoth _ _ ih1 ih2 => exact .distBoth (ih1 hctx hbm) (ih2 hctx hbm)
  | fldI _ ih => exact .fldI (ih hctx hbm)
  | sngl _ _ ih1 ih2 => exact .sngl (ih1 hctx hbm) (ih2 hctx hbm)
  | top _ ih => exact .top (ih hctx hbm)
  | bot _ ih => exact .bot (ih hctx hbm)
  | unfold _ ih =>
      rw [Ty.substPath_rename]; exact .unfold (ih hctx hbm)
  | unfoldFree _ ih =>
      have h' := ih hctx hbm
      simp only [Ty.rename, Ty.weaken_rename] at h'
      exact .unfoldFree h'
  | fold _ ih =>
      have h' := ih hctx hbm
      rw [Ty.substPath_rename] at h'
      exact .fold h'
  | andL _ ih => exact .andL (ih hctx hbm)
  | andR _ ih => exact .andR (ih hctx hbm)
  | pair _ _ _ ih1 ih2 ih3 => exact .pair (ih1 hctx hbm) (ih2 hctx hbm) (ih3 hctx hbm)
  | inl _ ih => exact .inl (ih hctx hbm)
  | inr _ ih => exact .inr (ih hctx hbm)
  | case _ _ _ ih1 ih2 ih3 => exact .case (ih1 hctx hbm) (ih2 hctx hbm) (ih3 hctx hbm)
  | distL _ ih => exact .distL (ih hctx hbm)
  | fld _ _ ih1 ih2 =>
      rename_i o0 _ _ a _ _ _ _ _
      have h2 := ih2 hctx hbm
      have hmap : Option.map (fun x => x.rename ρ) (Option.map (fun p => Path.sel p a) o0) =
          Option.map (fun p => Path.sel p a) (Option.map (fun x => x.rename ρ) o0) := by
        cases o0 <;> rfl
      rw [hmap] at h2
      exact .fld (ih1 hctx hbm) h2
  | prj _ ih => exact .prj (ih hctx hbm)
  | selS _ _ ih1 ih2 => exact .selS (ih1 hctx hbm) (ih2 hctx hbm)
  | typ _ _ _ ih1 ih2 ih3 => exact .typ (ih1 hctx hbm) (ih2 hctx hbm) (ih3 hctx hbm)
  | all _ _ _ ih1 ih2 ih3 =>
      have h3 := ih3 (ρ := ρ.lift) (Γ2 := Γ2.cons (Ty.rename _ ρ) false)
        (fun x => by
          cases x with
          | here => exact ⟨(Ty.weaken_rename _ ρ).symm, fun h => by cases h⟩
          | there y =>
              refine ⟨?_, fun h => (hctx y).2 h⟩
              change (Γ2.lookup (ρ.var y)).weaken = (Ty.weaken _).rename ρ.lift
              rw [(hctx y).1, Ty.weaken_rename])
        (fun x hx => by
          cases x with
          | here => cases hx
          | there y =>
              refine ⟨(hctx y).2 hx, ?_⟩
              change (Γ2.lookup (ρ.var y)).weaken = (Ty.weaken _).rename ρ.lift
              rw [(hctx y).1, Ty.weaken_rename])
      rw [CoEnv.weaken_rename] at h3
      exact .all (ih1 hctx hbm) (ih2 hctx hbm) h3
  | mu _ hok _ ih1 ih2 =>
      have h2 := ih2 (ρ := ρ.lift) (Γ2 := Γ2.cons .top false)
        (fun x => by
          cases x with
          | here => exact ⟨rfl, fun h => by cases h⟩
          | there y =>
              refine ⟨?_, fun h => (hctx y).2 h⟩
              change (Γ2.lookup (ρ.var y)).weaken = (Ty.weaken _).rename ρ.lift
              rw [(hctx y).1, Ty.weaken_rename])
        (fun x hx => by
          cases x with
          | here => cases hx
          | there y =>
              refine ⟨(hctx y).2 hx, ?_⟩
              change (Γ2.lookup (ρ.var y)).weaken = (Ty.weaken _).rename ρ.lift
              rw [(hctx y).1, Ty.weaken_rename])
      rw [CoEnv.weaken_rename] at h2
      have hok' : (Co.rename _ ρ.lift).okRoots blockHere = true :=
        Co.okRoots_rename (fun x hx => by cases x with | here => cases hx | there _ => rfl) _ hok
      exact .mu (ih1 hctx hbm) hok' h2
  | up _ _ ih1 ih2 => exact .up (ih1 hctx hbm) (ih2 hctx hbm)
  | dn _ _ _ ih1 ih2 ih3 => exact .dn (ih1 hctx hbm) (ih2 hctx hbm) (ih3 hctx hbm)
  | inC _ hdef _ ih1 ih2 => exact .inC (ih1 hctx hbm) (hdef.rename hbm) (ih2 hctx hbm)
  | outC _ hdef ih => exact .outC (ih hctx hbm) (hdef.rename hbm)
  | conv _ _ hr ih1 ih2 =>
      refine .conv (ih1 hctx hbm) (ih2 hctx hbm) ?_
      rcases hr with h | h
      · obtain ⟨r⟩ := h; exact .inl ⟨replRename r ρ⟩
      · obtain ⟨r⟩ := h; exact .inr ⟨replRename r ρ⟩
  | cvar _ hΦ hle ih =>
      rename_i o' _ _
      refine .cvar (o' := o'.map (·.rename ρ)) (ih hctx hbm) (by simp only [CoEnv.rename, hΦ]) ?_
      rcases hle with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
  | fix _ hsp _ hle ih1 ih2 =>
      have hsp' : ProdSpine Γ2.bare (Co.rename _ ρ) = true :=
        ProdSpine_rename (fun x hx => (hctx x).2 hx) _ hsp
      have h2 := ih2 hctx hbm
      rw [CoEnv.cons_rename] at h2
      refine .fix (ih1 hctx hbm) hsp' h2 ?_
      rcases hle with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
  | tyEq _ hte ih => exact .tyEq (ih hctx hbm) (hte.rename hbm)
  | pathEq _ ha ih => exact .pathEq (ih hctx hbm) (ha.rename hbm)

theorem CoTy.weaken {rt : Bool} {Γ : Ctx s} {Φ : CoEnv s n} {o : Option (Path s)}
    {c : Co s n} {src : Src s} {T : Ty s} (U : Ty s) (isBare : Bool)
    (hc : CoTy rt Γ Φ o c src T) :
    CoTy rt (Γ.cons U isBare) Φ.weaken (o.map (·.weaken)) c.weaken (src.rename Rename.succ) T.weaken :=
  hc.rename (fun _ => ⟨rfl, fun h => h⟩)

theorem CoTy.psubst {rt : Bool} {Γ1 : Ctx s1} {Γ2 : Ctx s2} {Φ : CoEnv s1 n}
    {ok : BVar s1 .var → Bool} {σ : PathSubst s1 s2}
    (hvar : ∀ x, ok x = true → ∃ y, σ.var x = .var y ∧
              Γ2.lookup y = (Γ1.lookup x).subst σ ∧
              (Γ1.bare x = true → Γ2.bare y = true))
    (hbm : BareMap Γ1 Γ2 σ)
    {o : Option (Path s1)} {c : Co s1 n} {src : Src s1} {T : Ty s1}
    (hok : c.okRoots ok = true) (hc : CoTy rt Γ1 Φ o c src T) :
    CoTy rt Γ2 (Φ.psubst σ) (o.map (·.subst σ)) (c.psubst σ) (src.psubst σ) (T.subst σ) := by
  induction hc generalizing s2 with
  | id => exact .id
  | var =>
      obtain ⟨y, hy, hly, _⟩ := hvar _ hok
      simp only [Option.map_some, Co.psubst, Src.psubst, Path.subst, hy, Co.ofPath]
      rw [← hly]; exact .var
  | both _ _ ih1 ih2 =>
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      exact .both (ih1 hvar hbm hok.1) (ih2 hvar hbm hok.2)
  | bothRT _ _ ih1 ih2 =>
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      exact .bothRT (ih1 hvar hbm hok.1) (ih2 hvar hbm hok.2)
  | distBoth _ _ ih1 ih2 =>
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      exact .distBoth (ih1 hvar hbm hok.1) (ih2 hvar hbm hok.2)
  | fldI _ ih =>
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      exact .fldI (ih hvar hbm hok.2)
  | sngl _ _ ih1 ih2 =>
      simp only [Co.okRoots, Bool.and_eq_true] at hok
      exact .sngl (ih1 hvar hbm hok.1) (ih2 hvar hbm hok.2)
  | top _ ih =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_true] at hok
      exact .top (ih hvar hbm hok)
  | bot _ ih =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_true] at hok
      exact .bot (ih hvar hbm hok)
  | unfold _ ih =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_true] at hok
      rw [Ty.substPath_subst]; exact .unfold (ih hvar hbm hok)
  | unfoldFree _ ih =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_true] at hok
      have h' := ih hvar hbm hok
      simp only [Ty.subst, Ty.weaken_subst] at h'
      exact .unfoldFree h'
  | fold _ ih =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_true] at hok
      have h' := ih hvar hbm hok
      rw [Ty.substPath_subst] at h'
      exact .fold h'
  | andL _ ih =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_true] at hok
      exact .andL (ih hvar hbm hok)
  | andR _ ih =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_true] at hok
      exact .andR (ih hvar hbm hok)
  | pair _ _ _ ih1 ih2 ih3 =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_eq_true] at hok
      exact .pair (ih1 hvar hbm hok.1) (ih2 hvar hbm hok.2.1) (ih3 hvar hbm hok.2.2)
  | inl _ ih =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_true] at hok
      exact .inl (ih hvar hbm hok)
  | inr _ ih =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_true] at hok
      exact .inr (ih hvar hbm hok)
  | case _ _ _ ih1 ih2 ih3 =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_eq_true] at hok
      exact .case (ih1 hvar hbm hok.1) (ih2 hvar hbm hok.2.1) (ih3 hvar hbm hok.2.2)
  | distL _ ih =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_true] at hok
      exact .distL (ih hvar hbm hok)
  | fld _ _ ih1 ih2 =>
      rename_i o0 _ _ a _ _ _ _ _
      simp only [Co.okRoots, Elem.okRoots, Bool.and_eq_true] at hok
      have h2 := ih2 hvar hbm hok.2
      have hmap : Option.map (fun x => x.subst σ) (Option.map (fun p => Path.sel p a) o0) =
          Option.map (fun p => Path.sel p a) (Option.map (fun x => x.subst σ) o0) := by
        cases o0 <;> rfl
      rw [hmap] at h2
      exact .fld (ih1 hvar hbm hok.1) h2
  | prj _ ih =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_true] at hok
      exact .prj (ih hvar hbm hok)
  | selS _ _ ih1 ih2 =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_eq_true] at hok
      exact .selS (ih1 hvar hbm hok.1) (ih2 hvar hbm hok.2)
  | typ _ _ _ ih1 ih2 ih3 =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_eq_true] at hok
      exact .typ (ih1 hvar hbm hok.1) (ih2 hvar hbm hok.2.1) (ih3 hvar hbm hok.2.2)
  | all _ _ _ ih1 ih2 ih3 =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_eq_true] at hok
      have h3 := ih3 (ok := liftAllow ok) (σ := σ.lift) (Γ2 := Γ2.cons (Ty.subst _ σ) false)
        (fun x hx => by
          cases x with
          | here => exact ⟨.here, rfl, (Ty.weaken_subst _ σ).symm, fun h => by cases h⟩
          | there y =>
              obtain ⟨z, hz, hl, hb⟩ := hvar y hx
              refine ⟨.there z, ?_, ?_, hb⟩
              · change (σ.var y).weaken = .var (.there z); rw [hz]; rfl
              · change (Γ2.lookup z).weaken = (Ty.weaken _).subst σ.lift; rw [hl, Ty.weaken_subst])
        (hbm.lift _ _) hok.2.2
      rw [CoEnv.weaken_psubst] at h3
      exact .all (ih1 hvar hbm hok.1) (ih2 hvar hbm hok.2.1) h3
  | mu _ hokd _ ih1 ih2 =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_eq_true] at hok
      have h2 := ih2 (ok := liftAllow ok) (σ := σ.lift) (Γ2 := Γ2.cons .top false)
        (fun x hx => by
          cases x with
          | here => exact ⟨.here, rfl, rfl, fun h => by cases h⟩
          | there y =>
              obtain ⟨z, hz, hl, hb⟩ := hvar y hx
              refine ⟨.there z, ?_, ?_, hb⟩
              · change (σ.var y).weaken = .var (.there z); rw [hz]; rfl
              · change (Γ2.lookup z).weaken = (Ty.weaken _).subst σ.lift; rw [hl, Ty.weaken_subst])
        (hbm.lift .top .top) hok.2
      rw [CoEnv.weaken_psubst] at h2
      have hokd' : (Co.psubst _ σ.lift).okRoots blockHere = true :=
        Co.okRoots_psubst (ok1 := fun x => liftAllow ok x && blockHere x) (fun x hx => by
          simp only [Bool.and_eq_true] at hx
          cases x with
          | here => cases hx.2
          | there y =>
              obtain ⟨z, hz, _, _⟩ := hvar y hx.1
              exact ⟨.there z, by change (σ.var y).weaken = _; rw [hz]; rfl, rfl⟩) _
          (Co.okRoots_and (liftAllow ok) blockHere _ hok.2 hokd)
      exact .mu (ih1 hvar hbm hok.1) hokd' h2
  | up _ _ ih1 ih2 =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_eq_true] at hok
      exact .up (ih1 hvar hbm hok.1) (ih2 hvar hbm hok.2)
  | dn _ _ _ ih1 ih2 ih3 =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_eq_true] at hok
      exact .dn (ih1 hvar hbm hok.1) (ih2 hvar hbm hok.2.1) (ih3 hvar hbm hok.2.2)
  | inC _ hdef _ ih1 ih2 =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_eq_true] at hok
      exact .inC (ih1 hvar hbm hok.1) (hdef.bareMap hbm) (ih2 hvar hbm hok.2)
  | outC _ hdef ih =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_true] at hok
      exact .outC (ih hvar hbm hok) (hdef.bareMap hbm)
  | conv _ _ hr ih1 ih2 =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_eq_true] at hok
      refine .conv (ih1 hvar hbm hok.1) (ih2 hvar hbm hok.2) ?_
      rcases hr with h | h
      · obtain ⟨r⟩ := h; exact .inl ⟨replSubst r σ⟩
      · obtain ⟨r⟩ := h; exact .inr ⟨replSubst r σ⟩
  | cvar _ hΦ hle ih =>
      rename_i o' _ _
      simp only [Co.okRoots, Elem.okRoots, Bool.and_true] at hok
      refine .cvar (o' := o'.map (·.subst σ)) (ih hvar hbm hok) (by simp only [CoEnv.psubst, hΦ]) ?_
      rcases hle with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
  | fix _ hsp _ hle ih1 ih2 =>
      simp only [Co.okRoots, Elem.okRoots, Bool.and_eq_true] at hok
      have hsp' : ProdSpine Γ2.bare (Co.psubst _ σ) = true :=
        ProdSpine_psubst (fun x hx => by
          obtain ⟨y, hy, _, hb⟩ := hvar x hx; exact ⟨y, hy, hb⟩) _ hok.2 hsp
      have h2 := ih2 hvar hbm hok.2
      rw [CoEnv.cons_psubst] at h2
      refine .fix (ih1 hvar hbm hok.1) hsp' h2 ?_
      rcases hle with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
  | tyEq _ hte ih => exact .tyEq (ih hvar hbm hok) (hte.bareMap hbm)
  | pathEq _ ha ih => exact .pathEq (ih hvar hbm hok) (ha.bareMap hbm)

theorem CoTy.psubst_one {rt : Bool} {Γ : Ctx s} {Φ : CoEnv s n} {d : Co (s,x) n} {S T : Ty (s,x)}
    (p : Path s) (hok : d.okRoots blockHere = true)
    (hd : CoTy rt (Γ.cons .top false) Φ.weaken none d (.ty S) T) :
    CoTy rt Γ Φ none (d.psubst (PathSubst.one p)) (.ty (S.substPath p)) (T.substPath p) := by
  have h := hd.psubst (ok := blockHere) (σ := PathSubst.one p) (Γ2 := Γ)
    (fun x hx => by
      cases x with
      | here => cases hx
      | there y =>
          refine ⟨y, rfl, ?_, fun hb => hb⟩
          simp only [Ctx.cons]; exact (Ty.weaken_substPath (Γ.lookup y) p).symm)
    (BareMap.one_nonbare Γ .top p) hok
  have hΦ : Φ.weaken.psubst (PathSubst.one p) = Φ := by
    funext i
    simp only [CoEnv.weaken, CoEnv.rename, CoEnv.psubst]
    rcases Φ i with ⟨o, S0, T0⟩
    refine Prod.ext ?_ (Prod.ext (Ty.weaken_substPath S0 p) (Ty.weaken_substPath T0 p))
    cases o with
    | none => rfl
    | some q =>
        change some (q.weaken.subst (PathSubst.one p)) = some q
        rw [Path.weaken, ← Path.subst_ofRename, Path.subst_subst,
          PDot.Source.PathSubst.ofRename_succ_comp_one, Path.subst_ofRename, Path.rename_id]
  rw [hΦ] at h
  exact h

theorem CoTy.crename {rt : Bool} {Γ : Ctx s} {Φ1 : CoEnv s n1} {Φ2 : CoEnv s n2} {f : Fin n1 → Fin n2}
    (hf : ∀ i, Φ2 (f i) = Φ1 i) {o : Option (Path s)} {c : Co s n1} {src : Src s} {T : Ty s}
    (hc : CoTy rt Γ Φ1 o c src T) : CoTy rt Γ Φ2 o (c.crename f) src T := by
  induction hc generalizing n2 with
  | id => exact .id
  | var => exact .var
  | both _ _ ih1 ih2 => exact .both (ih1 hf) (ih2 hf)
  | bothRT _ _ ih1 ih2 => exact .bothRT (ih1 hf) (ih2 hf)
  | distBoth _ _ ih1 ih2 => exact .distBoth (ih1 hf) (ih2 hf)
  | fldI _ ih => exact .fldI (ih hf)
  | sngl _ _ ih1 ih2 => exact .sngl (ih1 hf) (ih2 hf)
  | top _ ih => exact .top (ih hf)
  | bot _ ih => exact .bot (ih hf)
  | unfold _ ih => exact .unfold (ih hf)
  | unfoldFree _ ih => exact .unfoldFree (ih hf)
  | fold _ ih => exact .fold (ih hf)
  | andL _ ih => exact .andL (ih hf)
  | andR _ ih => exact .andR (ih hf)
  | pair _ _ _ ih1 ih2 ih3 => exact .pair (ih1 hf) (ih2 hf) (ih3 hf)
  | inl _ ih => exact .inl (ih hf)
  | inr _ ih => exact .inr (ih hf)
  | case _ _ _ ih1 ih2 ih3 => exact .case (ih1 hf) (ih2 hf) (ih3 hf)
  | distL _ ih => exact .distL (ih hf)
  | fld _ _ ih1 ih2 => exact .fld (ih1 hf) (ih2 hf)
  | prj _ ih => exact .prj (ih hf)
  | selS _ _ ih1 ih2 => exact .selS (ih1 hf) (ih2 hf)
  | typ _ _ _ ih1 ih2 ih3 => exact .typ (ih1 hf) (ih2 hf) (ih3 hf)
  | all _ _ _ ih1 ih2 ih3 =>
      exact .all (ih1 hf) (ih2 hf) (ih3 (fun i => by simp only [CoEnv.weaken, CoEnv.rename, hf i]))
  | mu _ hok _ ih1 ih2 =>
      exact .mu (ih1 hf) (by rw [Co.okRoots_crename]; exact hok)
        (ih2 (fun i => by simp only [CoEnv.weaken, CoEnv.rename, hf i]))
  | up _ _ ih1 ih2 => exact .up (ih1 hf) (ih2 hf)
  | dn _ _ _ ih1 ih2 ih3 => exact .dn (ih1 hf) (ih2 hf) (ih3 hf)
  | inC _ hdef _ ih1 ih2 => exact .inC (ih1 hf) hdef (ih2 hf)
  | outC _ hdef ih => exact .outC (ih hf) hdef
  | conv _ _ hr ih1 ih2 => exact .conv (ih1 hf) (ih2 hf) hr
  | cvar _ hΦ hle ih => exact .cvar (ih hf) (by rw [hf, hΦ]) hle
  | fix _ hsp _ hle ih1 ih2 =>
      refine .fix (ih1 hf) (by rw [ProdSpine_crename]; exact hsp)
        (ih2 (fun i => ?_)) hle
      refine Fin.cases rfl (fun j => hf j) i
  | tyEq _ hte ih => exact .tyEq (ih hf) hte
  | pathEq _ ha ih => exact .pathEq (ih hf) ha

theorem CoTy.cweaken {rt : Bool} {Γ : Ctx s} {Φ : CoEnv s n} {e : CoEntry s} {o : Option (Path s)}
    {c : Co s n} {src : Src s} {T : Ty s} (hc : CoTy rt Γ Φ o c src T) :
    CoTy rt Γ (Φ.cons e) o c.cweaken src T :=
  hc.crename (f := Fin.succ) (fun _ => rfl)

theorem CoTy.ofClosed {rt : Bool} {Γ : Ctx s} {Φ : CoEnv s n} {o : Option (Path s)}
    {c : Co s 0} {src : Src s} {T : Ty s} (hc : CoTy rt Γ CoEnv.empty o c src T) :
    CoTy rt Γ Φ o c.ofClosed src T :=
  hc.crename (Φ2 := Φ) (f := fun (i : Fin 0) => nomatch i) (fun (i : Fin 0) => nomatch i)

theorem CoTy.csubstCo {rt : Bool} {Γ : Ctx s} {Φ1 : CoEnv s n1} {Φ2 : CoEnv s n2} {f : Fin n1 → Co s n2}
    (hf : ∀ i, let (o, S, T) := Φ1 i;
      CoTy false Γ Φ2 o (f i) (.ty S) T ∧ ProdPair Γ.bare (f i) = true ∧ (f i).okRoots (fun _ => true) = true)
    {o : Option (Path s)} {c : Co s n1} {src : Src s} {T : Ty s}
    (hc : CoTy rt Γ Φ1 o c src T) : CoTy rt Γ Φ2 o (c.csubstCo f) src T := by
  induction hc generalizing n2 with
  | id => exact .id
  | var => exact .var
  | both _ _ ih1 ih2 => exact .both (ih1 hf) (ih2 hf)
  | bothRT _ _ ih1 ih2 => exact .bothRT (ih1 hf) (ih2 hf)
  | distBoth _ _ ih1 ih2 => exact .distBoth (ih1 hf) (ih2 hf)
  | fldI _ ih => exact .fldI (ih hf)
  | sngl _ _ ih1 ih2 => exact .sngl (ih1 hf) (ih2 hf)
  | top _ ih => exact .top (ih hf)
  | bot _ ih => exact .bot (ih hf)
  | unfold _ ih => exact .unfold (ih hf)
  | unfoldFree _ ih => exact .unfoldFree (ih hf)
  | fold _ ih => exact .fold (ih hf)
  | andL _ ih => exact .andL (ih hf)
  | andR _ ih => exact .andR (ih hf)
  | pair _ _ _ ih1 ih2 ih3 => exact .pair (ih1 hf) (ih2 hf) (ih3 hf)
  | inl _ ih => exact .inl (ih hf)
  | inr _ ih => exact .inr (ih hf)
  | case _ _ _ ih1 ih2 ih3 => exact .case (ih1 hf) (ih2 hf) (ih3 hf)
  | distL _ ih => exact .distL (ih hf)
  | fld _ _ ih1 ih2 => exact .fld (ih1 hf) (ih2 hf)
  | prj _ ih => exact .prj (ih hf)
  | selS _ _ ih1 ih2 => exact .selS (ih1 hf) (ih2 hf)
  | typ _ _ _ ih1 ih2 ih3 => exact .typ (ih1 hf) (ih2 hf) (ih3 hf)
  | all _ _ _ ih1 ih2 ih3 =>
      refine .all (ih1 hf) (ih2 hf) (ih3 (fun i => ?_))
      have hfi := hf i
      simp only [CoEnv.weaken, CoEnv.rename]
      refine ⟨hfi.1.weaken _ false, ?_, ?_⟩
      · exact ProdPair_rename (fun _ hx => hx) _ hfi.2.1
      · exact Co.okRoots_rename (fun _ _ => rfl) _ hfi.2.2
  | mu _ hok _ ih1 ih2 =>
      have hok' : (Co.csubstCo _ (fun i => (f i).weaken)).okRoots blockHere = true :=
        Co.okRoots_csubstCo blockHere (fun i =>
          Co.okRoots_rename (fun _ _ => rfl) _ (hf i).2.2) _ hok
      refine .mu (ih1 hf) hok' (ih2 (fun i => ?_))
      have hfi := hf i
      simp only [CoEnv.weaken, CoEnv.rename]
      refine ⟨hfi.1.weaken .top false, ?_, ?_⟩
      · exact ProdPair_rename (fun _ hx => hx) _ hfi.2.1
      · exact Co.okRoots_rename (fun _ _ => rfl) _ hfi.2.2
  | up _ _ ih1 ih2 => exact .up (ih1 hf) (ih2 hf)
  | dn _ _ _ ih1 ih2 ih3 => exact .dn (ih1 hf) (ih2 hf) (ih3 hf)
  | inC _ hdef _ ih1 ih2 => exact .inC (ih1 hf) hdef (ih2 hf)
  | outC _ hdef ih => exact .outC (ih hf) hdef
  | conv _ _ hr ih1 ih2 => exact .conv (ih1 hf) (ih2 hf) hr
  | cvar _ hΦ hle ih =>
      rename_i i _ _ _
      have hfi := hf i
      rw [hΦ] at hfi
      exact (ih hf).append (hfi.1.subj_mono hle)
  | fix _ hsp _ hle ih1 ih2 =>
      have hsp' : ProdSpine _ (Co.csubstCo _ (Fin.cases (.one (.cvar 0)) (fun j => (f j).cweaken))) = true :=
        ProdSpine_csubstCo _ (f := Fin.cases (.one (.cvar 0)) (fun j => (f j).cweaken)) (fun i => by
          refine Fin.cases rfl (fun j => ?_) i
          change ProdPair _ ((f j).crename Fin.succ) = true
          rw [ProdPair_crename]; exact (hf j).2.1) _ hsp
      refine .fix (ih1 hf) hsp' (ih2 (fun i => ?_)) hle
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨.cvar .id rfl (.inr rfl), rfl, rfl⟩
      · have hfj := hf j
        exact ⟨hfj.1.cweaken, by change ProdPair _ ((f j).crename Fin.succ) = true; rw [ProdPair_crename]; exact hfj.2.1,
          by change Co.okRoots _ ((f j).crename Fin.succ) = true; rw [Co.okRoots_crename]; exact hfj.2.2⟩
  | tyEq _ hte ih => exact .tyEq (ih hf) hte
  | pathEq _ ha ih => exact .pathEq (ih hf) ha

/-! ## 7. Coercion-valued substitution `CoSub` (for store-free term β-reduction) -/

structure CoSub (s1 s2 : Sig) where
  σ : PathSubst s1 s2
  co : BVar s1 .var → Co s2 0

def CoSub.lift (S : CoSub s1 s2) : CoSub (s1,x) (s2,x) where
  σ := S.σ.lift
  co
    | .here => .var .here
    | .there y => (S.co y).weaken

def CoSub.one (q : Path s) (cq : Co s 0) : CoSub (s,x) s where
  σ := PathSubst.one q
  co
    | .here => cq
    | .there y => .var y

mutual

def Co.csubst : Co s1 n → CoSub s1 s2 → Co s2 n
  | .id, _ => .id
  | .var x, S => (S.co x).ofClosed
  | .both c1 c2, S => .both (c1.csubst S) (c2.csubst S)
  | .distBoth c1 c2, S => .distBoth (c1.csubst S) (c2.csubst S)
  | .fldI p a Q, S => .fldI (p.subst S.σ) a (Q.csubst S)
  | .sngl k c, S => .sngl (k.csubst S) (c.csubst S)
  | .snoc c e, S => .snoc (c.csubst S) (e.csubst S)

def Elem.csubst : Elem s1 n → CoSub s1 s2 → Elem s2 n
  | .top, _ => .top
  | .bot, _ => .bot
  | .unfold, _ => .unfold
  | .unfoldFree, _ => .unfoldFree
  | .fold, _ => .fold
  | .andL, _ => .andL
  | .andR, _ => .andR
  | .pair c d, S => .pair (c.csubst S) (d.csubst S)
  | .inl, _ => .inl
  | .inr, _ => .inr
  | .case c d, S => .case (c.csubst S) (d.csubst S)
  | .distL, _ => .distL
  | .fld a c, S => .fld a (c.csubst S)
  | .prj a, _ => .prj a
  | .selS a Q, S => .selS a (Q.csubst S)
  | .typ A c d, S => .typ A (c.csubst S) (d.csubst S)
  | .all c d, S => .all (c.csubst S) (d.csubst S.lift)
  | .mu c, S => .mu (c.csubst S.lift)
  | .up A k, S => .up A (k.csubst S)
  | .dn A k d, S => .dn A (k.csubst S) (d.csubst S)
  | .inC A d, S => .inC A (d.csubst S)
  | .outC A, _ => .outC A
  | .conv k, S => .conv (k.csubst S)
  | .cvar i, _ => .cvar i
  | .fix body, S => .fix (body.csubst S)

end

/-- Well-typedness of `CoSub` (maps every bare var to a bare var, and every var `x` to a grounded
coercion at `S.σ.var x` of type `(Γ1.lookup x).subst S.σ`). -/
def CoSub.Ok (Γ1 : Ctx s1) (Γ2 : Ctx s2) (S : CoSub s1 s2) : Prop :=
  (∀ x, CoTy false Γ2 CoEnv.empty (some (S.σ.var x)) (S.co x) (.path (S.σ.var x)) ((Γ1.lookup x).subst S.σ)) ∧
  (∀ x, Γ1.bare x = true → ∃ y, S.σ.var x = .var y ∧ S.co x = .var y ∧
        Γ2.bare y = true ∧ Γ2.lookup y = (Γ1.lookup x).subst S.σ)

theorem CoSub.Ok.bareMap {Γ1 : Ctx s1} {Γ2 : Ctx s2} {S : CoSub s1 s2}
    (hok : CoSub.Ok Γ1 Γ2 S) : BareMap Γ1 Γ2 S.σ := by
  intro x hx
  obtain ⟨y, hy, _, hb, hl⟩ := hok.2 x hx
  exact ⟨y, hy, hb, hl⟩

theorem CoSub.Ok.lift {Γ1 : Ctx s1} {Γ2 : Ctx s2} {S : CoSub s1 s2}
    (hok : CoSub.Ok Γ1 Γ2 S) (U : Ty s1) :
    CoSub.Ok (Γ1.cons U false) (Γ2.cons (U.subst S.σ) false) S.lift := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · cases x with
    | here =>
        change CoTy false (Γ2.cons (U.subst S.σ) false) CoEnv.empty (some (.var .here)) (.var .here)
          (.path (.var .here)) (U.weaken.subst S.σ.lift)
        rw [Ty.weaken_subst]; exact .var
    | there y =>
        have h := (hok.1 y).weaken (U.subst S.σ) false
        rw [CoEnv.empty_weaken_eq] at h
        change CoTy false (Γ2.cons (U.subst S.σ) false) CoEnv.empty (some (S.σ.var y).weaken) (S.co y).weaken
          (.path (S.σ.var y).weaken) ((Γ1.lookup y).weaken.subst S.σ.lift)
        rw [Ty.weaken_subst]; exact h
  · cases x with
    | here => cases hx
    | there y =>
        obtain ⟨z, hz, hco, hb, hl⟩ := hok.2 y hx
        refine ⟨.there z, ?_, ?_, hb, ?_⟩
        · change (S.σ.var y).weaken = .var (.there z); rw [hz]; rfl
        · change (S.co y).weaken = .var (.there z); rw [hco]; rfl
        · change (Γ2.lookup z).weaken = (Γ1.lookup y).weaken.subst S.σ.lift
          rw [hl, Ty.weaken_subst]

theorem CoSub.Ok.one {Γ : Ctx s} {U : Ty s} {q : Path s} {cq : Co s 0}
    (hcq : CoTy false Γ CoEnv.empty (some q) cq (.path q) U) :
    CoSub.Ok (Γ.cons U false) Γ (CoSub.one q cq) := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · cases x with
    | here =>
        change CoTy false Γ CoEnv.empty (some q) cq (.path q) (U.weaken.substPath q)
        rw [Ty.weaken_substPath]; exact hcq
    | there y =>
        change CoTy false Γ CoEnv.empty (some (.var y)) (.var y) (.path (.var y)) ((Γ.lookup y).weaken.substPath q)
        rw [Ty.weaken_substPath]; exact .var
  · cases x with
    | here => cases hx
    | there y =>
        refine ⟨y, rfl, rfl, hx, ?_⟩
        simp only [Ctx.cons]; exact (Ty.weaken_substPath (Γ.lookup y) q).symm

mutual

theorem PureK_csubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {S : CoSub s1 s2},
    (∀ x, b1 x = true → ∃ y, S.co x = .var y ∧ b2 y = true) →
    (c : Co s1 n) → PureK b1 c = true → PureK b2 (c.csubst S) = true
  | _, _, _, _, _, _, _, .id, _ => rfl
  | _, _, _, _, _, _, h, .var x, hp => by
      obtain ⟨y, hy, hb⟩ := h x hp
      simp only [Co.csubst, hy, Co.ofClosed, Co.crename, PureK, hb]
  | _, _, _, _, _, _, h, .both c1 c2, hp | _, _, _, _, _, _, h, .sngl c1 c2, hp => by
      simp only [Co.csubst, PureK, Bool.and_eq_true] at hp ⊢
      exact ⟨PureK_csubst h c1 hp.1, PureK_csubst h c2 hp.2⟩
  | _, _, _, _, _, _, _, .distBoth _ _, hp => by cases hp
  | _, _, _, _, _, _, h, .fldI _ _ Q, hp => PureK_csubst h Q hp
  | _, _, _, _, _, _, h, .snoc c e, hp => by
      simp only [Co.csubst, PureK, Bool.and_eq_true] at hp ⊢
      exact ⟨PureK_csubst h c hp.1, PureKElem_csubst h e hp.2⟩

theorem PureKElem_csubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {S : CoSub s1 s2},
    (∀ x, b1 x = true → ∃ y, S.co x = .var y ∧ b2 y = true) →
    (e : Elem s1 n) → PureKElem b1 e = true → PureKElem b2 (e.csubst S) = true
  | _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, .bot, _ | _, _, _, _, _, _, _, .unfold, _
  | _, _, _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, _, _, .fold, _ | _, _, _, _, _, _, _, .andL, _
  | _, _, _, _, _, _, _, .andR, _ | _, _, _, _, _, _, _, .inl, _ | _, _, _, _, _, _, _, .inr, _
  | _, _, _, _, _, _, _, .prj _, _ | _, _, _, _, _, _, _, .outC _, _ => rfl
  | _, _, _, _, _, _, _, .distL, hp | _, _, _, _, _, _, _, .typ _ _ _, hp
  | _, _, _, _, _, _, _, .cvar _, hp | _, _, _, _, _, _, _, .fix _, hp => by cases hp
  | _, _, _, _, _, _, h, .pair c d, hp | _, _, _, _, _, _, h, .case c d, hp
  | _, _, _, _, _, _, h, .dn _ c d, hp => by
      simp only [Elem.csubst, PureKElem, Bool.and_eq_true] at hp ⊢
      exact ⟨PureK_csubst h c hp.1, PureK_csubst h d hp.2⟩
  | _, _, _, _, _, _, h, .fld _ c, hp | _, _, _, _, _, _, h, .selS _ c, hp | _, _, _, _, _, _, h, .up _ c, hp
  | _, _, _, _, _, _, h, .inC _ c, hp | _, _, _, _, _, _, h, .conv c, hp => PureK_csubst h c hp
  | _, _, _, _, _, S, h, .all c d, hp => by
      simp only [Elem.csubst, PureKElem, Bool.and_eq_true] at hp ⊢
      refine ⟨PureK_csubst h c hp.1, PureK_csubst (fun x hx => ?_) d hp.2⟩
      cases x with
      | here => cases hx
      | there y =>
          obtain ⟨z, hz, hb⟩ := h y hx
          exact ⟨.there z, by change (S.co y).weaken = _; rw [hz]; rfl, hb⟩
  | _, _, _, _, _, S, h, .mu c, hp =>
      PureK_csubst (fun x hx => by
        cases x with
        | here => cases hx
        | there y =>
            obtain ⟨z, hz, hb⟩ := h y hx
            exact ⟨.there z, by change (S.co y).weaken = _; rw [hz]; rfl, hb⟩) c hp

end

mutual

theorem ProdSpine_csubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {S : CoSub s1 s2},
    (∀ x, b1 x = true → ∃ y, S.co x = .var y ∧ b2 y = true) →
    (∀ x, ProdValid b2 (S.co x) = true) →
    (c : Co s1 n) → ProdSpine b1 c = true → ProdSpine b2 (c.csubst S) = true
  | _, _, _, _, _, _, _, _, .id, _ => rfl
  | _, _, _, _, _, _, _, _, .var _, hp | _, _, _, _, _, _, _, _, .both _ _, hp
  | _, _, _, _, _, _, _, _, .distBoth _ _, hp | _, _, _, _, _, _, _, _, .fldI _ _ _, hp
  | _, _, _, _, _, _, _, _, .sngl _ _, hp => by cases hp
  | _, _, _, _, _, _, h, hv, .snoc c e, hp => by
      simp only [Co.csubst, ProdSpine, Bool.and_eq_true] at hp ⊢
      exact ⟨ProdSpine_csubst h hv c hp.1, ProdSpineElem_csubst h hv e hp.2⟩

theorem ProdSpineElem_csubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {S : CoSub s1 s2},
    (∀ x, b1 x = true → ∃ y, S.co x = .var y ∧ b2 y = true) →
    (∀ x, ProdValid b2 (S.co x) = true) →
    (e : Elem s1 n) → ProdSpineElem b1 e = true → ProdSpineElem b2 (e.csubst S) = true
  | _, _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, _, _, .unfoldFree, _
  | _, _, _, _, _, _, _, _, .fold, _ | _, _, _, _, _, _, _, _, .inl, _
  | _, _, _, _, _, _, _, _, .inr, _ => rfl
  | _, _, _, _, _, _, _, _, .cvar _, hp | _, _, _, _, _, _, _, _, .andL, hp
  | _, _, _, _, _, _, _, _, .andR, hp | _, _, _, _, _, _, _, _, .case _ _, hp
  | _, _, _, _, _, _, _, _, .distL, hp | _, _, _, _, _, _, _, _, .prj _, hp
  | _, _, _, _, _, _, _, _, .selS _ _, hp | _, _, _, _, _, _, _, _, .typ _ _ _, hp
  | _, _, _, _, _, _, _, _, .up _ _, hp | _, _, _, _, _, _, _, _, .outC _, hp => by cases hp
  | _, _, _, _, _, _, h, hv, .pair c d, hp => by
      simp only [Elem.csubst, ProdSpineElem, Bool.and_eq_true] at hp ⊢
      exact ⟨ProdPair_csubst h hv c hp.1, ProdPair_csubst h hv d hp.2⟩
  | _, _, _, _, _, _, h, hv, .fld _ c, hp | _, _, _, _, _, _, h, hv, .inC _ c, hp =>
      ProdPair_csubst h hv c hp
  | _, _, _, _, _, S, h, hv, .all c d, hp => by
      simp only [Elem.csubst, ProdSpineElem, Bool.and_eq_true] at hp ⊢
      refine ⟨ProdValid_csubst h hv c hp.1, ProdValid_csubst (fun x hx => ?_) (fun x => ?_) d hp.2⟩
      · cases x with
        | here => cases hx
        | there y =>
            obtain ⟨z, hz, hb⟩ := h y hx
            exact ⟨.there z, by change (S.co y).weaken = _; rw [hz]; rfl, hb⟩
      · cases x with
        | here => rfl
        | there y => exact ProdValid_rename (fun _ hx => hx) (S.co y) (hv y)
  | _, _, _, _, _, S, h, hv, .mu c, hp =>
      ProdSpine_csubst (fun x hx => by
        cases x with
        | here => cases hx
        | there y =>
            obtain ⟨z, hz, hb⟩ := h y hx
            exact ⟨.there z, by change (S.co y).weaken = _; rw [hz]; rfl, hb⟩)
        (fun x => by
          cases x with
          | here => rfl
          | there y => exact ProdValid_rename (fun _ hx => hx) (S.co y) (hv y)) c hp
  | _, _, _, _, _, _, h, hv, .dn _ k d, hp => by
      simp only [Elem.csubst, ProdSpineElem, Bool.and_eq_true] at hp ⊢
      exact ⟨PureK_csubst h k hp.1, ProdPair_csubst h hv d hp.2⟩
  | _, _, _, _, _, _, h, _, .conv k, hp => PureK_csubst h k hp
  | _, _, _, _, _, _, h, hv, .fix body, hp => ProdSpine_csubst h hv body hp

theorem ProdPair_csubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {S : CoSub s1 s2},
    (∀ x, b1 x = true → ∃ y, S.co x = .var y ∧ b2 y = true) →
    (∀ x, ProdValid b2 (S.co x) = true) →
    (c : Co s1 n) → ProdPair b1 c = true → ProdPair b2 (c.csubst S) = true
  | _, _, _, _, _, _, _, _, .id, _ => rfl
  | _, _, _, _, _, _, _, _, .var _, hp | _, _, _, _, _, _, _, _, .both _ _, hp
  | _, _, _, _, _, _, _, _, .distBoth _ _, hp | _, _, _, _, _, _, _, _, .fldI _ _ _, hp
  | _, _, _, _, _, _, _, _, .sngl _ _, hp => by cases hp
  | _, _, _, _, _, _, h, hv, .snoc c e, hp => by
      simp only [Co.csubst, ProdPair, Bool.and_eq_true] at hp ⊢
      exact ⟨ProdPair_csubst h hv c hp.1, ProdPairElem_csubst h hv e hp.2⟩

theorem ProdPairElem_csubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {S : CoSub s1 s2},
    (∀ x, b1 x = true → ∃ y, S.co x = .var y ∧ b2 y = true) →
    (∀ x, ProdValid b2 (S.co x) = true) →
    (e : Elem s1 n) → ProdPairElem b1 e = true → ProdPairElem b2 (e.csubst S) = true
  | _, _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, _, _, .unfoldFree, _
  | _, _, _, _, _, _, _, _, .fold, _ | _, _, _, _, _, _, _, _, .inl, _
  | _, _, _, _, _, _, _, _, .inr, _ | _, _, _, _, _, _, _, _, .cvar _, _ => rfl
  | _, _, _, _, _, _, _, _, .andL, hp | _, _, _, _, _, _, _, _, .andR, hp
  | _, _, _, _, _, _, _, _, .case _ _, hp | _, _, _, _, _, _, _, _, .distL, hp
  | _, _, _, _, _, _, _, _, .prj _, hp | _, _, _, _, _, _, _, _, .selS _ _, hp
  | _, _, _, _, _, _, _, _, .typ _ _ _, hp | _, _, _, _, _, _, _, _, .up _ _, hp
  | _, _, _, _, _, _, _, _, .outC _, hp => by cases hp
  | _, _, _, _, _, _, h, hv, .pair c d, hp => by
      simp only [Elem.csubst, ProdPairElem, Bool.and_eq_true] at hp ⊢
      exact ⟨ProdPair_csubst h hv c hp.1, ProdPair_csubst h hv d hp.2⟩
  | _, _, _, _, _, _, h, hv, .fld _ c, hp | _, _, _, _, _, _, h, hv, .inC _ c, hp =>
      ProdPair_csubst h hv c hp
  | _, _, _, _, _, S, h, hv, .all c d, hp => by
      simp only [Elem.csubst, ProdPairElem, Bool.and_eq_true] at hp ⊢
      refine ⟨ProdValid_csubst h hv c hp.1, ProdValid_csubst (fun x hx => ?_) (fun x => ?_) d hp.2⟩
      · cases x with
        | here => cases hx
        | there y =>
            obtain ⟨z, hz, hb⟩ := h y hx
            exact ⟨.there z, by change (S.co y).weaken = _; rw [hz]; rfl, hb⟩
      · cases x with
        | here => rfl
        | there y => exact ProdValid_rename (fun _ hx => hx) (S.co y) (hv y)
  | _, _, _, _, _, S, h, hv, .mu c, hp =>
      ProdPair_csubst (fun x hx => by
        cases x with
        | here => cases hx
        | there y =>
            obtain ⟨z, hz, hb⟩ := h y hx
            exact ⟨.there z, by change (S.co y).weaken = _; rw [hz]; rfl, hb⟩)
        (fun x => by
          cases x with
          | here => rfl
          | there y => exact ProdValid_rename (fun _ hx => hx) (S.co y) (hv y)) c hp
  | _, _, _, _, _, _, h, hv, .dn _ k d, hp => by
      simp only [Elem.csubst, ProdPairElem, Bool.and_eq_true] at hp ⊢
      exact ⟨PureK_csubst h k hp.1, ProdPair_csubst h hv d hp.2⟩
  | _, _, _, _, _, _, h, _, .conv k, hp => PureK_csubst h k hp
  | _, _, _, _, _, _, h, hv, .fix body, hp => ProdSpine_csubst h hv body hp

theorem ProdValid_csubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {S : CoSub s1 s2},
    (∀ x, b1 x = true → ∃ y, S.co x = .var y ∧ b2 y = true) →
    (∀ x, ProdValid b2 (S.co x) = true) →
    (c : Co s1 n) → ProdValid b1 c = true → ProdValid b2 (c.csubst S) = true
  | _, _, _, _, _, _, _, _, .id, _ => rfl
  | _, _, _, _, _, _, _, hv, .var x, _ => by
      simp only [Co.csubst, Co.ofClosed, ProdValid_crename]; exact hv x
  | _, _, _, _, _, _, h, hv, .both c1 c2, hp | _, _, _, _, _, _, h, hv, .distBoth c1 c2, hp
  | _, _, _, _, _, _, h, hv, .sngl c1 c2, hp => by
      simp only [Co.csubst, ProdValid, Bool.and_eq_true] at hp ⊢
      exact ⟨ProdValid_csubst h hv c1 hp.1, ProdValid_csubst h hv c2 hp.2⟩
  | _, _, _, _, _, _, h, hv, .fldI _ _ Q, hp => ProdValid_csubst h hv Q hp
  | _, _, _, _, _, _, h, hv, .snoc c e, hp => by
      simp only [Co.csubst, ProdValid, Bool.and_eq_true] at hp ⊢
      exact ⟨ProdValid_csubst h hv c hp.1, ProdValidElem_csubst h hv e hp.2⟩

theorem ProdValidElem_csubst : ∀ {s1 s2 n} {b1 : BVar s1 .var → Bool} {b2 : BVar s2 .var → Bool}
    {S : CoSub s1 s2},
    (∀ x, b1 x = true → ∃ y, S.co x = .var y ∧ b2 y = true) →
    (∀ x, ProdValid b2 (S.co x) = true) →
    (e : Elem s1 n) → ProdValidElem b1 e = true → ProdValidElem b2 (e.csubst S) = true
  | _, _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, _, .bot, _
  | _, _, _, _, _, _, _, _, .unfold, _ | _, _, _, _, _, _, _, _, .unfoldFree, _
  | _, _, _, _, _, _, _, _, .fold, _ | _, _, _, _, _, _, _, _, .andL, _
  | _, _, _, _, _, _, _, _, .andR, _ | _, _, _, _, _, _, _, _, .inl, _
  | _, _, _, _, _, _, _, _, .inr, _ | _, _, _, _, _, _, _, _, .distL, _
  | _, _, _, _, _, _, _, _, .prj _, _
  | _, _, _, _, _, _, _, _, .outC _, _ | _, _, _, _, _, _, _, _, .cvar _, _ => rfl
  | _, _, _, _, _, _, h, hv, .pair c d, hp | _, _, _, _, _, _, h, hv, .case c d, hp
  | _, _, _, _, _, _, h, hv, .typ _ c d, hp | _, _, _, _, _, _, h, hv, .dn _ c d, hp => by
      simp only [Elem.csubst, ProdValidElem, Bool.and_eq_true] at hp ⊢
      exact ⟨ProdValid_csubst h hv c hp.1, ProdValid_csubst h hv d hp.2⟩
  | _, _, _, _, _, _, h, hv, .fld _ c, hp | _, _, _, _, _, _, h, hv, .selS _ c, hp | _, _, _, _, _, _, h, hv, .up _ c, hp
  | _, _, _, _, _, _, h, hv, .inC _ c, hp | _, _, _, _, _, _, h, hv, .conv c, hp =>
      ProdValid_csubst h hv c hp
  | _, _, _, _, _, S, h, hv, .all c d, hp => by
      simp only [Elem.csubst, ProdValidElem, Bool.and_eq_true] at hp ⊢
      refine ⟨ProdValid_csubst h hv c hp.1, ProdValid_csubst (fun x hx => ?_) (fun x => ?_) d hp.2⟩
      · cases x with
        | here => cases hx
        | there y =>
            obtain ⟨z, hz, hb⟩ := h y hx
            exact ⟨.there z, by change (S.co y).weaken = _; rw [hz]; rfl, hb⟩
      · cases x with
        | here => rfl
        | there y => exact ProdValid_rename (fun _ hx => hx) (S.co y) (hv y)
  | _, _, _, _, _, S, h, hv, .mu c, hp =>
      ProdValid_csubst (fun x hx => by
        cases x with
        | here => cases hx
        | there y =>
            obtain ⟨z, hz, hb⟩ := h y hx
            exact ⟨.there z, by change (S.co y).weaken = _; rw [hz]; rfl, hb⟩)
        (fun x => by
          cases x with
          | here => rfl
          | there y => exact ProdValid_rename (fun _ hx => hx) (S.co y) (hv y)) c hp
  | _, _, _, _, _, _, h, hv, .fix body, hp => ProdSpine_csubst h hv body hp

end

theorem pathOkRoots_all_true : ∀ {s : Sig} (p : Path s), pathOkRoots (fun _ => true) p = true
  | _, .var _ => rfl
  | _, .sel p _ => pathOkRoots_all_true p

mutual

theorem Co.okRoots_all_true : ∀ {s n} (c : Co s n), c.okRoots (fun _ => true) = true
  | _, _, .id | _, _, .var _ => rfl
  | _, _, .both c1 c2 | _, _, .distBoth c1 c2 | _, _, .sngl c1 c2 =>
      band_intro (Co.okRoots_all_true c1) (Co.okRoots_all_true c2)
  | _, _, .fldI p _ Q => band_intro (pathOkRoots_all_true p) (Co.okRoots_all_true Q)
  | _, _, .snoc c e => band_intro (Co.okRoots_all_true c) (Elem.okRoots_all_true e)

theorem Elem.okRoots_all_true : ∀ {s n} (e : Elem s n), e.okRoots (fun _ => true) = true
  | _, _, .top | _, _, .bot | _, _, .unfold | _, _, .unfoldFree | _, _, .fold
  | _, _, .andL | _, _, .andR | _, _, .inl | _, _, .inr | _, _, .distL
  | _, _, .prj _ | _, _, .outC _ | _, _, .cvar _ => rfl
  | _, _, .pair c d | _, _, .case c d | _, _, .typ _ c d | _, _, .dn _ c d =>
      band_intro (Co.okRoots_all_true c) (Co.okRoots_all_true d)
  | _, _, .fld _ c | _, _, .selS _ c | _, _, .up _ c | _, _, .inC _ c | _, _, .conv c | _, _, .fix c =>
      Co.okRoots_all_true c
  | s, _, .all c d => by
      have heq : liftAllow (fun _ : BVar s .var => true) = fun _ => true := by
        funext x; cases x <;> rfl
      simp only [Elem.okRoots, heq]
      exact band_intro (Co.okRoots_all_true c) (Co.okRoots_all_true d)
  | s, _, .mu c => by
      have heq : liftAllow (fun _ : BVar s .var => true) = fun _ => true := by
        funext x; cases x <;> rfl
      simp only [Elem.okRoots, heq]; exact Co.okRoots_all_true c

end

mutual

theorem Co.okRoots_csubst : ∀ {s1 s2 n} {ok1 : BVar s1 .var → Bool} {ok2 : BVar s2 .var → Bool}
    {S : CoSub s1 s2},
    (∀ x, ok1 x = true → (S.co x).okRoots ok2 = true ∧ pathOkRoots ok2 (S.σ.var x) = true) →
    (c : Co s1 n) → c.okRoots ok1 = true → (c.csubst S).okRoots ok2 = true
  | _, _, _, _, _, _, _, .id, _ => rfl
  | _, _, _, ok1, ok2, S, h, .var x, hc => by
      simp only [Co.csubst, Co.ofClosed, Co.okRoots_crename]; exact (h x hc).1
  | _, _, _, _, _, _, h, .both c1 c2, hc | _, _, _, _, _, _, h, .distBoth c1 c2, hc
  | _, _, _, _, _, _, h, .sngl c1 c2, hc => by
      simp only [Co.csubst, Co.okRoots, Bool.and_eq_true] at hc ⊢
      exact ⟨Co.okRoots_csubst h c1 hc.1, Co.okRoots_csubst h c2 hc.2⟩
  | _, _, _, _, _, _, h, .fldI p _ Q, hc => by
      simp only [Co.csubst, Co.okRoots, Bool.and_eq_true] at hc ⊢
      exact ⟨pathOkRoots_psubst (fun x hx => (h x hx).2) p hc.1, Co.okRoots_csubst h Q hc.2⟩
  | _, _, _, _, _, _, h, .snoc c e, hc => by
      simp only [Co.csubst, Co.okRoots, Bool.and_eq_true] at hc ⊢
      exact ⟨Co.okRoots_csubst h c hc.1, Elem.okRoots_csubst h e hc.2⟩

theorem Elem.okRoots_csubst : ∀ {s1 s2 n} {ok1 : BVar s1 .var → Bool} {ok2 : BVar s2 .var → Bool}
    {S : CoSub s1 s2},
    (∀ x, ok1 x = true → (S.co x).okRoots ok2 = true ∧ pathOkRoots ok2 (S.σ.var x) = true) →
    (e : Elem s1 n) → e.okRoots ok1 = true → (e.csubst S).okRoots ok2 = true
  | _, _, _, _, _, _, _, .top, _ | _, _, _, _, _, _, _, .bot, _ | _, _, _, _, _, _, _, .unfold, _
  | _, _, _, _, _, _, _, .unfoldFree, _ | _, _, _, _, _, _, _, .fold, _ | _, _, _, _, _, _, _, .andL, _
  | _, _, _, _, _, _, _, .andR, _ | _, _, _, _, _, _, _, .inl, _ | _, _, _, _, _, _, _, .inr, _
  | _, _, _, _, _, _, _, .distL, _ | _, _, _, _, _, _, _, .prj _, _
  | _, _, _, _, _, _, _, .outC _, _ | _, _, _, _, _, _, _, .cvar _, _ => rfl
  | _, _, _, _, _, _, h, .pair c d, hc | _, _, _, _, _, _, h, .case c d, hc
  | _, _, _, _, _, _, h, .typ _ c d, hc | _, _, _, _, _, _, h, .dn _ c d, hc => by
      simp only [Elem.csubst, Elem.okRoots, Bool.and_eq_true] at hc ⊢
      exact ⟨Co.okRoots_csubst h c hc.1, Co.okRoots_csubst h d hc.2⟩
  | _, _, _, _, _, _, h, .fld _ c, hc | _, _, _, _, _, _, h, .selS _ c, hc | _, _, _, _, _, _, h, .up _ c, hc
  | _, _, _, _, _, _, h, .inC _ c, hc | _, _, _, _, _, _, h, .conv c, hc
  | _, _, _, _, _, _, h, .fix c, hc => Co.okRoots_csubst h c hc
  | _, _, _, _, _, _, h, .all c d, hc => by
      simp only [Elem.csubst, Elem.okRoots, Bool.and_eq_true] at hc ⊢
      refine ⟨Co.okRoots_csubst h c hc.1, Co.okRoots_csubst (fun x hx => ?_) d hc.2⟩
      cases x with
      | here => exact ⟨rfl, rfl⟩
      | there y =>
          exact ⟨Co.okRoots_rename (fun _ h0 => h0) _ (h y hx).1,
            pathOkRoots_rename _ _ _ (fun _ h0 => h0) _ (h y hx).2⟩
  | _, _, _, _, _, _, h, .mu c, hc =>
      Co.okRoots_csubst (fun x hx => by
        cases x with
        | here => exact ⟨rfl, rfl⟩
        | there y =>
            exact ⟨Co.okRoots_rename (fun _ h0 => h0) _ (h y hx).1,
              pathOkRoots_rename _ _ _ (fun _ h0 => h0) _ (h y hx).2⟩) c hc

end

theorem CoTy.prodValid_of_typed {rt : Bool} {Γ : Ctx s} {Φ : CoEnv s n} {o : Option (Path s)}
    {c : Co s n} {src : Src s} {T : Ty s} (hc : CoTy rt Γ Φ o c src T) :
    ProdValid Γ.bare c = true := by
  induction hc with
  | id | var => rfl
  | both _ _ ih1 ih2 | bothRT _ _ ih1 ih2 | distBoth _ _ ih1 ih2 | sngl _ _ ih1 ih2 => exact band_intro ih1 ih2
  | fldI _ ih => exact ih
  | top _ ih | bot _ ih | unfold _ ih | unfoldFree _ ih | fold _ ih
  | andL _ ih | andR _ ih | inl _ ih | inr _ ih | distL _ ih
  | prj _ ih | outC _ _ ih | cvar _ _ _ ih => exact band_intro ih rfl
  | pair _ _ _ ih1 ih2 ih3 | case _ _ _ ih1 ih2 ih3 | typ _ _ _ ih1 ih2 ih3
  | dn _ _ _ ih1 ih2 ih3 => exact band_intro ih1 (band_intro ih2 ih3)
  | fld _ _ ih1 ih2 | selS _ _ ih1 ih2 | up _ _ ih1 ih2 | inC _ _ _ ih1 ih2 | conv _ _ _ ih1 ih2 =>
      exact band_intro ih1 ih2
  | all _ _ _ ih1 ih2 ih3 => exact band_intro ih1 (band_intro ih2 ih3)
  | mu _ _ _ ih1 ih2 => exact band_intro ih1 ih2
  | fix _ hsp _ _ ih1 _ => exact band_intro ih1 hsp
  | tyEq _ _ ih | pathEq _ _ ih => exact ih

theorem CoTy.subst0 {rt : Bool} {Γ : Ctx s} {Φ : CoEnv s n} {o o' : Option (Path s)}
    {body : Co s (n + 1)} {S T : Ty s}
    (hsp : ProdSpine Γ.bare body = true)
    (hbody : CoTy false Γ (Φ.cons (o', S, T)) o' body (.ty S) T)
    (hle : SubjLe o' o) :
    CoTy rt Γ Φ o (body.subst0 (.one (.fix body))) (.ty S) T := by
  refine ((hbody.csubstCo (f := Fin.cases (.one (.fix body)) (fun j => .one (.cvar j))) (fun i => ?_)).subj_mono hle).of_false
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨.fix .id hsp hbody (.inr rfl), hsp, Co.okRoots_all_true _⟩
  · rcases Φ j with ⟨oj, Sj, Tj⟩
    exact ⟨.cvar .id rfl (.inr rfl), rfl, rfl⟩

theorem CoTy.csubst {rt : Bool} {Γ1 : Ctx s1} {Γ2 : Ctx s2} {Φ : CoEnv s1 n} {S : CoSub s1 s2}
    (hok : CoSub.Ok Γ1 Γ2 S) {o : Option (Path s1)} {c : Co s1 n} {src : Src s1} {T : Ty s1}
    (hc : CoTy rt Γ1 Φ o c src T) :
    CoTy rt Γ2 (Φ.psubst S.σ) (o.map (·.subst S.σ)) (c.csubst S) (src.psubst S.σ) (T.subst S.σ) := by
  induction hc generalizing s2 with
  | id => exact .id
  | var => exact (hok.1 _).ofClosed.of_false
  | both _ _ ih1 ih2 => exact .both (ih1 hok) (ih2 hok)
  | bothRT _ _ ih1 ih2 => exact .bothRT (ih1 hok) (ih2 hok)
  | distBoth _ _ ih1 ih2 => exact .distBoth (ih1 hok) (ih2 hok)
  | fldI _ ih => exact .fldI (ih hok)
  | sngl _ _ ih1 ih2 => exact .sngl (ih1 hok) (ih2 hok)
  | top _ ih => exact .top (ih hok)
  | bot _ ih => exact .bot (ih hok)
  | unfold _ ih => rw [Ty.substPath_subst]; exact .unfold (ih hok)
  | unfoldFree _ ih =>
      have h' := ih hok
      simp only [Ty.subst, Ty.weaken_subst] at h'
      exact .unfoldFree h'
  | fold _ ih =>
      have h' := ih hok
      rw [Ty.substPath_subst] at h'
      exact .fold h'
  | andL _ ih => exact .andL (ih hok)
  | andR _ ih => exact .andR (ih hok)
  | pair _ _ _ ih1 ih2 ih3 => exact .pair (ih1 hok) (ih2 hok) (ih3 hok)
  | inl _ ih => exact .inl (ih hok)
  | inr _ ih => exact .inr (ih hok)
  | case _ _ _ ih1 ih2 ih3 => exact .case (ih1 hok) (ih2 hok) (ih3 hok)
  | distL _ ih => exact .distL (ih hok)
  | fld _ _ ih1 ih2 =>
      rename_i o0 _ _ a _ _ _ _ _
      have h2 := ih2 hok
      have hmap : Option.map (fun x => x.subst S.σ) (Option.map (fun p => Path.sel p a) o0) =
          Option.map (fun p => Path.sel p a) (Option.map (fun x => x.subst S.σ) o0) := by
        cases o0 <;> rfl
      rw [hmap] at h2
      exact .fld (ih1 hok) h2
  | prj _ ih => exact .prj (ih hok)
  | selS _ _ ih1 ih2 => exact .selS (ih1 hok) (ih2 hok)
  | typ _ _ _ ih1 ih2 ih3 => exact .typ (ih1 hok) (ih2 hok) (ih3 hok)
  | all _ _ _ ih1 ih2 ih3 =>
      have h3 := ih3 (hok.lift _)
      simp only [CoSub.lift] at h3
      rw [CoEnv.weaken_psubst] at h3
      exact .all (ih1 hok) (ih2 hok) h3
  | mu _ hokd _ ih1 ih2 =>
      have h2 := ih2 (hok.lift .top)
      simp only [CoSub.lift] at h2
      rw [CoEnv.weaken_psubst] at h2
      have hokd' : (Co.csubst _ S.lift).okRoots blockHere = true :=
        Co.okRoots_csubst (fun x hx => by
          cases x with
          | here => cases hx
          | there y =>
              refine ⟨Co.okRoots_rename (fun _ _ => rfl) _ (Co.okRoots_all_true _), ?_⟩
              exact pathOkRoots_rename _ _ _ (fun _ _ => rfl) _ (pathOkRoots_all_true (S.σ.var y))) _ hokd
      exact .mu (ih1 hok) hokd' h2
  | up _ _ ih1 ih2 => exact .up (ih1 hok) (ih2 hok)
  | dn _ _ _ ih1 ih2 ih3 => exact .dn (ih1 hok) (ih2 hok) (ih3 hok)
  | inC _ hdef _ ih1 ih2 => exact .inC (ih1 hok) (hdef.bareMap hok.bareMap) (ih2 hok)
  | outC _ hdef ih => exact .outC (ih hok) (hdef.bareMap hok.bareMap)
  | conv _ _ hr ih1 ih2 =>
      refine .conv (ih1 hok) (ih2 hok) ?_
      rcases hr with h | h
      · obtain ⟨r⟩ := h; exact .inl ⟨replSubst r S.σ⟩
      · obtain ⟨r⟩ := h; exact .inr ⟨replSubst r S.σ⟩
  | cvar _ hΦ hle ih =>
      rename_i o' _ _
      refine .cvar (o' := o'.map (·.subst S.σ)) (ih hok) (by simp only [CoEnv.psubst, hΦ]) ?_
      rcases hle with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
  | fix _ hsp _ hle ih1 ih2 =>
      have hsp' : ProdSpine Γ2.bare (Co.csubst _ S) = true :=
        ProdSpine_csubst
          (fun x hx => by obtain ⟨y, _, hco, hb, _⟩ := hok.2 x hx; exact ⟨y, hco, hb⟩)
          (fun x => (hok.1 x).prodValid_of_typed) _ hsp
      have h2 := ih2 hok
      rw [CoEnv.cons_psubst] at h2
      refine .fix (ih1 hok) hsp' h2 ?_
      rcases hle with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
  | tyEq _ hte ih => exact .tyEq (ih hok) (hte.bareMap hok.bareMap)
  | pathEq _ ha ih => exact .pathEq (ih hok) (ha.bareMap hok.bareMap)

end CoPDotSimp

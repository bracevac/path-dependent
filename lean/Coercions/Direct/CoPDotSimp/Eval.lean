import Coercions.Direct.CoPDotSimp.Subst

/-!
# CoPDotSimp Eval: canonical forms, preservation, progress, and `< ω^ω` termination

1. `TyEq` inversion lemmas and canonical forms for `Base` and `NF` under `Γ.WF`.
2. `CoTy` inversion helpers, `Step.preservation`, and `Step.progress`.
3. Unconditional constructive `< ω^ω` termination `Step.terminates` (zero typing assumption,
   strictly constructive via `Poly.polyLt_wf`) and `CoTy.normalizes`.
-/

namespace CoPDotSimp

open Paths.FCdot (Kind Sig BVar Rename Label Path PathSubst)
open CoPDotFix (Ty Dec Repl ReplDec)

/-! ## 1. `TyEq` inversion helpers and canonical forms for `Base` and `NF` -/

theorem TyEq.inv_bot {Γ : Ctx s} {S : Ty s} (h : TyEq Γ S .bot) : S = .bot := by
  have hS := h.toS
  cases S with
  | bot => rfl
  | rcd D => cases D <;> exact hS.elim
  | _ => exact hS.elim

theorem TyEq.inv_sngl {Γ : Ctx s} {S : Ty s} {q : Path s} (h : TyEq Γ S (.sngl q)) :
    ∃ q0, S = .sngl q0 ∧ AliasEq Γ q0 q := by
  have hS := h.toS
  cases S with
  | sngl q0 => exact ⟨q0, rfl, hS⟩
  | rcd D => cases D <;> exact hS.elim
  | _ => exact hS.elim

theorem TyEq.inv_typ {Γ : Ctx s} {S : Ty s} {A : Label} {S' T' : Ty s}
    (h : TyEq Γ S (.rcd (.typ A S' T'))) :
    ∃ S1 T1, S = .rcd (.typ A S1 T1) ∧ TyEq Γ S1 S' ∧ TyEq Γ T1 T' := by
  have hS := h.toS
  cases S with
  | rcd D =>
      cases D with
      | typ B S1 T1 => obtain ⟨rfl, h1, h2⟩ := hS; exact ⟨S1, T1, rfl, h1, h2⟩
      | trm _ _ => exact hS.elim
  | _ => exact hS.elim

theorem TyEq.inv_trm {Γ : Ctx s} {S : Ty s} {a : Label} {T' : Ty s}
    (h : TyEq Γ S (.rcd (.trm a T'))) :
    ∃ T1, S = .rcd (.trm a T1) ∧ TyEq Γ T1 T' := by
  have hS := h.toS
  cases S with
  | rcd D =>
      cases D with
      | trm b T1 => obtain ⟨rfl, h1⟩ := hS; exact ⟨T1, rfl, h1⟩
      | typ _ _ _ => exact hS.elim
  | _ => exact hS.elim

theorem TyEq.inv_sel {Γ : Ctx s} {S : Ty s} {q : Path s} {A : Label}
    (h : TyEq Γ S (.sel q A)) : ∃ q0, S = .sel q0 A ∧ AliasEq Γ q0 q := by
  have hS := h.toS
  cases S with
  | sel q0 B => obtain ⟨rfl, ha⟩ := hS; exact ⟨q0, rfl, ha⟩
  | rcd D => cases D <;> exact hS.elim
  | _ => exact hS.elim

theorem TyEq.inv_mu {Γ : Ctx s} {S : Ty s} {T' : Ty (s,x)}
    (h : TyEq Γ S (.mu T')) : ∃ T0, S = .mu T0 ∧ TyEq (Γ.cons .top false) T0 T' := by
  have hS := h.toS
  cases S with
  | mu T0 => exact ⟨T0, rfl, hS⟩
  | rcd D => cases D <;> exact hS.elim
  | _ => exact hS.elim

theorem TyEq.inv_and {Γ : Ctx s} {S T1 T2 : Ty s}
    (h : TyEq Γ S (.and T1 T2)) : ∃ S1 S2, S = .and S1 S2 ∧ TyEq Γ S1 T1 ∧ TyEq Γ S2 T2 := by
  have hS := h.toS
  cases S with
  | and S1 S2 => exact ⟨S1, S2, rfl, hS.1, hS.2⟩
  | rcd D => cases D <;> exact hS.elim
  | _ => exact hS.elim

theorem TyEq.inv_or {Γ : Ctx s} {S T1 T2 : Ty s}
    (h : TyEq Γ S (.or T1 T2)) : ∃ S1 S2, S = .or S1 S2 ∧ TyEq Γ S1 T1 ∧ TyEq Γ S2 T2 := by
  have hS := h.toS
  cases S with
  | or S1 S2 => exact ⟨S1, S2, rfl, hS.1, hS.2⟩
  | rcd D => cases D <;> exact hS.elim
  | _ => exact hS.elim

theorem TyEq.inv_all {Γ : Ctx s} {S S' : Ty s} {T' : Ty (s,x)}
    (h : TyEq Γ S (.all S' T')) :
    ∃ S1 T1, S = .all S1 T1 ∧ TyEq Γ S1 S' ∧ TyEq (Γ.cons .top false) T1 T' := by
  have hS := h.toS
  cases S with
  | all S1 T1 => exact ⟨S1, T1, rfl, hS.1, hS.2⟩
  | rcd D => cases D <;> exact hS.elim
  | _ => exact hS.elim

theorem Record.comp_shape : ∀ {s} {R : Ty s}, Record R → ∀ {C : Ty s}, Comp R C →
    (∃ A U, C = .rcd (.typ A U U)) ∨ (∃ a T, C = .rcd (.trm a T)) ∨ (∃ C1 C2, C = .and C1 C2)
  | _, _, .typ, _, .refl => .inl ⟨_, _, rfl⟩
  | _, _, .fldVal _, _, .refl => .inr (.inl ⟨_, _, rfl⟩)
  | _, _, .fldSngl, _, .refl => .inr (.inl ⟨_, _, rfl⟩)
  | _, _, .and _ _ _, _, .refl => .inr (.inr ⟨_, _, rfl⟩)
  | _, _, .and hr1 _ _, _, .left hc => Record.comp_shape hr1 hc
  | _, _, .and _ hr2 _, _, .right hc => Record.comp_shape hr2 hc

theorem AliasStar.sel {Γ : Ctx s} {p q : Path s} (h : AliasStar Γ p q) (a : Label) :
    AliasStar Γ (.sel p a) (.sel q a) := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.sel hs) ih

theorem AliasStar.to_eq {Γ : Ctx s} {p q : Path s} (h : AliasStar Γ p q) : AliasEq Γ p q := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .trans (.step hs) ih

private theorem CoEnv.eq_empty_of_zero {s : Sig} (Φ : CoEnv s 0) : Φ = CoEnv.empty :=
  funext (fun i => Fin.elim0 i)

private theorem CoTy.of_zero_env {rt : Bool} {Γ : Ctx s} {Φ : CoEnv s 0} {o : Option (Path s)} {c : Co s 0}
    {src : Src s} {T : Ty s} (h : CoTy rt Γ Φ o c src T) : CoTy true Γ CoEnv.empty o c src T := by
  rw [← CoEnv.eq_empty_of_zero Φ]; exact h.to_true

private theorem CoTy.of_zero_env_rt {rt : Bool} {Γ : Ctx s} {Φ : CoEnv s 0} {o : Option (Path s)} {c : Co s 0}
    {src : Src s} {T : Ty s} (h : CoTy rt Γ Φ o c src T) : CoTy rt Γ CoEnv.empty o c src T := by
  rw [← CoEnv.eq_empty_of_zero Φ]; exact h

/-- Canonical form of a well-typed `Base` coercion under `Γ.WF`. -/
inductive BaseInfo (Γ : Ctx s) (p : Path s) (T : Ty s) : Prop where
  | node (r : Path s) (U : Ty s) :
      AliasStar Γ p r → Γ.nodeTy r = some U → ValShape U → TyEq Γ U T → BaseInfo Γ p T
  | comp (r : Path s) (R : Ty (s,x)) (C : Ty s) :
      AliasStar Γ p r → Γ.nodeTy r = some (.mu R) → Record R →
      Comp (R.substPath r) C → TyEq Γ C T → BaseInfo Γ p T
  | sngl (q : Path s) :
      AliasEq Γ p q → TyEq Γ (.sngl q) T → BaseInfo Γ p T

theorem BaseInfo.tyEq {Γ : Ctx s} {p : Path s} {S T : Ty s}
    (h : BaseInfo Γ p S) (hte : TyEq Γ S T) : BaseInfo Γ p T := by
  cases h with
  | node r U hs hn hsh hte0 => exact .node r U hs hn hsh (hte0.trans hte)
  | comp r R C hs hn hr hc hte0 => exact .comp r R C hs hn hr hc (hte0.trans hte)
  | sngl q ha hte0 => exact .sngl q ha (hte0.trans hte)

theorem BaseInfo.pathEq {Γ : Ctx s} {p q : Path s} {T : Ty s}
    (h : BaseInfo Γ q T) (ha : AliasEq Γ p q) : BaseInfo Γ p T := by
  cases h with
  | node r U hs hn hsh hte => exact .node r U ((ha.reaches_node_iff hn).mpr hs) hn hsh hte
  | comp r R C hs hn hr hc hte => exact .comp r R C ((ha.reaches_node_iff hn).mpr hs) hn hr hc hte
  | sngl q0 ha0 hte => exact .sngl q0 (ha.trans ha0) hte

private theorem Co.append_id_left : ∀ {s n} (c : Co s n), Co.id.append c = c
  | _, _, .id | _, _, .var _ | _, _, .both _ _ | _, _, .distBoth _ _
  | _, _, .fldI _ _ _ | _, _, .sngl _ _ => rfl
  | _, _, .snoc c _ => by simp only [Co.append, Co.append_id_left c]

theorem Base.of_wf {Γ : Ctx s} (hwf : Γ.WF) {p : Path s} {b : Co s 0} {T : Ty s}
    (hb : Base b) (hc : CoTy true Γ CoEnv.empty (some p) b (.path p) T) : BaseInfo Γ p T := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o : Option (Path s')} {c : Co s' n'}
      {src : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o c src U →
      ∀ (h0 : n' = 0) (p' : Path s'), Γ'.WF → o = some p' → src = .path p' → Base (h0 ▸ c) → BaseInfo Γ' p' U from
    this hc rfl p hwf rfl rfl hb
  intro rt' s' n' Γ' Φ' o c src U hc'
  induction hc' with
  | var =>
      intro h0 p' hwf' ho hsrc hb'
      subst h0; cases ho; cases hsrc; clear hb'
      rename_i s0 Γ0 x Φ0
      obtain ⟨hbx, hsh⟩ := hwf' x
      have hn : Γ0.nodeTy (.var x) = some (Γ0.lookup x) := by
        simp only [Ctx.nodeTy, hbx, ↓reduceIte]
        generalize hl : Γ0.lookup x = Tx at hsh ⊢
        cases hsh <;> rfl
      exact .node (.var x) (Γ0.lookup x) .refl hn hsh .refl
  | unfold _ ih =>
      intro h0 p' hwf' ho hsrc hb'
      subst h0; cases ho
      cases hb' with | unfold hb0 =>
      cases ih rfl _ hwf' rfl hsrc hb0 with
      | node r U hs hn hsh hte =>
          obtain ⟨T0, hU, hte_body⟩ := hte.inv_mu
          subst hU
          cases hsh with | mu hr =>
          exact .comp r T0 _ hs hn hr .refl (TyEq.substPath_both hte_body hs.to_eq.symm)
      | comp r R C hs hn hr hcomp hte =>
          obtain ⟨_, hC, _⟩ := hte.inv_mu
          subst hC
          rcases Record.comp_shape (hr.subst (PathSubst.one r)) hcomp with
            ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      | sngl _ _ hte => obtain ⟨_, h, _⟩ := hte.inv_mu; cases h
  | andL _ ih =>
      intro h0 p' hwf' ho hsrc hb'
      subst h0; cases hb' with | andL hb0 =>
      cases ih rfl p' hwf' ho hsrc hb0 with
      | node _ _ _ _ hsh hte => obtain ⟨_, _, h, _, _⟩ := hte.inv_and; subst h; cases hsh
      | comp r R C hs hn hr hcomp hte =>
          obtain ⟨C1, C2, rfl, h1, _⟩ := hte.inv_and
          exact .comp r R C1 hs hn hr (hcomp.trans (.left .refl)) h1
      | sngl _ _ hte => obtain ⟨_, _, h, _, _⟩ := hte.inv_and; cases h
  | andR _ ih =>
      intro h0 p' hwf' ho hsrc hb'
      subst h0; cases hb' with | andR hb0 =>
      cases ih rfl p' hwf' ho hsrc hb0 with
      | node _ _ _ _ hsh hte => obtain ⟨_, _, h, _, _⟩ := hte.inv_and; subst h; cases hsh
      | comp r R C hs hn hr hcomp hte =>
          obtain ⟨C1, C2, rfl, _, h2⟩ := hte.inv_and
          exact .comp r R C2 hs hn hr (hcomp.trans (.right .refl)) h2
      | sngl _ _ hte => obtain ⟨_, _, h, _, _⟩ := hte.inv_and; cases h
  | prj _ ih =>
      intro h0 p' hwf' ho hsrc hb'
      subst h0; cases ho; cases hsrc
      cases hb' with | prj hb0 =>
      cases ih rfl _ hwf' rfl rfl hb0 with
      | node _ _ _ _ hsh hte => obtain ⟨_, h, _⟩ := hte.inv_trm; subst h; cases hsh
      | comp r R C hs hn hr hcomp hte =>
          obtain ⟨Cf, rfl, htef⟩ := hte.inv_trm
          obtain ⟨hfm, hshf⟩ := fieldMember_of_comp_fld (hr.subst (PathSubst.one r)) hcomp
          rcases hshf with hv | ⟨q, rfl⟩
          · refine .node (.sel r _) Cf (hs.sel _) ?_ hv htef
            simp only [Ctx.nodeTy, hn, Ty.substPath, hfm]
            cases hv <;> rfl
          · exact .sngl q ((hs.sel _).to_eq.trans (.step (.base hn hfm))) htef
      | sngl _ _ hte => obtain ⟨_, h, _⟩ := hte.inv_trm; cases h
  | tyEq _ hte ih =>
      intro h0 p' hwf' ho hsrc hb'
      exact (ih h0 p' hwf' ho hsrc hb').tyEq hte
  | pathEq _ ha ih =>
      intro h0 p' hwf' ho hsrc hb'
      cases ho; cases hsrc
      exact (ih h0 _ hwf' rfl rfl hb').pathEq ha
  | id | both | bothRT | distBoth | fldI | sngl | top | bot | unfoldFree | fold | pair
  | inl | inr | case | distL | fld | selS | typ | all | mu | up | dn | inC | outC
  | conv | cvar | fix =>
      intro h0 _ _ _ _ hb'; subst h0; cases hb'

theorem Base.not_none {rt : Bool} {Γ : Ctx s} {Φ : CoEnv s 0} {b : Co s 0} {src : Src s} {T : Ty s}
    (hb : Base b) (hc : CoTy rt Γ Φ none b src T) : False := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o : Option (Path s')} {c : Co s' n'}
      {src' : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o c src' U →
      ∀ (h0 : n' = 0), o = none → Base (h0 ▸ c) → False from
    this hc rfl rfl hb
  intro rt' s' n' Γ' Φ' o c src' U hc'
  induction hc' with
  | var | unfold | prj | pathEq => intro _ ho _; cases ho
  | andL _ ih =>
      intro h0 ho hb'; subst h0
      cases hb' with | andL hb0 => exact ih rfl ho hb0
  | andR _ ih =>
      intro h0 ho hb'; subst h0
      cases hb' with | andR hb0 => exact ih rfl ho hb0
  | tyEq _ _ ih => exact ih
  | _ => intro h0 _ hb'; subst h0; cases hb'

theorem Base.not_bot {Γ : Ctx s} (hwf : Γ.WF) {p : Path s} {b : Co s 0}
    (hb : Base b) (hc : CoTy true Γ CoEnv.empty (some p) b (.path p) .bot) : False := by
  cases Base.of_wf hwf hb hc with
  | node _ _ _ _ hsh hte => have h := hte.inv_bot; subst h; cases hsh
  | comp r _ _ _ _ hr hcomp hte =>
      have h := hte.inv_bot; subst h
      rcases Record.comp_shape (hr.subst (PathSubst.one r)) hcomp with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | sngl _ _ hte => cases hte.inv_bot

theorem Base.not_or {Γ : Ctx s} (hwf : Γ.WF) {p : Path s} {b : Co s 0} {S1 S2 : Ty s}
    (hb : Base b) (hc : CoTy true Γ CoEnv.empty (some p) b (.path p) (.or S1 S2)) : False := by
  cases Base.of_wf hwf hb hc with
  | node _ _ _ _ hsh hte => obtain ⟨_, _, h, _, _⟩ := hte.inv_or; subst h; cases hsh
  | comp r _ _ _ _ hr hcomp hte =>
      obtain ⟨_, _, h, _, _⟩ := hte.inv_or; subst h
      rcases Record.comp_shape (hr.subst (PathSubst.one r)) hcomp with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | sngl _ _ hte => obtain ⟨_, _, h, _, _⟩ := hte.inv_or; cases h

theorem Base.not_sel {Γ : Ctx s} (hwf : Γ.WF) {p q : Path s} {A : Label} {b : Co s 0}
    (hb : Base b) (hc : CoTy true Γ CoEnv.empty (some p) b (.path p) (.sel q A)) : False := by
  cases Base.of_wf hwf hb hc with
  | node _ _ _ _ hsh hte => obtain ⟨_, h, _⟩ := hte.inv_sel; subst h; cases hsh
  | comp r _ _ _ _ hr hcomp hte =>
      obtain ⟨_, h, _⟩ := hte.inv_sel; subst h
      rcases Record.comp_shape (hr.subst (PathSubst.one r)) hcomp with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | sngl _ _ hte => obtain ⟨_, h, _⟩ := hte.inv_sel; cases h

theorem Base.of_sngl {Γ : Ctx s} (hwf : Γ.WF) {p q : Path s} {b : Co s 0}
    (hb : Base b) (hc : CoTy true Γ CoEnv.empty (some p) b (.path p) (.sngl q)) : AliasEq Γ p q := by
  cases Base.of_wf hwf hb hc with
  | node _ _ _ _ hsh hte => obtain ⟨_, h, _⟩ := hte.inv_sngl; subst h; cases hsh
  | comp r _ _ _ _ hr hcomp hte =>
      obtain ⟨_, h, _⟩ := hte.inv_sngl; subst h
      rcases Record.comp_shape (hr.subst (PathSubst.one r)) hcomp with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | sngl q0 ha hte =>
      obtain ⟨q1, hq, ha1⟩ := hte.inv_sngl; cases hq; exact ha.trans ha1

theorem Base.of_typ {Γ : Ctx s} (hwf : Γ.WF) {p : Path s} {A : Label} {S T : Ty s} {b : Co s 0}
    (hb : Base b) (hc : CoTy true Γ CoEnv.empty (some p) b (.path p) (.rcd (.typ A S T))) :
    ∃ T0, Γ.Defs p A T0 ∧ TyEq Γ T0 S ∧ TyEq Γ T0 T := by
  cases Base.of_wf hwf hb hc with
  | node _ _ _ _ hsh hte => obtain ⟨_, _, h, _, _⟩ := hte.inv_typ; subst h; cases hsh
  | sngl _ _ hte => obtain ⟨_, _, h, _, _⟩ := hte.inv_typ; cases h
  | comp r R C hs hn hr hcomp hte =>
      obtain ⟨S0, T0, rfl, hteS, hteT⟩ := hte.inv_typ
      obtain ⟨rfl, hmem⟩ := member_of_comp_typ (hr.subst (PathSubst.one r)) hcomp
      rw [member_subst] at hmem
      cases hm0 : member R A with
      | none => rw [hm0] at hmem; cases hmem
      | some U =>
          rw [hm0] at hmem; cases hmem
          exact ⟨U.substPath r, ⟨r, R, U, hs, hn, hr, hm0, rfl⟩, hteS, hteT⟩

theorem Base.of_mu {Γ : Ctx s} (hwf : Γ.WF) {p : Path s} {T : Ty (s,x)} {b : Co s 0}
    (hb : Base b) (hc : CoTy true Γ CoEnv.empty (some p) b (.path p) (.mu T)) :
    ∃ r R, AliasStar Γ p r ∧ Γ.nodeTy r = some (.mu R) ∧ Record R ∧ TyEq Γ (.mu R) (.mu T) := by
  cases Base.of_wf hwf hb hc with
  | node r U hs hn hsh hte =>
      obtain ⟨R, rfl, _⟩ := hte.inv_mu
      cases hsh with | mu hr => exact ⟨r, R, hs, hn, hr, hte⟩
  | comp r _ _ _ _ hr hcomp hte =>
      obtain ⟨_, h, _⟩ := hte.inv_mu; subst h
      rcases Record.comp_shape (hr.subst (PathSubst.one r)) hcomp with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | sngl _ _ hte => obtain ⟨_, h, _⟩ := hte.inv_mu; cases h

theorem Base.of_all {Γ : Ctx s} (hwf : Γ.WF) {p : Path s} {S : Ty s} {T : Ty (s,x)} {b : Co s 0}
    (hb : Base b) (hc : CoTy true Γ CoEnv.empty (some p) b (.path p) (.all S T)) :
    ∃ r S0 T0, AliasStar Γ p r ∧ Γ.nodeTy r = some (.all S0 T0) ∧ TyEq Γ (.all S0 T0) (.all S T) := by
  cases Base.of_wf hwf hb hc with
  | node r U hs hn hsh hte =>
      obtain ⟨S0, T0, rfl, _, _⟩ := hte.inv_all
      cases hsh with | all => exact ⟨r, S0, T0, hs, hn, hte⟩
  | comp r _ _ _ _ hr hcomp hte =>
      obtain ⟨_, _, h, _, _⟩ := hte.inv_all; subst h
      rcases Record.comp_shape (hr.subst (PathSubst.one r)) hcomp with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | sngl _ _ hte => obtain ⟨_, _, h, _, _⟩ := hte.inv_all; cases h

theorem Base.of_fld {Γ : Ctx s} (hwf : Γ.WF) {p : Path s} {a : Label} {T : Ty s} {b : Co s 0}
    (hb : Base b) (hc : CoTy true Γ CoEnv.empty (some p) b (.path p) (.rcd (.trm a T))) :
    ∃ r R C, AliasStar Γ p r ∧ Γ.nodeTy r = some (.mu R) ∧ Record R ∧
      fieldMember (R.substPath r) a = some C ∧ (ValShape C ∨ ∃ q, C = .sngl q) ∧ TyEq Γ C T := by
  cases Base.of_wf hwf hb hc with
  | node _ _ _ _ hsh hte => obtain ⟨_, h, _⟩ := hte.inv_trm; subst h; cases hsh
  | sngl _ _ hte => obtain ⟨_, h, _⟩ := hte.inv_trm; cases h
  | comp r R C hs hn hr hcomp hte =>
      obtain ⟨Cf, rfl, htef⟩ := hte.inv_trm
      obtain ⟨hfm, hshf⟩ := fieldMember_of_comp_fld (hr.subst (PathSubst.one r)) hcomp
      exact ⟨r, R, Cf, hs, hn, hr, hfm, hshf, htef⟩

/-! ### `NF` canonical forms (grounded paths and ungrounded lambda coercions) -/

abbrev EvalSrc (o : Option (Path s)) (src : Src s) : Prop :=
  (∃ p, o = some p ∧ src = .path p) ∨ (o = none ∧ ∃ S0 T0, src = .ty (.all S0 T0))

abbrev ValidSrc (o : Option (Path s)) (src : Src s) : Prop :=
  (∃ p, o = some p ∧ src = .path p) ∨ (o = none ∧ ∃ S, src = .ty S)

theorem EvalSrc.toValid {o : Option (Path s)} {src : Src s} (h : EvalSrc o src) : ValidSrc o src := by
  rcases h with h | ⟨ho, S0, T0, hsrc⟩
  · exact .inl h
  · exact .inr ⟨ho, .all S0 T0, hsrc⟩

inductive SubjAlias (Γ : Ctx s) : Option (Path s) → Src s → Option (Path s) → Src s → Prop where
  | refl : SubjAlias Γ o src o src
  | path : AliasEq Γ p q → SubjAlias Γ (some p) (.path p) (some q) (.path q)

theorem SubjAlias.trans {Γ : Ctx s} {o1 o2 o3 : Option (Path s)} {src1 src2 src3 : Src s}
    (h1 : SubjAlias Γ o1 src1 o2 src2) (h2 : SubjAlias Γ o2 src2 o3 src3) :
    SubjAlias Γ o1 src1 o3 src3 := by
  cases h1 with
  | refl => exact h2
  | path ha1 =>
      cases h2 with
      | refl => exact .path ha1
      | path ha2 => exact .path (ha1.trans ha2)

theorem SubjAlias.coTy {Γ : Ctx s} {Φ : CoEnv s n} {o1 o2 : Option (Path s)}
    {src1 src2 : Src s} {c : Co s n} {T : Ty s}
    (h : SubjAlias Γ o1 src1 o2 src2) (hc : CoTy true Γ Φ o2 c src2 T) :
    CoTy true Γ Φ o1 c src1 T := by
  cases h with
  | refl => exact hc
  | path ha => exact .pathEq hc ha

theorem NF.not_bot {Γ : Ctx s} (hwf : Γ.WF) {o : Option (Path s)} {src : Src s} {c : Co s 0}
    (heval : EvalSrc o src) (hn : NF c) (hc : CoTy true Γ CoEnv.empty o c src .bot) : False := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o' : Option (Path s')} {c' : Co s' n'}
      {src' : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o' c' src' U →
      ∀ (h0 : n' = 0), Γ'.WF → EvalSrc o' src' → U = .bot → NF (h0 ▸ c') → False from
    this hc rfl hwf heval rfl hn
  intro rt' s' n' Γ' Φ' o' c' src' U hc'
  induction hc' with
  | var =>
      intro h0 hwf' _ hU hn'; subst h0
      cases hn' with | base hb => exact Base.not_bot hwf' hb (by rw [← hU]; exact .var)
  | unfold hc0 _ =>
      intro h0 hwf' heval' hU hn'; subst h0
      rcases heval' with ⟨p', ho, hsrc⟩ | ⟨ho, _⟩
      · cases ho; cases hsrc
        cases hn' with | base hb => exact Base.not_bot hwf' hb (by rw [← hU]; exact (CoTy.unfold hc0).of_zero_env)
      · cases ho
  | andL hc0 _ =>
      intro h0 hwf' heval' hU hn'; subst h0
      cases hn' with | base hb =>
      rcases heval' with ⟨p', rfl, rfl⟩ | ⟨rfl, _⟩
      · exact Base.not_bot hwf' hb (by rw [← hU]; exact (CoTy.andL hc0).of_zero_env)
      · exact Base.not_none hb (CoTy.andL hc0).of_zero_env
  | andR hc0 _ =>
      intro h0 hwf' heval' hU hn'; subst h0
      cases hn' with | base hb =>
      rcases heval' with ⟨p', rfl, rfl⟩ | ⟨rfl, _⟩
      · exact Base.not_bot hwf' hb (by rw [← hU]; exact (CoTy.andR hc0).of_zero_env)
      · exact Base.not_none hb (CoTy.andR hc0).of_zero_env
  | prj hc0 _ =>
      intro h0 hwf' _ hU hn'; subst h0
      cases hn' with | base hb => exact Base.not_bot hwf' hb (by rw [← hU]; exact (CoTy.prj hc0).of_zero_env)
  | both | bothRT | fldI | top | fold | pair | inl | inr | fld | selS | typ | all | mu | inC =>
      intro _ _ _ hU _; cases hU
  | distBoth | sngl | bot | unfoldFree | case | distL | up | dn | outC | conv | cvar | fix =>
      intro h0 _ _ _ hn'; subst h0; cases hn' with | base hb => cases hb
  | id =>
      intro _ _ heval' hU _
      rcases heval' with ⟨_, _, hsrc⟩ | ⟨_, _, _, hsrc⟩ <;> cases hsrc
      cases hU
  | tyEq _ hte ih =>
      intro h0 hwf' heval' hU hn'
      subst hU
      exact ih h0 hwf' heval' hte.inv_bot hn'
  | pathEq _ _ ih =>
      intro h0 hwf' _ hU hn'
      exact ih h0 hwf' (.inl ⟨_, rfl, rfl⟩) hU hn'

theorem NF.of_sngl {Γ : Ctx s} (hwf : Γ.WF) {p q : Path s} {k : Co s 0}
    (hn : NF k) (hk : CoTy true Γ CoEnv.empty (some p) k (.path p) (.sngl q)) : AliasEq Γ p q := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o : Option (Path s')} {c' : Co s' n'}
      {src : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o c' src U →
      ∀ (h0 : n' = 0) (p' q' : Path s'), Γ'.WF → o = some p' → src = .path p' → U = .sngl q' →
        NF (h0 ▸ c') → AliasEq Γ' p' q' from
    this hk rfl p q hwf rfl rfl rfl hn
  intro rt' s' n' Γ' Φ' o c' src U hk'
  induction hk' with
  | var =>
      intro h0 p' q' hwf' ho hsrc hU hn'
      subst h0; cases ho; cases hsrc
      cases hn' with | base hb => exact Base.of_sngl hwf' hb (by rw [← hU]; exact .var)
  | unfold hk0 _ =>
      intro h0 p' q' hwf' ho hsrc hU hn'
      subst h0; cases ho; cases hsrc
      cases hn' with | base hb => exact Base.of_sngl hwf' hb (by rw [← hU]; exact (CoTy.unfold hk0).of_zero_env)
  | andL hk0 _ =>
      intro h0 p' q' hwf' ho hsrc hU hn'
      subst h0; cases ho; cases hsrc
      cases hn' with | base hb => exact Base.of_sngl hwf' hb (by rw [← hU]; exact (CoTy.andL hk0).of_zero_env)
  | andR hk0 _ =>
      intro h0 p' q' hwf' ho hsrc hU hn'
      subst h0; cases ho; cases hsrc
      cases hn' with | base hb => exact Base.of_sngl hwf' hb (by rw [← hU]; exact (CoTy.andR hk0).of_zero_env)
  | prj hk0 _ =>
      intro h0 p' q' hwf' ho hsrc hU hn'
      subst h0; cases ho; cases hsrc
      cases hn' with | base hb => exact Base.of_sngl hwf' hb (by rw [← hU]; exact (CoTy.prj hk0).of_zero_env)
  | selS _ _ ih _ =>
      intro h0 p' q' hwf' ho hsrc hU hn'
      subst h0; cases ho; cases hsrc; cases hU
      cases hn' with
      | base hb => cases hb
      | selS hn0 => exact (ih rfl _ _ hwf' rfl rfl rfl hn0).sel _
  | both | bothRT | fldI | top | fold | pair | inl | inr | fld | typ | all | mu | inC =>
      intro _ _ _ _ _ _ hU _; cases hU
  | distBoth | sngl | bot | unfoldFree | case | distL | up | dn | outC | conv | cvar | fix =>
      intro h0 _ _ _ _ _ _ hn'; subst h0; cases hn' with | base hb => cases hb
  | id => intro _ _ _ _ _ hsrc _ _; cases hsrc
  | tyEq _ hte ih =>
      intro h0 p' q' hwf' ho hsrc hU hn'
      subst hU
      obtain ⟨q0, hS0, ha⟩ := hte.inv_sngl
      exact (ih h0 p' q0 hwf' ho hsrc hS0 hn').trans ha
  | pathEq _ ha ih =>
      intro h0 p' q' hwf' ho hsrc hU hn'
      cases ho; cases hsrc
      exact ha.trans (ih h0 _ q' hwf' rfl rfl hU hn')

theorem NF.of_typ {Γ : Ctx s} {p : Path s} {A : Label} {S T : Ty s} {k : Co s 0}
    (hn : NF k) (hk : CoTy true Γ CoEnv.empty (some p) k (.path p) (.rcd (.typ A S T))) :
    Base k ∨ ∃ k0 d1 d2, k = .snoc k0 (.typ A d1 d2) ∧ NF k0 := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o : Option (Path s')} {c' : Co s' n'}
      {src : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o c' src U →
      ∀ (h0 : n' = 0) (p' : Path s') (A' : Label) (S' T' : Ty s'),
        o = some p' → src = .path p' → U = .rcd (.typ A' S' T') → NF (h0 ▸ c') →
        Base (h0 ▸ c') ∨ ∃ k0 d1 d2, (h0 ▸ c') = .snoc k0 (.typ A' d1 d2) ∧ NF k0 from
    this hk rfl p A S T rfl rfl rfl hn
  intro rt' s' n' Γ' Φ' o c' src U hk'
  induction hk' with
  | var | unfold | andL | andR | prj =>
      intro h0 _ _ _ _ _ _ _ hn'; subst h0; cases hn' with | base hb => exact .inl hb
  | typ _ _ _ =>
      intro h0 _ _ _ _ _ _ hU hn'; subst h0; cases hU
      cases hn' with | base hb => cases hb | typ hn0 => exact .inr ⟨_, _, _, rfl, hn0⟩
  | both | bothRT | fldI | top | fold | pair | inl | inr | fld | selS | all | mu | inC =>
      intro _ _ _ _ _ _ _ hU _; cases hU
  | distBoth | sngl | bot | unfoldFree | case | distL | up | dn | outC | conv | cvar | fix =>
      intro h0 _ _ _ _ _ _ _ hn'; subst h0; cases hn' with | base hb => cases hb
  | id => intro _ _ _ _ _ _ hsrc _ _; cases hsrc
  | tyEq _ hte ih =>
      intro h0 p' A' S' T' ho hsrc hU hn'
      subst hU
      obtain ⟨S1, T1, hS0, _, _⟩ := hte.inv_typ
      exact ih h0 p' A' S1 T1 ho hsrc hS0 hn'
  | pathEq _ _ ih =>
      intro h0 p' A' S' T' ho hsrc hU hn'
      cases ho; cases hsrc
      exact ih h0 _ A' S' T' rfl rfl hU hn'

theorem NF.of_sel {Γ : Ctx s} (hwf : Γ.WF) {o : Option (Path s)} {src : Src s} {q : Path s} {A : Label} {c : Co s 0}
    (heval : EvalSrc o src) (hn : NF c) (hc : CoTy true Γ CoEnv.empty o c src (.sel q A)) :
    ∃ c0 d, c = .snoc c0 (.inC A d) ∧ NF c0 := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o' : Option (Path s')} {c' : Co s' n'}
      {src' : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o' c' src' U →
      ∀ (h0 : n' = 0) (q' : Path s') (A' : Label),
        Γ'.WF → EvalSrc o' src' → U = .sel q' A' → NF (h0 ▸ c') →
        ∃ c0 d, (h0 ▸ c') = .snoc c0 (.inC A' d) ∧ NF c0 from
    this hc rfl q A hwf heval rfl hn
  intro rt' s' n' Γ' Φ' o' c' src' U hc'
  induction hc' with
  | var =>
      intro h0 q' A' hwf' _ hU hn'; subst h0
      cases hn' with | base hb => exact (Base.not_sel hwf' hb (by rw [← hU]; exact .var)).elim
  | unfold hc0 _ =>
      intro h0 q' A' hwf' heval' hU hn'; subst h0
      rcases heval' with ⟨p', ho, hsrc⟩ | ⟨ho, _⟩
      · cases ho; cases hsrc
        cases hn' with | base hb => exact (Base.not_sel hwf' hb (by rw [← hU]; exact (CoTy.unfold hc0).of_zero_env)).elim
      · cases ho
  | andL hc0 _ =>
      intro h0 q' A' hwf' heval' hU hn'; subst h0
      cases hn' with | base hb =>
      rcases heval' with ⟨p', rfl, rfl⟩ | ⟨rfl, _⟩
      · exact (Base.not_sel hwf' hb (by rw [← hU]; exact (CoTy.andL hc0).of_zero_env)).elim
      · exact (Base.not_none hb (CoTy.andL hc0).of_zero_env).elim
  | andR hc0 _ =>
      intro h0 q' A' hwf' heval' hU hn'; subst h0
      cases hn' with | base hb =>
      rcases heval' with ⟨p', rfl, rfl⟩ | ⟨rfl, _⟩
      · exact (Base.not_sel hwf' hb (by rw [← hU]; exact (CoTy.andR hc0).of_zero_env)).elim
      · exact (Base.not_none hb (CoTy.andR hc0).of_zero_env).elim
  | prj hc0 _ =>
      intro h0 q' A' hwf' _ hU hn'; subst h0
      cases hn' with | base hb => exact (Base.not_sel hwf' hb (by rw [← hU]; exact (CoTy.prj hc0).of_zero_env)).elim
  | inC _ _ _ =>
      intro h0 _ _ _ _ hU hn'; subst h0; cases hU
      cases hn' with | base hb => cases hb | inC hn0 => exact ⟨_, _, rfl, hn0⟩
  | both | bothRT | fldI | top | fold | pair | inl | inr | fld | selS | typ | all | mu =>
      intro _ _ _ _ _ hU _; cases hU
  | distBoth | sngl | bot | unfoldFree | case | distL | up | dn | outC | conv | cvar | fix =>
      intro h0 _ _ _ _ _ hn'; subst h0; cases hn' with | base hb => cases hb
  | id =>
      intro _ _ _ _ heval' hU _
      rcases heval' with ⟨_, _, hsrc⟩ | ⟨_, _, _, hsrc⟩ <;> cases hsrc
      cases hU
  | tyEq _ hte ih =>
      intro h0 q' A' hwf' heval' hU hn'
      subst hU
      obtain ⟨q0, hS0, _⟩ := hte.inv_sel
      exact ih h0 q0 A' hwf' heval' hS0 hn'
  | pathEq _ _ ih =>
      intro h0 q' A' hwf' _ hU hn'
      exact ih h0 q' A' hwf' (.inl ⟨_, rfl, rfl⟩) hU hn'

theorem NF.of_mu {Γ : Ctx s} {p : Path s} {T : Ty (s,x)} {c : Co s 0}
    (hn : NF c) (hc : CoTy true Γ CoEnv.empty (some p) c (.path p) (.mu T)) :
    Base c ∨ (∃ c0, c = .snoc c0 .fold ∧ NF c0) ∨
      (∃ c0 d, c = .snoc c0 (.mu d) ∧ NF c0 ∧ d.okRoots blockHere = true) := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o : Option (Path s')} {c' : Co s' n'}
      {src : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o c' src U →
      ∀ (h0 : n' = 0) (p' : Path s') (T' : Ty (s',x)),
        o = some p' → src = .path p' → U = .mu T' → NF (h0 ▸ c') →
        Base (h0 ▸ c') ∨ (∃ c0, (h0 ▸ c') = .snoc c0 .fold ∧ NF c0) ∨
          (∃ c0 d, (h0 ▸ c') = .snoc c0 (.mu d) ∧ NF c0 ∧ d.okRoots blockHere = true) from
    this hc rfl p T rfl rfl rfl hn
  intro rt' s' n' Γ' Φ' o c' src U hc'
  induction hc' with
  | var | unfold | andL | andR | prj =>
      intro h0 _ _ _ _ _ hn'; subst h0; cases hn' with | base hb => exact .inl hb
  | fold _ =>
      intro h0 _ _ _ _ _ hn'; subst h0
      cases hn' with | base hb => cases hb | fold hn0 => exact .inr (.inl ⟨_, rfl, hn0⟩)
  | mu _ hok _ =>
      intro h0 _ _ _ _ _ hn'; subst h0
      cases hn' with | base hb => cases hb | mu hn0 => exact .inr (.inr ⟨_, _, rfl, hn0, hok⟩)
  | both | bothRT | fldI | top | pair | inl | inr | fld | selS | typ | all | inC =>
      intro _ _ _ _ _ hU _; cases hU
  | distBoth | sngl | bot | unfoldFree | case | distL | up | dn | outC | conv | cvar | fix =>
      intro h0 _ _ _ _ _ hn'; subst h0; cases hn' with | base hb => cases hb
  | id => intro _ _ _ _ hsrc _ _; cases hsrc
  | tyEq _ hte ih =>
      intro h0 p' T' ho hsrc hU hn'
      subst hU
      obtain ⟨T0, hS0, _⟩ := hte.inv_mu
      exact ih h0 p' T0 ho hsrc hS0 hn'
  | pathEq _ _ ih =>
      intro h0 p' T' ho hsrc hU hn'
      cases ho; cases hsrc
      exact ih h0 _ T' rfl rfl hU hn'

theorem NF.not_mu_all {Γ : Ctx s} {S0 : Ty s} {T0 T : Ty (s,x)} {c : Co s 0}
    (hn : NF c) (hc : CoTy true Γ CoEnv.empty none c (.ty (.all S0 T0)) (.mu T)) : False := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o : Option (Path s')} {c' : Co s' n'}
      {src : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o c' src U →
      ∀ (h0 : n' = 0) (S0' : Ty s') (T0' T' : Ty (s',x)),
        o = none → src = .ty (.all S0' T0') → U = .mu T' → NF (h0 ▸ c') → False from
    this hc rfl S0 T0 T rfl rfl rfl hn
  intro rt' s' n' Γ' Φ' o c' src U hc'
  induction hc' with
  | id => intro _ _ _ _ _ hsrc hU _; cases hsrc; cases hU
  | var | both | fldI | sngl | unfold | fold | prj | selS | pathEq =>
      intro _ _ _ _ ho _ _ _; cases ho
  | andL hc0 _ =>
      intro h0 _ _ _ ho _ _ hn'; subst h0; subst ho
      cases hn' with | base hb => exact Base.not_none hb (CoTy.andL hc0).of_zero_env
  | andR hc0 _ =>
      intro h0 _ _ _ ho _ _ hn'; subst h0; subst ho
      cases hn' with | base hb => exact Base.not_none hb (CoTy.andR hc0).of_zero_env
  | mu _ _ _ ih _ =>
      intro h0 S0' T0' _ ho hsrc _ hn'; subst h0
      cases hn' with | base hb => cases hb | mu hn0 => exact ih rfl S0' T0' _ ho hsrc rfl hn0
  | bothRT | top | pair | inl | inr | fld | typ | all | inC =>
      intro _ _ _ _ _ _ hU _; cases hU
  | distBoth | bot | unfoldFree | case | distL | up | dn | outC | conv | cvar | fix =>
      intro h0 _ _ _ _ _ _ hn'; subst h0; cases hn' with | base hb => cases hb
  | tyEq _ hte ih =>
      intro h0 S0' T0' T' ho hsrc hU hn'
      subst hU
      obtain ⟨T1, hS0, _⟩ := hte.inv_mu
      exact ih h0 S0' T0' T1 ho hsrc hS0 hn'

theorem NF.of_and {Γ : Ctx s} {o : Option (Path s)} {src : Src s} {S U : Ty s} {c : Co s 0}
    (heval : EvalSrc o src) (hn : NF c) (hc : CoTy true Γ CoEnv.empty o c src (.and S U)) :
    (Base c ∧ ∃ p, o = some p ∧ src = .path p) ∨ (∃ c1 c2, c = .both c1 c2) ∨
      (∃ c0 d1 d2, c = .snoc c0 (.pair d1 d2) ∧ NF c0) := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o' : Option (Path s')} {c' : Co s' n'}
      {src' : Src s'} {V : Ty s'}, CoTy rt' Γ' Φ' o' c' src' V →
      ∀ (h0 : n' = 0) (S' U' : Ty s'),
        EvalSrc o' src' → V = .and S' U' → NF (h0 ▸ c') →
        (Base (h0 ▸ c') ∧ ∃ p, o' = some p ∧ src' = .path p) ∨ (∃ c1 c2, (h0 ▸ c') = .both c1 c2) ∨
          (∃ c0 d1 d2, (h0 ▸ c') = .snoc c0 (.pair d1 d2) ∧ NF c0) from
    this hc rfl S U heval rfl hn
  intro rt' s' n' Γ' Φ' o' c' src' V hc'
  induction hc' with
  | var =>
      intro h0 _ _ _ _ hn'; subst h0
      cases hn' with | base hb => exact .inl ⟨hb, _, rfl, rfl⟩
  | unfold =>
      intro h0 _ _ heval' _ hn'; subst h0
      rcases heval' with ⟨p', ho, hsrc⟩ | ⟨ho, _⟩
      · cases ho; cases hsrc
        cases hn' with | base hb => exact .inl ⟨hb, _, rfl, rfl⟩
      · cases ho
  | andL hc0 _ =>
      intro h0 _ _ heval' _ hn'; subst h0
      cases hn' with | base hb =>
      rcases heval' with ⟨p', rfl, rfl⟩ | ⟨rfl, _⟩
      · exact .inl ⟨hb, _, rfl, rfl⟩
      · exact (Base.not_none hb (CoTy.andL hc0).of_zero_env).elim
  | andR hc0 _ =>
      intro h0 _ _ heval' _ hn'; subst h0
      cases hn' with | base hb =>
      rcases heval' with ⟨p', rfl, rfl⟩ | ⟨rfl, _⟩
      · exact .inl ⟨hb, _, rfl, rfl⟩
      · exact (Base.not_none hb (CoTy.andR hc0).of_zero_env).elim
  | prj =>
      intro h0 _ _ _ _ hn'; subst h0
      cases hn' with | base hb => exact .inl ⟨hb, _, rfl, rfl⟩
  | both _ _ | bothRT _ _ => intro h0 _ _ _ _ _; subst h0; exact .inr (.inl ⟨_, _, rfl⟩)
  | pair _ _ _ =>
      intro h0 _ _ _ _ hn'; subst h0
      cases hn' with | base hb => cases hb | pair hn0 => exact .inr (.inr ⟨_, _, _, rfl, hn0⟩)
  | fldI | top | fold | inl | inr | fld | selS | typ | all | mu | inC =>
      intro _ _ _ _ hU _; cases hU
  | distBoth | sngl | bot | unfoldFree | case | distL | up | dn | outC | conv | cvar | fix =>
      intro h0 _ _ _ _ hn'; subst h0; cases hn' with | base hb => cases hb
  | id =>
      intro _ _ _ heval' hU _
      rcases heval' with ⟨_, _, hsrc⟩ | ⟨_, _, _, hsrc⟩ <;> cases hsrc
      cases hU
  | tyEq _ hte ih =>
      intro h0 S' U' heval' hU hn'
      subst hU
      obtain ⟨S1, U1, hS0, _, _⟩ := hte.inv_and
      exact ih h0 S1 U1 heval' hS0 hn'
  | pathEq _ _ ih =>
      intro h0 S' U' _ hU hn'
      rcases ih h0 S' U' (.inl ⟨_, rfl, rfl⟩) hU hn' with ⟨hb, _⟩ | h2 | h3
      · exact .inl ⟨hb, _, rfl, rfl⟩
      · exact .inr (.inl h2)
      · exact .inr (.inr h3)

theorem NF.of_or {Γ : Ctx s} (hwf : Γ.WF) {o : Option (Path s)} {src : Src s} {S1 S2 : Ty s} {c : Co s 0}
    (heval : EvalSrc o src) (hn : NF c) (hc : CoTy true Γ CoEnv.empty o c src (.or S1 S2)) :
    (∃ c0, c = .snoc c0 .inl ∧ NF c0) ∨ (∃ c0, c = .snoc c0 .inr ∧ NF c0) := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o' : Option (Path s')} {c' : Co s' n'}
      {src' : Src s'} {V : Ty s'}, CoTy rt' Γ' Φ' o' c' src' V →
      ∀ (h0 : n' = 0) (S1' S2' : Ty s'),
        Γ'.WF → EvalSrc o' src' → V = .or S1' S2' → NF (h0 ▸ c') →
        (∃ c0, (h0 ▸ c') = .snoc c0 .inl ∧ NF c0) ∨ (∃ c0, (h0 ▸ c') = .snoc c0 .inr ∧ NF c0) from
    this hc rfl S1 S2 hwf heval rfl hn
  intro rt' s' n' Γ' Φ' o' c' src' V hc'
  induction hc' with
  | var =>
      intro h0 S1' S2' hwf' _ hU hn'; subst h0
      cases hn' with | base hb => exact (Base.not_or hwf' hb (by rw [← hU]; exact .var)).elim
  | unfold hc0 _ =>
      intro h0 S1' S2' hwf' heval' hU hn'; subst h0
      rcases heval' with ⟨p', ho, hsrc⟩ | ⟨ho, _⟩
      · cases ho; cases hsrc
        cases hn' with | base hb => exact (Base.not_or hwf' hb (by rw [← hU]; exact (CoTy.unfold hc0).of_zero_env)).elim
      · cases ho
  | andL hc0 _ =>
      intro h0 S1' S2' hwf' heval' hU hn'; subst h0
      cases hn' with | base hb =>
      rcases heval' with ⟨p', rfl, rfl⟩ | ⟨rfl, _⟩
      · exact (Base.not_or hwf' hb (by rw [← hU]; exact (CoTy.andL hc0).of_zero_env)).elim
      · exact (Base.not_none hb (CoTy.andL hc0).of_zero_env).elim
  | andR hc0 _ =>
      intro h0 S1' S2' hwf' heval' hU hn'; subst h0
      cases hn' with | base hb =>
      rcases heval' with ⟨p', rfl, rfl⟩ | ⟨rfl, _⟩
      · exact (Base.not_or hwf' hb (by rw [← hU]; exact (CoTy.andR hc0).of_zero_env)).elim
      · exact (Base.not_none hb (CoTy.andR hc0).of_zero_env).elim
  | prj hc0 _ =>
      intro h0 S1' S2' hwf' _ hU hn'; subst h0
      cases hn' with | base hb => exact (Base.not_or hwf' hb (by rw [← hU]; exact (CoTy.prj hc0).of_zero_env)).elim
  | inl _ =>
      intro h0 _ _ _ _ _ hn'; subst h0
      cases hn' with | base hb => cases hb | inl hn0 => exact .inl ⟨_, rfl, hn0⟩
  | inr _ =>
      intro h0 _ _ _ _ _ hn'; subst h0
      cases hn' with | base hb => cases hb | inr hn0 => exact .inr ⟨_, rfl, hn0⟩
  | both | bothRT | fldI | top | fold | pair | fld | selS | typ | all | mu | inC =>
      intro _ _ _ _ _ hU _; cases hU
  | distBoth | sngl | bot | unfoldFree | case | distL | up | dn | outC | conv | cvar | fix =>
      intro h0 _ _ _ _ _ hn'; subst h0; cases hn' with | base hb => cases hb
  | id =>
      intro _ _ _ _ heval' hU _
      rcases heval' with ⟨_, _, hsrc⟩ | ⟨_, _, _, hsrc⟩ <;> cases hsrc
      cases hU
  | tyEq _ hte ih =>
      intro h0 S1' S2' hwf' heval' hU hn'
      subst hU
      obtain ⟨A1, A2, hS0, _, _⟩ := hte.inv_or
      exact ih h0 A1 A2 hwf' heval' hS0 hn'
  | pathEq _ _ ih =>
      intro h0 S1' S2' hwf' _ hU hn'
      exact ih h0 S1' S2' hwf' (.inl ⟨_, rfl, rfl⟩) hU hn'

theorem NF.of_fld {Γ : Ctx s} {p : Path s} {a : Label} {T : Ty s} {c : Co s 0}
    (hn : NF c) (hc : CoTy true Γ CoEnv.empty (some p) c (.path p) (.rcd (.trm a T))) :
    Base c ∨ (∃ p0 Q, c = .fldI p0 a Q) ∨ (∃ c0 d, c = .snoc c0 (.fld a d) ∧ NF c0) := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o : Option (Path s')} {c' : Co s' n'}
      {src : Src s'} {V : Ty s'}, CoTy rt' Γ' Φ' o c' src V →
      ∀ (h0 : n' = 0) (p' : Path s') (a' : Label) (T' : Ty s'),
        o = some p' → src = .path p' → V = .rcd (.trm a' T') → NF (h0 ▸ c') →
        Base (h0 ▸ c') ∨ (∃ p0 Q, (h0 ▸ c') = .fldI p0 a' Q) ∨
          (∃ c0 d, (h0 ▸ c') = .snoc c0 (.fld a' d) ∧ NF c0) from
    this hc rfl p a T rfl rfl rfl hn
  intro rt' s' n' Γ' Φ' o c' src V hc'
  induction hc' with
  | var | unfold | andL | andR | prj =>
      intro h0 _ _ _ _ _ _ hn'; subst h0; cases hn' with | base hb => exact .inl hb
  | fldI _ => intro h0 _ _ _ _ _ hU _; subst h0; cases hU; exact .inr (.inl ⟨_, _, rfl⟩)
  | fld _ _ =>
      intro h0 _ _ _ _ _ hU hn'; subst h0; cases hU
      cases hn' with | base hb => cases hb | fld hn0 => exact .inr (.inr ⟨_, _, rfl, hn0⟩)
  | both | bothRT | top | fold | pair | inl | inr | selS | typ | all | mu | inC =>
      intro _ _ _ _ _ _ hU _; cases hU
  | distBoth | sngl | bot | unfoldFree | case | distL | up | dn | outC | conv | cvar | fix =>
      intro h0 _ _ _ _ _ _ hn'; subst h0; cases hn' with | base hb => cases hb
  | id => intro _ _ _ _ _ hsrc _ _; cases hsrc
  | tyEq _ hte ih =>
      intro h0 p' a' T' ho hsrc hU hn'
      subst hU
      obtain ⟨T0, hS0, _⟩ := hte.inv_trm
      exact ih h0 p' a' T0 ho hsrc hS0 hn'
  | pathEq _ _ ih =>
      intro h0 p' a' T' ho hsrc hU hn'
      cases ho; cases hsrc
      exact ih h0 _ a' T' rfl rfl hU hn'

theorem NF.of_all {Γ : Ctx s} {p : Path s} {S : Ty s} {T : Ty (s,x)} {c : Co s 0}
    (hn : NF c) (hc : CoTy true Γ CoEnv.empty (some p) c (.path p) (.all S T)) :
    Base c ∨ (∃ c0 d1 d2, c = .snoc c0 (.all d1 d2) ∧ NF c0) := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o : Option (Path s')} {c' : Co s' n'}
      {src : Src s'} {V : Ty s'}, CoTy rt' Γ' Φ' o c' src V →
      ∀ (h0 : n' = 0) (p' : Path s') (S' : Ty s') (T' : Ty (s',x)),
        o = some p' → src = .path p' → V = .all S' T' → NF (h0 ▸ c') →
        Base (h0 ▸ c') ∨ (∃ c0 d1 d2, (h0 ▸ c') = .snoc c0 (.all d1 d2) ∧ NF c0) from
    this hc rfl p S T rfl rfl rfl hn
  intro rt' s' n' Γ' Φ' o c' src V hc'
  induction hc' with
  | var | unfold | andL | andR | prj =>
      intro h0 _ _ _ _ _ _ hn'; subst h0; cases hn' with | base hb => exact .inl hb
  | all _ _ _ =>
      intro h0 _ _ _ _ _ _ hn'; subst h0
      cases hn' with | base hb => cases hb | all hn0 => exact .inr ⟨_, _, _, rfl, hn0⟩
  | both | bothRT | fldI | top | fold | pair | inl | inr | fld | selS | typ | mu | inC =>
      intro _ _ _ _ _ _ hU _; cases hU
  | distBoth | sngl | bot | unfoldFree | case | distL | up | dn | outC | conv | cvar | fix =>
      intro h0 _ _ _ _ _ _ hn'; subst h0; cases hn' with | base hb => cases hb
  | id => intro _ _ _ _ _ hsrc _ _; cases hsrc
  | tyEq _ hte ih =>
      intro h0 p' S' T' ho hsrc hU hn'
      subst hU
      obtain ⟨S0, T0, hS0, _, _⟩ := hte.inv_all
      exact ih h0 p' S0 T0 ho hsrc hS0 hn'
  | pathEq _ _ ih =>
      intro h0 p' S' T' ho hsrc hU hn'
      cases ho; cases hsrc
      exact ih h0 _ S' T' rfl rfl hU hn'

theorem NF.of_all_id {Γ : Ctx s} {S0 S : Ty s} {T0 T : Ty (s,x)} {c : Co s 0}
    (hn : NF c) (hc : CoTy true Γ CoEnv.empty none c (.ty (.all S0 T0)) (.all S T)) :
    (c = .id ∧ TyEq Γ (.all S0 T0) (.all S T)) ∨ (∃ c0 d1 d2, c = .snoc c0 (.all d1 d2) ∧ NF c0) := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o : Option (Path s')} {c' : Co s' n'}
      {src : Src s'} {V : Ty s'}, CoTy rt' Γ' Φ' o c' src V →
      ∀ (h0 : n' = 0) (S0' S' : Ty s') (T0' T' : Ty (s',x)),
        o = none → src = .ty (.all S0' T0') → V = .all S' T' → NF (h0 ▸ c') →
        ((h0 ▸ c') = .id ∧ TyEq Γ' (.all S0' T0') (.all S' T')) ∨
          (∃ c0 d1 d2, (h0 ▸ c') = .snoc c0 (.all d1 d2) ∧ NF c0) from
    this hc rfl S0 S T0 T rfl rfl rfl hn
  intro rt' s' n' Γ' Φ' o c' src V hc'
  induction hc' with
  | id =>
      intro h0 _ _ _ _ _ hsrc hU _; subst h0; cases hsrc; cases hU
      exact .inl ⟨rfl, .refl⟩
  | var | both | fldI | sngl | unfold | fold | prj | selS | pathEq =>
      intro _ _ _ _ _ ho _ _ _; cases ho
  | andL hc0 _ =>
      intro h0 _ _ _ _ ho _ _ hn'; subst h0; subst ho
      cases hn' with | base hb => exact (Base.not_none hb (CoTy.andL hc0).of_zero_env).elim
  | andR hc0 _ =>
      intro h0 _ _ _ _ ho _ _ hn'; subst h0; subst ho
      cases hn' with | base hb => exact (Base.not_none hb (CoTy.andR hc0).of_zero_env).elim
  | all _ _ _ =>
      intro h0 _ _ _ _ _ _ _ hn'; subst h0
      cases hn' with | base hb => cases hb | all hn0 => exact .inr ⟨_, _, _, rfl, hn0⟩
  | bothRT | top | pair | inl | inr | fld | typ | mu | inC =>
      intro _ _ _ _ _ _ _ hU _; cases hU
  | distBoth | bot | unfoldFree | case | distL | up | dn | outC | conv | cvar | fix =>
      intro h0 _ _ _ _ _ _ _ hn'; subst h0; cases hn' with | base hb => cases hb
  | tyEq _ hte ih =>
      intro h0 S0' S' T0' T' ho hsrc hU hn'
      subst hU
      obtain ⟨S1, T1, hS1, hteS, hteT⟩ := hte.inv_all
      rcases ih h0 S0' S1 T0' T1 ho hsrc hS1 hn' with ⟨hid, hte0⟩ | h2
      · exact .inl ⟨hid, hte0.trans (.all hteS hteT)⟩
      · exact .inr h2

/-! ## 2. Inversion lemmas, `Step.preservation`, and `Step.progress` -/

theorem CoTy.inv_fold {Γ : Ctx s} {p : Path s} {c : Co s 0} {T : Ty (s,x)}
    (hc : CoTy true Γ CoEnv.empty (some p) (.snoc c .fold) (.path p) (.mu T)) :
    CoTy true Γ CoEnv.empty (some p) c (.path p) (T.substPath p) := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o : Option (Path s')} {c' : Co s' n'}
      {src : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o c' src U →
      ∀ (h0 : n' = 0) (p' : Path s') (c0 : Co s' 0) (T' : Ty (s',x)),
        o = some p' → src = .path p' → (h0 ▸ c') = .snoc c0 .fold → U = .mu T' →
        CoTy true Γ' CoEnv.empty (some p') c0 (.path p') (T'.substPath p') from
    this hc rfl p c T rfl rfl rfl rfl
  intro rt' s' n' Γ' Φ' o c' src U hc'
  induction hc' with
  | fold hc0 =>
      intro h0 p' c0 T' ho hsrc heq hU
      subst h0; cases ho; cases hsrc; cases heq; cases hU
      exact hc0.of_zero_env
  | tyEq _ hte ih =>
      intro h0 p' c0 T' ho hsrc heq hU
      subst hU
      obtain ⟨T0, hS0, hte0⟩ := hte.inv_mu
      exact .tyEq (ih h0 p' c0 T0 ho hsrc heq hS0) (TyEq.substPath_both hte0 .refl)
  | pathEq _ ha ih =>
      intro h0 p' c0 T' ho hsrc heq hU
      cases ho; cases hsrc
      exact .pathEq (.tyEq (ih h0 _ c0 T' rfl rfl heq hU) (TyEq.substPath_of_aliasEq ha.symm _)) ha
  | _ => intro h0 _ _ _ _ _ heq _; subst h0; cases heq

theorem CoTy.inv_mu {Γ : Ctx s} {p : Path s} {c : Co s 0} {d : Co (s,x) 0} {T : Ty (s,x)}
    (hc : CoTy true Γ CoEnv.empty (some p) (.snoc c (.mu d)) (.path p) (.mu T)) :
    ∃ S : Ty (s,x), CoTy true Γ CoEnv.empty (some p) c (.path p) (.mu S) ∧
      d.okRoots blockHere = true ∧
      CoTy false (Γ.cons .top false) CoEnv.empty none d (.ty S) T := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o : Option (Path s')} {c' : Co s' n'}
      {src : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o c' src U →
      ∀ (h0 : n' = 0) (p' : Path s') (c0 : Co s' 0) (d0 : Co (s',x) 0) (T' : Ty (s',x)),
        o = some p' → src = .path p' → (h0 ▸ c') = .snoc c0 (.mu d0) → U = .mu T' →
        ∃ S : Ty (s',x), CoTy true Γ' CoEnv.empty (some p') c0 (.path p') (.mu S) ∧
          d0.okRoots blockHere = true ∧ CoTy false (Γ'.cons .top false) CoEnv.empty none d0 (.ty S) T' from
    this hc rfl p c d T rfl rfl rfl rfl
  intro rt' s' n' Γ' Φ' o c' src U hc'
  induction hc' with
  | mu hc0 hok hd =>
      intro h0 p' c0 d0 T' ho hsrc heq hU
      subst h0; cases ho; cases hsrc; cases heq; cases hU
      exact ⟨_, hc0.of_zero_env, hok, hd.of_zero_env_rt⟩
  | tyEq _ hte ih =>
      intro h0 p' c0 d0 T' ho hsrc heq hU
      subst hU
      obtain ⟨T0, hS0, hte0⟩ := hte.inv_mu
      obtain ⟨S, hc1, hok, hd⟩ := ih h0 p' c0 d0 T0 ho hsrc heq hS0
      exact ⟨S, hc1, hok, .tyEq hd hte0⟩
  | pathEq _ ha ih =>
      intro h0 p' c0 d0 T' ho hsrc heq hU
      cases ho; cases hsrc
      obtain ⟨S, hc1, hok, hd⟩ := ih h0 _ c0 d0 T' rfl rfl heq hU
      exact ⟨S, .pathEq hc1 ha, hok, hd⟩
  | _ => intro h0 _ _ _ _ _ _ heq _; subst h0; cases heq

theorem CoTy.inv_pair {Γ : Ctx s} {o : Option (Path s)} {src : Src s} {c d1 d2 : Co s 0} {T1 T2 : Ty s}
    (hc : CoTy true Γ CoEnv.empty o (.snoc c (.pair d1 d2)) src (.and T1 T2)) :
    ∃ o' src' S, SubjAlias Γ o src o' src' ∧ CoTy true Γ CoEnv.empty o' c src' S ∧
      CoTy false Γ CoEnv.empty o' d1 (.ty S) T1 ∧ CoTy false Γ CoEnv.empty o' d2 (.ty S) T2 := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o0 : Option (Path s')} {c' : Co s' n'}
      {src0 : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o0 c' src0 U →
      ∀ (h0 : n' = 0) (c0 d1' d2' : Co s' 0) (T1' T2' : Ty s'),
        (h0 ▸ c') = .snoc c0 (.pair d1' d2') → U = .and T1' T2' →
        ∃ o' src' S, SubjAlias Γ' o0 src0 o' src' ∧ CoTy true Γ' CoEnv.empty o' c0 src' S ∧
          CoTy false Γ' CoEnv.empty o' d1' (.ty S) T1' ∧ CoTy false Γ' CoEnv.empty o' d2' (.ty S) T2' from
    this hc rfl c d1 d2 T1 T2 rfl rfl
  intro rt' s' n' Γ' Φ' o0 c' src0 U hc'
  induction hc' with
  | pair hc0 hd1 hd2 =>
      intro h0 c0 d1' d2' T1' T2' heq hU
      subst h0; cases heq; cases hU
      exact ⟨_, _, _, .refl, hc0.of_zero_env, hd1.of_zero_env_rt, hd2.of_zero_env_rt⟩
  | tyEq _ hte ih =>
      intro h0 c0 d1' d2' T1' T2' heq hU
      subst hU
      obtain ⟨A1, A2, hS0, h1, h2⟩ := hte.inv_and
      obtain ⟨o', src', S, hsa, hc1, hd1, hd2⟩ := ih h0 c0 d1' d2' A1 A2 heq hS0
      exact ⟨o', src', S, hsa, hc1, .tyEq hd1 h1, .tyEq hd2 h2⟩
  | pathEq _ ha ih =>
      intro h0 c0 d1' d2' T1' T2' heq hU
      obtain ⟨o', src', S, hsa, hc1, hd1, hd2⟩ := ih h0 c0 d1' d2' T1' T2' heq hU
      exact ⟨o', src', S, (SubjAlias.path ha).trans hsa, hc1, hd1, hd2⟩
  | _ => intro h0 _ _ _ _ _ heq _; subst h0; cases heq

theorem CoTy.inv_both {Γ : Ctx s} {o : Option (Path s)} {src : Src s} {c1 c2 : Co s 0} {T1 T2 : Ty s}
    (hc : CoTy true Γ CoEnv.empty o (.both c1 c2) src (.and T1 T2)) :
    CoTy true Γ CoEnv.empty o c1 src T1 ∧ CoTy true Γ CoEnv.empty o c2 src T2 := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o0 : Option (Path s')} {c' : Co s' n'}
      {src0 : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o0 c' src0 U →
      ∀ (h0 : n' = 0) (c1' c2' : Co s' 0) (T1' T2' : Ty s'),
        (h0 ▸ c') = .both c1' c2' → U = .and T1' T2' →
        CoTy true Γ' CoEnv.empty o0 c1' src0 T1' ∧ CoTy true Γ' CoEnv.empty o0 c2' src0 T2' from
    this hc rfl c1 c2 T1 T2 rfl rfl
  intro rt' s' n' Γ' Φ' o0 c' src0 U hc'
  induction hc' with
  | both h1 h2 | bothRT h1 h2 =>
      intro h0 c1' c2' T1' T2' heq hU
      subst h0; cases heq; cases hU
      exact ⟨h1.of_zero_env, h2.of_zero_env⟩
  | tyEq _ hte ih =>
      intro h0 c1' c2' T1' T2' heq hU
      subst hU
      obtain ⟨A1, A2, hS0, h1, h2⟩ := hte.inv_and
      obtain ⟨hc1, hc2⟩ := ih h0 c1' c2' A1 A2 heq hS0
      exact ⟨.tyEq hc1 h1, .tyEq hc2 h2⟩
  | pathEq _ ha ih =>
      intro h0 c1' c2' T1' T2' heq hU
      obtain ⟨h1, h2⟩ := ih h0 c1' c2' T1' T2' heq hU
      exact ⟨.pathEq h1 ha, .pathEq h2 ha⟩
  | _ => intro h0 _ _ _ _ heq _; subst h0; cases heq

theorem CoTy.inv_inl {Γ : Ctx s} {o : Option (Path s)} {src : Src s} {c : Co s 0} {S1 S2 : Ty s}
    (hc : CoTy true Γ CoEnv.empty o (.snoc c .inl) src (.or S1 S2)) :
    CoTy true Γ CoEnv.empty o c src S1 := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o0 : Option (Path s')} {c' : Co s' n'}
      {src0 : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o0 c' src0 U →
      ∀ (h0 : n' = 0) (c0 : Co s' 0) (S1' S2' : Ty s'),
        (h0 ▸ c') = .snoc c0 .inl → U = .or S1' S2' →
        CoTy true Γ' CoEnv.empty o0 c0 src0 S1' from
    this hc rfl c S1 S2 rfl rfl
  intro rt' s' n' Γ' Φ' o0 c' src0 U hc'
  induction hc' with
  | inl hc0 =>
      intro h0 c0 S1' S2' heq hU
      subst h0; cases heq; cases hU
      exact hc0.of_zero_env
  | tyEq _ hte ih =>
      intro h0 c0 S1' S2' heq hU
      subst hU
      obtain ⟨A1, A2, hS0, h1, _⟩ := hte.inv_or
      exact .tyEq (ih h0 c0 A1 A2 heq hS0) h1
  | pathEq _ ha ih =>
      intro h0 c0 S1' S2' heq hU
      exact .pathEq (ih h0 c0 S1' S2' heq hU) ha
  | _ => intro h0 _ _ _ heq _; subst h0; cases heq

theorem CoTy.inv_inr {Γ : Ctx s} {o : Option (Path s)} {src : Src s} {c : Co s 0} {S1 S2 : Ty s}
    (hc : CoTy true Γ CoEnv.empty o (.snoc c .inr) src (.or S1 S2)) :
    CoTy true Γ CoEnv.empty o c src S2 := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o0 : Option (Path s')} {c' : Co s' n'}
      {src0 : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o0 c' src0 U →
      ∀ (h0 : n' = 0) (c0 : Co s' 0) (S1' S2' : Ty s'),
        (h0 ▸ c') = .snoc c0 .inr → U = .or S1' S2' →
        CoTy true Γ' CoEnv.empty o0 c0 src0 S2' from
    this hc rfl c S1 S2 rfl rfl
  intro rt' s' n' Γ' Φ' o0 c' src0 U hc'
  induction hc' with
  | inr hc0 =>
      intro h0 c0 S1' S2' heq hU
      subst h0; cases heq; cases hU
      exact hc0.of_zero_env
  | tyEq _ hte ih =>
      intro h0 c0 S1' S2' heq hU
      subst hU
      obtain ⟨A1, A2, hS0, _, h2⟩ := hte.inv_or
      exact .tyEq (ih h0 c0 A1 A2 heq hS0) h2
  | pathEq _ ha ih =>
      intro h0 c0 S1' S2' heq hU
      exact .pathEq (ih h0 c0 S1' S2' heq hU) ha
  | _ => intro h0 _ _ _ heq _; subst h0; cases heq

theorem CoTy.inv_fld {Γ : Ctx s} {p : Path s} {a : Label} {c d : Co s 0} {T : Ty s}
    (hc : CoTy true Γ CoEnv.empty (some p) (.snoc c (.fld a d)) (.path p) (.rcd (.trm a T))) :
    ∃ q S, AliasEq Γ p q ∧ CoTy true Γ CoEnv.empty (some q) c (.path q) (.rcd (.trm a S)) ∧
      CoTy false Γ CoEnv.empty (some (.sel q a)) d (.ty S) T := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o : Option (Path s')} {c' : Co s' n'}
      {src : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o c' src U →
      ∀ (h0 : n' = 0) (p' : Path s') (a' : Label) (c0 d0 : Co s' 0) (T' : Ty s'),
        o = some p' → src = .path p' → (h0 ▸ c') = .snoc c0 (.fld a' d0) → U = .rcd (.trm a' T') →
        ∃ q S, AliasEq Γ' p' q ∧ CoTy true Γ' CoEnv.empty (some q) c0 (.path q) (.rcd (.trm a' S)) ∧
          CoTy false Γ' CoEnv.empty (some (.sel q a')) d0 (.ty S) T' from
    this hc rfl p a c d T rfl rfl rfl rfl
  intro rt' s' n' Γ' Φ' o c' src U hc'
  induction hc' with
  | fld hc0 hd =>
      intro h0 p' a' c0 d0 T' ho hsrc heq hU
      subst h0; cases ho; cases hsrc; cases heq; cases hU
      exact ⟨p', _, .refl, hc0.of_zero_env, hd.of_zero_env_rt⟩
  | tyEq _ hte ih =>
      intro h0 p' a' c0 d0 T' ho hsrc heq hU
      subst hU
      obtain ⟨T0, hS0, hteT⟩ := hte.inv_trm
      obtain ⟨q, S, ha, hc1, hd⟩ := ih h0 p' a' c0 d0 T0 ho hsrc heq hS0
      exact ⟨q, S, ha, hc1, .tyEq hd hteT⟩
  | pathEq _ ha ih =>
      intro h0 p' a' c0 d0 T' ho hsrc heq hU
      cases ho; cases hsrc
      obtain ⟨q, S, ha0, hc1, hd⟩ := ih h0 _ a' c0 d0 T' rfl rfl heq hU
      exact ⟨q, S, ha.trans ha0, hc1, hd⟩
  | _ => intro h0 _ _ _ _ _ _ _ heq _; subst h0; cases heq

theorem CoTy.inv_fldI {Γ : Ctx s} {p p0 : Path s} {a : Label} {Q : Co s 0} {T : Ty s}
    (hc : CoTy true Γ CoEnv.empty (some p) (.fldI p0 a Q) (.path p) (.rcd (.trm a T))) :
    AliasEq Γ p p0 ∧ CoTy true Γ CoEnv.empty (some (.sel p0 a)) Q (.path (.sel p0 a)) T := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o : Option (Path s')} {c' : Co s' n'}
      {src : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o c' src U →
      ∀ (h0 : n' = 0) (p' p0' : Path s') (a' : Label) (Q' : Co s' 0) (T' : Ty s'),
        o = some p' → src = .path p' → (h0 ▸ c') = .fldI p0' a' Q' → U = .rcd (.trm a' T') →
        AliasEq Γ' p' p0' ∧ CoTy true Γ' CoEnv.empty (some (.sel p0' a')) Q' (.path (.sel p0' a')) T' from
    this hc rfl p p0 a Q T rfl rfl rfl rfl
  intro rt' s' n' Γ' Φ' o c' src U hc'
  induction hc' with
  | fldI hQ =>
      intro h0 p' p0' a' Q' T' ho hsrc heq hU
      subst h0; cases ho; cases hsrc; cases heq; cases hU
      exact ⟨.refl, hQ.of_zero_env⟩
  | tyEq _ hte ih =>
      intro h0 p' p0' a' Q' T' ho hsrc heq hU
      subst hU
      obtain ⟨T0, hS0, hteT⟩ := hte.inv_trm
      obtain ⟨ha, hQ⟩ := ih h0 p' p0' a' Q' T0 ho hsrc heq hS0
      exact ⟨ha, .tyEq hQ hteT⟩
  | pathEq _ ha ih =>
      intro h0 p' p0' a' Q' T' ho hsrc heq hU
      cases ho; cases hsrc
      obtain ⟨ha0, hQ⟩ := ih h0 _ p0' a' Q' T' rfl rfl heq hU
      exact ⟨ha.trans ha0, hQ⟩
  | _ => intro h0 _ _ _ _ _ _ _ heq _; subst h0; cases heq

theorem CoTy.inv_typ {Γ : Ctx s} {p : Path s} {A : Label} {k d1 d2 : Co s 0} {S T : Ty s}
    (hk : CoTy true Γ CoEnv.empty (some p) (.snoc k (.typ A d1 d2)) (.path p) (.rcd (.typ A S T))) :
    ∃ S1 T1, CoTy true Γ CoEnv.empty (some p) k (.path p) (.rcd (.typ A S1 T1)) ∧
      CoTy false Γ CoEnv.empty none d1 (.ty S) S1 ∧ CoTy false Γ CoEnv.empty none d2 (.ty T1) T := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o : Option (Path s')} {c' : Co s' n'}
      {src : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o c' src U →
      ∀ (h0 : n' = 0) (p' : Path s') (A' : Label) (k0 d1' d2' : Co s' 0) (S' T' : Ty s'),
        o = some p' → src = .path p' → (h0 ▸ c') = .snoc k0 (.typ A' d1' d2') → U = .rcd (.typ A' S' T') →
        ∃ S1 T1, CoTy true Γ' CoEnv.empty (some p') k0 (.path p') (.rcd (.typ A' S1 T1)) ∧
          CoTy false Γ' CoEnv.empty none d1' (.ty S') S1 ∧ CoTy false Γ' CoEnv.empty none d2' (.ty T1) T' from
    this hk rfl p A k d1 d2 S T rfl rfl rfl rfl
  intro rt' s' n' Γ' Φ' o c' src U hk'
  induction hk' with
  | typ hk0 hd1 hd2 =>
      intro h0 p' A' k0 d1' d2' S' T' ho hsrc heq hU
      subst h0; cases ho; cases hsrc; cases heq; cases hU
      exact ⟨_, _, hk0.of_zero_env, hd1.of_zero_env_rt, hd2.of_zero_env_rt⟩
  | tyEq _ hte ih =>
      intro h0 p' A' k0 d1' d2' S' T' ho hsrc heq hU
      subst hU
      obtain ⟨S2, T2, hS0, hteS, hteT⟩ := hte.inv_typ
      obtain ⟨S1, T1, hk1, hd1, hd2⟩ := ih h0 p' A' k0 d1' d2' S2 T2 ho hsrc heq hS0
      have hd1' := CoTy.append (rt := false) (.tyEq .id hteS.symm) hd1
      rw [Co.append_id_left] at hd1'
      exact ⟨S1, T1, hk1, hd1', .tyEq hd2 hteT⟩
  | pathEq _ ha ih =>
      intro h0 p' A' k0 d1' d2' S' T' ho hsrc heq hU
      cases ho; cases hsrc
      obtain ⟨S1, T1, hk1, hd1, hd2⟩ := ih h0 _ A' k0 d1' d2' S' T' rfl rfl heq hU
      exact ⟨S1, T1, .pathEq hk1 ha, hd1, hd2⟩
  | _ => intro h0 _ _ _ _ _ _ _ _ _ heq _; subst h0; cases heq

theorem CoTy.inv_inC {Γ : Ctx s} {o : Option (Path s)} {src : Src s} {q : Path s} {A : Label} {c d : Co s 0}
    (hc : CoTy true Γ CoEnv.empty o (.snoc c (.inC A d)) src (.sel q A)) :
    ∃ o' src' q' S' T', SubjAlias Γ o src o' src' ∧ AliasEq Γ q q' ∧
      CoTy true Γ CoEnv.empty o' c src' S' ∧ Γ.Defs q' A T' ∧
      CoTy false Γ CoEnv.empty o' d (.ty S') T' := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o0 : Option (Path s')} {c' : Co s' n'}
      {src0 : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o0 c' src0 U →
      ∀ (h0 : n' = 0) (q' : Path s') (A' : Label) (c0 d0 : Co s' 0),
        (h0 ▸ c') = .snoc c0 (.inC A' d0) → U = .sel q' A' →
        ∃ o' src' q1 S' T', SubjAlias Γ' o0 src0 o' src' ∧ AliasEq Γ' q' q1 ∧
          CoTy true Γ' CoEnv.empty o' c0 src' S' ∧ Γ'.Defs q1 A' T' ∧
          CoTy false Γ' CoEnv.empty o' d0 (.ty S') T' from
    this hc rfl q A c d rfl rfl
  intro rt' s' n' Γ' Φ' o0 c' src0 U hc'
  induction hc' with
  | inC hc0 hdef hd =>
      intro h0 q' A' c0 d0 heq hU
      subst h0; cases heq; cases hU
      exact ⟨_, _, _, _, _, .refl, .refl, hc0.of_zero_env, hdef, hd.of_zero_env_rt⟩
  | tyEq _ hte ih =>
      intro h0 q' A' c0 d0 heq hU
      subst hU
      obtain ⟨q0, hS0, haq⟩ := hte.inv_sel
      obtain ⟨o', src', q1, S', T', hsa, haq', hc1, hdef, hd⟩ := ih h0 q0 A' c0 d0 heq hS0
      exact ⟨o', src', q1, S', T', hsa, haq.symm.trans haq', hc1, hdef, hd⟩
  | pathEq _ ha ih =>
      intro h0 q' A' c0 d0 heq hU
      obtain ⟨o', src', q1, S', T', hsa, haq, hc1, hdef, hd⟩ := ih h0 q' A' c0 d0 heq hU
      exact ⟨o', src', q1, S', T', (SubjAlias.path ha).trans hsa, haq, hc1, hdef, hd⟩
  | _ => intro h0 _ _ _ _ heq _; subst h0; cases heq

private def CoSub.id (s : Sig) : CoSub s s where
  σ := PathSubst.ofRename Rename.id
  co := fun x => .var x

private theorem CoSub.id_lift (s : Sig) : (CoSub.id s).lift = CoSub.id (s,x) := by
  have hσ : (PathSubst.ofRename (Rename.id (s := s))).lift = PathSubst.ofRename Rename.id := by
    rw [PathSubst.lift_ofRename]
    have hl : (Rename.id (s := s)).lift (k := .var) = Rename.id :=
      congrArg Rename.mk (by funext k v; cases v <;> rfl)
    rw [hl]
  simp only [CoSub.lift, CoSub.id]
  congr 1
  funext x; cases x <;> rfl

mutual

private theorem Co.csubst_id : ∀ {s n} (c : Co s n), c.csubst (CoSub.id s) = c
  | _, _, .id | _, _, .var _ => rfl
  | _, _, .both c1 c2 | _, _, .distBoth c1 c2 | _, _, .sngl c1 c2 => by
      simp only [Co.csubst, Co.csubst_id c1, Co.csubst_id c2]
  | _, _, .fldI p _ Q => by
      simp only [Co.csubst, Co.csubst_id Q]
      simp only [CoSub.id, Path.subst_ofRename, Path.rename_id]
  | _, _, .snoc c e => by simp only [Co.csubst, Co.csubst_id c, Elem.csubst_id e]

private theorem Elem.csubst_id : ∀ {s n} (e : Elem s n), e.csubst (CoSub.id s) = e
  | _, _, .top | _, _, .bot | _, _, .unfold | _, _, .unfoldFree | _, _, .fold
  | _, _, .andL | _, _, .andR | _, _, .inl | _, _, .inr | _, _, .distL
  | _, _, .prj _ | _, _, .outC _ | _, _, .cvar _ => rfl
  | _, _, .pair c d | _, _, .case c d | _, _, .typ _ c d | _, _, .dn _ c d => by
      simp only [Elem.csubst, Co.csubst_id c, Co.csubst_id d]
  | _, _, .fld _ c | _, _, .selS _ c | _, _, .up _ c | _, _, .inC _ c | _, _, .conv c | _, _, .fix c => by
      simp only [Elem.csubst, Co.csubst_id c]
  | _, _, .all c d => by simp only [Elem.csubst, CoSub.id_lift, Co.csubst_id c, Co.csubst_id d]
  | _, _, .mu c => by simp only [Elem.csubst, CoSub.id_lift, Co.csubst_id c]

end

private theorem CoTy.narrow_cons {rt : Bool} {s : Sig} {Γ : Ctx s} {S S' : Ty s}
    {o : Option (Path (s,x))} {c : Co (s,x) 0} {src : Src (s,x)} {T : Ty (s,x)}
    (hte : TyEq Γ S' S) (hc : CoTy rt (Γ.cons S false) CoEnv.empty o c src T) :
    CoTy rt (Γ.cons S' false) CoEnv.empty o c src T := by
  have hsub : CoSub.Ok (Γ.cons S false) (Γ.cons S' false) (CoSub.id (s,x)) := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · cases x with
      | here =>
          change CoTy false (Γ.cons S' false) CoEnv.empty (some (.var .here)) (.var .here)
            (.path (.var .here)) (S.weaken.subst (PathSubst.ofRename Rename.id))
          rw [Ty.subst_ofRename, Ty.rename_id]
          exact .tyEq .var (hte.rename (fun _ hx => ⟨hx, rfl⟩))
      | there y =>
          change CoTy false (Γ.cons S' false) CoEnv.empty (some (.var (.there y))) (.var (.there y))
            (.path (.var (.there y))) ((Γ.lookup y).weaken.subst (PathSubst.ofRename Rename.id))
          rw [Ty.subst_ofRename, Ty.rename_id]
          exact .var
    · cases x with
      | here => cases hx
      | there y =>
          refine ⟨.there y, rfl, rfl, hx, ?_⟩
          change (Γ.lookup y).weaken = ((Γ.lookup y).weaken).subst (PathSubst.ofRename Rename.id)
          rw [Ty.subst_ofRename, Ty.rename_id]
  have hd2' := hc.csubst hsub
  rw [Co.csubst_id] at hd2'
  simp only [CoEnv.empty_psubst_eq, CoSub.id, Ty.subst_ofRename, Ty.rename_id] at hd2'
  cases o with
  | none =>
      cases src with
      | ty _ => simpa [Src.psubst, Ty.subst_ofRename, Ty.rename_id] using hd2'
      | path _ => simpa [Src.psubst, Path.subst_ofRename, Path.rename_id] using hd2'
  | some p =>
      cases src with
      | ty _ => simpa [Src.psubst, Ty.subst_ofRename, Ty.rename_id, Path.subst_ofRename, Path.rename_id] using hd2'
      | path _ => simpa [Src.psubst, Path.subst_ofRename, Path.rename_id] using hd2'

private theorem TyEq.cons_top_to_cons {s : Sig} {Γ : Ctx s} {S' : Ty s} {T2 T' : Ty (s,x)}
    (hteT : TyEq (Γ.cons .top false) T2 T') : TyEq (Γ.cons S' false) T2 T' := by
  have h := hteT.rename (Γ2 := Γ.cons S' false) (ρ := Rename.id) (fun x hx => by
    cases x with
    | here => cases hx
    | there y => exact ⟨hx, (Ty.rename_id _).symm⟩)
  rwa [Ty.rename_id, Ty.rename_id] at h

theorem CoTy.inv_all {Γ : Ctx s} {o : Option (Path s)} {src : Src s} {c d1 : Co s 0} {d2 : Co (s,x) 0} {S : Ty s} {T : Ty (s,x)}
    (hc : CoTy true Γ CoEnv.empty o (.snoc c (.all d1 d2)) src (.all S T)) :
    ∃ S1 T1, CoTy true Γ CoEnv.empty o c src (.all S1 T1) ∧
      CoTy false Γ CoEnv.empty none d1 (.ty S) S1 ∧
      CoTy false (Γ.cons S false) CoEnv.empty none d2 (.ty T1) T := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o0 : Option (Path s')} {c' : Co s' n'}
      {src0 : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o0 c' src0 U →
      ∀ (h0 : n' = 0) (c0 d1' : Co s' 0) (d2' : Co (s',x) 0) (S' : Ty s') (T' : Ty (s',x)),
        (h0 ▸ c') = .snoc c0 (.all d1' d2') → U = .all S' T' →
        ∃ S1 T1, CoTy true Γ' CoEnv.empty o0 c0 src0 (.all S1 T1) ∧
          CoTy false Γ' CoEnv.empty none d1' (.ty S') S1 ∧
          CoTy false (Γ'.cons S' false) CoEnv.empty none d2' (.ty T1) T' from
    this hc rfl c d1 d2 S T rfl rfl
  intro rt' s' n' Γ' Φ' o0 c' src0 U hc'
  induction hc' with
  | all hc0 hd1 hd2 =>
      intro h0 c0 d1' d2' S' T' heq hU
      subst h0; cases heq; cases hU
      exact ⟨_, _, hc0.of_zero_env, hd1.of_zero_env_rt, hd2.of_zero_env_rt⟩
  | tyEq _ hte ih =>
      intro h0 c0 d1' d2' S' T' heq hU
      subst hU
      obtain ⟨S2, T2, hS0, hteS, hteT⟩ := hte.inv_all
      obtain ⟨S1, T1, hc1, hd1, hd2⟩ := ih h0 c0 d1' d2' S2 T2 heq hS0
      have hd1' := CoTy.append (rt := false) (.tyEq .id hteS.symm) hd1
      rw [Co.append_id_left] at hd1'
      have hd2' := CoTy.narrow_cons hteS.symm hd2
      exact ⟨S1, T1, hc1, hd1', .tyEq hd2' (TyEq.cons_top_to_cons hteT)⟩
  | pathEq _ ha ih =>
      intro h0 c0 d1' d2' S' T' heq hU
      obtain ⟨S1, T1, hc1, hd1, hd2⟩ := ih h0 c0 d1' d2' S' T' heq hU
      exact ⟨S1, T1, .pathEq hc1 ha, hd1, hd2⟩
  | _ => intro h0 _ _ _ _ _ heq _; subst h0; cases heq

private theorem CoTy.of_zero_env_cons {rt : Bool} {Γ : Ctx s} {Φ : CoEnv s 0} {e : CoEntry s}
    {o : Option (Path s)} {c : Co s 1} {src : Src s} {T : Ty s}
    (hc : CoTy rt Γ (Φ.cons e) o c src T) : CoTy rt Γ (CoEnv.empty.cons e) o c src T := by
  rwa [CoEnv.eq_empty_of_zero Φ] at hc

theorem Step.preservation_valid {Γ : Ctx s} (hwf : Γ.WF) {o : Option (Path s)} {src : Src s}
    (hv : ValidSrc o src) {c c' : Co s 0} {T : Ty s}
    (hc : CoTy true Γ CoEnv.empty o c src T) (st : Step c c') :
    CoTy true Γ CoEnv.empty o c' src T := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o0 : Option (Path s')} {c0 : Co s' n'}
      {src0 : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o0 c0 src0 U →
      ∀ (h0 : n' = 0) (c1 : Co s' 0),
        Γ'.WF → ValidSrc o0 src0 → Step (h0 ▸ c0) c1 →
        CoTy true Γ' CoEnv.empty o0 c1 src0 U from
    this hc rfl c' hwf hv st
  intro rt' s' n' Γ' Φ' o0 c0 src0 U hc0
  induction hc0 with
  | id | var | both _ _ | bothRT _ _ | fldI _ => intro h0 _ _ _ st'; subst h0; cases st'
  | distBoth h1 h2 ih1 _ =>
      intro h0 c1 hwf' hv' st'; subst h0
      cases st' with
      | distStep st1 => exact .distBoth (ih1 rfl _ hwf' hv' st1) h2.of_zero_env
      | distInl _ => exact .inl (.bothRT (CoTy.inv_inl h1.of_zero_env) h2.of_zero_env)
      | distInr _ => exact .inr (.bothRT (CoTy.inv_inr h1.of_zero_env) h2.of_zero_env)
  | sngl hk hc1 ihk _ =>
      intro h0 c1 hwf' _ st'; subst h0
      cases st' with
      | snglK stk => exact .sngl (ihk rfl _ hwf' (.inl ⟨_, rfl, rfl⟩) stk) hc1.of_zero_env
      | snglDone hnk => exact .pathEq hc1.of_zero_env (NF.of_sngl hwf' hnk hk.of_zero_env)
  | top _ ih =>
      intro h0 c1 hwf' hv' st'; subst h0
      cases st' with | snocL st0 => exact .top (ih rfl _ hwf' hv' st0)
  | bot _ ih =>
      intro h0 c1 hwf' hv' st'; subst h0
      cases st' with | snocL st0 => exact .bot (ih rfl _ hwf' hv' st0)
  | unfold hc1 ih =>
      intro h0 c1 hwf' hv' st'; subst h0
      rcases hv' with ⟨p', ho, hsrc⟩ | ⟨ho, _⟩
      · cases ho; cases hsrc
        cases st' with
        | snocL st0 => exact .unfold (ih rfl _ hwf' (.inl ⟨_, rfl, rfl⟩) st0)
        | foldUnfold _ => exact CoTy.inv_fold hc1.of_zero_env
        | muUnfold _ hp0 hok =>
            rename_i p0_u _ _
            obtain ⟨S, hc2, _, hd⟩ := CoTy.inv_mu hc1.of_zero_env
            obtain ⟨p0', hp0', ha⟩ := hc2.path?_of_typed
            rw [hp0] at hp0'; cases hp0'
            have hc2' : CoTy true _ CoEnv.empty (some p0_u) _ (.path p0_u) (.mu S) := .pathEq hc2 ha
            have hd' := CoTy.psubst_one p0_u hok (by rw [CoEnv.empty_weaken_eq]; exact hd)
            have hres := CoTy.append (.unfold hc2') (hd'.subj_mono (.inl rfl))
            exact .pathEq (.tyEq hres (TyEq.substPath_of_aliasEq ha _)) ha.symm
      · cases ho
  | unfoldFree hc1 ih =>
      intro h0 c1 hwf' hv' st'; subst h0
      cases st' with
      | snocL st0 => exact .unfoldFree (ih rfl _ hwf' hv' st0)
      | foldUnfoldFree _ =>
          rcases hv' with ⟨p', rfl, rfl⟩ | ⟨rfl, _, rfl⟩
          · have h1 := CoTy.inv_fold hc1.of_zero_env
            rw [Ty.weaken_substPath] at h1
            exact h1
          · exact False.elim (by
              have hnone := hc1.path?_none
              have : ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o : Option (Path s')} {c' : Co s' n'}
                  {src : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o c' src U →
                  ∀ (h0 : n' = 0) (c0 : Co s' 0), o = none → (h0 ▸ c') = .snoc c0 .fold → False := by
                intro _ _ _ _ _ _ _ _ _ hc'
                induction hc' with
                | fold _ => intro _ _ ho _; cases ho
                | tyEq _ _ ih' => exact ih'
                | pathEq _ _ _ => intro _ _ ho _; cases ho
                | _ => intro h0' _ _ heq; subst h0'; cases heq
              exact this hc1 rfl _ rfl rfl)
      | muUnfoldFree _ hp0 hok =>
          rcases hv' with ⟨p', rfl, rfl⟩ | ⟨rfl, _, rfl⟩
          · rename_i p0_u _ _
            obtain ⟨S, hc2, _, hd⟩ := CoTy.inv_mu hc1.of_zero_env
            obtain ⟨p0', hp0', ha⟩ := hc2.path?_of_typed
            rw [hp0] at hp0'; cases hp0'
            have hc2' : CoTy true _ CoEnv.empty (some p0_u) _ (.path p0_u) (.mu S) := .pathEq hc2 ha
            have hd' := CoTy.psubst_one p0_u hok (by rw [CoEnv.empty_weaken_eq]; exact hd)
            rw [Ty.weaken_substPath] at hd'
            exact .pathEq (CoTy.append (.unfold hc2') (hd'.subj_mono (.inl rfl))) ha.symm
          · have hnone := hc1.path?_none
            simp only [Co.path?, hp0] at hnone
            cases hnone
      | baseUnfoldFree hb =>
          rcases hv' with ⟨p', rfl, rfl⟩ | ⟨rfl, _, rfl⟩
          · have h1 := CoTy.unfold hc1.of_zero_env
            rw [Ty.weaken_substPath] at h1
            exact h1
          · exact (Base.not_none hb hc1.of_zero_env).elim
  | fold _ ih =>
      intro h0 c1 hwf' hv' st'; subst h0
      cases st' with | snocL st0 => exact .fold (ih rfl _ hwf' hv' st0)
  | andL hc1 ih =>
      intro h0 c1 hwf' hv' st'; subst h0
      cases st' with
      | snocL st0 => exact .andL (ih rfl _ hwf' hv' st0)
      | pairAndL _ =>
          obtain ⟨_, _, _, hsa, hc2, hd1, _⟩ := CoTy.inv_pair hc1.of_zero_env
          exact hsa.coTy (hc2.append hd1)
      | bothAndL => exact (CoTy.inv_both hc1.of_zero_env).1
  | andR hc1 ih =>
      intro h0 c1 hwf' hv' st'; subst h0
      cases st' with
      | snocL st0 => exact .andR (ih rfl _ hwf' hv' st0)
      | pairAndR _ =>
          obtain ⟨_, _, _, hsa, hc2, _, hd2⟩ := CoTy.inv_pair hc1.of_zero_env
          exact hsa.coTy (hc2.append hd2)
      | bothAndR => exact (CoTy.inv_both hc1.of_zero_env).2
  | pair _ hd1 hd2 ih _ _ =>
      intro h0 c1 hwf' hv' st'; subst h0
      cases st' with | snocL st0 => exact .pair (ih rfl _ hwf' hv' st0) hd1.of_zero_env_rt hd2.of_zero_env_rt
  | inl _ ih =>
      intro h0 c1 hwf' hv' st'; subst h0
      cases st' with | snocL st0 => exact .inl (ih rfl _ hwf' hv' st0)
  | inr _ ih =>
      intro h0 c1 hwf' hv' st'; subst h0
      cases st' with | snocL st0 => exact .inr (ih rfl _ hwf' hv' st0)
  | case hc1 hd1 hd2 ih _ _ =>
      intro h0 c1 hwf' hv' st'; subst h0
      cases st' with
      | snocL st0 => exact .case (ih rfl _ hwf' hv' st0) hd1.of_zero_env_rt hd2.of_zero_env_rt
      | inlCase _ => exact (CoTy.inv_inl hc1.of_zero_env).append hd1.of_zero_env_rt
      | inrCase _ => exact (CoTy.inv_inr hc1.of_zero_env).append hd2.of_zero_env_rt
  | distL hc1 ih =>
      intro h0 c1 hwf' hv' st'; subst h0
      cases st' with
      | snocL st0 => exact .distL (ih rfl _ hwf' hv' st0)
      | pairDistL _ =>
          obtain ⟨_, _, _, hsa, hc2, hd1, hd2⟩ := CoTy.inv_pair hc1.of_zero_env
          exact hsa.coTy (.distBoth (hc2.append hd1) (hc2.append hd2))
      | bothDistL =>
          obtain ⟨h1, h2⟩ := CoTy.inv_both hc1.of_zero_env
          exact .distBoth h1 h2
  | fld _ hd ih _ =>
      intro h0 c1 hwf' hv' st'; subst h0
      cases st' with | snocL st0 => exact .fld (ih rfl _ hwf' hv' st0) hd.of_zero_env_rt
  | prj hc1 ih =>
      intro h0 c1 hwf' _ st'; subst h0
      cases st' with
      | snocL st0 => exact .prj (ih rfl _ hwf' (.inl ⟨_, rfl, rfl⟩) st0)
      | fldPrj _ =>
          obtain ⟨q, S, ha, hc2, hd⟩ := CoTy.inv_fld hc1.of_zero_env
          exact .pathEq ((CoTy.prj hc2).append hd) (ha.sel _)
      | fldIPrj =>
          obtain ⟨ha, hQ⟩ := CoTy.inv_fldI hc1.of_zero_env
          exact .pathEq hQ (ha.sel _)
  | selS _ hQ ih _ =>
      intro h0 c1 hwf' _ st'; subst h0
      cases st' with | snocL st0 => exact .selS (ih rfl _ hwf' (.inl ⟨_, rfl, rfl⟩) st0) hQ.of_zero_env
  | typ _ hd1 hd2 ih _ _ =>
      intro h0 c1 hwf' hv' st'; subst h0
      cases st' with | snocL st0 => exact .typ (ih rfl _ hwf' hv' st0) hd1.of_zero_env_rt hd2.of_zero_env_rt
  | all _ hd1 hd2 ih _ _ =>
      intro h0 c1 hwf' hv' st'; subst h0
      cases st' with | snocL st0 => exact .all (ih rfl _ hwf' hv' st0) hd1.of_zero_env_rt (by rw [CoEnv.empty_weaken_eq]; exact hd2.of_zero_env_rt)
  | mu _ hok hd ih _ =>
      intro h0 c1 hwf' hv' st'; subst h0
      cases st' with | snocL st0 => exact .mu (ih rfl _ hwf' hv' st0) hok (by rw [CoEnv.empty_weaken_eq]; exact hd.of_zero_env_rt)
  | up hc1 hk ihc ihk =>
      intro h0 c1 hwf' hv' st'; subst h0
      cases st' with
      | snocL st0 => exact .up (ihc rfl _ hwf' hv' st0) hk.of_zero_env
      | upK _ stk => exact .up hc1.of_zero_env (ihk rfl _ hwf' (.inl ⟨_, rfl, rfl⟩) stk)
      | upTyp _ _ =>
          obtain ⟨S1, T1, hk0, _, hd2⟩ := CoTy.inv_typ hk.of_zero_env
          exact (CoTy.up hc1.of_zero_env hk0).append (hd2.subj_mono (.inl rfl))
      | upBase _ hbk =>
          obtain ⟨T0, hdef, _, hteT⟩ := Base.of_typ hwf' hbk hk.of_zero_env
          exact .tyEq (.outC hc1.of_zero_env hdef) hteT
  | dn hc1 hk hd ihc ihk _ =>
      intro h0 c1 hwf' hv' st'; subst h0
      cases st' with
      | snocL st0 => exact .dn (ihc rfl _ hwf' hv' st0) hk.of_zero_env hd.of_zero_env_rt
      | dnK _ stk => exact .dn hc1.of_zero_env (ihk rfl _ hwf' (.inl ⟨_, rfl, rfl⟩) stk) hd.of_zero_env_rt
      | dnTyp _ _ =>
          obtain ⟨S1, T1, hk0, hd1, _⟩ := CoTy.inv_typ hk.of_zero_env
          exact .dn hc1.of_zero_env hk0 (hd.of_zero_env_rt.append (hd1.subj_mono (.inl rfl)))
      | dnBase _ hbk =>
          obtain ⟨T0, hdef, hteS, _⟩ := Base.of_typ hwf' hbk hk.of_zero_env
          exact .inC hc1.of_zero_env hdef (.tyEq hd.of_zero_env_rt hteS.symm)
  | inC _ hdef hd ih _ =>
      intro h0 c1 hwf' hv' st'; subst h0
      cases st' with | snocL st0 => exact .inC (ih rfl _ hwf' hv' st0) hdef hd.of_zero_env_rt
  | outC hc1 hdef ih =>
      intro h0 c1 hwf' hv' st'; subst h0
      cases st' with
      | snocL st0 => exact .outC (ih rfl _ hwf' hv' st0) hdef
      | inOut _ =>
          obtain ⟨_, _, q1, S', T', hsa, haq, hc2, hdef', hd⟩ := CoTy.inv_inC hc1.of_zero_env
          have hTeq : T' = _ := Ctx.Defs.det_of_aliasEq hdef' hdef haq.symm
          subst hTeq
          exact hsa.coTy (hc2.append hd)
  | conv hc1 hk hr ihc ihk =>
      intro h0 c1 hwf' hv' st'; subst h0
      cases st' with
      | snocL st0 => exact .conv (ihc rfl _ hwf' hv' st0) hk.of_zero_env hr
      | convK _ stk => exact .conv hc1.of_zero_env (ihk rfl _ hwf' (.inl ⟨_, rfl, rfl⟩) stk) hr
      | convDone _ hnk =>
          have ha := NF.of_sngl hwf' hnk hk.of_zero_env
          rcases hr with h | h
          · obtain ⟨r⟩ := h; exact .tyEq hc1.of_zero_env (TyEq.of_repl ha r)
          · obtain ⟨r⟩ := h; exact .tyEq hc1.of_zero_env (TyEq.of_repl ha.symm r)
  | cvar _ _ _ => intro h0; subst h0; exact Fin.elim0 ‹Fin 0›
  | fix hc1 hsp hbody hle ih _ =>
      intro h0 c1 hwf' hv' st'; subst h0
      have hbody0 := hbody.of_zero_env_cons
      cases st' with
      | snocL st0 => exact .fix (ih rfl _ hwf' hv' st0) hsp hbody0 hle
      | fix _ _ => exact hc1.of_zero_env.append (CoTy.subst0 hsp hbody0 hle)
  | tyEq _ hte ih =>
      intro h0 c1 hwf' hv' st'
      exact .tyEq (ih h0 c1 hwf' hv' st') hte
  | pathEq _ ha ih =>
      intro h0 c1 hwf' _ st'
      exact .pathEq (ih h0 c1 hwf' (.inl ⟨_, rfl, rfl⟩) st') ha

theorem Step.preservation {Γ : Ctx s} (hwf : Γ.WF) {p : Path s} {c c' : Co s 0} {T : Ty s}
    (hc : CoTy true Γ CoEnv.empty (some p) c (.path p) T) (st : Step c c') :
    CoTy true Γ CoEnv.empty (some p) c' (.path p) T :=
  Step.preservation_valid hwf (.inl ⟨p, rfl, rfl⟩) hc st

theorem Step.preservation_all {Γ : Ctx s} (hwf : Γ.WF) {S0 : Ty s} {T0 : Ty (s,x)}
    {c c' : Co s 0} {T : Ty s}
    (hc : CoTy true Γ CoEnv.empty none c (.ty (.all S0 T0)) T) (st : Step c c') :
    CoTy true Γ CoEnv.empty none c' (.ty (.all S0 T0)) T :=
  Step.preservation_valid hwf (.inr ⟨rfl, .all S0 T0, rfl⟩) hc st

theorem Step.progress_eval {Γ : Ctx s} (hwf : Γ.WF) {o : Option (Path s)} {src : Src s}
    (heval : EvalSrc o src) {c : Co s 0} {T : Ty s}
    (hc : CoTy true Γ CoEnv.empty o c src T) : NF c ∨ ∃ c', Step c c' := by
  suffices ∀ {rt' s' n'} {Γ' : Ctx s'} {Φ' : CoEnv s' n'} {o0 : Option (Path s')} {c0 : Co s' n'}
      {src0 : Src s'} {U : Ty s'}, CoTy rt' Γ' Φ' o0 c0 src0 U →
      ∀ (h0 : n' = 0),
        Γ'.WF → EvalSrc o0 src0 → NF (h0 ▸ c0) ∨ ∃ c1, Step (h0 ▸ c0) c1 from
    this hc rfl hwf heval
  intro rt' s' n' Γ' Φ' o0 c0 src0 U hc0
  induction hc0 with
  | id => intro h0 _ _; subst h0; exact .inl .id
  | var => intro h0 _ _; subst h0; exact .inl (.base .var)
  | both _ _ | bothRT _ _ => intro h0 _ _; subst h0; exact .inl .both
  | fldI _ => intro h0 _ _; subst h0; exact .inl .fldI
  | distBoth h1 _ ih1 _ =>
      intro h0 hwf' heval'; subst h0
      rcases ih1 rfl hwf' heval' with hn1 | ⟨c1', st1⟩
      · rcases NF.of_or hwf' heval' hn1 h1.of_zero_env with ⟨c2, rfl, hn2⟩ | ⟨c2, rfl, hn2⟩
        · exact .inr ⟨_, .distInl hn2⟩
        · exact .inr ⟨_, .distInr hn2⟩
      · exact .inr ⟨_, .distStep st1⟩
  | sngl _ _ ihk _ =>
      intro h0 hwf' _; subst h0
      rcases ihk rfl hwf' (.inl ⟨_, rfl, rfl⟩) with hnk | ⟨k', stk⟩
      · exact .inr ⟨_, .snglDone hnk⟩
      · exact .inr ⟨_, .snglK stk⟩
  | top _ ih =>
      intro h0 hwf' heval'; subst h0
      rcases ih rfl hwf' heval' with hn | ⟨c1, st⟩
      · exact .inl (.top hn)
      · exact .inr ⟨_, .snocL st⟩
  | bot hc1 ih =>
      intro h0 hwf' heval'; subst h0
      rcases ih rfl hwf' heval' with hn | ⟨c1, st⟩
      · exact (NF.not_bot hwf' heval' hn hc1.of_zero_env).elim
      · exact .inr ⟨_, .snocL st⟩
  | unfold hc1 ih =>
      intro h0 hwf' heval'; subst h0
      rcases heval' with ⟨p', ho, hsrc⟩ | ⟨ho, _⟩
      · cases ho; cases hsrc
        rcases ih rfl hwf' (.inl ⟨_, rfl, rfl⟩) with hn | ⟨c1, st⟩
        · rcases NF.of_mu hn hc1.of_zero_env with hb | ⟨c2, rfl, hn2⟩ | ⟨c2, d, rfl, hn2, hok⟩
          · exact .inl (.base (.unfold hb))
          · exact .inr ⟨_, .foldUnfold hn2⟩
          · obtain ⟨_, hc2, _, _⟩ := CoTy.inv_mu hc1.of_zero_env
            obtain ⟨p0, hp0, _⟩ := hc2.path?_of_typed
            exact .inr ⟨_, .muUnfold hn2 hp0 hok⟩
        · exact .inr ⟨_, .snocL st⟩
      · cases ho
  | unfoldFree hc1 ih =>
      intro h0 hwf' heval'; subst h0
      rcases ih rfl hwf' heval' with hn | ⟨c1, st⟩
      · rcases heval' with ⟨p', rfl, rfl⟩ | ⟨rfl, S0, T0, rfl⟩
        · rcases NF.of_mu hn hc1.of_zero_env with hb | ⟨c2, rfl, hn2⟩ | ⟨c2, d, rfl, hn2, hok⟩
          · exact .inr ⟨_, .baseUnfoldFree hb⟩
          · exact .inr ⟨_, .foldUnfoldFree hn2⟩
          · obtain ⟨_, hc2, _, _⟩ := CoTy.inv_mu hc1.of_zero_env
            obtain ⟨p0, hp0, _⟩ := hc2.path?_of_typed
            exact .inr ⟨_, .muUnfoldFree hn2 hp0 hok⟩
        · exact (NF.not_mu_all hn hc1.of_zero_env).elim
      · exact .inr ⟨_, .snocL st⟩
  | fold _ ih =>
      intro h0 hwf' heval'; subst h0
      rcases ih rfl hwf' heval' with hn | ⟨c1, st⟩
      · exact .inl (.fold hn)
      · exact .inr ⟨_, .snocL st⟩
  | andL hc1 ih =>
      intro h0 hwf' heval'; subst h0
      rcases ih rfl hwf' heval' with hn | ⟨c1, st⟩
      · rcases NF.of_and heval' hn hc1.of_zero_env with ⟨hb, _⟩ | ⟨c1, c2, rfl⟩ | ⟨c2, d1, d2, rfl, hn2⟩
        · exact .inl (.base (.andL hb))
        · exact .inr ⟨_, .bothAndL⟩
        · exact .inr ⟨_, .pairAndL hn2⟩
      · exact .inr ⟨_, .snocL st⟩
  | andR hc1 ih =>
      intro h0 hwf' heval'; subst h0
      rcases ih rfl hwf' heval' with hn | ⟨c1, st⟩
      · rcases NF.of_and heval' hn hc1.of_zero_env with ⟨hb, _⟩ | ⟨c1, c2, rfl⟩ | ⟨c2, d1, d2, rfl, hn2⟩
        · exact .inl (.base (.andR hb))
        · exact .inr ⟨_, .bothAndR⟩
        · exact .inr ⟨_, .pairAndR hn2⟩
      · exact .inr ⟨_, .snocL st⟩
  | pair _ _ _ ih _ _ =>
      intro h0 hwf' heval'; subst h0
      rcases ih rfl hwf' heval' with hn | ⟨c1, st⟩
      · exact .inl (.pair hn)
      · exact .inr ⟨_, .snocL st⟩
  | inl _ ih =>
      intro h0 hwf' heval'; subst h0
      rcases ih rfl hwf' heval' with hn | ⟨c1, st⟩
      · exact .inl (.inl hn)
      · exact .inr ⟨_, .snocL st⟩
  | inr _ ih =>
      intro h0 hwf' heval'; subst h0
      rcases ih rfl hwf' heval' with hn | ⟨c1, st⟩
      · exact .inl (.inr hn)
      · exact .inr ⟨_, .snocL st⟩
  | case hc1 _ _ ih _ _ =>
      intro h0 hwf' heval'; subst h0
      rcases ih rfl hwf' heval' with hn | ⟨c1, st⟩
      · rcases NF.of_or hwf' heval' hn hc1.of_zero_env with ⟨c2, rfl, hn2⟩ | ⟨c2, rfl, hn2⟩
        · exact .inr ⟨_, .inlCase hn2⟩
        · exact .inr ⟨_, .inrCase hn2⟩
      · exact .inr ⟨_, .snocL st⟩
  | distL hc1 ih =>
      intro h0 hwf' heval'; subst h0
      rcases ih rfl hwf' heval' with hn | ⟨c1, st⟩
      · rcases NF.of_and heval' hn hc1.of_zero_env with ⟨hb, p', rfl, rfl⟩ | ⟨c1, c2, rfl⟩ | ⟨c2, d1, d2, rfl, hn2⟩
        · exact (Base.not_or hwf' (.andL hb) (.andL hc1.of_zero_env)).elim
        · exact .inr ⟨_, .bothDistL⟩
        · exact .inr ⟨_, .pairDistL hn2⟩
      · exact .inr ⟨_, .snocL st⟩
  | fld _ _ ih _ =>
      intro h0 hwf' heval'; subst h0
      rcases ih rfl hwf' heval' with hn | ⟨c1, st⟩
      · exact .inl (.fld hn)
      · exact .inr ⟨_, .snocL st⟩
  | prj hc1 ih =>
      intro h0 hwf' _; subst h0
      rcases ih rfl hwf' (.inl ⟨_, rfl, rfl⟩) with hn | ⟨c1, st⟩
      · rcases NF.of_fld hn hc1.of_zero_env with hb | ⟨p0, Q, rfl⟩ | ⟨c2, d, rfl, hn2⟩
        · exact .inl (.base (.prj hb))
        · exact .inr ⟨_, .fldIPrj⟩
        · exact .inr ⟨_, .fldPrj hn2⟩
      · exact .inr ⟨_, .snocL st⟩
  | selS _ _ ih _ =>
      intro h0 hwf' _; subst h0
      rcases ih rfl hwf' (.inl ⟨_, rfl, rfl⟩) with hn | ⟨c1, st⟩
      · exact .inl (.selS hn)
      · exact .inr ⟨_, .snocL st⟩
  | typ _ _ _ ih _ _ =>
      intro h0 hwf' heval'; subst h0
      rcases ih rfl hwf' heval' with hn | ⟨c1, st⟩
      · exact .inl (.typ hn)
      · exact .inr ⟨_, .snocL st⟩
  | all _ _ _ ih _ _ =>
      intro h0 hwf' heval'; subst h0
      rcases ih rfl hwf' heval' with hn | ⟨c1, st⟩
      · exact .inl (.all hn)
      · exact .inr ⟨_, .snocL st⟩
  | mu _ _ _ ih _ =>
      intro h0 hwf' heval'; subst h0
      rcases ih rfl hwf' heval' with hn | ⟨c1, st⟩
      · exact .inl (.mu hn)
      · exact .inr ⟨_, .snocL st⟩
  | up _ hk ihc ihk =>
      intro h0 hwf' heval'; subst h0
      rcases ihc rfl hwf' heval' with hnc | ⟨c1, stc⟩
      · rcases ihk rfl hwf' (.inl ⟨_, rfl, rfl⟩) with hnk | ⟨k1, stk⟩
        · rcases NF.of_typ hnk hk.of_zero_env with hbk | ⟨k0, d1, d2, rfl, hnk0⟩
          · exact .inr ⟨_, .upBase hnc hbk⟩
          · exact .inr ⟨_, .upTyp hnc hnk0⟩
        · exact .inr ⟨_, .upK hnc stk⟩
      · exact .inr ⟨_, .snocL stc⟩
  | dn _ hk _ ihc ihk _ =>
      intro h0 hwf' heval'; subst h0
      rcases ihc rfl hwf' heval' with hnc | ⟨c1, stc⟩
      · rcases ihk rfl hwf' (.inl ⟨_, rfl, rfl⟩) with hnk | ⟨k1, stk⟩
        · rcases NF.of_typ hnk hk.of_zero_env with hbk | ⟨k0, d1, d2, rfl, hnk0⟩
          · exact .inr ⟨_, .dnBase hnc hbk⟩
          · exact .inr ⟨_, .dnTyp hnc hnk0⟩
        · exact .inr ⟨_, .dnK hnc stk⟩
      · exact .inr ⟨_, .snocL stc⟩
  | inC _ _ _ ih _ =>
      intro h0 hwf' heval'; subst h0
      rcases ih rfl hwf' heval' with hn | ⟨c1, st⟩
      · exact .inl (.inC hn)
      · exact .inr ⟨_, .snocL st⟩
  | outC hc1 _ ih =>
      intro h0 hwf' heval'; subst h0
      rcases ih rfl hwf' heval' with hn | ⟨c1, st⟩
      · obtain ⟨c2, d, rfl, hn2⟩ := NF.of_sel hwf' heval' hn hc1.of_zero_env
        exact .inr ⟨_, .inOut hn2⟩
      · exact .inr ⟨_, .snocL st⟩
  | conv _ _ _ ihc ihk =>
      intro h0 hwf' heval'; subst h0
      rcases ihc rfl hwf' heval' with hnc | ⟨c1, stc⟩
      · rcases ihk rfl hwf' (.inl ⟨_, rfl, rfl⟩) with hnk | ⟨k1, stk⟩
        · exact .inr ⟨_, .convDone hnc hnk⟩
        · exact .inr ⟨_, .convK hnc stk⟩
      · exact .inr ⟨_, .snocL stc⟩
  | cvar _ _ _ => intro h0; subst h0; exact Fin.elim0 ‹Fin 0›
  | fix _ hsp _ _ ih _ =>
      intro h0 hwf' heval'; subst h0
      rcases ih rfl hwf' heval' with hn | ⟨c1, st⟩
      · have hsp0 : SpineSafe _ = true := ProdSpine_mono (fun _ _ => rfl) _ hsp
        exact .inr ⟨_, .fix hn hsp0⟩
      · exact .inr ⟨_, .snocL st⟩
  | tyEq _ _ ih => intro h0 hwf' heval'; exact ih h0 hwf' heval'
  | pathEq _ _ ih => intro h0 hwf' _; exact ih h0 hwf' (.inl ⟨_, rfl, rfl⟩)

theorem Step.progress {Γ : Ctx s} (hwf : Γ.WF) {p : Path s} {c : Co s 0} {T : Ty s}
    (hc : CoTy true Γ CoEnv.empty (some p) c (.path p) T) : NF c ∨ ∃ c', Step c c' :=
  Step.progress_eval hwf (.inl ⟨p, rfl, rfl⟩) hc

theorem Step.progress_all {Γ : Ctx s} (hwf : Γ.WF) {S0 : Ty s} {T0 : Ty (s,x)}
    {c : Co s 0} {T : Ty s}
    (hc : CoTy true Γ CoEnv.empty none c (.ty (.all S0 T0)) T) : NF c ∨ ∃ c', Step c c' :=
  Step.progress_eval hwf (.inr ⟨rfl, S0, T0, rfl⟩) hc

end CoPDotSimp

import Coercions.Direct.Archive.CoDotFix.Machine

/-!
# CoDot-Fix Admin: constructive termination of administrative machine steps (`AStep.wf`)
-/

namespace CoDotFix

open FCdot (Kind Sig BVar Rename Label)
open DotMNF (Ty Path)

/-- The real steps: the five rules of `MStep` that erase to a step of DOT-MNF. -/
inductive RStep : State s → State s' → Prop where
  | letPush : RStep ⟨σ, K, .tm (.let t u)⟩ ⟨σ, .let u :: K, .tm t⟩
  | alloc : RStep ⟨σ, .let u :: K, .tm (.val v c)⟩
      ⟨.cons σ v, Cont.weaken K, .tm (u.csubst (CoSub.narrow c))⟩
  | letRef : RStep ⟨σ, .let u :: K, .tm (.ref y c)⟩ ⟨σ, K, .tm (u.csubst (CoSub.inst y c))⟩
  | beta : σ.lookup f = .lam S t →
      RStep ⟨σ, K, .app (.ret ⟨f, []⟩) z e⟩ ⟨σ, K, .tm (t.csubst (CoSub.inst z e))⟩
  | select : σ.lookup y = .obj d → d.lookupTrm a = some t →
      RStep ⟨σ, K, .sel (.ret ⟨y, []⟩) a⟩ ⟨σ, K, .tm (t.csubst (CoSub.inst y .id))⟩

theorem RStep.toMStep {st : State s} {st' : State s'} (h : RStep st st') : MStep st st' := by
  cases h with
  | letPush => exact .letPush
  | alloc => exact .alloc
  | letRef => exact .letRef
  | beta h => exact .beta h
  | select h1 h2 => exact .select h1 h2

/-! ### Constructive termination of administrative machine steps (`AStep.wf`) -/

inductive AStep : State s → State s → Prop where
  | castPush : AStep ⟨σ, K, .tm (.cast t c)⟩ ⟨σ, .co c :: K, .tm t⟩
  | coRef : AStep ⟨σ, .co c :: K, .tm (.ref y e)⟩ ⟨σ, K, .tm (.ref y (.seq e c))⟩
  | coVal : AStep ⟨σ, .co c :: K, .tm (.val v e)⟩ ⟨σ, K, .tm (.val v (.seq e c.weaken))⟩
  | focusSel : AStep ⟨σ, K, .tm (.proj x c a)⟩ ⟨σ, K, .sel (.app (.ret ⟨x, []⟩) c) a⟩
  | focusApp : AStep ⟨σ, K, .tm (.app x c y d)⟩ ⟨σ, K, .app (.app (.ret ⟨x, []⟩) c) y d⟩
  | evSel : Step σ.Defines e e' → AStep ⟨σ, K, .sel e a⟩ ⟨σ, K, .sel e' a⟩
  | evApp : Step σ.Defines e e' → AStep ⟨σ, K, .app e z d⟩ ⟨σ, K, .app e' z d⟩
  | peelSel : AStep ⟨σ, K, .sel (.ret ⟨x, .fld a c :: ws⟩) a⟩
      ⟨σ, .co c :: K, .sel (.ret ⟨x, ws⟩) a⟩
  | peelApp : AStep ⟨σ, K, .app (.ret ⟨f, .all c d :: ws⟩) z e⟩
      ⟨σ, .co (d.csubst (CoSub.inst z e)) :: K, .app (.ret ⟨f, ws⟩) z (.seq e c)⟩


theorem AStep.toMStep {st st' : State s} (h : AStep st st') : MStep st st' := by
  cases h with
  | castPush => exact .castPush
  | coRef => exact .coRef
  | coVal => exact .coVal
  | focusSel => exact .focusSel
  | focusApp => exact .focusApp
  | evSel h => exact .evSel h
  | evApp h => exact .evApp h
  | peelSel => exact .peelSel
  | peelApp => exact .peelApp

theorem MStep.split {st : State s} {st' : State s'} (h : MStep st st') :
    RStep st st' ∨ ∃ (e : s' = s), AStep st (e ▸ st') := by
  cases h with
  | letPush => exact .inl .letPush
  | alloc => exact .inl .alloc
  | letRef => exact .inl .letRef
  | beta h => exact .inl (.beta h)
  | select h1 h2 => exact .inl (.select h1 h2)
  | castPush => exact .inr ⟨rfl, .castPush⟩
  | coRef => exact .inr ⟨rfl, .coRef⟩
  | coVal => exact .inr ⟨rfl, .coVal⟩
  | focusSel => exact .inr ⟨rfl, .focusSel⟩
  | focusApp => exact .inr ⟨rfl, .focusApp⟩
  | evSel h => exact .inr ⟨rfl, .evSel h⟩
  | evApp h => exact .inr ⟨rfl, .evApp h⟩
  | peelSel => exact .inr ⟨rfl, .peelSel⟩
  | peelApp => exact .inr ⟨rfl, .peelApp⟩

def Tm.admElim : Tm s → Nat
  | .cast t _ => t.admElim
  | .proj _ c _ | .app _ c _ _ => ElimCo c
  | _ => 0

def Tm.admUnf : Tm s → Nat
  | .cast t _ => t.admUnf
  | .proj _ c _ | .app _ c _ _ => UnfCo c
  | _ => 0

def Tm.admPend : Tm s → Nat
  | .cast t _ => t.admPend + 1
  | .proj _ c _ | .app _ c _ _ => c.pend + 1
  | _ => 0

def Run.admElim : Run s → Nat
  | .tm t => t.admElim
  | .sel e _ | .app e _ _ => ElimEv e

def Run.admUnf : Run s → Nat
  | .tm t => t.admUnf
  | .sel e _ | .app e _ _ => UnfEv e

def Run.admPend : Run s → Nat
  | .tm t => t.admPend
  | .sel e _ | .app e _ _ => PendEv e

def Cont.casts : Cont s → Nat
  | [] => 0
  | .let _ :: K => Cont.casts K
  | .co _ :: K => Cont.casts K + 1

def State.adm (st : State s) : Nat × Nat × Nat :=
  (st.t.admElim, st.t.admUnf, 2 * st.t.admPend + Cont.casts st.K)

theorem AStep.adm_lt {st st' : State s} (h : AStep st st') : Lex3 st'.adm st.adm := by
  cases h with
  | castPush | coRef | coVal =>
      simp only [State.adm, Run.admElim, Run.admUnf, Run.admPend, Tm.admElim, Tm.admUnf, Tm.admPend,
        Cont.casts]
      exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))
  | focusSel | focusApp =>
      simp only [State.adm, Run.admElim, Run.admUnf, Run.admPend, Tm.admElim, Tm.admUnf, Tm.admPend,
        ElimEv, ElimWs, UnfEv, PendEv, Wrap.listWeight, Nat.zero_add]
      exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))
  | evSel hst | evApp hst =>
      simp only [State.adm, Run.admElim, Run.admUnf, Run.admPend]
      rcases lex3_cases (Step.lex_lt hst) with hlt | ⟨heq1, hlt⟩ | ⟨heq1, heq2, hlt⟩
      · exact Prod.Lex.left _ _ hlt
      · rw [heq1]; exact Prod.Lex.right _ (Prod.Lex.left _ _ hlt)
      · rw [heq1, heq2]; exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))
  | peelSel | peelApp =>
      simp only [State.adm, Run.admElim, Run.admUnf, Run.admPend, ElimEv, ElimWs, ElimWrap,
        UnfEv, PendEv, Wrap.listWeight, Wrap.stored, Cont.casts, Nat.zero_add]
      exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

/-- **Unconditional constructive termination of administrative machine steps!** -/
theorem AStep.wf (s : Sig) : WellFounded (fun (st' st : State s) => AStep st st') :=
  Subrelation.wf (fun h => AStep.adm_lt h) (InvImage.wf State.adm lex3_wf)


end CoDotFix

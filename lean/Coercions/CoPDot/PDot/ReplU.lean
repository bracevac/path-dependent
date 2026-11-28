import Coercions.CoPDot.Core.PathRules

/-!
# Port of `Coercions.PDot.Source.Repl` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/vendor/Coercions/PDot/Source/Repl.lean` (sha256 `f941674ef39889670a709f454769bdecb51df850976cc0c5a4351ec746c9e621`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace PDotU


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

mutual
def Repl.hole {p q : Path s} {T T' : Ty s} : Repl p q T T' → Ty (s,x)
  | .rrcd r => .rcd r.hole
  | .rand1 (U := U) r => .and r.hole U.weaken
  | .ror1 (U := U) r => .or r.hole U.weaken
  | .rand2 (U := U) r => .and U.weaken r.hole
  | .ror2 (U := U) r => .or U.weaken r.hole
  | .rpath (bs := bs) (A := A) => .sel ((Path.var .here).ext bs) A
  | .rbnd r => .mu (r.hole.rename Rename.swap)                       -- hole variable h moved past z of μ(z. _)
  | .rall1 (U := U) r => .all r.hole (U.rename Rename.succ.lift)     -- U weakened under z of ∀(z : _) U
  | .rall2 (U := U) r => .all U.weaken (r.hole.rename Rename.swap)   -- hole variable h moved past z of ∀(z : U) _
  | .rsngl (bs := bs) => .sngl ((Path.var .here).ext bs)
def ReplDec.hole {p q : Path s} {D D' : Dec s} : ReplDec p q D D' → Dec (s,x)
  | .rdtyp1 (A := A) (U := U) r => .typ A r.hole U.weaken
  | .rdtyp2 (A := A) (U := U) r => .typ A U.weaken r.hole
  | .rdtrm (a := a) r => .trm a r.hole
end

theorem Ty.rename_eq_subst (T : Ty s₁) (ρ : Rename s₁ s₂) :
    T.rename ρ = T.subst (PathSubst.ofRename ρ) :=
  (Ty.subst_ofRename T ρ).symm


theorem Ty.subst_ofRename_id (T : Ty s) : T.subst (PathSubst.ofRename Rename.id) = T := by
  rw [Ty.subst_ofRename, Ty.rename_id]


/-- Exchanging the hole variable past a binder, then opening it at `u` under the binder, is opening
at `u↑`. -/
theorem PathSubst.ofRename_swap_comp_one_lift (u : Path s) :
    (PathSubst.ofRename (Rename.swap (s := s) (k1 := .var) (k2 := .var))).comp (PathSubst.one u).lift
      = PathSubst.one (u.weaken (k := .var)) := by
  apply PathSubst.funext'
  intro y
  rcases y with _ | ⟨_ | y⟩ <;> rfl


/-- Weakening past the hole variable under a binder, then opening the hole under the binder, is the
identity. -/
theorem PathSubst.ofRename_succ_lift_comp_one_lift (u : Path s) :
    (PathSubst.ofRename ((Rename.succ (s := s) (k := .var)).lift (k := .var))).comp
        (PathSubst.one u).lift
      = PathSubst.ofRename Rename.id := by
  apply PathSubst.funext'
  intro y
  rcases y with _ | ⟨_ | y⟩ <;> rfl


theorem Path.here_ext_subst_one (u : Path s) (bs : List Label) :
    ((Path.var .here : Path (s,x)).ext bs).subst (PathSubst.one u) = u.ext bs := by
  rw [Path.ext_subst]
  rfl


mutual
/-- The hole opened at `u` is the left side when `u = p` and the right side when `u = q`. -/
theorem Repl.hole_open : ∀ {p q : Path s} {T T' : Ty s} (r : Repl p q T T') (u : Path s),
    (u = p → r.hole.substPath u = T) ∧ (u = q → r.hole.substPath u = T')
  | _, _, _, _, .rrcd r, u => by
      have ih := ReplDec.hole_open r u
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      simp only [Repl.hole, Ty.substPath, Ty.subst] <;>
      rw [← Dec.substPath]
      · rw [ih.1 h]
      · rw [ih.2 h]
  | _, _, _, _, .rand1 (U := U) r, u => by
      have ih := Repl.hole_open r u
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      simp only [Repl.hole, Ty.substPath, Ty.subst] <;>
      rw [← Ty.substPath, ← Ty.substPath, Ty.weaken_substPath]
      · rw [ih.1 h]
      · rw [ih.2 h]
  | _, _, _, _, .ror1 (U := U) r, u => by
      have ih := Repl.hole_open r u
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      simp only [Repl.hole, Ty.substPath, Ty.subst] <;>
      rw [← Ty.substPath, ← Ty.substPath, Ty.weaken_substPath]
      · rw [ih.1 h]
      · rw [ih.2 h]
  | _, _, _, _, .rand2 (U := U) r, u => by
      have ih := Repl.hole_open r u
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      simp only [Repl.hole, Ty.substPath, Ty.subst] <;>
      rw [← Ty.substPath, ← Ty.substPath, Ty.weaken_substPath]
      · rw [ih.1 h]
      · rw [ih.2 h]
  | _, _, _, _, .ror2 (U := U) r, u => by
      have ih := Repl.hole_open r u
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      simp only [Repl.hole, Ty.substPath, Ty.subst] <;>
      rw [← Ty.substPath, ← Ty.substPath, Ty.weaken_substPath]
      · rw [ih.1 h]
      · rw [ih.2 h]
  | _, _, _, _, .rpath (bs := bs) (A := A), u => by
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h <;>
      simp only [Repl.hole, Ty.substPath, Ty.subst, Path.here_ext_subst_one]
  | _, _, _, _, .rbnd r, u => by
      have ih := Repl.hole_open r u.weaken
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      simp only [Repl.hole, Ty.substPath, Ty.subst] <;>
      rw [Ty.rename_eq_subst, Ty.subst_subst, PathSubst.ofRename_swap_comp_one_lift, ← Ty.substPath]
      · rw [ih.1 (by rw [h])]
      · rw [ih.2 (by rw [h])]
  | _, _, _, _, .rall1 (U := U) r, u => by
      have ih := Repl.hole_open r u
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      simp only [Repl.hole, Ty.substPath, Ty.subst] <;>
      rw [Ty.rename_eq_subst U, Ty.subst_subst, PathSubst.ofRename_succ_lift_comp_one_lift,
        Ty.subst_ofRename_id, ← Ty.substPath]
      · rw [ih.1 h]
      · rw [ih.2 h]
  | _, _, _, _, .rall2 (U := U) r, u => by
      have ih := Repl.hole_open r u.weaken
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      simp only [Repl.hole, Ty.substPath, Ty.subst] <;>
      rw [Ty.rename_eq_subst _ Rename.swap, Ty.subst_subst, PathSubst.ofRename_swap_comp_one_lift,
        ← Ty.substPath, ← Ty.substPath, Ty.weaken_substPath]
      · rw [ih.1 (by rw [h])]
      · rw [ih.2 (by rw [h])]
  | _, _, _, _, .rsngl (bs := bs), u => by
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h <;>
      simp only [Repl.hole, Ty.substPath, Ty.subst, Path.here_ext_subst_one]
theorem ReplDec.hole_open : ∀ {p q : Path s} {D D' : Dec s} (r : ReplDec p q D D') (u : Path s),
    (u = p → r.hole.substPath u = D) ∧ (u = q → r.hole.substPath u = D')
  | _, _, _, _, .rdtyp1 (U := U) r, u => by
      have ih := Repl.hole_open r u
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      simp only [ReplDec.hole, Dec.substPath, Dec.subst] <;>
      rw [← Ty.substPath, ← Ty.substPath, Ty.weaken_substPath]
      · rw [ih.1 h]
      · rw [ih.2 h]
  | _, _, _, _, .rdtyp2 (U := U) r, u => by
      have ih := Repl.hole_open r u
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      simp only [ReplDec.hole, Dec.substPath, Dec.subst] <;>
      rw [← Ty.substPath, ← Ty.substPath, Ty.weaken_substPath]
      · rw [ih.1 h]
      · rw [ih.2 h]
  | _, _, _, _, .rdtrm r, u => by
      have ih := Repl.hole_open r u
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      simp only [ReplDec.hole, Dec.substPath, Dec.subst] <;>
      rw [← Ty.substPath]
      · rw [ih.1 h]
      · rw [ih.2 h]
end

/-- The hole opened at `p` is `T`, opened at `q` it is `T'`. -/
theorem Repl.hole_spec (r : Repl p q T T') : r.hole.substPath p = T ∧ r.hole.substPath q = T' :=
  ⟨(r.hole_open p).1 rfl, (r.hole_open q).2 rfl⟩


mutual
theorem Ty.tight_subst : ∀ (T : Ty s₁) (σ : PathSubst s₁ s₂),
    T.tight = true → (T.subst σ).tight = true
  | .top, _, _ => rfl
  | .bot, _, _ => rfl
  | .rcd D, σ, h => Dec.tight_subst D σ h
  | .and T U, σ, h => by
      simp only [Ty.tight, Bool.and_eq_true] at h
      simp only [Ty.subst, Ty.tight, Bool.and_eq_true]
      exact ⟨Ty.tight_subst T σ h.1, Ty.tight_subst U σ h.2⟩
  | .or _ _, _, _ => rfl  -- **GDOT-80**: a union is tight (`OptV.lean`, `Ty.tight`)
  | .sel _ _, _, _ => rfl
  | .mu T, σ, h => Ty.tight_subst T σ.lift h
  | .all _ _, _, _ => rfl
  | .sngl _, _, _ => rfl
theorem Dec.tight_subst : ∀ (D : Dec s₁) (σ : PathSubst s₁ s₂),
    D.tight = true → (D.subst σ).tight = true
  | .typ _ T U, σ, h => by
      have hTU : T = U := of_decide_eq_true h
      subst hTU
      exact decide_eq_true rfl
  | .trm _ T, σ, h => Ty.tight_subst T σ h
end

end PDotU

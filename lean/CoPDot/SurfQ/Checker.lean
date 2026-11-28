import FourQ.Target
import OptWApps
import SurfQ.Alg

/-!
# GDOT-88: a contract for a later-free surface checker

**Inputs**: a closed term of the pinned pDOT∨ syntax `PDotU.Tm []` and a requested ordinary type
`PDotU.Ty []`.  The user writes the precise annotation of every literal and the parameter type of
every function (the pinned syntax carries them); marks, sealing trees, claims, derivations,
laters and skips are internal.  **Success** is ordinary `OptW.STyw .nil SCl.empty t T`.

* **The one choice** (`sealRule`, `treeOf`): the interface tree of a literal seals exactly its
  **self-cyclic** type definitions `A = z.A`, each with the claim `⊤..⊤`; every other member is
  plain.  It is a function of the definitions.
* **The fragment** (`inFrag`): a literal, or `let x = literal in c` with `c` a path or a path
  applied to a path; the definitions are type definitions and functions whose bodies are paths.
* **Acceptance through the rule** (`ViaRule`): the shape that an accepted input must have, with
  the tree `treeOf ds`; `viaRule_sound` gives `STyw` from it (checked).
* **Positive obligations, discharged at the level of `ViaRule`** (checked): the four-member
  object at its interface (`four_via`) and the sealed cyclic method at `⊤` (`cyc_via`).
* **A discriminating refusal** (checked): the actual Option module is outside the fragment and is
  typed at its exported interface (`option_refused_typable`), so a refusal is not a proof of
  untypability.
* **The checker contract** (`CheckerContract`, proposed, not implemented): an `Outcome`-valued
  procedure whose acceptances go through the rule, which refuses outside the fragment, and which
  accepts both examples.
-/

namespace SurfQ

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx Tm Val Def Defs)
open SealSourceW
open OptW
open FourQ

/-! ## 3. Acceptance through the rule, and its soundness -/

/-- **The shape of an accepted input**: its literal is typed with the tree `treeOf ds`; the
definitions at the precise annotation, the tree in justification mode, and the requested type at
the allocation variable (a literal) or for the client (a `let`), in ordinary mode. -/
inductive ViaRule : Tm [] → Ty [] → Prop where
  | lit {P : Ty ([],x)} {ds : Defs ([],x)} {T : Ty []} :
      Nonempty (SDefsw (Ctx.nil.consSelf P) (SCl.empty.cons (claims (treeOf ds).flat)) (.var .here) ds P) →
      Nonempty (TreeTy 0 Ctx.nil SCl.empty P ds (treeOf ds)) →
      Nonempty (STyw (Ctx.nil.cons (.mu P)) (SCl.empty.cons (claims (treeOf ds).flat))
        (.path (.var .here)) T.weaken) →
      ViaRule (.val (.new P ds)) T
  | lett {P : Ty ([],x)} {ds : Defs ([],x)} {c : Tm ([],x)} {T : Ty []} :
      Nonempty (SDefsw (Ctx.nil.consSelf P) (SCl.empty.cons (claims (treeOf ds).flat)) (.var .here) ds P) →
      Nonempty (TreeTy 0 Ctx.nil SCl.empty P ds (treeOf ds)) →
      Nonempty (STyw (Ctx.nil.cons (.mu P)) (SCl.empty.cons (claims (treeOf ds).flat)) c T.weaken) →
      ViaRule (.lett (.val (.new P ds)) c) T

/-- **Soundness of the rule's shape** (checked): the accepted rules `ty_new_pub`, `ty_let_tree`. -/
theorem viaRule_sound {t : Tm []} {T : Ty []} : ViaRule t T → Nonempty (STyw .nil SCl.empty t T)
  | .lit ⟨d⟩ ⟨k⟩ ⟨a⟩ => ⟨.ty_new_pub _ d k a⟩
  | .lett ⟨d⟩ ⟨k⟩ ⟨c⟩ => ⟨.ty_let_tree _ d k c⟩

/-! ## 4. The two examples, through the rule -/

/-- The rule gives the four-member object the empty tree. -/
theorem treeOf_four : treeOf DefsFour = M0 := by simp [treeOf, sealRule, selfCyclic]

theorem four_inFrag : inFrag PFour = true := rfl

/-- **The four-member object at its interface, through the rule** (checked). -/
theorem four_via : ViaRule PFour IFaceE :=
  .lit (by rw [treeOf_four]; exact ⟨fourDefs _⟩) (by rw [treeOf_four]; exact ⟨fourTree SCl.empty⟩)
    (by rw [treeOf_four]; exact ⟨fourAlloc _⟩)

/-! ### The sealed cyclic method -/

abbrev LA : Label := SealSourceOld.Base.LA
abbrev lm : Label := SealSourceOld.Base.lm
abbrev zA {s : Sig} : Ty (s,x) := .sel (.var .here) LA

/-- `{A : z.A..z.A} ∧ {m : ∀(v : z.A) z.A}`. -/
abbrev T1 {s : Sig} : Ty (s,x) :=
  .and (.rcd (.typ LA zA zA)) (.rcd (.trm lm (.all zA (.sel (.var (.there .here)) LA))))

abbrev cycDefs : Defs ([],x) :=
  .cons (.cons .nil (.typ LA zA)) (.trm lm (.defv (.lam zA (.path (.var .here)))))

/-- `let x = ν(z : T1) {A = z.A; m = λ(v : z.A). v} in x.m x`, in the pinned syntax. -/
abbrev cycW : Tm [] := .lett (.val (.new T1 cycDefs)) (.app ((Path.var .here).sel lm) (.var .here))

/-- The tree that the rule chooses for the cyclic method: `A : ⊤..⊤ as z.A`. -/
abbrev cycM : STree [] := .node [⟨LA, zA, .top, .top⟩] .nil

/-- The rule seals `A = z.A`, with the claim `⊤..⊤`: the interface of the accepted typing. -/
theorem treeOf_cyc : treeOf cycDefs = cycM := by simp [treeOf, sealRule, selfCyclic]

theorem cyc_inFrag : inFrag cycW = true := rfl

/-- The claims of the tree. -/
abbrev Δc : SCl ([],x) := SCl.empty.cons (claims cycM.flat)

def cycDefsTy : SDefsw (Ctx.nil.consSelf T1) Δc (.var .here) cycDefs T1 :=
  .ty_defs_cons (.ty_defs_one .ty_def_typ) (.ty_def_all (.ty_all_intro (.ty_var rfl))) rfl

/-- The tree: `⊤ <: z.A` by the claim's own lower bound (`JSub.inj`), `z.A <: ⊤`. -/
def cycTree : TreeTy 0 Ctx.nil SCl.empty T1 cycDefs cycM :=
  .node
    (fun e he => by cases List.mem_singleton.mp he; rfl)
    (by decide)
    (fun e he => by cases List.mem_singleton.mp he; exact .inj rfl)
    (fun e he => by cases List.mem_singleton.mp he; exact .top)
    .nil

/-- The client `x.m x : ⊤`: `x.m : ∀(v : x.A) x.A` from the precise type, and `x : x.A` through
the claim `x : {A : ⊤..⊤}`. -/
def cycClient : STyw (Ctx.nil.cons (.mu T1)) Δc (.app ((Path.var .here).sel lm) (.var .here))
    (Ty.top : Ty []).weaken :=
  .ty_sub
    (.ty_all_elim (S := zA) (T := .sel (.var (.there .here)) LA)
      (.ty_new_elim (.ty_sub (.ty_rec_elim (T := T1) (.ty_var rfl)) .subtyp_and12))
      (.ty_sub (.ty_var rfl) (.subtyp_trans .subtyp_top (.subtyp_sel2 (T := .top) (.ty_claim rfl)))))
    .subtyp_top

/-- **The sealed cyclic method at `⊤`, through the rule** (checked). -/
theorem cyc_via : ViaRule cycW .top :=
  .lett (by rw [treeOf_cyc]; exact ⟨cycDefsTy⟩) (by rw [treeOf_cyc]; exact ⟨cycTree⟩)
    (by rw [treeOf_cyc]; exact ⟨cycClient⟩)

/-- Its typing, at empty external claims. -/
theorem cyc_typed : Nonempty (STyw .nil SCl.empty cycW .top) := viaRule_sound cyc_via

theorem four_typed : Nonempty (STyw .nil SCl.empty PFour IFaceE) := viaRule_sound four_via

/-! ## 5. A refusal is not a proof of untypability -/

/-- **The actual Option module** is outside the fragment (its definitions store an object and
return a literal) and is typed at its exported interface, from the accepted record (checked). -/
theorem option_refused_typable :
    inFrag (.val OptQ.modP) = false ∧
      Nonempty (STyw .nil SCl.empty (.val OptQ.modP) (OptQ.hoptionModT (s := [])).erase) := by
  exact ⟨rfl, ⟨OptW.modExport_w SCl.empty⟩⟩

/-! ## 6. The two examples are accepted by the procedure `Alg` (checked) -/

theorem sealRule_four : sealRule DefsFour = [] := by simp [sealRule, selfCyclic]

/-- The four-member annotation opened at the allocation variable, and the opened interface. -/
abbrev Pk : Ty ([],x) :=
  .and (.and (.and (.rcd (.typ lB Se Se)) (.rcd (.typ lC Se Se)))
    (.rcd (.typ lA (.sel xa lB) (.sel xa lB)))) (.rcd (.typ lD Se Se))
abbrev Ik : Ty ([],x) :=
  .and (.rcd (.typ lB Se Se)) (.and (.rcd (.typ lC Se .top))
    (.and (.rcd (.typ lA Se (.sel xa lC))) (.and (.rcd (.typ lD .bot (.sel xa lA))) .top)))

theorem openAt_four : openAt PrecFour = Pk := rfl

/-- **The four-member object at its interface is accepted** (checked): the same-self step is
`selL` for the upper bound of `B`, then `selR` for the lower bound of `C`. -/
theorem alg_four : Alg PFour IFaceE := by
  refine .lit rfl (by decide) (.cons (.cons (.cons (.one .typ) .typ) .typ) .typ) ?_
  rw [sealRule_four, openAt_four]
  show ASub (bndX [] Pk) Pk Ik
  have hB : bndX [] Pk xa lB = some (Se, Se) := rfl
  have hC : bndX [] Pk xa lC = some (Se, Se) := rfl
  have hA : bndX [] Pk xa lA = some (.sel xa lB, .sel xa lB) := rfl
  exact .andR (.andL1 (.andL1 (.andL1 .refl)))
    (.andR (.andL1 (.andL1 (.andL2 (.typ .refl .top))))
      (.andR (.andL1 (.andL2 (.typ (.selR hB .refl) (.selL hB (.selR hC .refl)))))
        (.andR (.andL2 (.typ .bot (.selR hA (.selR hB .refl)))) .top)))

theorem sealRule_cyc : sealRule cycDefs = [⟨LA, zA, .top, .top⟩] := by simp [sealRule, selfCyclic]

/-- The cyclic annotation opened at the allocation variable. -/
abbrev T1x : Ty ([],x) :=
  .and (.rcd (.typ LA (.sel xa LA) (.sel xa LA)))
    (.rcd (.trm lm (.all (.sel xa LA) (.sel (.var (.there .here)) LA))))

theorem openAt_cyc : openAt T1 = T1x := rfl

/-- **The sealed cyclic method at `⊤` is accepted** (checked): the argument `x` is below `x.A`
by the claim's lower bound `⊤`. -/
theorem alg_cyc : Alg cycW .top := by
  refine .lett rfl rfl (by decide) (.cons (.one .typ) (.ret .refl)) ?_
  rw [sealRule_cyc, openAt_cyc]
  have hA : bndX [⟨LA, zA, .top, .top⟩] T1x xa LA = some (.top, .top) := rfl
  exact .app rfl rfl (.selR hA .top) .top

/-! ## 7. The proposed contract (not implemented) -/

/-- Why an input is refused.  A refusal makes **no** claim about typability. -/
inductive Refusal : Type where
  /-- The input is not in the fragment (`inFrag`). -/
  | outsideFragment
  /-- In the fragment, but `Alg` does not hold (or the search gave up). -/
  | notAccepted
  deriving DecidableEq, Repr

inductive Outcome : Type where
  | accept
  | refuse (r : Refusal)
  deriving DecidableEq, Repr

/-- **The soundness obligation** (proposed, not proved): every accepted input is typed through
the rule's tree. -/
def AlgSound : Prop := ∀ t T, Alg t T → ViaRule t T

/-- **The proposed contract** of a surface checker `run`: it decides the procedure `Alg`, and
refuses outside the fragment as such. -/
structure CheckerContract (run : Tm [] → Ty [] → Outcome) : Prop where
  decides : ∀ t T, run t T = .accept ↔ Alg t T
  outside : ∀ t T, inFrag t = false → run t T = .refuse .outsideFragment

/-- **Every successful check is sound**, from the contract and the soundness obligation (checked). -/
theorem CheckerContract.sound {run : Tm [] → Ty [] → Outcome} (h : CheckerContract run)
    (hs : AlgSound) {t : Tm []} {T : Ty []} (ha : run t T = .accept) :
    Nonempty (STyw .nil SCl.empty t T) :=
  viaRule_sound (hs t T ((h.decides t T).mp ha))

/-- **The two positive obligations** follow from the contract (checked). -/
theorem CheckerContract.four {run : Tm [] → Ty [] → Outcome} (h : CheckerContract run) :
    run PFour IFaceE = .accept := (h.decides _ _).mpr alg_four

theorem CheckerContract.cyc {run : Tm [] → Ty [] → Outcome} (h : CheckerContract run) :
    run cycW .top = .accept := (h.decides _ _).mpr alg_cyc

/-- **Under the contract the Option module is refused although it is typed** (checked): a refusal
is not untypability. -/
theorem CheckerContract.option {run : Tm [] → Ty [] → Outcome} (h : CheckerContract run) :
    run (.val OptQ.modP) (OptQ.hoptionModT (s := [])).erase = .refuse .outsideFragment ∧
      Nonempty (STyw .nil SCl.empty (.val OptQ.modP) (OptQ.hoptionModT (s := [])).erase) :=
  ⟨h.outside _ _ option_refused_typable.1, option_refused_typable.2⟩

/-- The two clauses of the contract agree: outside the fragment, `Alg` fails (checked). -/
theorem alg_outside {t : Tm []} {T : Ty []} (hf : inFrag t = false) : ¬ Alg t T := fun ha => by
  rw [ha.inFrag] at hf; exact Bool.noConfusion hf

end SurfQ

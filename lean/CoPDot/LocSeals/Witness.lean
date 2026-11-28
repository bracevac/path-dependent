import LocSeals.Opening

/-!
# The nested cyclic object, sealed at its literal location (GDOT-13, new)

The context is the one of the allocated candidate of GDOT-12 (`Exact.lean` checks the identity
with the accepted declarations):

```text
C(w) = {A : w.A..w.A} ∧ {m : ∀(v : w.A) w.A}
o : μ(z. {n : μ(w. C(w))})
```

One seal, at the **nested location** `o.n`: the member `A`, defined as `o.n.A`, at the bounds
`⊤..⊤`, with the lower justification `dnS o.n A ⊤` and the upper justification `top`.

* `sealed0`: the context and the table satisfy the invariant with the rank, by one allocation
  from the empty store with a one-entry list.  The bound of the potential is the bound of the
  list (`SealedR.consList`).
* `Pn`, `Pn_typed`, `Pn_path`, `Pn_backed`: typed and backed evidence whose path is `o.n` and
  whose type is `o.n.A`.  Over the table with no entry there is none (GDOT-12).
* `witness_run`: its evaluation, a connected trace to the suspension labelled `(o.n, A)`;
  `witness_eval`: the general theorem for it; `In_view`: the suspension is a view at `o.n.A`.
* `force_run`: a projection `o.n.A <: ⊤` through the sealed claim of `o.n`.  The trace fetches
  the claim, **forces** the suspension at `o.n` and suspends again.
  `precise_force_run`: the same through the precise evidence of `o.n`.
* **The opening for this witness.**  The seal as it is written under the self `w` of the nested
  literal, and its opening at `o.n` by `[w := unfold (sel (unfold o) n)]`: the opened coercions
  are those of the table (`open_c`, `open_d`), typed (`opened_typed`), backed (`opened_backed`)
  and below the level of the root (`opened_below`).
* `open_image_matters`: other typed and backed evidence for the same path, with a recursive
  coercion in it, takes a coercion below the bound to one that is not.  The condition on the
  image in `below_open_at` is not implied by typing and backing.

This is a witness of the evidence layer.  It is not a source derivation of the program of
GDOT-12: stored literals carry no seal list for a nested definition, and no source rule
introduces this seal.
-/

namespace LocSeals.Witness

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv)
open CoPDotAnn (PEv Co PTy CTy ESub)
open CoPDotEval
open SealPaths
open LocSeals

abbrev S1 : Sig := ([] : Sig),x
abbrev S2 : Sig := S1,x

abbrev LA : Label := .typ 0
abbrev lm : Label := .trm 0
abbrev ln : Label := .trm 1

/-- `C(w) = {A : w.A..w.A} ∧ {m : ∀(v : w.A) w.A}`, under one more binder. -/
abbrev C1 {s : Sig} : Ty ((s,x),x) :=
  .and (.rcd (.typ LA (.sel (.var .here) LA) (.sel (.var .here) LA)))
    (.rcd (.trm lm (.all (.sel (.var .here) LA) (.sel (.var (.there .here)) LA))))

/-- `{n : μ(w. C(w))}`, the type of the outer literal under its self. -/
abbrev To {s : Sig} : Ty (s,x) := .rcd (.trm ln (.mu C1))

/-- `o : μ(z. {n : μ(w. C(w))})`. -/
abbrev Γ₀ : Ctx S1 := Ctx.nil.cons (.mu To)

abbrev o : Path S1 := .var .here
abbrev on : Path S1 := o.sel ln

/-- `C(o.n)`, the opened type of the nested object. -/
abbrev Con : Ty S1 :=
  .and (.rcd (.typ LA (.sel on LA) (.sel on LA)))
    (.rcd (.trm lm (.all (.sel on LA) (.sel ((Path.var (.there .here)).sel ln) LA))))

theorem To_loc : LocTy (.mu (To (s := ([] : Sig)))) := by
  refine .mu (.one (.mu (.and (.one .typ) (.one .all) ?_)))
  intro l h₁ h₂
  simp only [recLabels, decLabel, List.mem_singleton] at h₁ h₂
  rw [h₁] at h₂
  cases h₂

/-- `o.n` is a literal location, declared at `μ(w. C(w))`. -/
theorem on_loc : Loc Γ₀ on (.mu C1) :=
  .fld (T := To.rename (Rename.succ (k := .var)).lift) (Loc.var .here) .refl .mu

/-! ## The seal at `o.n` -/

/-- `{A : ⊤..⊤}` at `o.n`, by the suspended injection at `o.n` itself and `top`. -/
abbrev sealN : MemSeal S1 := ⟨.top, .top, .dnS on LA .top, .top⟩

abbrev E₀ : List (Entry S1) := [⟨on, LA, sealN⟩]

/-- The table: one entry, at the nested location. -/
abbrev Ξ₀ : SealTab S1 := consTab SealTab.empty (listTab E₀)

theorem seal_on : Ξ₀ on LA = some sealN := rfl

theorem e0_inv {l : Path S1} {A : Label} {m : MemSeal S1} (h : listTab E₀ l A = some m) :
    l = on ∧ A = LA ∧ m = sealN := by
  obtain ⟨e, he, h₁, h₂, h₃⟩ := listTab_mem h
  cases List.mem_singleton.mp he
  exact ⟨h₁.symm, h₂.symm, h₃.symm⟩

/-- No entry at the root variable: the seal is not a seal of `o`. -/
theorem no_seal_at_root (A : Label) : Ξ₀ o A = none := by
  cases h : Ξ₀ o A with
  | none => rfl
  | some m =>
      rcases consTab_cases h with ⟨_, hN⟩ | ⟨l₀, m₀, _, h₀, _⟩
      · exact nomatch (e0_inv hN).1
      · cases h₀

/-- **The invariant, with the rank and a potential**, for the context of the candidate and the
table with the seal at `o.n`. -/
theorem sealed0 : SealedR Γ₀ Ξ₀ := by
  refine SealedR.nil.consList To_loc E₀ ?_ ?_ ?_
  · intro l A m _ h
    obtain ⟨rfl, rfl, rfl⟩ := e0_inv h
    exact ⟨_, .sel on LA, on_loc, .left .refl, .dnS, .top⟩
  · intro l A m _ h
    obtain ⟨rfl, rfl, rfl⟩ := e0_inv h
    exact ⟨⟨sealN, seal_on, rfl⟩, trivial⟩
  · intro l A m _ h
    obtain ⟨rfl, rfl, rfl⟩ := e0_inv h
    exact ⟨trivial, trivial⟩

theorem wf0 : WF Γ₀ := sealed0.wf

/-! ## Evidence at `o.n.A` -/

/-- `o`, at its opened type. -/
abbrev Po : PEv S1 := .unfold (.var .here)

theorem Po_typed : PTy (Joinable Γ₀) Γ₀ Po (.rcd (.trm ln (.mu C1))) :=
  PTy.unfold (T := To.rename (Rename.succ (k := .var)).lift) .var

/-- `o.n`, at `μ(w. C(w))`. -/
abbrev Pon : PEv S1 := .sel Po ln

theorem Pon_typed : PTy (Joinable Γ₀) Γ₀ Pon (.mu C1) := .sel Po_typed

/-- `o.n`, at its opened type `C(o.n)`. -/
abbrev Qn : PEv S1 := .unfold Pon

theorem Qn_typed : PTy (Joinable Γ₀) Γ₀ Qn Con := PTy.unfold (T := C1) Pon_typed
theorem Qn_path : Qn.path = on := rfl
theorem Qn_backed : Qn.Backed Ξ₀ := trivial

/-- **Evidence for `o.n` at `o.n.A`**: `o.n`, to `⊤`, and through the suspended injection of the
seal. -/
abbrev Pn : PEv S1 := .cast (.cast Pon .top) (.dnS on LA .top)

theorem Pn_typed : PTy (Joinable Γ₀) Γ₀ Pn (.sel on LA) := .cast (.cast Pon_typed .top) .dnS
theorem Pn_path : Pn.path = on := rfl
theorem Pn_backed : Pn.Backed Ξ₀ := ⟨⟨trivial, trivial⟩, sealN, seal_on, rfl⟩

/-- The bare view of `o.n`. -/
abbrev bon : View S1 := .bare on
/-- `o.n`, injected into `o.n.A` and suspended.  The label is the nested location. -/
abbrev In : View S1 := .inj on LA bon

/-- **The run** of the evidence, to the suspension labelled `(o.n, A)`. -/
theorem witness_run : Steps Γ₀ Ξ₀ (compile Pn) (.ret In) :=
  .step (.app_c (.app_c (.sel_c .unfold_ret))) <|
  .step (.app_c (.app_c .sel_bare)) <|
  .step (.app_c .app_top) <|
  .step .app_dnS <| .refl _                      -- suspended at `o.n`

/-- By the general theorem: the evidence evaluates to a view at `o.n.A`, at the path `o.n`. -/
theorem witness_eval :
    ∃ w, Steps Γ₀ Ξ₀ (compile Pn) (.ret w) ∧ VwTy Γ₀ Ξ₀ w (.sel on LA) ∧ w.path = on :=
  eval_evidence sealed0.sealed Pn_typed Pn_backed

theorem bon_top : VwTy Γ₀ Ξ₀ bon .top :=
  .top (.loc (.refl _) on_loc (ResStar.rfl' wf0 _)) (.refl .top)

/-- The suspension is a view at `o.n.A`. -/
theorem In_view : VwTy Γ₀ Ξ₀ In (.sel on LA) := .inj seal_on bon_top (ResStar.rfl' wf0 _)

/-! ## A projection through the nested seal: the forcing rule runs -/

/-- The sealed claim: `o.n` has `{A : ⊤..⊤}`. -/
abbrev claimN : PEv S1 := .sld on LA .top .top

theorem claimN_typed : PTy (Joinable Γ₀) Γ₀ claimN (.rcd (.typ LA .top .top)) := .sld
theorem claimN_backed : claimN.Backed Ξ₀ := ⟨sealN, seal_on, rfl, rfl⟩

/-- `o.n.A <: ⊤`, through the sealed claim. -/
theorem project_typed : CTy (Joinable Γ₀) Γ₀ (.up claimN LA) (.sel on LA) .top :=
  .up claimN_typed

/-- `o.n` at `o.n.A`, projected to `⊤`. -/
abbrev Pproj : PEv S1 := .cast Pn (.up claimN LA)

theorem Pproj_typed : PTy (Joinable Γ₀) Γ₀ Pproj .top := .cast Pn_typed project_typed
theorem Pproj_backed : Pproj.Backed Ξ₀ := ⟨Pn_backed, claimN_backed⟩

/-- **The run with forcing.**  The injection is suspended at `o.n`, the claim of `o.n` is
fetched, the suspension is forced by the lower justification of the seal of `o.n`, which
suspends again. -/
theorem force_run : Steps Γ₀ Ξ₀ (compile Pproj) (.ret In) :=
  .step (.app_c (.app_c (.app_c (.sel_c .unfold_ret)))) <|
  .step (.app_c (.app_c (.app_c .sel_bare))) <|
  .step (.app_c (.app_c .app_top)) <|
  .step (.app_c .app_dnS) <|                         -- suspended at `o.n`
  .step .app_up <|
  .step (.up_r (.sld seal_on)) <|                    -- the claim of `o.n` is fetched
  .step .up_typ <|
  .step (.app_c (.up_force (.refl _) seal_on)) <|    -- forced: the path leads to `o.n`
  .step (.app_c .app_dnS) <|                         -- suspended again
  .step .app_top <| .refl _

/-- The precise claim of `o.n`: `{A : o.n.A..o.n.A}`. -/
abbrev Rn : PEv S1 := .cast Qn .p1

theorem Rn_typed : PTy (Joinable Γ₀) Γ₀ Rn (.rcd (.typ LA (.sel on LA) (.sel on LA))) :=
  .cast Qn_typed .p1

/-- `o.n` at `o.n.A`, projected through the precise claim: again at `o.n.A`. -/
abbrev Pprec : PEv S1 := .cast Pn (.up Rn LA)

theorem Pprec_typed : PTy (Joinable Γ₀) Γ₀ Pprec (.sel on LA) :=
  .cast Pn_typed (.up Rn_typed)
theorem Pprec_backed : Pprec.Backed Ξ₀ := ⟨Pn_backed, trivial, trivial⟩

/-- **The run with forcing, through the precise claim.**  The evidence of the projection is bare,
at the path `o.n`, which is the anchor: the suspension is forced. -/
theorem precise_force_run : Steps Γ₀ Ξ₀ (compile Pprec) (.ret In) :=
  .step (.app_c (.app_c (.app_c (.sel_c .unfold_ret)))) <|
  .step (.app_c (.app_c (.app_c .sel_bare))) <|
  .step (.app_c (.app_c .app_top)) <|
  .step (.app_c .app_dnS) <|                         -- suspended at `o.n`
  .step .app_up <|
  .step (.up_r (.app_c (.unfold_c (.sel_c .unfold_ret)))) <|
  .step (.up_r (.app_c (.unfold_c .sel_bare))) <|
  .step (.up_r (.app_c .unfold_ret)) <|
  .step (.up_r .app_p1_bare) <|
  .step (.up_force (.refl _) seal_on) <|             -- forced
  .step .app_dnS <| .refl _                          -- suspended again

/-! ## The opening of the seal at `o.n` -/

/-- The seal of the nested literal as it is written under its self `w`: `{A : ⊤..⊤}`, by
`dnS w A ⊤` and `top`. -/
abbrev sealSelf : MemSeal S2 := ⟨.top, .top, .dnS (.var .here) LA .top, .top⟩

/-- The seals at the self: one, at the member `A`. -/
abbrev Nself : Path S2 → Label → Option (MemSeal S2) :=
  atRoot (fun A => if A = LA then some sealSelf else none)

/-- The table under the self: the seal of the self, and the table of the store weakened. -/
abbrev Ξself : SealTab S2 := consTab Ξ₀ Nself

theorem seal_self : Ξself (.var .here) LA = some sealSelf := rfl

/-- **The opened coercions are the coercions of the table at `o.n`.** -/
theorem open_c : sealSelf.c.esubst (ESub.one Qn) = sealN.c := rfl
theorem open_d : sealSelf.d.esubst (ESub.one Qn) = sealN.d := rfl

/-- The entry at the self has its image at `o.n`, with the substituted bounds. -/
theorem nself_open : ∀ l A m, l.root = .here → Nself l A = some m →
    ∃ m', Ξ₀ (l.subst (ESub.one Qn).paths) A = some m' ∧
      m'.L = m.L.subst (ESub.one Qn).paths ∧ m'.U = m.U.subst (ESub.one Qn).paths := by
  intro l A m _ h
  obtain ⟨rfl, hN⟩ := atRoot_inv h
  by_cases hA : A = LA
  · subst hA
    have h' : some sealSelf = some m := hN
    cases h'
    exact ⟨sealN, seal_on, rfl, rfl⟩
  · have h' : (if A = LA then some sealSelf else none) = some m := hN
    rw [if_neg hA] at h'
    cases h'

/-- Under the self the seal is typed, by `C-DnS`. -/
theorem self_typed :
    CTy (Joinable Γ₀).lift (Γ₀.consSelf C1) sealSelf.c .top (.sel (.var .here) LA) := .dnS

/-- Under the self it is backed by the entry at the self. -/
theorem self_backed : sealSelf.c.Backed Ξself := ⟨sealSelf, seal_self, rfl⟩

/-- **Typing after the opening**, by the accepted substitution theorem. -/
theorem opened_typed :
    CTy (Joinable Γ₀) Γ₀ (sealSelf.c.esubst (ESub.one Qn)) .top (.sel on LA) :=
  seal_open_at (T := C1) Qn_typed self_typed

/-- **Backing after the opening**: the self variable goes to the nested location `o.n`, where
the table of the store has the entry. -/
theorem opened_backed : (sealSelf.c.esubst (ESub.one Qn)).Backed Ξ₀ :=
  backed_open_at Ξ₀ Qn_backed nself_open self_backed

/-- **Rank after the opening**: below the level of the allocation root `o`. -/
theorem opened_below : coBelow 0 (sealSelf.c.esubst (ESub.one Qn)) :=
  below_open_at (Q := Qn) (Nat.zero_le _) trivial trivial

/-! ## The condition on the image is needed -/

/-- Other evidence for `o.n` at `C(o.n)`: through a coercion between recursive types. -/
abbrev Qmu : PEv S1 := .unfold (.cast Pon (.mu .id))

theorem Qmu_typed : PTy (Joinable Γ₀) Γ₀ Qmu Con :=
  PTy.unfold (T := C1) (.cast Pon_typed (.mu .id trivial))
theorem Qmu_path : Qmu.path = on := rfl
theorem Qmu_backed : Qmu.Backed Ξ₀ := ⟨trivial, trivial⟩

/-- A coercion under the self that uses the self **as evidence**: `w.A <: w.A` through the precise
claim of the self. -/
abbrev cSelf : Co S2 := .dn (.cast (.var .here) .p1) LA

theorem cSelf_typed : CTy (Joinable Γ₀).lift (Γ₀.consSelf C1) cSelf
    (.sel (.var .here) LA) (.sel (.var .here) LA) :=
  .dn (.cast .var .p1)

theorem cSelf_below : coBelow 0 cSelf := ⟨trivial, trivial⟩

/-- **The image matters.**  `Qmu` is typed and backed evidence for `o.n`, and opening `cSelf`
with it loses the rank: the recursive coercion of the image is inserted. -/
theorem open_image_matters : ¬ coBelow 0 (cSelf.esubst (ESub.one Qmu)) := fun h => h.1.2

end LocSeals.Witness

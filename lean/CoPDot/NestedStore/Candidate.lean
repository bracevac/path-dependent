import NestedStore.Store
import LocSeals.Witness

/-!
# The exact literal of GDOT-12, stored with its nested seal (GDOT-14, new)

The one-root store of the allocated candidate of GDOT-12:

```text
o ↦ ν(z : {n : μ(w. C(w))}) { n = ν(w : C(w)) { A = w.A; m = λ(v : w.A). v } }
C(w) = {A : w.A..w.A} ∧ {m : ∀(v : w.A) w.A}
```

with its annotations: the witness of the nested literal is the self of the outer one at the field
`n`, and the stored cast of the method is the identity.  `Exact.lean` checks that its source
erasure is the accepted store `γ₀`, with `C1`, the method domain `w.A`, the nested literal and the
labels as they were.

**The metadata.**  The outer literal has no seal.  The nested literal, **itself**, has one, under
its own self `w` and the outer self `z`: the member `A`, defined as `w.A`, at `⊤..⊤`, by
`dnS w A ⊤` and `top`.

* `v₀_typed`: the literal at its precise type; `entry₀`: the static conditions of the entry, over
  the empty store: the seal is typed under the two selves, names the type definition of the
  nested literal, is below the level `0` of the old scope, has no evidence variable, and is backed
  by the table of its own self.
* **`typed₀ : NStoreTy σ₀ Γ₀`**: the store is admissibly typed, at the context `Γ₀` of GDOT-13.
* **`seals₀ : σ₀.seals = Ξ₀`**: the table collected from the metadata is the table of GDOT-13,
  with its one entry at the nested location `o.n`.
* `sealedR₀`: so the invariant holds, **derived** from the store typing.
* `witness₀`, `witness_eval₀`, `force_run₀`: the typed and backed evidence for `o.n` at `o.n.A`,
  its evaluation and the run that forces at `o.n`, over the collected table.
* `nested_literal_read`, `seal_origin₀`: the entry comes from the metadata of the literal stored
  at `o.n`, which defines the member.

None of this is a source typing of the program of GDOT-12: the store is given, not allocated by
a machine from a typed term, and no source rule introduces the seal.
-/

namespace NestedStore.Candidate

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval
open CoPDotStore (AStore StoreTy LitAt LamAt ADefs.get?)
open SealPaths
open SealStore
open LocSeals
open LocSeals.Witness (S1 LA lm ln C1 To Γ₀ o on Ξ₀ sealN)
open NestedStore

/-- `{ A = w.A; m = λ(v : w.A). v }`, with the identity as the stored cast of the method. -/
abbrev innerA {s : Sig} : ADefs ((s,x),x) :=
  .cons (.cons .nil (.typ LA (.sel (.var .here) LA)))
    (.lam lm (.sel (.var .here) LA) (.path (.var .here) (.var .here)) .id)

/-- The witness of the nested literal: the outer self, at the field `n`. -/
abbrev Wn {s : Sig} : PEv (s,x) := .sel (.var .here) ln

/-- `{ n = ν(w : C(w)) {…} }`. -/
abbrev outerA {s : Sig} : ADefs (s,x) := .cons .nil (.new ln C1 innerA Wn)

/-- The stored literal. -/
abbrev v₀ : AVal [] := .new To outerA

/-- **The seal of the nested literal**, under its own self: `{A : ⊤..⊤}`, the definition `w.A`,
by `dnS w A ⊤` and `top`. -/
abbrev sealW : ASeal (S1,x) :=
  ⟨LA, .sel (.var .here) LA, .top, .top, .dnS (.var .here) LA .top, .top⟩

/-- The metadata of the nested literal: its one seal. -/
abbrev Mn : Meta S1 := .node [sealW] .nil

/-- The metadata of the stored tree: nothing at the outer literal, `Mn` at the field `n`. -/
abbrev M₀ : Meta [] := .node [] (.cons .nil ln Mn)

/-- **The store.** -/
abbrev σ₀ : NStore S1 := NStore.nil.cons v₀ M₀

/-- The literal is typed at its precise type, over the empty store. -/
theorem v₀_typed : VTy (Joinable Ctx.nil) Ctx.nil v₀ (.mu To) :=
  .new (.one (.new rfl (.sel .var) rfl
    (.cons (.one .typ) (.lam (.lam (.path .var rfl)) .id) rfl)))

theorem get_n : ADefs.get? (outerA (s := [])) ln = some (.new ln C1 innerA Wn) := rfl

/-- The flattened metadata: one seal, at the fields `[n]`, instantiated at `z.n`. -/
theorem M₀_flat : M₀.flat = [([ln], instSeal sealW ((Path.var .here).sel ln))] := rfl

theorem keyCoh_single (f : List Label × ASeal t) : KeyCoh [f] := by
  intro a b ha hb _ _
  cases List.mem_singleton.mp ha
  cases List.mem_singleton.mp hb
  rfl

/-- **The static conditions of the entry**, over the empty store. -/
theorem entry₀ : EntryOk Ctx.nil SealTab.empty v₀ M₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- typing: the seal under the two selves
    exact .node (fun _ h => nomatch h)
      (.cons .nil get_n (.node (fun e he => by
        cases List.mem_singleton.mp he
        exact ⟨.dnS, .top⟩) .nil))
  · -- the context-free conditions, at the level `0` of the old scope
    refine .node (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
      (keyCoh_single (([ln] : List Label), instSeal sealW ((Path.var .here).sel ln)))
      (.cons .nil get_n (.node ?_ ?_ ?_ (keyCoh_single (([] : List Label), sealW)) .nil))
    · intro e he
      cases List.mem_singleton.mp he
      rfl
    · intro e he
      cases List.mem_singleton.mp he
      exact ⟨trivial, trivial⟩
    · intro e he
      cases List.mem_singleton.mp he
      exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  · -- backing: the seal claims its own member, in the table of its own self
    exact .node (fun _ h => nomatch h)
      (.cons .nil (.node (fun e he => by
        cases List.mem_singleton.mp he
        exact ⟨⟨_, rfl, rfl⟩, trivial⟩) .nil))
  · -- the definitions
    exact ⟨trivial, ⟨⟨trivial, trivial⟩, trivial, trivial⟩, trivial⟩

/-- **The store is admissibly typed, at the context of the allocated candidate.** -/
theorem typed₀ : NStoreTy σ₀ Γ₀ := .cons .nil v₀_typed entry₀

/-- **The collected table is the table of GDOT-13**: one entry, at the nested location `o.n`. -/
theorem seals₀ : σ₀.seals = Ξ₀ := rfl

/-- **The invariant, derived from the store typing.** -/
theorem sealedR₀ : SealedR Γ₀ σ₀.seals := typed₀.sealedR

/-- The entry at `o.n`, read from the collected table. -/
theorem seal_at_n : σ₀.seals on LA = some sealN := rfl

/-- **The entry comes from the metadata**: it is the flattened seal at the fields `[n]`. -/
theorem seal_origin₀ :
    ∃ f, f ∈ M₀.flat ∧ selPath (.var .here) f.1 = on ∧ f.2.A = LA ∧ f.2.mem = sealN :=
  (seals_here_iff typed₀ rfl).mp seal_at_n

/-- The literal stored at `o.n` is read the accepted way, and it defines the sealed member. -/
theorem nested_literal_read :
    ∃ (T : Ty (S1,x)) (ds : ADefs (S1,x)) (W : PEv S1) (V : Ty S1), LitAt σ₀.plain on T ds W ∧
      ADefs.get? (ds.esubst (ESub.one W)) LA = some (.typ LA V) ∧
      CTy (Joinable Γ₀) Γ₀ sealN.c sealN.L V ∧ CTy (Joinable Γ₀) Γ₀ sealN.d V sealN.U :=
  typed₀.seal_at_literal seal_at_n

/-- **A method is not a place for metadata of this tree.**  The field `m` of the nested literal is
a function; a literal in its body would belong to a later allocation.  Metadata can be attached
only at a field that the definitions give a literal. -/
theorem no_meta_at_method {n : Nat} {ks : Metas (S1,x)} {M : Meta (S1,x)} :
    ¬ MetasOk n (innerA (s := [])) (.cons ks lm M) := by
  intro h
  cases h with
  | cons _ hg _ =>
      have h' : some (ADef.lam lm (.sel (.var (BVar.here (s := S1) (k := .var))) LA)
          (.path (.var .here) (.var .here)) .id) = some (.new lm _ _ _) := hg
      cases h'

/-- No entry at the root `o`: the seal belongs to the nested literal. -/
theorem no_seal_at_o (A : Label) : σ₀.seals o A = none := Witness.no_seal_at_root A

/-! ## The witness and the forcing, over the collected table -/

/-- **Typed and backed evidence for `o.n` at `o.n.A`**, over the store. -/
theorem witness₀ : PTy (Joinable Γ₀) Γ₀ Witness.Pn (.sel on LA) ∧ Witness.Pn.path = on ∧
    Witness.Pn.Backed σ₀.seals :=
  ⟨Witness.Pn_typed, rfl, Witness.Pn_backed⟩

/-- Its evaluation, by the general theorem over the typed store. -/
theorem witness_eval₀ :
    ∃ w, Steps Γ₀ σ₀.seals (compile Witness.Pn) (.ret w) ∧ VwTy Γ₀ σ₀.seals w (.sel on LA) ∧
      w.path = on :=
  typed₀.eval Witness.Pn_typed Witness.Pn_backed

/-- **The run with forcing at `o.n`**, over the collected table. -/
theorem force_run₀ : Steps Γ₀ σ₀.seals (compile Witness.Pproj) (.ret Witness.In) :=
  Witness.force_run

/-- Consistency over the store. -/
theorem consistent₀ {c : Co S1} (hb : c.Backed σ₀.seals) : ¬ CTy (Joinable Γ₀) Γ₀ c .top .bot :=
  typed₀.consistent hb

/-! ## A seal at `⊤..⊥` on the same literal is not admitted -/

/-- The attempt: the nested member sealed at `⊤..⊥`, with the upper coercion through its own
claim. -/
abbrev sealBadW : ASeal (S1,x) :=
  ⟨LA, .sel (.var .here) LA, .top, .bot, .dnS (.var .here) LA .top,
    .up (.sld (.var .here) LA .top .bot) LA⟩

abbrev Mbad : Meta [] := .node [] (.cons .nil ln (.node [sealBadW] .nil))

/-- **No store typing**, at any context, by consistency. -/
theorem bad_not_typed (Γ : Ctx S1) : ¬ NStoreTy (NStore.nil.cons v₀ Mbad) Γ := by
  intro h
  exact h.no_bad_meta (f := (([ln] : List Label), instSeal sealBadW ((Path.var .here).sel ln)))
    List.mem_cons_self ⟨rfl, rfl⟩

/-- And the rank rejects it before that: the projection is at a path rooted at its own self,
which is not below the level of the old scope. -/
theorem bad_not_ok (ds : ADefs (S1,x)) : ¬ MetaOk 0 ds (.node [sealBadW] .nil) := by
  intro h
  cases h with
  | node _ hrk _ _ _ =>
      have h' := (hrk sealBadW List.mem_cons_self).2
      exact Nat.not_lt_zero _ h'.1

end NestedStore.Candidate

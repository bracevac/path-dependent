import SealPaths.Alloc

/-!
# Finite tables, their bound, and what the rank does not give (GDOT-13, new)

`Potential.pays` asks one number, `φ` at the level of a root, to pay for **every** seal at every
location and label under that root.  Three things are kept apart here.

* **A finite bound.**  `listTab es`: the table of a finite list of entries.  `listTab_bound`: for
  every potential, one number bounds the weight of every entry of the list.  The bound is over
  the whole list: all locations and all labels, not one chosen seal.
* **Allocation from a finite list.**  `SealedR.consList`: `SealedR.cons` at `listTab es`, with no
  premise about a bound.  The premises that remain are typing, backing and the rank of the
  entries.
* **The rank alone does not give the bound.**  `unbounded_ranked`, `unbounded_no_potential`: a
  table over one root, with one seal for each of infinitely many labels, that is ranked and has
  no potential.  It is not typed: a context has finitely many type members.  Whether the typing
  invariant with the rank implies a bound is not proved here; `SealedR.cons` takes the bound as
  a premise and `SealedR.consList` gets it from the list.
-/

namespace LocSeals

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv)
open CoPDotAnn (PEv Co PTy CTy ESub)
open CoPDotEval
open SealPaths

/-- An entry of a finite table: an anchor, a label, a seal. -/
structure Entry (s : Sig) where
  l : Path s
  A : Label
  m : MemSeal s

/-- The table of a list of entries: the first entry at the key. -/
def listTab : List (Entry s) → Path s → Label → Option (MemSeal s)
  | [], _, _ => none
  | e :: es, l, A => if e.l = l ∧ e.A = A then some e.m else listTab es l A

/-- An entry of the table of a list is an entry of the list. -/
theorem listTab_mem : ∀ {es : List (Entry s)} {l : Path s} {A : Label} {m : MemSeal s},
    listTab es l A = some m → ∃ e, e ∈ es ∧ e.l = l ∧ e.A = A ∧ e.m = m
  | [], _, _, _, h => nomatch h
  | e :: es, l, A, m, h => by
      by_cases hk : e.l = l ∧ e.A = A
      · have h' : (if e.l = l ∧ e.A = A then some e.m else listTab es l A) = some m := h
        rw [if_pos hk] at h'
        exact ⟨e, List.mem_cons_self, hk.1, hk.2, Option.some.inj h'⟩
      · have h' : (if e.l = l ∧ e.A = A then some e.m else listTab es l A) = some m := h
        rw [if_neg hk] at h'
        obtain ⟨e', he', h₁, h₂, h₃⟩ := listTab_mem h'
        exact ⟨e', List.mem_cons_of_mem _ he', h₁, h₂, h₃⟩

/-- The weight of a seal under a potential: what `Potential.pays` asks the potential to pay. -/
def sealCost (φ : Nat → Nat) (m : MemSeal s) : Nat :=
  coSize m.c + coSize m.d + coCh φ m.c + coCh φ m.d + 2

/-- **A finite list has a bound**: one number above the weight of every one of its entries. -/
theorem list_bound (φ : Nat → Nat) : ∀ es : List (Entry s),
    ∃ K, ∀ e, e ∈ es → sealCost φ e.m ≤ K
  | [] => ⟨0, fun _ h => nomatch h⟩
  | e :: es => by
      obtain ⟨K, hK⟩ := list_bound φ es
      refine ⟨sealCost φ e.m + K, ?_⟩
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | h
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (hK e' h) (Nat.le_add_left _ _)

/-- **The table of a finite list has a bound**, over all its anchors and labels. -/
theorem listTab_bound (es : List (Entry s)) (φ : Nat → Nat) :
    ∃ K, ∀ l A m, listTab es l A = some m →
      coSize m.c + coSize m.d + coCh φ m.c + coCh φ m.d + 2 ≤ K := by
  obtain ⟨K, hK⟩ := list_bound φ es
  refine ⟨K, ?_⟩
  intro l A m h
  obtain ⟨e, he, _, _, em⟩ := listTab_mem h
  subst em
  exact hK e he

/-- **Allocation of a root with finitely many seals at its literal locations.**  `SealedR.cons`
with the bound supplied by the list. -/
theorem _root_.SealPaths.SealedR.consList {Γ : Ctx s} {Ξ : SealTab s} (hS : SealedR Γ Ξ) {S : Ty s}
    (hSloc : LocTy S) (es : List (Entry (s,x)))
    (hty : ∀ l A m, l.root = .here → listTab es l A = some m →
        ∃ (R : Ty ((s,x),x)) (V : Ty (s,x)), Loc (Γ.cons S) l (.mu R) ∧
        Comp (.typ A V V) (R.substPath l) ∧
        CTy (Joinable (Γ.cons S)) (Γ.cons S) m.c m.L V ∧
        CTy (Joinable (Γ.cons S)) (Γ.cons S) m.d V m.U)
    (hbk : ∀ l A m, l.root = .here → listTab es l A = some m →
        m.c.Backed (consTab Ξ (listTab es)) ∧ m.d.Backed (consTab Ξ (listTab es)))
    (hrk : ∀ l A m, l.root = .here → listTab es l A = some m →
        coBelow s.length m.c ∧ coBelow s.length m.d) :
    SealedR (Γ.cons S) (consTab Ξ (listTab es)) :=
  hS.cons hSloc hty hbk hrk (fun φ => by
    obtain ⟨K, hK⟩ := listTab_bound es φ
    exact ⟨K, fun l A m _ h => hK l A m h⟩)

/-! ## The rank does not give the bound -/

/-- `id ; id ; … ; id`, with `n` compositions. -/
def idN : Nat → Co s
  | 0 => .id
  | n + 1 => .seq (idN n) .id

theorem idN_below (k : Nat) : ∀ n : Nat, coBelow k (idN (s := s) n)
  | 0 => trivial
  | n + 1 => ⟨idN_below k n, trivial⟩

theorem idN_size : ∀ n : Nat, n < coSize (idN (s := s) n)
  | 0 => Nat.zero_lt_one
  | n + 1 => by
      have ih := idN_size (s := s) n
      show n + 1 < coSize (idN n) + coSize (Co.id (s := s)) + 1
      omega

/-- One seal for each type label `typ n` of one root variable, with a lower coercion of size
above `n`. -/
def unbounded : SealTab (([] : Sig),x)
  | .var .here, .typ n => some ⟨.top, .top, idN n, .top⟩
  | _, _ => none

theorem unbounded_inv {l : Path (([] : Sig),x)} {A : Label} {m : MemSeal (([] : Sig),x)}
    (h : unbounded l A = some m) : ∃ n, m = ⟨.top, .top, idN n, .top⟩ := by
  cases l with
  | var y =>
      cases y with
      | here =>
          cases A with
          | typ n => exact ⟨n, (Option.some.inj h).symm⟩
          | trm n => cases h
      | there y => exact nomatch y
  | sel p a => cases h

/-- **The table is ranked**: no seal fetches or projects anywhere. -/
theorem unbounded_ranked : Ranked unbounded := by
  intro l A m h
  obtain ⟨n, rfl⟩ := unbounded_inv h
  exact ⟨idN_below _ n, trivial⟩

/-- **And it has no potential**: the weights of the seals of the one root are unbounded. -/
theorem unbounded_no_potential : ¬ ∃ φ : Nat → Nat, Potential unbounded φ := by
  rintro ⟨φ, hφ⟩
  have h := hφ.pays (.var .here) (.typ (φ 0)) ⟨.top, .top, idN (φ 0), .top⟩ rfl
  have hs := idN_size (s := (([] : Sig),x)) (φ 0)
  have h0 : lvl (Path.var (BVar.here (s := ([] : Sig)) (k := .var))).root = 0 := rfl
  rw [h0] at h
  show False
  have : coSize (idN (s := (([] : Sig),x)) (φ 0)) ≤ φ 0 := by
    have h' : coSize (idN (s := (([] : Sig),x)) (φ 0)) + coSize (Co.top (s := (([] : Sig),x)))
        + coCh φ (idN (s := (([] : Sig),x)) (φ 0)) + coCh φ (Co.top (s := (([] : Sig),x))) + 2
          ≤ φ 0 := h
    omega
  omega

end LocSeals

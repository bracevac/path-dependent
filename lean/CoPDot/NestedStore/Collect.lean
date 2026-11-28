import NestedStore.Meta

/-!
# The collected table of a literal tree, and backing (GDOT-14, new)

**Collection.**  `entries L`: the table entries of a flattened list, in the scope of the root
variable: the anchor of an entry is the path `x.b₁.….b_k` of its literal, and its seal is the
flattened seal opened at the root (`ASeal.mem`, accepted).  `flatTab L`: the table of those
entries, a GDOT-13 `listTab`.  The collection is a traversal of the finite tree of the metadata.
It does not read the store, does not follow path fields and does not enter method bodies.

**Agreement, both ways.**

* `flatTab_mem`: every entry of the table comes from a flattened seal: its anchor is the path of
  that seal's literal, its label is the seal's, and its data are the opened seal.
* `flatTab_of`: under coherence on full keys (`KeyCoh`), every flattened seal is found at its
  anchor and label, with its opened data.  First-match lookup cannot hide a conflicting entry,
  because there is none.
* `flatTab_root`: for metadata at the root only, the table is the accepted one,
  `atRoot (sealTab ss)`.  `flatTab_empty`: no metadata, no entry.

**Backing.**  `MetaBacked Ξ M`, a condition on the tree: the two coercions of each seal of a
literal are backed by the table of the enclosing scope extended, at the self of the literal, by
the collected table of the subtree of that literal; and so for its nested literals, in that
extended table.  A seal may claim its own member, and members of the literals below it, by
suspended injections.

* `MetaBacked.flat_backed`: **the flattened seals are backed by the table of the root.**  One
  instantiation of a self at its path is the anchor-preserving substitution of GDOT-13
  (`backed_open_at`); its contract, that every entry at the self has its image in the table of
  the enclosing literal, is proved from the agreement of the two collections (`flatTab_mem` for
  the nested literal, `flatTab_of` for the enclosing one).  The image of the self is a bare
  path, which is backed (`ofPath_backed`).
-/

namespace NestedStore

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval
open SealPaths
open SealStore
open LocSeals

/-! ## Paths of the tree -/

theorem selPath_depth (p : Path s) : ∀ fs : List Label, (selPath p fs).depth = p.depth + fs.length
  | [] => rfl
  | b :: fs => by
      show (selPath (p.sel b) fs).depth = p.depth + (fs.length + 1)
      rw [selPath_depth (p.sel b) fs]
      show p.depth + 1 + fs.length = _
      omega

theorem selPath_inj_aux : ∀ (fs gs : List Label) (p q : Path s), fs.length = gs.length →
    selPath p fs = selPath q gs → p = q ∧ fs = gs
  | [], [], _, _, _, h => ⟨h, rfl⟩
  | [], _ :: _, _, _, hl, _ => nomatch hl
  | _ :: _, [], _, _, hl, _ => nomatch hl
  | b :: fs, c :: gs, p, q, hl, h => by
      obtain ⟨hpq, hfg⟩ := selPath_inj_aux fs gs (p.sel b) (q.sel c) (Nat.succ.inj hl) h
      injection hpq with h₁ h₂
      exact ⟨h₁, by rw [h₂, hfg]⟩

/-- Different lists of fields from one path lead to different paths. -/
theorem selPath_inj {p : Path s} {fs gs : List Label} (h : selPath p fs = selPath p gs) :
    fs = gs := by
  have hd := congrArg Path.depth h
  rw [selPath_depth, selPath_depth] at hd
  exact (selPath_inj_aux fs gs p p (by omega) h).2

theorem selPath_subst (σ : PathSubst s₁ s₂) (p : Path s₁) :
    ∀ fs : List Label, (selPath p fs).subst σ = selPath (p.subst σ) fs
  | [] => rfl
  | b :: fs => selPath_subst σ (p.sel b) fs

/-! ## The entries and the table -/

/-- The table entry of a flattened seal: at the path of its literal from the root variable, the
seal opened at the root. -/
def entryOf (f : List Label × ASeal (s,x)) : Entry (s,x) :=
  ⟨selPath (.var .here) f.1, f.2.A, f.2.mem⟩

/-- The entries of a flattened list. -/
def entries (L : List (List Label × ASeal (s,x))) : List (Entry (s,x)) := L.map entryOf

/-- **The collected table** of a flattened list. -/
def flatTab (L : List (List Label × ASeal (s,x))) : Path (s,x) → Label → Option (MemSeal (s,x)) :=
  listTab (entries L)

/-- **Every entry of the table comes from a flattened seal.** -/
theorem flatTab_mem {L : List (List Label × ASeal (s,x))} {l : Path (s,x)} {A : Label}
    {m : MemSeal (s,x)} (h : flatTab L l A = some m) :
    ∃ f, f ∈ L ∧ selPath (.var .here) f.1 = l ∧ f.2.A = A ∧ f.2.mem = m := by
  obtain ⟨e, he, h₁, h₂, h₃⟩ := listTab_mem h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
  exact ⟨f, hf, h₁, h₂, h₃⟩

/-- Some entry is found at the key of every entry of a list. -/
theorem listTab_some_of_mem : ∀ {es : List (Entry t)} {e : Entry t}, e ∈ es →
    ∃ m, listTab es e.l e.A = some m
  | e' :: es, e, h => by
      by_cases hk : e'.l = e.l ∧ e'.A = e.A
      · refine ⟨e'.m, ?_⟩
        show (if e'.l = e.l ∧ e'.A = e.A then some e'.m else listTab es e.l e.A) = _
        rw [if_pos hk]
      · rcases List.mem_cons.mp h with rfl | h'
        · exact absurd ⟨rfl, rfl⟩ hk
        · obtain ⟨m, hm⟩ := listTab_some_of_mem h'
          refine ⟨m, ?_⟩
          show (if e'.l = e.l ∧ e'.A = e.A then some e'.m else listTab es e.l e.A) = _
          rw [if_neg hk]
          exact hm

/-- **Every flattened seal is found at its anchor and label, with its opened data**, when the
list is coherent on full keys. -/
theorem flatTab_of {L : List (List Label × ASeal (s,x))} (hc : KeyCoh L)
    {f : List Label × ASeal (s,x)} (hf : f ∈ L) :
    flatTab L (selPath (.var .here) f.1) f.2.A = some f.2.mem := by
  obtain ⟨m, hm⟩ := listTab_some_of_mem (List.mem_map_of_mem (f := entryOf) hf)
  have hm' : flatTab L (selPath (.var .here) f.1) f.2.A = some m := hm
  obtain ⟨g, hg, h₁, h₂, h₃⟩ := flatTab_mem hm'
  have e := hc g f hg hf (selPath_inj h₁) h₂
  rw [hm', ← h₃, e]

/-- No metadata, no entry. -/
theorem flatTab_nil : flatTab ([] : List (List Label × ASeal (s,x))) = fun _ _ => none := rfl

/-- **The root-only special case**: the table of seals at the root is the accepted one. -/
theorem flatTab_root : ∀ ss : List (ASeal (s,x)),
    flatTab (ss.map (fun e => (([] : List Label), e))) = atRoot (sealTab ss)
  | [] => by
      funext l A
      cases l with
      | var y => cases y <;> rfl
      | sel p a => rfl
  | e :: ss => by
      funext l A
      have ih := congrFun (congrFun (flatTab_root ss) l) A
      show (if Path.var .here = l ∧ e.A = A then some e.mem
          else flatTab (ss.map (fun e => (([] : List Label), e))) l A) = atRoot (sealTab (e :: ss)) l A
      rw [ih]
      cases l with
      | var y =>
          cases y with
          | here =>
              show (if Path.var .here = Path.var .here ∧ e.A = A then some e.mem
                  else (sealAt ss A).map ASeal.mem)
                = (if e.A = A then some e else sealAt ss A).map ASeal.mem
              by_cases hA : e.A = A
              · rw [if_pos ⟨rfl, hA⟩, if_pos hA]
                rfl
              · rw [if_neg (fun h => hA h.2), if_neg hA]
          | there y =>
              show (if Path.var .here = Path.var (.there y) ∧ e.A = A then some e.mem else none)
                = none
              rw [if_neg (fun h => nomatch h.1)]
      | sel p a =>
          show (if Path.var .here = Path.sel p a ∧ e.A = A then some e.mem else none) = none
          rw [if_neg (fun h => nomatch h.1)]

/-! ## Backing of the tree -/

mutual
/-- **Backing of metadata**, over the table `Ξ` of the enclosing scope. -/
inductive MetaBacked : {s : Sig} → SealTab s → Meta s → Prop where
  | node {s : Sig} {Ξ : SealTab s} {ss : List (ASeal (s,x))} {kids : Metas (s,x)} :
      (∀ e, e ∈ ss →
        e.c.Backed (consTab Ξ (flatTab (Meta.flat (.node ss kids)))) ∧
        e.d.Backed (consTab Ξ (flatTab (Meta.flat (.node ss kids))))) →
      MetasBacked (consTab Ξ (flatTab (Meta.flat (.node ss kids)))) kids →
      MetaBacked Ξ (.node ss kids)
inductive MetasBacked : {t : Sig} → SealTab t → Metas t → Prop where
  | nil {t : Sig} {Ξ : SealTab t} : MetasBacked Ξ .nil
  | cons {t : Sig} {Ξ : SealTab t} {ks : Metas t} {b : Label} {M : Meta t} :
      MetasBacked Ξ ks → MetaBacked Ξ M → MetasBacked Ξ (.cons ks b M)
end

/-- The two coercions of a seal are backed. -/
def SealBacked (Ξ : SealTab t) (e : ASeal t) : Prop := e.c.Backed Ξ ∧ e.d.Backed Ξ

mutual
/-- **The flattened seals are backed by the table of the root.** -/
theorem MetaBacked.flat_backed {n : Nat} : ∀ {s : Sig} (M : Meta s) {Ξ : SealTab s}
    {ds : ADefs (s,x)}, MetaBacked Ξ M → MetaOk n ds M → n ≤ s.length →
      ∀ f, f ∈ M.flat → SealBacked (consTab Ξ (flatTab M.flat)) f.2
  | _, .node ss kids, Ξ, _, hb, h, hn, f, hf => by
      cases hb with
      | node hss hkb =>
          cases h with
          | node _ _ _ hcoh hks =>
              rcases List.mem_append.mp hf with hf' | hf'
              · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf'
                exact hss e he
              · refine MetasBacked.flat_backed kids (.var .here) hkb hks (Nat.lt_succ_of_le hn)
                  ?_ f hf'
                -- every flattened seal of the nested literals has its entry in the table of the
                -- root, at its anchor: agreement, by coherence
                intro g hg
                have hgL : g ∈ Meta.flat (.node ss kids) := List.mem_append.mpr (.inr hg)
                refine ⟨g.2.mem, ?_, rfl, rfl⟩
                rw [consTab_new Ξ _ (selPath_root (.var .here) g.1) g.2.A]
                exact flatTab_of hcoh hgL
/-- The same for the nested literals of a literal whose self is at `p`: each of their flattened
seals is backed by a table `Ξ` that has, at the anchor of every one of them, an entry with its
bounds. -/
theorem MetasBacked.flat_backed {n : Nat} : ∀ {t : Sig} (ks : Metas t) (p : Path t)
    {Ξ : SealTab t} {ds : ADefs t}, MetasBacked Ξ ks → MetasOk n ds ks → n < t.length →
      (∀ g, g ∈ Metas.flatWith p ks →
        ∃ m', Ξ (selPath p g.1) g.2.A = some m' ∧ m'.L = g.2.L ∧ m'.U = g.2.U) →
      ∀ f, f ∈ Metas.flatWith p ks → SealBacked Ξ f.2
  | _, .nil, _, _, _, _, _, _, _, _, hf => nomatch hf
  | _, .cons ks b M, p, Ξ, _, hb, h, hn, hloc, f, hf => by
      cases hb with
      | cons hkb hMb =>
          cases h with
          | cons hks _ hM =>
              rcases List.mem_append.mp hf with hf' | hf'
              · exact MetasBacked.flat_backed ks p hkb hks hn
                  (fun g hg => hloc g (List.mem_append.mpr (.inl hg))) f hf'
              · obtain ⟨f', hf'', rfl⟩ := List.mem_map.mp hf'
                obtain ⟨hc, hd⟩ := MetaBacked.flat_backed M hMb hM (Nat.le_of_lt hn) f' hf''
                -- the anchor-preserving contract of the instantiation `[self := p.b]`
                have hN : ∀ l A m, l.root = .here → flatTab M.flat l A = some m →
                    ∃ m', Ξ (l.subst (ESub.one (ofPath (p.sel b))).paths) A = some m' ∧
                      m'.L = m.L.subst (ESub.one (ofPath (p.sel b))).paths ∧
                      m'.U = m.U.subst (ESub.one (ofPath (p.sel b))).paths := by
                  intro l A m _ hm
                  obtain ⟨g, hg, rfl, rfl, rfl⟩ := flatTab_mem hm
                  have hgk : (b :: g.1, instSeal g.2 (p.sel b))
                      ∈ Metas.flatWith p (.cons ks b M) :=
                    List.mem_append.mpr (.inr (List.mem_map_of_mem
                      (f := fun f => (b :: f.1, instSeal f.2 (p.sel b))) hg))
                  obtain ⟨m', hm', eL, eU⟩ := hloc _ hgk
                  refine ⟨m', ?_, eL, eU⟩
                  rw [one_ofPath_paths, selPath_subst]
                  exact hm'
                exact ⟨backed_open_at Ξ (ofPath_backed Ξ _) hN hc,
                  backed_open_at Ξ (ofPath_backed Ξ _) hN hd⟩
end

end NestedStore

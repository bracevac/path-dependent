import SealStore.Tables
import LocSeals.Opening

/-!
# Seal metadata of a literal tree, and its flattening (GDOT-14; rearranged for GDOT-15)

*Changed for GDOT-15.*  The representation `Meta`, `Metas`, `Meta.empty`, `Meta.root` is now
declared in `CoPDotAnn/Terms.lean`, below the term syntax, and the typing `MetaTy`, `MetasTy` in
`CoPDotAnn/Typing.lean`, below the typing of terms; both keep their names and their rules.  This
file imports `SealStore/Tables.lean` in place of the whole static module.  `MetaOk.keyCoh` is
moved here from the store module.  Everything else is unchanged.

**The metadata.**  `Meta s` decorates a literal whose outer scope is `s`: a finite list of member
seals of the literal itself, in the scope of its self, and, for directly nested literals, by
field label, their own metadata.  A seal of a nested literal is written under its own self and
under the selves of all the literals that enclose it.  The annotated syntax is not changed: the
decoration is beside the literal, and `MetaOk`, `MetaTy` say that it fits the literal tree
(every child of the decoration is at a field that the definitions give a nested literal).

**Flattening.**  `M.flat` is the list of the seals of the whole tree, each with the list of
fields that leads from the root of the tree to its literal, all in the scope of the **root
self**: a seal of a nested literal is instantiated at the path of that literal, `self.b₁.….b_k`,
once for each self between it and the root.  The instantiation is **path instantiation**
(`Co.inst`, accepted): the self is replaced by a bare path, and no stored witness is inserted.

**The static conditions**, with one parameter `n`, the length of the old scope, which is the
level of the root self and is the same at every depth of the tree.

* `MetaOk n ds M`: each seal names a type member that its own literal defines, with that
  definition; its two coercions are below `n` (`coBelow n`); only the variable of level `n`, the
  root self, occurs in them as evidence (`OnlyRoot n`); and the flattened list of every node is
  coherent on full keys (`KeyCoh`): two entries with the same fields and the same label are
  equal.  At depth one these are the accepted conditions on the seals of a root literal.
  A fetch or a projection at an enclosing self is below the level of the nested self and is
  **not** below `n`: the condition rejects it.
* `MetaTy J Γ T ds M`: the two coercions of each seal are typed under the self of their literal
  and the selves of the enclosing literals, against the definition the seal records.

**Consequences for the flattened list**, by induction on the tree:

* `MetaOk.flat_below`, `MetaOk.flat_onlyRoot`: the rank and the restriction on evidence are kept
  by the instantiations.  The self of a nested literal is not evidence, so nothing is asked of
  the path it is instantiated at;
* `MetaTy.flat_typed`: every flattened seal is typed under the root self, by the accepted
  instantiation lemma `CTy.inst`, which has no premise on the path;
* `selfOnly_of_onlyRoot`: at the root, `OnlyRoot` is the accepted `SelfOnly`.
-/

namespace NestedStore

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval
open CoPDotStore (ADefs.get?)
open SealPaths
open SealStore
open LocSeals

/-- Path instantiation of a seal: its self is replaced by the path `p`. -/
def instSeal (e : ASeal (s,x)) (p : Path s) : ASeal s := e.esubst (ESub.one (ofPath p))

/-- The path `p.b₁.….b_k`. -/
def selPath (p : Path s) : List Label → Path s
  | [] => p
  | b :: fs => selPath (p.sel b) fs

theorem selPath_root (p : Path s) : ∀ fs : List Label, (selPath p fs).root = p.root
  | [] => rfl
  | b :: fs => selPath_root (p.sel b) fs

mutual
/-- **Flattening.**  The seals of the tree, each with the fields that lead to its literal, in the
scope of the root self. -/
def Meta.flat : Meta s → List (List Label × ASeal (s,x))
  | .node ss kids => ss.map (fun e => ([], e)) ++ Metas.flatWith (.var .here) kids
/-- The flattened seals of the nested literals of a literal whose self is at the path `p`. -/
def Metas.flatWith (p : Path t) : Metas t → List (List Label × ASeal t)
  | .nil => []
  | .cons ks b M =>
      Metas.flatWith p ks
        ++ (Meta.flat M).map (fun f => (b :: f.1, instSeal f.2 (p.sel b)))
end

theorem flat_root (ss : List (ASeal (s,x))) :
    (Meta.root ss).flat = ss.map (fun e => ([], e)) := by
  show ss.map (fun e => ([], e)) ++ [] = _
  rw [List.append_nil]

theorem flat_empty : (Meta.empty (s := s)).flat = [] := rfl

/-! ## The static conditions -/

/-- Only the variable of level `n` occurs as evidence. -/
def OnlyRoot (n : Nat) (c : Co s) : Prop := ∀ y : BVar s .var, lvl y ≠ n → c.Avoids y

/-- **Coherence on full keys**: two entries with the same fields and the same label are equal.
An entry may be repeated; conflicting entries at one key are excluded. -/
def KeyCoh (L : List (List Label × ASeal t)) : Prop :=
  ∀ f g, f ∈ L → g ∈ L → f.1 = g.1 → f.2.A = g.2.A → f.2 = g.2

mutual
/-- **The context-free conditions on the metadata of a literal** with definitions `ds`.  `n` is
the length of the old scope. -/
inductive MetaOk (n : Nat) : {s : Sig} → ADefs (s,x) → Meta s → Prop where
  | node {s : Sig} {ds : ADefs (s,x)} {ss : List (ASeal (s,x))} {kids : Metas (s,x)} :
      (∀ e, e ∈ ss → ADefs.get? ds e.A = some (.typ e.A e.V)) →
      (∀ e, e ∈ ss → coBelow n e.c ∧ coBelow n e.d) →
      (∀ e, e ∈ ss → OnlyRoot n e.c ∧ OnlyRoot n e.d) →
      KeyCoh (Meta.flat (.node ss kids)) →
      MetasOk n ds kids →
      MetaOk n ds (.node ss kids)
/-- The same for the nested literals: each is at a field that `ds` gives a literal. -/
inductive MetasOk (n : Nat) : {t : Sig} → ADefs t → Metas t → Prop where
  | nil {t : Sig} {ds : ADefs t} : MetasOk n ds .nil
  | cons {t : Sig} {ds : ADefs t} {ks : Metas t} {b : Label} {M : Meta t} {T' : Ty (t,x)}
      {ds' : ADefs (t,x)} {P : PEv t} :
      MetasOk n ds ks → ADefs.get? ds b = some (.new b T' ds' P) → MetaOk n ds' M →
      MetasOk n ds (.cons ks b M)
end

/-- The flattened list of admissible metadata is coherent on full keys. -/
theorem MetaOk.keyCoh {n : Nat} {ds : ADefs (s,x)} {M : Meta s} (h : MetaOk n ds M) :
    KeyCoh M.flat := by
  cases h with
  | node _ _ _ hc _ => exact hc

/-! ## Instantiation keeps the rank and the restriction on evidence -/

theorem evBelow_ofPath (n : Nat) : ∀ p : Path s, evBelow n (ofPath p)
  | .var _ => trivial
  | .sel p _ => evBelow_ofPath n p

theorem instSeal_L (e : ASeal (t,x)) (q : Path t) : (instSeal e q).L = e.L.substPath q := by
  show e.L.subst (ESub.one (ofPath q)).paths = _
  rw [one_ofPath_paths]
  rfl

theorem instSeal_U (e : ASeal (t,x)) (q : Path t) : (instSeal e q).U = e.U.substPath q := by
  show e.U.subst (ESub.one (ofPath q)).paths = _
  rw [one_ofPath_paths]
  rfl

theorem instSeal_V (e : ASeal (t,x)) (q : Path t) : (instSeal e q).V = e.V.substPath q := by
  show e.V.subst (ESub.one (ofPath q)).paths = _
  rw [one_ofPath_paths]
  rfl

/-- The rank is kept when the bound is not above the level of the instantiated self. -/
theorem inst_below {n : Nat} (hn : n ≤ t.length) {c : Co (t,x)} (h : coBelow n c) (q : Path t) :
    coBelow n (c.inst q) :=
  below_open_at hn (evBelow_ofPath n q) h

/-- The restriction on evidence is kept when the instantiated self is above the level `n`: it is
not evidence, so nothing of the path is inserted. -/
theorem inst_onlyRoot {n : Nat} (hn : n < t.length) {c : Co (t,x)} (h : OnlyRoot n c)
    (q : Path t) : OnlyRoot n (c.inst q) := by
  intro z' hz'
  refine coAvoids_esubst_occ c (ESub.one (ofPath q)) z' ?_
  intro y
  cases y with
  | here => exact .inl (h .here (Nat.ne_of_gt hn))
  | there u =>
      by_cases hu : u = z'
      · subst hu
        exact .inl (h (.there u) hz')
      · exact .inr hu

/-- The self of a nested literal is not evidence in its seals. -/
theorem noSelf_of_onlyRoot {n : Nat} (hn : n < t.length) {c : Co (t,x)} (h : OnlyRoot n c) :
    NoSelf c :=
  h .here (Nat.ne_of_gt hn)

/-- At the root, the restriction is the accepted one: the self is the only variable that occurs
as evidence. -/
theorem selfOnly_of_onlyRoot {c : Co (s,x)} (h : OnlyRoot s.length c) : SelfOnly c :=
  fun u => h (.there u) (Nat.ne_of_lt (lvl_lt u))

theorem onlyRoot_of_selfOnly {c : Co (s,x)} (h : SelfOnly c) : OnlyRoot s.length c := by
  intro y hy
  cases y with
  | here => exact absurd rfl hy
  | there u => exact h u

/-- The four facts about the two coercions of a flattened seal. -/
def FlatOk (n : Nat) (e : ASeal t) : Prop :=
  (coBelow n e.c ∧ coBelow n e.d) ∧ (OnlyRoot n e.c ∧ OnlyRoot n e.d)

mutual
/-- **The rank and the restriction on evidence survive the flattening**, at every depth. -/
theorem MetaOk.flat_ok {n : Nat} : ∀ {s : Sig} (M : Meta s) {ds : ADefs (s,x)},
    MetaOk n ds M → n ≤ s.length → ∀ f, f ∈ M.flat → FlatOk n f.2
  | _, .node ss kids, _, h, hn, f, hf => by
      cases h with
      | node _ hrk hev _ hks =>
          rcases List.mem_append.mp hf with hf | hf
          · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
            exact ⟨hrk e he, hev e he⟩
          · exact MetasOk.flat_ok kids (.var .here) hks (Nat.lt_succ_of_le hn) f hf
theorem MetasOk.flat_ok {n : Nat} : ∀ {t : Sig} (ks : Metas t) (p : Path t) {ds : ADefs t},
    MetasOk n ds ks → n < t.length → ∀ f, f ∈ Metas.flatWith p ks → FlatOk n f.2
  | _, .nil, _, _, _, _, _, hf => nomatch hf
  | _, .cons ks b M, p, _, h, hn, f, hf => by
      cases h with
      | cons hks _ hM =>
          rcases List.mem_append.mp hf with hf | hf
          · exact MetasOk.flat_ok ks p hks hn f hf
          · obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
            obtain ⟨⟨hc, hd⟩, hec, hed⟩ := MetaOk.flat_ok M hM (Nat.le_of_lt hn) f' hf'
            exact ⟨⟨inst_below (Nat.le_of_lt hn) hc _, inst_below (Nat.le_of_lt hn) hd _⟩,
              inst_onlyRoot hn hec _, inst_onlyRoot hn hed _⟩
end

/-- The two typings of a seal against the definition it records. -/
def SealTyped (J : PRel t) (Γ : Ctx t) (e : ASeal t) : Prop :=
  CTy J Γ e.c e.L e.V ∧ CTy J Γ e.d e.V e.U

mutual
/-- **Every flattened seal is typed under the root self.**  The self of a nested literal is
instantiated at its path by the accepted instantiation lemma, which asks nothing of the path. -/
theorem MetaTy.flat_typed {n : Nat} : ∀ {s : Sig} (M : Meta s) {J : PRel s} {Γ : Ctx s}
    {T : Ty (s,x)} {ds : ADefs (s,x)}, MetaTy J Γ T ds M → MetaOk n ds M → n ≤ s.length →
      ∀ f, f ∈ M.flat → SealTyped J.lift (Γ.consSelf T) f.2
  | _, .node ss kids, _, _, _, _, ht, h, hn, f, hf => by
      cases ht with
      | node hss hkt =>
          cases h with
          | node _ _ _ _ hks =>
              rcases List.mem_append.mp hf with hf | hf
              · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
                exact hss e he
              · exact MetasTy.flat_typed kids (.var .here) hkt hks (Nat.lt_succ_of_le hn)
                  (fun q => .refl q) f hf
theorem MetasTy.flat_typed {n : Nat} : ∀ {t : Sig} (ks : Metas t) (p : Path t) {J : PRel t}
    {Γ : Ctx t} {ds : ADefs t}, MetasTy J Γ ds ks → MetasOk n ds ks → n < t.length →
      (∀ q, J q q) → ∀ f, f ∈ Metas.flatWith p ks → SealTyped J Γ f.2
  | _, .nil, _, _, _, _, _, _, _, _, _, hf => nomatch hf
  | _, .cons ks b M, p, _, _, _, ht, h, hn, hJ, f, hf => by
      cases ht with
      | cons hkt hg hMt =>
          cases h with
          | cons hks hg' hM =>
              rcases List.mem_append.mp hf with hf | hf
              · exact MetasTy.flat_typed ks p hkt hks hn hJ f hf
              · obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
                rw [hg] at hg'
                cases hg'
                obtain ⟨hc, hd⟩ := MetaTy.flat_typed M hMt hM (Nat.le_of_lt hn) f' hf'
                obtain ⟨_, hec, hed⟩ := MetaOk.flat_ok M hM (Nat.le_of_lt hn) f' hf'
                have h₁ := CoPDotStore.CTy.inst hJ (noSelf_of_onlyRoot hn hec) hc (p.sel b)
                have h₂ := CoPDotStore.CTy.inst hJ (noSelf_of_onlyRoot hn hed) hd (p.sel b)
                refine ⟨?_, ?_⟩
                · show CTy _ _ (f'.2.c.inst (p.sel b)) (instSeal f'.2 (p.sel b)).L
                    (instSeal f'.2 (p.sel b)).V
                  rw [instSeal_L, instSeal_V]
                  exact h₁
                · show CTy _ _ (f'.2.d.inst (p.sel b)) (instSeal f'.2 (p.sel b)).V
                    (instSeal f'.2 (p.sel b)).U
                  rw [instSeal_V, instSeal_U]
                  exact h₂
end

end NestedStore

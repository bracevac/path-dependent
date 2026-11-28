import NestedStore.Collect

/-!
# Metadata under a substitution and a renaming of the outer scope (GDOT-14; extended for GDOT-15)

*Changed for GDOT-15.*  The operations `Meta.esubst`, `Metas.esubst` are declared in
`CoPDotAnn/Terms.lean`; the typing lemmas `MetaTy.esubst`, `MetasTy.esubst` are in
`CoPDotStore/Substitution.lean`, where the typing of terms uses them.  `Meta.rename` is the
structural renaming of `Terms.lean`; it was the substitution by variables, and `Meta.rename_eq`
proves that the two agree, with the same equality for definition lists, paths and types
(`ADefs.rename_eq`, `path_subst_ecomp_id`, `ty_subst_ecomp_id`).  New: `MetaOk.rename_outer` is
now stated for the renamed definitions `ds.rename ρ.lift`; `SealRen.toSub`, `flatTab_rename`,
`MetaBacked.rename`.  The module no longer imports the store.

`M.esubst θ`: the substitution `θ` of the outer scope, lifted under the self of the literal and
under the selves of its nested literals.

* `Meta.flat_esubst`, **agreement**: flattening commutes with the substitution.  The flattened
  list of the substituted metadata is the substituted flattened list.  This needs the restriction
  on evidence: a seal of a nested literal does not use its self as evidence, so instantiating that
  self at a path commutes with the substitution (`Co.inst_esubst`, accepted).
* `LevelMap n₁ n₂ ϑ`: the substitution sends a variable below level `n₁` to evidence whose path
  is rooted below `n₂`, and the variable of level `n₁` to the variable of level `n₂`.
  `levelMap_lift_outer`: **every** substitution of the outer scope, lifted once, is such a map
  from the length of the old scope to the length of the new one.  There is no hypothesis on the
  substitution: its images may contain any coercion, `mu` included.
* **`MetaOk.esubst_outer`**: the context-free conditions are kept: the definitions the seals name,
  the rank at the length of the new scope, the restriction on evidence, and coherence.  The
  images are never inserted into a seal, because no outer variable is evidence in a seal; the
  path part of the substitution acts on the paths and types of the seal.
* `MetaTy.esubst` (now in `CoPDotStore/Substitution.lean`): typing is kept under a typed
  substitution (`SubTyped`, accepted).
* `MetaBacked.esubst`: backing is kept under a seal substitution (`SealSub`), extended at each
  self by the accepted `SealSub.cons`, whose premise is the agreement above.
-/

namespace NestedStore

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval
open CoPDotStore (ADefs.get? SubTyped)
open SealPaths
open SealStore
open LocSeals

/-! ## Agreement: flattening commutes with the substitution -/

/-- Instantiation of a seal commutes with a substitution, when its self is not evidence. -/
theorem instSeal_esubst {e : ASeal (t₁,x)} (hc : NoSelf e.c) (hd : NoSelf e.d) (q : Path t₁)
    (θ : ESub t₁ t₂) :
    (instSeal e q).esubst θ = instSeal (e.esubst θ.lift) (q.subst θ.paths) := by
  have hT : ∀ X : Ty (t₁,x), (X.subst (ESub.one (ofPath q)).paths).subst θ.paths
      = (X.subst θ.lift.paths).subst (ESub.one (ofPath (q.subst θ.paths))).paths := by
    intro X
    rw [one_ofPath_paths, one_ofPath_paths, ESub.lift_paths]
    exact PDot.Source.Ty.substPath_subst X q θ.paths
  show (⟨e.A, (e.V.subst (ESub.one (ofPath q)).paths).subst θ.paths,
      (e.L.subst (ESub.one (ofPath q)).paths).subst θ.paths,
      (e.U.subst (ESub.one (ofPath q)).paths).subst θ.paths,
      (e.c.inst q).esubst θ, (e.d.inst q).esubst θ⟩ : ASeal t₂)
    = ⟨e.A, (e.V.subst θ.lift.paths).subst (ESub.one (ofPath (q.subst θ.paths))).paths,
      (e.L.subst θ.lift.paths).subst (ESub.one (ofPath (q.subst θ.paths))).paths,
      (e.U.subst θ.lift.paths).subst (ESub.one (ofPath (q.subst θ.paths))).paths,
      (e.c.esubst θ.lift).inst (q.subst θ.paths), (e.d.esubst θ.lift).inst (q.subst θ.paths)⟩
  rw [hT, hT, hT, Co.inst_esubst hc, Co.inst_esubst hd]

mutual
/-- **The flattened list of the substituted metadata is the substituted flattened list.** -/
theorem Meta.flat_esubst {n : Nat} : ∀ {s₁ s₂ : Sig} (M : Meta s₁) {ds : ADefs (s₁,x)}
    (θ : ESub s₁ s₂), MetaOk n ds M → n ≤ s₁.length →
      (M.esubst θ).flat = M.flat.map (fun f => (f.1, f.2.esubst θ.lift))
  | s₁, _, .node ss kids, _, θ, h, hn => by
      cases h with
      | node _ _ _ _ hks =>
          show (ss.map (·.esubst θ.lift)).map (fun e => (([] : List Label), e))
              ++ Metas.flatWith (.var .here) (Metas.esubst θ.lift kids)
            = (ss.map (fun e => (([] : List Label), e))
              ++ Metas.flatWith (.var .here) kids).map (fun f => (f.1, f.2.esubst θ.lift))
          rw [List.map_append, List.map_map, List.map_map]
          have hk := Metas.flatWith_esubst kids (.var .here) θ.lift hks (Nat.lt_succ_of_le hn)
          have hp : (Path.var (BVar.here (s := s₁) (k := .var))).subst θ.lift.paths
              = .var .here := rfl
          rw [hp] at hk
          rw [hk]
          rfl
theorem Metas.flatWith_esubst {n : Nat} : ∀ {t₁ t₂ : Sig} (ks : Metas t₁) (p : Path t₁)
    {ds : ADefs t₁} (θ : ESub t₁ t₂), MetasOk n ds ks → n < t₁.length →
      Metas.flatWith (p.subst θ.paths) (Metas.esubst θ ks)
        = (Metas.flatWith p ks).map (fun f => (f.1, f.2.esubst θ))
  | _, _, .nil, _, _, _, _, _ => rfl
  | _, _, .cons ks b M, p, _, θ, h, hn => by
      cases h with
      | cons hks _ hM =>
          show Metas.flatWith (p.subst θ.paths) (Metas.esubst θ ks)
              ++ (Meta.flat (M.esubst θ)).map
                (fun f => (b :: f.1, instSeal f.2 ((p.subst θ.paths).sel b)))
            = (Metas.flatWith p ks
              ++ (Meta.flat M).map (fun f => (b :: f.1, instSeal f.2 (p.sel b)))).map
                (fun f => (f.1, f.2.esubst θ))
          rw [List.map_append, Metas.flatWith_esubst ks p θ hks hn,
            Meta.flat_esubst M θ hM (Nat.le_of_lt hn), List.map_map, List.map_map]
          congr 1
          apply List.map_congr_left
          intro f hf
          obtain ⟨_, hec, hed⟩ := MetaOk.flat_ok M hM (Nat.le_of_lt hn) f hf
          show (b :: f.1, instSeal (f.2.esubst θ.lift) ((p.subst θ.paths).sel b))
            = (b :: f.1, (instSeal f.2 (p.sel b)).esubst θ)
          rw [instSeal_esubst (noSelf_of_onlyRoot hn hec) (noSelf_of_onlyRoot hn hed)]
          rfl
end

/-! ## The level condition on a substitution -/

/-- Variables below level `n₁` go to evidence whose path is rooted below `n₂`; the variable of
level `n₁` goes to the variable of level `n₂`. -/
structure LevelMap (n₁ n₂ : Nat) (ϑ : ESub t₁ t₂) : Prop where
  old : ∀ y : BVar t₁ .var, lvl y < n₁ → lvl (ϑ.var y).path.root < n₂
  root : ∀ y : BVar t₁ .var, lvl y = n₁ → ∃ y', ϑ.var y = .var y' ∧ lvl y' = n₂

/-- **Every substitution of the outer scope, lifted under the root self, is a level map** from the
length of the old scope to the length of the new one. -/
theorem levelMap_lift_outer (θ : ESub s₁ s₂) : LevelMap s₁.length s₂.length θ.lift where
  old := by
    intro y hy
    cases y with
    | here => exact absurd hy (Nat.lt_irrefl _)
    | there u =>
        show lvl ((θ.var u).rename Rename.succ).path.root < s₂.length
        rw [PEv.path_rename, lvl_root_weaken]
        exact lvl_lt _
  root := by
    intro y hy
    cases y with
    | here => exact ⟨.here, rfl, rfl⟩
    | there u => exact absurd hy (Nat.ne_of_lt (lvl_lt u))

/-- A level map stays one under a further self, above the level of the root self. -/
theorem LevelMap.lift {n₁ n₂ : Nat} {ϑ : ESub t₁ t₂} (h : LevelMap n₁ n₂ ϑ) (hn : n₁ < t₁.length) :
    LevelMap n₁ n₂ ϑ.lift where
  old := by
    intro y hy
    cases y with
    | here => exact absurd hy (Nat.lt_asymm hn)
    | there u =>
        show lvl ((ϑ.var u).rename Rename.succ).path.root < n₂
        rw [PEv.path_rename, lvl_root_weaken]
        exact h.old u hy
  root := by
    intro y hy
    cases y with
    | here => exact absurd hy (Nat.ne_of_gt hn)
    | there u =>
        obtain ⟨y', e, hl⟩ := h.root u hy
        refine ⟨.there y', ?_, hl⟩
        show (ϑ.var u).rename Rename.succ = _
        rw [e]
        rfl

/-- The rank is kept by a level map, for a coercion with the restriction on evidence. -/
theorem below_levelMap {n₁ n₂ : Nat} {ϑ : ESub t₁ t₂} (hϑ : LevelMap n₁ n₂ ϑ) {c : Co t₁}
    (hev : OnlyRoot n₁ c) (h : coBelow n₁ c) : coBelow n₂ (c.esubst ϑ) := by
  refine coBelow_esubst_occ c ϑ ?_ ?_ h
  · intro y
    by_cases hy : lvl y = n₁
    · obtain ⟨y', e, _⟩ := hϑ.root y hy
      rw [e]
      exact .inr trivial
    · exact .inl (hev y hy)
  · intro p hp
    rw [CoPDotEval.Path.root_subst]
    exact hϑ.old p.root hp

/-- The restriction on evidence is kept by a level map. -/
theorem onlyRoot_levelMap {n₁ n₂ : Nat} {ϑ : ESub t₁ t₂} (hϑ : LevelMap n₁ n₂ ϑ) {c : Co t₁}
    (hev : OnlyRoot n₁ c) : OnlyRoot n₂ (c.esubst ϑ) := by
  intro z' hz'
  refine coAvoids_esubst_occ c ϑ z' ?_
  intro y
  by_cases hy : lvl y = n₁
  · obtain ⟨y', e, hl⟩ := hϑ.root y hy
    rw [e]
    exact .inr (fun e' => hz' (by rw [← e', hl]))
  · exact .inl (hev y hy)

/-! ## The context-free conditions are kept -/

/-- Coherence on full keys is kept by a map that keeps fields and labels. -/
theorem KeyCoh.map {L : List (List Label × ASeal t₁)} (h : KeyCoh L) (g : ASeal t₁ → ASeal t₂)
    (hg : ∀ e, (g e).A = e.A) : KeyCoh (L.map (fun f => (f.1, g f.2))) := by
  intro a b ha hb hfs hA
  obtain ⟨f₁, hf₁, rfl⟩ := List.mem_map.mp ha
  obtain ⟨f₂, hf₂, rfl⟩ := List.mem_map.mp hb
  have e := h f₁ f₂ hf₁ hf₂ hfs (by rw [← hg f₁.2, ← hg f₂.2]; exact hA)
  show g f₁.2 = g f₂.2
  rw [e]

mutual
/-- The conditions under a substitution whose lift at the literal is a level map. -/
theorem MetaOk.esubst {n₁ n₂ : Nat} : ∀ {s₁ s₂ : Sig} (M : Meta s₁) {ds : ADefs (s₁,x)}
    (θ : ESub s₁ s₂), MetaOk n₁ ds M → n₁ ≤ s₁.length → LevelMap n₁ n₂ θ.lift →
      MetaOk n₂ (ds.esubst θ.lift) (M.esubst θ)
  | _, _, .node ss kids, ds, θ, h, hn, hϑ => by
      have hflat := Meta.flat_esubst (.node ss kids) θ h hn
      cases h with
      | node hdef hrk hev hcoh hks =>
          refine .node ?_ ?_ ?_ ?_ ?_
          · intro e' he'
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
            show ADefs.get? (ds.esubst θ.lift) e.A = _
            rw [CoPDotStore.ADefs.get?_esubst, hdef e he]
            rfl
          · intro e' he'
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
            exact ⟨below_levelMap hϑ (hev e he).1 (hrk e he).1,
              below_levelMap hϑ (hev e he).2 (hrk e he).2⟩
          · intro e' he'
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
            exact ⟨onlyRoot_levelMap hϑ (hev e he).1, onlyRoot_levelMap hϑ (hev e he).2⟩
          · have hc' : KeyCoh (Meta.flat (Meta.esubst θ (.node ss kids))) := by
              rw [hflat]
              exact hcoh.map (·.esubst θ.lift) (fun _ => rfl)
            exact hc'
          · exact MetasOk.esubst kids θ.lift hks (Nat.lt_succ_of_le hn)
              (hϑ.lift (Nat.lt_succ_of_le hn))
theorem MetasOk.esubst {n₁ n₂ : Nat} : ∀ {t₁ t₂ : Sig} (ks : Metas t₁) {ds : ADefs t₁}
    (θ : ESub t₁ t₂), MetasOk n₁ ds ks → n₁ < t₁.length → LevelMap n₁ n₂ θ.lift →
      MetasOk n₂ (ds.esubst θ) (Metas.esubst θ ks)
  | _, _, .nil, _, _, _, _, _ => .nil
  | _, _, .cons ks b M, ds, θ, h, hn, hϑ => by
      cases h with
      | @cons _ _ _ _ _ T' ds' P hks hg hM =>
          refine .cons (T' := T'.subst θ.paths.lift) (ds' := ds'.esubst θ.lift) (P := P.esubst θ)
            (MetasOk.esubst ks θ hks hn hϑ) ?_ (MetaOk.esubst M θ hM (Nat.le_of_lt hn) hϑ)
          rw [CoPDotStore.ADefs.get?_esubst, hg]
          rfl
end

/-- **The conditions are kept by every substitution of the outer scope.**  No hypothesis on the
substitution: its images may contain `mu`. -/
theorem MetaOk.esubst_outer {ds : ADefs (s₁,x)} {M : Meta s₁} (h : MetaOk s₁.length ds M)
    (θ : ESub s₁ s₂) : MetaOk s₂.length (ds.esubst θ.lift) (M.esubst θ) :=
  MetaOk.esubst M θ h (Nat.le_refl _) (levelMap_lift_outer θ)

/-! ## Backing is kept -/

/-- The table of the substituted metadata, at the self, corresponds to the table of the metadata:
the premise of the accepted `SealSub.cons`, from the agreement of the two collections. -/
theorem flatTab_esubst {n : Nat} {M : Meta s₁} {ds : ADefs (s₁,x)} (θ : ESub s₁ s₂)
    (hok : MetaOk n ds M) (hn : n ≤ s₁.length) :
    ∀ l A m, l.root = .here → flatTab M.flat l A = some m →
      ∃ m', flatTab (M.esubst θ).flat (l.subst θ.lift.paths) A = some m' ∧
        m'.L = m.L.subst θ.lift.paths ∧ m'.U = m.U.subst θ.lift.paths := by
  intro l A m _ hm
  obtain ⟨f, hf, rfl, rfl, rfl⟩ := flatTab_mem hm
  have hflat := Meta.flat_esubst M θ hok hn
  have hmem : (f.1, f.2.esubst θ.lift) ∈ (M.esubst θ).flat := by
    rw [hflat]
    exact List.mem_map_of_mem (f := fun f => (f.1, f.2.esubst θ.lift)) hf
  have hcoh : KeyCoh (M.esubst θ).flat := by
    rw [hflat]
    exact hok.keyCoh.map (·.esubst θ.lift) (fun _ => rfl)
  have h := flatTab_of hcoh hmem
  refine ⟨(f.2.esubst θ.lift).mem, ?_, rfl, rfl⟩
  rw [selPath_subst]
  exact h

mutual
/-- **Backing of metadata is kept by a seal substitution.** -/
theorem MetaBacked.esubst {n : Nat} : ∀ {s₁ s₂ : Sig} (M : Meta s₁) {ds : ADefs (s₁,x)}
    {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂} {θ : ESub s₁ s₂}, SealSub θ Ξ₁ Ξ₂ → MetaOk n ds M →
      n ≤ s₁.length → MetaBacked Ξ₁ M → MetaBacked Ξ₂ (M.esubst θ)
  | _, _, .node ss kids, _, _, _, θ, hθ, hok, hn, hb => by
      have hS := SealSub.cons hθ (flatTab_esubst θ hok hn)
      cases hb with
      | node hss hkb =>
          cases hok with
          | node _ _ _ _ hks =>
              refine .node ?_ (MetasBacked.esubst kids hS hks (Nat.lt_succ_of_le hn) hkb)
              intro e' he'
              obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
              exact ⟨backed_esubst_co e.c hS (hss e he).1, backed_esubst_co e.d hS (hss e he).2⟩
theorem MetasBacked.esubst {n : Nat} : ∀ {t₁ t₂ : Sig} (ks : Metas t₁) {ds : ADefs t₁}
    {Ξ₁ : SealTab t₁} {Ξ₂ : SealTab t₂} {θ : ESub t₁ t₂}, SealSub θ Ξ₁ Ξ₂ → MetasOk n ds ks →
      n < t₁.length → MetasBacked Ξ₁ ks → MetasBacked Ξ₂ (Metas.esubst θ ks)
  | _, _, .nil, _, _, _, _, _, _, _, _ => .nil
  | _, _, .cons ks b M, _, _, _, _, hθ, hok, hn, hb => by
      cases hb with
      | cons hkb hMb =>
          cases hok with
          | cons hks _ hM =>
              exact .cons (MetasBacked.esubst ks hθ hks hn hkb)
                (MetaBacked.esubst M hθ hM (Nat.le_of_lt hn) hMb)
end

/-! ## Renaming (GDOT-15)

The structural renaming of metadata is the substitution by variables, and so are the renamings of
definitions, paths and types.  The closure of the conditions and of backing under a renaming are
then instances of the closure under a substitution. -/

/-- A path renamed is the path substituted by variables. -/
theorem path_subst_ecomp_id (p : Path s₁) (ρ : Rename s₁ s₂) :
    p.subst (ρ.ecomp ESub.id).paths = p.rename ρ := by
  rw [ESub.ecomp_paths, ← Paths.FCdot.Path.rename_subst, ESub.id_paths, CoPDotAnn.Path.subst_id]

/-- A type renamed is the type substituted by variables. -/
theorem ty_subst_ecomp_id (T : Ty s₁) (ρ : Rename s₁ s₂) :
    T.subst (ρ.ecomp ESub.id).paths = T.rename ρ := by
  rw [ESub.ecomp_paths, ← CoPDotAnn.Ty.rename_subst, ESub.id_paths, CoPDotAnn.Ty.subst_id]

/-- The lift of the substitution by variables is the substitution by the lifted variables. -/
theorem ecomp_id_lift (ρ : Rename s₁ s₂) :
    (ρ.ecomp ESub.id).lift = (ρ.lift (k := .var)).ecomp ESub.id := by
  rw [ESub.ecomp_lift, ESub.lift_id]

/-- **The structural renaming of metadata is the substitution by variables.** -/
theorem Meta.rename_eq (M : Meta s₁) (ρ : Rename s₁ s₂) :
    Meta.rename ρ M = Meta.esubst (ρ.ecomp ESub.id) M := by
  rw [← Meta.rename_esubst, Meta.esubst_id]

/-- The renaming of a definition list is the substitution by variables. -/
theorem ADefs.rename_eq (ds : ADefs s₁) (ρ : Rename s₁ s₂) :
    ds.rename ρ = ds.esubst (ρ.ecomp ESub.id) := by
  rw [← ADefs.rename_esubst, ADefs.esubst_id]

/-- **The conditions are kept by every renaming of the outer scope**, for the renamed
definitions. -/
theorem MetaOk.rename_outer {ds : ADefs (s₁,x)} {M : Meta s₁} (h : MetaOk s₁.length ds M)
    (ρ : Rename s₁ s₂) : MetaOk s₂.length (ds.rename ρ.lift) (Meta.rename ρ M) := by
  rw [Meta.rename_eq, ADefs.rename_eq, ← ecomp_id_lift]
  exact h.esubst_outer (ρ.ecomp ESub.id)

/-- A renaming of tables is a substitution of tables, by variables. -/
theorem SealRen.toSub {ρ : Rename s₁ s₂} {Ξ₁ : SealTab s₁} {Ξ₂ : SealTab s₂}
    (h : SealRen ρ Ξ₁ Ξ₂) : SealSub (ρ.ecomp ESub.id) Ξ₁ Ξ₂ where
  anchor := by
    intro l A m hm
    obtain ⟨m', hm', eL, eU⟩ := h l A m hm
    refine ⟨m', ?_, ?_, ?_⟩
    · rw [path_subst_ecomp_id]; exact hm'
    · rw [ty_subst_ecomp_id]; exact eL
    · rw [ty_subst_ecomp_id]; exact eU
  img := fun _ => trivial

/-- The table of the renamed metadata, at the self, corresponds to the table of the metadata: the
premise of the accepted `SealRen.cons`. -/
theorem flatTab_rename {n : Nat} {M : Meta s₁} {ds : ADefs (s₁,x)} (ρ : Rename s₁ s₂)
    (hok : MetaOk n ds M) (hn : n ≤ s₁.length) :
    ∀ l A m, l.root = .here → flatTab M.flat l A = some m →
      ∃ m', flatTab (Meta.rename ρ M).flat (l.rename (ρ.lift (k := .var))) A = some m' ∧
        m'.L = m.L.rename (ρ.lift (k := .var)) ∧ m'.U = m.U.rename (ρ.lift (k := .var)) := by
  intro l A m hl hm
  obtain ⟨m', hm', eL, eU⟩ := flatTab_esubst (ρ.ecomp ESub.id) hok hn l A m hl hm
  rw [ecomp_id_lift, path_subst_ecomp_id] at hm'
  rw [ecomp_id_lift, ty_subst_ecomp_id] at eL eU
  rw [← Meta.rename_eq] at hm'
  exact ⟨m', hm', eL, eU⟩

/-- **Backing of metadata is kept by a renaming of tables.** -/
theorem MetaBacked.rename {n : Nat} {M : Meta s₁} {ds : ADefs (s₁,x)} {Ξ₁ : SealTab s₁}
    {Ξ₂ : SealTab s₂} {ρ : Rename s₁ s₂} (hρ : SealRen ρ Ξ₁ Ξ₂) (hok : MetaOk n ds M)
    (hn : n ≤ s₁.length) (hb : MetaBacked Ξ₁ M) : MetaBacked Ξ₂ (Meta.rename ρ M) := by
  rw [Meta.rename_eq]
  exact MetaBacked.esubst M (SealRen.toSub hρ) hok hn hb

end NestedStore

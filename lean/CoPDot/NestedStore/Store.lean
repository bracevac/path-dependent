import SealStore.Static
import CoPDotStore.SourceLookup

/-!
# Concrete stores with seal metadata on nested literals (GDOT-14, new)

* `NStore`: a store whose entries are an annotated value and the seal metadata of its literal
  tree.  `σ.plain` forgets the metadata: it is a store of the accepted development, so the
  accepted reading of stored syntax (`LitAt`, `LamAt`), Lemma Open and the correspondence with
  the source's lookup apply to it unchanged.
* `σ.seals`, **the collected table**: the entries of a root are the collected table of its
  metadata, `flatTab M.flat`, at the paths under the new variable; the older entries are
  weakened.
* `NStoreTy σ Γ`, staged as the accepted store typing.  An entry is, over the store before it and
  at that store's joinability, a value typed **exactly** and `EntryOk`:
  - for a literal: `MetaTy` (the seals typed under their selves), `MetaOk` at the length of the
    old scope (defined members, the rank, the restriction on evidence, coherence on full keys),
    `MetaBacked` (the seals backed in the tables of their selves), and the definitions backed in
    the table extended with the collected table of the literal;
  - for a function: no metadata, and its body backed with the parameter unsealed.
  **Nothing about `SealedR`, `SealInv`, a potential, `TargetsTyped` or the rank of collected
  entries is a premise.**

Derived:

* `NStoreTy.plain`: forgetting the metadata gives a typed store of the accepted development.
* `MetaOk.flat_located`, **Lemma Open for the locations of metadata**: along the accepted reading
  of the stored literal tree, every flattened seal is at a literal location of the context, and
  its label is a type member of the opened type of that literal, defined as the seal records.
* **`NStoreTy.sealedR`**: `SealedR Γ σ.seals`, by the accepted `SealedR.consList` of GDOT-13 for
  each entry.  Typing of the opened seals: `MetaTy.flat_typed` and the accepted root opening.
  Backing: `MetaBacked.flat_backed`.  Rank: `MetaOk.flat_ok`.  The bound: the finite list.
-/

namespace NestedStore

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval
open CoPDotStore (AStore StoreTy LitAt LamAt ADefs.get? ESub.openRoot ESub.narrow ESub.repl)
open SealPaths
open SealStore
open LocSeals

/-! ## Stores -/

/-- Stores of annotated values with the seal metadata of their literal trees, newest last. -/
inductive NStore : Sig → Type where
  | nil : NStore []
  | cons : NStore s → AVal s → Meta s → NStore (s,x)

/-- The store of the accepted development: the metadata are forgotten. -/
def NStore.plain : NStore s → AStore s
  | .nil => .nil
  | .cons σ v _ => .cons σ.plain v

/-- **The seal table of a store, collected from the metadata of its entries.** -/
def NStore.seals : NStore s → SealTab s
  | .nil => SealTab.empty
  | .cons σ _ M => consTab σ.seals (flatTab M.flat)

/-- **The static conditions of an entry**, over the context and the table of the store before
it. -/
def EntryOk (Γ : Ctx s) (Ξ : SealTab s) : AVal s → Meta s → Prop
  | .new T ds, M =>
      MetaTy (Joinable Γ) Γ T ds M ∧ MetaOk s.length ds M ∧ MetaBacked Ξ M ∧
        ds.Backed (consTab Ξ (flatTab M.flat))
  | .lam _ t, M => M = Meta.empty ∧ t.Backed Ξ.lift

/-- `σ : Γ`, admissibly. -/
inductive NStoreTy : {s : Sig} → NStore s → Ctx s → Prop where
  | nil : NStoreTy .nil .nil
  | cons {s : Sig} {σ : NStore s} {Γ : Ctx s} {v : AVal s} {V : Ty s} {M : Meta s} :
      NStoreTy σ Γ → VTy (Joinable Γ) Γ v V → EntryOk Γ σ.seals v M →
      NStoreTy (σ.cons v M) (Γ.cons V)

/-- **Forgetting the metadata gives a typed store of the accepted development.** -/
theorem NStoreTy.plain {σ : NStore s} {Γ : Ctx s} (h : NStoreTy σ Γ) : StoreTy σ.plain Γ := by
  induction h with
  | nil => exact .nil
  | cons _ hv _ ih => exact .cons ih hv

/-! ## Lemma Open for the locations of metadata -/

mutual
/-- **Every flattened seal is at a literal location, and seals a member of that literal.**  The
literal tree is read the accepted way, opened by its stored witnesses; `θ` is the opening of the
scope of the definitions `ds` so far.  The types are compared through the path part of `θ`. -/
theorem MetaOk.flat_located {σ : AStore t} {Γ : Ctx t} (hσ : StoreTy σ Γ) {n : Nat} :
    ∀ {s₁ : Sig} (M : Meta s₁) {ds : ADefs (s₁,x)} (θ : ESub (s₁,x) t) {l : Path t}
      {T₀ : Ty (t,x)} {ds₀ : ADefs (t,x)} {W : PEv t},
      LitAt σ l T₀ ds₀ W → ds₀.esubst (ESub.one W) = ds.esubst θ → θ.paths.var .here = l →
      MetaOk n ds M → ∀ f, f ∈ M.flat →
        ∃ R, Loc Γ (selPath l f.1) (.mu R) ∧
          Comp (.typ f.2.A (f.2.V.subst θ.paths) (f.2.V.subst θ.paths))
            (R.substPath (selPath l f.1))
  | _, .node ss kids, ds, θ, l, T₀, ds₀, W, hlit, hds, hθ, h, f, hf => by
      cases h with
      | node hdef _ _ _ hks =>
          rcases List.mem_append.mp hf with hf | hf
          · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
            obtain ⟨_, hloc, hty, _⟩ := hlit.typed hσ
            rw [hds] at hty
            have hg : ADefs.get? (ds.esubst θ) e.A = some (.typ e.A (e.V.subst θ.paths)) := by
              rw [CoPDotStore.ADefs.get?_esubst, hdef e he]
              rfl
            obtain ⟨D, hD, hcomp, _⟩ := hty.of_get hg
            have eD := hD.typ_inv
            subst eD
            exact ⟨T₀, hloc, hcomp⟩
          · exact MetasOk.flat_located hσ kids (.var .here) θ hlit hds hθ hks f hf
theorem MetasOk.flat_located {σ : AStore t} {Γ : Ctx t} (hσ : StoreTy σ Γ) {n : Nat} :
    ∀ {t₁ : Sig} (ks : Metas t₁) (p : Path t₁) {ds : ADefs t₁} (θ : ESub t₁ t) {l : Path t}
      {T₀ : Ty (t,x)} {ds₀ : ADefs (t,x)} {W : PEv t},
      LitAt σ l T₀ ds₀ W → ds₀.esubst (ESub.one W) = ds.esubst θ → p.subst θ.paths = l →
      MetasOk n ds ks → ∀ f, f ∈ Metas.flatWith p ks →
        ∃ R, Loc Γ (selPath l f.1) (.mu R) ∧
          Comp (.typ f.2.A (f.2.V.subst θ.paths) (f.2.V.subst θ.paths))
            (R.substPath (selPath l f.1))
  | _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, hf => nomatch hf
  | t₁, .cons ks b M, p, ds, θ, l, T₀, ds₀, W, hlit, hds, hp, h, f, hf => by
      cases h with
      | @cons _ _ _ _ _ T' ds' P hks hg hM =>
          rcases List.mem_append.mp hf with hf | hf
          · exact MetasOk.flat_located hσ ks p θ hlit hds hp hks f hf
          · obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
            -- the nested literal, read from the opened definitions of the enclosing one
            have hg' : ADefs.get? (ds₀.esubst (ESub.one W)) b
                = some (.new b (T'.subst θ.paths.lift) (ds'.esubst θ.lift) (P.esubst θ)) := by
              rw [hds, CoPDotStore.ADefs.get?_esubst, hg]
              rfl
            have hlit' := LitAt.nested hlit hg'
            have hpath : (P.esubst θ).path = l.sel b := (hlit'.typed hσ).1
            have hds' : (ds'.esubst θ.lift).esubst (ESub.one (P.esubst θ))
                = ds'.esubst (θ.lift.comp (ESub.one (P.esubst θ))) :=
              ADefs.esubst_esubst ds' θ.lift _
            have hθ' : (θ.lift.comp (ESub.one (P.esubst θ))).paths.var .here = l.sel b := hpath
            obtain ⟨R, hloc, hcomp⟩ :=
              MetaOk.flat_located hσ M (θ.lift.comp (ESub.one (P.esubst θ))) hlit' hds' hθ' hM f' hf'
            refine ⟨R, hloc, ?_⟩
            -- the definition recorded by the instantiated seal is the opened definition
            have eV : (instSeal f'.2 (p.sel b)).V.subst θ.paths
                = f'.2.V.subst (θ.lift.comp (ESub.one (P.esubst θ))).paths := by
              rw [instSeal_V, PDot.Source.Ty.substPath_subst]
              have e₁ : (p.sel b).subst θ.paths = l.sel b := by
                show (p.subst θ.paths).sel b = _
                rw [hp]
              have e₂ : (θ.lift.comp (ESub.one (P.esubst θ))).paths
                  = θ.paths.lift.comp (PathSubst.one (l.sel b)) := by
                rw [ESub.comp_paths, ESub.lift_paths, ESub.one_paths, hpath]
              rw [e₁, e₂]
              exact PDot.Source.Ty.subst_subst _ _ _
            show Comp (.typ f'.2.A ((instSeal f'.2 (p.sel b)).V.subst θ.paths)
              ((instSeal f'.2 (p.sel b)).V.subst θ.paths)) _
            rw [eV]
            exact hcomp
end

/-! ## The store invariant, from the metadata -/

/-- **The invariant of the evidence layer holds of every admissibly typed store**, for the table
collected from the metadata of its stored literal trees. -/
theorem NStoreTy.sealedR {σ : NStore s} {Γ : Ctx s} (h : NStoreTy σ Γ) : SealedR Γ σ.seals := by
  induction h with
  | nil => exact SealedR.nil
  | @cons s σ Γ v V M hσ hv hE ih =>
      cases hv with
      | lam ht =>
          obtain ⟨rfl, _⟩ := hE
          exact ih.consList (CoPDotEval.VTy.locTy (.lam ht)) [] (fun _ _ _ _ h => by cases h)
            (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
      | @new _ _ _ T ds hds =>
          obtain ⟨hMt, hMo, hMb, _⟩ := hE
          have hst' : StoreTy (σ.plain.cons (.new T ds)) (Γ.cons (.mu T)) :=
            .cons hσ.plain (.new hds)
          refine ih.consList (CoPDotEval.VTy.locTy (.new hds)) (entries M.flat) ?_ ?_ ?_
          · -- typing: the anchor is a literal location, the member is the one the seal names,
            -- and the opened coercions are typed
            intro l A m _ hm
            obtain ⟨f, hf, rfl, rfl, rfl⟩ := flatTab_mem hm
            obtain ⟨hc, hd⟩ := MetaTy.flat_typed M hMt hMo (Nat.le_refl _) f hf
            have hlit : LitAt (σ.plain.cons (.new T ds)) (.var .here)
                (T.rename (Rename.succ (k := .var)).lift)
                (ds.rename (Rename.succ (k := .var)).lift) (.unfold (.var .here)) := .root rfl
            obtain ⟨R, hloc, hcomp⟩ := MetaOk.flat_located hst' M ESub.openRoot hlit
              (CoPDotStore.opened_root ds) rfl hMo f hf
            rw [CoPDotStore.ESub.openRoot_paths, CoPDotAnn.Ty.subst_id] at hcomp
            exact ⟨R, f.2.V, hloc, hcomp, seal_open hc, seal_open hd⟩
          · intro l A m _ hm
            obtain ⟨f, hf, rfl, rfl, rfl⟩ := flatTab_mem hm
            obtain ⟨hc, hd⟩ := MetaBacked.flat_backed M hMb hMo (Nat.le_refl _) f hf
            exact ⟨backed_open hc, backed_open hd⟩
          · intro l A m _ hm
            obtain ⟨f, hf, rfl, rfl, rfl⟩ := flatTab_mem hm
            obtain ⟨⟨hc, hd⟩, _⟩ := MetaOk.flat_ok M hMo (Nat.le_refl _) f hf
            exact ⟨below_open hc, below_open hd⟩

/-! ## Lemma Open for backing -/

/-- The stored value of every root: the definitions of a literal, opened at the root, are backed
by the collected table of the store; the body of a function is backed with its parameter
unsealed. -/
theorem NStoreTy.get_backed {σ : NStore s} {Γ : Ctx s} (h : NStoreTy σ Γ) :
    ∀ y : BVar s .var,
      (∀ T ds, σ.plain.get y = .new T ds →
        (ds.esubst (ESub.one (.unfold (.var y)))).Backed σ.seals) ∧
      (∀ S t, σ.plain.get y = .lam S t → t.Backed σ.seals.lift) := by
  induction h with
  | nil => exact fun y => nomatch y
  | @cons s σ Γ v V M _ _ hE ih =>
      intro y
      cases y with
      | here =>
          cases v with
          | new T ds =>
              refine ⟨?_, fun S t hg => nomatch hg⟩
              intro T' ds' hg
              have hg' : AVal.new (T.rename (Rename.succ (k := .var)).lift)
                  (ds.rename (Rename.succ (k := .var)).lift) = .new T' ds' := hg
              cases hg'
              show ((ds.rename (Rename.succ (k := .var)).lift).esubst
                (ESub.one (.unfold (.var .here)))).Backed (consTab σ.seals (flatTab M.flat))
              rw [CoPDotStore.opened_root]
              exact defsBacked_open_root hE.2.2.2
          | lam S t =>
              refine ⟨fun T ds hg => (nomatch hg), ?_⟩
              intro S' t' hg
              have hg' : AVal.lam (S.rename (Rename.succ (k := .var)))
                  (t.rename (Rename.succ (k := .var)).lift) = .lam S' t' := hg
              cases hg'
              exact tmBacked_rename t (SealRen.lift (sealRen_succ_cons σ.seals (flatTab M.flat)))
                hE.2
      | there y' =>
          have hget : (σ.cons v M).plain.get (.there y')
              = (σ.plain.get y').rename (Rename.succ (k := .var)) := rfl
          cases hv' : σ.plain.get y' with
          | new T ds =>
              refine ⟨?_, fun S t hg => (by rw [hget, hv'] at hg; exact nomatch hg)⟩
              intro T' ds' hg
              rw [hget, hv'] at hg
              have hg' : AVal.new (T.rename (Rename.succ (k := .var)).lift)
                  (ds.rename (Rename.succ (k := .var)).lift) = .new T' ds' := hg
              cases hg'
              have e := CoPDotStore.ADefs.esubst_one_rename ds (.unfold (.var y'))
                (Rename.succ (k := .var))
              show ((ds.rename (Rename.succ (k := .var)).lift).esubst
                (ESub.one ((PEv.unfold (.var y')).rename Rename.succ))).Backed
                  (consTab σ.seals (flatTab M.flat))
              rw [← e]
              exact defsBacked_rename _ (sealRen_succ_cons σ.seals (flatTab M.flat))
                ((ih y').1 T ds hv')
          | lam S t =>
              refine ⟨fun T ds hg => (by rw [hget, hv'] at hg; exact nomatch hg), ?_⟩
              intro S' t' hg
              rw [hget, hv'] at hg
              have hg' : AVal.lam (S.rename (Rename.succ (k := .var)))
                  (t.rename (Rename.succ (k := .var)).lift) = .lam S' t' := hg
              cases hg'
              exact tmBacked_rename t (SealRen.lift (sealRen_succ_cons σ.seals (flatTab M.flat)))
                ((ih y').2 S t hv')

/-- **Lemma Open for backing.**  The opened definitions of the literal read at any location, root
or nested, are backed by the collected table of the store. -/
theorem LitAt.backed {σ : NStore s} {Γ : Ctx s} (hσ : NStoreTy σ Γ) {l : Path s}
    {T : Ty (s,x)} {ds : ADefs (s,x)} {W : PEv s} (h : LitAt σ.plain l T ds W) :
    (ds.esubst (ESub.one W)).Backed σ.seals := by
  induction h with
  | root hg => exact (hσ.get_backed _).1 _ _ hg
  | nested _ hg ih =>
      have hd := defsBacked_get ih hg
      exact defsBacked_open_nested hd.1 hd.2

/-- **Lemma Open for backing, lambdas.**  The body of the function read at any location is backed
with its parameter unsealed; the stored coercion of a function field is backed. -/
theorem LamAt.backed {σ : NStore s} {Γ : Ctx s} (hσ : NStoreTy σ Γ) {l : Path s} {S : Ty s}
    {t : ATm (s,x)} {oc : Option (Co s)} (h : LamAt σ.plain l S t oc) :
    t.Backed σ.seals.lift ∧ ∀ c, oc = some c → c.Backed σ.seals := by
  cases h with
  | root hg => exact ⟨(hσ.get_backed _).2 _ _ hg, fun c e => nomatch e⟩
  | field h₀ hg =>
      have hd := defsBacked_get (LitAt.backed hσ h₀) hg
      exact ⟨hd.1, fun c e => by cases e; exact hd.2⟩

/-- **A stored function entered with a typed and backed argument is admissible.** -/
theorem LamAt.enter {σ : NStore s} {Γ : Ctx s} (hσ : NStoreTy σ Γ) {l : Path s} {S : Ty s}
    {t : ATm (s,x)} {oc : Option (Co s)} (h : LamAt σ.plain l S t oc) {Q : PEv s}
    (hQ : PTy (Joinable Γ) Γ Q S) (hb : Q.Backed σ.seals) :
    ∃ T₀ : Ty (s,x), Adm (Joinable Γ) Γ σ.seals (t.esubst (ESub.one Q)) (T₀.substPath Q.path) := by
  obtain ⟨T₀, ht⟩ := h.body_typed hσ.plain
  exact ⟨T₀, Adm.subst_arg (Joinable.admissible hσ.plain.wf).refl
    ⟨ht, (LamAt.backed hσ h).1⟩ hQ hb⟩

/-- **The target of every path field of every location has typed and backed evidence.**  A
consequence of store typing, not a premise. -/
theorem NStoreTy.targetsTyped {σ : NStore s} {Γ : Ctx s} (hσ : NStoreTy σ Γ) :
    TargetsTyped Γ σ.seals := by
  intro l T a q hl hc
  obtain ⟨ds, W, hlit⟩ := hl.lit hσ.plain
  obtain ⟨_, _, hds, _⟩ := hlit.typed hσ.plain
  obtain ⟨d, hg, hd⟩ := hds.get_of_comp hc
  obtain ⟨Q, U, rfl, hQ, hq⟩ := hd.sngl_inv
  exact ⟨Q, U, hQ, hq, defsBacked_get (LitAt.backed hσ hlit) hg⟩

/-! ## Agreement of the table with the metadata -/

/-- **The table of a root agrees with its metadata, in both directions.**  At a path under the
new root, the entry at a label is the opened flattened seal of the literal at that path with that
label; and every flattened seal has its entry. -/
theorem seals_here_iff {σ : NStore s} {v : AVal s} {M : Meta s} {Γ : Ctx (s,x)}
    (h : NStoreTy (σ.cons v M) Γ) {l : Path (s,x)} (hl : l.root = .here) {A : Label}
    {m : MemSeal (s,x)} :
    (σ.cons v M).seals l A = some m ↔
      ∃ f, f ∈ M.flat ∧ selPath (.var .here) f.1 = l ∧ f.2.A = A ∧ f.2.mem = m := by
  have e : (σ.cons v M).seals l A = flatTab M.flat l A := consTab_new σ.seals _ hl A
  rw [e]
  constructor
  · exact flatTab_mem
  · rintro ⟨f, hf, rfl, rfl, rfl⟩
    cases h with
    | cons _ _ hE =>
        cases v with
        | new T ds => exact flatTab_of hE.2.1.keyCoh hf
        | lam S t =>
            obtain ⟨rfl, _⟩ := hE
            exact nomatch hf

/-- The older entries are the weakened entries of the store before the allocation. -/
theorem seals_there {σ : NStore s} (v : AVal s) (M : Meta s) {l : Path s} {A : Label}
    {m : MemSeal s} (h : σ.seals l A = some m) :
    (σ.cons v M).seals (l.rename Rename.succ) A = some (m.rename Rename.succ) :=
  consTab_of _ h

/-- **Every entry of the collected table is at a stored literal that defines the member**, and
its two coercions are typed against that definition.  The literal is read the accepted way. -/
theorem NStoreTy.seal_at_literal {σ : NStore s} {Γ : Ctx s} (hσ : NStoreTy σ Γ) {l : Path s}
    {A : Label} {m : MemSeal s} (hm : σ.seals l A = some m) :
    ∃ (T : Ty (s,x)) (ds : ADefs (s,x)) (W : PEv s) (V : Ty s), LitAt σ.plain l T ds W ∧
      ADefs.get? (ds.esubst (ESub.one W)) A = some (.typ A V) ∧
      CTy (Joinable Γ) Γ m.c m.L V ∧ CTy (Joinable Γ) Γ m.d V m.U := by
  obtain ⟨R, V, hloc, hcomp, hc, hd⟩ := hσ.sealedR.inv.typed l A m hm
  obtain ⟨ds, W, hlit⟩ := hloc.lit hσ.plain
  obtain ⟨_, _, hds, _⟩ := hlit.typed hσ.plain
  obtain ⟨d, hg, hD⟩ := hds.get_of_comp hcomp
  cases hD with
  | typ => exact ⟨R, ds, W, V, hlit, hg, hc, hd⟩

/-! ## Allocation, and the special cases -/

/-- **Allocation of a literal with metadata.**  Over an admissibly typed store, a literal typed
exactly whose metadata satisfy the static conditions gives an admissibly typed extended store. -/
theorem NStoreTy.alloc_lit {σ : NStore s} {Γ : Ctx s} (hσ : NStoreTy σ Γ) {T : Ty (s,x)}
    {ds : ADefs (s,x)} {M : Meta s} (hv : VTy (Joinable Γ) Γ (.new T ds) (.mu T))
    (hE : EntryOk Γ σ.seals (.new T ds) M) :
    NStoreTy (σ.cons (.new T ds) M) (Γ.cons (.mu T)) :=
  .cons hσ hv hE

/-- **The allocation collects the seals of the literal and of all its stored descendants.** -/
theorem alloc_collects {σ : NStore s} {Γ : Ctx s} (hσ : NStoreTy σ Γ) {T : Ty (s,x)}
    {ds : ADefs (s,x)} {M : Meta s} (hv : VTy (Joinable Γ) Γ (.new T ds) (.mu T))
    (hE : EntryOk Γ σ.seals (.new T ds) M) {f : List Label × ASeal (s,x)} (hf : f ∈ M.flat) :
    (σ.cons (.new T ds) M).seals (selPath (.var .here) f.1) f.2.A = some f.2.mem :=
  (seals_here_iff (hσ.alloc_lit hv hE) (selPath_root _ _)).mpr ⟨f, hf, rfl, rfl, rfl⟩

/-- The table extended by no entry is the lifted table. -/
theorem consTab_nil (Ξ : SealTab s) : consTab Ξ (flatTab []) = Ξ.lift := by
  have e := consTab_none Ξ
  have e' : (atRoot (fun _ => none) : Path (s,x) → Label → Option (MemSeal (s,x)))
      = flatTab [] := by
    funext l A
    cases l with
    | var y => cases y <;> rfl
    | sel p a => rfl
  rw [← e', e]

/-- **Empty metadata**: an unsealed literal is an admissible entry when its definitions are backed
with the self unsealed, as in the accepted store. -/
theorem entryOk_empty {Γ : Ctx s} {Ξ : SealTab s} {T : Ty (s,x)} {ds : ADefs (s,x)}
    (hds : ds.Backed Ξ.lift) : EntryOk Γ Ξ (.new T ds) Meta.empty := by
  refine ⟨.node (fun _ h => nomatch h) .nil,
    .node (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
      (fun _ _ h => nomatch h) .nil,
    .node (fun _ h => nomatch h) .nil, ?_⟩
  show ds.Backed (consTab Ξ (flatTab []))
  rw [consTab_nil]
  exact hds

/-- **The root-only special case**: the accepted conditions on a sealed root literal make it an
admissible entry, with its seals as metadata at the root. -/
theorem entryOk_root {Γ : Ctx s} {Ξ : SealTab s} {T : Ty (s,x)} {ds : ADefs (s,x)}
    {ss : List (ASeal (s,x))}
    (hty : ∀ e, e ∈ ss → CTy (Joinable Γ).lift (Γ.consSelf T) e.c e.L e.V ∧
      CTy (Joinable Γ).lift (Γ.consSelf T) e.d e.V e.U)
    (hok : SealsOk ds ss)
    (hds : ds.Backed (consTab Ξ (atRoot (sealTab ss))))
    (hbk : ∀ e, e ∈ ss → e.c.Backed (consTab Ξ (atRoot (sealTab ss))) ∧
      e.d.Backed (consTab Ξ (atRoot (sealTab ss)))) :
    EntryOk Γ Ξ (.new T ds) (Meta.root ss) := by
  have hflat : (Meta.root ss).flat = ss.map (fun e => (([] : List Label), e)) := flat_root ss
  have htab : flatTab (Meta.root ss).flat = atRoot (sealTab ss) := by
    rw [hflat]
    exact flatTab_root ss
  refine ⟨.node hty .nil, .node hok.defined hok.ranked ?_ ?_ .nil, .node ?_ .nil, ?_⟩
  · exact fun e he => ⟨onlyRoot_of_selfOnly (hok.selfOnly e he).1,
      onlyRoot_of_selfOnly (hok.selfOnly e he).2⟩
  · intro f g hf hg _ hA
    have hf' : f ∈ (Meta.root ss).flat := hf
    have hg' : g ∈ (Meta.root ss).flat := hg
    rw [hflat] at hf' hg'
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hf'
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hg'
    exact hok.same_label he₁ he₂ hA
  · intro e he
    show e.c.Backed (consTab Ξ (flatTab (Meta.root ss).flat)) ∧
      e.d.Backed (consTab Ξ (flatTab (Meta.root ss).flat))
    rw [htab]
    exact hbk e he
  · show ds.Backed (consTab Ξ (flatTab (Meta.root ss).flat))
    rw [htab]
    exact hds

/-! ## Allocation from terms (GDOT-15)

The store entry of an allocated literal is derived from the admissible literal **term**: the
typing of its metadata is the premise of `T-ValS` at the relation of the store, `Joinable Γ`, and
the context-free conditions, the backing of the metadata and the backing of the definitions are
the backing of the term.  Nothing else is asked, and no table is installed: the table of the new
root is collected from the metadata the term carried. -/

/-- Inversion of `T-ValS`.  (GDOT-20: with the certificate.) -/
theorem valS_inv {J : PRel s} {Γ : Ctx s} {T : Ty (s,x)} {ds : ADefs (s,x)} {M : Meta s}
    {Q : PEv (s,x)} {V : Ty s} (h : TTy J Γ (.valS T ds M Q) V) :
    VTy J Γ (.new T ds) (.mu T) ∧ MetaTy J Γ T ds M ∧
      PTy J.lift (Γ.cons (.mu T)) Q V.weaken ∧ Q.path = .var .here := by
  cases h with
  | valS hv hM hQ hq => exact ⟨hv, hM, hQ, hq⟩

/-- **The conditions of a store entry, from an admissible sealed literal term.**  The term is
typed at the relation of the store; the three context-free components are its backing. -/
theorem entryOk_of_term {σ : NStore s} {Γ : Ctx s} {T : Ty (s,x)} {ds : ADefs (s,x)}
    {M : Meta s} {Q : PEv (s,x)} {T' : Ty s} (ht : TTy (Joinable Γ) Γ (.valS T ds M Q) T')
    (hb : (ATm.valS T ds M Q).Backed σ.seals) : EntryOk Γ σ.seals (.new T ds) M :=
  ⟨(valS_inv ht).2.1, hb.2.1, hb.2.2.1, hb.1⟩

/-- **An admissible sealed literal term over a typed store gives a typed extended store**, at the
literal's precise type, with the metadata of the term beside the literal. -/
theorem NStoreTy.alloc_term {σ : NStore s} {Γ : Ctx s} (hσ : NStoreTy σ Γ) {T : Ty (s,x)}
    {ds : ADefs (s,x)} {M : Meta s} {Q : PEv (s,x)} {T' : Ty s}
    (ht : TTy (Joinable Γ) Γ (.valS T ds M Q) T') (hb : (ATm.valS T ds M Q).Backed σ.seals) :
    NStoreTy (σ.cons (.new T ds) M) (Γ.cons (.mu T)) :=
  hσ.alloc_lit (valS_inv ht).1 (entryOk_of_term ht hb)

/-- An unsealed value is an admissible entry with empty metadata. -/
theorem entryOk_unsealed {Γ : Ctx s} {Ξ : SealTab s} {v : AVal s} (hb : v.Backed Ξ) :
    EntryOk Γ Ξ v Meta.empty := by
  cases v with
  | new T ds => exact entryOk_empty hb
  | lam S t => exact ⟨rfl, hb⟩

/-- **After the allocation the certificate is ordinary evidence** for the new variable (GDOT-20):
typed over the extended store context at its joinability, and backed by the extended store's
table.  It is not part of the store. -/
theorem cert_at_store {σ : NStore s} {Γ : Ctx s} {T : Ty (s,x)} {ds : ADefs (s,x)} {M : Meta s}
    {Q : PEv (s,x)} {V : Ty s} (ht : TTy (Joinable Γ) Γ (.valS T ds M Q) V)
    (hb : (ATm.valS T ds M Q).Backed σ.seals) :
    PTy (Joinable (Γ.cons (.mu T))) (Γ.cons (.mu T)) Q V.weaken ∧
      Q.Backed (σ.cons (.new T ds) M).seals ∧ Q.path = .var .here :=
  ⟨(valS_inv ht).2.2.1.mono (CoPDotStore.Joinable.lift_le Γ (.mu T)), hb.2.2.2,
    (valS_inv ht).2.2.2⟩

/-- **Allocation by a direct `let` of a sealed literal.**  The store extended by the literal and
its metadata is typed; the body, with the new variable replaced by the certificate of the
literal, is typed over the extended context at its joinability and backed by the extended
store's table, which is the table the `let` exposed: the collected table of the whole literal
tree.  (GDOT-20: the replacement by the certificate; it was the narrowing by the coercion.) -/
theorem NStoreTy.alloc_let {σ : NStore s} {Γ : Ctx s} (hσ : NStoreTy σ Γ) {T : Ty (s,x)}
    {ds : ADefs (s,x)} {M : Meta s} {Q : PEv (s,x)} {u : ATm (s,x)} {U : Ty s}
    (ht : TTy (Joinable Γ) Γ (.lett (.valS T ds M Q) u) U)
    (hb : (ATm.lett (.valS T ds M Q) u).Backed σ.seals) :
    NStoreTy (σ.cons (.new T ds) M) (Γ.cons (.mu T)) ∧
      TTy (Joinable (Γ.cons (.mu T))) (Γ.cons (.mu T)) (u.esubst (ESub.repl Q)) U.weaken ∧
      (u.esubst (ESub.repl Q)).Backed (σ.cons (.new T ds) M).seals := by
  cases ht with
  | lett ht₁ hu =>
      obtain ⟨hQ, hQb, hq⟩ := cert_at_store ht₁ hb.1
      exact ⟨hσ.alloc_term ht₁ hb.1,
        hu.repl (CoPDotStore.Joinable.lift_le Γ (.mu T)) hQ hq,
        tmBacked_esubst u (sealSub_repl (flatTab M.flat) hq hQb) hb.2⟩

/-- **Allocation of a sealed literal that arrives at an ordinary frame** (GDOT-20; in the
accepted development this was inside the preservation proof).  The body `u` expects its
variable at the type `V` of the certificate and was backed by the lifted table, with no entry
for the variable.  With the variable replaced by the certificate it is typed over the extended
context and backed by the extended store's table. -/
theorem NStoreTy.alloc_frame {σ : NStore s} {Γ : Ctx s} (hσ : NStoreTy σ Γ) {T : Ty (s,x)}
    {ds : ADefs (s,x)} {M : Meta s} {Q : PEv (s,x)} {V : Ty s}
    (ht : TTy (Joinable Γ) Γ (.valS T ds M Q) V) (hb : (ATm.valS T ds M Q).Backed σ.seals)
    {u : ATm (s,x)} {U : Ty (s,x)} (hu : TTy (Joinable Γ).lift (Γ.cons V) u U)
    (hub : u.Backed σ.seals.lift) :
    NStoreTy (σ.cons (.new T ds) M) (Γ.cons (.mu T)) ∧
      TTy (Joinable (Γ.cons (.mu T))) (Γ.cons (.mu T)) (u.esubst (ESub.repl Q)) U ∧
      (u.esubst (ESub.repl Q)).Backed (σ.cons (.new T ds) M).seals := by
  obtain ⟨hQ, hQb, hq⟩ := cert_at_store ht hb
  exact ⟨hσ.alloc_term ht hb, hu.repl (CoPDotStore.Joinable.lift_le Γ (.mu T)) hQ hq,
    tmBacked_esubst u (sealSub_repl_lift (flatTab M.flat) hq hQb) hub⟩

/-- **Allocation of an unsealed value**, the accepted `let` of a value.  The entry has empty
metadata and the new variable has no entry. -/
theorem NStoreTy.alloc_val {σ : NStore s} {Γ : Ctx s} (hσ : NStoreTy σ Γ) {v : AVal s}
    {c : Co s} {u : ATm (s,x)} {U : Ty s}
    (ht : TTy (Joinable Γ) Γ (.lett (.val v c) u) U)
    (hb : (ATm.lett (.val v c) u).Backed σ.seals) :
    ∃ V, NStoreTy (σ.cons v Meta.empty) (Γ.cons V) ∧
      TTy (Joinable (Γ.cons V)) (Γ.cons V) (u.esubst (ESub.narrow c)) U.weaken ∧
      (u.esubst (ESub.narrow c)).Backed (σ.cons v Meta.empty).seals := by
  cases ht with
  | lett ht₁ hu =>
      cases ht₁ with
      | val hv hc =>
          exact ⟨_, .cons hσ hv (entryOk_unsealed hb.1.1),
            hu.narrow (CoPDotStore.Joinable.lift_le Γ _) hc,
            tmBacked_esubst u (sealSub_narrow (fun _ _ => none) hb.1.2) hb.2⟩

/-- **The replacement by a certificate does not change the erased body** (GDOT-20): its path
part is the identity, because the certificate is evidence for the variable. -/
theorem erase_repl (u : ATm (s,x)) {Q : PEv (s,x)} (hq : Q.path = .var .here) :
    (u.esubst (ESub.repl Q)).erase = u.erase := by
  rw [ATm.erase_esubst, CoPDotStore.ESub.repl_paths hq, PDot.Source.Tm.subst_ofRename,
    PDot.Source.Tm.rename_id]

/-- Narrowing does not change the erased body: its path part is the identity. -/
theorem erase_narrow (u : ATm (s,x)) (c : Co s) : (u.esubst (ESub.narrow c)).erase = u.erase := by
  rw [ATm.erase_esubst, CoPDotStore.ESub.narrow_paths, PDot.Source.Tm.subst_ofRename,
    PDot.Source.Tm.rename_id]

/-! ## Consequences over a typed store -/

section
variable {σ : NStore s} {Γ : Ctx s} (hσ : NStoreTy σ Γ)
include hσ

/-- **Consistency**, in every scope, the empty one included: no typed and backed coercion from
`⊤` to `⊥`. -/
theorem NStoreTy.consistent {c : Co s} (hb : c.Backed σ.seals) :
    ¬ CTy (Joinable Γ) Γ c .top .bot :=
  hσ.sealedR.consistent hb

/-- No member of a typed store is sealed at `⊤..⊥`, at a root or at a nested location. -/
theorem NStoreTy.no_bad_seal {l : Path s} {A : Label} {m : MemSeal s}
    (hm : σ.seals l A = some m) : ¬ (m.L = .top ∧ m.U = .bot) := by
  rintro ⟨eL, eU⟩
  exact no_top_le_bot hσ.sealedR.sealed l.root
    (c := .seq (.dnS l A .top) (.up (.sld l A .top .bot) A))
    ⟨⟨m, hm, eL⟩, ⟨m, hm, eL, eU⟩⟩
    (.seq .dnS (.up .sld))

/-- Typed and backed evidence evaluates, in finitely many steps, to a view at its type. -/
theorem NStoreTy.eval {P : PEv s} {T : Ty s} (h : PTy (Joinable Γ) Γ P T)
    (hb : P.Backed σ.seals) :
    ∃ w, Steps Γ σ.seals (compile P) (.ret w) ∧ VwTy Γ σ.seals w T ∧ w.path = P.path :=
  eval_evidence hσ.sealedR.sealed h hb

/-- Lookup safety for the path of typed and backed evidence.  Nothing says that a lookup ends. -/
theorem NStoreTy.lookup_safe {P : PEv s} {T : Ty s} (h : PTy (Joinable Γ) Γ P T)
    (hb : P.Backed σ.seals) {p' : Path s} (hs : LSteps Γ P.path p') :
    (∃ D, Loc Γ p' D) ∨ ∃ p'', LStep Γ p' p'' :=
  evidence_lookup_safe hσ.sealedR.sealed hσ.targetsTyped h hb hs

/-- Source path safety, in the erased store, for the path of typed and backed evidence. -/
theorem NStoreTy.path_safe {P : PEv s} {T : Ty s} (h : PTy (Joinable Γ) Γ P T)
    (hb : P.Backed σ.seals) : PDot.Source.PathSafe σ.plain.erase P.path := by
  intro r hr
  rcases CoPDotStore.lookups_inv hσ.plain hr rfl with ⟨q, rfl, hs⟩ | ⟨l, v, rfl, _, _⟩
  · rcases hσ.lookup_safe h hb hs with ⟨D, hl⟩ | ⟨p'', hs'⟩
    · obtain ⟨v, hv⟩ := hl.valAt hσ.plain
      exact .inr ⟨_, hv.src hσ.plain⟩
    · exact .inr ⟨_, hs'.src hσ.plain⟩
  · exact .inl ⟨_, rfl⟩

end

/-- **No admissibly typed store has a literal tree with a seal `⊤..⊥`**, at any depth. -/
theorem NStoreTy.no_bad_meta {σ : NStore s} {Γ : Ctx (s,x)} {v : AVal s} {M : Meta s}
    (h : NStoreTy (σ.cons v M) Γ) {f : List Label × ASeal (s,x)} (hf : f ∈ M.flat) :
    ¬ (f.2.L = .top ∧ f.2.U = .bot) :=
  h.no_bad_seal (m := f.2.mem)
    ((seals_here_iff h (selPath_root _ _)).mpr ⟨f, hf, rfl, rfl, rfl⟩)

/-- The empty store. -/
theorem nil_seals : (NStore.nil).seals = SealTab.empty := rfl

/-- **The empty store is consistent.** -/
theorem consistent_nil_store {c : Co ([] : Sig)} (hb : c.Backed (NStore.nil).seals) :
    ¬ CTy (Joinable Ctx.nil) Ctx.nil c .top .bot :=
  NStoreTy.nil.consistent hb

/-- **The seals read at any location are backed by the collected table**, with the coercions of
every entry. -/
theorem NStoreTy.seals_backed {σ : NStore s} {Γ : Ctx s} (hσ : NStoreTy σ Γ) {l : Path s}
    {A : Label} {m : MemSeal s} (hm : σ.seals l A = some m) :
    m.c.Backed σ.seals ∧ m.d.Backed σ.seals :=
  hσ.sealedR.inv.backed l A m hm

end NestedStore

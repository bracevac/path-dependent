import Coercions.CoPDot.Core.Rules
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Relation
import Coercions.CoPDot.Core.Proof.CoPDotProbe.Conversion
import Coercions.CoPDot.PDot.ReplU
import Coercions.CoPDot.PDot.TypingU
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Evidence
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Terms
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Reskel
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Occurs
import Coercions.CoPDot.Core.Proof.CoPDotAnn.Typing
import Coercions.CoPDot.Core.Proof.CoPDotEval.Shape
import Coercions.CoPDot.Core.Proof.CoPDotEval.Lookup
import Coercions.CoPDot.Core.Proof.CoPDotEval.Resolution
import Coercions.CoPDot.Core.Proof.CoPDotEval.CoInv
import Coercions.CoPDot.Core.Proof.CoPDotEval.Seals
import Coercions.CoPDot.Core.Proof.CoPDotEval.Views
import Coercions.CoPDot.Core.Proof.CoPDotEval.Canon
import Coercions.CoPDot.Core.Proof.CoPDotEval.Eval
import Coercions.CoPDot.Core.Proof.CoPDotStore.Binding
import Coercions.CoPDot.Core.Proof.CoPDotStore.Renaming
import Coercions.CoPDot.Core.Proof.CoPDotStore.Substitution
import Coercions.CoPDot.Core.Proof.CoPDotStore.Instantiate
import Coercions.CoPDot.Core.Proof.CoPDotEval.Backed
import Coercions.CoPDot.Core.Proof.CoPDotEval.Safety
import Coercions.CoPDot.Core.Proof.CoPDotEval.Measure
import Coercions.CoPDot.Core.Proof.CoPDotEval.Local
import Coercions.CoPDot.Core.Proof.CoPDotEval.Normal
import Coercions.CoPDot.Core.Proof.CoPDotStore.Corollaries
import Coercions.CoPDot.Core.Proof.CoPDotStore.CtxRename
import Coercions.CoPDot.Core.Proof.SealPaths.Rank
import Coercions.CoPDot.Core.Proof.SealPaths.Alloc
import Coercions.CoPDot.Core.Proof.CoPDotStore.Store
import Coercions.CoPDot.Core.Proof.SealStore.Tables
import Coercions.CoPDot.Core.Proof.LocSeals.Finite
import Coercions.CoPDot.Core.Proof.LocSeals.Opening
import Coercions.CoPDot.Core.Proof.NestedStore.Meta
import Coercions.CoPDot.Core.Proof.NestedStore.Collect
import Coercions.CoPDot.Core.Proof.NestedStore.Subst
import Coercions.CoPDot.Core.Proof.SealStore.Static
import Coercions.CoPDot.Core.Proof.CoPDotStore.Open
import Coercions.CoPDot.Core.Proof.CoPDotStore.SourceLookup

/-! *Ported for GDOT-80-R2* from `OptProof/NestedStore/Store.lean` of the frozen GDOT-80 package (sha256 `94e837d5f44b6a0da6134d0b387e344ce00c5fbb019d486c4917d5fe0e5c7856`): the candidate namespaces renamed to those of the variant; hand edits marked **GDOT-80-R2**. -/
/-!
# Port of `NestedStore.Store` to the candidate (GDOT-80)

**Generated** by a scratch script from `tower/NestedStore/Store.lean` (sha256 `3750b9db06abcf57737e4eccf9eb354b4f375b180ae8aa62a1398e6251fe1668`) of the frozen GDOT-78 project: the items that declare a constant of the proof closure, other than those of `OptV.lean`; the roots renamed to the candidate namespaces.  Hand edits after generation are marked **GDOT-80**.
-/

namespace NestedStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW

open CoPDotStoreW (AStore StoreTy LitAt LamAt ADefs.get? ESub.openRoot ESub.narrow ESub.repl)

open SealPathsW

open SealStoreW

open LocSealsW


/-- **Forgetting the metadata gives a typed store of the accepted development.** -/
theorem NStoreTy.plain {σ : NStore s} {Γ : Ctx s} (h : NStoreTy σ Γ) : StoreTy σ.plain Γ := by
  induction h with
  | nil => exact .nil
  | cons _ hv _ ih => exact .cons ih hv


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
              rw [CoPDotStoreW.ADefs.get?_esubst, hdef e he]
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
              rw [hds, CoPDotStoreW.ADefs.get?_esubst, hg]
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
              rw [instSeal_V, PDotU.Ty.substPath_subst]
              have e₁ : (p.sel b).subst θ.paths = l.sel b := by
                show (p.subst θ.paths).sel b = _
                rw [hp]
              have e₂ : (θ.lift.comp (ESub.one (P.esubst θ))).paths
                  = θ.paths.lift.comp (PathSubst.one (l.sel b)) := by
                rw [ESub.comp_paths, ESub.lift_paths, ESub.one_paths, hpath]
              rw [e₁, e₂]
              exact PDotU.Ty.subst_subst _ _ _
            show Comp (.typ f'.2.A ((instSeal f'.2 (p.sel b)).V.subst θ.paths)
              ((instSeal f'.2 (p.sel b)).V.subst θ.paths)) _
            rw [eV]
            exact hcomp
end

/-- **The invariant of the evidence layer holds of every admissibly typed store**, for the table
collected from the metadata of its stored literal trees. -/
theorem NStoreTy.sealedR {σ : NStore s} {Γ : Ctx s} (h : NStoreTy σ Γ) : SealedR Γ σ.seals := by
  induction h with
  | nil => exact SealedR.nil
  | @cons s σ Γ v V M hσ hv hE ih =>
      cases hv with
      | lam ht =>
          obtain ⟨rfl, _⟩ := hE
          exact ih.consList (CoPDotEvalW.VTy.locTy (.lam ht)) [] (fun _ _ _ _ h => by cases h)
            (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
      | @new _ _ _ T ds hds =>
          obtain ⟨hMt, hMo, hMb, _⟩ := hE
          have hst' : StoreTy (σ.plain.cons (.new T ds)) (Γ.cons (.mu T)) :=
            .cons hσ.plain (.new hds)
          refine ih.consList (CoPDotEvalW.VTy.locTy (.new hds)) (entries M.flat) ?_ ?_ ?_
          · -- typing: the anchor is a literal location, the member is the one the seal names,
            -- and the opened coercions are typed
            intro l A m _ hm
            obtain ⟨f, hf, rfl, rfl, rfl⟩ := flatTab_mem hm
            obtain ⟨hc, hd⟩ := MetaTy.flat_typed M hMt hMo (Nat.le_refl _) f hf
            have hlit : LitAt (σ.plain.cons (.new T ds)) (.var .here)
                (T.rename (Rename.succ (k := .var)).lift)
                (ds.rename (Rename.succ (k := .var)).lift) (.unfold (.var .here)) := .root rfl
            obtain ⟨R, hloc, hcomp⟩ := MetaOk.flat_located hst' M ESub.openRoot hlit
              (CoPDotStoreW.opened_root ds) rfl hMo f hf
            rw [CoPDotStoreW.ESub.openRoot_paths, CoPDotAnnW.Ty.subst_id] at hcomp
            exact ⟨R, f.2.V, hloc, hcomp, seal_open hc, seal_open hd⟩
          · intro l A m _ hm
            obtain ⟨f, hf, rfl, rfl, rfl⟩ := flatTab_mem hm
            obtain ⟨hc, hd⟩ := MetaBacked.flat_backed M hMb hMo (Nat.le_refl _) f hf
            exact ⟨backed_open hc, backed_open hd⟩
          · intro l A m _ hm
            obtain ⟨f, hf, rfl, rfl, rfl⟩ := flatTab_mem hm
            obtain ⟨⟨hc, hd⟩, _⟩ := MetaOk.flat_ok M hMo (Nat.le_refl _) f hf
            exact ⟨below_open hc, below_open hd⟩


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
              rw [CoPDotStoreW.opened_root]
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
              have e := CoPDotStoreW.ADefs.esubst_one_rename ds (.unfold (.var y'))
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


/-- **Allocation of a literal with metadata.**  Over an admissibly typed store, a literal typed
exactly whose metadata satisfy the static conditions gives an admissibly typed extended store. -/
theorem NStoreTy.alloc_lit {σ : NStore s} {Γ : Ctx s} (hσ : NStoreTy σ Γ) {T : Ty (s,x)}
    {ds : ADefs (s,x)} {M : Meta s} (hv : VTy (Joinable Γ) Γ (.new T ds) (.mu T))
    (hE : EntryOk Γ σ.seals (.new T ds) M) :
    NStoreTy (σ.cons (.new T ds) M) (Γ.cons (.mu T)) :=
  .cons hσ hv hE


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
  ⟨(valS_inv ht).2.2.1.mono (CoPDotStoreW.Joinable.lift_le Γ (.mu T)), hb.2.2.2,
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
        hu.repl (CoPDotStoreW.Joinable.lift_le Γ (.mu T)) hQ hq,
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
  exact ⟨hσ.alloc_term ht hb, hu.repl (CoPDotStoreW.Joinable.lift_le Γ (.mu T)) hQ hq,
    tmBacked_esubst u (sealSub_repl_lift (flatTab M.flat) hq hQb) hub⟩


/-- **The replacement by a certificate does not change the erased body** (GDOT-20): its path
part is the identity, because the certificate is evidence for the variable. -/
theorem erase_repl (u : ATm (s,x)) {Q : PEv (s,x)} (hq : Q.path = .var .here) :
    (u.esubst (ESub.repl Q)).erase = u.erase := by
  rw [ATm.erase_esubst, CoPDotStoreW.ESub.repl_paths hq, PDotU.Tm.subst_ofRename,
    PDotU.Tm.rename_id]


section

variable {σ : NStore s} {Γ : Ctx s} (hσ : NStoreTy σ Γ)

include hσ


/-- Lookup safety for the path of typed and backed evidence.  Nothing says that a lookup ends. -/
theorem NStoreTy.lookup_safe {P : PEv s} {T : Ty s} (h : PTy (Joinable Γ) Γ P T)
    (hb : P.Backed σ.seals) {p' : Path s} (hs : LSteps Γ P.path p') :
    (∃ D, Loc Γ p' D) ∨ ∃ p'', LStep Γ p' p'' :=
  evidence_lookup_safe hσ.sealedR.sealed hσ.targetsTyped h hb hs


/-- Source path safety, in the erased store, for the path of typed and backed evidence. -/
theorem NStoreTy.path_safe {P : PEv s} {T : Ty s} (h : PTy (Joinable Γ) Γ P T)
    (hb : P.Backed σ.seals) : PDotU.PathSafe σ.plain.erase P.path := by
  intro r hr
  rcases CoPDotStoreW.lookups_inv hσ.plain hr rfl with ⟨q, rfl, hs⟩ | ⟨l, v, rfl, _, _⟩
  · rcases hσ.lookup_safe h hb hs with ⟨D, hl⟩ | ⟨p'', hs'⟩
    · obtain ⟨v, hv⟩ := hl.valAt hσ.plain
      exact .inr ⟨_, hv.src hσ.plain⟩
    · exact .inr ⟨_, hs'.src hσ.plain⟩
  · exact .inl ⟨_, rfl⟩


end


end NestedStoreW

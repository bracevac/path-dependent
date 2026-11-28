import CovProof.Modes
import TermSubst.Trees

/-!
# Lists, claims and trees: lemmas for the object rule (GDOT-68, new)

Lemmas about the accepted `fieldPath`, `claims`, `Defs.get` and about the erasure of a sealing.
No contract is proved in this module.

* `fieldPath_inj`, `unweaken_fieldPath`: field paths from one prefix are distinct for distinct
  field lists; a field path from the new variable is not a weakened path.
* `claims_of_mem`: in a flattened list with distinct keys, **every declaration is the claim at
  its own key**.  `claims_some_mem`: a claim is the declaration of some member of the list.
* `get_foldl_notin`, `get_foldl_mem`, `get_toDefs`: the pinned `Defs.get` on a list of
  definitions with distinct labels.
* `foldProjAcc`, `foldProjMem`, `andLProj`: the left-nested intersection of a list of
  declarations is a subtype of each of them.
* `memFam`: a family over the members of `a₀ :: l` from its value at `a₀` and a family over `l`.
* `inst_erase`, `flat_erase`, `flatWith_erase`, `claims_erase`, `anch_erase`: **the claims of
  the erased sealing are the erased anchors of the sealing.**
-/

namespace CovProof

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage

deriving instance DecidableEq for SealSource.SDecl

/-! ## Field paths -/

/-- The fields of a path, in the order they are selected. -/
def sels : Path s → List Label
  | .var _ => []
  | .sel p a => sels p ++ [a]

theorem sels_fieldPath : ∀ {s : Sig} (fs : List Label) (p : Path s),
    sels (fieldPath p fs) = sels p ++ fs
  | _, [], _ => (List.append_nil _).symm
  | _, b :: fs, p => by
      show sels (fieldPath (p.sel b) fs) = sels p ++ (b :: fs)
      rw [sels_fieldPath fs (p.sel b)]
      show (sels p ++ [b]) ++ fs = sels p ++ (b :: fs)
      rw [List.append_assoc]
      rfl

theorem fieldPath_inj {s : Sig} {p : Path s} {fs fs' : List Label}
    (h : fieldPath p fs = fieldPath p fs') : fs = fs' := by
  have h' := congrArg sels h
  rw [sels_fieldPath, sels_fieldPath] at h'
  exact List.append_cancel_left h'

theorem unweaken_fieldPath : ∀ {s : Sig} (fs : List Label) (p : Path (s,x)),
    unweaken p = none → unweaken (fieldPath p fs) = none
  | _, [], _, h => h
  | _, b :: fs, p, h =>
      unweaken_fieldPath fs (p.sel b) (by
        show (unweaken p).map (fun q => q.sel b) = none
        rw [h]
        rfl)

/-! ## Claims of a flattened list -/

theorem claims_cons {s : Sig} (f : List Label × SDecl (s,x))
    (F : List (List Label × SDecl (s,x))) (l : Path (s,x)) (A : Label) :
    claims (f :: F) l A
      = if fieldPath (.var .here) f.1 = l ∧ f.2.A = A then some (f.2.L, f.2.U)
        else claims F l A := rfl

/-- **With distinct keys, every declaration is the claim at its own key.** -/
theorem claims_of_mem : ∀ {s : Sig} (F : List (List Label × SDecl (s,x))),
    (F.map fkey).Nodup → ∀ f, f ∈ F →
    claims F (fieldPath (.var .here) f.1) f.2.A = some (f.2.L, f.2.U)
  | _, [], _, _, h => nomatch h
  | _, g :: F, hn, f, h => by
      rw [claims_cons]
      have hn' : fkey g ∉ F.map fkey ∧ (F.map fkey).Nodup := List.nodup_cons.mp hn
      cases h with
      | head => rw [if_pos ⟨rfl, rfl⟩]
      | tail _ h' =>
          split
          · rename_i hc
            exfalso
            apply hn'.1
            have e : fkey g = fkey f := by
              show (g.1, g.2.A) = (f.1, f.2.A)
              rw [fieldPath_inj hc.1, hc.2]
            rw [e]
            exact List.mem_map_of_mem h'
          · exact claims_of_mem F hn'.2 f h'

/-- A claim is the declaration of some member of the list, at its key. -/
theorem claims_some_mem : ∀ {s : Sig} (F : List (List Label × SDecl (s,x))) {l : Path (s,x)}
    {A : Label} {L U : Ty (s,x)}, claims F l A = some (L, U) →
    ∃ f, f ∈ F ∧ fieldPath (.var .here) f.1 = l ∧ f.2.A = A ∧ f.2.L = L ∧ f.2.U = U
  | _, [], _, _, _, _, h => nomatch h
  | _, g :: F, l, A, L, U, h => by
      rw [claims_cons] at h
      by_cases hc : fieldPath (.var .here) g.1 = l ∧ g.2.A = A
      · rw [if_pos hc] at h
        have hLU : (g.2.L, g.2.U) = (L, U) := Option.some.inj h
        exact ⟨g, List.mem_cons_self, hc.1, hc.2, congrArg Prod.fst hLU, congrArg Prod.snd hLU⟩
      · rw [if_neg hc] at h
        obtain ⟨f, hf, r⟩ := claims_some_mem F h
        exact ⟨f, List.mem_cons_of_mem _ hf, r⟩

/-! ## `Defs.get` on a list with distinct labels -/

theorem get_foldl_notin : ∀ {t : Sig} (L : List (Def t)) (acc : Defs t) (l : Label),
    l ∉ L.map Def.label → (L.foldl (fun ds d => Defs.cons ds d) acc).get l = acc.get l
  | _, [], _, _, _ => rfl
  | _, d :: L, acc, l, h => by
      have h1 : ¬ d.label = l := fun e => h (by rw [← e]; exact List.mem_cons_self)
      have h2 : l ∉ L.map Def.label := fun h' => h (List.mem_cons_of_mem _ h')
      show (L.foldl (fun ds d => Defs.cons ds d) (Defs.cons acc d)).get l = acc.get l
      rw [get_foldl_notin L (.cons acc d) l h2]
      show (if d.label = l then some d else acc.get l) = acc.get l
      rw [if_neg h1]

theorem get_foldl_mem : ∀ {t : Sig} (L : List (Def t)) (acc : Defs t),
    (L.map Def.label).Nodup → ∀ d, d ∈ L →
    (L.foldl (fun ds d => Defs.cons ds d) acc).get d.label = some d
  | _, [], _, _, _, h => nomatch h
  | _, d₀ :: L, acc, hn, d, h => by
      have hn' : d₀.label ∉ L.map Def.label ∧ (L.map Def.label).Nodup := List.nodup_cons.mp hn
      show (L.foldl (fun ds d => Defs.cons ds d) (Defs.cons acc d₀)).get d.label = some d
      cases h with
      | head =>
          rw [get_foldl_notin L _ _ hn'.1]
          show (if d₀.label = d₀.label then some d₀ else acc.get d₀.label) = some d₀
          rw [if_pos rfl]
      | tail _ h' => exact get_foldl_mem L _ hn'.2 d h'

theorem get_toDefs {t : Sig} {L : List (Def t)} (hn : (L.map Def.label).Nodup) {d : Def t}
    (h : d ∈ L) : (toDefs L).get d.label = some d := get_foldl_mem L .nil hn d h

/-! ## The left-nested intersection -/

def foldProjAcc {t : Sig} {G : Ctx t} {Δ : SCl t} : (Ds : List (Dec t)) → (T₀ : Ty t) →
    SSub G Δ (Ds.foldl (fun T D => Ty.and T (.rcd D)) T₀) T₀
  | [], _ => .subtyp_refl
  | D :: Ds, T₀ => .subtyp_trans (foldProjAcc Ds (.and T₀ (.rcd D))) .subtyp_and11

def foldProjMem {t : Sig} {G : Ctx t} {Δ : SCl t} : (Ds : List (Dec t)) → (T₀ : Ty t) →
    (D : Dec t) → D ∈ Ds → SSub G Δ (Ds.foldl (fun T D => Ty.and T (.rcd D)) T₀) (.rcd D)
  | [], _, _, h => nomatch h
  | D₁ :: Ds, T₀, D, h =>
      if e : D = D₁ then
        .subtyp_trans (foldProjAcc Ds (.and T₀ (.rcd D₁))) (e ▸ .subtyp_and12)
      else
        foldProjMem Ds (.and T₀ (.rcd D₁)) D (by
          cases h with
          | head => exact absurd rfl e
          | tail _ h' => exact h')

/-- The precise body is a subtype of each precise declaration. -/
def andLProj {t : Sig} {G : Ctx t} {Δ : SCl t} : (Ds : List (Dec t)) → (D : Dec t) → D ∈ Ds →
    SSub G Δ (andL Ds) (.rcd D)
  | [], _, h => nomatch h
  | D₁ :: Ds, D, h =>
      if e : D = D₁ then
        e ▸ (foldProjAcc Ds (.rcd D₁) : SSub G Δ (andL (D₁ :: Ds)) (.rcd D₁))
      else
        foldProjMem Ds (.rcd D₁) D (by
          cases h with
          | head => exact absurd rfl e
          | tail _ h' => exact h')

/-- A family over the members of `a₀ :: l`. -/
def memFam {α : Type} [DecidableEq α] {X : α → Type} {a₀ : α} {l : List α} (f₀ : X a₀)
    (ft : ∀ a, a ∈ l → X a) : ∀ a, a ∈ a₀ :: l → X a :=
  fun a h =>
    if e : a = a₀ then e ▸ f₀
    else ft a (by
      cases h with
      | head => exact absurd rfl e
      | tail _ h' => exact h')

/-! ## The erasure of a sealing -/

theorem inst_erase {s : Sig} (e : GDecl (s,x)) (p : Path s) :
    (e.inst p).erase = instDecl e.erase p := by
  show SDecl.mk e.A (e.V.substPath p).erase (e.L.substPath p).erase (e.U.substPath p).erase
    = SDecl.mk e.A (e.V.erase.substPath p) (e.L.erase.substPath p) (e.U.erase.substPath p)
  rw [GTy.erase_substPath, GTy.erase_substPath, GTy.erase_substPath]

mutual
theorem flat_erase : ∀ {s : Sig} (K : GTree s),
    (K.erase).flat = K.flat.map (fun f => (f.1, f.2.erase))
  | _, .node I kids => by
      show (I.map GDecl.erase).map (fun e => (([] : List Label), e))
          ++ STrees.flatWith (.var .here) (GTrees.erase kids)
        = (I.map (fun e => (([] : List Label), e)) ++ GTrees.flatWith (.var .here) kids).map
            (fun f => (f.1, f.2.erase))
      rw [List.map_append, flatWith_erase kids (.var .here), List.map_map, List.map_map]
      rfl
theorem flatWith_erase : ∀ {t : Sig} (ks : GTrees t) (p : Path t),
    STrees.flatWith p (GTrees.erase ks)
      = (GTrees.flatWith p ks).map (fun f => (f.1, f.2.erase))
  | _, .nil, _ => rfl
  | _, .cons ks b K, p => by
      show STrees.flatWith p (GTrees.erase ks)
          ++ (STree.flat (GTree.erase K)).map (fun f => (b :: f.1, instDecl f.2 (p.sel b)))
        = (GTrees.flatWith p ks
            ++ (GTree.flat K).map (fun f => (b :: f.1, GDecl.inst f.2 (p.sel b)))).map
              (fun f => (f.1, f.2.erase))
      rw [flatWith_erase ks p, flat_erase K, List.map_append, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro f _
      show (b :: f.1, instDecl f.2.erase (p.sel b)) = (b :: f.1, (GDecl.inst f.2 (p.sel b)).erase)
      rw [inst_erase]
end

theorem claims_erase : ∀ {s : Sig} (F : List (List Label × GDecl (s,x))) {p : Path (s,x)}
    {A : Label} {L U : GTy (s,x)}, ganch F p A = some (L, U) →
    claims (F.map (fun f => (f.1, f.2.erase))) p A = some (L.erase, U.erase)
  | _, [], _, _, _, _, h => nomatch h
  | _, f :: F, p, A, L, U, h => by
      have h' : (if fieldPath (.var .here) f.1 = p ∧ f.2.A = A then some (f.2.L, f.2.U)
          else ganch F p A) = some (L, U) := h
      show (if fieldPath (.var .here) f.1 = p ∧ f.2.A = A
          then some (f.2.L.erase, f.2.U.erase)
          else claims (F.map (fun f => (f.1, f.2.erase))) p A) = some (L.erase, U.erase)
      by_cases hc : fieldPath (.var .here) f.1 = p ∧ f.2.A = A
      · rw [if_pos hc] at h'
        rw [if_pos hc]
        have hLU : (f.2.L, f.2.U) = (L, U) := Option.some.inj h'
        cases hLU
        rfl
      · rw [if_neg hc] at h'
        rw [if_neg hc]
        exact claims_erase F h'

/-- **The claims of the erased sealing are the erased anchors of the sealing.** -/
theorem anch_erase {s : Sig} (K : GTree s) {p : Path (s,x)} {A : Label} {L U : GTy (s,x)}
    (h : K.anch p A = some (L, U)) : claims (K.erase).flat p A = some (L.erase, U.erase) := by
  rw [flat_erase]
  exact claims_erase _ h

end CovProof

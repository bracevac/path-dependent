import Coercions.FC.FCdot.FormAlgebra
import Coercions.FC.FCdot.ErasureMetatheory

/-!
# Canonical forms

Over a typed store `⊢ σ : Γ`, every closed piece of evidence typed in `Γ`
normalizes to typed data:

* `le_canon`: `Γ ⊢ e : S ≤ T` gives `σ ⊢ e ⇓[n] F` with `Γ ⊨ F : S ≤ T`;
* `eq_canon`: `Γ ⊢ φ : S ≡ T` gives `Γ.resolve S = Γ.resolve T`;
* `has_canon`: `Γ ⊢ h : x ∋ ℓ` gives `σ ⊢ x ; h ⇓ₕ[n] (x, ℓ)` and the object
  stored at `x` has field `ℓ`;
* `mor_canon`: a typed morphism has typed entries;
* `atom_canon`: `Γ ⊢ₐ a : S` gives a view `σ ⊢ a ⇓ᵥ[n] V` typed at every
  telescope `S` resolves to, and `S` does not resolve to `⊥`;
* `closedAtomForm_typed`: the chain of casts of a closed atom normalizes to
  a form typed from the root's type to the atom's type, at the root.

The proof is a structural induction on typing derivations.  Object coercions
are between opened telescopes, so nothing is ever re-normalized at an
instantiation: the `member` cases take an entry out of the atom's view.
Composed templates normalize their premise morphisms independently; their
interpretation then composes forms from the same existing receiver view.
The view of a cast atom is computed from the view *and the chain* of the
underlying atom (a bound entry of a view is a form typed from the root).
One atom conclusion carries both; `atom_canon` and `closedAtomForm_typed`
are its projections.

`closedAtomForm_typed` discharges the `FormsTyped` obligation of
`preservation` and the canonical-forms hypothesis of `erase_reflect`
(`preservation'`, `erase_reflect'`).
-/

namespace FCdot

section
variable {σ : Store s} {Γ : Ctx s}

/-! ## The precise view of a location -/

theorem eqForms_typed (hσ : ⊢ σ : Γ) (x : BVar s .var) {W₀ : Witnesses (s,x)}
    (hW : (σ.lookup x).witnesses = W₀) :
    ∀ W : Witnesses (s,x), Γ ⊨[x, σ] W.eqForms : W₀.eqEntriesOf .here W
  | .nil => by simp only [Witnesses.eqForms, Witnesses.eqEntriesOf]; exact .nil
  | .cons W ℓ T => by
      simp only [Witnesses.eqForms, Witnesses.eqEntriesOf]
      refine .eq (eqForms_typed hσ x hW W) ?_
      show Γ.resolve (x ∙ ℓ) = Γ.resolve ((W₀.get ℓ)⟦x⟧)
      have hd : Γ.lookupDef x ℓ = some ((W₀.get ℓ)⟦x⟧) := by
        rw [hσ.lookupDef x ℓ, hW]
      exact Ctx.resolve_sel_some hd

theorem hasForms_typed (x : BVar s .var) :
    ∀ (ls : List Label) (V : View s) (Tel : Telescope (s,x)),
      Γ ⊨[x, σ] V : Tel → (∀ ℓ ∈ ls, σ.HasField x ℓ) →
      Γ ⊨[x, σ] Fields.hasForms x V ls : Tel.hasEntries ls
  | [], V, Tel, hV, _ => hV
  | ℓ :: ls, V, Tel, hV, hF =>
      hasForms_typed x ls _ _ (.has hV (hF ℓ (by simp))) (fun ℓ' h => hF ℓ' (by simp [h]))

/-- The precise view of a location is typed at its type. -/
theorem precView_typed (hσ : ⊢ σ : Γ) (x : BVar s .var) : RootViewTyped Γ σ x := by
  show (∀ Tel : Telescope (s,x), Γ.resolve (Γ.lookupTy x) = μ Tel →
      Γ ⊨[x, σ] ((σ.lookup x).precView x) : Tel) ∧ Γ.resolve (Γ.lookupTy x) ≠ ⊥
  have hv := hσ.lookup x
  have hlit := hσ.lookup_isLiteral x
  cases hl : σ.lookup x with
  | lam S t =>
      rw [hl] at hv
      obtain ⟨T₀, hT, _⟩ := hv.lam_inv
      rw [hT]
      refine ⟨fun Tel h => ?_, by simp⟩
      simp at h
  | obj W F =>
      rw [hl] at hv
      obtain ⟨hT, _⟩ := hv.obj_inv
      rw [hT]
      refine ⟨fun Tel h => ?_, by simp⟩
      rw [Ctx.resolve_obj] at h
      obtain rfl := Ty.obj.inj h
      simp only [Value.precView, Telescope.ofLiteral, Witnesses.eqEntries]
      refine hasForms_typed x F.labels _ _ (eqForms_typed hσ x (by rw [hl]; rfl) W) ?_
      intro ℓ hℓ
      exact ⟨W, F, hl, Fields.get?_isSome_of_mem hℓ⟩
  | cast v e => rw [hl] at hlit; exact absurd hlit (by simp [Value.IsLiteral])

/-- Field presence recorded in the context is field presence in the store. -/
theorem Store.Typed.hasField (hσ : ⊢ σ : Γ) {x : BVar s .var} {Fs : List Label}
    {ℓ : Label} (hF : Γ.lookupFields x = some Fs) (hmem : ℓ ∈ Fs) : σ.HasField x ℓ := by
  rw [hσ.lookupFields x] at hF
  obtain rfl := Option.some.inj hF
  have hlit := hσ.lookup_isLiteral x
  cases hl : σ.lookup x with
  | lam S t => rw [hl] at hmem; simp [Value.fieldLabels] at hmem
  | obj W F =>
      rw [hl] at hmem
      exact ⟨W, F, hl, Fields.get?_isSome_of_mem (by simpa [Value.fieldLabels] using hmem)⟩
  | cast v e => rw [hl] at hlit; exact absurd hlit (by simp [Value.IsLiteral])

/-! ## Statements -/

def LeConcl (σ : Store s) (Γ : Ctx s) (e : LeCo s) (S T : Ty s) : Prop :=
  ∃ n F, σ ⊢ e ⇓[n] F ∧ Γ ⊨ F : S ≤ T

def EqConcl (Γ : Ctx s) (S T : Ty s) : Prop := Γ.resolve S = Γ.resolve T

def HasConcl (σ : Store s) (h : Has s) (x : BVar s .var) (ℓ : Label) : Prop :=
  ∃ n, σ ⊢ x ; h ⇓ₕ[n] (x, ℓ) ∧ σ.HasField x ℓ

def MorConcl (σ : Store s) (Γ : Ctx s) (src : Telescope (s,x)) (m : Morphism s) (Tel : Telescope (s,x)) :
    Prop :=
  ∃ n Es, σ ⊢ m ⇓ₘ[n] Es ∧ Γ ⊨ Es : src ⇒ Tel

def AtomConcl (σ : Store s) (Γ : Ctx s) (a : Atom s) (S : Ty s) : Prop :=
  ∃ n V, σ ⊢ a ⇓ᵥ[n] V ∧
    (∀ Tel : Telescope (s,x), Γ.resolve S = μ Tel → Γ ⊨[a.root, σ] V : Tel) ∧
    Γ.resolve S ≠ ⊥

/-- The mutually established atom invariant: its view, non-bottom shape,
and the typed chain from its root.  The computations may use different fuel. -/
def AtomCanonConcl (σ : Store s) (Γ : Ctx s) (a : Atom s) (S : Ty s) : Prop :=
  AtomConcl σ Γ a S ∧
    ∃ n F, σ ⊢ a ⇓ᶜ[n] F ∧ Γ ⊨[a.root] F : Γ.lookupTy a.root ≤ S

/-- The view of an atom, read at the shapes opened at its root: the same
statement, since opening and folding a telescope at the root is invisible to
a view. -/
theorem AtomConcl.opened {a : Atom s} {S : Ty s} (h : AtomConcl σ Γ a S) :
    ∃ n V, σ ⊢ a ⇓ᵥ[n] V ∧
      (∀ Tel : Telescope (s,x), Γ.resolveAt? (some a.root) S = μ Tel → Γ ⊨[a.root, σ] V : Tel) ∧
      Γ.resolveAt? (some a.root) S ≠ ⊥ := by
  obtain ⟨n, V, hV, hVt, hnb⟩ := h
  refine ⟨n, V, hV, fun Tel hT => ?_, fun hb => hnb (Ty.unfoldAt_eq_bot hb)⟩
  obtain ⟨Tel₀, h₀, rfl⟩ := Ty.unfoldAt_eq_obj hT
  exact ViewTyped_unfold (hVt Tel₀ h₀)

theorem AtomConcl.of_opened {a : Atom s} {S : Ty s} {n : Nat} {V : View s}
    (hV : σ ⊢ a ⇓ᵥ[n] V)
    (hVt : ∀ Tel : Telescope (s,x), Γ.resolveAt? (some a.root) S = μ Tel → Γ ⊨[a.root, σ] V : Tel)
    (hnb : Γ.resolveAt? (some a.root) S ≠ ⊥) : AtomConcl σ Γ a S := by
  refine ⟨n, V, hV, fun Tel h => ?_, fun hb => hnb ?_⟩
  · exact ViewTyped_fold (hVt _ (by simp only [Ctx.resolveAt?_some, Ctx.resolveAt, h]; rfl))
  · simp only [Ctx.resolveAt?_some, Ctx.resolveAt, hb]; rfl

/-! ## Views through coercions -/

/-- The view of an atom through a coercion to an object type, from the view
and the chain of the atom and the normal form of the coercion. -/
theorem view_through_obj {a : Atom s} {S : Ty s} {Tel : Telescope (s,x)} {V : View s}
    {F C : Form s} {n₁ n₃ : Nat}
    (hroot : RootViewTyped Γ σ a.root)
    (hV : σ ⊢ a ⇓ᵥ[n₁] V)
    (hVt : ∀ Tel : Telescope (s,x), Γ.resolveAt? (some a.root) S = μ Tel → Γ ⊨[a.root, σ] V : Tel)
    (hnb : Γ.resolveAt? (some a.root) S ≠ ⊥)
    (hC : σ ⊢ a ⇓ᶜ[n₃] C)
    (hCt : Γ ⊨[a.root] C : Γ.lookupTy a.root ≤ S)
    (hFt : Γ ⊨ F : S ≤ μ Tel) :
    ∃ m V', viewThrough σ m F a = some V' ∧ Γ ⊨[a.root, σ] V' : Tel := by
  obtain ⟨m, V', hV', hVt', _⟩ :=
    viewThrough_typed hroot (hFt.atRoot _) (view_le (Nat.le_max_left n₁ n₃) hV)
      (closedAtomForm_le (Nat.le_max_right n₁ n₃) hC) hCt hVt hnb
  exact ⟨m, V', hV', ViewTyped_fold (hVt' _ (by simp))⟩

/-! ## Pairing the chains of two atoms -/

/-- The root of an atom under wrappers. -/
@[simp] theorem Atom.root_cast (a : Atom s) (e : LeCo s) : (Atom.cast a e).root = a.root := rfl
@[simp] theorem Atom.root_foldSelf (Tel : Telescope (s,x)) (a : Atom s) :
    (Atom.foldSelf Tel a).root = a.root := rfl
@[simp] theorem Atom.root_unfoldSelf (a : Atom s) : (Atom.unfoldSelf a).root = a.root := rfl
@[simp] theorem Atom.root_both (Tel₁ Tel₂ : Telescope (s,x)) (a b : Atom s) :
    (Atom.both Tel₁ Tel₂ a b).root = a.root := rfl

/-- Opening the self block at the root is invisible to `foldSelf`. -/
theorem Ctx.resolveAt_fold (Γ : Ctx s) (r : BVar s .var) (Tel : Telescope (s,x)) :
    Γ.resolveAt r (μ Tel) = Γ.resolveAt r (μ ((Tel⟦r⟧)↑)) := by
  show Γ.resolveAt? (some r) (μ Tel) = Γ.resolveAt? (some r) (μ ((Tel⟦r⟧)↑))
  rw [Ctx.resolveAt?_obj, Ctx.resolveAt?_obj, ← Telescope.openAt?_some,
    Telescope.openAt?_idem]

/-- Pairing the chains of casts of two atoms at the same root. -/
theorem ChainTyped.pair {r : BVar s .var} {F G : Form s} {S : Ty s} {Tel₁ Tel₂ : Telescope (s,x)}
    (hF : Γ ⊨[r] F : S ≤ μ Tel₁) (hG : Γ ⊨[r] G : S ≤ μ Tel₂) :
    ∃ H, Form.pair Tel₁ Tel₂ F G = some H ∧ Γ ⊨[r] H : S ≤ μ (Tel₁ ++ Tel₂) := by
  have hI : ∀ Tel : Telescope (s,x), Tel.identityEntries = ((Tel⟦r⟧)↑).identityEntries := by
    intro Tel
    rw [show ((Tel⟦r⟧)↑ : Telescope (s,x)) = Tel.rename ((Rename.subst r).comp Rename.succ) by
      simp [Telescope.substVar, Telescope.weaken, Telescope.rename_comp]]
    exact (Telescope.identityEntries_rename Tel _).symm
  have hop : ∀ Tel : Telescope (s,x),
      Γ.resolveAt? (some r) (μ ((Tel⟦r⟧)↑)) = μ ((Tel⟦r⟧)↑) := by
    intro Tel
    simp [Ctx.resolveAt?_obj]
  have hF' : Γ ⊨[r] F : S ≤ μ ((Tel₁⟦r⟧)↑) := ChainTyped.tgtRes (Ctx.resolveAt_fold Γ r Tel₁) hF
  have hG' : Γ ⊨[r] G : S ≤ μ ((Tel₂⟦r⟧)↑) := ChainTyped.tgtRes (Ctx.resolveAt_fold Γ r Tel₂) hG
  obtain ⟨H, hH, hHt⟩ :=
    Form.pair_typed hF' hG' (hop Tel₁) (hop Tel₂) (hI Tel₁) (hI Tel₂)
  refine ⟨H, hH, ChainTyped.tgtRes ?_ hHt⟩
  show Γ.resolveAt? (some r) _ = Γ.resolveAt? (some r) _
  simp [Ctx.resolveAt?_obj, Telescope.openAt?_append]

/-! ## Canonical forms -/

variable (hσ : ⊢ σ : Γ)
include hσ

set_option linter.unusedSectionVars false in
mutual

theorem le_canon {e : LeCo s} {S T : Ty s} (h : Γ ⊢ e : S ≤ T) : LeConcl σ Γ e S T := by
  match h with
  | .refl => exact ⟨1, _, rfl, .id rfl⟩
  | .top => exact ⟨1, _, rfl, .top (by simp)⟩
  | .bot => exact ⟨1, _, rfl, .bot (by simp)⟩
  | .eqToLe hφ => exact ⟨1, _, rfl, .id (eq_canon hφ)⟩
  | .pi hd hc => exact ⟨1, _, rfl, .pi (by simp) (by simp) hd hc⟩
  | .obj hm =>
      obtain ⟨n, Es, hEs, hT⟩ := mor_canon hm
      exact ⟨n + 1, .obj Es, by simp [hnf, hEs], .obj (by simp) (by simp) hT⟩
  | .bound hAt => exact ⟨1, _, rfl, .bnd (by simp) hAt (.id rfl)⟩
  | .intoBnd he =>
      obtain ⟨n, F, hF, hFt⟩ := le_canon he
      exact ⟨n + 1, .into (.nil ▹ .bnd F), by simp [hnf, hF],
        .into (by simp) (.cons .nil hFt)⟩
  | .pair he hf =>
      obtain ⟨n₁, F, hF, hFt⟩ := le_canon he
      obtain ⟨n₂, G, hG, hGt⟩ := le_canon hf
      obtain ⟨H, hH, hHt⟩ := Form.pair_typed hFt hGt (by simp) (by simp) rfl rfl
      refine ⟨max n₁ n₂ + 1, H, ?_, hHt⟩
      simp [hnf, hnf_le (Nat.le_max_left n₁ n₂) hF, hnf_le (Nat.le_max_right n₁ n₂) hG, hH]
  | .trans he hf =>
      obtain ⟨n₁, F, hF, hFt⟩ := le_canon he
      obtain ⟨n₂, G, hG, hGt⟩ := le_canon hf
      obtain ⟨H, hH, hHt⟩ := Form.combine_typed hFt hGt
      refine ⟨max n₁ n₂ + 1, H, ?_, hHt⟩
      simp [hnf, hnf_le (Nat.le_max_left n₁ n₂) hF, hnf_le (Nat.le_max_right n₁ n₂) hG, hH]
  | .member (a := a) ha he hAt =>
      obtain ⟨haV, n₃, C, hC, hCt⟩ := atom_canon_all ha
      obtain ⟨n₁, V, hV, hVt, hnb⟩ := haV.opened
      obtain ⟨n₂, F, hF, hFt⟩ := le_canon he
      obtain ⟨m, V', hV', hVt'⟩ :=
        view_through_obj (precView_typed hσ a.root) hV hVt hnb hC hCt hFt
      obtain ⟨G, hG, hGt⟩ := hVt'.le_entry hAt
      refine ⟨max n₂ m + 1, G, ?_, hGt⟩
      simp [hnf, hnf_le (Nat.le_max_left n₂ m) hF,
        viewThrough_le (Nat.le_max_right n₂ m) hV', hG.get?]

theorem eq_canon {φ : EqCo s} {S T : Ty s} (h : Γ ⊢ φ : S ≡ T) : EqConcl Γ S T := by
  match h with
  | .refl => rfl
  | .symm h' => exact (eq_canon h').symm
  | .trans h₁ h₂ => exact (eq_canon h₁).trans (eq_canon h₂)
  | .def hdef => exact Ctx.resolve_sel_some hdef
  | .member (a := a) ha he hAt =>
      obtain ⟨haV, n₃, C, hC, hCt⟩ := atom_canon_all ha
      obtain ⟨n₁, V, hV, hVt, hnb⟩ := haV.opened
      obtain ⟨n₂, F, hF, hFt⟩ := le_canon he
      obtain ⟨m, V', hV', hVt'⟩ :=
        view_through_obj (precView_typed hσ a.root) hV hVt hnb hC hCt hFt
      exact (hVt'.eq_entry hAt).2

theorem has_canon {hh : Has s} {x : BVar s .var} {ℓ : Label} (h : Γ ⊢ hh : x ∋ ℓ) :
    HasConcl σ hh x ℓ := by
  match h with
  | .field hF hmem => exact ⟨1, rfl, hσ.hasField hF hmem⟩
  | .member (a := a) ha he hAt =>
      obtain ⟨haV, n₃, C, hC, hCt⟩ := atom_canon_all ha
      obtain ⟨n₁, V, hV, hVt, hnb⟩ := haV.opened
      obtain ⟨n₂, F, hF, hFt⟩ := le_canon he
      obtain ⟨m, V', hV', hVt'⟩ :=
        view_through_obj (precView_typed hσ a.root) hV hVt hnb hC hCt hFt
      obtain ⟨hq, hHF⟩ := hVt'.has_entry hAt
      refine ⟨max n₂ m + 1, ?_, hHF⟩
      simp [hasView, hnf_le (Nat.le_max_left n₂ m) hF,
        viewThrough_le (Nat.le_max_right n₂ m) hV', hq.get?]

theorem mor_canon {src : Telescope (s,x)} {m : Morphism s} {Tel : Telescope (s,x)}
    (h : Γ ⊢ m : src ⇒ Tel) : MorConcl σ Γ src m Tel := by
  match h with
  | .nil => exact ⟨1, .nil, rfl, .nil⟩
  | .le hm hAt hpre hpost =>
      obtain ⟨n₁, Es, hEs, hT⟩ := mor_canon hm
      obtain ⟨n₂, F, hF, hFt⟩ := side_canon hpre
      obtain ⟨n₃, G, hG, hGt⟩ := side_canon hpost
      refine ⟨max n₁ (max n₂ n₃) + 1, Es ▹ .le F (.le _) G, ?_, .le hT (.le hAt) hFt hGt⟩
      simp [entries, entries_le (Nat.le_max_left _ _) hEs,
        sideForm_le (Nat.le_trans (Nat.le_max_left n₂ n₃) (Nat.le_max_right n₁ _)) hF,
        sideForm_le (Nat.le_trans (Nat.le_max_right n₂ n₃) (Nat.le_max_right n₁ _)) hG]
  | .leEq hm hAt hpre hpost =>
      obtain ⟨n₁, Es, hEs, hT⟩ := mor_canon hm
      obtain ⟨n₂, F, hF, hFt⟩ := side_canon hpre
      obtain ⟨n₃, G, hG, hGt⟩ := side_canon hpost
      refine ⟨max n₁ (max n₂ n₃) + 1, Es ▹ .le F (.eq _) G, ?_, .le hT (.eq hAt) hFt hGt⟩
      simp [entries, entries_le (Nat.le_max_left _ _) hEs,
        sideForm_le (Nat.le_trans (Nat.le_max_left n₂ n₃) (Nat.le_max_right n₁ _)) hF,
        sideForm_le (Nat.le_trans (Nat.le_max_right n₂ n₃) (Nat.le_max_right n₁ _)) hG]
  | .leEqSym hm hAt hpre hpost =>
      obtain ⟨n₁, Es, hEs, hT⟩ := mor_canon hm
      obtain ⟨n₂, F, hF, hFt⟩ := side_canon hpre
      obtain ⟨n₃, G, hG, hGt⟩ := side_canon hpost
      refine ⟨max n₁ (max n₂ n₃) + 1, Es ▹ .le F (.eqSym _) G, ?_, .le hT (.eqSym hAt) hFt hGt⟩
      simp [entries, entries_le (Nat.le_max_left _ _) hEs,
        sideForm_le (Nat.le_trans (Nat.le_max_left n₂ n₃) (Nat.le_max_right n₁ _)) hF,
        sideForm_le (Nat.le_trans (Nat.le_max_right n₂ n₃) (Nat.le_max_right n₁ _)) hG]
  | .leTrans hm hp hq =>
      obtain ⟨n₁, Es, hEs, hT⟩ := mor_canon hm
      obtain ⟨n₂, Es₁, hEs₁, hT₁⟩ := mor_canon hp
      obtain ⟨n₃, Es₂, hEs₂, hT₂⟩ := mor_canon hq
      obtain ⟨E₁, L₁, rfl, hL₁, htL₁⟩ := hT₁.singleton_le
      obtain ⟨E₂, L₂, rfl, hL₂, htL₂⟩ := hT₂.singleton_le
      refine ⟨max n₁ (max n₂ n₃) + 1, Es ▹ .trans .id L₁ L₂ .id, ?_,
        .trans hT .id htL₁ htL₂ .id⟩
      simp [entries, entries_le (Nat.le_max_left _ _) hEs,
        entries_le (Nat.le_trans (Nat.le_max_left n₂ n₃) (Nat.le_max_right n₁ _)) hEs₁,
        entries_le (Nat.le_trans (Nat.le_max_right n₂ n₃) (Nat.le_max_right n₁ _)) hEs₂,
        hL₁, hL₂]
  | .eq hm hAt =>
      obtain ⟨n, Es, hEs, hT⟩ := mor_canon hm
      exact ⟨n + 1, Es ▹ .eq _ false, by simp [entries, hEs], .eq hT hAt⟩
  | .eqSym hm hAt =>
      obtain ⟨n, Es, hEs, hT⟩ := mor_canon hm
      exact ⟨n + 1, Es ▹ .eq _ true, by simp [entries, hEs], .eqSym hT hAt⟩
  | .has hm hAt =>
      obtain ⟨n, Es, hEs, hT⟩ := mor_canon hm
      exact ⟨n + 1, Es ▹ .has _, by simp [entries, hEs], .has hT hAt⟩
  | .bnd hm he =>
      obtain ⟨n₁, Es, hEs, hT⟩ := mor_canon hm
      obtain ⟨n₂, F, hF, hFt⟩ := le_canon he
      refine ⟨max n₁ n₂ + 1, Es ▹ .bnd F, ?_, .bnd hT hFt⟩
      simp [entries, entries_le (Nat.le_max_left n₁ n₂) hEs,
        hnf_le (Nat.le_max_right n₁ n₂) hF]

/-- A template side normalizes to a typed side form. -/
theorem side_canon {p : Side s} {X Y : Ty (s,x)} (h : Side.HasType Γ p X Y) :
    ∃ n F, sideForm σ n p = some F ∧ SideTyped Γ F X Y := by
  match h with
  | .none => exact ⟨1, .id, rfl, .id⟩
  | .some he =>
      obtain ⟨n, F, hF, hFt⟩ := le_canon he
      exact ⟨n + 1, F, by simp [sideForm, hF], .closed hFt⟩

/-- Views and root chains are obtained by one induction on atom typing. -/
theorem atom_canon_all {a : Atom s} {S : Ty s} (h : Γ ⊢ₐ a : S) :
    AtomCanonConcl σ Γ a S := by
  match h with
  | .var =>
      obtain ⟨hV, hnb⟩ := precView_typed hσ _
      exact ⟨⟨1, _, rfl, hV, hnb⟩, 1, .id, rfl, .id rfl⟩
  | .cast (a := a) (e := e) ha he =>
      obtain ⟨haV, n₃, C, hC, hCt⟩ := atom_canon_all ha
      obtain ⟨n₁, V, hV, hVt, hnb⟩ := haV.opened
      obtain ⟨n₂, F, hF, hFt⟩ := le_canon he
      obtain ⟨m, V', hV', hVt', hnb'⟩ :=
        viewThrough_typed (precView_typed hσ a.root) (hFt.atRoot _)
          (view_le (Nat.le_max_left n₁ n₃) hV)
          (closedAtomForm_le (Nat.le_max_right n₁ n₃) hC) hCt hVt hnb
      obtain ⟨H, hH, hHt⟩ := ChainTyped.combine hCt (hFt.atRoot _)
      refine ⟨AtomConcl.of_opened (n := max n₂ m + 1) (V := V') ?_ hVt' hnb',
        max n₃ n₂ + 1, H, ?_, hHt⟩
      · simp [view, hnf_le (Nat.le_max_left n₂ m) hF,
          viewThrough_le (Nat.le_max_right n₂ m) hV']
      · simp [closedAtomForm, closedAtomForm_le (Nat.le_max_left n₃ n₂) hC,
          hnf_le (Nat.le_max_right n₃ n₂) hF, hH]
  | .unfoldSelf (Tel := Tel) ha =>
      obtain ⟨⟨n₁, V, hV, hVt, _⟩, n₂, F, hF, hFt⟩ := atom_canon_all ha
      refine ⟨⟨n₁ + 1, V, by simp [view, hV], fun Tel' h => ?_, by simp⟩,
        n₂ + 1, F, by simp [closedAtomForm, hF], ?_⟩
      · rw [Ctx.resolve_obj] at h
        obtain rfl := Ty.obj.inj h
        exact ViewTyped_unfold (hVt _ (Ctx.resolve_obj _ _))
      · exact hFt.tgtRes (Ctx.resolveAt_fold Γ _ Tel)
  | .foldSelf (Tel := Tel) ha =>
      obtain ⟨⟨n₁, V, hV, hVt, _⟩, n₂, F, hF, hFt⟩ := atom_canon_all ha
      refine ⟨⟨n₁ + 1, V, by simp [view, hV], fun Tel' h => ?_, by simp⟩,
        n₂ + 1, F, by simp [closedAtomForm, hF], ?_⟩
      · rw [Ctx.resolve_obj] at h
        obtain rfl := Ty.obj.inj h
        exact ViewTyped_fold (hVt _ (Ctx.resolve_obj _ _))
      · exact hFt.tgtRes (Ctx.resolveAt_fold Γ _ Tel).symm
  | .both (Tel₁ := Tel₁) (Tel₂ := Tel₂) ha hb hroot =>
      obtain ⟨⟨n₁, V₁, hV₁, hVt₁, _⟩, m₁, F, hF, hFt⟩ := atom_canon_all ha
      obtain ⟨⟨n₂, V₂, hV₂, hVt₂, _⟩, m₂, G, hG, hGt⟩ := atom_canon_all hb
      rw [hroot] at hGt
      obtain ⟨H, hH, hHt⟩ := ChainTyped.pair hFt hGt
      refine ⟨⟨max n₁ n₂ + 1, V₁ ++ V₂, ?_, fun Tel' h => ?_, by simp⟩,
        max m₁ m₂ + 1, H, ?_, hHt⟩
      · simp [view, view_le (Nat.le_max_left n₁ n₂) hV₁,
          view_le (Nat.le_max_right n₁ n₂) hV₂]
      · rw [Ctx.resolve_obj] at h
        obtain rfl := Ty.obj.inj h
        have h₂ := hVt₂ _ (Ctx.resolve_obj _ _)
        rw [hroot] at h₂
        exact (hVt₁ _ (Ctx.resolve_obj _ _)).append h₂
      · simp [closedAtomForm, closedAtomForm_le (Nat.le_max_left m₁ m₂) hF,
          closedAtomForm_le (Nat.le_max_right m₁ m₂) hG, hH]

end

/-- The view and non-bottom shape of a closed typed atom. -/
theorem atom_canon {a : Atom s} {S : Ty s} (h : Γ ⊢ₐ a : S) : AtomConcl σ Γ a S :=
  (atom_canon_all hσ h).1

/-- The chain of casts of a closed atom normalizes to a form typed from the
root's type to the atom's type, at the root. -/
theorem closedAtomForm_typed {a : Atom s} {S : Ty s} (h : Γ ⊢ₐ a : S) :
    ∃ n F, σ ⊢ a ⇓ᶜ[n] F ∧ Γ ⊨[a.root] F : Γ.lookupTy a.root ≤ S :=
  (atom_canon_all hσ h).2

end

/-! ## Corollaries -/

section
variable {σ : Store s} {Γ : Ctx s}

/-- The type recorded for a location is a function or an object type. -/
theorem Store.Typed.lookupTy_shape (hσ : ⊢ σ : Γ) (x : BVar s .var) :
    (∃ S T, Γ.lookupTy x = Π(S) T) ∨ ∃ Tel, Γ.lookupTy x = μ Tel := by
  have hv := hσ.lookup x
  have hlit := hσ.lookup_isLiteral x
  cases hl : σ.lookup x with
  | lam S t =>
      rw [hl] at hv
      obtain ⟨T₀, hT, _⟩ := hv.lam_inv
      exact Or.inl ⟨_, _, hT⟩
  | obj W F =>
      rw [hl] at hv
      obtain ⟨hT, _⟩ := hv.obj_inv
      exact Or.inr ⟨_, hT⟩
  | cast v e => rw [hl] at hlit; exact absurd hlit (by simp [Value.IsLiteral])

/-- The head form of a function atom's casts is the identity or a `pi` form. -/
theorem closedAtomForm_pi (hσ : ⊢ σ : Γ) {a : Atom s} {S : Ty s} {T : Ty (s,x)}
    (h : Γ ⊢ₐ a : Π(S) T) :
    ∃ n F, σ ⊢ a ⇓ᶜ[n] F ∧ (F = .id ∨ ∃ d c, F = .pi d c) := by
  obtain ⟨n, F, hF, hFt⟩ := closedAtomForm_typed hσ h
  refine ⟨n, F, hF, ?_⟩
  cases hFt with
  | bot hb =>
      rcases hσ.lookupTy_shape a.root with ⟨S₀, T₀, hp⟩ | ⟨Tel, ho⟩
      · simp [hp] at hb
      · simp [ho] at hb
  | top ht => simp at ht
  | id _ => exact Or.inl rfl
  | pi _ _ _ _ => exact Or.inr ⟨_, _, rfl⟩
  | obj _ ho _ => simp at ho
  | into ho _ => simp at ho
  | bnd hS hAt _ =>
      obtain ⟨hrv, _⟩ := (precView_typed hσ a.root).opened
      obtain ⟨G, hG, _⟩ := (hrv _ hS).bnd_entry hAt
      exact absurd hG (Value.precView_noBnd a.root _ _ _)

/-- The canonical-forms obligation of preservation. -/
theorem Store.Typed.formsTyped (hσ : ⊢ σ : Γ) : FormsTyped σ Γ where
  pi := by
    intro a S T n d c S₀ T₀ ha hF hlk
    obtain ⟨n', F', hF', hFt⟩ := closedAtomForm_typed hσ ha
    have hd := closedAtomForm_det hF hF'
    have hFe : F' = .pi d c := hd.symm
    subst hFe
    cases hFt with
    | pi hS hT hd hc =>
        simp only [Ctx.resolveAt?_some, Ctx.resolveAt, hlk, Ctx.resolve_pi,
          Ty.unfoldAt_pi] at hS hT
        obtain ⟨rfl, rfl⟩ := Ty.pi.inj hS
        obtain ⟨rfl, rfl⟩ := Ty.pi.inj hT
        exact ⟨hd, hc⟩
  refl := by
    intro a S T n ha hF
    obtain ⟨n', F', hF', hFt⟩ := closedAtomForm_typed hσ ha
    have hFe : F' = .id := (closedAtomForm_det hF hF').symm
    subst hFe
    have hres : Γ.resolveAt a.root (Γ.lookupTy a.root) = Γ.resolveAt a.root (Π(S) T) := by
      cases hFt with | id h => exact h
    rcases hσ.lookupTy_shape a.root with ⟨S₀, T₀, hp⟩ | ⟨Tel, ho⟩
    · simp only [Ctx.resolveAt, hp, Ctx.resolve_pi, Ty.unfoldAt_pi] at hres
      obtain ⟨rfl, rfl⟩ := Ty.pi.inj hres
      exact hp
    · simp [Ctx.resolveAt, ho] at hres

/-- Preservation over typed states. -/
theorem preservation' {s s' : Sig} {st : State s} {st' : State s'} {U : Ty s}
    (hT : State.Typed st U) (step : Step st st') :
    ∃ ρ : Rename s s', State.Typed st' (U.rename ρ) :=
  preservation (fun _ hσ => hσ.formsTyped) hT step

/-- Backward simulation over typed stores. -/
theorem erase_reflect' {s s' : Sig} {st : State s} {Γ : Ctx s} {r : Runtime.State s'}
    (hσ : ⊢ st.σ : Γ) (hty : ∃ T, Γ ⊢ st.t : T)
    (h : Runtime.Step st.erase r) :
    ∃ st' : State s', Steps st st' ∧ st'.erase = r :=
  erase_reflect hσ (fun _ _ _ ha _ => closedAtomForm_pi hσ ha) hty h

end

end FCdot

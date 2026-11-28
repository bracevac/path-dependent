import SubstBoundary.Model
import SrcWeaken.Rename

/-!
# Soundness of source path typing and subtyping in a model (GDOT-32, new)

For the accepted judgments of `SealSource/Rules.lean`, unchanged.  A model and an environment
that **satisfy** a context and a claim environment make every derivable path typing and every
derivable subtyping true.  So a sequent that is false in one such model has no derivation.

* `Sat ρ G`: the value of every variable is in the denotation of its declared type, as
  `Ctx.lookup` gives it.  `sat_cons`, `sat_consSelf`: under a variable binder and a self binder.
* `SatCl ρ Δ`: every claim `l.A : L..U` of the environment is true: `⟦L⟧ ⊆ mem (ρ l) A ⊆ ⟦U⟧`.
  `satCl_cons`: under a new variable with given entries, when those are true; `satCl_lift`: with
  no entry.
* `npath_sound`, `nsub_sound`: **soundness of avoiding mode, for every rule** of `NPath` and
  `NSub`: variable, claim, fields, the two singleton rules, recursive types, intersection,
  subsumption; top, bottom, reflexivity, **transitivity**, intersections, fields, type members,
  **the two singleton replacements**, the two bounds, function types under their argument, and
  recursive types under their self.  The condition of the variable rule is not used: the model
  validates the unrestricted rule too.
* `sty_sound`, `ssub_sound`: **soundness of the ordinary judgment, for every rule that concludes
  the typing of a path and every rule of `SSub`**, the claim rule and `subtyp_mu` with its
  avoiding premise among them.  The rules of `STy` for other terms conclude no path typing.
* `lam_id_sound`: **an identity function** `λ(z : S). z` at a type `T`: a value whose only
  application results are its arguments is in the denotation of `T`.  By the two rules that type
  a function value: `ty_all_intro`, through the soundness of the typing of its body, and
  subsumption.

**Assumptions of the model.**  None beyond the structure: the three operations are arbitrary.
Soundness is for all scopes, contexts, claim environments, environments and types.  It does not
cover the typing of terms that are not paths, definitions, interface trees or justification
mode (for the last see `SubstBoundary/JSound.lean`).  It is a tool for non-derivability; it is
not a semantics of programs and it says nothing about evaluation.
-/

namespace SubstBoundary

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Repl)
open SealSource

section
variable {M : Model}

/-! ## Satisfaction -/

/-- **An environment satisfies a context**: every variable's value is in the denotation of its
declared type. -/
def Sat {s : Sig} (ρ : Env M s) (G : Ctx s) : Prop :=
  ∀ y : BVar s .var, den (G.lookup y) ρ (ρ y)

/-- **An environment satisfies a claim environment**: every claim is true. -/
def SatCl {s : Sig} (ρ : Env M s) (Δ : SCl s) : Prop :=
  ∀ (l : Path s) (A : Label) (L U : Ty s), Δ l A = some (L, U) →
    (∀ w, den L ρ w → M.mem (eval ρ l) A w) ∧ (∀ w, M.mem (eval ρ l) A w → den U ρ w)

theorem sat_cons {s : Sig} {ρ : Env M s} {G : Ctx s} (hG : Sat ρ G) {S : Ty s} {v : M.V}
    (hv : den S ρ v) : Sat (econs ρ v) (G.cons S) := by
  intro y
  cases y with
  | here => exact (den_weaken S ρ v v).mpr hv
  | there y => exact (den_weaken (G.lookup y) ρ v (ρ y)).mpr (hG y)

theorem sat_consSelf {s : Sig} {ρ : Env M s} {G : Ctx s} (hG : Sat ρ G) {T : Ty (s,x)} {v : M.V}
    (hv : den T (econs ρ v) v) : Sat (econs ρ v) (G.consSelf T) := by
  intro y
  cases y with
  | here => exact hv
  | there y => exact (den_weaken (G.lookup y) ρ v (ρ y)).mpr (hG y)

/-! ## Paths of the outer scope -/

/-- A path with an outer path is the weakening of it. -/
theorem unweaken_some {s : Sig} : ∀ (l : Path (s,x)) {l₀ : Path s}, unweaken l = some l₀ →
    l = l₀.weaken (k := .var)
  | .var .here, _, h => nomatch h
  | .var (.there _), _, h => by cases h; rfl
  | .sel p a, l₀, h => by
      have h' : (unweaken p).map (·.sel a) = some l₀ := h
      cases hp : unweaken p with
      | none => rw [hp] at h'; cases h'
      | some p₀ =>
          rw [hp] at h'
          cases h'
          rw [unweaken_some p hp]
          rfl

/-- A path with no outer path is rooted at the new variable. -/
theorem unweaken_none_root {s : Sig} : ∀ (l : Path (s,x)), unweaken l = none → l.root = .here
  | .var .here, _ => rfl
  | .var (.there _), h => nomatch h
  | .sel p a, h => by
      have h' : (unweaken p).map (·.sel a) = none := h
      cases hp : unweaken p with
      | none => exact unweaken_none_root p hp
      | some p₀ => rw [hp] at h'; cases h'

/-- **A claim environment under a new variable**: true when the old one is and the new entries
are. -/
theorem satCl_cons {s : Sig} {ρ : Env M s} {Δ : SCl s} (hΔ : SatCl ρ Δ) (v : M.V)
    (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    (hN : ∀ (l : Path (s,x)) (A : Label) (L U : Ty (s,x)), N l A = some (L, U) →
      (∀ w, den L (econs ρ v) w → M.mem (eval (econs ρ v) l) A w) ∧
        (∀ w, M.mem (eval (econs ρ v) l) A w → den U (econs ρ v) w)) :
    SatCl (econs ρ v) (Δ.cons N) := by
  intro l A L U h
  cases hu : unweaken l with
  | none =>
      rw [SrcWeaken.cons_at_new Δ N A hu] at h
      exact hN l A L U h
  | some l₀ =>
      rw [SrcWeaken.cons_at_old Δ N A hu] at h
      cases hc : Δ l₀ A with
      | none => rw [hc] at h; cases h
      | some b =>
          rw [hc] at h
          obtain ⟨L₀, U₀⟩ := b
          cases h
          have hl := unweaken_some l hu
          subst hl
          obtain ⟨h1, h2⟩ := hΔ l₀ A L₀ U₀ hc
          rw [eval_weaken]
          exact ⟨fun w hw => h1 w ((den_weaken L₀ ρ v w).mp hw),
            fun w hw => (den_weaken U₀ ρ v w).mpr (h2 w hw)⟩

/-- Under a new variable with no entry. -/
theorem satCl_lift {s : Sig} {ρ : Env M s} {Δ : SCl s} (hΔ : SatCl ρ Δ) (v : M.V) :
    SatCl (econs ρ v) Δ.lift :=
  satCl_cons hΔ v (fun _ _ => none) (fun _ _ _ _ h => nomatch h)

/-- No claim. -/
theorem satCl_empty {s : Sig} (ρ : Env M s) : SatCl ρ (SCl.empty (s := s)) :=
  fun _ _ _ _ h => nomatch h

/-! ## Soundness of avoiding mode -/

mutual
/-- **Soundness of path typing in avoiding mode.** -/
theorem npath_sound : ∀ {s : Sig} {G : Ctx s} {Δ : SCl s} {a : Av s} {p : Path s} {T : Ty s},
    NPath G Δ a p T → ∀ ρ : Env M s, Sat ρ G → SatCl ρ Δ → den T ρ (eval ρ p)
  | _, _, _, _, _, _, .var _ h, _, hG, _ => h ▸ hG _
  | _, _, _, _, _, _, .claim h, _, _, hΔ => hΔ _ _ _ _ h
  | _, _, _, _, _, _, .new_elim d, ρ, hG, hΔ => npath_sound d ρ hG hΔ
  | _, _, _, _, _, _, .rcd_intro d, ρ, hG, hΔ => npath_sound d ρ hG hΔ
  | _, _, _, _, _, _, .sngl d₁ d₂, ρ, hG, hΔ => by
      have e : eval ρ _ = eval ρ _ := npath_sound d₁ ρ hG hΔ
      rw [e]
      exact npath_sound d₂ ρ hG hΔ
  | _, _, _, _, _, _, .path_elim d₁ _, ρ, hG, hΔ =>
      congrArg (fun v => M.fld v _) (npath_sound d₁ ρ hG hΔ : eval ρ _ = eval ρ _)
  | _, _, _, _, _, _, .rec_intro d, ρ, hG, hΔ =>
      (den_substPath _ _ ρ _).mp (npath_sound d ρ hG hΔ)
  | _, _, _, _, _, _, .rec_elim d, ρ, hG, hΔ =>
      (den_substPath _ _ ρ _).mpr (npath_sound d ρ hG hΔ)
  | _, _, _, _, _, _, .and_intro d₁ d₂, ρ, hG, hΔ =>
      ⟨npath_sound d₁ ρ hG hΔ, npath_sound d₂ ρ hG hΔ⟩
  | _, _, _, _, _, _, .sub d₁ d₂, ρ, hG, hΔ => nsub_sound d₂ ρ hG hΔ _ (npath_sound d₁ ρ hG hΔ)
/-- **Soundness of subtyping in avoiding mode**: inclusion of denotations. -/
theorem nsub_sound : ∀ {s : Sig} {G : Ctx s} {Δ : SCl s} {a : Av s} {S U : Ty s},
    NSub G Δ a S U → ∀ ρ : Env M s, Sat ρ G → SatCl ρ Δ → ∀ v, den S ρ v → den U ρ v
  | _, _, _, _, _, _, .top, _, _, _, _, _ => trivial
  | _, _, _, _, _, _, .bot, _, _, _, _, h => nomatch h
  | _, _, _, _, _, _, .refl, _, _, _, _, h => h
  | _, _, _, _, _, _, .trans d₁ d₂, ρ, hG, hΔ, v, h =>
      nsub_sound d₂ ρ hG hΔ v (nsub_sound d₁ ρ hG hΔ v h)
  | _, _, _, _, _, _, .and11, _, _, _, _, h => h.1
  | _, _, _, _, _, _, .and12, _, _, _, _, h => h.2
  | _, _, _, _, _, _, .and2 d₁ d₂, ρ, hG, hΔ, v, h =>
      ⟨nsub_sound d₁ ρ hG hΔ v h, nsub_sound d₂ ρ hG hΔ v h⟩
  | _, _, _, _, _, _, .fld d, ρ, hG, hΔ, _, h => nsub_sound d ρ hG hΔ _ h
  | _, _, _, _, _, _, .typ d₁ d₂, ρ, hG, hΔ, _, h =>
      ⟨fun w hw => h.1 w (nsub_sound d₁ ρ hG hΔ w hw),
        fun w hw => nsub_sound d₂ ρ hG hΔ w (h.2 w hw)⟩
  | _, _, _, _, _, _, .sngl_pq dp _ r, ρ, hG, hΔ, v, h =>
      (den_repl r ρ (npath_sound dp ρ hG hΔ) v).mp h
  | _, _, _, _, _, _, .sngl_qp dp _ r, ρ, hG, hΔ, v, h =>
      (den_repl r ρ (Eq.symm (npath_sound dp ρ hG hΔ)) v).mp h
  | _, _, _, _, _, _, .sel2 d, ρ, hG, hΔ, v, h => (npath_sound d ρ hG hΔ).1 v h
  | _, _, _, _, _, _, .sel1 d, ρ, hG, hΔ, v, h => (npath_sound d ρ hG hΔ).2 v h
  | _, _, _, _, _, _, .all d₁ d₂, ρ, hG, hΔ, _, h => fun a r ha happ =>
      nsub_sound d₂ (econs ρ a) (sat_cons hG ha) (satCl_lift hΔ a) r
        (h a r (nsub_sound d₁ ρ hG hΔ a ha) happ)
  | _, _, _, _, _, _, .mu d, ρ, hG, hΔ, v, h =>
      nsub_sound d (econs ρ v) (sat_consSelf hG h) (satCl_lift hΔ v) v h
end

/-! ## Soundness of the ordinary judgment -/

mutual
/-- **Soundness of the typing of a path**, for every rule of `STy` that concludes one. -/
theorem sty_sound : ∀ {s : Sig} {G : Ctx s} {Δ : SCl s} {e : Tm s} {T : Ty s},
    STy G Δ e T → ∀ p : Path s, e = .path p → ∀ ρ : Env M s, Sat ρ G → SatCl ρ Δ →
      den T ρ (eval ρ p)
  | _, _, _, _, _, .ty_var h, _, rfl, _, hG, _ => h ▸ hG _
  | _, _, _, _, _, .ty_all_intro _, _, he, _, _, _ => nomatch he
  | _, _, _, _, _, .ty_all_elim _ _, _, he, _, _, _ => nomatch he
  | _, _, _, _, _, .ty_new_intro _, _, he, _, _, _ => nomatch he
  | _, _, _, _, _, .ty_new_elim d, _, rfl, ρ, hG, hΔ => sty_sound d _ rfl ρ hG hΔ
  | _, _, _, _, _, .ty_rcd_intro d, _, rfl, ρ, hG, hΔ => sty_sound d _ rfl ρ hG hΔ
  | _, _, _, _, _, .ty_let _ _, _, he, _, _, _ => nomatch he
  | _, _, _, _, _, .ty_sngl d₁ d₂, _, rfl, ρ, hG, hΔ => by
      have e : eval ρ _ = eval ρ _ := sty_sound d₁ _ rfl ρ hG hΔ
      rw [e]
      exact sty_sound d₂ _ rfl ρ hG hΔ
  | _, _, _, _, _, .ty_path_elim d₁ _, _, rfl, ρ, hG, hΔ =>
      congrArg (fun v => M.fld v _) (sty_sound d₁ _ rfl ρ hG hΔ : eval ρ _ = eval ρ _)
  | _, _, _, _, _, .ty_rec_intro d, _, rfl, ρ, hG, hΔ =>
      (den_substPath _ _ ρ _).mp (sty_sound d _ rfl ρ hG hΔ)
  | _, _, _, _, _, .ty_rec_elim d, _, rfl, ρ, hG, hΔ =>
      (den_substPath _ _ ρ _).mpr (sty_sound d _ rfl ρ hG hΔ)
  | _, _, _, _, _, .ty_and_intro d₁ d₂, _, rfl, ρ, hG, hΔ =>
      ⟨sty_sound d₁ _ rfl ρ hG hΔ, sty_sound d₂ _ rfl ρ hG hΔ⟩
  | _, _, _, _, _, .ty_sub d₁ d₂, p, he, ρ, hG, hΔ =>
      ssub_sound d₂ ρ hG hΔ _ (sty_sound d₁ p he ρ hG hΔ)
  | _, _, _, _, _, .ty_claim h, _, rfl, _, _, hΔ => hΔ _ _ _ _ h
  | _, _, _, _, _, .ty_let_tree _ _ _ _, _, he, _, _, _ => nomatch he
  | _, _, _, _, _, .ty_new_pub _ _ _ _, _, he, _, _, _ => nomatch he
/-- **Soundness of subtyping**: inclusion of denotations, for every rule of `SSub`. -/
theorem ssub_sound : ∀ {s : Sig} {G : Ctx s} {Δ : SCl s} {S U : Ty s},
    SSub G Δ S U → ∀ ρ : Env M s, Sat ρ G → SatCl ρ Δ → ∀ v, den S ρ v → den U ρ v
  | _, _, _, _, _, .subtyp_top, _, _, _, _, _ => trivial
  | _, _, _, _, _, .subtyp_bot, _, _, _, _, h => nomatch h
  | _, _, _, _, _, .subtyp_refl, _, _, _, _, h => h
  | _, _, _, _, _, .subtyp_trans d₁ d₂, ρ, hG, hΔ, v, h =>
      ssub_sound d₂ ρ hG hΔ v (ssub_sound d₁ ρ hG hΔ v h)
  | _, _, _, _, _, .subtyp_and11, _, _, _, _, h => h.1
  | _, _, _, _, _, .subtyp_and12, _, _, _, _, h => h.2
  | _, _, _, _, _, .subtyp_and2 d₁ d₂, ρ, hG, hΔ, v, h =>
      ⟨ssub_sound d₁ ρ hG hΔ v h, ssub_sound d₂ ρ hG hΔ v h⟩
  | _, _, _, _, _, .subtyp_fld d, ρ, hG, hΔ, _, h => ssub_sound d ρ hG hΔ _ h
  | _, _, _, _, _, .subtyp_typ d₁ d₂, ρ, hG, hΔ, _, h =>
      ⟨fun w hw => h.1 w (ssub_sound d₁ ρ hG hΔ w hw),
        fun w hw => ssub_sound d₂ ρ hG hΔ w (h.2 w hw)⟩
  | _, _, _, _, _, .subtyp_sngl_pq dp _ r, ρ, hG, hΔ, v, h =>
      (den_repl r ρ (sty_sound dp _ rfl ρ hG hΔ) v).mp h
  | _, _, _, _, _, .subtyp_sngl_qp dp _ r, ρ, hG, hΔ, v, h =>
      (den_repl r ρ (Eq.symm (sty_sound dp _ rfl ρ hG hΔ)) v).mp h
  | _, _, _, _, _, .subtyp_sel2 d, ρ, hG, hΔ, v, h => (sty_sound d _ rfl ρ hG hΔ).1 v h
  | _, _, _, _, _, .subtyp_sel1 d, ρ, hG, hΔ, v, h => (sty_sound d _ rfl ρ hG hΔ).2 v h
  | _, _, _, _, _, .subtyp_all d₁ d₂, ρ, hG, hΔ, _, h => fun a r ha happ =>
      ssub_sound d₂ (econs ρ a) (sat_cons hG ha) (satCl_lift hΔ a) r
        (h a r (ssub_sound d₁ ρ hG hΔ a ha) happ)
  | _, _, _, _, _, .subtyp_mu d, ρ, hG, hΔ, v, h =>
      nsub_sound d (econs ρ v) (sat_consSelf hG h) (satCl_lift hΔ v) v h
end

/-! ## An identity function -/

/-- **An identity function at a type**: a value `i` whose application results are its arguments
is in the denotation of every type of `λ(z : S). z`. -/
theorem lam_id_sound (i : M.V) (hi : ∀ a r, M.app i a r → r = a) :
    ∀ {s : Sig} {G : Ctx s} {Δ : SCl s} {e : Tm s} {T : Ty s}, STy G Δ e T →
      ∀ S : Ty s, e = .val (.lam S (.path (.var .here))) →
      ∀ ρ : Env M s, Sat ρ G → SatCl ρ Δ → den T ρ i
  | _, _, _, _, _, .ty_var _, _, he, _, _, _ => nomatch he
  | _, _, _, _, _, .ty_all_intro d, _, rfl, ρ, hG, hΔ => fun a r ha happ => by
      rw [hi a r happ]
      exact sty_sound d (.var .here) rfl (econs ρ a) (sat_cons hG ha) (satCl_lift hΔ a)
  | _, _, _, _, _, .ty_all_elim _ _, _, he, _, _, _ => nomatch he
  | _, _, _, _, _, .ty_new_intro _, _, he, _, _, _ => nomatch he
  | _, _, _, _, _, .ty_new_elim _, _, he, _, _, _ => nomatch he
  | _, _, _, _, _, .ty_rcd_intro _, _, he, _, _, _ => nomatch he
  | _, _, _, _, _, .ty_let _ _, _, he, _, _, _ => nomatch he
  | _, _, _, _, _, .ty_sngl _ _, _, he, _, _, _ => nomatch he
  | _, _, _, _, _, .ty_path_elim _ _, _, he, _, _, _ => nomatch he
  | _, _, _, _, _, .ty_rec_intro _, _, he, _, _, _ => nomatch he
  | _, _, _, _, _, .ty_rec_elim _, _, he, _, _, _ => nomatch he
  | _, _, _, _, _, .ty_and_intro _ _, _, he, _, _, _ => nomatch he
  | _, _, _, _, _, .ty_sub d₁ d₂, S, he, ρ, hG, hΔ =>
      ssub_sound d₂ ρ hG hΔ i (lam_id_sound i hi d₁ S he ρ hG hΔ)
  | _, _, _, _, _, .ty_claim _, _, he, _, _, _ => nomatch he
  | _, _, _, _, _, .ty_let_tree _ _ _ _, _, he, _, _, _ => nomatch he
  | _, _, _, _, _, .ty_new_pub _ _ _ _, _, he, _, _, _ => nomatch he

end

end SubstBoundary

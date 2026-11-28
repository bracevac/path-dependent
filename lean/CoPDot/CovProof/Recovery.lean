import Coverage

/-!
# Recovery: `R1`, `R2`, `R2₀` (GDOT-68, new)

Proofs of three frozen contracts of `Coverage/Contracts.lean`.  They are about syntax alone.

* `r1 : R1`.  Every term with no `skip` is related by `Tr` to some term: by recursion on the
  term, with the annotation `⊤` at every function and literal.
* `r2 : R2`.  If `e ⇝ t` then `back t ≈ e↓`: by recursion on the derivation of `Tr`.  The
  cases of an application and of a projection are `back_App` and `back_Proj`: where the image
  names a part by a `let`, the readback differs from the application by one of the four naming
  equations.  They use `np_back` (the readback of a term that is not a path is not a path
  term) and `back_rename` (the readback commutes with renaming, so with weakening).
* `r2₀ : R2₀`.  For a source with no later inside a type-definition body, `e↓ = e`
  (`down_plain`, from `embed_erase`).
-/

namespace CovProof

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage

theorem and_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

/-! ## R1 -/

mutual
theorem r1Tm : ∀ {s : Sig} (e : GTm s), e.noSkip = true → ∃ t : Tm s, Tr e t
  | _, .tv v, h => r1Vl v (by simpa only [GTm.noSkip] using h)
  | _, .app e₁ e₂, h => by
      have h' := and_split (by simpa only [GTm.noSkip] using h)
      obtain ⟨t₁, h₁⟩ := r1Tm e₁ h'.1
      obtain ⟨t₂, h₂⟩ := r1Tm e₂ h'.2
      exact ⟨_, .app h₁ h₂⟩
  | _, .proj e a, h => by
      obtain ⟨t, ht⟩ := r1Tm e (by simpa only [GTm.noSkip] using h)
      exact ⟨_, .proj ht⟩
  | _, .skip e, h => by
      simp only [GTm.noSkip] at h
      cases h
theorem r1Vl : ∀ {s : Sig} (v : GVl s), v.noSkip = true → ∃ t : Tm s, Tr (.tv v) t
  | _, .var x, _ => ⟨.path (.var x), Tr.path (p := .var x)⟩
  | _, .abs e, h => by
      obtain ⟨t, ht⟩ := r1Tm e (by simpa only [GVl.noSkip] using h)
      exact ⟨.val (.lam .top t), .lam ht⟩
  | _, .obj ds, h => by
      obtain ⟨L, hL⟩ := r1Ds ds (by simpa only [GVl.noSkip] using h)
      exact ⟨.val (.new .top (toDefs L)), .obj hL⟩
theorem r1Dm : ∀ {s : Sig} (l : Label) (d : GDm s), d.noSkip = true → ∃ d' : Def s, TrD l d d'
  | _, _, .tysyn _, _ => ⟨_, .tysyn⟩
  | _, l, .fn e, h => by
      obtain ⟨t, ht⟩ := r1Tm e (by simpa only [GDm.noSkip] using h)
      exact ⟨.trm l (.defv (.lam .top t)), .fn ht⟩
  | _, l, .ob ds, h => by
      obtain ⟨L, hL⟩ := r1Ds ds (by simpa only [GDm.noSkip] using h)
      exact ⟨.trm l (.defv (.new .top (toDefs L))), .ob hL⟩
  | _, _, .pt _, _ => ⟨_, .pt⟩
theorem r1Ds : ∀ {s : Sig} (ds : GDms s), ds.noSkip = true → ∃ L : List (Def s), TrDs ds L
  | _, .nil, _ => ⟨[], .nil⟩
  | _, .cons l d ds, h => by
      have h' := and_split (by simpa only [GDms.noSkip] using h)
      obtain ⟨d', hd⟩ := r1Dm l d h'.1
      obtain ⟨L, hL⟩ := r1Ds ds h'.2
      exact ⟨d' :: L, .cons hd hL⟩
end

/-- **R1.** -/
theorem r1 : R1 := fun e h => r1Tm e h

/-! ## Paths as terms -/

theorem down_path2tm : ∀ {s : Sig} (p : Path s), (path2tm p).down = path2tm p
  | _, .var _ => rfl
  | _, .sel p l => by
      show GTm.proj (path2tm p).down l = GTm.proj (path2tm p) l
      rw [down_path2tm p]

theorem eraseSkip_path2tm : ∀ {s : Sig} (p : Path s), (path2tm p).eraseSkip = path2tm p
  | _, .var _ => rfl
  | _, .sel p l => by
      show GTm.proj (path2tm p).eraseSkip l = GTm.proj (path2tm p) l
      rw [eraseSkip_path2tm p]

theorem path2tm_rename : ∀ {s₁ s₂ : Sig} (p : Path s₁) (ρ : Rename s₁ s₂),
    (path2tm p).rename ρ = path2tm (p.rename ρ)
  | _, _, .var _, _ => rfl
  | _, _, .sel p l, ρ => by
      show GTm.proj ((path2tm p).rename ρ) l = GTm.proj (path2tm (p.rename ρ)) l
      rw [path2tm_rename p ρ]

/-- A term of the pinned syntax that is not a path. -/
def NotPath (t : Tm s) : Prop := ∀ q : Path s, t ≠ .path q

theorem path_or_np (t : Tm s) : (∃ p, t = .path p) ∨ NotPath t := by
  cases t with
  | path p => exact .inl ⟨p, rfl⟩
  | val v => exact .inr (fun q h => by cases h)
  | app p q => exact .inr (fun q h => by cases h)
  | lett t u => exact .inr (fun q h => by cases h)

theorem not_path_app (e₁ e₂ : GTm s) : ¬ IsPathTm (.app e₁ e₂) := by
  rintro ⟨p, h⟩
  cases p <;> cases h

theorem not_path_abs (e : GTm (s,x)) : ¬ IsPathTm (.tv (.abs e)) := by
  rintro ⟨p, h⟩
  cases p <;> cases h

theorem not_path_obj (ds : GDms (s,x)) : ¬ IsPathTm (.tv (.obj ds)) := by
  rintro ⟨p, h⟩
  cases p <;> cases h

/-- The readback of a term that is not a path is not a path term. -/
theorem np_back {t : Tm s} (h : NotPath t) : ¬ IsPathTm (back t) := by
  cases t with
  | path p => exact absurd rfl (h p)
  | app p q => exact not_path_app _ _
  | lett t u => exact not_path_app _ _
  | val v =>
      cases v with
      | lam T t => exact not_path_abs _
      | new T ds => exact not_path_obj _

/-! ## The readback commutes with renaming -/

mutual
theorem embed_rename : ∀ {s₁ s₂ : Sig} (T : Ty s₁) (ρ : Rename s₁ s₂),
    embed (T.rename ρ) = (embed T).rename ρ
  | _, _, .top, _ => rfl
  | _, _, .bot, _ => rfl
  | _, _, .rcd D, ρ => by
      simp only [Ty.rename, RuleAudit.embed, GTy.rename, embedDec_rename D ρ]
  | _, _, .and T U, ρ => by
      simp only [Ty.rename, RuleAudit.embed, GTy.rename, embed_rename T ρ, embed_rename U ρ]
  | _, _, .sel _ _, _ => rfl
  | _, _, .mu T, ρ => by
      simp only [Ty.rename, RuleAudit.embed, GTy.rename, embed_rename T ρ.lift]
  | _, _, .all S T, ρ => by
      simp only [Ty.rename, RuleAudit.embed, GTy.rename, embed_rename S ρ, embed_rename T ρ.lift]
  | _, _, .sngl _, _ => rfl
theorem embedDec_rename : ∀ {s₁ s₂ : Sig} (D : Dec s₁) (ρ : Rename s₁ s₂),
    embedDec (D.rename ρ) = (embedDec D).rename ρ
  | _, _, .typ A S U, ρ => by
      simp only [Dec.rename, RuleAudit.embedDec, GDec.rename, embed_rename S ρ, embed_rename U ρ]
  | _, _, .trm a T, ρ => by
      simp only [Dec.rename, RuleAudit.embedDec, GDec.rename, embed_rename T ρ]
end

theorem snoc_rename : ∀ {s₁ s₂ : Sig} (ds : GDms s₁) (l : Label) (d : GDm s₁)
    (ρ : Rename s₁ s₂), (ds.snoc l d).rename ρ = (ds.rename ρ).snoc l (d.rename ρ)
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons l' d' ds, l, d, ρ => by
      show GDms.cons l' (d'.rename ρ) ((ds.snoc l d).rename ρ)
        = GDms.cons l' (d'.rename ρ) ((ds.rename ρ).snoc l (d.rename ρ))
      rw [snoc_rename ds l d ρ]

theorem label_rename {s₁ s₂ : Sig} (d : Def s₁) (ρ : Rename s₁ s₂) :
    (d.rename ρ).label = d.label := by
  cases d <;> rfl

theorem toDm_rename {s₁ s₂ : Sig} (v : GVl s₁) (ρ : Rename s₁ s₂) :
    (v.rename ρ).toDm = v.toDm.rename ρ := by
  cases v <;> rfl

mutual
theorem back_rename : ∀ {s₁ s₂ : Sig} (t : Tm s₁) (ρ : Rename s₁ s₂),
    back (t.rename ρ) = (back t).rename ρ
  | _, _, .path p, ρ => by
      simp only [Tm.rename, back, path2tm_rename]
  | _, _, .app p q, ρ => by
      simp only [Tm.rename, back, GTm.rename, path2tm_rename]
  | _, _, .lett t u, ρ => by
      simp only [Tm.rename, back, GTm.rename, GVl.rename, back_rename t ρ,
        back_rename u ρ.lift]
  | _, _, .val v, ρ => by
      simp only [Tm.rename, back, GTm.rename, backV_rename v ρ]
theorem backV_rename : ∀ {s₁ s₂ : Sig} (v : Val s₁) (ρ : Rename s₁ s₂),
    backV (v.rename ρ) = (backV v).rename ρ
  | _, _, .lam T t, ρ => by
      simp only [Val.rename, backV, GVl.rename, back_rename t ρ.lift]
  | _, _, .new T ds, ρ => by
      simp only [Val.rename, backV, GVl.rename, backDs_rename ds ρ.lift]
theorem backD_rename : ∀ {s₁ s₂ : Sig} (d : Def s₁) (ρ : Rename s₁ s₂),
    backD (d.rename ρ) = (backD d).rename ρ
  | _, _, .typ A V, ρ => by
      simp only [Def.rename, backD, GDm.rename, embed_rename]
  | _, _, .trm a r, ρ => by
      simp only [Def.rename, backD, backR_rename r ρ]
theorem backDs_rename : ∀ {s₁ s₂ : Sig} (ds : Defs s₁) (ρ : Rename s₁ s₂),
    backDs (ds.rename ρ) = (backDs ds).rename ρ
  | _, _, .nil, _ => rfl
  | _, _, .cons ds d, ρ => by
      simp only [Defs.rename, backDs, backDs_rename ds ρ, backD_rename d ρ, snoc_rename,
        label_rename]
theorem backR_rename : ∀ {s₁ s₂ : Sig} (r : Rhs s₁) (ρ : Rename s₁ s₂),
    backR (r.rename ρ) = (backR r).rename ρ
  | _, _, .defp p, ρ => by
      simp only [Rhs.rename, backR, GDm.rename]
  | _, _, .defv v, ρ => by
      simp only [Rhs.rename, backR, backV_rename v ρ, toDm_rename]
end

theorem back_weaken (t : Tm s) : back (t.weaken : Tm (s,x)) = ((back t).weaken : GTm (s,x)) :=
  back_rename t _

/-! ## Applications and projections of images -/

theorem App_pn {p : Path s} {t₂ : Tm s} (h : NotPath t₂) :
    App (.path p) t₂ = .lett t₂ (.app p.weaken (.var .here)) := by
  cases t₂ with
  | path q => exact absurd rfl (h q)
  | val v => rfl
  | app p q => rfl
  | lett t u => rfl

theorem App_np {t₁ : Tm s} {q : Path s} (h : NotPath t₁) :
    App t₁ (.path q) = .lett t₁ (.app (.var .here) q.weaken) := by
  cases t₁ with
  | path p => exact absurd rfl (h p)
  | val v => rfl
  | app p q => rfl
  | lett t u => rfl

theorem App_nn {t₁ t₂ : Tm s} (h₁ : NotPath t₁) (h₂ : NotPath t₂) :
    App t₁ t₂ = .lett t₁ (.lett t₂.weaken (.app (.var (.there .here)) (.var .here))) := by
  cases t₁ with
  | path p => exact absurd rfl (h₁ p)
  | val v =>
      cases t₂ with
      | path q => exact absurd rfl (h₂ q)
      | val v => rfl
      | app p q => rfl
      | lett t u => rfl
  | app p q =>
      cases t₂ with
      | path q => exact absurd rfl (h₂ q)
      | val v => rfl
      | app p q => rfl
      | lett t u => rfl
  | lett t u =>
      cases t₂ with
      | path q => exact absurd rfl (h₂ q)
      | val v => rfl
      | app p q => rfl
      | lett t u => rfl

theorem Proj_n {t : Tm s} {a : Label} (h : NotPath t) :
    Proj t a = .lett t (.path ((Path.var .here).sel a)) := by
  cases t with
  | path p => exact absurd rfl (h p)
  | val v => rfl
  | app p q => rfl
  | lett t u => rfl

/-- The readback of an application of images is the application of the readbacks, up to `≈`. -/
theorem back_App (t₁ t₂ : Tm s) : Eqv (back (App t₁ t₂)) (.app (back t₁) (back t₂)) := by
  rcases path_or_np t₁ with ⟨p, rfl⟩ | h₁ <;> rcases path_or_np t₂ with ⟨q, rfl⟩ | h₂
  · exact .refl
  · rw [App_pn h₂]
    exact .symm (.n2 (np_back h₂))
  · rw [App_np h₁]
    exact .symm (.n1 (np_back h₁))
  · rw [App_nn h₁ h₂]
    have e : back (t₂.weaken : Tm (s,x)) = ((back t₂).weaken : GTm (s,x)) := back_weaken t₂
    show Eqv (.app (.tv (.abs (.app
        (.tv (.abs (.app (.tv (.var (.there .here))) (.tv (.var .here))))) (back t₂.weaken))))
        (back t₁)) (.app (back t₁) (back t₂))
    rw [e]
    exact .symm (.n3 (np_back h₁) (np_back h₂))

/-- The readback of a projection of an image is the projection of the readback, up to `≈`. -/
theorem back_Proj (t : Tm s) (a : Label) : Eqv (back (Proj t a)) (.proj (back t) a) := by
  rcases path_or_np t with ⟨p, rfl⟩ | h
  · exact .refl
  · rw [Proj_n h]
    exact .symm (.n4 (np_back h))

/-! ## The readback of a definition list -/

/-- Concatenation of definition lists. -/
def gappend : GDms s → GDms s → GDms s
  | .nil, ds' => ds'
  | .cons l d ds, ds' => .cons l d (gappend ds ds')

theorem gappend_nil : ∀ {s : Sig} (ds : GDms s), gappend ds .nil = ds
  | _, .nil => rfl
  | _, .cons l d ds => by
      show GDms.cons l d (gappend ds .nil) = GDms.cons l d ds
      rw [gappend_nil ds]

theorem snoc_gappend : ∀ {s : Sig} (ds : GDms s) (l : Label) (d : GDm s) (ds' : GDms s),
    gappend (ds.snoc l d) ds' = gappend ds (.cons l d ds')
  | _, .nil, _, _, _ => rfl
  | _, .cons l' d' ds, l, d, ds' => by
      show GDms.cons l' d' (gappend (ds.snoc l d) ds')
        = GDms.cons l' d' (gappend ds (.cons l d ds'))
      rw [snoc_gappend ds l d ds']

/-- The readback of a list of definitions, the first oldest. -/
def ofList : List (Def s) → GDms s
  | [] => .nil
  | d :: L => .cons d.label (backD d) (ofList L)

theorem backDs_foldl : ∀ {s : Sig} (L : List (Def s)) (acc : Defs s),
    backDs (L.foldl (fun ds d => Defs.cons ds d) acc) = gappend (backDs acc) (ofList L)
  | _, [], acc => (gappend_nil _).symm
  | _, d :: L, acc => by
      show backDs (L.foldl (fun ds d => Defs.cons ds d) (Defs.cons acc d))
        = gappend (backDs acc) (GDms.cons d.label (backD d) (ofList L))
      rw [backDs_foldl L (.cons acc d)]
      show gappend ((backDs acc).snoc d.label (backD d)) (ofList L) = _
      rw [snoc_gappend]

theorem backDs_toDefs (L : List (Def s)) : backDs (toDefs L) = ofList L :=
  backDs_foldl L .nil

/-! ## R2 -/

mutual
theorem r2Tm : ∀ {s : Sig} {e : GTm s} {t : Tm s}, Tr e t → Eqv (back t) e.down
  | _, _, _, .path (p := p) => by
      show Eqv (path2tm p) (path2tm p).down
      rw [down_path2tm]
      exact .refl
  | _, _, _, .lam h => .abs (r2Tm h)
  | _, _, _, .obj (L := L) h => by
      show Eqv (.tv (.obj (backDs (toDefs L)))) _
      rw [backDs_toDefs]
      exact .obj (r2Ds h)
  | _, _, _, .app h₁ h₂ => .trans (back_App _ _) (.app (r2Tm h₁) (r2Tm h₂))
  | _, _, _, .lett h hu => .app (.abs (r2Tm hu)) (r2Tm h)
  | _, _, _, .proj h => .trans (back_Proj _ _) (.proj (r2Tm h))
theorem r2Ds : ∀ {s : Sig} {ds : GDms s} {L : List (Def s)}, TrDs ds L →
    EqvDs (ofList L) ds.down
  | _, _, _, .nil => .nil
  | _, _, _, .cons (l := l) (d := d) (d' := d') (ds := ds) (L := L) hd hL => by
      obtain ⟨hl, he⟩ := r2D hd
      show EqvDs (.cons d'.label (backD d') (ofList L)) (.cons l d.down ds.down)
      rw [hl]
      exact .cons he (r2Ds hL)
theorem r2D : ∀ {s : Sig} {l : Label} {d : GDm s} {d' : Def s}, TrD l d d' →
    d'.label = l ∧ EqvD (backD d') d.down
  | _, _, _, _, .tysyn => ⟨rfl, .tysyn⟩
  | _, _, _, _, .fn h => ⟨rfl, .fn (r2Tm h)⟩
  | _, _, _, _, .ob (L := L) h => ⟨rfl, by
      show EqvD (.ob (backDs (toDefs L))) _
      rw [backDs_toDefs]
      exact .ob (r2Ds h)⟩
  | _, _, _, _, .pt => ⟨rfl, .pt⟩
end

/-- **R2.** -/
theorem r2 : R2 := fun _ _ h => r2Tm h

/-! ## R2₀ -/

mutual
theorem embed_erase : ∀ {s : Sig} (T : GTy s), GTy.noLater T = true → embed T.erase = T
  | _, .top, _ => rfl
  | _, .bot, _ => rfl
  | _, .rcd D, h => by
      simp only [GTy.erase, RuleAudit.embed, embedDec_erase D (by simpa only [GTy.noLater] using h)]
  | _, .and T U, h => by
      have h' := and_split (by simpa only [GTy.noLater] using h)
      simp only [GTy.erase, RuleAudit.embed, embed_erase T h'.1, embed_erase U h'.2]
  | _, .sel _ _, _ => rfl
  | _, .mu T, h => by
      simp only [GTy.erase, RuleAudit.embed, embed_erase T (by simpa only [GTy.noLater] using h)]
  | _, .all S T, h => by
      have h' := and_split (by simpa only [GTy.noLater] using h)
      simp only [GTy.erase, RuleAudit.embed, embed_erase S h'.1, embed_erase T h'.2]
  | _, .sngl _, _ => rfl
  | _, .later T, h => by
      simp only [GTy.noLater] at h
      cases h
theorem embedDec_erase : ∀ {s : Sig} (D : GDec s), GDec.noLater D = true →
    embedDec D.erase = D
  | _, .typ A S U, h => by
      have h' := and_split (by simpa only [GDec.noLater] using h)
      simp only [GDec.erase, RuleAudit.embedDec, embed_erase S h'.1, embed_erase U h'.2]
  | _, .trm a T, h => by
      simp only [GDec.erase, RuleAudit.embedDec, embed_erase T (by simpa only [GDec.noLater] using h)]
end

mutual
theorem down_plain : ∀ {s : Sig} (e : GTm s), e.plainDefs = true → e.down = e
  | _, .tv v, h => by
      simp only [GTm.down, downV_plain v (by simpa only [GTm.plainDefs] using h)]
  | _, .app e₁ e₂, h => by
      have h' := and_split (by simpa only [GTm.plainDefs] using h)
      simp only [GTm.down, down_plain e₁ h'.1, down_plain e₂ h'.2]
  | _, .proj e a, h => by
      simp only [GTm.down, down_plain e (by simpa only [GTm.plainDefs] using h)]
  | _, .skip e, h => by
      simp only [GTm.down, down_plain e (by simpa only [GTm.plainDefs] using h)]
theorem downV_plain : ∀ {s : Sig} (v : GVl s), v.plainDefs = true → v.down = v
  | _, .var _, _ => rfl
  | _, .abs e, h => by
      simp only [GVl.down, down_plain e (by simpa only [GVl.plainDefs] using h)]
  | _, .obj ds, h => by
      simp only [GVl.down, downDs_plain ds (by simpa only [GVl.plainDefs] using h)]
theorem downD_plain : ∀ {s : Sig} (d : GDm s), d.plainDefs = true → d.down = d
  | _, .tysyn T, h => by
      simp only [GDm.down, embed_erase T (by simpa only [GDm.plainDefs] using h)]
  | _, .fn e, h => by
      simp only [GDm.down, down_plain e (by simpa only [GDm.plainDefs] using h)]
  | _, .ob ds, h => by
      simp only [GDm.down, downDs_plain ds (by simpa only [GDm.plainDefs] using h)]
  | _, .pt _, _ => rfl
theorem downDs_plain : ∀ {s : Sig} (ds : GDms s), ds.plainDefs = true → ds.down = ds
  | _, .nil, _ => rfl
  | _, .cons l d ds, h => by
      have h' := and_split (by simpa only [GDms.plainDefs] using h)
      simp only [GDms.down, downD_plain d h'.1, downDs_plain ds h'.2]
end

/-- **R2₀.** -/
theorem r2₀ : R2₀ := fun e _ hp h => by
  have h' := r2Tm h
  rw [down_plain e hp] at h'
  exact h'

end CovProof

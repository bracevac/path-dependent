import Coercions.CoPDot.Separation.PinnedPDot.Eval.Canon

/-!
# The ordinary evidence evaluator: states, steps, state typing, measure

The evaluator of `design.md` 4.2, without raw field-closure views.

* `St`: evaluation states, one former per former of path evidence, `app e c` for a pending
  coercion, and the four internal states `dn`, `up`, `rp`, `rq` in which the evidence of a bounds
  or replacement coercion is being evaluated.
* `compile P`: the state of path evidence `P`; `St.path`: the subject of a state.
* `Step`: one step.  No rule mentions the context: no step looks a path up, and no step takes
  evidence from anywhere but the state.
* `EvTy Γ e T`: state typing.  Each rule ends at any type convertible to its natural one, so that
  inversion is by `cases`; `EvTy.conv` is closure under conversion.
* `evSize`, `coSize`, `View.weight`, `St.m`: the measure of `design.md` 4.4.

Results: `compile_path`, `compile_typed` (typed path evidence compiles to a typed state, proved by
recursion on the typing), `EvTy.conv`, and `Step.measure_lt` (every step lowers the measure, with
no hypothesis).
-/

namespace PinnedPDot.Eval

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv Head)
open PinnedPDot.Ann (PEv Co PTy CTy)

/-- Evaluation states. -/
inductive St : Sig → Type where
  | ret : View s → St s
  | sel : St s → Label → St s
  | fldI : Path s → Label → St s → St s
  | sngl : St s → St s → St s
  | selS : St s → Label → St s → St s
  | fold : St s → St s
  | unfold : St s → St s
  | both : St s → St s → St s
  | app : St s → Co s → St s
  | dn : St s → Label → St s → St s
  | up : St s → Label → St s → St s
  | rp : St s → St s → St s
  | rq : St s → St s → St s

/-- The subject of a state. -/
def St.path : St s → Path s
  | .ret w => w.path
  | .sel e a => .sel e.path a
  | .fldI p _ _ => p
  | .sngl e _ => e.path
  | .selS e a _ => .sel e.path a
  | .fold e => e.path
  | .unfold e => e.path
  | .both e _ => e.path
  | .app e _ => e.path
  | .dn e _ _ => e.path
  | .up e _ _ => e.path
  | .rp e _ => e.path
  | .rq e _ => e.path

/-- The state of path evidence. -/
def compile : PEv s → St s
  | .var y => .ret (.bare (.var y))
  | .sel P a => .sel (compile P) a
  | .fldI p a Q => .fldI p a (compile Q)
  | .sngl P Q => .sngl (compile P) (compile Q)
  | .selS P a Q => .selS (compile P) a (compile Q)
  | .fold _ P => .fold (compile P)
  | .unfold P => .unfold (compile P)
  | .both P Q => .both (compile P) (compile Q)
  | .cast P c => .app (compile P) c

theorem compile_path : ∀ (P : PEv s), (compile P).path = P.path
  | .var _ => rfl
  | .sel P _ => by simp only [compile, St.path, PEv.path, compile_path P]
  | .fldI _ _ _ => rfl
  | .sngl P _ => by simp only [compile, St.path, PEv.path, compile_path P]
  | .selS P _ _ => by simp only [compile, St.path, PEv.path, compile_path P]
  | .fold _ P => by simp only [compile, St.path, PEv.path, compile_path P]
  | .unfold P => by simp only [compile, St.path, PEv.path, compile_path P]
  | .both P _ => by simp only [compile, St.path, PEv.path, compile_path P]
  | .cast P _ => by simp only [compile, St.path, PEv.path, compile_path P]

/-! ## The measure -/

mutual
def evSize : PEv s → Nat
  | .var _ => 0
  | .sel P _ => evSize P + 1
  | .fldI _ _ Q => evSize Q + 2
  | .sngl P Q => evSize P + evSize Q + 1
  | .selS P _ Q => evSize P + evSize Q + 1
  | .fold _ P => evSize P + 1
  | .unfold P => evSize P + 1
  | .both P Q => evSize P + evSize Q + 2
  | .cast P c => evSize P + coSize c
def coSize : Co s → Nat
  | .id => 1
  | .top => 1
  | .bot => 1
  | .seq c d => coSize c + coSize d + 1
  | .p1 => 1
  | .p2 => 1
  | .pair c d => coSize c + coSize d + 2
  | .fld _ c => coSize c + 2
  | .typ _ c d => coSize c + coSize d + 2
  | .all c d => coSize c + coSize d + 2
  | .dn R _ => evSize R + 2
  | .up R _ => evSize R + 2
  | .rp P _ _ => evSize P + 2
  | .rq P _ _ => evSize P + 2
end

/-- The weight of a wrapper: the size of its coercion, less one. -/
def Wrap.weight : Wrap s → Nat
  | .pair c d => coSize c + coSize d + 1
  | .fld _ c => coSize c + 1
  | .typ _ c d => coSize c + coSize d + 1
  | .all c d => coSize c + coSize d + 1

def View.weight : View s → Nat
  | .bare _ => 0
  | .wrap k w => k.weight + w.weight
  | .both w₁ w₂ => w₁.weight + w₂.weight + 1
  | .fldI _ _ w => w.weight + 1

theorem View.weight_repath : ∀ (w : View s) (p : Path s), (w.repath p).weight = w.weight
  | .bare _, _ => rfl
  | .wrap _ w, p => by simp only [View.repath, View.weight, View.weight_repath w p]
  | .both w₁ w₂, p => by
      simp only [View.repath, View.weight, View.weight_repath w₁ p, View.weight_repath w₂ p]
  | .fldI _ _ w, p => by simp only [View.repath, View.weight, View.weight_repath w _]

/-- The measure of a state. -/
def St.m : St s → Nat
  | .ret w => w.weight
  | .sel e _ => e.m + 1
  | .fldI _ _ e => e.m + 2
  | .sngl e f => e.m + f.m + 1
  | .selS e _ f => e.m + f.m + 1
  | .fold e => e.m + 1
  | .unfold e => e.m + 1
  | .both e f => e.m + f.m + 2
  | .app e c => e.m + coSize c
  | .dn e _ f => e.m + f.m + 1
  | .up e _ f => e.m + f.m + 1
  | .rp e f => e.m + f.m + 1
  | .rq e f => e.m + f.m + 1

theorem compile_m : ∀ (P : PEv s), (compile P).m = evSize P
  | .var _ => rfl
  | .sel P _ => by simp only [compile, St.m, evSize, compile_m P]
  | .fldI _ _ Q => by simp only [compile, St.m, evSize, compile_m Q]
  | .sngl P Q => by simp only [compile, St.m, evSize, compile_m P, compile_m Q]
  | .selS P _ Q => by simp only [compile, St.m, evSize, compile_m P, compile_m Q]
  | .fold _ P => by simp only [compile, St.m, evSize, compile_m P]
  | .unfold P => by simp only [compile, St.m, evSize, compile_m P]
  | .both P Q => by simp only [compile, St.m, evSize, compile_m P, compile_m Q]
  | .cast P _ => by simp only [compile, St.m, evSize, compile_m P]

/-! ## Steps -/

/-- One step of the evaluator. -/
inductive Step {s : Sig} : St s → St s → Prop where
  -- congruences
  | sel_c {e e' : St s} {a : Label} : Step e e' → Step (.sel e a) (.sel e' a)
  | fldI_c {e e' : St s} {p : Path s} {a : Label} : Step e e' → Step (.fldI p a e) (.fldI p a e')
  | sngl_l {e e' f : St s} : Step e e' → Step (.sngl e f) (.sngl e' f)
  | sngl_r {e f f' : St s} : Step f f' → Step (.sngl e f) (.sngl e f')
  | selS_l {e e' f : St s} {a : Label} : Step e e' → Step (.selS e a f) (.selS e' a f)
  | selS_r {e f f' : St s} {a : Label} : Step f f' → Step (.selS e a f) (.selS e a f')
  | fold_c {e e' : St s} : Step e e' → Step (.fold e) (.fold e')
  | unfold_c {e e' : St s} : Step e e' → Step (.unfold e) (.unfold e')
  | both_l {e e' f : St s} : Step e e' → Step (.both e f) (.both e' f)
  | both_r {e f f' : St s} : Step f f' → Step (.both e f) (.both e f')
  | app_c {e e' : St s} {c : Co s} : Step e e' → Step (.app e c) (.app e' c)
  | dn_l {e e' f : St s} {A : Label} : Step e e' → Step (.dn e A f) (.dn e' A f)
  | dn_r {e f f' : St s} {A : Label} : Step f f' → Step (.dn e A f) (.dn e A f')
  | up_l {e e' f : St s} {A : Label} : Step e e' → Step (.up e A f) (.up e' A f)
  | up_r {e f f' : St s} {A : Label} : Step f f' → Step (.up e A f) (.up e A f')
  | rp_l {e e' f : St s} : Step e e' → Step (.rp e f) (.rp e' f)
  | rp_r {e f f' : St s} : Step f f' → Step (.rp e f) (.rp e f')
  | rq_l {e e' f : St s} : Step e e' → Step (.rq e f) (.rq e' f)
  | rq_r {e f f' : St s} : Step f f' → Step (.rq e f) (.rq e f')
  -- selection
  | sel_bare {p : Path s} {a : Label} : Step (.sel (.ret (.bare p)) a) (.ret (.bare (p.sel a)))
  | sel_fld {a : Label} {c : Co s} {w : View s} :
      Step (.sel (.ret (.wrap (.fld a c) w)) a) (.app (.sel (.ret w) a) c)
  | sel_fldI {p : Path s} {a : Label} {w : View s} :
      Step (.sel (.ret (.fldI p a w)) a) (.ret w)
  -- the other formers of path evidence
  | fldI_ret {p : Path s} {a : Label} {w : View s} :
      Step (.fldI p a (.ret w)) (.ret (.fldI p a w))
  | sngl_ret {p : Path s} {w : View s} :
      Step (.sngl (.ret (.bare p)) (.ret w)) (.ret (w.repath p))
  | selS_ret {p : Path s} {a : Label} {w : View s} :
      Step (.selS (.ret (.bare p)) a (.ret w)) (.ret (.bare (p.sel a)))
  | fold_ret {w : View s} : Step (.fold (.ret w)) (.ret w)
  | unfold_ret {w : View s} : Step (.unfold (.ret w)) (.ret w)
  | both_ret {w₁ w₂ : View s} : Step (.both (.ret w₁) (.ret w₂)) (.ret (.both w₁ w₂))
  -- coercions
  | app_id {w : View s} : Step (.app (.ret w) .id) (.ret w)
  | app_top {w : View s} : Step (.app (.ret w) .top) (.ret w)
  | app_seq {w : View s} {c d : Co s} :
      Step (.app (.ret w) (.seq c d)) (.app (.app (.ret w) c) d)
  | app_p1_pair {c d : Co s} {w : View s} :
      Step (.app (.ret (.wrap (.pair c d) w)) .p1) (.app (.ret w) c)
  | app_p2_pair {c d : Co s} {w : View s} :
      Step (.app (.ret (.wrap (.pair c d) w)) .p2) (.app (.ret w) d)
  | app_p1_both {w₁ w₂ : View s} : Step (.app (.ret (.both w₁ w₂)) .p1) (.ret w₁)
  | app_p2_both {w₁ w₂ : View s} : Step (.app (.ret (.both w₁ w₂)) .p2) (.ret w₂)
  | app_p1_bare {p : Path s} : Step (.app (.ret (.bare p)) .p1) (.ret (.bare p))
  | app_p2_bare {p : Path s} : Step (.app (.ret (.bare p)) .p2) (.ret (.bare p))
  | app_pair {w : View s} {c d : Co s} :
      Step (.app (.ret w) (.pair c d)) (.ret (.wrap (.pair c d) w))
  | app_fld {w : View s} {a : Label} {c : Co s} :
      Step (.app (.ret w) (.fld a c)) (.ret (.wrap (.fld a c) w))
  | app_typ {w : View s} {A : Label} {c d : Co s} :
      Step (.app (.ret w) (.typ A c d)) (.ret (.wrap (.typ A c d) w))
  | app_all {w : View s} {c : Co s} {d : Co (s,x)} :
      Step (.app (.ret w) (.all c d)) (.ret (.wrap (.all c d) w))
  -- bounds
  | app_dn {w : View s} {R : PEv s} {A : Label} :
      Step (.app (.ret w) (.dn R A)) (.dn (.ret w) A (compile R))
  | app_up {w : View s} {R : PEv s} {A : Label} :
      Step (.app (.ret w) (.up R A)) (.up (.ret w) A (compile R))
  | dn_typ {w w' : View s} {A : Label} {c d : Co s} :
      Step (.dn (.ret w) A (.ret (.wrap (.typ A c d) w'))) (.dn (.app (.ret w) c) A (.ret w'))
  | dn_bare {w : View s} {A : Label} {r : Path s} :
      Step (.dn (.ret w) A (.ret (.bare r))) (.ret w)
  | up_typ {w w' : View s} {A : Label} {c d : Co s} :
      Step (.up (.ret w) A (.ret (.wrap (.typ A c d) w'))) (.app (.up (.ret w) A (.ret w')) d)
  | up_bare {w : View s} {A : Label} {r : Path s} :
      Step (.up (.ret w) A (.ret (.bare r))) (.ret w)
  -- replacement
  | app_rp {w : View s} {P Q : PEv s} {H : Ty (s,x)} :
      Step (.app (.ret w) (.rp P Q H)) (.rp (.ret w) (compile P))
  | app_rq {w : View s} {P Q : PEv s} {H : Ty (s,x)} :
      Step (.app (.ret w) (.rq P Q H)) (.rq (.ret w) (compile P))
  | rp_ret {w w' : View s} : Step (.rp (.ret w) (.ret w')) (.ret w)
  | rq_ret {w w' : View s} : Step (.rq (.ret w) (.ret w')) (.ret w)

/-- Zero or more steps. -/
inductive Steps {s : Sig} : St s → St s → Prop where
  | refl (e : St s) : Steps e e
  | step {e e' e'' : St s} : Step e e' → Steps e' e'' → Steps e e''

/-- Every step lowers the measure.  No typing hypothesis. -/
theorem Step.measure_lt {s : Sig} {e e' : St s} (hs : Step e e') : e'.m < e.m := by
  induction hs <;>
    simp only [St.m, View.weight, Wrap.weight, coSize, View.weight_repath, compile_m] <;> omega

/-! ## State typing -/

/-- `Γ ⊨ e : T`. -/
inductive EvTy {s : Sig} (Γ : Ctx s) : St s → Ty s → Prop where
  | ret {w : View s} {T : Ty s} : VwTy Γ w T → EvTy Γ (.ret w) T
  | sel {e : St s} {a : Label} {T₀ T : Ty s} :
      EvTy Γ e (.rcd (.trm a T₀)) → Conv (Joinable Γ) T₀ T → EvTy Γ (.sel e a) T
  | fldI {p : Path s} {a : Label} {e : St s} {T₀ T : Ty s} :
      EvTy Γ e T₀ → e.path = p.sel a → Conv (Joinable Γ) (.rcd (.trm a T₀)) T →
      EvTy Γ (.fldI p a e) T
  | sngl {e f : St s} {q : Path s} {T₀ T : Ty s} :
      EvTy Γ e (.sngl q) → EvTy Γ f T₀ → f.path = q → Conv (Joinable Γ) T₀ T →
      EvTy Γ (.sngl e f) T
  | selS {e f : St s} {q : Path s} {a : Label} {T₀ T : Ty s} :
      EvTy Γ e (.sngl q) → EvTy Γ f T₀ → f.path = q.sel a →
      Conv (Joinable Γ) (.sngl (q.sel a)) T → EvTy Γ (.selS e a f) T
  | fold {e : St s} {T₀ : Ty (s,x)} {T : Ty s} :
      EvTy Γ e (T₀.substPath e.path) → Conv (Joinable Γ) (.mu T₀) T → EvTy Γ (.fold e) T
  | unfold {e : St s} {T₀ : Ty (s,x)} {T : Ty s} :
      EvTy Γ e (.mu T₀) → Conv (Joinable Γ) (T₀.substPath e.path) T → EvTy Γ (.unfold e) T
  | both {e f : St s} {T₁ T₂ T : Ty s} :
      EvTy Γ e T₁ → EvTy Γ f T₂ → f.path = e.path → Conv (Joinable Γ) (.and T₁ T₂) T →
      EvTy Γ (.both e f) T
  | app {e : St s} {c : Co s} {S T : Ty s} :
      EvTy Γ e S → CTy (Joinable Γ) Γ c S T → EvTy Γ (.app e c) T
  | dn {e f : St s} {A : Label} {S₀ T₀ T : Ty s} :
      EvTy Γ e S₀ → EvTy Γ f (.rcd (.typ A S₀ T₀)) → Conv (Joinable Γ) (.sel f.path A) T →
      EvTy Γ (.dn e A f) T
  | up {e f : St s} {A : Label} {S₀ T₀ T : Ty s} :
      EvTy Γ e (.sel f.path A) → EvTy Γ f (.rcd (.typ A S₀ T₀)) → Conv (Joinable Γ) T₀ T →
      EvTy Γ (.up e A f) T
  | rp {e f : St s} {q : Path s} {H : Ty (s,x)} {T : Ty s} :
      EvTy Γ e (H.substPath f.path) → EvTy Γ f (.sngl q) →
      Conv (Joinable Γ) (H.substPath q) T → EvTy Γ (.rp e f) T
  | rq {e f : St s} {q : Path s} {H : Ty (s,x)} {T : Ty s} :
      EvTy Γ e (H.substPath q) → EvTy Γ f (.sngl q) →
      Conv (Joinable Γ) (H.substPath f.path) T → EvTy Γ (.rq e f) T

/-- State typing is closed under conversion. -/
theorem EvTy.conv {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {e : St s} {T' T : Ty s}
    (h : EvTy Γ e T') (hc : Conv (Joinable Γ) T' T) : EvTy Γ e T := by
  have hJ := Joinable.admissible hΓ
  cases h with
  | ret hw => exact .ret (hw.conv hΓ (Conv.symm hJ hc))
  | sel he h₀ => exact .sel he (Conv.trans hJ h₀ hc)
  | fldI he hp h₀ => exact .fldI he hp (Conv.trans hJ h₀ hc)
  | sngl he hf hq h₀ => exact .sngl he hf hq (Conv.trans hJ h₀ hc)
  | selS he hf hq h₀ => exact .selS he hf hq (Conv.trans hJ h₀ hc)
  | fold he h₀ => exact .fold he (Conv.trans hJ h₀ hc)
  | unfold he h₀ => exact .unfold he (Conv.trans hJ h₀ hc)
  | both he hf hp h₀ => exact .both he hf hp (Conv.trans hJ h₀ hc)
  | app he h₀ => exact .app he (.conv h₀ (Conv.refl hJ _) hc)
  | dn he hf h₀ => exact .dn he hf (Conv.trans hJ h₀ hc)
  | up he hf h₀ => exact .up he hf (Conv.trans hJ h₀ hc)
  | rp he hf h₀ => exact .rp he hf (Conv.trans hJ h₀ hc)
  | rq he hf h₀ => exact .rq he hf (Conv.trans hJ h₀ hc)

/-- Typed path evidence compiles to a typed state, at the same type.  By recursion on the typing
of the evidence; the relation is a variable of the recursion and is joinability throughout. -/
theorem compile_typed_aux {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {J : PRel s} {P : PEv s} {T : Ty s}
    (h : PTy J Γ P T) (hJeq : J = Joinable Γ) : EvTy Γ (compile P) T := by
  have hJ := Joinable.admissible hΓ
  match h with
  | .var => exact .ret (.loc (.refl _) (.var _) (ResStar.rfl' hΓ _))
  | .sel hP => exact .sel (compile_typed_aux hΓ hP hJeq) (Conv.refl hJ _)
  | .fldI hQ hq =>
      exact .fldI (compile_typed_aux hΓ hQ hJeq) (by rw [compile_path]; exact hq)
        (Conv.refl hJ _)
  | .sngl hP hQ hq =>
      exact .sngl (compile_typed_aux hΓ hP hJeq) (compile_typed_aux hΓ hQ hJeq)
        (by rw [compile_path]; exact hq) (Conv.refl hJ _)
  | .selS hP hQ hq =>
      exact .selS (compile_typed_aux hΓ hP hJeq) (compile_typed_aux hΓ hQ hJeq)
        (by rw [compile_path]; exact hq) (Conv.refl hJ _)
  | .fold hP =>
      exact .fold (by rw [compile_path]; exact compile_typed_aux hΓ hP hJeq) (Conv.refl hJ _)
  | .unfold hP =>
      exact .unfold (compile_typed_aux hΓ hP hJeq) (by rw [compile_path]; exact Conv.refl hJ _)
  | .both hP hQ hq =>
      exact .both (compile_typed_aux hΓ hP hJeq) (compile_typed_aux hΓ hQ hJeq)
        (by rw [compile_path, compile_path]; exact hq) (Conv.refl hJ _)
  | .cast hP hc => exact .app (compile_typed_aux hΓ hP hJeq) (hJeq ▸ hc)
  | .conv hP hc => exact (compile_typed_aux hΓ hP hJeq).conv hΓ (hJeq ▸ hc)

theorem compile_typed {s : Sig} {Γ : Ctx s} (hΓ : WF Γ) {P : PEv s} {T : Ty s}
    (h : PTy (Joinable Γ) Γ P T) : EvTy Γ (compile P) T :=
  compile_typed_aux hΓ h rfl

end PinnedPDot.Eval

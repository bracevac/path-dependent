import ReturnedDecomp.Checks

/-!
# The accepted substitution and the computed decomposition (GDOT-61, new)

The accepted `sb_gty` (GDOT-40) carries an outer typing along a path substitution `σ`, with a
family `hG : GCtxSub σ G₁ G₂ Δ₂` of typings of the images of the variables and
`hΔ : ClSub σ Δ₁ Δ₂`.  Everything below is about that function at those data; no other
substitution of derivations is defined.

**Its two equations** (`sb_let`, `sb_sub`), by computation:

```text
sb_gty (ty_let d₁ du) σ hG hΔ = ty_let (sb_gty d₁ σ hG hΔ) (sbCont du σ hG hΔ)
sb_gty (ty_sub d c) σ hG hΔ   = ty_sub (sb_gty d σ hG hΔ) (sb_gsub c σ hG hΔ)

sbCont du σ hG hΔ = gretype (weaken_subst V σ) (sb_gty du σ.lift (hG.cons _) hΔ.lift)
```

The continuation premise is under its binder: the lifted substitution, the accepted extension
`hG.cons` of the family and `hΔ.lift`, and the transport of the weakened result type along
`weaken_subst`.  `sb_wraps`: under a list of comparisons, each by the accepted `sb_gsub`, in
order.

**The policy on terms** (`follow_subst`, `not_follow_subst`, `stopped_subst`, and the two
equivalences): a path substitution keeps the outer constructor of a term, so it keeps
followed initializers and stopped terms.  These are two facts; `Follow` is not the negation
of `Stopped`.

**The substituted stack** (`sbWraps`, `sbFrames`): each wrapper by `sb_gsub`, each continuation
premise by `sbCont`, with the same `σ`, `hG`, `hΔ` at every frame: the frames of a stack are
in one ambient context, and only a continuation premise is below a binder.

* `sbFrames_tm`: its term is the substituted term of the stack.
* `sbFrames_plug`, `sbFrames_plug_cast`: **the substituted plugged typing is the substituted
  typing plugged into the substituted stack**, up to the term index.
* `sbFrames_depth`: the number of frames is kept.  No certificate is involved here.

**The substituted decomposition** (`Split.sb`): the substituted hole type and base term, the
accepted substitution of the base typing, the substituted stack.  `stop_sb`, `wrap_sb`,
`frame_sb`, `sub_sb`: it commutes with the operations that build a decomposition.  `sb_plug`:
its plugged typing is the substitution of the plugged typing.

**The equation** (`split_sb`):

```text
split (sb_gty d σ hG hΔ) = (split d).sb σ hG hΔ
```

for every derivation, by structural recursion with the two equations above.  At a stopped
term both sides are the stop at the whole substituted derivation, with every comparison that
the substitution inserts (`split_sb_stopped`).  At a `let` with a followed initializer all
the computed frames are mapped and the base is the substituted base (`split_sb_let`,
`split_sb_sub`).  `split_sb_plug`: reconstruction.  No certificate is assumed.

**Removal of the newest variable** (`split_gsubst`): the same at the accepted
`gsubst_tm dp du`, which is `sb_gty du` at `PathSubst.one p`, `GCtxSub.one_cons dp` and
`ClSub.one Δ p`.  The family `one_cons dp` contains the given typing `dp` of the path.
-/

namespace PathDecomp

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl LStep Lookups)
open SealSource
open SelfAlloc (IsPath)
open OpenedRec
open OpenedAlloc
open AllocSubst
open OuterStore
open PreciseSel
open DeclSub
open ClassSubst
open TermClass
open FnStore
open FnAlloc
open DeclCall
open FnCompare
open SubCall
open SubAlloc
open PathLet
open LetInit
open LetAlloc
open LetFrames
open LetDecomp
open StoppedBase
open InitCompare
open ConditionalStep
open ReturnedDecomp
open SrcSubst (ClSub weaken_subst)

section
variable {s t : Sig} {G₁ : Ctx s} {Δ₁ : SCl s} {G₂ : Ctx t} {Δ₂ : SCl t}

/-! ## The two equations of the accepted substitution -/

/-- **The continuation premise of a `let` along a substitution**: under the binder, with the
lifted substitution, the extended family and the lifted claims, at the weakened result type. -/
def sbCont {T' V : Ty s} {u : Tm (s,x)} (du : GTy (G₁.cons T') Δ₁.lift u V.weaken)
    (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) :
    GTy (G₂.cons (T'.subst σ)) Δ₂.lift (u.subst σ.lift) (V.subst σ).weaken :=
  gretype (weaken_subst V σ) (sb_gty du σ.lift (hG.cons _) hΔ.lift)

/-- **The accepted substitution at the `let` rule**: the `let` rule on the substituted
initializer typing and the continuation premise under its binder. -/
theorem sb_let {t₁ : Tm s} {T' V : Ty s} {u : Tm (s,x)} (d₁ : GTy G₁ Δ₁ t₁ T')
    (du : GTy (G₁.cons T') Δ₁.lift u V.weaken) (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂)
    (hΔ : ClSub σ Δ₁ Δ₂) :
    sb_gty (.ty_let d₁ du) σ hG hΔ = .ty_let (sb_gty d₁ σ hG hΔ) (sbCont du σ hG hΔ) := rfl

/-- **The accepted substitution at subsumption**: subsumption on the substituted typing and
the accepted substitution of the comparison. -/
theorem sb_sub {e : Tm s} {T U : Ty s} (d : GTy G₁ Δ₁ e T) (c : GSub G₁ Δ₁ T U)
    (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) :
    sb_gty (.ty_sub d c) σ hG hΔ = .ty_sub (sb_gty d σ hG hΔ) (sb_gsub c σ hG hΔ) := rfl

/-! ## The policy on substituted terms -/

/-- The substituted `let`. -/
theorem subst_lett (t₁ : Tm s) (u : Tm (s,x)) (σ : PathSubst s t) :
    (Tm.lett t₁ u).subst σ = .lett (t₁.subst σ) (u.subst σ.lift) := rfl

/-- **A followed initializer stays followed.** -/
theorem follow_subst : {e : Tm s} → Follow e → (σ : PathSubst s t) → Follow (e.subst σ)
  | .app _ _, _, _ => trivial
  | .lett _ _, _, _ => trivial
  | .path _, h, _ => False.elim h
  | .val _, h, _ => False.elim h

/-- **An initializer that is not followed stays so.** -/
theorem not_follow_subst : {e : Tm s} → ¬ Follow e → (σ : PathSubst s t) → ¬ Follow (e.subst σ)
  | .app _ _, h, _ => False.elim (h trivial)
  | .lett _ _, h, _ => False.elim (h trivial)
  | .path _, _, _ => fun h => h
  | .val _, _, _ => fun h => h

theorem follow_subst_iff (e : Tm s) (σ : PathSubst s t) : Follow (e.subst σ) ↔ Follow e :=
  match e with
  | .app _ _ => Iff.rfl
  | .lett _ _ => Iff.rfl
  | .path _ => Iff.rfl
  | .val _ => Iff.rfl

/-- **A stopped term stays stopped.** -/
theorem stopped_subst : {e : Tm s} → Stopped e → (σ : PathSubst s t) → Stopped (e.subst σ)
  | .lett t₁ _, h, σ => not_follow_subst (e := t₁) h σ
  | .app _ _, _, _ => trivial
  | .path _, _, _ => trivial
  | .val _, _, _ => trivial

theorem stopped_subst_iff (e : Tm s) (σ : PathSubst s t) : Stopped (e.subst σ) ↔ Stopped e :=
  match e with
  | .lett t₁ _ => not_congr (follow_subst_iff t₁ σ)
  | .app _ _ => Iff.rfl
  | .path _ => Iff.rfl
  | .val _ => Iff.rfl

/-! ## The substituted wrappers and stack -/

/-- **A list of comparisons along a substitution**: each by the accepted `sb_gsub`, in the
same order. -/
def sbWraps (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) {T : Ty s} :
    {U : Ty s} → Wraps G₁ Δ₁ T U → Wraps G₂ Δ₂ (T.subst σ) (U.subst σ)
  | _, .nil => .nil
  | _, .snoc w c => .snoc (sbWraps σ hG hΔ w) (sb_gsub c σ hG hΔ)

theorem sbWraps_nil (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂)
    {T : Ty s} : sbWraps σ hG hΔ (Wraps.nil : Wraps G₁ Δ₁ T T) = .nil := rfl

theorem sbWraps_snoc (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂)
    {T U V : Ty s} (w : Wraps G₁ Δ₁ T U) (c : GSub G₁ Δ₁ U V) :
    sbWraps σ hG hΔ (.snoc w c) = .snoc (sbWraps σ hG hΔ w) (sb_gsub c σ hG hΔ) := rfl

/-- The number of comparisons. -/
theorem sbWraps_length (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂)
    {T : Ty s} : {U : Ty s} → (w : Wraps G₁ Δ₁ T U) → (sbWraps σ hG hΔ w).length = w.length
  | _, .nil => rfl
  | _, .snoc w _ => congrArg (· + 1) (sbWraps_length σ hG hΔ w)

/-- **The accepted substitution of a typing under comparisons**: the substituted typing under
the substituted comparisons. -/
theorem sb_wraps (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂)
    {e : Tm s} {T : Ty s} (d : GTy G₁ Δ₁ e T) :
    {U : Ty s} → (w : Wraps G₁ Δ₁ T U) →
      sb_gty (w.app d) σ hG hΔ = (sbWraps σ hG hΔ w).app (sb_gty d σ hG hΔ)
  | _, .nil => rfl
  | _, .snoc w c => congrArg (fun z => GTy.ty_sub z (sb_gsub c σ hG hΔ)) (sb_wraps σ hG hΔ d w)

/-- **A stack along a substitution**: each continuation premise by `sbCont`, each list of
wrappers by `sbWraps`, with the same substitution data at every frame. -/
def sbFrames (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) {T : Ty s} :
    {U : Ty s} → Frames G₁ Δ₁ T U → Frames G₂ Δ₂ (T.subst σ) (U.subst σ)
  | _, .nil => .nil
  | _, .snoc fs du w => .snoc (sbFrames σ hG hΔ fs) (sbCont du σ hG hΔ) (sbWraps σ hG hΔ w)

theorem sbFrames_nil (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂)
    {T : Ty s} : sbFrames σ hG hΔ (Frames.nil : Frames G₁ Δ₁ T T) = .nil := rfl

theorem sbFrames_snoc (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂)
    {T T' V U : Ty s} {u : Tm (s,x)} (fs : Frames G₁ Δ₁ T T')
    (du : GTy (G₁.cons T') Δ₁.lift u V.weaken) (w : Wraps G₁ Δ₁ V U) :
    sbFrames σ hG hΔ (.snoc fs du w)
      = .snoc (sbFrames σ hG hΔ fs) (sbCont du σ hG hΔ) (sbWraps σ hG hΔ w) := rfl

/-- The number of frames. -/
theorem sbFrames_depth (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂)
    {T : Ty s} : {U : Ty s} → (fs : Frames G₁ Δ₁ T U) → (sbFrames σ hG hΔ fs).depth = fs.depth
  | _, .nil => rfl
  | _, .snoc fs _ _ => congrArg (· + 1) (sbFrames_depth σ hG hΔ fs)

/-- **On terms**: the substituted stack around the substituted term is the substituted term
of the stack. -/
theorem sbFrames_tm (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂)
    {T : Ty s} :
    {U : Ty s} → (fs : Frames G₁ Δ₁ T U) → (b : Tm s) →
      (sbFrames σ hG hΔ fs).tm (b.subst σ) = (fs.tm b).subst σ
  | _, .nil, _ => rfl
  | _, .snoc (u := u) fs _ _, b =>
      congrArg (fun z => Tm.lett z (u.subst σ.lift)) (sbFrames_tm σ hG hΔ fs b)

/-- **On typings**: the substituted typing plugged into the substituted stack is the
substitution of the plugged typing, up to the term index. -/
theorem sbFrames_plug (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂)
    {T : Ty s} {b : Tm s} (d : GTy G₁ Δ₁ b T) :
    {U : Ty s} → (fs : Frames G₁ Δ₁ T U) →
      HEq ((sbFrames σ hG hΔ fs).plug (sb_gty d σ hG hΔ)) (sb_gty (fs.plug d) σ hG hΔ)
  | _, .nil => HEq.rfl
  | _, .snoc fs du w =>
      (frame_heq (sbCont du σ hG hΔ) (sbWraps σ hG hΔ w) (sbFrames_tm σ hG hΔ fs b)
          (sbFrames_plug σ hG hΔ d fs)).trans
        (heq_of_eq (sb_wraps σ hG hΔ (.ty_let (fs.plug d) du) w).symm)

/-- The same with the transport of the term index. -/
theorem sbFrames_plug_cast (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂)
    (hΔ : ClSub σ Δ₁ Δ₂) {T U : Ty s} {b : Tm s} (d : GTy G₁ Δ₁ b T)
    (fs : Frames G₁ Δ₁ T U) :
    gtm_cast (sbFrames_tm σ hG hΔ fs b) rfl ((sbFrames σ hG hΔ fs).plug (sb_gty d σ hG hΔ))
      = sb_gty (fs.plug d) σ hG hΔ :=
  eq_of_heq ((gtm_cast_heq _ _).trans (sbFrames_plug σ hG hΔ d fs))

/-! ## The substituted decomposition -/

/-- **A decomposition along a substitution**: the substituted hole type and base term, the
accepted substitution of the base typing, the substituted stack. -/
def _root_.LetDecomp.Split.sb {e : Tm s} {U : Ty s} (r : Split G₁ Δ₁ e U) (σ : PathSubst s t)
    (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) : Split G₂ Δ₂ (e.subst σ) (U.subst σ) :=
  ⟨r.T.subst σ, r.base.subst σ, sb_gty r.typing σ hG hΔ, sbFrames σ hG hΔ r.frames,
    (sbFrames_tm σ hG hΔ r.frames r.base).trans (congrArg (fun z => Tm.subst z σ) r.tm_eq)⟩

/-- **The stop at a typing**: the stop at the substituted typing. -/
theorem stop_sb {e : Tm s} {U : Ty s} (d : GTy G₁ Δ₁ e U) (σ : PathSubst s t)
    (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) :
    (Split.stop d).sb σ hG hΔ = .stop (sb_gty d σ hG hΔ) := rfl

/-- **One more outer frame with its wrappers.** -/
theorem wrap_sb {e : Tm s} {T' V U : Ty s} {u : Tm (s,x)} (r : Split G₁ Δ₁ e T')
    (du : GTy (G₁.cons T') Δ₁.lift u V.weaken) (w : Wraps G₁ Δ₁ V U) (σ : PathSubst s t)
    (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) :
    (r.wrap du w).sb σ hG hΔ = (r.sb σ hG hΔ).wrap (sbCont du σ hG hΔ) (sbWraps σ hG hΔ w) :=
  rfl

/-- One more outer frame. -/
theorem frame_sb {e : Tm s} {T' V : Ty s} {u : Tm (s,x)} (r : Split G₁ Δ₁ e T')
    (du : GTy (G₁.cons T') Δ₁.lift u V.weaken) (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂)
    (hΔ : ClSub σ Δ₁ Δ₂) :
    (r.frame du).sb σ hG hΔ = (r.sb σ hG hΔ).frame (sbCont du σ hG hΔ) := rfl

/-- **A comparison around a decomposition.** -/
theorem sub_sb {e : Tm s} {T U : Ty s} (r : Split G₁ Δ₁ e T) (c : GSub G₁ Δ₁ T U)
    (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) :
    (r.sub c).sb σ hG hΔ = (r.sb σ hG hΔ).sub (sb_gsub c σ hG hΔ) := by
  obtain ⟨T₀, b, d₀, fs, h⟩ := r
  cases fs <;> rfl

/-- **Its plugged typing**: the substitution of the plugged typing. -/
theorem sb_plug {e : Tm s} {U : Ty s} (r : Split G₁ Δ₁ e U) (σ : PathSubst s t)
    (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) :
    (r.sb σ hG hΔ).plug = sb_gty r.plug σ hG hΔ := by
  obtain ⟨T₀, b, d₀, fs, h⟩ := r
  subst h
  exact sbFrames_plug_cast σ hG hΔ d₀ fs

/-! ## The computed decomposition of a substituted typing -/

/-- **At a stopped term**: both sides are the stop at the whole substituted derivation. -/
theorem split_sb_stopped {e : Tm s} {U : Ty s} (d : GTy G₁ Δ₁ e U) (hs : Stopped e)
    (σ : PathSubst s t) (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) :
    split (sb_gty d σ hG hΔ) = (split d).sb σ hG hΔ :=
  (split_stopped (sb_gty d σ hG hΔ) (stopped_subst hs σ)).trans
    (congrArg (fun r => r.sb σ hG hΔ) (split_stopped d hs)).symm

/-- **At the `let` rule**, from the equation at the initializer typing. -/
theorem split_sb_let : {t₁ : Tm s} → {T' : Ty s} → (d₁ : GTy G₁ Δ₁ t₁ T') → {u : Tm (s,x)} →
    {V : Ty s} → (du : GTy (G₁.cons T') Δ₁.lift u V.weaken) → (σ : PathSubst s t) →
    (hG : GCtxSub σ G₁ G₂ Δ₂) → (hΔ : ClSub σ Δ₁ Δ₂) →
    split (sb_gty d₁ σ hG hΔ) = (split d₁).sb σ hG hΔ →
      split (sb_gty (.ty_let d₁ du) σ hG hΔ) = (split (.ty_let d₁ du)).sb σ hG hΔ
  | .app p q, _, d₁, _, _, du, σ, hG, hΔ, ih =>
      (split_let (t₁ := (Tm.app p q).subst σ) trivial (sb_gty d₁ σ hG hΔ)
          (sbCont du σ hG hΔ)).trans
        (congrArg (fun r => r.frame (sbCont du σ hG hΔ)) ih)
  | .lett t₀ u₀, _, d₁, _, _, du, σ, hG, hΔ, ih =>
      (split_let (t₁ := (Tm.lett t₀ u₀).subst σ) trivial (sb_gty d₁ σ hG hΔ)
          (sbCont du σ hG hΔ)).trans
        (congrArg (fun r => r.frame (sbCont du σ hG hΔ)) ih)
  | .path _, _, d₁, _, _, du, σ, hG, hΔ, _ =>
      split_sb_stopped (.ty_let d₁ du) (fun h => h) σ hG hΔ
  | .val _, _, d₁, _, _, du, σ, hG, hΔ, _ =>
      split_sb_stopped (.ty_let d₁ du) (fun h => h) σ hG hΔ

/-- **At subsumption around a `let`**, from the equation at the premise. -/
theorem split_sb_sub : {t₁ : Tm s} → {u : Tm (s,x)} → {T U : Ty s} →
    (d : GTy G₁ Δ₁ (.lett t₁ u) T) → (c : GSub G₁ Δ₁ T U) → (σ : PathSubst s t) →
    (hG : GCtxSub σ G₁ G₂ Δ₂) → (hΔ : ClSub σ Δ₁ Δ₂) →
    split (sb_gty d σ hG hΔ) = (split d).sb σ hG hΔ →
      split (sb_gty (.ty_sub d c) σ hG hΔ) = (split (.ty_sub d c)).sb σ hG hΔ
  | .app p q, _, _, _, d, c, σ, hG, hΔ, ih =>
      (split_sub (t₁ := (Tm.app p q).subst σ) trivial (sb_gty d σ hG hΔ)
          (sb_gsub c σ hG hΔ)).trans
        ((congrArg (fun r => r.sub (sb_gsub c σ hG hΔ)) ih).trans
          (sub_sb (split d) c σ hG hΔ).symm)
  | .lett t₀ u₀, _, _, _, d, c, σ, hG, hΔ, ih =>
      (split_sub (t₁ := (Tm.lett t₀ u₀).subst σ) trivial (sb_gty d σ hG hΔ)
          (sb_gsub c σ hG hΔ)).trans
        ((congrArg (fun r => r.sub (sb_gsub c σ hG hΔ)) ih).trans
          (sub_sb (split d) c σ hG hΔ).symm)
  | .path _, _, _, _, d, c, σ, hG, hΔ, _ =>
      split_sb_stopped (.ty_sub d c) (fun h => h) σ hG hΔ
  | .val _, _, _, _, d, c, σ, hG, hΔ, _ =>
      split_sb_stopped (.ty_sub d c) (fun h => h) σ hG hΔ

end

/-- **The computed decomposition of a substituted typing is the substituted decomposition**,
for every derivation and every substitution with its data. -/
theorem split_sb : {s : Sig} → {G₁ : Ctx s} → {Δ₁ : SCl s} → {e : Tm s} → {U : Ty s} →
    (d : GTy G₁ Δ₁ e U) → {t : Sig} → (σ : PathSubst s t) → {G₂ : Ctx t} → {Δ₂ : SCl t} →
    (hG : GCtxSub σ G₁ G₂ Δ₂) → (hΔ : ClSub σ Δ₁ Δ₂) →
      split (sb_gty d σ hG hΔ) = (split d).sb σ hG hΔ
  | _, _, _, _, _, .ty_var h, _, σ, _, _, hG, hΔ =>
      split_sb_stopped (.ty_var h) trivial σ hG hΔ
  | _, _, _, _, _, .ty_all_intro d, _, σ, _, _, hG, hΔ =>
      split_sb_stopped (.ty_all_intro d) trivial σ hG hΔ
  | _, _, _, _, _, .ty_all_elim d₁ d₂, _, σ, _, _, hG, hΔ =>
      split_sb_stopped (.ty_all_elim d₁ d₂) trivial σ hG hΔ
  | _, _, _, _, _, .ty_new_intro d, _, σ, _, _, hG, hΔ =>
      split_sb_stopped (.ty_new_intro d) trivial σ hG hΔ
  | _, _, _, _, _, .ty_new_elim d, _, σ, _, _, hG, hΔ =>
      split_sb_stopped (.ty_new_elim d) trivial σ hG hΔ
  | _, _, _, _, _, .ty_rcd_intro d, _, σ, _, _, hG, hΔ =>
      split_sb_stopped (.ty_rcd_intro d) trivial σ hG hΔ
  | _, _, _, _, _, .ty_let d₁ du, _, σ, _, _, hG, hΔ =>
      split_sb_let d₁ du σ hG hΔ (split_sb d₁ σ hG hΔ)
  | _, _, _, _, _, .ty_sngl d₁ d₂, _, σ, _, _, hG, hΔ =>
      split_sb_stopped (.ty_sngl d₁ d₂) trivial σ hG hΔ
  | _, _, _, _, _, .ty_path_elim d₁ d₂, _, σ, _, _, hG, hΔ =>
      split_sb_stopped (.ty_path_elim d₁ d₂) trivial σ hG hΔ
  | _, _, _, _, _, .ty_rec_intro d, _, σ, _, _, hG, hΔ =>
      split_sb_stopped (.ty_rec_intro d) trivial σ hG hΔ
  | _, _, _, _, _, .ty_rec_elim d, _, σ, _, _, hG, hΔ =>
      split_sb_stopped (.ty_rec_elim d) trivial σ hG hΔ
  | _, _, _, _, _, .ty_and_intro d₁ d₂, _, σ, _, _, hG, hΔ =>
      split_sb_stopped (.ty_and_intro d₁ d₂) trivial σ hG hΔ
  | _, _, _, .path _, _, .ty_sub d c, _, σ, _, _, hG, hΔ =>
      split_sb_stopped (.ty_sub d c) trivial σ hG hΔ
  | _, _, _, .val _, _, .ty_sub d c, _, σ, _, _, hG, hΔ =>
      split_sb_stopped (.ty_sub d c) trivial σ hG hΔ
  | _, _, _, .app _ _, _, .ty_sub d c, _, σ, _, _, hG, hΔ =>
      split_sb_stopped (.ty_sub d c) trivial σ hG hΔ
  | _, _, _, .lett _ _, _, .ty_sub d c, _, σ, _, _, hG, hΔ =>
      split_sb_sub d c σ hG hΔ (split_sb d σ hG hΔ)
  | _, _, _, _, _, .ty_claim h, _, σ, _, _, hG, hΔ =>
      split_sb_stopped (.ty_claim h) trivial σ hG hΔ
  | _, _, _, _, _, .ty_let_tree M hds hM hu, _, σ, _, _, hG, hΔ =>
      split_sb_stopped (.ty_let_tree M hds hM hu) (fun h => h) σ hG hΔ

section
variable {s t : Sig} {G₁ : Ctx s} {Δ₁ : SCl s} {G₂ : Ctx t} {Δ₂ : SCl t}

/-- **Reconstruction**: the substituted decomposition, plugged, is the substituted typing. -/
theorem split_sb_plug {e : Tm s} {U : Ty s} (d : GTy G₁ Δ₁ e U) (σ : PathSubst s t)
    (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) :
    ((split d).sb σ hG hΔ).plug = sb_gty d σ hG hΔ :=
  (sb_plug (split d) σ hG hΔ).trans (congrArg (fun z => sb_gty z σ hG hΔ) (split_plug d))

/-- The number of computed frames is kept. -/
theorem split_sb_depth {e : Tm s} {U : Ty s} (d : GTy G₁ Δ₁ e U) (σ : PathSubst s t)
    (hG : GCtxSub σ G₁ G₂ Δ₂) (hΔ : ClSub σ Δ₁ Δ₂) :
    (split (sb_gty d σ hG hΔ)).frames.depth = (split d).frames.depth := by
  rw [split_sb d σ hG hΔ]
  exact sbFrames_depth σ hG hΔ (split d).frames

end

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s} {p : Path s}

/-! ## Removal of the newest variable -/

/-- **The accepted removal of the newest variable is the accepted substitution at its actual
data**: the one-variable substitution, the family that has the given typing of the path, and
the accepted statement on the claims. -/
theorem gsubst_tm_def {V : Ty s} {e : Tm (s,x)} {U : Ty (s,x)} (dp : GTy G Δ (.path p) V)
    (d : GTy (G.cons V) Δ.lift e U) :
    gsubst_tm dp d = sb_gty d (PathSubst.one p) (GCtxSub.one_cons dp) (ClSub.one Δ p) := rfl

/-- **The computed decomposition of a typing with a path substituted for the newest
variable**: the decomposition of the typing, along that substitution. -/
theorem split_gsubst {V : Ty s} {e : Tm (s,x)} {U : Ty (s,x)} (dp : GTy G Δ (.path p) V)
    (d : GTy (G.cons V) Δ.lift e U) :
    split (gsubst_tm dp d)
      = (split d).sb (PathSubst.one p) (GCtxSub.one_cons dp) (ClSub.one Δ p) :=
  split_sb d (PathSubst.one p) (GCtxSub.one_cons dp) (ClSub.one Δ p)

end

end PathDecomp

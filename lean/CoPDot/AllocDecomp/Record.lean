import CallDecomp.Checks

/-!
# The allocation output from the continuation premise (GDOT-63, new)

The accepted record of the store extension at a function value under comparisons (GDOT-58):

```text
initAlloc hγ db wv du w :   W = ∀(S) B,   N = no claim,   store = GStoreTy.lam hγ db,
                            cont = (weakWraps W N w).app (gnarrow (compose wv) du)
```

for the body premise `db`, the comparisons `wv` around the introduction rule, the continuation
premise `du : u : V↑` under `z : T₁`, and the comparisons `w` around the `let`.
`initAlloc_W`, `initAlloc_N`, `initAlloc_store`, `initAlloc_cont`: its fields, by computation.

**The comparison of the narrowing is the accepted `compose wv`**: from `subtyp_refl`, each
comparison appended by `subtyp_trans`; it is used as it is, with the initial reflexivity, and
weakened by the accepted `gweakenSub` (`allocHs`).  The binder of the continuation is narrowed
from the exposed type `T₁` of the initializer to the precise declaration `W`.

**The decomposition of the continuation of the record** (`allocSplit`,
`split_initAlloc_cont`):

```text
split (initAlloc hγ db wv du w).cont = allocSplit wv du w
allocSplit wv du w = ((split du).narrow (gweakenSub W N (compose wv))).subs (weakWraps W N w)
```

by `split_gnarrow` of GDOT-62 and `split_wraps` of GDOT-61.  It depends on the comparisons
and on the continuation premise only.  `allocSplit_plug`: its plugged typing is the
continuation of the record.

* `allocSplit_stopped`: **a stopped continuation**: the stop at the whole continuation of the
  record: the narrowed derivation under the weakened comparisons of the `let`.
* `allocSplit_frames`: **a continuation with computed frames** (`¬ Stopped u`): the hole type
  and the base term of `split du`; **the base typing is the accepted narrowing
  `gnarrow (compose wv)` of the base typing of `split du`**; as many frames.
* `allocSplit_snoc`: its form at a continuation premise whose computed stack is not empty:
  the frames are narrowed under their binders, and **the outermost frame has its own wrappers,
  narrowed, and then the weakened comparisons of the `let`**.

**The accepted `letVal`.**  `LetVal` is a record whose store and continuation are typed in its
own declaration and claims, so a statement about `letVal hγ d` at a base is obtained from the
one about `initAlloc` along the accepted equation of records:

* `record_cont_split`, `record_W`, `record_N`, `record_store`, `record_cont`: for equal
  records, the split of the continuation, the declaration, the claims, the store typing and
  the continuation agree (`HEq` where the types depend on the record).
* `split_letVal_init`: at the explicit input `w.app (ty_let (wv.app (ty_all_intro db)) du)`,
  by the accepted `letVal_init`.
* `split_xinit_cont`: **at the computed base**, with `P = splitLet d hd hb` and
  `L = lamParts P.init`: `allocSplit L.wraps P.cont P.wraps`, by the accepted `xinit_record`.

**The record, narrowing and reconstruction equations need no certificate, no spine-class
condition and no witness**: the fields, `split_alloc_narrow`, `split_initAlloc_cont`,
`allocSplit_plug`, `allocSplit_stopped`, `allocSplit_frames`, `allocSplit_snoc`, the agreements
of equal records and `split_letVal_init`.  **The instance at the computed base,
`split_xinit_cont`, keeps the certificate `hd : tmOK d`**: the accepted extraction `splitLet`
of the parts takes it.
-/

namespace AllocDecomp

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
open PathDecomp
open CallDecomp

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {S : Ty s} {b : Tm (s,x)}
  {B : Ty (s,x)} {T₁ : Ty s} {u : Tm (s,x)} {V T : Ty s}

/-! ## The fields of the accepted record -/

theorem initAlloc_W (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (wv : Wraps G Δ (.all S B) T₁) (du : GTy (G.cons T₁) Δ.lift u V.weaken)
    (w : Wraps G Δ V T) : (initAlloc hγ db wv du w).W = .all S B := rfl

theorem initAlloc_N (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (wv : Wraps G Δ (.all S B) T₁) (du : GTy (G.cons T₁) Δ.lift u V.weaken)
    (w : Wraps G Δ V T) : (initAlloc hγ db wv du w).N = fun _ _ => none := rfl

/-- The new store: the given store with the body premise as the entry of the new function. -/
theorem initAlloc_store (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (wv : Wraps G Δ (.all S B) T₁) (du : GTy (G.cons T₁) Δ.lift u V.weaken)
    (w : Wraps G Δ V T) : (initAlloc hγ db wv du w).store = .lam hγ db := rfl

/-- **The continuation of the record**: the continuation premise narrowed by the composed
comparison, under the weakened comparisons of the `let`. -/
theorem initAlloc_cont (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (wv : Wraps G Δ (.all S B) T₁) (du : GTy (G.cons T₁) Δ.lift u V.weaken)
    (w : Wraps G Δ V T) :
    (initAlloc hγ db wv du w).cont
      = (weakWraps (.all S B) (fun _ _ => none) w).app (gnarrow (compose wv) du) := rfl

/-! ## The decomposition of the continuation of the record -/

/-- **The comparison of the narrowing**: the accepted composite of the comparisons around the
introduction rule, weakened past the narrowed variable. -/
abbrev allocHs (wv : Wraps G Δ (.all S B) T₁) :
    GSub (G.cons (.all S B)) (Δ.cons (fun _ _ => none)) (Ty.all S B).weaken T₁.weaken :=
  gweakenSub (.all S B) (fun _ _ => none) (compose wv)

/-- **The decomposition of the continuation of the record, from the continuation premise**:
the decomposition of the premise along the accepted narrowing by the composed comparison, with
the weakened comparisons of the `let`. -/
def allocSplit (wv : Wraps G Δ (.all S B) T₁) (du : GTy (G.cons T₁) Δ.lift u V.weaken)
    (w : Wraps G Δ V T) :
    Split (G.cons (.all S B)) (Δ.cons (fun _ _ => none)) u T.weaken :=
  ((split du).narrow (allocHs wv)).subs (weakWraps (.all S B) (fun _ _ => none) w)

/-- The narrowed continuation premise. -/
theorem split_alloc_narrow (wv : Wraps G Δ (.all S B) T₁)
    (du : GTy (G.cons T₁) Δ.lift u V.weaken) :
    split (gnarrow (compose wv) du) = (split du).narrow (allocHs wv) :=
  split_gnarrow (compose wv) du

/-- **The computed decomposition of the continuation of the record is `allocSplit`.** -/
theorem split_initAlloc_cont (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (wv : Wraps G Δ (.all S B) T₁) (du : GTy (G.cons T₁) Δ.lift u V.weaken)
    (w : Wraps G Δ V T) : split (initAlloc hγ db wv du w).cont = allocSplit wv du w :=
  (split_wraps (gnarrow (compose wv) du) (weakWraps (.all S B) (fun _ _ => none) w)).trans
    (congrArg (fun r => r.subs (weakWraps (.all S B) (fun _ _ => none) w))
      (split_alloc_narrow wv du))

/-- **Reconstruction**: its plugged typing is the continuation of the record. -/
theorem allocSplit_plug (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (wv : Wraps G Δ (.all S B) T₁) (du : GTy (G.cons T₁) Δ.lift u V.weaken)
    (w : Wraps G Δ V T) : (allocSplit wv du w).plug = (initAlloc hγ db wv du w).cont :=
  (congrArg Split.plug (split_initAlloc_cont hγ db wv du w)).symm.trans
    (split_plug (initAlloc hγ db wv du w).cont)

/-- **A stopped continuation**: the stop at the whole continuation of the record. -/
theorem allocSplit_stopped (hs : Stopped u) (wv : Wraps G Δ (.all S B) T₁)
    (du : GTy (G.cons T₁) Δ.lift u V.weaken) (w : Wraps G Δ V T) :
    allocSplit wv du w
      = .stop ((weakWraps (.all S B) (fun _ _ => none) w).app (gnarrow (compose wv) du)) :=
  ((split_wraps (gnarrow (compose wv) du) (weakWraps (.all S B) (fun _ _ => none) w)).trans
      (congrArg (fun r => r.subs (weakWraps (.all S B) (fun _ _ => none) w))
        (split_alloc_narrow wv du))).symm.trans
    (split_stopped _ hs)

/-- The narrowed premise has a computed frame when the premise has one. -/
theorem alloc_narrow_pos (hn : ¬ Stopped u) (wv : Wraps G Δ (.all S B) T₁)
    (du : GTy (G.cons T₁) Δ.lift u V.weaken) :
    0 < ((split du).narrow (allocHs wv)).frames.depth :=
  (narrow_depth (allocHs wv) (split du)).symm ▸ split_pos du hn

/-- **A continuation with computed frames**: the hole type and the base term of the
decomposition of the premise; the base typing is the accepted narrowing of its base typing by
the composed comparison; as many frames. -/
theorem allocSplit_frames (hn : ¬ Stopped u) (wv : Wraps G Δ (.all S B) T₁)
    (du : GTy (G.cons T₁) Δ.lift u V.weaken) (w : Wraps G Δ V T) :
    (allocSplit wv du w).T = (split du).T
      ∧ (allocSplit wv du w).base = (split du).base
      ∧ HEq (allocSplit wv du w).typing (gnarrow (compose wv) (split du).typing)
      ∧ (allocSplit wv du w).frames.depth = (split du).frames.depth :=
  ⟨(subs_pos _ (alloc_narrow_pos hn wv du) _).1.trans (narrow_T (allocHs wv) (split du)),
    (subs_base _ _).trans (narrow_base (allocHs wv) (split du)),
    (subs_pos _ (alloc_narrow_pos hn wv du) _).2.1.trans
      (narrow_typing (allocHs wv) (split du)),
    (subs_pos _ (alloc_narrow_pos hn wv du) _).2.2.trans
      (narrow_depth (allocHs wv) (split du))⟩

/-- **Its form at a premise whose computed stack is not empty**: the base typing and the
frames are narrowed, each continuation premise under its own binder; the outermost frame has
its own wrappers, narrowed, and then the weakened comparisons of the `let`. -/
theorem allocSplit_snoc (wv : Wraps G Δ (.all S B) T₁)
    (du : GTy (G.cons T₁) Δ.lift u V.weaken) (w : Wraps G Δ V T) {b₀ : Tm (s,x)}
    {T₀ T' V₀ : Ty (s,x)} {u₀ : Tm ((s,x),x)} (d₀ : GTy (G.cons T₁) Δ.lift b₀ T₀)
    (fs : Frames (G.cons T₁) Δ.lift T₀ T')
    (du₀ : GTy ((G.cons T₁).cons T') Δ.lift.lift u₀ V₀.weaken)
    (w₀ : Wraps (G.cons T₁) Δ.lift V₀ V.weaken) (hb : (Frames.snoc fs du₀ w₀).tm b₀ = u)
    (e : split du = ⟨T₀, b₀, d₀, .snoc fs du₀ w₀, hb⟩) :
    allocSplit wv du w
      = ⟨T₀.subst idS, b₀.subst idS,
          sb_gty d₀ idS (gctx_narrow (allocHs wv)) (clSub_id Δ.lift),
          .snoc (sbFrames idS (gctx_narrow (allocHs wv)) (clSub_id Δ.lift) fs)
            (sbCont du₀ idS (gctx_narrow (allocHs wv)) (clSub_id Δ.lift))
            (((sbWraps idS (gctx_narrow (allocHs wv)) (clSub_id Δ.lift) w₀).retype
                (ty_id V.weaken)).append (weakWraps (.all S B) (fun _ _ => none) w)),
          ((sbFrames_tm idS (gctx_narrow (allocHs wv)) (clSub_id Δ.lift) (.snoc fs du₀ w₀)
              b₀).trans (congrArg (fun z => Tm.subst z idS) hb)).trans (tm_id u)⟩ :=
  (congrArg
      (fun r : Split (G.cons T₁) Δ.lift u V.weaken =>
        (r.narrow (allocHs wv)).subs (weakWraps (.all S B) (fun _ _ => none) w))
      e).trans
    ((congrArg (fun r => r.subs (weakWraps (.all S B) (fun _ _ => none) w))
        (narrow_snoc (allocHs wv) d₀ fs du₀ w₀ hb)).trans
      (subs_snoc _ _ _ _ _ (weakWraps (.all S B) (fun _ _ => none) w)))

end

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-! ## Equal records -/

variable {v : Val s} {u : Tm (s,x)} {T : Ty s}

/-- The decompositions of the continuations of equal records. -/
theorem record_cont_split {r r' : LetVal γ G Δ v u T} (e : r = r') :
    HEq (split r.cont) (split r'.cont) := by
  subst e
  exact HEq.rfl

theorem record_W {r r' : LetVal γ G Δ v u T} (e : r = r') : r.W = r'.W :=
  congrArg LetVal.W e

theorem record_N {r r' : LetVal γ G Δ v u T} (e : r = r') : r.N = r'.N :=
  congrArg LetVal.N e

theorem record_store {r r' : LetVal γ G Δ v u T} (e : r = r') : HEq r.store r'.store := by
  subst e
  exact HEq.rfl

theorem record_cont {r r' : LetVal γ G Δ v u T} (e : r = r') : HEq r.cont r'.cont := by
  subst e
  exact HEq.rfl

end

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {S : Ty s} {b : Tm (s,x)}

/-! ## The accepted `letVal` -/

/-- **At the explicit input**: the decomposition of the continuation that the accepted
`letVal` returns is `allocSplit` at the displayed comparisons and continuation premise. -/
theorem split_letVal_init {B : Ty (s,x)} {T₁ : Ty s} {u : Tm (s,x)} {V T : Ty s}
    (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B) (wv : Wraps G Δ (.all S B) T₁)
    (du : GTy (G.cons T₁) Δ.lift u V.weaken) (w : Wraps G Δ V T) :
    HEq (split (letVal hγ (w.app (.ty_let (wv.app (.ty_all_intro db)) du))).cont)
      (allocSplit wv du w) :=
  (record_cont_split (letVal_init hγ db wv du w)).trans
    (heq_of_eq (split_initAlloc_cont hγ db wv du w))

/-- **At the computed base**: with the two layers of extracted parts. -/
theorem split_xinit_cont {u₀ : Tm (s,x)} {t : Tm s} {U : Ty s} (hγ : GStoreTy γ G Δ)
    (d : GTy G Δ t U) (hd : tmOK d) (hb : (split d).base = .lett (.val (.lam S b)) u₀) :
    HEq (split (letVal hγ ((split d).baseAt hb)).cont)
      (allocSplit (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
        (splitLet d hd hb).wraps) :=
  (record_cont_split (xinit_record hγ d hd hb)).trans
    (heq_of_eq
      (split_initAlloc_cont hγ (lamParts (splitLet d hd hb).init).body
        (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
        (splitLet d hd hb).wraps))

end

end AllocDecomp

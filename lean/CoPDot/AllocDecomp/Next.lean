import AllocDecomp.Record

/-!
# The returned record of an allocation and the next witness (GDOT-63, new)

With `stepOut_letFn_split`, `alloc_split_follow`, `alloc_split_nil`, `alloc_split_cons` and
`nextLetFn` of GDOT-60.  At the computed base write `P = splitLet d hd hb`,
`L = lamParts P.init`, `W = ∀(S) L.cod`, `N` for no claim, and `R` for the accepted record
`initAlloc hγ L.body L.wraps P.cont P.wraps`, which is `letVal hγ` at the computed base by the
accepted `xinit_record`.

**The returned typing.**

* `record_plugSplit`, `stepOut_letFn_alloc`: the split of the returned typing is
  `plugSplit R.cont (weakFrames W N (split d).frames)`: the surrounding frames are the computed
  frames of the input, **weakened once** into the context of the new variable.  The transports
  of the target configuration, the renaming, the context and the claims are those of
  `stepOut_letFn_split`; the declaration and the claims of the record are identified by the
  equation of records.
* `stepOut_letFn_under`: **a followed continuation**: `allocSplit L.wraps P.cont P.wraps`
  under those frames.  The frames of the continuation, narrowed, come before them.  Nothing
  is substituted for the new variable, and the continuation is not weakened.
* `stepOut_letFn_term`: **a continuation that is a path or a value**: the accepted `termSplit`
  at `R.cont` and the view of the weakened frames.
* `initAlloc_split_follow`: the same at the record itself, for any surrounding frames, by the
  accepted `alloc_split_follow`.
* `initAlloc_split_nil`, `initAlloc_split_cons`: with no surrounding frame the whole
  continuation of the record is the stopped base; with a first surrounding frame `(du', w')`
  the base is the `let` of the weakened frame `(weakCont W N du', weakWraps W N w')` around the
  continuation of the record, and the frames are the weakened rest.

**The next witness**, in the extended store `GStoreTy.lam hγ L.body`.

* `readyRecord`, `readyRecordPlug`, `record_cont_tm`, `record_plug_tm`: witnesses and
  certificates at equal records.
* `alloc_out_tm`, `alloc_cont_tm`, `alloc_init_tm`, `alloc_init_plug_tm`: the certificates of
  the output in the frames, of the continuation of `letVal`, of `R.cont` and of the output of
  `R` in the frames, **from the accepted conditional
  result `xinit_suff_tm` under the three premises of the allocation case**.
* `alloc_base_tm`, `readyAllocBase`: for a continuation with computed frames and a certified
  `(initAlloc hγ db wv du w).cont`: a witness for it is a witness for **the narrowed base
  typing `gnarrow (compose wv) (split du).typing`**, and conversely.  The certificate is an
  explicit premise here.
* `nextAllocFollow`: a followed continuation: a witness for the returned record is a witness
  for `R.cont` alone, and conversely.
* `nextAllocBody`: a continuation with computed frames: it is a witness for
  `gnarrow (compose L.wraps) (split P.cont).typing`, and conversely.
* `next_alloc_path`, `nextAllocPath`: a continuation that is a path: the located conditions
  of GDOT-60 at `R.cont` and the view of the weakened frames.

The conditions are read on narrowed typings in the extended store.  No statement derives them
from the continuation premise before the narrowing, and none says that narrowing keeps a
witness.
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
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-! ## Equal records -/

variable {v : Val s} {u : Tm (s,x)} {T : Ty s}

theorem record_cont_tm {r r' : LetVal γ G Δ v u T} (e : r = r') :
    tmOK r.cont ↔ tmOK r'.cont := by
  subst e
  exact Iff.rfl

theorem record_plug_tm {r r' : LetVal γ G Δ v u T} (e : r = r') {U : Ty s}
    (fs : Frames G Δ T U) : tmOK (allocPlug r fs) ↔ tmOK (allocPlug r' fs) := by
  subst e
  exact Iff.rfl

/-- The decompositions of the outputs of equal records under a stack. -/
theorem record_plugSplit {r r' : LetVal γ G Δ v u T} (e : r = r') {U : Ty s}
    (fs : Frames G Δ T U) :
    HEq (plugSplit r.cont (weakFrames r.W r.N fs))
      (plugSplit r'.cont (weakFrames r'.W r'.N fs)) := by
  subst e
  exact HEq.rfl

/-- **Witnesses for the continuations of equal records**, in their stores. -/
def readyRecord {r r' : LetVal γ G Δ v u T} (e : r = r') (h : tmOK r.cont)
    (h' : tmOK r'.cont) :
    (Ready r.store r.cont h → Ready r'.store r'.cont h')
      × (Ready r'.store r'.cont h' → Ready r.store r.cont h) := by
  subst e
  exact ⟨id, id⟩

/-- **Witnesses for the outputs of equal records under a stack.** -/
def readyRecordPlug {r r' : LetVal γ G Δ v u T} (e : r = r') {U : Ty s} (fs : Frames G Δ T U)
    (h : tmOK (allocPlug r fs)) (h' : tmOK (allocPlug r' fs)) :
    (Ready r.store (allocPlug r fs) h → Ready r'.store (allocPlug r' fs) h')
      × (Ready r'.store (allocPlug r' fs) h' → Ready r.store (allocPlug r fs) h) := by
  subst e
  exact ⟨id, id⟩

end

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {S : Ty s} {b : Tm (s,x)}
  {B : Ty (s,x)} {T₁ : Ty s} {u : Tm (s,x)} {V T : Ty s}

/-! ## The surrounding frames of an output of the record -/

/-- **A followed continuation under surrounding frames**: the decomposition of the
continuation of the record from its continuation premise, under the frames weakened once.  By
the accepted `alloc_split_follow`. -/
theorem initAlloc_split_follow (hfu : Follow u) (hγ : GStoreTy γ G Δ)
    (db : GTy (G.cons S) Δ.lift b B) (wv : Wraps G Δ (.all S B) T₁)
    (du : GTy (G.cons T₁) Δ.lift u V.weaken) (w : Wraps G Δ V T) {U : Ty s}
    (fs : Frames G Δ T U) :
    split (allocPlug (initAlloc hγ db wv du w) fs)
      = (allocSplit wv du w).under (weakFrames (.all S B) (fun _ _ => none) fs) :=
  (alloc_split_follow hfu (initAlloc hγ db wv du w) fs).trans
    (congrArg (fun r => r.under (weakFrames (.all S B) (fun _ _ => none) fs))
      (split_initAlloc_cont hγ db wv du w))

/-- **No surrounding frame, a continuation that is not followed**: the whole continuation of
the record is the stopped base. -/
theorem initAlloc_split_nil (hnu : ¬ Follow u) (hγ : GStoreTy γ G Δ)
    (db : GTy (G.cons S) Δ.lift b B) (wv : Wraps G Δ (.all S B) T₁)
    (du : GTy (G.cons T₁) Δ.lift u V.weaken) (w : Wraps G Δ V T) :
    split (allocPlug (initAlloc hγ db wv du w) (Frames.nil : Frames G Δ T T))
      = .stop ((weakWraps (.all S B) (fun _ _ => none) w).app (gnarrow (compose wv) du)) :=
  alloc_split_nil hnu (initAlloc hγ db wv du w)

/-- **A first surrounding frame, a continuation that is not followed**: the base is the `let`
of the weakened frame around the continuation of the record; the frames are the weakened
rest. -/
theorem initAlloc_split_cons (hnu : ¬ Follow u) (hγ : GStoreTy γ G Δ)
    (db : GTy (G.cons S) Δ.lift b B) (wv : Wraps G Δ (.all S B) T₁)
    (du : GTy (G.cons T₁) Δ.lift u V.weaken) (w : Wraps G Δ V T) {V' T' U : Ty s}
    {u' : Tm (s,x)} (du' : GTy (G.cons T) Δ.lift u' V'.weaken) (w' : Wraps G Δ V' T')
    (rest : Frames G Δ T' U) :
    split (allocPlug (initAlloc hγ db wv du w) (Frames.cons du' w' rest))
      = ⟨T'.weaken, .lett u (u'.rename (Rename.succ (k := .var)).lift),
          (weakWraps (.all S B) (fun _ _ => none) w').app
            (.ty_let
              ((weakWraps (.all S B) (fun _ _ => none) w).app (gnarrow (compose wv) du))
              (weakCont (.all S B) (fun _ _ => none) du')),
          weakFrames (.all S B) (fun _ _ => none) rest,
          (cons_tm (weakCont (.all S B) (fun _ _ => none) du')
              (weakWraps (.all S B) (fun _ _ => none) w')
              (weakFrames (.all S B) (fun _ _ => none) rest) u).symm.trans
            (congrArg (fun z => Frames.tm z u)
              (weakFrames_cons (.all S B) (fun _ _ => none) du' w' rest).symm)⟩ :=
  alloc_split_cons hnu (initAlloc hγ db wv du w) du' w' rest

/-! ## The located base of a continuation with computed frames -/

/-- The certificate of the narrowed base typing, from a certificate of the continuation of
the record. -/
theorem alloc_base_tm (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (hn : ¬ Stopped u) (wv : Wraps G Δ (.all S B) T₁)
    (du : GTy (G.cons T₁) Δ.lift u V.weaken) (w : Wraps G Δ V T)
    (hO : tmOK (initAlloc hγ db wv du w).cont) :
    tmOK (gnarrow (compose wv) (split du).typing) :=
  base_tm_of hO
    ((congrArg Split.T (split_initAlloc_cont hγ db wv du w)).trans
      (allocSplit_frames hn wv du w).1)
    ((congrArg Split.base (split_initAlloc_cont hγ db wv du w)).trans
      (allocSplit_frames hn wv du w).2.1)
    ((typing_heq_of_eq (split_initAlloc_cont hγ db wv du w)).trans
      (allocSplit_frames hn wv du w).2.2.1)

/-- **A continuation with computed frames**: in the extended store, a witness for the
continuation of the record is a witness for the accepted narrowing of the base typing of the
continuation premise, and conversely. -/
def readyAllocBase (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (hn : ¬ Stopped u) (wv : Wraps G Δ (.all S B) T₁)
    (du : GTy (G.cons T₁) Δ.lift u V.weaken) (w : Wraps G Δ V T)
    (hO : tmOK (initAlloc hγ db wv du w).cont) :
    (Ready (GStoreTy.lam hγ db) (gnarrow (compose wv) (split du).typing)
          (alloc_base_tm hγ db hn wv du w hO)
        → Ready (GStoreTy.lam hγ db) (initAlloc hγ db wv du w).cont hO)
      × (Ready (GStoreTy.lam hγ db) (initAlloc hγ db wv du w).cont hO
        → Ready (GStoreTy.lam hγ db) (gnarrow (compose wv) (split du).typing)
          (alloc_base_tm hγ db hn wv du w hO)) :=
  readyAtBase hO (gnarrow (compose wv) (split du).typing) (alloc_base_tm hγ db hn wv du w hO)
    (split_base_stopped du)
    ((congrArg Split.T (split_initAlloc_cont hγ db wv du w)).trans
      (allocSplit_frames hn wv du w).1)
    ((congrArg Split.base (split_initAlloc_cont hγ db wv du w)).trans
      (allocSplit_frames hn wv du w).2.1)
    ((typing_heq_of_eq (split_initAlloc_cont hγ db wv du w)).trans
      (allocSplit_frames hn wv du w).2.2.1)

end

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {t : Tm s} {U : Ty s}
  {hγ : GStoreTy γ G Δ} {d : GTy G Δ t U} {hd : tmOK d} {c' : PDot.Source.Conf}
  {ρ : Rename s c'.s} {S : Ty s} {b : Tm (s,x)} {u₀ : Tm (s,x)}

/-! ## The returned record of the allocation case -/

/-- **The split of the returned typing, at the accepted record of the extracted parts**: the
decomposition of its continuation plugged into the computed frames weakened once. -/
theorem stepOut_letFn_alloc (hf : fnOK hγ)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
    (hw : IsPath u₀
      → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (splitLet d hd hb).wraps).dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (split (stepOut hf (.letFn hb hn hc hw : Ready hγ d hd) hr).typing)
      (plugSplit
        (initAlloc hγ (lamParts (splitLet d hd hb).init).body
          (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
          (splitLet d hd hb).wraps).cont
        (weakFrames (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (split d).frames)) :=
  (stepOut_letFn_split hf hb hn hc hw hr).trans
    (record_plugSplit (xinit_record hγ d hd hb) (split d).frames)

/-- **A followed continuation**: the decomposition of the continuation of the record from the
extracted continuation premise, under the computed frames weakened once. -/
theorem stepOut_letFn_under (hf : fnOK hγ) (hfu : Follow u₀)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
    (hw : IsPath u₀
      → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (splitLet d hd hb).wraps).dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (split (stepOut hf (.letFn hb hn hc hw : Ready hγ d hd) hr).typing)
      ((allocSplit (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
          (splitLet d hd hb).wraps).under
        (weakFrames (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (split d).frames)) :=
  (stepOut_letFn_alloc hf hb hn hc hw hr).trans
    (heq_of_eq
      ((plugSplit_follow hfu _ _).trans
        (congrArg
          (fun r => r.under
            (weakFrames (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
              (split d).frames))
          (split_initAlloc_cont hγ (lamParts (splitLet d hd hb).init).body
            (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
            (splitLet d hd hb).wraps))))

/-- **A continuation that is a path or a value**: the accepted decomposition of GDOT-60 at the
continuation of the record and the view of the weakened frames. -/
theorem stepOut_letFn_term (hf : fnOK hγ) (hnu : ¬ Follow u₀)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
    (hw : IsPath u₀
      → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (splitLet d hd hb).wraps).dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (split (stepOut hf (.letFn hb hn hc hw : Ready hγ d hd) hr).typing)
      (termSplit
        (initAlloc hγ (lamParts (splitLet d hd hb).init).body
          (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
          (splitLet d hd hb).wraps).cont
        (weakFrames (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (split d).frames).view) :=
  (stepOut_letFn_alloc hf hb hn hc hw hr).trans (heq_of_eq (plugSplit_term hnu _ _))

/-! ## The certificates, from the accepted conditional result -/

/-- The output in the computed frames is certified, under the three premises of the
allocation case. -/
theorem alloc_out_tm (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
    (hw : IsPath u₀
      → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (splitLet d hd hb).wraps).dcl) :
    tmOK (allocPlug (letVal hγ ((split d).baseAt hb)) (split d).frames) :=
  xinit_suff_tm hγ d hd hb hn hc hw

/-- The continuation of the accepted `letVal` is certified, under those premises. -/
theorem alloc_cont_tm (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
    (hw : IsPath u₀
      → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (splitLet d hd hb).wraps).dcl) :
    tmOK (letVal hγ ((split d).baseAt hb)).cont :=
  ((allocPlug_iff (letVal hγ ((split d).baseAt hb)) (split d).frames).mp
    (alloc_out_tm hγ d hd hb hn hc hw)).1

/-- The continuation of the record of the extracted parts is certified, under those
premises. -/
theorem alloc_init_tm (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
    (hw : IsPath u₀
      → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (splitLet d hd hb).wraps).dcl) :
    tmOK (initAlloc hγ (lamParts (splitLet d hd hb).init).body
      (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
      (splitLet d hd hb).wraps).cont :=
  (record_cont_tm (xinit_record hγ d hd hb)).mp (alloc_cont_tm hγ d hd hb hn hc hw)

/-! ## The next witness -/

/-- **A followed continuation**: a witness for the returned record is a witness for the
continuation of the record alone, in the extended store, and conversely. -/
def nextAllocFollow (hf : fnOK hγ) (hfu : Follow u₀)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
    (hw : IsPath u₀
      → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (splitLet d hd hb).wraps).dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    (Ready (GStoreTy.lam hγ (lamParts (splitLet d hd hb).init).body)
          (initAlloc hγ (lamParts (splitLet d hd hb).init).body
            (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
            (splitLet d hd hb).wraps).cont
          (alloc_init_tm hγ d hd hb hn hc hw)
        → Next (stepOut hf (.letFn hb hn hc hw : Ready hγ d hd) hr))
      × (Next (stepOut hf (.letFn hb hn hc hw : Ready hγ d hd) hr)
        → Ready (GStoreTy.lam hγ (lamParts (splitLet d hd hb).init).body)
          (initAlloc hγ (lamParts (splitLet d hd hb).init).body
            (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
            (splitLet d hd hb).wraps).cont
          (alloc_init_tm hγ d hd hb hn hc hw)) :=
  ⟨fun r =>
      (nextLetFn hf hb hn hc hw hr).1
        (readyUnder hfu (letVal hγ ((split d).baseAt hb)).cont
          (alloc_cont_tm hγ d hd hb hn hc hw)
          (weakFrames (letVal hγ ((split d).baseAt hb)).W (letVal hγ ((split d).baseAt hb)).N
            (split d).frames)
          (red_xinit hf d hd hb hn hc hw hr).2.2.2
          ((readyRecord (xinit_record hγ d hd hb) (alloc_cont_tm hγ d hd hb hn hc hw)
            (alloc_init_tm hγ d hd hb hn hc hw)).2 r)),
    fun r =>
      (readyRecord (xinit_record hγ d hd hb) (alloc_cont_tm hγ d hd hb hn hc hw)
          (alloc_init_tm hγ d hd hb hn hc hw)).1
        (readyOf hfu (letVal hγ ((split d).baseAt hb)).cont
          (alloc_cont_tm hγ d hd hb hn hc hw)
          (weakFrames (letVal hγ ((split d).baseAt hb)).W (letVal hγ ((split d).baseAt hb)).N
            (split d).frames)
          (red_xinit hf d hd hb hn hc hw hr).2.2.2 ((nextLetFn hf hb hn hc hw hr).2 r))⟩

/-- **A continuation with computed frames**: a witness for the returned record is a witness,
in the extended store, for the accepted narrowing of the base typing of the extracted
continuation premise by the composed comparisons of the initializer, and conversely. -/
def nextAllocBody (hf : fnOK hγ) (hnu : ¬ Stopped u₀)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
    (hw : IsPath u₀
      → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (splitLet d hd hb).wraps).dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    (Ready (GStoreTy.lam hγ (lamParts (splitLet d hd hb).init).body)
          (gnarrow (compose (lamParts (splitLet d hd hb).init).wraps)
            (split (splitLet d hd hb).cont).typing)
          (alloc_base_tm hγ (lamParts (splitLet d hd hb).init).body hnu
            (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
            (splitLet d hd hb).wraps (alloc_init_tm hγ d hd hb hn hc hw))
        → Next (stepOut hf (.letFn hb hn hc hw : Ready hγ d hd) hr))
      × (Next (stepOut hf (.letFn hb hn hc hw : Ready hγ d hd) hr)
        → Ready (GStoreTy.lam hγ (lamParts (splitLet d hd hb).init).body)
          (gnarrow (compose (lamParts (splitLet d hd hb).init).wraps)
            (split (splitLet d hd hb).cont).typing)
          (alloc_base_tm hγ (lamParts (splitLet d hd hb).init).body hnu
            (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
            (splitLet d hd hb).wraps (alloc_init_tm hγ d hd hb hn hc hw))) :=
  ⟨fun r =>
      (nextAllocFollow hf (follow_of_not_stopped hnu) hb hn hc hw hr).1
        ((readyAllocBase hγ (lamParts (splitLet d hd hb).init).body hnu
          (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
          (splitLet d hd hb).wraps (alloc_init_tm hγ d hd hb hn hc hw)).1 r),
    fun r =>
      (readyAllocBase hγ (lamParts (splitLet d hd hb).init).body hnu
          (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
          (splitLet d hd hb).wraps (alloc_init_tm hγ d hd hb hn hc hw)).2
        ((nextAllocFollow hf (follow_of_not_stopped hnu) hb hn hc hw hr).2 r)⟩

/-- The output of the record of the extracted parts in the computed frames is certified, under
the three premises. -/
theorem alloc_init_plug_tm (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
    (hw : IsPath u₀
      → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (splitLet d hd hb).wraps).dcl) :
    tmOK (allocPlug
      (initAlloc hγ (lamParts (splitLet d hd hb).init).body
        (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
        (splitLet d hd hb).wraps)
      (split d).frames) :=
  (record_plug_tm (xinit_record hγ d hd hb) (split d).frames).mp
    (alloc_out_tm hγ d hd hb hn hc hw)

/-- **A continuation that is a path**: every witness for the returned record has the
conditions that GDOT-60 locates at the continuation of the record and the view of the
weakened frames. -/
theorem next_alloc_path (hf : fnOK hγ) {q : Path (s,x)}
    (hb : (split d).base = .lett (.val (.lam S b)) (.path q))
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
    (hw : IsPath (.path q : Tm (s,x))
      → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (splitLet d hd hb).wraps).dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    Next (stepOut hf (.letFn hb hn hc hw : Ready hγ d hd) hr) →
      pathCond
        (initAlloc hγ (lamParts (splitLet d hd hb).init).body
          (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
          (splitLet d hd hb).wraps).cont
        (weakFrames (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (split d).frames).view :=
  fun r =>
    ready_path_view (hγ := GStoreTy.lam hγ (lamParts (splitLet d hd hb).init).body)
      (initAlloc hγ (lamParts (splitLet d hd hb).init).body
        (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
        (splitLet d hd hb).wraps).cont
      (weakFrames (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
        (split d).frames).view
      (alloc_init_plug_tm hγ d hd hb hn hc hw)
      ((readyRecordPlug (xinit_record hγ d hd hb) (split d).frames
          (red_xinit hf d hd hb hn hc hw hr).2.2.2 (alloc_init_plug_tm hγ d hd hb hn hc hw)).1
        ((nextLetFn hf hb hn hc hw hr).2 r))

/-- The witness for the returned record, from those conditions. -/
def nextAllocPath (hf : fnOK hγ) {q : Path (s,x)}
    (hb : (split d).base = .lett (.val (.lam S b)) (.path q))
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
    (hw : IsPath (.path q : Tm (s,x))
      → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (splitLet d hd hb).wraps).dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ)
    (hp : pathCond
      (initAlloc hγ (lamParts (splitLet d hd hb).init).body
        (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
        (splitLet d hd hb).wraps).cont
      (weakFrames (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
        (split d).frames).view) :
    Next (stepOut hf (.letFn hb hn hc hw : Ready hγ d hd) hr) :=
  (nextLetFn hf hb hn hc hw hr).1
    ((readyRecordPlug (xinit_record hγ d hd hb) (split d).frames
        (red_xinit hf d hd hb hn hc hw hr).2.2.2 (alloc_init_plug_tm hγ d hd hb hn hc hw)).2
      (readyPathView (GStoreTy.lam hγ (lamParts (splitLet d hd hb).init).body)
        (initAlloc hγ (lamParts (splitLet d hd hb).init).body
          (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
          (splitLet d hd hb).wraps).cont
        (weakFrames (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (split d).frames).view
        (alloc_init_plug_tm hγ d hd hb hn hc hw) hp))

end

end AllocDecomp

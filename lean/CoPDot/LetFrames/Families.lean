import LetFrames.Frames

/-!
# The accepted primitive steps under a stack of `let` frames (GDOT-55, new)

For each of the four accepted primitive steps, the input is the accepted base input plugged
into a stack `fs` of frames (`LetFrames/Frames.lean`), and the output is the accepted base
output plugged into the frames.  The certificate of the plugged input gives the certificate of
the base input and those of the frames (`plug_iff`); the certificate of the base output comes
from the accepted base theorem, with all its premises.  **No condition on the comparisons of
the frames.**  The base family is an explicit choice; no agreement between families and no
uniqueness of a decomposition is stated.

**1. A wrapped call at the declared function type** (GDOT-50).  Output
`fs.plug (declWrapOut …)`, or `fs.plug (declPartsOut …)` on an actual inner derivation.
`frames_decl_iff`, `frames_decl_tm`, `frames_parts_tm`, `frames_parts_of_eq`; premises
`GStoreTy`, `fnOK`, the certificate of the plugged input, the base wrapper condition.

**2. A wrapped call through one comparison of function types** (GDOT-50 over GDOT-49).  Output
`fs.plug (cmpWrapOut …)`.  `frames_cmp_tm`; the three transport conditions of GDOT-49 and the
base wrapper condition are kept.

**3. A wrapped `let` of a path** (GDOT-52).  Output `fs.plug (letPathWrapOut …)`.
`frames_path_tm` with the image row and the base wrapper condition; `frames_path_tm_plain` at
a bound type in the row `plain`; `frames_path_of_eq`, `frames_path_plain_of_eq`.  No store
typing.

**4. The allocation of a function value typed by the introduction rule** (GDOT-51).  The
frames are weakened once.  For any record `r` of the accepted extension, `allocPlug r fs` is
`(weakFrames r.W r.N fs).plug r.cont`: in the context `G, h : r.W` and the claims `Δ, r.N`, a
typing of the weakened stack around the inner continuation, at the result type weakened once.

* `allocPlug_iff`: its certificate is that of `r.cont` and those of the **weakened**
  continuation premises of the frames.  `allocPlug_cont_iff`: given certified original frames,
  it is certified exactly when `r.cont` is.  `allocPlug_not_tm`.
* At `r = letVal hγ d₀`, under the certificate of the plugged input: `frames_alloc_fn`
  (`fnOK r.store`, no comparison condition), `frames_alloc_out_iff` (the output, and
  `r.cont`), `frames_alloc_iff` (the exact condition on the weakened base comparisons, by
  GDOT-51), `frames_alloc_tm`, `frames_alloc_tm_orig` (the original base comparisons; one way),
  `frames_alloc_tm_uniform`, `frames_alloc_certified`, `frames_alloc_of_eq`.

**Compatibility.**  With no frame, each output is the accepted root output (`plug_nil`,
`allocPlug_nil`).  With one frame, it is the output of GDOT-53 or GDOT-54: `frames_decl_one`,
`frames_parts_one`, `frames_cmp_one`, `frames_path_one`, `allocPlug_one`; one more frame:
`allocPlug_snoc`.

**The pinned steps.**  The constructed step through the whole stack (`frames_app_step`,
`frames_path_step`, `frames_alloc_step`) and, for any step of the plugged input, its target,
its renaming and the certificates (`red_frames_decl`, `red_frames_parts`, `red_frames_cmp`,
`red_frames_path`, `red_frames_alloc`), by `frames_det_id` and `frames_det_succ`, that is, by
`Red.det`.  At a call and at a path binding the renaming is the identity and the frames are
unchanged; at the allocation it is `Rename.succ` and the target is the weakened stack.  The
path-binding results take no store typing.
-/

namespace LetFrames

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

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-! ## 1. A wrapped call at the declared function type -/

/-- **The exact condition**, at a wrapped call at the declared function type under a stack. -/
theorem frames_decl_iff {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T' : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T')) (hx : G.lookup x = .all S T')
    {p : Path s} (d₂ : GTy G Δ (.path p) S) {T U : Ty s} (wIn : Wraps G Δ (T'.substPath p) T)
    (fs : Frames G Δ T U) (hd : tmOK (fs.plug (wIn.app (.ty_all_elim df d₂)))) :
    tmOK (fs.plug (declWrapOut hγ df hx d₂ wIn)) ↔ (IsPath (fnBody hγ x hx).body → wIn.dcl) :=
  (plug_out_iff fs (wIn.app (.ty_all_elim df d₂)) (declWrapOut hγ df hx d₂ wIn) hd).trans
    (decl_wrap_iff hf df hx d₂ wIn ((plug_iff fs (wIn.app (.ty_all_elim df d₂))).mp hd).1)

/-- **The output under a stack is certified.** -/
theorem frames_decl_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T' : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T')) (hx : G.lookup x = .all S T')
    {p : Path s} (d₂ : GTy G Δ (.path p) S) {T U : Ty s} (wIn : Wraps G Δ (T'.substPath p) T)
    (fs : Frames G Δ T U) (hd : tmOK (fs.plug (wIn.app (.ty_all_elim df d₂))))
    (hw : IsPath (fnBody hγ x hx).body → wIn.dcl) :
    tmOK (fs.plug (declWrapOut hγ df hx d₂ wIn)) :=
  (frames_decl_iff hf df hx d₂ wIn fs hd).mpr hw

/-- With one frame it is the output of GDOT-53. -/
theorem frames_decl_one (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T' : Ty (s,x)}
    (df : GTy G Δ (.path (.var x)) (.all S T')) (hx : G.lookup x = .all S T') {p : Path s}
    (d₂ : GTy G Δ (.path p) S) {T : Ty s} (wIn : Wraps G Δ (T'.substPath p) T) {u : Tm (s,x)}
    {V U : Ty s} (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U) :
    (Frames.snoc .nil du wOut).plug (declWrapOut hγ df hx d₂ wIn)
      = letDeclOut hγ df hx d₂ wIn du wOut := rfl

/-- **On an actual inner derivation**: the output computed from its parts, under a stack. -/
theorem frames_parts_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {p : Path s}
    {T U : Ty s} (d₀ : GTy G Δ (.app (.var x) p) T)
    (hx : G.lookup x = .all (appParts d₀).dom (appParts d₀).res) (fs : Frames G Δ T U)
    (hd : tmOK (fs.plug d₀))
    (hw : IsPath (fnBody hγ x hx).body → (appParts d₀).wraps.dcl) :
    tmOK (fs.plug (declPartsOut hγ d₀ hx)) :=
  plug_out_tm fs d₀ (declPartsOut hγ d₀ hx) hd
    (declParts_tm hf d₀ hx ((plug_iff fs d₀).mp hd).1 hw)

/-- **For a derivation equal to a plugged call.**  The conclusion is about the output computed
from the given inner derivation and frames. -/
theorem frames_parts_of_eq {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var}
    {p : Path s} {T U : Ty s} (d₀ : GTy G Δ (.app (.var x) p) T)
    (hx : G.lookup x = .all (appParts d₀).dom (appParts d₀).res) (fs : Frames G Δ T U)
    (d : GTy G Δ (fs.tm (.app (.var x) p)) U) (he : d = fs.plug d₀) (hd : tmOK d)
    (hw : IsPath (fnBody hγ x hx).body → (appParts d₀).wraps.dcl) :
    tmOK (fs.plug (declPartsOut hγ d₀ hx)) := by
  subst he
  exact frames_parts_tm hf d₀ hx fs hd hw

/-- With one frame it is the output of GDOT-53. -/
theorem frames_parts_one (hγ : GStoreTy γ G Δ) {x : BVar s .var} {p : Path s} {T : Ty s}
    (d₀ : GTy G Δ (.app (.var x) p) T)
    (hx : G.lookup x = .all (appParts d₀).dom (appParts d₀).res) {u : Tm (s,x)} {V U : Ty s}
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U) :
    (Frames.snoc .nil du wOut).plug (declPartsOut hγ d₀ hx) = letPartsOut hγ d₀ hx du wOut :=
  rfl

/-- **The constructed step of a call under a stack**: the identity renaming, the frames
unchanged. -/
theorem frames_app_step (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T' : Ty (s,x)}
    (hx : G.lookup x = .all S T') (p : Path s) {T U : Ty s} (fs : Frames G Δ T U) :
    PDot.Source.Red ⟨s, γ, fs.tm (.app (.var x) p)⟩
      ⟨s, γ, fs.tm ((fnBody hγ x hx).body.substPath p)⟩ Rename.id :=
  frames_step_id (entry_step hγ hx p) fs

/-- **Any step of a plugged call at the declared function type**: its target, its renaming and
the certificate of the output. -/
theorem red_frames_decl (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T' : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T')) (hx : G.lookup x = .all S T')
    {p : Path s} (d₂ : GTy G Δ (.path p) S) {T U : Ty s} (wIn : Wraps G Δ (T'.substPath p) T)
    (fs : Frames G Δ T U) (hd : tmOK (fs.plug (wIn.app (.ty_all_elim df d₂))))
    (hw : IsPath (fnBody hγ x hx).body → wIn.dcl)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, fs.tm (.app (.var x) p)⟩ c' ρ) :
    c' = ⟨s, γ, fs.tm ((fnBody hγ x hx).body.substPath p)⟩ ∧ HEq ρ (Rename.id : Rename s s)
      ∧ tmOK (fs.plug (declWrapOut hγ df hx d₂ wIn)) :=
  ⟨(frames_det_id (entry_step hγ hx p) fs hr).1, (frames_det_id (entry_step hγ hx p) fs hr).2,
    frames_decl_tm hf df hx d₂ wIn fs hd hw⟩

/-- **Any step of a plugged call**, on an actual inner derivation. -/
theorem red_frames_parts (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {x : BVar s .var} {p : Path s}
    {T U : Ty s} (d₀ : GTy G Δ (.app (.var x) p) T)
    (hx : G.lookup x = .all (appParts d₀).dom (appParts d₀).res) (fs : Frames G Δ T U)
    (hd : tmOK (fs.plug d₀))
    (hw : IsPath (fnBody hγ x hx).body → (appParts d₀).wraps.dcl)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, fs.tm (.app (.var x) p)⟩ c' ρ) :
    c' = ⟨s, γ, fs.tm ((fnBody hγ x hx).body.substPath p)⟩ ∧ HEq ρ (Rename.id : Rename s s)
      ∧ tmOK (fs.plug (declPartsOut hγ d₀ hx)) :=
  ⟨(frames_det_id (entry_step hγ hx p) fs hr).1, (frames_det_id (entry_step hγ hx p) fs hr).2,
    frames_parts_tm hf d₀ hx fs hd hw⟩

/-! ## 2. A wrapped call through one comparison of function types -/

/-- **The output under a stack is certified**, with the premises of GDOT-49 and GDOT-50. -/
theorem frames_cmp_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂)
    {T U : Ty s} (wIn : Wraps G Δ (T₂.substPath p) T) (fs : Frames G Δ T U)
    (hd : tmOK (fs.plug (wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁)
    (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    (hw : IsPath (fnBody hγ x hx).body → wIn.dcl) :
    tmOK (fs.plug (cmpWrapOut hγ hx c₁ c₂ d₂ wIn)) :=
  plug_out_tm fs (wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (cmpWrapOut hγ hx c₁ c₂ d₂ wIn) hd
    (cmp_wrap_tm hf hx df₀ c₁ c₂ d₂ wIn
      ((plug_iff fs (wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))).mp hd).1
      hn h₁ h₂ hw)

/-- With one frame it is the output of GDOT-53. -/
theorem frames_cmp_one (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) {T : Ty s}
    (wIn : Wraps G Δ (T₂.substPath p) T) {u : Tm (s,x)} {V U : Ty s}
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U) :
    (Frames.snoc .nil du wOut).plug (cmpWrapOut hγ hx c₁ c₂ d₂ wIn)
      = letCmpOut hγ hx c₁ c₂ d₂ wIn du wOut := rfl

/-- **Any step of a plugged call through one comparison of function types.** -/
theorem red_frames_cmp (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂)
    {T U : Ty s} (wIn : Wraps G Δ (T₂.substPath p) T) (fs : Frames G Δ T U)
    (hd : tmOK (fs.plug (wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁)
    (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    (hw : IsPath (fnBody hγ x hx).body → wIn.dcl)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, fs.tm (.app (.var x) p)⟩ c' ρ) :
    c' = ⟨s, γ, fs.tm ((fnBody hγ x hx).body.substPath p)⟩ ∧ HEq ρ (Rename.id : Rename s s)
      ∧ tmOK (fs.plug (cmpWrapOut hγ hx c₁ c₂ d₂ wIn)) :=
  ⟨(frames_det_id (entry_step hγ hx p) fs hr).1, (frames_det_id (entry_step hγ hx p) fs hr).2,
    frames_cmp_tm hf hx df₀ c₁ c₂ d₂ wIn fs hd hn h₁ h₂ hw⟩

end

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-! ## 3. A wrapped `let` of a path -/

/-- **The output under a stack is certified**, with the image row and the base wrapper
condition of GDOT-52. -/
theorem frames_path_tm {p : Path s} {T₀ : Ty s} {u₀ : Tm (s,x)} {V₀ T U : Ty s}
    (dp : GTy G Δ (.path p) T₀) (du₀ : GTy (G.cons T₀) Δ.lift u₀ V₀.weaken)
    (wIn : Wraps G Δ V₀ T) (fs : Frames G Δ T U)
    (hd : tmOK (fs.plug (wIn.app (.ty_let dp du₀)))) (hI : imgOK T₀ dp)
    (hw : IsPath u₀ → wIn.dcl) : tmOK (fs.plug (letPathWrapOut dp du₀ wIn)) :=
  plug_out_tm fs (wIn.app (.ty_let dp du₀)) (letPathWrapOut dp du₀ wIn) hd
    (let_path_wrap_tm dp du₀ wIn ((plug_iff fs (wIn.app (.ty_let dp du₀))).mp hd).1 hI hw)

/-- **At a bound type in the row `plain`** the image row follows from the certificate of the
plugged input. -/
theorem frames_path_tm_plain {p : Path s} {T₀ : Ty s} {u₀ : Tm (s,x)} {V₀ T U : Ty s}
    (dp : GTy G Δ (.path p) T₀) (du₀ : GTy (G.cons T₀) Δ.lift u₀ V₀.weaken)
    (wIn : Wraps G Δ V₀ T) (fs : Frames G Δ T U)
    (hd : tmOK (fs.plug (wIn.app (.ty_let dp du₀)))) (hn : need T₀ = .plain)
    (hw : IsPath u₀ → wIn.dcl) : tmOK (fs.plug (letPathWrapOut dp du₀ wIn)) :=
  plug_out_tm fs (wIn.app (.ty_let dp du₀)) (letPathWrapOut dp du₀ wIn) hd
    (let_path_wrap_tm_plain dp du₀ wIn ((plug_iff fs (wIn.app (.ty_let dp du₀))).mp hd).1 hn
      hw)

/-- **For a derivation equal to a plugged `let` of a path.** -/
theorem frames_path_of_eq {p : Path s} {T₀ : Ty s} {u₀ : Tm (s,x)} {V₀ T U : Ty s}
    (dp : GTy G Δ (.path p) T₀) (du₀ : GTy (G.cons T₀) Δ.lift u₀ V₀.weaken)
    (wIn : Wraps G Δ V₀ T) (fs : Frames G Δ T U)
    (d : GTy G Δ (fs.tm (.lett (.path p) u₀)) U) (he : d = fs.plug (wIn.app (.ty_let dp du₀)))
    (hd : tmOK d) (hI : imgOK T₀ dp) (hw : IsPath u₀ → wIn.dcl) :
    tmOK (fs.plug (letPathWrapOut dp du₀ wIn)) := by
  subst he
  exact frames_path_tm dp du₀ wIn fs hd hI hw

/-- The same at a bound type in the row `plain`. -/
theorem frames_path_plain_of_eq {p : Path s} {T₀ : Ty s} {u₀ : Tm (s,x)} {V₀ T U : Ty s}
    (dp : GTy G Δ (.path p) T₀) (du₀ : GTy (G.cons T₀) Δ.lift u₀ V₀.weaken)
    (wIn : Wraps G Δ V₀ T) (fs : Frames G Δ T U)
    (d : GTy G Δ (fs.tm (.lett (.path p) u₀)) U) (he : d = fs.plug (wIn.app (.ty_let dp du₀)))
    (hd : tmOK d) (hn : need T₀ = .plain) (hw : IsPath u₀ → wIn.dcl) :
    tmOK (fs.plug (letPathWrapOut dp du₀ wIn)) := by
  subst he
  exact frames_path_tm_plain dp du₀ wIn fs hd hn hw

/-- With one frame it is the output of GDOT-53. -/
theorem frames_path_one {p : Path s} {T₀ : Ty s} {u₀ : Tm (s,x)} {V₀ T : Ty s}
    (dp : GTy G Δ (.path p) T₀) (du₀ : GTy (G.cons T₀) Δ.lift u₀ V₀.weaken)
    (wIn : Wraps G Δ V₀ T) {u : Tm (s,x)} {V U : Ty s}
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U) :
    (Frames.snoc .nil du wOut).plug (letPathWrapOut dp du₀ wIn)
      = letPathInOut dp du₀ wIn du wOut := rfl

/-- **The constructed step of a `let` of a path under a stack**, in any store. -/
theorem frames_path_step (γ : Store s) (p : Path s) (u₀ : Tm (s,x)) {T U : Ty s}
    (fs : Frames G Δ T U) :
    PDot.Source.Red ⟨s, γ, fs.tm (.lett (.path p) u₀)⟩ ⟨s, γ, fs.tm (u₀.substPath p)⟩
      Rename.id :=
  frames_step_id .red_let_path fs

/-- **Any step of a plugged `let` of a path**, in any store: its target, its renaming and the
certificate of the output. -/
theorem red_frames_path {γ : Store s} {p : Path s} {T₀ : Ty s} {u₀ : Tm (s,x)}
    {V₀ T U : Ty s} (dp : GTy G Δ (.path p) T₀) (du₀ : GTy (G.cons T₀) Δ.lift u₀ V₀.weaken)
    (wIn : Wraps G Δ V₀ T) (fs : Frames G Δ T U)
    (hd : tmOK (fs.plug (wIn.app (.ty_let dp du₀)))) (hI : imgOK T₀ dp)
    (hw : IsPath u₀ → wIn.dcl) {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, fs.tm (.lett (.path p) u₀)⟩ c' ρ) :
    c' = ⟨s, γ, fs.tm (u₀.substPath p)⟩ ∧ HEq ρ (Rename.id : Rename s s)
      ∧ tmOK (fs.plug (letPathWrapOut dp du₀ wIn)) :=
  ⟨(frames_det_id (γ := γ) .red_let_path fs hr).1,
    (frames_det_id (γ := γ) .red_let_path fs hr).2, frames_path_tm dp du₀ wIn fs hd hI hw⟩

end

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-! ## 4. The allocation of a function value -/

/-- **The output of an allocation under a stack, from the record of the extension**: the
continuation of the record, plugged into the stack weakened once by the declaration and the
claims of the record. -/
def allocPlug {v : Val s} {u₀ : Tm (s,x)} {T U : Ty s} (r : LetVal γ G Δ v u₀ T)
    (fs : Frames G Δ T U) :
    GTy (G.cons r.W) (Δ.cons r.N) ((weakFrames r.W r.N fs).tm u₀) U.weaken :=
  (weakFrames r.W r.N fs).plug r.cont

/-- No frame: the continuation of the record. -/
theorem allocPlug_nil {v : Val s} {u₀ : Tm (s,x)} {T : Ty s} (r : LetVal γ G Δ v u₀ T) :
    allocPlug r .nil = r.cont := rfl

/-- **One frame**: the output of GDOT-54. -/
theorem allocPlug_one {v : Val s} {u₀ : Tm (s,x)} {T : Ty s} (r : LetVal γ G Δ v u₀ T)
    {u : Tm (s,x)} {V U : Ty s} (du : GTy (G.cons T) Δ.lift u V.weaken)
    (wOut : Wraps G Δ V U) :
    allocPlug r (.snoc .nil du wOut) = letAllocOut r du wOut := rfl

/-- One more outer frame. -/
theorem allocPlug_snoc {v : Val s} {u₀ : Tm (s,x)} {T T' : Ty s} (r : LetVal γ G Δ v u₀ T)
    (fs : Frames G Δ T T') {u : Tm (s,x)} {V U : Ty s}
    (du : GTy (G.cons T') Δ.lift u V.weaken) (w : Wraps G Δ V U) :
    allocPlug r (.snoc fs du w)
      = (weakWraps r.W r.N w).app (.ty_let (allocPlug r fs) (weakCont r.W r.N du)) := rfl

/-- **The certificate of the output, for any record**: that of the continuation of the record
and those of the weakened continuation premises of the frames. -/
theorem allocPlug_iff {v : Val s} {u₀ : Tm (s,x)} {T U : Ty s} (r : LetVal γ G Δ v u₀ T)
    (fs : Frames G Δ T U) :
    tmOK (allocPlug r fs) ↔ tmOK r.cont ∧ (weakFrames r.W r.N fs).ok :=
  plug_iff (weakFrames r.W r.N fs) r.cont

/-- **Given certified original frames, the output is certified exactly when the continuation
of the record is.** -/
theorem allocPlug_cont_iff {v : Val s} {u₀ : Tm (s,x)} {T U : Ty s}
    (r : LetVal γ G Δ v u₀ T) (fs : Frames G Δ T U) (hfs : fs.ok) :
    tmOK (allocPlug r fs) ↔ tmOK r.cont :=
  weak_plug_out_iff r.W r.N fs hfs r.cont

/-- **An uncertified continuation of the record gives an uncertified output under any
stack.** -/
theorem allocPlug_not_tm {v : Val s} {u₀ : Tm (s,x)} {T U : Ty s} (r : LetVal γ G Δ v u₀ T)
    (fs : Frames G Δ T U) (h : ¬ tmOK r.cont) : ¬ tmOK (allocPlug r fs) :=
  plug_not_tm (weakFrames r.W r.N fs) r.cont h

end

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {S : Ty s} {b : Tm (s,x)}
  {B : Ty (s,x)} {u₀ : Tm (s,x)} {R T U : Ty s}

/-- **The certificate of the plugged input gives that of the base `let` and those of the
frames.** -/
theorem frames_alloc_parts (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R T)
    (fs : Frames G Δ T U)
    (hd : tmOK (fs.plug (wIn.app (.ty_let (.ty_all_intro db) du₀)))) :
    tmOK (wIn.app (.ty_let (.ty_all_intro db) du₀)) ∧ fs.ok :=
  (plug_iff fs (wIn.app (.ty_let (.ty_all_intro db) du₀))).mp hd

/-- **The function entries of the extended store are certified**, with no condition on any
comparison. -/
theorem frames_alloc_fn {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R T)
    (fs : Frames G Δ T U)
    (hd : tmOK (fs.plug (wIn.app (.ty_let (.ty_all_intro db) du₀)))) :
    fnOK (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))).store :=
  wrap_alloc_fn hf db du₀ wIn (frames_alloc_parts db du₀ wIn fs hd).1

/-- **The output is certified exactly when the continuation that the extension returns is.** -/
theorem frames_alloc_out_iff (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R T)
    (fs : Frames G Δ T U)
    (hd : tmOK (fs.plug (wIn.app (.ty_let (.ty_all_intro db) du₀)))) :
    tmOK (allocPlug (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))) fs)
      ↔ tmOK (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))).cont :=
  allocPlug_cont_iff _ fs (frames_alloc_parts db du₀ wIn fs hd).2

/-- **The exact condition**: when the base continuation term is a path, every weakened base
comparison is in the spine class.  Nothing is asked of the frames. -/
theorem frames_alloc_iff (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R T)
    (fs : Frames G Δ T U)
    (hd : tmOK (fs.plug (wIn.app (.ty_let (.ty_all_intro db) du₀)))) :
    tmOK (allocPlug (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))) fs)
      ↔ (IsPath u₀ → (weakWraps (.all S B) (fun _ _ => none) wIn).dcl) :=
  (frames_alloc_out_iff hγ db du₀ wIn fs hd).trans
    (wrap_alloc_iff hγ db du₀ wIn (frames_alloc_parts db du₀ wIn fs hd).1)

/-- **The output under a stack is certified**, from the exact condition. -/
theorem frames_alloc_tm (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R T)
    (fs : Frames G Δ T U)
    (hd : tmOK (fs.plug (wIn.app (.ty_let (.ty_all_intro db) du₀))))
    (hw : IsPath u₀ → (weakWraps (.all S B) (fun _ _ => none) wIn).dcl) :
    tmOK (allocPlug (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))) fs) :=
  (frames_alloc_iff hγ db du₀ wIn fs hd).mpr hw

/-- **Sufficient, with the original base comparisons.**  One direction only. -/
theorem frames_alloc_tm_orig (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R T)
    (fs : Frames G Δ T U)
    (hd : tmOK (fs.plug (wIn.app (.ty_let (.ty_all_intro db) du₀))))
    (hw : IsPath u₀ → wIn.dcl) :
    tmOK (allocPlug (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))) fs) :=
  frames_alloc_tm hγ db du₀ wIn fs hd (fun hp => weak_dcl _ _ wIn (hw hp))

/-- **The uniform corollary.** -/
theorem frames_alloc_tm_uniform (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R T)
    (fs : Frames G Δ T U)
    (hd : tmOK (fs.plug (wIn.app (.ty_let (.ty_all_intro db) du₀)))) (hw : wIn.dcl) :
    tmOK (allocPlug (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))) fs) :=
  frames_alloc_tm_orig hγ db du₀ wIn fs hd (fun _ => hw)

/-- **The store and the output, together.** -/
theorem frames_alloc_certified {hγ : GStoreTy γ G Δ} (hf : fnOK hγ)
    (db : GTy (G.cons S) Δ.lift b B) (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken)
    (wIn : Wraps G Δ R T) (fs : Frames G Δ T U)
    (hd : tmOK (fs.plug (wIn.app (.ty_let (.ty_all_intro db) du₀))))
    (hw : IsPath u₀ → (weakWraps (.all S B) (fun _ _ => none) wIn).dcl) :
    fnOK (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))).store ∧
      tmOK (allocPlug (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))) fs) :=
  ⟨frames_alloc_fn hf db du₀ wIn fs hd, frames_alloc_tm hγ db du₀ wIn fs hd hw⟩

/-- **For derivations equal to the displayed forms.**  The conclusion is about the accepted
extension at the given base derivation. -/
theorem frames_alloc_of_eq {hγ : GStoreTy γ G Δ} (hf : fnOK hγ)
    (d₀ : GTy G Δ (.lett (.val (.lam S b)) u₀) T) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R T)
    (fs : Frames G Δ T U) (d : GTy G Δ (fs.tm (.lett (.val (.lam S b)) u₀)) U)
    (he₀ : d₀ = wIn.app (.ty_let (.ty_all_intro db) du₀)) (he : d = fs.plug d₀) (hd : tmOK d)
    (hw : IsPath u₀ → (weakWraps (.all S B) (fun _ _ => none) wIn).dcl) :
    fnOK (letVal hγ d₀).store ∧ tmOK (allocPlug (letVal hγ d₀) fs) := by
  subst he₀
  subst he
  exact frames_alloc_certified hf db du₀ wIn fs hd hw

/-- **The constructed step of an allocation under a stack**, to the weakened stack of the
record around the base continuation, with the weakening renaming. -/
theorem frames_alloc_step (r : LetVal γ G Δ (.lam S b) u₀ T) (fs : Frames G Δ T U) :
    PDot.Source.Red ⟨s, γ, fs.tm (.lett (.val (.lam S b)) u₀)⟩
      ⟨(s,x), γ.cons (.lam S b), (weakFrames r.W r.N fs).tm u₀⟩ Rename.succ :=
  frames_step_succ r.W r.N γ (.lam S b) u₀ fs

/-- **Any step of a plugged allocation**: its target, its renaming, and the certificates of
the store and of the output of the accepted extension. -/
theorem red_frames_alloc {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R T)
    (fs : Frames G Δ T U)
    (hd : tmOK (fs.plug (wIn.app (.ty_let (.ty_all_intro db) du₀))))
    (hw : IsPath u₀ → (weakWraps (.all S B) (fun _ _ => none) wIn).dcl)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, fs.tm (.lett (.val (.lam S b)) u₀)⟩ c' ρ) :
    c' = ⟨(s,x), γ.cons (.lam S b),
        (weakFrames (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))).W
          (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))).N fs).tm u₀⟩
      ∧ HEq ρ (Rename.succ : Rename s (s,x))
      ∧ fnOK (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))).store
      ∧ tmOK (allocPlug (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))) fs) :=
  ⟨(frames_det_succ (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))).W
      (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))).N fs hr).1,
    (frames_det_succ (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))).W
      (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))).N fs hr).2,
    frames_alloc_fn hf db du₀ wIn fs hd, frames_alloc_tm hγ db du₀ wIn fs hd hw⟩

end

end LetFrames

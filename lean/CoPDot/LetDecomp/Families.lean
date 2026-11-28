import LetDecomp.Split

/-!
# The four families at a computed decomposition (GDOT-56, new)

The first input of every result is an actual derivation `d : t : U` with its certificate
`hd : tmOK d`.  The stack is `(split d).frames` and the base is `(split d).typing`: both are
computed.  The caller supplies no stack and no equation `d = fs.plug d₀` for the whole input.

**The selected base form** is a condition at the base.

* `hb : (split d).base = b`: the computed base term has the form `b` of the family.  By
  `split_base` this is `focus t = b`, a condition on the term.
* `Split.baseAt r hb`: the computed base typing, at the named term `b`: `gtm_cast hb rfl
  r.typing`.  `baseAt_tm`: the same certificate.  `baseAt_rfl`: with `rfl` it is the typing.
* For the families whose theorem is stated on displayed premises, `he : (split d).baseAt hb =
  <the displayed form>`: the actual premises and comparisons of the base, and their equality
  with the computed base.  For a call at the declared function type the accepted `appParts`
  computes them from the base and no such equation is needed.

`split_base_tm`: from `hd`, `hb` and `he`, the certificate of the base in the computed frames.
It uses the certificate theorem `split_tm_iff`, which rests on reconstruction.  Each exported
result then instantiates the result of GDOT-55 at the computed frames.

**The pinned step from the original term.**  `split_tm_at`: the computed frames around the
named base term are `t`.  `split_step`: from a step of the base term, the step of `t`, by
`frames_step`.  `split_det`: any step of `t` has that target and renaming, by `Red.det`.
`split_step_id`, `split_det_id`: identity renaming, the frames unchanged.  `split_step_succ`,
`split_det_succ`: the allocation, with `Rename.succ` and the weakened frames.

**1. A wrapped call at the declared function type.**  `split_parts_tm`, with the output
`declPartsOut` at the computed base; `split_decl_iff`, the exact condition on displayed
premises; `split_app_step`, `red_split_parts`.  Premises: `GStoreTy`, `fnOK`, the
declared-type equation, the base wrapper condition.

**2. A wrapped call through one comparison of function types.**  `split_cmp_tm`,
`red_split_cmp`.  The function typing and the two comparisons are displayed and equated with
the computed base; the three transport conditions and the base wrapper condition are kept.

**3. A wrapped `let` of a path.**  `split_path_iff` (the exact condition), `split_path_tm`,
`split_path_img` (the image row from the certificate, at a bound type in the row `plain`),
`split_path_tm_plain`, `split_path_step`, `red_split_path`.  No store typing.

**4. The allocation of a function value typed by the introduction rule.**  The record is the
accepted `letVal` at the computed base.  `split_alloc_fn`, `split_alloc_out_iff`,
`split_alloc_iff` (the exact condition on the weakened base comparisons), `split_alloc_tm`,
`split_alloc_tm_orig` (the original base comparisons, one way), `split_alloc_certified` (at
`letVal hγ ((split d).baseAt hb)`), `split_alloc_step`, `red_split_alloc`.

A total decomposition does not put every base in a family.  The stopped bases include paths
and values, calls whose function path is not a variable, calls outside the two selected forms,
literals, and function values typed under subsumptions.  For those no result is stated.
-/

namespace LetDecomp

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

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-! ## The base at a named term -/

/-- **The base typing at a named base term.** -/
def Split.baseAt {t : Tm s} {U : Ty s} (r : Split G Δ t U) {b : Tm s} (hb : r.base = b) :
    GTy G Δ b r.T :=
  gtm_cast hb rfl r.typing

theorem baseAt_rfl {t : Tm s} {U : Ty s} (r : Split G Δ t U) : r.baseAt rfl = r.typing := rfl

/-- The same certificate. -/
theorem baseAt_tm {t : Tm s} {U : Ty s} (r : Split G Δ t U) {b : Tm s} (hb : r.base = b) :
    tmOK (r.baseAt hb) ↔ tmOK r.typing :=
  tmOK_gtm_cast hb rfl r.typing

/-- **The computed frames around the named base term are the term.** -/
theorem split_tm_at {t : Tm s} {U : Ty s} (d : GTy G Δ t U) {b : Tm s}
    (hb : (split d).base = b) : (split d).frames.tm b = t := by
  subst hb
  exact (split d).tm_eq

/-- **The certificate of a selected base in the computed frames**, from the certificate of the
input. -/
theorem split_base_tm {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d) {b : Tm s}
    (hb : (split d).base = b) {d₀ : GTy G Δ b (split d).T} (he : (split d).baseAt hb = d₀) :
    tmOK ((split d).frames.plug d₀) := by
  subst he
  exact (plug_iff (split d).frames ((split d).baseAt hb)).mpr
    ⟨(baseAt_tm (split d) hb).mpr ((split_tm_iff d).mp hd).1, ((split_tm_iff d).mp hd).2⟩

/-- The certificates of the computed frames, from the certificate of the input. -/
theorem split_frames_ok {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d) :
    (split d).frames.ok :=
  ((split_tm_iff d).mp hd).2

/-! ## The pinned step from the original term -/

/-- **The step of the term**, from a step of its computed base term. -/
theorem split_step {t : Tm s} {U : Ty s} (d : GTy G Δ t U) {b : Tm s}
    (hb : (split d).base = b) {γ : Store s} {s' : Sig} {γ' : Store s'} {b' : Tm s'}
    {ρ : Rename s s'} (h : PDot.Source.Red ⟨s, γ, b⟩ ⟨s', γ', b'⟩ ρ) :
    PDot.Source.Red ⟨s, γ, t⟩ ⟨s', γ', (split d).frames.tmRen ρ b'⟩ ρ := by
  have h' := frames_step h (split d).frames
  rw [split_tm_at d hb] at h'
  exact h'

/-- **Any step of the term has that target and that renaming.** -/
theorem split_det {t : Tm s} {U : Ty s} (d : GTy G Δ t U) {b : Tm s}
    (hb : (split d).base = b) {γ : Store s} {s' : Sig} {γ' : Store s'} {b' : Tm s'}
    {ρ : Rename s s'} (h : PDot.Source.Red ⟨s, γ, b⟩ ⟨s', γ', b'⟩ ρ)
    {c' : PDot.Source.Conf} {ρ' : Rename s c'.s} (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ') :
    c' = ⟨s', γ', (split d).frames.tmRen ρ b'⟩ ∧ HEq ρ' ρ :=
  PDot.Source.Red.det hr (split_step d hb h)

/-- **A base step with the identity renaming**: the computed frames are unchanged. -/
theorem split_step_id {t : Tm s} {U : Ty s} (d : GTy G Δ t U) {b : Tm s}
    (hb : (split d).base = b) {γ : Store s} {b' : Tm s}
    (h : PDot.Source.Red ⟨s, γ, b⟩ ⟨s, γ, b'⟩ Rename.id) :
    PDot.Source.Red ⟨s, γ, t⟩ ⟨s, γ, (split d).frames.tm b'⟩ Rename.id := by
  have h' := frames_step_id h (split d).frames
  rw [split_tm_at d hb] at h'
  exact h'

/-- Any step of the term then has that target and the identity renaming. -/
theorem split_det_id {t : Tm s} {U : Ty s} (d : GTy G Δ t U) {b : Tm s}
    (hb : (split d).base = b) {γ : Store s} {b' : Tm s}
    (h : PDot.Source.Red ⟨s, γ, b⟩ ⟨s, γ, b'⟩ Rename.id)
    {c' : PDot.Source.Conf} {ρ' : Rename s c'.s} (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ') :
    c' = ⟨s, γ, (split d).frames.tm b'⟩ ∧ HEq ρ' (Rename.id : Rename s s) :=
  PDot.Source.Red.det hr (split_step_id d hb h)

/-- **The allocation step of the term**: the weakened computed frames, the weakening
renaming. -/
theorem split_step_succ (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {t : Tm s} {U : Ty s} (d : GTy G Δ t U) {v : Val s} {u₀ : Tm (s,x)}
    (hb : (split d).base = .lett (.val v) u₀) (γ : Store s) :
    PDot.Source.Red ⟨s, γ, t⟩ ⟨(s,x), γ.cons v, (weakFrames W N (split d).frames).tm u₀⟩
      Rename.succ := by
  have h' := frames_step_succ W N γ v u₀ (split d).frames
  rw [split_tm_at d hb] at h'
  exact h'

/-- Any step of the term then has that target and the weakening renaming. -/
theorem split_det_succ (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {t : Tm s} {U : Ty s} (d : GTy G Δ t U) {v : Val s} {u₀ : Tm (s,x)}
    (hb : (split d).base = .lett (.val v) u₀) {γ : Store s}
    {c' : PDot.Source.Conf} {ρ' : Rename s c'.s} (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ') :
    c' = ⟨(s,x), γ.cons v, (weakFrames W N (split d).frames).tm u₀⟩
      ∧ HEq ρ' (Rename.succ : Rename s (s,x)) :=
  PDot.Source.Red.det hr (split_step_succ W N d hb γ)

end

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-! ## 1. A wrapped call at the declared function type -/

/-- **The output computed from the parts of the computed base is certified.** -/
theorem split_parts_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {t : Tm s} {U : Ty s}
    (d : GTy G Δ t U) (hd : tmOK d) {x : BVar s .var} {p : Path s}
    (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x
      = .all (appParts ((split d).baseAt hb)).dom (appParts ((split d).baseAt hb)).res)
    (hw : IsPath (fnBody hγ x hx).body → (appParts ((split d).baseAt hb)).wraps.dcl) :
    tmOK ((split d).frames.plug (declPartsOut hγ ((split d).baseAt hb) hx)) :=
  frames_parts_tm hf ((split d).baseAt hb) hx (split d).frames (split_base_tm d hd hb rfl) hw

/-- **The exact condition**, on displayed premises of the computed base. -/
theorem split_decl_iff {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {t : Tm s} {U : Ty s}
    (d : GTy G Δ t U) (hd : tmOK d) {x : BVar s .var} {S : Ty s} {T' : Ty (s,x)}
    (df : GTy G Δ (.path (.var x)) (.all S T')) (hx : G.lookup x = .all S T') {p : Path s}
    (d₂ : GTy G Δ (.path p) S) (hb : (split d).base = .app (.var x) p)
    (wIn : Wraps G Δ (T'.substPath p) (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_all_elim df d₂)) :
    tmOK ((split d).frames.plug (declWrapOut hγ df hx d₂ wIn))
      ↔ (IsPath (fnBody hγ x hx).body → wIn.dcl) :=
  frames_decl_iff hf df hx d₂ wIn (split d).frames (split_base_tm d hd hb he)

/-- **The constructed step of the term**, at a computed base that is a call of a variable. -/
theorem split_app_step (hγ : GStoreTy γ G Δ) {t : Tm s} {U : Ty s} (d : GTy G Δ t U)
    {x : BVar s .var} {p : Path s} (hb : (split d).base = .app (.var x) p) {S : Ty s}
    {T' : Ty (s,x)} (hx : G.lookup x = .all S T') :
    PDot.Source.Red ⟨s, γ, t⟩
      ⟨s, γ, (split d).frames.tm ((fnBody hγ x hx).body.substPath p)⟩ Rename.id :=
  split_step_id d hb (entry_step hγ hx p)

/-- **Any step of the term**: its target, its renaming and the certificate of the output. -/
theorem red_split_parts (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {t : Tm s} {U : Ty s}
    (d : GTy G Δ t U) (hd : tmOK d) {x : BVar s .var} {p : Path s}
    (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x
      = .all (appParts ((split d).baseAt hb)).dom (appParts ((split d).baseAt hb)).res)
    (hw : IsPath (fnBody hγ x hx).body → (appParts ((split d).baseAt hb)).wraps.dcl)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s} (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    c' = ⟨s, γ, (split d).frames.tm ((fnBody hγ x hx).body.substPath p)⟩
      ∧ HEq ρ (Rename.id : Rename s s)
      ∧ tmOK ((split d).frames.plug (declPartsOut hγ ((split d).baseAt hb) hx)) :=
  ⟨(split_det_id d hb (entry_step hγ hx p) hr).1, (split_det_id d hb (entry_step hγ hx p) hr).2,
    split_parts_tm hf d hd hb hx hw⟩

/-! ## 2. A wrapped call through one comparison of function types -/

/-- **The output is certified**, with the premises of GDOT-49 and GDOT-50 at the displayed
form of the computed base. -/
theorem split_cmp_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {t : Tm s} {U : Ty s}
    (d : GTy G Δ t U) (hd : tmOK d) {x : BVar s .var} {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)}
    (hx : G.lookup x = .all S₁ T₁) (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁))
    (c₁ : GSub G Δ S₂ S₁) (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s}
    (d₂ : GTy G Δ (.path p) S₂) (hb : (split d).base = .app (.var x) p)
    (wIn : Wraps G Δ (T₂.substPath p) (split d).T)
    (he : (split d).baseAt hb
      = wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁)
    (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    (hw : IsPath (fnBody hγ x hx).body → wIn.dcl) :
    tmOK ((split d).frames.plug (cmpWrapOut hγ hx c₁ c₂ d₂ wIn)) :=
  frames_cmp_tm hf hx df₀ c₁ c₂ d₂ wIn (split d).frames (split_base_tm d hd hb he) hn h₁ h₂ hw

/-- **Any step of the term**, at a computed base of that form. -/
theorem red_split_cmp (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {t : Tm s} {U : Ty s}
    (d : GTy G Δ t U) (hd : tmOK d) {x : BVar s .var} {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)}
    (hx : G.lookup x = .all S₁ T₁) (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁))
    (c₁ : GSub G Δ S₂ S₁) (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s}
    (d₂ : GTy G Δ (.path p) S₂) (hb : (split d).base = .app (.var x) p)
    (wIn : Wraps G Δ (T₂.substPath p) (split d).T)
    (he : (split d).baseAt hb
      = wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁)
    (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    (hw : IsPath (fnBody hγ x hx).body → wIn.dcl)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s} (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    c' = ⟨s, γ, (split d).frames.tm ((fnBody hγ x hx).body.substPath p)⟩
      ∧ HEq ρ (Rename.id : Rename s s)
      ∧ tmOK ((split d).frames.plug (cmpWrapOut hγ hx c₁ c₂ d₂ wIn)) :=
  ⟨(split_det_id d hb (entry_step hγ hx p) hr).1, (split_det_id d hb (entry_step hγ hx p) hr).2,
    split_cmp_tm hf d hd hx df₀ c₁ c₂ d₂ hb wIn he hn h₁ h₂ hw⟩

end

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-! ## 3. A wrapped `let` of a path -/

/-- **The exact condition**, under the image row: the base wrapper condition. -/
theorem split_path_iff {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d) {p : Path s}
    {T₀ : Ty s} {u₀ : Tm (s,x)} {V₀ : Ty s} (hb : (split d).base = .lett (.path p) u₀)
    (dp : GTy G Δ (.path p) T₀) (du₀ : GTy (G.cons T₀) Δ.lift u₀ V₀.weaken)
    (wIn : Wraps G Δ V₀ (split d).T) (he : (split d).baseAt hb = wIn.app (.ty_let dp du₀))
    (hI : imgOK T₀ dp) :
    tmOK ((split d).frames.plug (letPathWrapOut dp du₀ wIn)) ↔ (IsPath u₀ → wIn.dcl) :=
  (plug_out_iff (split d).frames (wIn.app (.ty_let dp du₀)) (letPathWrapOut dp du₀ wIn)
      (split_base_tm d hd hb he)).trans
    (let_path_wrap_iff dp du₀ wIn
      ((plug_iff (split d).frames (wIn.app (.ty_let dp du₀))).mp (split_base_tm d hd hb he)).1
      hI)

/-- **The output is certified**, with the image row and the base wrapper condition. -/
theorem split_path_tm {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d) {p : Path s}
    {T₀ : Ty s} {u₀ : Tm (s,x)} {V₀ : Ty s} (hb : (split d).base = .lett (.path p) u₀)
    (dp : GTy G Δ (.path p) T₀) (du₀ : GTy (G.cons T₀) Δ.lift u₀ V₀.weaken)
    (wIn : Wraps G Δ V₀ (split d).T) (he : (split d).baseAt hb = wIn.app (.ty_let dp du₀))
    (hI : imgOK T₀ dp) (hw : IsPath u₀ → wIn.dcl) :
    tmOK ((split d).frames.plug (letPathWrapOut dp du₀ wIn)) :=
  frames_path_tm dp du₀ wIn (split d).frames (split_base_tm d hd hb he) hI hw

/-- **The image row at a bound type in the row `plain`**, from the certificate of the
input. -/
theorem split_path_img {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d) {p : Path s}
    {T₀ : Ty s} {u₀ : Tm (s,x)} {V₀ : Ty s} (hb : (split d).base = .lett (.path p) u₀)
    (dp : GTy G Δ (.path p) T₀) (du₀ : GTy (G.cons T₀) Δ.lift u₀ V₀.weaken)
    (wIn : Wraps G Δ V₀ (split d).T) (he : (split d).baseAt hb = wIn.app (.ty_let dp du₀))
    (hn : need T₀ = .plain) : imgOK T₀ dp :=
  imgOK_of_plain dp hn
    ((let_path_input dp du₀ wIn).mp
      ((plug_iff (split d).frames (wIn.app (.ty_let dp du₀))).mp
        (split_base_tm d hd hb he)).1).1

/-- **At a bound type in the row `plain`** the image row is not a premise. -/
theorem split_path_tm_plain {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d)
    {p : Path s} {T₀ : Ty s} {u₀ : Tm (s,x)} {V₀ : Ty s}
    (hb : (split d).base = .lett (.path p) u₀) (dp : GTy G Δ (.path p) T₀)
    (du₀ : GTy (G.cons T₀) Δ.lift u₀ V₀.weaken) (wIn : Wraps G Δ V₀ (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_let dp du₀)) (hn : need T₀ = .plain)
    (hw : IsPath u₀ → wIn.dcl) :
    tmOK ((split d).frames.plug (letPathWrapOut dp du₀ wIn)) :=
  split_path_tm d hd hb dp du₀ wIn he (split_path_img d hd hb dp du₀ wIn he hn) hw

/-- **The constructed step of the term**, at a computed base that is a `let` of a path, in any
store. -/
theorem split_path_step {t : Tm s} {U : Ty s} (d : GTy G Δ t U) {p : Path s}
    {u₀ : Tm (s,x)} (hb : (split d).base = .lett (.path p) u₀) (γ : Store s) :
    PDot.Source.Red ⟨s, γ, t⟩ ⟨s, γ, (split d).frames.tm (u₀.substPath p)⟩ Rename.id :=
  split_step_id d hb .red_let_path

/-- **Any step of the term**, in any store: its target, its renaming and the certificate of
the output. -/
theorem red_split_path {γ : Store s} {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d)
    {p : Path s} {T₀ : Ty s} {u₀ : Tm (s,x)} {V₀ : Ty s}
    (hb : (split d).base = .lett (.path p) u₀) (dp : GTy G Δ (.path p) T₀)
    (du₀ : GTy (G.cons T₀) Δ.lift u₀ V₀.weaken) (wIn : Wraps G Δ V₀ (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_let dp du₀)) (hI : imgOK T₀ dp)
    (hw : IsPath u₀ → wIn.dcl) {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    c' = ⟨s, γ, (split d).frames.tm (u₀.substPath p)⟩ ∧ HEq ρ (Rename.id : Rename s s)
      ∧ tmOK ((split d).frames.plug (letPathWrapOut dp du₀ wIn)) :=
  ⟨(split_det_id (γ := γ) d hb .red_let_path hr).1,
    (split_det_id (γ := γ) d hb .red_let_path hr).2, split_path_tm d hd hb dp du₀ wIn he hI hw⟩

end

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {S : Ty s} {b : Tm (s,x)}
  {B : Ty (s,x)} {u₀ : Tm (s,x)} {R : Ty s} {t : Tm s} {U : Ty s}

/-! ## 4. The allocation of a function value -/

/-- **The function entries of the extended store are certified**, with no condition on any
comparison. -/
theorem split_alloc_fn {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_let (.ty_all_intro db) du₀)) :
    fnOK (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))).store :=
  frames_alloc_fn hf db du₀ wIn (split d).frames (split_base_tm d hd hb he)

/-- **The output is certified exactly when the continuation that the extension returns is.** -/
theorem split_alloc_out_iff (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_let (.ty_all_intro db) du₀)) :
    tmOK (allocPlug (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))) (split d).frames)
      ↔ tmOK (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))).cont :=
  frames_alloc_out_iff hγ db du₀ wIn (split d).frames (split_base_tm d hd hb he)

/-- **The exact condition**: when the base continuation term is a path, every weakened base
comparison is in the spine class.  Nothing is asked of the computed frames. -/
theorem split_alloc_iff (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_let (.ty_all_intro db) du₀)) :
    tmOK (allocPlug (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))) (split d).frames)
      ↔ (IsPath u₀ → (weakWraps (.all S B) (fun _ _ => none) wIn).dcl) :=
  frames_alloc_iff hγ db du₀ wIn (split d).frames (split_base_tm d hd hb he)

/-- **The output is certified**, from the exact condition. -/
theorem split_alloc_tm (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_let (.ty_all_intro db) du₀))
    (hw : IsPath u₀ → (weakWraps (.all S B) (fun _ _ => none) wIn).dcl) :
    tmOK (allocPlug (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))) (split d).frames) :=
  (split_alloc_iff hγ d hd hb db du₀ wIn he).mpr hw

/-- **Sufficient, with the original base comparisons.**  One direction only. -/
theorem split_alloc_tm_orig (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_let (.ty_all_intro db) du₀))
    (hw : IsPath u₀ → wIn.dcl) :
    tmOK (allocPlug (letVal hγ (wIn.app (.ty_let (.ty_all_intro db) du₀))) (split d).frames) :=
  split_alloc_tm hγ d hd hb db du₀ wIn he (fun hp => weak_dcl _ _ wIn (hw hp))

/-- **The store and the output, at the accepted extension of the computed base.** -/
theorem split_alloc_certified {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) (d : GTy G Δ t U)
    (hd : tmOK d) (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (db : GTy (G.cons S) Δ.lift b B) (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken)
    (wIn : Wraps G Δ R (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_let (.ty_all_intro db) du₀))
    (hw : IsPath u₀ → (weakWraps (.all S B) (fun _ _ => none) wIn).dcl) :
    fnOK (letVal hγ ((split d).baseAt hb)).store
      ∧ tmOK (allocPlug (letVal hγ ((split d).baseAt hb)) (split d).frames) :=
  frames_alloc_of_eq hf ((split d).baseAt hb) db du₀ wIn (split d).frames
    ((split d).frames.plug ((split d).baseAt hb)) he rfl (split_base_tm d hd hb rfl) hw

/-- **The constructed step of the term**, at a computed base that is a `let` of a function
value: to the weakened computed frames of the record, with the weakening renaming. -/
theorem split_alloc_step (d : GTy G Δ t U)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (r : LetVal γ G Δ (.lam S b) u₀ (split d).T) :
    PDot.Source.Red ⟨s, γ, t⟩
      ⟨(s,x), γ.cons (.lam S b), (weakFrames r.W r.N (split d).frames).tm u₀⟩ Rename.succ :=
  split_step_succ r.W r.N d hb γ

/-- **Any step of the term**: its target, its renaming, and the certificates of the store and
of the output of the accepted extension at the computed base. -/
theorem red_split_alloc {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀) (db : GTy (G.cons S) Δ.lift b B)
    (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken) (wIn : Wraps G Δ R (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_let (.ty_all_intro db) du₀))
    (hw : IsPath u₀ → (weakWraps (.all S B) (fun _ _ => none) wIn).dcl)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s} (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    c' = ⟨(s,x), γ.cons (.lam S b),
        (weakFrames (letVal hγ ((split d).baseAt hb)).W (letVal hγ ((split d).baseAt hb)).N
          (split d).frames).tm u₀⟩
      ∧ HEq ρ (Rename.succ : Rename s (s,x))
      ∧ fnOK (letVal hγ ((split d).baseAt hb)).store
      ∧ tmOK (allocPlug (letVal hγ ((split d).baseAt hb)) (split d).frames) :=
  ⟨(split_det_succ (letVal hγ ((split d).baseAt hb)).W (letVal hγ ((split d).baseAt hb)).N d
      hb hr).1,
    (split_det_succ (letVal hγ ((split d).baseAt hb)).W (letVal hγ ((split d).baseAt hb)).N d
      hb hr).2,
    (split_alloc_certified hf d hd hb db du₀ wIn he hw).1,
    (split_alloc_certified hf d hd hb db du₀ wIn he hw).2⟩

end

end LetDecomp

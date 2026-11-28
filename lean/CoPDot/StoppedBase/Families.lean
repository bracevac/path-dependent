import StoppedBase.Classify

/-!
# The two `let` families on extracted parts (GDOT-57, new)

The interfaces of GDOT-56 for a path binding and for the allocation of a function value took
the premises of the base (`dp`, `du₀`, `wIn`, or `db`, `du₀`, `wIn`) and an equation saying that
they make the computed base.  Here they are computed.

**The parts of the computed base** (`splitLet d hd hb`), for a certified `d` and an equation
`hb : (split d).base = let z = t₀ in u` naming the base term: `letParts` of the computed base
typing, with the certificate from `tmOK d`.  `splitLet_typing`: its typing is the computed
base.  `splitLet_of_eq`: at a displayed base the parts are the displayed data.
`splitLet_plug_tm`: its typing in the computed frames is certified.

**A wrapped `let` of a path.**  The output is `pathOut P` in the computed frames, with
`P = splitLet d hd hb` and `pathOut P = letPathWrapOut P.init P.cont P.wraps`: the accepted
output of GDOT-52 at the extracted path typing, continuation and comparisons.

* `xpath_iff`: under the image row of the extracted path typing, the output is certified
  exactly when the extracted comparisons are in the spine class, the continuation being a
  path.  `xpath_tm`: its use.
* `xpath_img`: the image row at a bound type in the row `plain`, from `tmOK d`.
  `xpath_tm_plain`.
* **No store typing.**  The image row and the wrapper condition remain premises.
* `xpath_out_eq`: at a displayed base the output is the output of GDOT-56.
* `red_xpath`: any step of the term, its target, its renaming and the certificate.  The
  constructed step is the accepted `split_path_step`.

**The allocation of a function value typed by the introduction rule.**  Two layers are
extracted: the parts `P` of the `let`, and `lamParts P.init`, the parts of its initializer.

* **The restriction of the family** is the condition `noWraps (lamParts P.init).wraps` on the
  computed data: the initializer typing has no comparison around its introduction rule.
* `intro_cases`: under that condition the parts are an introduction form
  `⟨∀(S) B, V, ty_all_intro db, du₀, w⟩`; the displayed form of the accepted theorem is derived
  from the computed data, not supplied.
* The record is the accepted `letVal` at the computed base, and the output is the accepted
  `allocPlug` of that record in the computed frames, weakened once: the same output as in
  GDOT-56.
* `xalloc_fn`: `fnOK` of the new store, from `fnOK` of the old one and `tmOK d`, under the
  condition on the computed initializer; no spine-class condition on the outer comparisons.
  `xalloc_out_iff`: the output is certified exactly when the returned continuation is.
  `xalloc_iff`: exactly when the extracted outer comparisons, weakened, are in the spine class,
  the base continuation being a path.  `xalloc_tm`.  `xalloc_tm_orig`: the original outer
  comparisons, sufficient, one way.  `xalloc_certified`.
* The certificates of the continuation premises of the computed frames are derived from
  `tmOK d` in all of these; no condition is added on the comparisons of the frames.
* `xalloc_intro_of_eq`, `xalloc_cond_of_eq`: at a displayed base of GDOT-56 the condition
  holds and the wrapper condition is the displayed one.
* `red_xalloc`: any step of the term.  The constructed step is the accepted
  `split_alloc_step`.

A `let` of a function value whose initializer has comparisons around its introduction rule
does not meet `noWraps`, even when they are by reflexivity.  It is a recorded residual form;
no result is stated for it.
-/

namespace StoppedBase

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

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-! ## The parts of the computed base -/

/-- **The parts of the computed base of a certified derivation**, at a base term that is a
`let`. -/
def splitLet {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d) {t₀ : Tm s} {u : Tm (s,x)}
    (hb : (split d).base = .lett t₀ u) : LetParts G Δ t₀ u (split d).T :=
  letParts ((split d).baseAt hb) ((baseAt_tm (split d) hb).mpr ((split_tm_iff d).mp hd).1)

/-- **Its typing is the computed base.** -/
theorem splitLet_typing {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d) {t₀ : Tm s}
    {u : Tm (s,x)} (hb : (split d).base = .lett t₀ u) :
    (splitLet d hd hb).typing = (split d).baseAt hb :=
  letParts_typing _ _

/-- **At a displayed base the parts are the displayed data.** -/
theorem splitLet_of_eq {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d) {t₀ : Tm s}
    {u : Tm (s,x)} (hb : (split d).base = .lett t₀ u) {T V : Ty s} (di : GTy G Δ t₀ T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) (w : Wraps G Δ V (split d).T)
    (he : (split d).baseAt hb = w.app (.ty_let di du)) :
    splitLet d hd hb = ⟨T, V, di, du, w⟩ :=
  letParts_of_eq _ _ di du w he

/-- **The typing of the parts, in the computed frames, is certified.** -/
theorem splitLet_plug_tm {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d) {t₀ : Tm s}
    {u : Tm (s,x)} (hb : (split d).base = .lett t₀ u) :
    tmOK ((split d).frames.plug (splitLet d hd hb).typing) :=
  split_base_tm d hd hb (splitLet_typing d hd hb).symm

/-! ## A wrapped `let` of a path -/

/-- **The output of GDOT-52 at the parts of a `let` of a path.** -/
def pathOut {p : Path s} {u₀ : Tm (s,x)} {T : Ty s} (P : LetParts G Δ (.path p) u₀ T) :
    GTy G Δ (u₀.substPath p) T :=
  letPathWrapOut P.init P.cont P.wraps

/-- **The exact condition**, under the image row of the extracted path typing. -/
theorem xpath_iff {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d) {p : Path s}
    {u₀ : Tm (s,x)} (hb : (split d).base = .lett (.path p) u₀)
    (hI : imgOK (splitLet d hd hb).T (splitLet d hd hb).init) :
    tmOK ((split d).frames.plug (pathOut (splitLet d hd hb)))
      ↔ (IsPath u₀ → (splitLet d hd hb).wraps.dcl) :=
  (plug_out_iff (split d).frames (splitLet d hd hb).typing (pathOut (splitLet d hd hb))
      (splitLet_plug_tm d hd hb)).trans
    (let_path_wrap_iff (splitLet d hd hb).init (splitLet d hd hb).cont (splitLet d hd hb).wraps
      ((plug_iff (split d).frames (splitLet d hd hb).typing).mp (splitLet_plug_tm d hd hb)).1
      hI)

/-- **The output is certified**, with the image row and the wrapper condition on the
extracted data. -/
theorem xpath_tm {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d) {p : Path s}
    {u₀ : Tm (s,x)} (hb : (split d).base = .lett (.path p) u₀)
    (hI : imgOK (splitLet d hd hb).T (splitLet d hd hb).init)
    (hw : IsPath u₀ → (splitLet d hd hb).wraps.dcl) :
    tmOK ((split d).frames.plug (pathOut (splitLet d hd hb))) :=
  (xpath_iff d hd hb hI).mpr hw

/-- **The image row at a bound type in the row `plain`**, from the certificate of the
input. -/
theorem xpath_img {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d) {p : Path s}
    {u₀ : Tm (s,x)} (hb : (split d).base = .lett (.path p) u₀)
    (hn : need (splitLet d hd hb).T = .plain) :
    imgOK (splitLet d hd hb).T (splitLet d hd hb).init :=
  imgOK_of_plain (splitLet d hd hb).init hn
    ((let_path_input (splitLet d hd hb).init (splitLet d hd hb).cont
        (splitLet d hd hb).wraps).mp
      ((plug_iff (split d).frames (splitLet d hd hb).typing).mp
        (splitLet_plug_tm d hd hb)).1).1

/-- **At a bound type in the row `plain`** the image row is not a premise. -/
theorem xpath_tm_plain {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d) {p : Path s}
    {u₀ : Tm (s,x)} (hb : (split d).base = .lett (.path p) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hw : IsPath u₀ → (splitLet d hd hb).wraps.dcl) :
    tmOK ((split d).frames.plug (pathOut (splitLet d hd hb))) :=
  xpath_tm d hd hb (xpath_img d hd hb hn) hw

/-- **Agreement with GDOT-56**: at a displayed base the output is the displayed output. -/
theorem xpath_out_eq {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d) {p : Path s}
    {T₀ : Ty s} {u₀ : Tm (s,x)} {V₀ : Ty s} (hb : (split d).base = .lett (.path p) u₀)
    (dp : GTy G Δ (.path p) T₀) (du₀ : GTy (G.cons T₀) Δ.lift u₀ V₀.weaken)
    (wIn : Wraps G Δ V₀ (split d).T) (he : (split d).baseAt hb = wIn.app (.ty_let dp du₀)) :
    (split d).frames.plug (pathOut (splitLet d hd hb))
      = (split d).frames.plug (letPathWrapOut dp du₀ wIn) := by
  rw [splitLet_of_eq d hd hb dp du₀ wIn he]
  rfl

/-- **Any step of the term**, in any store: its target, its renaming and the certificate of
the output. -/
theorem red_xpath {γ : Store s} {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d)
    {p : Path s} {u₀ : Tm (s,x)} (hb : (split d).base = .lett (.path p) u₀)
    (hI : imgOK (splitLet d hd hb).T (splitLet d hd hb).init)
    (hw : IsPath u₀ → (splitLet d hd hb).wraps.dcl)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s} (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    c' = ⟨s, γ, (split d).frames.tm (u₀.substPath p)⟩ ∧ HEq ρ (Rename.id : Rename s s)
      ∧ tmOK ((split d).frames.plug (pathOut (splitLet d hd hb))) :=
  ⟨(split_det_id (γ := γ) d hb .red_let_path hr).1,
    (split_det_id (γ := γ) d hb .red_let_path hr).2, xpath_tm d hd hb hI hw⟩

end

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {S : Ty s} {b : Tm (s,x)}
  {u₀ : Tm (s,x)}

/-! ## The introduction form, from the computed data -/

/-- **Under the condition on the computed initializer, the parts are an introduction form.**
A property of every introduction form holds of such parts. -/
theorem intro_cases {T : Ty s} {motive : LetParts G Δ (.val (.lam S b)) u₀ T → Prop}
    (h : ∀ (B : Ty (s,x)) (db : GTy (G.cons S) Δ.lift b B) (V : Ty s)
      (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ V.weaken) (w : Wraps G Δ V T),
      motive ⟨.all S B, V, .ty_all_intro db, du₀, w⟩) :
    (P : LetParts G Δ (.val (.lam S b)) u₀ T) → noWraps (lamParts P.init).wraps → motive P
  | ⟨T₁, V, di, du, w⟩, hi => by
      have e := lamParts_typing di
      revert hi e
      generalize lamParts di = L
      obtain ⟨B, db, wv⟩ := L
      cases wv with
      | nil =>
          intro _ e
          subst e
          exact h B db V du w
      | snoc _ _ =>
          intro hi _
          exact False.elim hi

/-! ## The allocation, at parts -/

theorem parts_alloc_fn {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {T U : Ty s} (fs : Frames G Δ T U)
    (P : LetParts G Δ (.val (.lam S b)) u₀ T) (hi : noWraps (lamParts P.init).wraps)
    (hd : tmOK (fs.plug P.typing)) : fnOK (letVal hγ P.typing).store :=
  intro_cases
    (motive := fun P => tmOK (fs.plug P.typing) → fnOK (letVal hγ P.typing).store)
    (fun _ db _ du₀ w hd => frames_alloc_fn hf db du₀ w fs hd) P hi hd

theorem parts_alloc_out_iff (hγ : GStoreTy γ G Δ) {T U : Ty s} (fs : Frames G Δ T U)
    (P : LetParts G Δ (.val (.lam S b)) u₀ T) (hi : noWraps (lamParts P.init).wraps)
    (hd : tmOK (fs.plug P.typing)) :
    tmOK (allocPlug (letVal hγ P.typing) fs) ↔ tmOK (letVal hγ P.typing).cont :=
  intro_cases
    (motive := fun P => tmOK (fs.plug P.typing) →
      (tmOK (allocPlug (letVal hγ P.typing) fs) ↔ tmOK (letVal hγ P.typing).cont))
    (fun _ db _ du₀ w hd => frames_alloc_out_iff hγ db du₀ w fs hd) P hi hd

theorem parts_alloc_iff (hγ : GStoreTy γ G Δ) {T U : Ty s} (fs : Frames G Δ T U)
    (P : LetParts G Δ (.val (.lam S b)) u₀ T) (hi : noWraps (lamParts P.init).wraps)
    (hd : tmOK (fs.plug P.typing)) :
    tmOK (allocPlug (letVal hγ P.typing) fs)
      ↔ (IsPath u₀ → (weakWraps P.T (fun _ _ => none) P.wraps).dcl) :=
  intro_cases
    (motive := fun P => tmOK (fs.plug P.typing) →
      (tmOK (allocPlug (letVal hγ P.typing) fs)
        ↔ (IsPath u₀ → (weakWraps P.T (fun _ _ => none) P.wraps).dcl)))
    (fun _ db _ du₀ w hd => frames_alloc_iff hγ db du₀ w fs hd) P hi hd

/-! ## The allocation, at the computed base -/

variable {t : Tm s} {U : Ty s}

/-- **The function entries of the extended store are certified.**  The condition `hi` on the
computed initializer stays.  Within that introduction case, no spine-class condition on the
outer comparisons is needed for the new store. -/
theorem xalloc_fn {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hi : noWraps (lamParts (splitLet d hd hb).init).wraps) :
    fnOK (letVal hγ ((split d).baseAt hb)).store := by
  have h := parts_alloc_fn hf (split d).frames (splitLet d hd hb) hi (splitLet_plug_tm d hd hb)
  rw [splitLet_typing d hd hb] at h
  exact h

/-- **The output is certified exactly when the continuation that the extension returns is.** -/
theorem xalloc_out_iff (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hi : noWraps (lamParts (splitLet d hd hb).init).wraps) :
    tmOK (allocPlug (letVal hγ ((split d).baseAt hb)) (split d).frames)
      ↔ tmOK (letVal hγ ((split d).baseAt hb)).cont := by
  have h := parts_alloc_out_iff hγ (split d).frames (splitLet d hd hb) hi
    (splitLet_plug_tm d hd hb)
  rw [splitLet_typing d hd hb] at h
  exact h

/-- **The exact condition**: when the base continuation term is a path, every extracted outer
comparison, weakened, is in the spine class.  The certificates of the continuation premises of
the computed frames come from `tmOK d`; no further condition is put on the comparisons of the
frames. -/
theorem xalloc_iff (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hi : noWraps (lamParts (splitLet d hd hb).init).wraps) :
    tmOK (allocPlug (letVal hγ ((split d).baseAt hb)) (split d).frames)
      ↔ (IsPath u₀
          → (weakWraps (splitLet d hd hb).T (fun _ _ => none) (splitLet d hd hb).wraps).dcl) := by
  have h := parts_alloc_iff hγ (split d).frames (splitLet d hd hb) hi (splitLet_plug_tm d hd hb)
  rw [splitLet_typing d hd hb] at h
  exact h

/-- **The output is certified**, from the exact condition. -/
theorem xalloc_tm (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hi : noWraps (lamParts (splitLet d hd hb).init).wraps)
    (hw : IsPath u₀
      → (weakWraps (splitLet d hd hb).T (fun _ _ => none) (splitLet d hd hb).wraps).dcl) :
    tmOK (allocPlug (letVal hγ ((split d).baseAt hb)) (split d).frames) :=
  (xalloc_iff hγ d hd hb hi).mpr hw

/-- **Sufficient, with the original extracted outer comparisons.**  One direction only. -/
theorem xalloc_tm_orig (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hi : noWraps (lamParts (splitLet d hd hb).init).wraps)
    (hw : IsPath u₀ → (splitLet d hd hb).wraps.dcl) :
    tmOK (allocPlug (letVal hγ ((split d).baseAt hb)) (split d).frames) :=
  xalloc_tm hγ d hd hb hi (fun hp => weak_dcl _ _ (splitLet d hd hb).wraps (hw hp))

/-- **The store and the output, together.** -/
theorem xalloc_certified {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hi : noWraps (lamParts (splitLet d hd hb).init).wraps)
    (hw : IsPath u₀
      → (weakWraps (splitLet d hd hb).T (fun _ _ => none) (splitLet d hd hb).wraps).dcl) :
    fnOK (letVal hγ ((split d).baseAt hb)).store
      ∧ tmOK (allocPlug (letVal hγ ((split d).baseAt hb)) (split d).frames) :=
  ⟨xalloc_fn hf d hd hb hi, xalloc_tm hγ d hd hb hi hw⟩

/-- **Agreement with GDOT-56**: at a displayed base the condition on the computed initializer
holds. -/
theorem xalloc_intro_of_eq (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀) {B : Ty (s,x)} {R : Ty s}
    (db : GTy (G.cons S) Δ.lift b B) (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken)
    (wIn : Wraps G Δ R (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_let (.ty_all_intro db) du₀)) :
    noWraps (lamParts (splitLet d hd hb).init).wraps := by
  rw [splitLet_of_eq d hd hb (.ty_all_intro db) du₀ wIn he]
  exact trivial

/-- **Agreement with GDOT-56**: at a displayed base the wrapper condition is the displayed
one. -/
theorem xalloc_cond_of_eq (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀) {B : Ty (s,x)} {R : Ty s}
    (db : GTy (G.cons S) Δ.lift b B) (du₀ : GTy (G.cons (.all S B)) Δ.lift u₀ R.weaken)
    (wIn : Wraps G Δ R (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_let (.ty_all_intro db) du₀)) :
    (IsPath u₀
        → (weakWraps (splitLet d hd hb).T (fun _ _ => none) (splitLet d hd hb).wraps).dcl)
      ↔ (IsPath u₀ → (weakWraps (.all S B) (fun _ _ => none) wIn).dcl) := by
  rw [splitLet_of_eq d hd hb (.ty_all_intro db) du₀ wIn he]

/-- **Any step of the term**: its target, its renaming, and the certificates of the store and
of the output of the accepted extension at the computed base. -/
theorem red_xalloc {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hi : noWraps (lamParts (splitLet d hd hb).init).wraps)
    (hw : IsPath u₀
      → (weakWraps (splitLet d hd hb).T (fun _ _ => none) (splitLet d hd hb).wraps).dcl)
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
    xalloc_fn hf d hd hb hi, xalloc_tm hγ d hd hb hi hw⟩

end

end StoppedBase

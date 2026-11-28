import InitCompare.Record

/-!
# The allocation of a function value under comparisons, at the computed base (GDOT-58, new)

The inputs are an actual derivation `d`, its certificate `hd : tmOK d`, and an equation
`hb : (split d).base = let h = λ(S). b in u₀` naming the computed base term.  Everything else
is computed: `P = splitLet d hd hb`, the parts of the base, and `L = lamParts P.init`, the
parts of its function-value initializer.  No body or continuation typing, no list of
comparisons and no equation of reconstruction is supplied.  **There is no condition `noWraps`
here.**

```text
r      = letVal hγ ((split d).baseAt hb)
output = allocPlug r (split d).frames
```

**The record** (`parts_record`, `xinit_record`): `r` is `initAlloc hγ L.body L.wraps P.cont
P.wraps`.  `xinit_W`: the declaration is the precise `∀(S) L.cod`.  `xinit_N`: no claims.

**The new store, unconditionally** (`xinit_fn`): `fnOK r.store` from `fnOK` of the old store
and `hd`.  No condition on `L.wraps`, on a row, or on a comparison.

**The exact decomposition of the output** (`xinit_out_iff`, `xinit_exact`):

```text
tmOK output  ↔  tmOK r.cont
             ↔  tmOK (gnarrow (compose L.wraps) P.cont)
                ∧ (IsPath u₀ → (weakWraps (∀(S) L.cod) (no claims) P.wraps).dcl)
```

The certificates of the continuation premises of the computed frames come from `hd`; no
condition is added on the comparisons of the frames.

**The sufficient interface.**  The premises are on extracted data: `hn : need P.T = plain`,
the type of the initializer in the row `plain`, and `hc : L.wraps.dcl`, the comparisons around
the introduction rule in the spine class.  They are sufficient for the narrowed continuation
premise (`xinit_narrow_suff`) and are not shown necessary.

* `xinit_suff_iff`: under `hn` and `hc`, the output is certified exactly when the weakened
  comparisons of the `let` are in the spine class, the continuation term being a path.
* `xinit_suff_tm`; `xinit_suff_tm_orig`, with the original comparisons of the `let`, one way;
  `xinit_suff_certified`, store and output.

**Agreement with GDOT-57** (`lam_noWraps`, `xinit_of_noWraps`, `xinit_cond_of_noWraps`): when
the computed initializer has no comparison around its introduction rule, `hn` and `hc` hold,
the type of the initializer is the precise function type, and the condition on the comparisons
of the `let` is the one of `xalloc_iff`.  The output is the same expression.

**The step.**  The pinned step is the accepted `split_alloc_step`.  `red_xinit`: for any step
of the term, its target, the weakening renaming, and both certificates under the sufficient
premises.  No operational rule is added.
-/

namespace InitCompare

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

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {S : Ty s} {b : Tm (s,x)}
  {u₀ : Tm (s,x)}

/-! ## The record, from the two layers of parts -/

/-- The typing of the parts of a `let` of a function value, with the parts of its initializer
displayed. -/
theorem parts_typing_lam {T : Ty s} (P : LetParts G Δ (.val (.lam S b)) u₀ T) :
    P.typing
      = P.wraps.app
          (.ty_let ((lamParts P.init).wraps.app (.ty_all_intro (lamParts P.init).body))
            P.cont) :=
  congrArg (fun z => P.wraps.app (GTy.ty_let z P.cont)) (lamParts_typing P.init).symm

/-- **The accepted `letVal` at the typing of parts is the record of their two layers.** -/
theorem parts_record (hγ : GStoreTy γ G Δ) {T : Ty s}
    (P : LetParts G Δ (.val (.lam S b)) u₀ T) :
    letVal hγ P.typing
      = initAlloc hγ (lamParts P.init).body (lamParts P.init).wraps P.cont P.wraps := by
  rw [parts_typing_lam P]
  exact letVal_init hγ (lamParts P.init).body (lamParts P.init).wraps P.cont P.wraps

variable {t : Tm s} {U : Ty s}

/-- **The accepted `letVal` at the computed base is the record of the extracted data.** -/
theorem xinit_record (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀) :
    letVal hγ ((split d).baseAt hb)
      = initAlloc hγ (lamParts (splitLet d hd hb).init).body
          (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
          (splitLet d hd hb).wraps := by
  have h := parts_record hγ (splitLet d hd hb)
  rw [splitLet_typing d hd hb] at h
  exact h

/-- **The declaration of the new variable is the precise function type.** -/
theorem xinit_W (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀) :
    (letVal hγ ((split d).baseAt hb)).W = .all S (lamParts (splitLet d hd hb).init).cod :=
  congrArg LetVal.W (xinit_record hγ d hd hb)

/-- The new variable has no claim. -/
theorem xinit_N (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀) :
    (letVal hγ ((split d).baseAt hb)).N = fun _ _ => none :=
  congrArg LetVal.N (xinit_record hγ d hd hb)

/-- The certificate of the displayed base, from the certificate of the input. -/
theorem xinit_base_tm (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀) :
    tmOK ((splitLet d hd hb).wraps.app
      (.ty_let
        ((lamParts (splitLet d hd hb).init).wraps.app
          (.ty_all_intro (lamParts (splitLet d hd hb).init).body))
        (splitLet d hd hb).cont)) :=
  (congrArg tmOK (parts_typing_lam (splitLet d hd hb))).mp
    ((plug_iff (split d).frames (splitLet d hd hb).typing).mp (splitLet_plug_tm d hd hb)).1

/-! ## The store, unconditionally -/

/-- **The function entries of the extended store are certified**, from the old store and the
certificate of the input alone.  No condition on the comparisons around the introduction
rule, on a row, or on any comparison. -/
theorem xinit_fn {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀) :
    fnOK (letVal hγ ((split d).baseAt hb)).store := by
  have h := init_fn hf (lamParts (splitLet d hd hb).init).body
    (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont (splitLet d hd hb).wraps
    (xinit_base_tm d hd hb)
  rw [← parts_typing_lam (splitLet d hd hb), splitLet_typing d hd hb] at h
  exact h

/-! ## The exact decomposition of the output -/

/-- **The output is certified exactly when the continuation of the record is.**  The frame
certificates come from the certificate of the input. -/
theorem xinit_out_iff (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀) :
    tmOK (allocPlug (letVal hγ ((split d).baseAt hb)) (split d).frames)
      ↔ tmOK (letVal hγ ((split d).baseAt hb)).cont :=
  allocPlug_cont_iff (letVal hγ ((split d).baseAt hb)) (split d).frames (split_frames_ok d hd)

/-- The exact certificate of the continuation of the record, in the extracted data. -/
theorem xinit_cont_exact (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀) :
    tmOK (letVal hγ ((split d).baseAt hb)).cont
      ↔ tmOK (gnarrow (compose (lamParts (splitLet d hd hb).init).wraps)
            (splitLet d hd hb).cont)
        ∧ (IsPath u₀
            → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
                (splitLet d hd hb).wraps).dcl) := by
  have h := init_cont_exact hγ (lamParts (splitLet d hd hb).init).body
    (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont (splitLet d hd hb).wraps
  rw [← parts_typing_lam (splitLet d hd hb), splitLet_typing d hd hb] at h
  exact h

/-- **The exact decomposition of the output**: the narrowed continuation premise, and the
weakened comparisons of the `let` in the spine class when the continuation term is a path. -/
theorem xinit_exact (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀) :
    tmOK (allocPlug (letVal hγ ((split d).baseAt hb)) (split d).frames)
      ↔ tmOK (gnarrow (compose (lamParts (splitLet d hd hb).init).wraps)
            (splitLet d hd hb).cont)
        ∧ (IsPath u₀
            → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
                (splitLet d hd hb).wraps).dcl) :=
  (xinit_out_iff hγ d hd hb).trans (xinit_cont_exact hγ d hd hb)

/-! ## The sufficient interface -/

/-- **A sufficient condition for the narrowed continuation premise**, on the extracted data:
the type of the initializer in the row `plain`, and the comparisons around the introduction
rule in the spine class.  Not shown necessary. -/
theorem xinit_narrow_suff (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl) :
    tmOK (gnarrow (compose (lamParts (splitLet d hd hb).init).wraps)
      (splitLet d hd hb).cont) :=
  narrow_suff (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
    ((init_base_tm (lamParts (splitLet d hd hb).init).body
      (lamParts (splitLet d hd hb).init).wraps (splitLet d hd hb).cont
      (splitLet d hd hb).wraps).mp (xinit_base_tm d hd hb)).2 hn hc

/-- **Under the sufficient premises, the weakened condition on the comparisons of the `let` is
exact.** -/
theorem xinit_suff_iff (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl) :
    tmOK (allocPlug (letVal hγ ((split d).baseAt hb)) (split d).frames)
      ↔ (IsPath u₀
          → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
              (splitLet d hd hb).wraps).dcl) :=
  (xinit_exact hγ d hd hb).trans
    ⟨fun h => h.2, fun h => ⟨xinit_narrow_suff d hd hb hn hc, h⟩⟩

/-- **The output is certified**, from the sufficient premises and the weakened condition. -/
theorem xinit_suff_tm (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
    (hw : IsPath u₀
      → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (splitLet d hd hb).wraps).dcl) :
    tmOK (allocPlug (letVal hγ ((split d).baseAt hb)) (split d).frames) :=
  (xinit_suff_iff hγ d hd hb hn hc).mpr hw

/-- The same from the original comparisons of the `let`.  One direction only. -/
theorem xinit_suff_tm_orig (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
    (hw : IsPath u₀ → (splitLet d hd hb).wraps.dcl) :
    tmOK (allocPlug (letVal hγ ((split d).baseAt hb)) (split d).frames) :=
  xinit_suff_tm hγ d hd hb hn hc (fun hp => weak_dcl _ _ (splitLet d hd hb).wraps (hw hp))

/-- **The store and the output, together**, under the sufficient premises. -/
theorem xinit_suff_certified {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) (d : GTy G Δ t U)
    (hd : tmOK d) (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
    (hw : IsPath u₀
      → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (splitLet d hd hb).wraps).dcl) :
    fnOK (letVal hγ ((split d).baseAt hb)).store
      ∧ tmOK (allocPlug (letVal hγ ((split d).baseAt hb)) (split d).frames) :=
  ⟨xinit_fn hf d hd hb, xinit_suff_tm hγ d hd hb hn hc hw⟩

/-! ## Agreement with GDOT-57 -/

/-- **Parts of a function value with no comparison around the introduction rule**: the type of
the derivation is the precise function type, it is in the row `plain`, and the condition on
the comparisons holds. -/
theorem lam_noWraps : {T₁ : Ty s} → (L : LamParts G Δ S b T₁) → noWraps L.wraps →
    T₁ = .all S L.cod ∧ need T₁ = .plain ∧ L.wraps.dcl
  | _, ⟨_, _, .nil⟩, _ => ⟨rfl, rfl, trivial⟩
  | _, ⟨_, _, .snoc _ _⟩, h => False.elim h

/-- **The condition of GDOT-57 gives the two sufficient premises.** -/
theorem xinit_of_noWraps (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hi : noWraps (lamParts (splitLet d hd hb).init).wraps) :
    need (splitLet d hd hb).T = .plain ∧ (lamParts (splitLet d hd hb).init).wraps.dcl :=
  (lam_noWraps (lamParts (splitLet d hd hb).init) hi).2

/-- **Under the condition of GDOT-57, the condition on the comparisons of the `let` is the one
of `xalloc_iff`.** -/
theorem xinit_cond_of_noWraps (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hi : noWraps (lamParts (splitLet d hd hb).init).wraps) :
    (IsPath u₀
        → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
            (splitLet d hd hb).wraps).dcl)
      ↔ (IsPath u₀
          → (weakWraps (splitLet d hd hb).T (fun _ _ => none) (splitLet d hd hb).wraps).dcl) := by
  rw [← (lam_noWraps (lamParts (splitLet d hd hb).init) hi).1]

/-! ## The step -/

/-- **Any step of the term**: its target, its renaming, and the certificates of the store and
of the output, under the sufficient premises. -/
theorem red_xinit {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) (d : GTy G Δ t U) (hd : tmOK d)
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
    (hw : IsPath u₀
      → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (splitLet d hd hb).wraps).dcl)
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
    xinit_fn hf d hd hb, xinit_suff_tm hγ d hd hb hn hc hw⟩

end

end InitCompare

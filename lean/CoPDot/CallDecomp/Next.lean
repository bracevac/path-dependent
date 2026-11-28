import CallDecomp.Output

/-!
# The returned records of the two call cases and the next witness (GDOT-62, new)

**The returned records**, with `stepOut_decl_split` and `stepOut_cmp_split` of GDOT-60, which
account for the target configuration, the renaming and the type of `idOut`:

* `stepOut_decl_under`, `stepOut_cmp_under`: **a followed body**: the split of the returned
  typing is `declSplit` or `cmpSplit` at the parts of the computed base, under the computed
  frames of the input.  The frames of the output, which are the mapped frames of the stored
  body, come before those.
* `stepOut_decl_term`, `stepOut_cmp_term`: **a body that is a path or a value**: the accepted
  `termSplit` of GDOT-60 at the output and the view of the computed frames.  With no frame
  the output itself is the stopped base; otherwise the innermost frame is part of the new
  base, the output being its initializer typing.

The two cases keep their own outputs.  Nothing identifies the output of the comparison case
with that of the declared-type case.

**The next witness.**

* `base_tm_of`, `readyAtBase`: for a certified typing whose computed decomposition has a given
  hole type, base term and base typing of a stopped term: the certificate of that base typing,
  and the two transports of witnesses, by the accepted `Ready.move`.
* `decl_out_tm`, `cmp_out_tm`: the certificate of the output alone, from the accepted
  certificates of the two cases (`split_parts_tm`, `split_cmp_tm`) and `plug_iff`.
* `nextDeclFollow`, `nextCmpFollow`: a followed body: a witness for the returned record is a
  witness for the output alone, and conversely.
* `decl_base_tm`, `readyDeclBody`, `nextDeclBody`: a body with computed frames, declared type:
  it is a witness for `gsubst_tm arg (split body).typing`, and conversely.
* `cmp_base_tm`, `readyCmpBody`, `nextCmpBody`: the same in the comparison case, for
  **`gsubst_tm arg (gnarrow c₁ (split body).typing)`**: the base typing of the stored body,
  narrowed and then substituted.

These statements say on which derivation the conditions of the accepted `Ready` are read.
They do not derive those conditions from the stored body, and they do not say that narrowing
or substitution keeps a witness.
-/

namespace CallDecomp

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

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {hγ : GStoreTy γ G Δ}

/-! ## Witnesses at a located base -/

/-- The certificate of a typing that is the base typing of the computed decomposition of a
certified typing. -/
theorem base_tm_of {e : Tm s} {U : Ty s} {O : GTy G Δ e U} (hO : tmOK O) {b : Tm s}
    {T : Ty s} {B : GTy G Δ b T} (hT : (split O).T = T) (hb : (split O).base = b)
    (hTy : HEq (split O).typing B) : tmOK B :=
  (tmOK_heq hT hb hTy).mp ((split_tm_iff O).mp hO).1

/-- **Witnesses at a located base**: when the computed decomposition of `O` has the hole type,
the base term and the base typing `B` of a stopped term, a witness for `O` is a witness for
`B`, and conversely. -/
def readyAtBase {e : Tm s} {U : Ty s} {O : GTy G Δ e U} (hO : tmOK O) {b : Tm s} {T : Ty s}
    (B : GTy G Δ b T) (hB : tmOK B) (hs : Stopped b) (hT : (split O).T = T)
    (hb : (split O).base = b) (hTy : HEq (split O).typing B) :
    (Ready hγ B hB → Ready hγ O hO) × (Ready hγ O hO → Ready hγ B hB) :=
  have e₀ : split B = .stop B := split_stopped B hs
  have hT' : (split O).T = (split B).T := hT.trans (congrArg Split.T e₀).symm
  have hb' : (split O).base = (split B).base := hb.trans (congrArg Split.base e₀).symm
  have hTy' : HEq (split O).typing (split B).typing := hTy.trans (typing_heq_of_eq e₀).symm
  ⟨Ready.move hT' hb' hTy', Ready.move hT'.symm hb'.symm hTy'.symm⟩

variable {x : BVar s .var} {p : Path s}

/-! ## A stored body with computed frames -/

/-- The certificate of the substituted base typing of the stored body, from that of the
declared-type output. -/
theorem decl_base_tm {S : Ty s} {T : Ty (s,x)} (hx : G.lookup x = .all S T)
    (hn : ¬ Stopped (fnBody hγ x hx).body) (arg : GTy G Δ (.path p) S) {U : Ty s}
    (w : Wraps G Δ (T.substPath p) U) (hO : tmOK (w.app (appOut hγ hx arg))) :
    tmOK (gsubst_tm arg (split (fnBody hγ x hx).ty).typing) :=
  base_tm_of hO
    ((congrArg Split.T
        ((split_wraps (appOut hγ hx arg) w).trans
          (congrArg (fun r => r.subs w) (split_appOut hγ hx arg)))).trans
      (declSplit_frames hγ hx hn arg w).1)
    ((congrArg Split.base
        ((split_wraps (appOut hγ hx arg) w).trans
          (congrArg (fun r => r.subs w) (split_appOut hγ hx arg)))).trans
      (declSplit_frames hγ hx hn arg w).2.1)
    ((typing_heq_of_eq
        ((split_wraps (appOut hγ hx arg) w).trans
          (congrArg (fun r => r.subs w) (split_appOut hγ hx arg)))).trans
      (declSplit_frames hγ hx hn arg w).2.2.1)

/-- **A stored body with computed frames, declared type**: a witness for the output is a
witness for the accepted substitution of the argument in the base typing of the stored body,
and conversely. -/
def readyDeclBody {S : Ty s} {T : Ty (s,x)} (hx : G.lookup x = .all S T)
    (hn : ¬ Stopped (fnBody hγ x hx).body) (arg : GTy G Δ (.path p) S) {U : Ty s}
    (w : Wraps G Δ (T.substPath p) U) (hO : tmOK (w.app (appOut hγ hx arg))) :
    (Ready hγ (gsubst_tm arg (split (fnBody hγ x hx).ty).typing)
          (decl_base_tm hx hn arg w hO)
        → Ready hγ (w.app (appOut hγ hx arg)) hO)
      × (Ready hγ (w.app (appOut hγ hx arg)) hO
        → Ready hγ (gsubst_tm arg (split (fnBody hγ x hx).ty).typing)
          (decl_base_tm hx hn arg w hO)) :=
  readyAtBase hO (gsubst_tm arg (split (fnBody hγ x hx).ty).typing)
    (decl_base_tm hx hn arg w hO)
    (stopped_subst (split_base_stopped (fnBody hγ x hx).ty) (PathSubst.one p))
    ((congrArg Split.T
        ((split_wraps (appOut hγ hx arg) w).trans
          (congrArg (fun r => r.subs w) (split_appOut hγ hx arg)))).trans
      (declSplit_frames hγ hx hn arg w).1)
    ((congrArg Split.base
        ((split_wraps (appOut hγ hx arg) w).trans
          (congrArg (fun r => r.subs w) (split_appOut hγ hx arg)))).trans
      (declSplit_frames hγ hx hn arg w).2.1)
    ((typing_heq_of_eq
        ((split_wraps (appOut hγ hx arg) w).trans
          (congrArg (fun r => r.subs w) (split_appOut hγ hx arg)))).trans
      (declSplit_frames hγ hx hn arg w).2.2.1)

/-- The certificate of the narrowed and substituted base typing of the stored body, from that
of the comparison output. -/
theorem cmp_base_tm {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (hn : ¬ Stopped (fnBody hγ x hx).body) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (arg : GTy G Δ (.path p) S₂) {U : Ty s}
    (w : Wraps G Δ (T₂.substPath p) U) (hO : tmOK (cmpWrapOut hγ hx c₁ c₂ arg w)) :
    tmOK (gsubst_tm arg (gnarrow c₁ (split (fnBody hγ x hx).ty).typing)) :=
  base_tm_of hO
    ((congrArg Split.T (split_cmpWrapOut hγ hx c₁ c₂ arg w)).trans
      (cmpSplit_frames hγ hx hn c₁ c₂ arg w).1)
    ((congrArg Split.base (split_cmpWrapOut hγ hx c₁ c₂ arg w)).trans
      (cmpSplit_frames hγ hx hn c₁ c₂ arg w).2.1)
    ((typing_heq_of_eq (split_cmpWrapOut hγ hx c₁ c₂ arg w)).trans
      (cmpSplit_frames hγ hx hn c₁ c₂ arg w).2.2.1)

/-- **A stored body with computed frames, comparison case**: a witness for the output is a
witness for the accepted substitution of the argument in the accepted narrowing of the base
typing of the stored body, and conversely. -/
def readyCmpBody {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (hn : ¬ Stopped (fnBody hγ x hx).body) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (arg : GTy G Δ (.path p) S₂) {U : Ty s}
    (w : Wraps G Δ (T₂.substPath p) U) (hO : tmOK (cmpWrapOut hγ hx c₁ c₂ arg w)) :
    (Ready hγ (gsubst_tm arg (gnarrow c₁ (split (fnBody hγ x hx).ty).typing))
          (cmp_base_tm hx hn c₁ c₂ arg w hO)
        → Ready hγ (cmpWrapOut hγ hx c₁ c₂ arg w) hO)
      × (Ready hγ (cmpWrapOut hγ hx c₁ c₂ arg w) hO
        → Ready hγ (gsubst_tm arg (gnarrow c₁ (split (fnBody hγ x hx).ty).typing))
          (cmp_base_tm hx hn c₁ c₂ arg w hO)) :=
  readyAtBase hO (gsubst_tm arg (gnarrow c₁ (split (fnBody hγ x hx).ty).typing))
    (cmp_base_tm hx hn c₁ c₂ arg w hO)
    (stopped_subst (split_base_stopped (fnBody hγ x hx).ty) (PathSubst.one p))
    ((congrArg Split.T (split_cmpWrapOut hγ hx c₁ c₂ arg w)).trans
      (cmpSplit_frames hγ hx hn c₁ c₂ arg w).1)
    ((congrArg Split.base (split_cmpWrapOut hγ hx c₁ c₂ arg w)).trans
      (cmpSplit_frames hγ hx hn c₁ c₂ arg w).2.1)
    ((typing_heq_of_eq (split_cmpWrapOut hγ hx c₁ c₂ arg w)).trans
      (cmpSplit_frames hγ hx hn c₁ c₂ arg w).2.2.1)

end

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {t : Tm s} {U : Ty s}
  {hγ : GStoreTy γ G Δ} {d : GTy G Δ t U} {hd : tmOK d} {c' : PDot.Source.Conf}
  {ρ : Rename s c'.s}

/-! ## The returned record of the declared-type case -/

/-- **A followed body**: the split of the returned typing is the decomposition of the output
from the stored body, under the computed frames of the input. -/
theorem stepOut_decl_under (hf : fnOK hγ) {x : BVar s .var} {p : Path s}
    (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x
      = .all (appParts ((split d).baseAt hb)).dom (appParts ((split d).baseAt hb)).res)
    (hw : IsPath (fnBody hγ x hx).body → (appParts ((split d).baseAt hb)).wraps.dcl)
    (hfb : Follow (fnBody hγ x hx).body) (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (split (stepOut hf (.decl hb hx hw : Ready hγ d hd) hr).typing)
      ((declSplit hγ hx (appParts ((split d).baseAt hb)).arg
          (appParts ((split d).baseAt hb)).wraps).under (split d).frames) :=
  (stepOut_decl_split hf hb hx hw hr).trans
    (heq_of_eq
      ((plugSplit_follow (follow_subst hfb (PathSubst.one p))
          (declPartsOut hγ ((split d).baseAt hb) hx) (split d).frames).trans
        (congrArg (fun r => r.under (split d).frames)
          (split_declPartsOut hγ ((split d).baseAt hb) hx))))

/-- **A body that is a path or a value**: the accepted decomposition of GDOT-60 at the output
and the view of the computed frames. -/
theorem stepOut_decl_term (hf : fnOK hγ) {x : BVar s .var} {p : Path s}
    (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x
      = .all (appParts ((split d).baseAt hb)).dom (appParts ((split d).baseAt hb)).res)
    (hw : IsPath (fnBody hγ x hx).body → (appParts ((split d).baseAt hb)).wraps.dcl)
    (hnb : ¬ Follow (fnBody hγ x hx).body) (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (split (stepOut hf (.decl hb hx hw : Ready hγ d hd) hr).typing)
      (termSplit (declPartsOut hγ ((split d).baseAt hb) hx) (split d).frames.view) :=
  (stepOut_decl_split hf hb hx hw hr).trans
    (heq_of_eq
      (plugSplit_term (not_follow_subst hnb (PathSubst.one p))
        (declPartsOut hγ ((split d).baseAt hb) hx) (split d).frames))

/-- The certificate of the output alone, from the accepted certificate of the output in the
computed frames. -/
theorem decl_out_tm (hd : tmOK d) (hf : fnOK hγ) {x : BVar s .var} {p : Path s}
    (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x
      = .all (appParts ((split d).baseAt hb)).dom (appParts ((split d).baseAt hb)).res)
    (hw : IsPath (fnBody hγ x hx).body → (appParts ((split d).baseAt hb)).wraps.dcl) :
    tmOK (declPartsOut hγ ((split d).baseAt hb) hx) :=
  ((plug_iff (split d).frames (declPartsOut hγ ((split d).baseAt hb) hx)).mp
    (split_parts_tm hf d hd hb hx hw)).1

/-- **A followed body**: a witness for the returned record is a witness for the output alone,
and conversely. -/
def nextDeclFollow (hf : fnOK hγ) {x : BVar s .var} {p : Path s}
    (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x
      = .all (appParts ((split d).baseAt hb)).dom (appParts ((split d).baseAt hb)).res)
    (hw : IsPath (fnBody hγ x hx).body → (appParts ((split d).baseAt hb)).wraps.dcl)
    (hfb : Follow (fnBody hγ x hx).body) (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    (Ready hγ (declPartsOut hγ ((split d).baseAt hb) hx) (decl_out_tm hd hf hb hx hw)
        → Next (stepOut hf (.decl hb hx hw : Ready hγ d hd) hr))
      × (Next (stepOut hf (.decl hb hx hw : Ready hγ d hd) hr)
        → Ready hγ (declPartsOut hγ ((split d).baseAt hb) hx) (decl_out_tm hd hf hb hx hw)) :=
  ⟨fun r =>
      (nextDecl hf hb hx hw hr).1
        (readyUnder (follow_subst hfb (PathSubst.one p))
          (declPartsOut hγ ((split d).baseAt hb) hx) (decl_out_tm hd hf hb hx hw) (split d).frames
          (red_split_parts hγ hf d hd hb hx hw hr).2.2 r),
    fun r =>
      readyOf (follow_subst hfb (PathSubst.one p)) (declPartsOut hγ ((split d).baseAt hb) hx)
        (decl_out_tm hd hf hb hx hw) (split d).frames
        (red_split_parts hγ hf d hd hb hx hw hr).2.2 ((nextDecl hf hb hx hw hr).2 r)⟩

/-- **A stored body with computed frames**: a witness for the returned record is a witness for
the accepted substitution of the argument in the base typing of the stored body, and
conversely. -/
def nextDeclBody (hf : fnOK hγ) {x : BVar s .var} {p : Path s}
    (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x
      = .all (appParts ((split d).baseAt hb)).dom (appParts ((split d).baseAt hb)).res)
    (hw : IsPath (fnBody hγ x hx).body → (appParts ((split d).baseAt hb)).wraps.dcl)
    (hnb : ¬ Stopped (fnBody hγ x hx).body) (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    (Ready hγ
          (gsubst_tm (appParts ((split d).baseAt hb)).arg (split (fnBody hγ x hx).ty).typing)
          (decl_base_tm hx hnb (appParts ((split d).baseAt hb)).arg
            (appParts ((split d).baseAt hb)).wraps (decl_out_tm hd hf hb hx hw))
        → Next (stepOut hf (.decl hb hx hw : Ready hγ d hd) hr))
      × (Next (stepOut hf (.decl hb hx hw : Ready hγ d hd) hr)
        → Ready hγ
          (gsubst_tm (appParts ((split d).baseAt hb)).arg (split (fnBody hγ x hx).ty).typing)
          (decl_base_tm hx hnb (appParts ((split d).baseAt hb)).arg
            (appParts ((split d).baseAt hb)).wraps (decl_out_tm hd hf hb hx hw))) :=
  ⟨fun r =>
      (nextDeclFollow hf hb hx hw (follow_of_not_stopped hnb) hr).1
        ((readyDeclBody hx hnb (appParts ((split d).baseAt hb)).arg
          (appParts ((split d).baseAt hb)).wraps (decl_out_tm hd hf hb hx hw)).1 r),
    fun r =>
      (readyDeclBody hx hnb (appParts ((split d).baseAt hb)).arg
          (appParts ((split d).baseAt hb)).wraps (decl_out_tm hd hf hb hx hw)).2
        ((nextDeclFollow hf hb hx hw (follow_of_not_stopped hnb) hr).2 r)⟩

/-! ## The returned record of the comparison case -/

/-- **A followed body**: the split of the returned typing is the decomposition of the output
from the stored body, under the computed frames of the input. -/
theorem stepOut_cmp_under (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} {p : Path s} (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x = .all S₁ T₁) (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁))
    (c₁ : GSub G Δ S₂ S₁) (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (d₂ : GTy G Δ (.path p) S₂)
    (wIn : Wraps G Δ (T₂.substPath p) (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁) (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    (hw : IsPath (fnBody hγ x hx).body → wIn.dcl) (hfb : Follow (fnBody hγ x hx).body)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq
      (split
        (stepOut hf (.cmp hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw : Ready hγ d hd) hr).typing)
      ((cmpSplit hγ hx c₁ c₂ d₂ wIn).under (split d).frames) :=
  (stepOut_cmp_split hf hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw hr).trans
    (heq_of_eq
      ((plugSplit_follow (follow_subst hfb (PathSubst.one p)) (cmpWrapOut hγ hx c₁ c₂ d₂ wIn)
          (split d).frames).trans
        (congrArg (fun r => r.under (split d).frames) (split_cmpWrapOut hγ hx c₁ c₂ d₂ wIn))))

/-- **A body that is a path or a value.** -/
theorem stepOut_cmp_term (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} {p : Path s} (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x = .all S₁ T₁) (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁))
    (c₁ : GSub G Δ S₂ S₁) (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (d₂ : GTy G Δ (.path p) S₂)
    (wIn : Wraps G Δ (T₂.substPath p) (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁) (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    (hw : IsPath (fnBody hγ x hx).body → wIn.dcl) (hnb : ¬ Follow (fnBody hγ x hx).body)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq
      (split
        (stepOut hf (.cmp hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw : Ready hγ d hd) hr).typing)
      (termSplit (cmpWrapOut hγ hx c₁ c₂ d₂ wIn) (split d).frames.view) :=
  (stepOut_cmp_split hf hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw hr).trans
    (heq_of_eq
      (plugSplit_term (not_follow_subst hnb (PathSubst.one p))
        (cmpWrapOut hγ hx c₁ c₂ d₂ wIn) (split d).frames))

/-- The certificate of the output alone. -/
theorem cmp_out_tm (hd : tmOK d) (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} {p : Path s} (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x = .all S₁ T₁)
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (d₂ : GTy G Δ (.path p) S₂)
    (wIn : Wraps G Δ (T₂.substPath p) (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁) (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    (hw : IsPath (fnBody hγ x hx).body → wIn.dcl) :
    tmOK (cmpWrapOut hγ hx c₁ c₂ d₂ wIn) :=
  ((plug_iff (split d).frames (cmpWrapOut hγ hx c₁ c₂ d₂ wIn)).mp
    (split_cmp_tm hf d hd hx df₀ c₁ c₂ d₂ hb wIn he hn h₁ h₂ hw)).1

/-- **A followed body**: a witness for the returned record is a witness for the output alone,
and conversely. -/
def nextCmpFollow (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)}
    {p : Path s} (hb : (split d).base = .app (.var x) p) (hx : G.lookup x = .all S₁ T₁)
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (d₂ : GTy G Δ (.path p) S₂)
    (wIn : Wraps G Δ (T₂.substPath p) (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁) (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    (hw : IsPath (fnBody hγ x hx).body → wIn.dcl) (hfb : Follow (fnBody hγ x hx).body)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    (Ready hγ (cmpWrapOut hγ hx c₁ c₂ d₂ wIn)
          (cmp_out_tm hd hf hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw)
        → Next
          (stepOut hf (.cmp hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw : Ready hγ d hd) hr))
      × (Next (stepOut hf (.cmp hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw : Ready hγ d hd) hr)
        → Ready hγ (cmpWrapOut hγ hx c₁ c₂ d₂ wIn)
          (cmp_out_tm hd hf hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw)) :=
  ⟨fun r =>
      (nextCmp hf hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw hr).1
        (readyUnder (follow_subst hfb (PathSubst.one p)) (cmpWrapOut hγ hx c₁ c₂ d₂ wIn)
          (cmp_out_tm hd hf hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw) (split d).frames
          (red_split_cmp hγ hf d hd hx df₀ c₁ c₂ d₂ hb wIn he hn h₁ h₂ hw hr).2.2 r),
    fun r =>
      readyOf (follow_subst hfb (PathSubst.one p)) (cmpWrapOut hγ hx c₁ c₂ d₂ wIn)
        (cmp_out_tm hd hf hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw) (split d).frames
        (red_split_cmp hγ hf d hd hx df₀ c₁ c₂ d₂ hb wIn he hn h₁ h₂ hw hr).2.2
        ((nextCmp hf hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw hr).2 r)⟩

/-- **A stored body with computed frames**: a witness for the returned record is a witness for
the accepted substitution of the argument in the accepted narrowing of the base typing of the
stored body, and conversely. -/
def nextCmpBody (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)}
    {p : Path s} (hb : (split d).base = .app (.var x) p) (hx : G.lookup x = .all S₁ T₁)
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (d₂ : GTy G Δ (.path p) S₂)
    (wIn : Wraps G Δ (T₂.substPath p) (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁) (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    (hw : IsPath (fnBody hγ x hx).body → wIn.dcl) (hnb : ¬ Stopped (fnBody hγ x hx).body)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    (Ready hγ (gsubst_tm d₂ (gnarrow c₁ (split (fnBody hγ x hx).ty).typing))
          (cmp_base_tm hx hnb c₁ c₂ d₂ wIn
            (cmp_out_tm hd hf hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw))
        → Next
          (stepOut hf (.cmp hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw : Ready hγ d hd) hr))
      × (Next (stepOut hf (.cmp hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw : Ready hγ d hd) hr)
        → Ready hγ (gsubst_tm d₂ (gnarrow c₁ (split (fnBody hγ x hx).ty).typing))
          (cmp_base_tm hx hnb c₁ c₂ d₂ wIn
            (cmp_out_tm hd hf hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw))) :=
  ⟨fun r =>
      (nextCmpFollow hf hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw (follow_of_not_stopped hnb)
          hr).1
        ((readyCmpBody hx hnb c₁ c₂ d₂ wIn
          (cmp_out_tm hd hf hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw)).1 r),
    fun r =>
      (readyCmpBody hx hnb c₁ c₂ d₂ wIn
          (cmp_out_tm hd hf hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw)).2
        ((nextCmpFollow hf hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw (follow_of_not_stopped hnb)
          hr).2 r)⟩

end

end CallDecomp

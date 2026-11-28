import ConditionalStep.Ready

/-!
# One conditional step, returning the output of the selected case (GDOT-59, new)

**The target record** (`StepOut U c' ρ`), for a result type `U` of the source, a target
configuration `c'` and the renaming `ρ` of the step: a context `G'` and a claim environment
`Δ'` over the signature of `c'`, a typing of the store of `c'`, a typing of the term of `c'`
at **`U.rename ρ`**, `fnOK` of that store typing and `tmOK` of that term typing.

* `idOut`: the record at a target with the same store and the identity renaming.  The typing
  is moved along `Ty.rename_id` by the accepted `gretype`; `idOut_typing`: it is the given
  typing, heterogeneously.
* `succOut`: the record at the target of an allocation, with the renaming `Rename.succ`, from
  a record `r` of the accepted store extension: the context and claims of `r`, its store, and
  a typing at `U.weaken`, which is `U.rename Rename.succ` by definition.
* `StepOut.cast`: a record for a configuration and a renaming that are equal to given ones.
  `cast_G`, `cast_Δ`, `cast_store`, `cast_typing`: its four components are those of the given
  record, heterogeneously.

**The result** (`stepOut hf r hr`): for `hf : fnOK hγ`, a witness `r : Ready hγ d hd` and
**any** step `hr : Red ⟨s, γ, t⟩ c' ρ`, a record `StepOut U c' ρ`.  By cases on the witness:

* `path`, `fn`: there is no step (`base_path_no_red`, `base_val_no_red`).
* `decl`, `cmp`, `letPath`: the accepted result for that case identifies `c'` and `ρ` (with
  `Red.det`) and certifies its output; the record is `idOut` of that output, cast to `c'`
  and `ρ`.
* `letFn`: the same with `succOut` of the accepted record `letVal hγ ((split d).baseAt hb)`
  and its `allocPlug` in the computed frames.

Nothing of the accepted results is proved again.  The record is data; no choice principle is
used: the case is the one of the witness.

**The theorem** (`ready_step`): under a witness, every step of the term has a target with a
typed store with `fnOK` and a typing of its term at `U.rename ρ` with `tmOK`.

**Agreement with the selected case.**  The components of the record are the actual output of
the case, heterogeneously (the record is indexed by `c'` and `ρ`):

* `stepOut_decl_typing`: the output `declPartsOut` at the computed base, in the computed
  frames; `stepOut_cmp_typing`: `cmpWrapOut` at the displayed data;
  `stepOut_letPath_typing`: `pathOut` of the extracted parts.  `stepOut_decl_store`,
  `stepOut_cmp_store`, `stepOut_letPath_store`: the store typing is the given `hγ`.
* `stepOut_letFn_typing`: `allocPlug` of the accepted record in the computed frames;
  `stepOut_letFn_store`: the store of that record; `stepOut_letFn_G`, `stepOut_letFn_Δ`: its
  declaration and claims over the given context and claims.

So the record is not some typing of the target: it is the computed output of the chosen case.
A certified typing of the same target obtained otherwise is not what `stepOut` returns.

The witness is a premise of each step.  Nothing here says that the target has a witness.
-/

namespace ConditionalStep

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

/-- **A certified typing of the target of a step**: a context and claims for the target, a
typing of its store and of its term at the renamed type, with both certificates. -/
structure StepOut {s : Sig} (U : Ty s) (c' : PDot.Source.Conf) (ρ : Rename s c'.s) : Type where
  /-- The context of the target. -/
  G' : Ctx c'.s
  /-- The claims of the target. -/
  Δ' : SCl c'.s
  /-- The typing of the store of the target. -/
  store : GStoreTy c'.store G' Δ'
  /-- The typing of the term of the target, at the renamed type. -/
  typing : GTy G' Δ' c'.tm (U.rename ρ)
  /-- The function entries of the store are certified. -/
  fn : fnOK store
  /-- The typing of the term is certified. -/
  tm : tmOK typing

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-! ## The transports -/

/-- A typing moved along an equation of its type is that typing, heterogeneously. -/
theorem gretype_heq {u : Tm s} {T U : Ty s} (e : T = U) (h : GTy G Δ u T) :
    HEq (gretype e h) h := by
  subst e
  exact HEq.rfl

/-- **The record for a configuration and a renaming equal to given ones.** -/
def StepOut.cast {U : Ty s} {c₀ c' : PDot.Source.Conf} {ρ₀ : Rename s c₀.s}
    {ρ : Rename s c'.s} (hc : c' = c₀) (hρ : HEq ρ ρ₀) (o : StepOut U c₀ ρ₀) :
    StepOut U c' ρ := by
  subst hc
  cases eq_of_heq hρ
  exact o

theorem cast_G {U : Ty s} {c₀ c' : PDot.Source.Conf} {ρ₀ : Rename s c₀.s} {ρ : Rename s c'.s}
    (hc : c' = c₀) (hρ : HEq ρ ρ₀) (o : StepOut U c₀ ρ₀) :
    HEq (StepOut.cast hc hρ o).G' o.G' := by
  subst hc
  cases eq_of_heq hρ
  exact HEq.rfl

theorem cast_Δ {U : Ty s} {c₀ c' : PDot.Source.Conf} {ρ₀ : Rename s c₀.s} {ρ : Rename s c'.s}
    (hc : c' = c₀) (hρ : HEq ρ ρ₀) (o : StepOut U c₀ ρ₀) :
    HEq (StepOut.cast hc hρ o).Δ' o.Δ' := by
  subst hc
  cases eq_of_heq hρ
  exact HEq.rfl

theorem cast_store {U : Ty s} {c₀ c' : PDot.Source.Conf} {ρ₀ : Rename s c₀.s}
    {ρ : Rename s c'.s} (hc : c' = c₀) (hρ : HEq ρ ρ₀) (o : StepOut U c₀ ρ₀) :
    HEq (StepOut.cast hc hρ o).store o.store := by
  subst hc
  cases eq_of_heq hρ
  exact HEq.rfl

theorem cast_typing {U : Ty s} {c₀ c' : PDot.Source.Conf} {ρ₀ : Rename s c₀.s}
    {ρ : Rename s c'.s} (hc : c' = c₀) (hρ : HEq ρ ρ₀) (o : StepOut U c₀ ρ₀) :
    HEq (StepOut.cast hc hρ o).typing o.typing := by
  subst hc
  cases eq_of_heq hρ
  exact HEq.rfl

/-! ## The two shapes of target -/

/-- **The record at a target with the same store and the identity renaming.** -/
def idOut (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {t' : Tm s} {U : Ty s} (o : GTy G Δ t' U)
    (ho : tmOK o) : StepOut U ⟨s, γ, t'⟩ (Rename.id : Rename s s) :=
  { G' := G
    Δ' := Δ
    store := hγ
    typing := gretype (Ty.rename_id U).symm o
    fn := hf
    tm := (tmOK_gretype (Ty.rename_id U).symm o).mpr ho }

/-- Its typing is the given one, up to the type index. -/
theorem idOut_typing (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {t' : Tm s} {U : Ty s}
    (o : GTy G Δ t' U) (ho : tmOK o) : HEq (idOut hγ hf o ho).typing o :=
  gretype_heq (Ty.rename_id U).symm o

/-- **The record at the target of an allocation**, from a record of the store extension. -/
def succOut {v : Val s} {u₀ : Tm (s,x)} {T : Ty s} (r : LetVal γ G Δ v u₀ T) {t' : Tm (s,x)}
    {U : Ty s} (o : GTy (G.cons r.W) (Δ.cons r.N) t' U.weaken) (hs : fnOK r.store)
    (ho : tmOK o) : StepOut U ⟨(s,x), γ.cons v, t'⟩ (Rename.succ : Rename s (s,x)) :=
  { G' := G.cons r.W
    Δ' := Δ.cons r.N
    store := r.store
    typing := o
    fn := hs
    tm := ho }

variable {t : Tm s} {U : Ty s}

/-! ## The result -/

/-- **The certified typing of the target of any step, from a witness**: the output of the case
that the witness selects. -/
def stepOut {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {d : GTy G Δ t U} {hd : tmOK d} :
    Ready hγ d hd → {c' : PDot.Source.Conf} → {ρ : Rename s c'.s} →
    PDot.Source.Red ⟨s, γ, t⟩ c' ρ → StepOut U c' ρ
  | .path hb, _, _, hr => False.elim (base_path_no_red d hb hr)
  | .fn hb, _, _, hr => False.elim (base_val_no_red d hb hr)
  | .decl hb hx hw, _, _, hr =>
      StepOut.cast (red_split_parts hγ hf d hd hb hx hw hr).1
        (red_split_parts hγ hf d hd hb hx hw hr).2.1
        (idOut hγ hf ((split d).frames.plug (declPartsOut hγ ((split d).baseAt hb) hx))
          (red_split_parts hγ hf d hd hb hx hw hr).2.2)
  | .cmp hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw, _, _, hr =>
      StepOut.cast (red_split_cmp hγ hf d hd hx df₀ c₁ c₂ d₂ hb wIn he hn h₁ h₂ hw hr).1
        (red_split_cmp hγ hf d hd hx df₀ c₁ c₂ d₂ hb wIn he hn h₁ h₂ hw hr).2.1
        (idOut hγ hf ((split d).frames.plug (cmpWrapOut hγ hx c₁ c₂ d₂ wIn))
          (red_split_cmp hγ hf d hd hx df₀ c₁ c₂ d₂ hb wIn he hn h₁ h₂ hw hr).2.2)
  | .letPath hb hI hw, _, _, hr =>
      StepOut.cast (red_xpath d hd hb hI hw hr).1 (red_xpath d hd hb hI hw hr).2.1
        (idOut hγ hf ((split d).frames.plug (pathOut (splitLet d hd hb)))
          (red_xpath d hd hb hI hw hr).2.2)
  | .letFn hb hn hc hw, _, _, hr =>
      StepOut.cast (red_xinit hf d hd hb hn hc hw hr).1 (red_xinit hf d hd hb hn hc hw hr).2.1
        (succOut (letVal hγ ((split d).baseAt hb))
          (allocPlug (letVal hγ ((split d).baseAt hb)) (split d).frames)
          (red_xinit hf d hd hb hn hc hw hr).2.2.1 (red_xinit hf d hd hb hn hc hw hr).2.2.2)

/-- **One conditional step**: under a witness, every step of the term has a target with a
typed store with certified function entries and a certified typing of its term at the renamed
type. -/
theorem ready_step {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {d : GTy G Δ t U} {hd : tmOK d}
    (r : Ready hγ d hd) {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    ∃ (G' : Ctx c'.s) (Δ' : SCl c'.s) (hγ' : GStoreTy c'.store G' Δ')
      (d' : GTy G' Δ' c'.tm (U.rename ρ)), fnOK hγ' ∧ tmOK d' :=
  ⟨(stepOut hf r hr).G', (stepOut hf r hr).Δ', (stepOut hf r hr).store,
    (stepOut hf r hr).typing, (stepOut hf r hr).fn, (stepOut hf r hr).tm⟩

/-! ## Agreement with the selected case -/

variable {hγ : GStoreTy γ G Δ} {d : GTy G Δ t U} {hd : tmOK d} {c' : PDot.Source.Conf}
  {ρ : Rename s c'.s}

/-- **The declared-type case returns the output computed from the parts of the computed
base**, in the computed frames. -/
theorem stepOut_decl_typing (hf : fnOK hγ) {x : BVar s .var} {p : Path s}
    (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x
      = .all (appParts ((split d).baseAt hb)).dom (appParts ((split d).baseAt hb)).res)
    (hw : IsPath (fnBody hγ x hx).body → (appParts ((split d).baseAt hb)).wraps.dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (stepOut hf (.decl hb hx hw : Ready hγ d hd) hr).typing
      ((split d).frames.plug (declPartsOut hγ ((split d).baseAt hb) hx)) :=
  (cast_typing _ _ _).trans (idOut_typing hγ hf _ _)

/-- Its store typing is the given one. -/
theorem stepOut_decl_store (hf : fnOK hγ) {x : BVar s .var} {p : Path s}
    (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x
      = .all (appParts ((split d).baseAt hb)).dom (appParts ((split d).baseAt hb)).res)
    (hw : IsPath (fnBody hγ x hx).body → (appParts ((split d).baseAt hb)).wraps.dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (stepOut hf (.decl hb hx hw : Ready hγ d hd) hr).store hγ :=
  cast_store _ _ _

/-- **The comparison case returns the output of GDOT-50 at the displayed data**, in the
computed frames. -/
theorem stepOut_cmp_typing (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} {p : Path s} (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x = .all S₁ T₁) (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁))
    (c₁ : GSub G Δ S₂ S₁) (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (d₂ : GTy G Δ (.path p) S₂)
    (wIn : Wraps G Δ (T₂.substPath p) (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁) (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    (hw : IsPath (fnBody hγ x hx).body → wIn.dcl) (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (stepOut hf (.cmp hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw : Ready hγ d hd) hr).typing
      ((split d).frames.plug (cmpWrapOut hγ hx c₁ c₂ d₂ wIn)) :=
  (cast_typing _ _ _).trans (idOut_typing hγ hf _ _)

/-- Its store typing is the given one. -/
theorem stepOut_cmp_store (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} {p : Path s} (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x = .all S₁ T₁) (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁))
    (c₁ : GSub G Δ S₂ S₁) (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (d₂ : GTy G Δ (.path p) S₂)
    (wIn : Wraps G Δ (T₂.substPath p) (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁) (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    (hw : IsPath (fnBody hγ x hx).body → wIn.dcl) (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (stepOut hf (.cmp hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw : Ready hγ d hd) hr).store
      hγ :=
  cast_store _ _ _

/-- **The path-binding case returns the output of GDOT-52 at the extracted parts**, in the
computed frames. -/
theorem stepOut_letPath_typing (hf : fnOK hγ) {p : Path s} {u₀ : Tm (s,x)}
    (hb : (split d).base = .lett (.path p) u₀)
    (hI : imgOK (splitLet d hd hb).T (splitLet d hd hb).init)
    (hw : IsPath u₀ → (splitLet d hd hb).wraps.dcl) (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (stepOut hf (.letPath hb hI hw : Ready hγ d hd) hr).typing
      ((split d).frames.plug (pathOut (splitLet d hd hb))) :=
  (cast_typing _ _ _).trans (idOut_typing hγ hf _ _)

/-- Its store typing is the given one. -/
theorem stepOut_letPath_store (hf : fnOK hγ) {p : Path s} {u₀ : Tm (s,x)}
    (hb : (split d).base = .lett (.path p) u₀)
    (hI : imgOK (splitLet d hd hb).T (splitLet d hd hb).init)
    (hw : IsPath u₀ → (splitLet d hd hb).wraps.dcl) (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (stepOut hf (.letPath hb hI hw : Ready hγ d hd) hr).store hγ :=
  cast_store _ _ _

/-- **The allocation case returns the continuation of the accepted record in the computed
frames weakened once.** -/
theorem stepOut_letFn_typing (hf : fnOK hγ) {S : Ty s} {b : Tm (s,x)} {u₀ : Tm (s,x)}
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
    (hw : IsPath u₀
      → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (splitLet d hd hb).wraps).dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (stepOut hf (.letFn hb hn hc hw : Ready hγ d hd) hr).typing
      (allocPlug (letVal hγ ((split d).baseAt hb)) (split d).frames) :=
  cast_typing _ _ _

/-- Its store typing is the store of the accepted record. -/
theorem stepOut_letFn_store (hf : fnOK hγ) {S : Ty s} {b : Tm (s,x)} {u₀ : Tm (s,x)}
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
    (hw : IsPath u₀
      → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (splitLet d hd hb).wraps).dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (stepOut hf (.letFn hb hn hc hw : Ready hγ d hd) hr).store
      (letVal hγ ((split d).baseAt hb)).store :=
  cast_store _ _ _

/-- Its context is the given one with the declaration of the accepted record. -/
theorem stepOut_letFn_G (hf : fnOK hγ) {S : Ty s} {b : Tm (s,x)} {u₀ : Tm (s,x)}
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
    (hw : IsPath u₀
      → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (splitLet d hd hb).wraps).dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (stepOut hf (.letFn hb hn hc hw : Ready hγ d hd) hr).G'
      (G.cons (letVal hγ ((split d).baseAt hb)).W) :=
  cast_G _ _ _

/-- Its claims are the given ones with the claims of the accepted record. -/
theorem stepOut_letFn_Δ (hf : fnOK hγ) {S : Ty s} {b : Tm (s,x)} {u₀ : Tm (s,x)}
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
    (hw : IsPath u₀
      → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (splitLet d hd hb).wraps).dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (stepOut hf (.letFn hb hn hc hw : Ready hγ d hd) hr).Δ'
      (Δ.cons (letVal hγ ((split d).baseAt hb)).N) :=
  cast_Δ _ _ _

end

end ConditionalStep

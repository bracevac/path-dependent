import ReturnedDecomp.Plugged

/-!
# Where the next witness reads its conditions (GDOT-60, new)

The equations of `Plugged` at the typings that `stepOut` returns, and the conditions of the
accepted `Ready` at the new computed base.  **Nothing here shows that a condition holds.**

**The split of a returned typing.**  `stepOut` returns a record over an arbitrary target
configuration.  The agreement statements of GDOT-59 identify its typing with the output of
the selected case, heterogeneously; `split` of the two sides can be compared once the
signature, the context, the claims, the term and the type are identified too.

* `split_agree_id`, `split_agree_succ`: for a record at a target and a renaming given by the
  equations of the accepted results, whose context, claims and typing agree with a typing
  `D`, `split` of its typing is `split D` (`HEq`).  The identity case accounts for the type
  `U.rename Rename.id` of `idOut` by `Ty.rename_id`; both account for `StepOut.cast` by the
  equation of configurations.
* `stepOut_decl_G`, `stepOut_decl_Δ`, and the same for `cmp` and `letPath`: the context and
  the claims of the record at a case that does not allocate are the given ones.  GDOT-59 has
  these for the allocation.
* `stepOut_decl_split`, `stepOut_cmp_split`, `stepOut_letPath_split`: **the split of the
  returned typing is `plugSplit out (split d).frames`**, for the output `out` of the selected
  case and the computed frames of the input.
* `stepOut_letFn_split`: at an allocation it is
  `plugSplit r.cont (weakFrames r.W r.N (split d).frames)` for the accepted record `r`: the
  frames weakened once, in the extended context.  Nothing is weakened again, and no
  commutation of `split` with weakening is used.
* `alloc_split_follow`, `alloc_split_cons`, `alloc_split_nil`: the three cases at an
  allocation; the first frame of the weakened stack is the weakened first frame
  (`weakFrames_cons`).
* `Next o`: the witnesses for a returned record, at its own store typing, typing and
  certificate.  `readyAgreeId`, `readyAgreeSucc`, and `nextDecl`, `nextCmp`, `nextLetPath`,
  `nextLetFn`: **a witness for the returned record is a witness for the output of the selected
  case in the frames, and conversely**; at an allocation in the store of the accepted record.
  The certificate of the plugged output is the one that the accepted result gives.

**The parts of a base that is a `let` of the first frame.**  For a derivation with
`split d = ⟨T₁, let z = t' in u, w.app (ty_let o du), rest, _⟩`:

* `parts_at_let`: every statement about `⟨T, W, o, du, w⟩` holds of `splitLet d hd hb`; the
  parts that the accepted extraction computes are the result typing `o`, the first
  continuation premise `du` and the first wrappers `w` (`let_parts`, `HEq`, and
  `let_parts_T`, `let_parts_init`, `let_parts_cont`, `let_parts_wraps`).
* `let_base_certs`: from the certificate of `d`, the certificates of `o`, of `du` and of the
  remaining frames.

**The conditions of the next witness.**

* A path typing `o` (`let_path_cond`, `readyLetPath`, `ready_let_path`): a witness exists
  exactly with **the image condition of `o` at the bound type `T` of the first frame** and
  **the wrappers `w` of that frame in the spine class when its continuation is a path**.
* A typing `o` of a function value (`let_fn_cond`, `readyLetFn`, `ready_let_fn`): exactly with
  `T` in the row `plain`, **the wrappers that `lamParts o` extracts around the introduction
  rule** in the spine class, and the first wrappers `w` weakened at the function declaration
  `∀(S) (lamParts o).cod` in the spine class when the continuation is a path.  The typing `o`
  is the actual one.
* `readyConsPath`, `ready_cons_path`, `readyConsFn`, `ready_cons_fn`: these at
  `(Frames.cons du w rest).plug o`.
* `pathCond`, `fnCond`, `ready_path_view`, `readyPathView`, `ready_fn_view`, `readyFnView`:
  **for an arbitrary stack**, the conditions as a function of the computed view of the
  stack: none under the empty stack, the located ones under a first frame.
* **A followed result** (`Ready.move`, `readyUnder`, `readyOf`): the conditions of a witness
  are statements about the hole type, the base term and the base typing of the computed
  decomposition (`tripleMove`); these are those of the split of the result itself
  (`plug_follow_T`, `plug_follow_base`, `plug_follow_typing`).  So a witness for `fs.plug o`
  is a witness for `o`, and conversely.  The frames of `o` are below `fs`.
* A path or a function value under the empty stack: the terminal cases (`readyNilPath`,
  `readyNilFn`).

Whether the located conditions hold is not decided here.
-/

namespace ReturnedDecomp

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

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-! ## The split of the typing of a returned record -/

/-- `split` at heterogeneously equal typings of one term, at equal types. -/
theorem split_heq_ty {t : Tm s} {U U' : Ty s} (e : U' = U) {d' : GTy G Δ t U'}
    {d : GTy G Δ t U} (h : HEq d' d) : HEq (split d') (split d) := by
  subst e
  cases eq_of_heq h
  exact HEq.rfl

/-- **A record at a target with the same signature and the identity renaming**: when its
context, claims and typing agree with a typing `D`, the split of its typing is `split D`. -/
theorem split_agree_id {U : Ty s} {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (o : StepOut U c' ρ) {γ₀ : Store s} {t₀ : Tm s} (hc : c' = ⟨s, γ₀, t₀⟩)
    (hρ : HEq ρ (Rename.id : Rename s s)) {G₀ : Ctx s} {Δ₀ : SCl s} (D : GTy G₀ Δ₀ t₀ U)
    (hG : HEq o.G' G₀) (hΔ : HEq o.Δ' Δ₀) (hD : HEq o.typing D) :
    HEq (split o.typing) (split D) := by
  subst hc
  cases eq_of_heq hρ
  obtain ⟨G', Δ', st, ty, hfn, htm⟩ := o
  cases eq_of_heq hG
  cases eq_of_heq hΔ
  exact split_heq_ty (Ty.rename_id U) hD

/-- **A record at the target of an allocation, with the weakening renaming.** -/
theorem split_agree_succ {U : Ty s} {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (o : StepOut U c' ρ) {γ₀ : Store (s,x)} {t₀ : Tm (s,x)} (hc : c' = ⟨(s,x), γ₀, t₀⟩)
    (hρ : HEq ρ (Rename.succ : Rename s (s,x))) {G₀ : Ctx (s,x)} {Δ₀ : SCl (s,x)}
    (D : GTy G₀ Δ₀ t₀ U.weaken) (hG : HEq o.G' G₀) (hΔ : HEq o.Δ' Δ₀)
    (hD : HEq o.typing D) : HEq (split o.typing) (split D) := by
  subst hc
  cases eq_of_heq hρ
  obtain ⟨G', Δ', st, ty, hfn, htm⟩ := o
  cases eq_of_heq hG
  cases eq_of_heq hΔ
  cases eq_of_heq hD
  exact HEq.rfl

/-! ### The witnesses for a returned record -/

/-- **The witnesses for a returned record**: at its store typing, its typing and its
certificate. -/
abbrev Next {U : Ty s} {c' : PDot.Source.Conf} {ρ : Rename s c'.s} (o : StepOut U c' ρ) :
    Type :=
  Ready o.store o.typing o.tm

/-- Witnesses at heterogeneously equal typings of one term, at equal types: both ways. -/
def readyTy {hγ : GStoreTy γ G Δ} {t : Tm s} {U U' : Ty s} (e : U' = U)
    {d' : GTy G Δ t U'} {d : GTy G Δ t U} (h : HEq d' d) (hd' : tmOK d') (hd : tmOK d) :
    (Ready hγ d hd → Ready hγ d' hd') × (Ready hγ d' hd' → Ready hγ d hd) := by
  subst e
  cases eq_of_heq h
  exact ⟨id, id⟩

/-- **A record at a target with the same signature and the identity renaming**: when its
context, claims, store typing and typing agree with given ones, its witnesses are the
witnesses at those, both ways. -/
def readyAgreeId {U : Ty s} {c' : PDot.Source.Conf} {ρ : Rename s c'.s} (o : StepOut U c' ρ)
    {γ₀ : Store s} {t₀ : Tm s} (hc : c' = ⟨s, γ₀, t₀⟩) (hρ : HEq ρ (Rename.id : Rename s s))
    {G₀ : Ctx s} {Δ₀ : SCl s} (hγ₀ : GStoreTy γ₀ G₀ Δ₀) (D : GTy G₀ Δ₀ t₀ U) (hD : tmOK D)
    (hG : HEq o.G' G₀) (hΔ : HEq o.Δ' Δ₀) (hS : HEq o.store hγ₀) (hTy : HEq o.typing D) :
    (Ready hγ₀ D hD → Next o) × (Next o → Ready hγ₀ D hD) := by
  subst hc
  cases eq_of_heq hρ
  obtain ⟨G', Δ', st, ty, hfn, htm⟩ := o
  cases eq_of_heq hG
  cases eq_of_heq hΔ
  cases eq_of_heq hS
  exact readyTy (Ty.rename_id U) hTy htm hD

/-- **A record at the target of an allocation.** -/
def readyAgreeSucc {U : Ty s} {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (o : StepOut U c' ρ) {γ₀ : Store (s,x)} {t₀ : Tm (s,x)} (hc : c' = ⟨(s,x), γ₀, t₀⟩)
    (hρ : HEq ρ (Rename.succ : Rename s (s,x))) {G₀ : Ctx (s,x)} {Δ₀ : SCl (s,x)}
    (hγ₀ : GStoreTy γ₀ G₀ Δ₀) (D : GTy G₀ Δ₀ t₀ U.weaken) (hD : tmOK D) (hG : HEq o.G' G₀)
    (hΔ : HEq o.Δ' Δ₀) (hS : HEq o.store hγ₀) (hTy : HEq o.typing D) :
    (Ready hγ₀ D hD → Next o) × (Next o → Ready hγ₀ D hD) := by
  subst hc
  cases eq_of_heq hρ
  obtain ⟨G', Δ', st, ty, hfn, htm⟩ := o
  cases eq_of_heq hG
  cases eq_of_heq hΔ
  cases eq_of_heq hS
  cases eq_of_heq hTy
  exact ⟨id, id⟩

variable {t : Tm s} {U : Ty s} {hγ : GStoreTy γ G Δ} {d : GTy G Δ t U} {hd : tmOK d}
  {c' : PDot.Source.Conf} {ρ : Rename s c'.s}

/-! ### The context and the claims at a case that does not allocate -/

theorem stepOut_decl_G (hf : fnOK hγ) {x : BVar s .var} {p : Path s}
    (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x
      = .all (appParts ((split d).baseAt hb)).dom (appParts ((split d).baseAt hb)).res)
    (hw : IsPath (fnBody hγ x hx).body → (appParts ((split d).baseAt hb)).wraps.dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (stepOut hf (.decl hb hx hw : Ready hγ d hd) hr).G' G :=
  cast_G _ _ _

theorem stepOut_decl_Δ (hf : fnOK hγ) {x : BVar s .var} {p : Path s}
    (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x
      = .all (appParts ((split d).baseAt hb)).dom (appParts ((split d).baseAt hb)).res)
    (hw : IsPath (fnBody hγ x hx).body → (appParts ((split d).baseAt hb)).wraps.dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (stepOut hf (.decl hb hx hw : Ready hγ d hd) hr).Δ' Δ :=
  cast_Δ _ _ _

theorem stepOut_cmp_G (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} {p : Path s} (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x = .all S₁ T₁) (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁))
    (c₁ : GSub G Δ S₂ S₁) (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (d₂ : GTy G Δ (.path p) S₂)
    (wIn : Wraps G Δ (T₂.substPath p) (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁) (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    (hw : IsPath (fnBody hγ x hx).body → wIn.dcl) (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (stepOut hf (.cmp hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw : Ready hγ d hd) hr).G' G :=
  cast_G _ _ _

theorem stepOut_cmp_Δ (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} {p : Path s} (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x = .all S₁ T₁) (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁))
    (c₁ : GSub G Δ S₂ S₁) (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (d₂ : GTy G Δ (.path p) S₂)
    (wIn : Wraps G Δ (T₂.substPath p) (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁) (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    (hw : IsPath (fnBody hγ x hx).body → wIn.dcl) (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (stepOut hf (.cmp hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw : Ready hγ d hd) hr).Δ' Δ :=
  cast_Δ _ _ _

theorem stepOut_letPath_G (hf : fnOK hγ) {p : Path s} {u₀ : Tm (s,x)}
    (hb : (split d).base = .lett (.path p) u₀)
    (hI : imgOK (splitLet d hd hb).T (splitLet d hd hb).init)
    (hw : IsPath u₀ → (splitLet d hd hb).wraps.dcl) (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (stepOut hf (.letPath hb hI hw : Ready hγ d hd) hr).G' G :=
  cast_G _ _ _

theorem stepOut_letPath_Δ (hf : fnOK hγ) {p : Path s} {u₀ : Tm (s,x)}
    (hb : (split d).base = .lett (.path p) u₀)
    (hI : imgOK (splitLet d hd hb).T (splitLet d hd hb).init)
    (hw : IsPath u₀ → (splitLet d hd hb).wraps.dcl) (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (stepOut hf (.letPath hb hI hw : Ready hγ d hd) hr).Δ' Δ :=
  cast_Δ _ _ _

/-! ### The split of the returned typing, case by case -/

/-- **The declared-type case**: the split of the returned typing is the decomposition of the
computed output plugged into the computed frames of the input. -/
theorem stepOut_decl_split (hf : fnOK hγ) {x : BVar s .var} {p : Path s}
    (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x
      = .all (appParts ((split d).baseAt hb)).dom (appParts ((split d).baseAt hb)).res)
    (hw : IsPath (fnBody hγ x hx).body → (appParts ((split d).baseAt hb)).wraps.dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (split (stepOut hf (.decl hb hx hw : Ready hγ d hd) hr).typing)
      (plugSplit (declPartsOut hγ ((split d).baseAt hb) hx) (split d).frames) :=
  (split_agree_id _ (red_split_parts hγ hf d hd hb hx hw hr).1
      (red_split_parts hγ hf d hd hb hx hw hr).2.1
      ((split d).frames.plug (declPartsOut hγ ((split d).baseAt hb) hx))
      (stepOut_decl_G hf hb hx hw hr) (stepOut_decl_Δ hf hb hx hw hr)
      (stepOut_decl_typing hf hb hx hw hr)).trans
    (heq_of_eq (split_plug_eq _ _))

/-- **The comparison case.** -/
theorem stepOut_cmp_split (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} {p : Path s} (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x = .all S₁ T₁) (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁))
    (c₁ : GSub G Δ S₂ S₁) (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (d₂ : GTy G Δ (.path p) S₂)
    (wIn : Wraps G Δ (T₂.substPath p) (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁) (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    (hw : IsPath (fnBody hγ x hx).body → wIn.dcl) (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq
      (split
        (stepOut hf (.cmp hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw : Ready hγ d hd) hr).typing)
      (plugSplit (cmpWrapOut hγ hx c₁ c₂ d₂ wIn) (split d).frames) :=
  (split_agree_id _ (red_split_cmp hγ hf d hd hx df₀ c₁ c₂ d₂ hb wIn he hn h₁ h₂ hw hr).1
      (red_split_cmp hγ hf d hd hx df₀ c₁ c₂ d₂ hb wIn he hn h₁ h₂ hw hr).2.1
      ((split d).frames.plug (cmpWrapOut hγ hx c₁ c₂ d₂ wIn))
      (stepOut_cmp_G hf hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw hr)
      (stepOut_cmp_Δ hf hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw hr)
      (stepOut_cmp_typing hf hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw hr)).trans
    (heq_of_eq (split_plug_eq _ _))

/-- **The path-binding case.** -/
theorem stepOut_letPath_split (hf : fnOK hγ) {p : Path s} {u₀ : Tm (s,x)}
    (hb : (split d).base = .lett (.path p) u₀)
    (hI : imgOK (splitLet d hd hb).T (splitLet d hd hb).init)
    (hw : IsPath u₀ → (splitLet d hd hb).wraps.dcl) (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (split (stepOut hf (.letPath hb hI hw : Ready hγ d hd) hr).typing)
      (plugSplit (pathOut (splitLet d hd hb)) (split d).frames) :=
  (split_agree_id _ (red_xpath d hd hb hI hw hr).1 (red_xpath d hd hb hI hw hr).2.1
      ((split d).frames.plug (pathOut (splitLet d hd hb)))
      (stepOut_letPath_G hf hb hI hw hr) (stepOut_letPath_Δ hf hb hI hw hr)
      (stepOut_letPath_typing hf hb hI hw hr)).trans
    (heq_of_eq (split_plug_eq _ _))

/-- **The allocation case**: the decomposition of the continuation of the accepted record,
plugged into the computed frames weakened once. -/
theorem stepOut_letFn_split (hf : fnOK hγ) {S : Ty s} {b : Tm (s,x)} {u₀ : Tm (s,x)}
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
    (hw : IsPath u₀
      → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (splitLet d hd hb).wraps).dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    HEq (split (stepOut hf (.letFn hb hn hc hw : Ready hγ d hd) hr).typing)
      (plugSplit (letVal hγ ((split d).baseAt hb)).cont
        (weakFrames (letVal hγ ((split d).baseAt hb)).W (letVal hγ ((split d).baseAt hb)).N
          (split d).frames)) :=
  (split_agree_succ _ (red_xinit hf d hd hb hn hc hw hr).1
      (red_xinit hf d hd hb hn hc hw hr).2.1
      (allocPlug (letVal hγ ((split d).baseAt hb)) (split d).frames)
      (stepOut_letFn_G hf hb hn hc hw hr) (stepOut_letFn_Δ hf hb hn hc hw hr)
      (stepOut_letFn_typing hf hb hn hc hw hr)).trans
    (heq_of_eq
      (split_plug_eq (letVal hγ ((split d).baseAt hb)).cont
        (weakFrames (letVal hγ ((split d).baseAt hb)).W (letVal hγ ((split d).baseAt hb)).N
          (split d).frames)))

/-! ### The witnesses for the returned record, case by case -/

/-- **The declared-type case**: a witness for the returned record is a witness for the
computed output in the computed frames, and conversely. -/
def nextDecl (hf : fnOK hγ) {x : BVar s .var} {p : Path s}
    (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x
      = .all (appParts ((split d).baseAt hb)).dom (appParts ((split d).baseAt hb)).res)
    (hw : IsPath (fnBody hγ x hx).body → (appParts ((split d).baseAt hb)).wraps.dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    (Ready hγ ((split d).frames.plug (declPartsOut hγ ((split d).baseAt hb) hx))
          (red_split_parts hγ hf d hd hb hx hw hr).2.2
        → Next (stepOut hf (.decl hb hx hw : Ready hγ d hd) hr))
      × (Next (stepOut hf (.decl hb hx hw : Ready hγ d hd) hr)
        → Ready hγ ((split d).frames.plug (declPartsOut hγ ((split d).baseAt hb) hx))
          (red_split_parts hγ hf d hd hb hx hw hr).2.2) :=
  readyAgreeId _ (red_split_parts hγ hf d hd hb hx hw hr).1
    (red_split_parts hγ hf d hd hb hx hw hr).2.1 hγ _ _ (stepOut_decl_G hf hb hx hw hr)
    (stepOut_decl_Δ hf hb hx hw hr) (stepOut_decl_store hf hb hx hw hr)
    (stepOut_decl_typing hf hb hx hw hr)

/-- **The comparison case.** -/
def nextCmp (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} {p : Path s} (hb : (split d).base = .app (.var x) p)
    (hx : G.lookup x = .all S₁ T₁) (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁))
    (c₁ : GSub G Δ S₂ S₁) (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) (d₂ : GTy G Δ (.path p) S₂)
    (wIn : Wraps G Δ (T₂.substPath p) (split d).T)
    (he : (split d).baseAt hb = wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁) (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    (hw : IsPath (fnBody hγ x hx).body → wIn.dcl) (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    (Ready hγ ((split d).frames.plug (cmpWrapOut hγ hx c₁ c₂ d₂ wIn))
          (red_split_cmp hγ hf d hd hx df₀ c₁ c₂ d₂ hb wIn he hn h₁ h₂ hw hr).2.2
        → Next
          (stepOut hf (.cmp hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw : Ready hγ d hd) hr))
      × (Next (stepOut hf (.cmp hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw : Ready hγ d hd) hr)
        → Ready hγ ((split d).frames.plug (cmpWrapOut hγ hx c₁ c₂ d₂ wIn))
          (red_split_cmp hγ hf d hd hx df₀ c₁ c₂ d₂ hb wIn he hn h₁ h₂ hw hr).2.2) :=
  readyAgreeId _ (red_split_cmp hγ hf d hd hx df₀ c₁ c₂ d₂ hb wIn he hn h₁ h₂ hw hr).1
    (red_split_cmp hγ hf d hd hx df₀ c₁ c₂ d₂ hb wIn he hn h₁ h₂ hw hr).2.1 hγ _ _
    (stepOut_cmp_G hf hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw hr)
    (stepOut_cmp_Δ hf hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw hr)
    (stepOut_cmp_store hf hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw hr)
    (stepOut_cmp_typing hf hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw hr)

/-- **The path-binding case.** -/
def nextLetPath (hf : fnOK hγ) {p : Path s} {u₀ : Tm (s,x)}
    (hb : (split d).base = .lett (.path p) u₀)
    (hI : imgOK (splitLet d hd hb).T (splitLet d hd hb).init)
    (hw : IsPath u₀ → (splitLet d hd hb).wraps.dcl) (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    (Ready hγ ((split d).frames.plug (pathOut (splitLet d hd hb)))
          (red_xpath d hd hb hI hw hr).2.2
        → Next (stepOut hf (.letPath hb hI hw : Ready hγ d hd) hr))
      × (Next (stepOut hf (.letPath hb hI hw : Ready hγ d hd) hr)
        → Ready hγ ((split d).frames.plug (pathOut (splitLet d hd hb)))
          (red_xpath d hd hb hI hw hr).2.2) :=
  readyAgreeId _ (red_xpath d hd hb hI hw hr).1 (red_xpath d hd hb hI hw hr).2.1 hγ _ _
    (stepOut_letPath_G hf hb hI hw hr) (stepOut_letPath_Δ hf hb hI hw hr)
    (stepOut_letPath_store hf hb hI hw hr) (stepOut_letPath_typing hf hb hI hw hr)

/-- **The allocation case**: in the store of the accepted record, at its continuation in the
frames weakened once. -/
def nextLetFn (hf : fnOK hγ) {S : Ty s} {b : Tm (s,x)} {u₀ : Tm (s,x)}
    (hb : (split d).base = .lett (.val (.lam S b)) u₀)
    (hn : need (splitLet d hd hb).T = .plain)
    (hc : (lamParts (splitLet d hd hb).init).wraps.dcl)
    (hw : IsPath u₀
      → (weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
          (splitLet d hd hb).wraps).dcl)
    (hr : PDot.Source.Red ⟨s, γ, t⟩ c' ρ) :
    (Ready (letVal hγ ((split d).baseAt hb)).store
          (allocPlug (letVal hγ ((split d).baseAt hb)) (split d).frames)
          (red_xinit hf d hd hb hn hc hw hr).2.2.2
        → Next (stepOut hf (.letFn hb hn hc hw : Ready hγ d hd) hr))
      × (Next (stepOut hf (.letFn hb hn hc hw : Ready hγ d hd) hr)
        → Ready (letVal hγ ((split d).baseAt hb)).store
          (allocPlug (letVal hγ ((split d).baseAt hb)) (split d).frames)
          (red_xinit hf d hd hb hn hc hw hr).2.2.2) :=
  readyAgreeSucc _ (red_xinit hf d hd hb hn hc hw hr).1 (red_xinit hf d hd hb hn hc hw hr).2.1
    (letVal hγ ((split d).baseAt hb)).store _ _ (stepOut_letFn_G hf hb hn hc hw hr)
    (stepOut_letFn_Δ hf hb hn hc hw hr) (stepOut_letFn_store hf hb hn hc hw hr)
    (stepOut_letFn_typing hf hb hn hc hw hr)

end

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-! ## The output of an allocation under a stack -/

/-- The split at a stack equal to another one, with the term equation moved. -/
theorem split_plug_at {T U : Ty s} {fs fs' : Frames G Δ T U} (e : fs = fs') {t' : Tm s}
    (o : GTy G Δ t' T) {R : Split G Δ (fs'.tm t') U} (h : split (fs'.plug o) = R) :
    split (fs.plug o)
      = ⟨R.T, R.base, R.typing, R.frames,
          R.tm_eq.trans (congrArg (fun z => Frames.tm z t') e.symm)⟩ := by
  subst e
  exact h

variable {v : Val s} {u₀ : Tm (s,x)} {T U : Ty s}

/-- **A followed continuation**: the base of its own split; its frames, then the stack weakened
once. -/
theorem alloc_split_follow (hf : Follow u₀) (r : LetVal γ G Δ v u₀ T) (fs : Frames G Δ T U) :
    split (allocPlug r fs) = (split r.cont).under (weakFrames r.W r.N fs) :=
  split_plug_follow hf r.cont (weakFrames r.W r.N fs)

/-- A continuation that is not followed, under the empty stack: the stop at it. -/
theorem alloc_split_nil (hn : ¬ Follow u₀) (r : LetVal γ G Δ v u₀ T) :
    split (allocPlug r (Frames.nil : Frames G Δ T T)) = .stop r.cont :=
  split_stopped r.cont (stopped_of_not_follow hn)

/-- **A continuation that is not followed, under a first frame**: the base is the `let` of the
*weakened* first frame around the continuation of the record; the frames are the weakened
rest. -/
theorem alloc_split_cons (hn : ¬ Follow u₀) (r : LetVal γ G Δ v u₀ T) {W T₁ : Ty s}
    {u : Tm (s,x)} (du : GTy (G.cons T) Δ.lift u W.weaken) (w : Wraps G Δ W T₁)
    (rest : Frames G Δ T₁ U) :
    split (allocPlug r (Frames.cons du w rest))
      = ⟨T₁.weaken, .lett u₀ (u.rename (Rename.succ (k := .var)).lift),
          (weakWraps r.W r.N w).app (.ty_let r.cont (weakCont r.W r.N du)),
          weakFrames r.W r.N rest,
          (cons_tm (weakCont r.W r.N du) (weakWraps r.W r.N w) (weakFrames r.W r.N rest)
              u₀).symm.trans
            (congrArg (fun z => Frames.tm z u₀) (weakFrames_cons r.W r.N du w rest).symm)⟩ :=
  split_plug_at (weakFrames_cons r.W r.N du w rest) r.cont
    (split_plug_cons hn r.cont (weakCont r.W r.N du) (weakWraps r.W r.N w)
      (weakFrames r.W r.N rest))

end

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-! ## The parts of a base that is the `let` of a first frame -/

/-- **The parts of a certified `let` at a base typing**, for a base term named by an
equation. -/
def partsAt {b : Tm s} {T : Ty s} (db : GTy G Δ b T) (hc : tmOK db) {t₀ : Tm s}
    {u₀ : Tm (s,x)} (hb : b = .lett t₀ u₀) : LetParts G Δ t₀ u₀ T :=
  letParts (gtm_cast hb rfl db) ((tmOK_gtm_cast hb rfl db).mpr hc)

/-- The accepted `splitLet` is the parts at the computed base typing. -/
theorem splitLet_partsAt {t : Tm s} {U : Ty s} (d : GTy G Δ t U) (hd : tmOK d) {t₀ : Tm s}
    {u₀ : Tm (s,x)} (hb : (split d).base = .lett t₀ u₀) :
    splitLet d hd hb = partsAt (split d).typing ((split_tm_iff d).mp hd).1 hb := rfl

variable {t : Tm s} {U T W T₁ : Ty s} {t' : Tm s} {u : Tm (s,x)} {o : GTy G Δ t' T}
  {du : GTy (G.cons T) Δ.lift u W.weaken} {w : Wraps G Δ W T₁} {rest : Frames G Δ T₁ U}
  {h : rest.tm (.lett t' u) = t}

/-- At a decomposition equal to a displayed one. -/
theorem letParts_at (r : Split G Δ t U)
    (e : r = ⟨T₁, .lett t' u, w.app (.ty_let o du), rest, h⟩) (hb : r.base = .lett t' u)
    (hc : tmOK (r.baseAt hb)) {motive : (T' : Ty s) → LetParts G Δ t' u T' → Prop}
    (hm : motive T₁ ⟨T, W, o, du, w⟩) : motive r.T (letParts (r.baseAt hb) hc) := by
  subst e
  exact (congrArg (motive T₁) (letParts_wraps o du w hc)).mpr hm

/-- **The parts that the accepted extraction computes at such a base are the result typing,
the first continuation premise and the first wrappers**: every statement about those data
holds of the extracted parts. -/
theorem parts_at_let (d : GTy G Δ t U) (hd : tmOK d)
    (e : split d = ⟨T₁, .lett t' u, w.app (.ty_let o du), rest, h⟩)
    (hb : (split d).base = .lett t' u) {motive : (T' : Ty s) → LetParts G Δ t' u T' → Prop}
    (hm : motive T₁ ⟨T, W, o, du, w⟩) : motive (split d).T (splitLet d hd hb) :=
  letParts_at (split d) e hb _ hm

/-- The base term, from the equation of the decomposition. -/
theorem let_base (d : GTy G Δ t U)
    (e : split d = ⟨T₁, .lett t' u, w.app (.ty_let o du), rest, h⟩) :
    (split d).base = .lett t' u :=
  congrArg Split.base e

/-- **The extracted parts are those data.** -/
theorem let_parts (d : GTy G Δ t U) (hd : tmOK d)
    (e : split d = ⟨T₁, .lett t' u, w.app (.ty_let o du), rest, h⟩)
    (hb : (split d).base = .lett t' u) :
    HEq (splitLet d hd hb) (⟨T, W, o, du, w⟩ : LetParts G Δ t' u T₁) :=
  parts_at_let d hd e hb
    (motive := fun _ P => HEq P (⟨T, W, o, du, w⟩ : LetParts G Δ t' u T₁)) HEq.rfl

/-- The type of the extracted initializer is the hole type of the result. -/
theorem let_parts_T (d : GTy G Δ t U) (hd : tmOK d)
    (e : split d = ⟨T₁, .lett t' u, w.app (.ty_let o du), rest, h⟩)
    (hb : (split d).base = .lett t' u) : (splitLet d hd hb).T = T :=
  parts_at_let d hd e hb (motive := fun _ P => P.T = T) rfl

/-- **The extracted initializer typing is the result typing.** -/
theorem let_parts_init (d : GTy G Δ t U) (hd : tmOK d)
    (e : split d = ⟨T₁, .lett t' u, w.app (.ty_let o du), rest, h⟩)
    (hb : (split d).base = .lett t' u) : HEq (splitLet d hd hb).init o :=
  parts_at_let d hd e hb (motive := fun _ P => HEq P.init o) HEq.rfl

/-- **The extracted continuation typing is the continuation premise of the first frame.** -/
theorem let_parts_cont (d : GTy G Δ t U) (hd : tmOK d)
    (e : split d = ⟨T₁, .lett t' u, w.app (.ty_let o du), rest, h⟩)
    (hb : (split d).base = .lett t' u) : HEq (splitLet d hd hb).cont du :=
  parts_at_let d hd e hb (motive := fun _ P => HEq P.cont du) HEq.rfl

/-- **The extracted wrappers are those of the first frame.** -/
theorem let_parts_wraps (d : GTy G Δ t U) (hd : tmOK d)
    (e : split d = ⟨T₁, .lett t' u, w.app (.ty_let o du), rest, h⟩)
    (hb : (split d).base = .lett t' u) : HEq (splitLet d hd hb).wraps w :=
  parts_at_let d hd e hb (motive := fun _ P => HEq P.wraps w) HEq.rfl

/-- **The component certificates**, from the certificate of the derivation: the result typing,
the first continuation premise, the remaining frames. -/
theorem let_base_certs (d : GTy G Δ t U) (hd : tmOK d)
    (e : split d = ⟨T₁, .lett t' u, w.app (.ty_let o du), rest, h⟩) :
    tmOK o ∧ tmOK du ∧ rest.ok := by
  have h₁ := (split_tm_iff d).mp hd
  rw [e] at h₁
  exact ⟨((let_init_input o du w).mp h₁.1).1, ((let_init_input o du w).mp h₁.1).2, h₁.2⟩

end

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s} {hγ : GStoreTy γ G Δ} {t : Tm s}
  {U T W T₁ : Ty s} {u : Tm (s,x)} {du : GTy (G.cons T) Δ.lift u W.weaken}
  {w : Wraps G Δ W T₁} {rest : Frames G Δ T₁ U}

/-! ## A returned path typing under a first frame -/

/-- **The two conditions of the path-binding case at such a base** are the image condition of
the result typing at the bound type, and the spine class of the first wrappers. -/
theorem let_path_cond {p : Path s} {o : GTy G Δ (.path p) T}
    {h : rest.tm (.lett (.path p) u) = t} (d : GTy G Δ t U) (hd : tmOK d)
    (e : split d = ⟨T₁, .lett (.path p) u, w.app (.ty_let o du), rest, h⟩)
    (hb : (split d).base = .lett (.path p) u) :
    (imgOK (splitLet d hd hb).T (splitLet d hd hb).init ↔ imgOK T o)
      ∧ ((splitLet d hd hb).wraps.dcl ↔ w.dcl) :=
  parts_at_let d hd e hb
    (motive := fun _ P => (imgOK P.T P.init ↔ imgOK T o) ∧ (P.wraps.dcl ↔ w.dcl))
    ⟨Iff.rfl, Iff.rfl⟩

/-- **The witness, from the two located conditions.** -/
def readyLetPath {p : Path s} {o : GTy G Δ (.path p) T}
    {h : rest.tm (.lett (.path p) u) = t} (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U)
    (hd : tmOK d) (e : split d = ⟨T₁, .lett (.path p) u, w.app (.ty_let o du), rest, h⟩)
    (hI : imgOK T o) (hw : IsPath u → w.dcl) : Ready hγ d hd :=
  .letPath (let_base d e) ((let_path_cond d hd e (let_base d e)).1.mpr hI)
    (fun hp => (let_path_cond d hd e (let_base d e)).2.mpr (hw hp))

/-- **Every witness has the two located conditions.**  The other five cases are excluded by
the base term. -/
theorem ready_let_path {p : Path s} {o : GTy G Δ (.path p) T}
    {h : rest.tm (.lett (.path p) u) = t} (d : GTy G Δ t U) (hd : tmOK d)
    (e : split d = ⟨T₁, .lett (.path p) u, w.app (.ty_let o du), rest, h⟩) :
    Ready hγ d hd → imgOK T o ∧ (IsPath u → w.dcl)
  | .path hb => nomatch (let_base d e).symm.trans hb
  | .fn hb => nomatch (let_base d e).symm.trans hb
  | .decl hb _ _ => nomatch (let_base d e).symm.trans hb
  | .cmp hb _ _ _ _ _ _ _ _ _ _ _ => nomatch (let_base d e).symm.trans hb
  | .letFn hb _ _ _ => nomatch (let_base d e).symm.trans hb
  | .letPath hb hI hw => by
      cases (let_base d e).symm.trans hb
      exact ⟨(let_path_cond d hd e hb).1.mp hI,
        fun hp => (let_path_cond d hd e hb).2.mp (hw hp)⟩

/-! ## A returned typing of a function value under a first frame -/

/-- **The three conditions of the allocation case at such a base**: the row of the bound type,
the wrappers that `lamParts` extracts from the actual result typing, and the first wrappers
weakened at the function declaration. -/
theorem let_fn_cond {S : Ty s} {b : Tm (s,x)} {o : GTy G Δ (.val (.lam S b)) T}
    {h : rest.tm (.lett (.val (.lam S b)) u) = t} (d : GTy G Δ t U) (hd : tmOK d)
    (e : split d = ⟨T₁, .lett (.val (.lam S b)) u, w.app (.ty_let o du), rest, h⟩)
    (hb : (split d).base = .lett (.val (.lam S b)) u) :
    (need (splitLet d hd hb).T = .plain ↔ need T = .plain)
      ∧ ((lamParts (splitLet d hd hb).init).wraps.dcl ↔ (lamParts o).wraps.dcl)
      ∧ ((weakWraps (.all S (lamParts (splitLet d hd hb).init).cod) (fun _ _ => none)
            (splitLet d hd hb).wraps).dcl
          ↔ (weakWraps (.all S (lamParts o).cod) (fun _ _ => none) w).dcl) :=
  parts_at_let d hd e hb
    (motive := fun _ P =>
      (need P.T = .plain ↔ need T = .plain)
        ∧ ((lamParts P.init).wraps.dcl ↔ (lamParts o).wraps.dcl)
        ∧ ((weakWraps (.all S (lamParts P.init).cod) (fun _ _ => none) P.wraps).dcl
            ↔ (weakWraps (.all S (lamParts o).cod) (fun _ _ => none) w).dcl))
    ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- **The witness, from the three located conditions.** -/
def readyLetFn {S : Ty s} {b : Tm (s,x)} {o : GTy G Δ (.val (.lam S b)) T}
    {h : rest.tm (.lett (.val (.lam S b)) u) = t} (hγ : GStoreTy γ G Δ) (d : GTy G Δ t U)
    (hd : tmOK d)
    (e : split d = ⟨T₁, .lett (.val (.lam S b)) u, w.app (.ty_let o du), rest, h⟩)
    (hn : need T = .plain) (hc : (lamParts o).wraps.dcl)
    (hw : IsPath u → (weakWraps (.all S (lamParts o).cod) (fun _ _ => none) w).dcl) :
    Ready hγ d hd :=
  .letFn (let_base d e) ((let_fn_cond d hd e (let_base d e)).1.mpr hn)
    ((let_fn_cond d hd e (let_base d e)).2.1.mpr hc)
    (fun hp => (let_fn_cond d hd e (let_base d e)).2.2.mpr (hw hp))

/-- **Every witness has the three located conditions.** -/
theorem ready_let_fn {S : Ty s} {b : Tm (s,x)} {o : GTy G Δ (.val (.lam S b)) T}
    {h : rest.tm (.lett (.val (.lam S b)) u) = t} (d : GTy G Δ t U) (hd : tmOK d)
    (e : split d = ⟨T₁, .lett (.val (.lam S b)) u, w.app (.ty_let o du), rest, h⟩) :
    Ready hγ d hd →
      need T = .plain ∧ (lamParts o).wraps.dcl
        ∧ (IsPath u → (weakWraps (.all S (lamParts o).cod) (fun _ _ => none) w).dcl)
  | .path hb => nomatch (let_base d e).symm.trans hb
  | .fn hb => nomatch (let_base d e).symm.trans hb
  | .decl hb _ _ => nomatch (let_base d e).symm.trans hb
  | .cmp hb _ _ _ _ _ _ _ _ _ _ _ => nomatch (let_base d e).symm.trans hb
  | .letPath hb _ _ => nomatch (let_base d e).symm.trans hb
  | .letFn hb hn hc hw => by
      cases (let_base d e).symm.trans hb
      exact ⟨(let_fn_cond d hd e hb).1.mp hn, (let_fn_cond d hd e hb).2.1.mp hc,
        fun hp => (let_fn_cond d hd e hb).2.2.mp (hw hp)⟩

/-! ## At a typing plugged into a stack with a first frame -/

/-- **A returned path typing under a first frame**: the witness from the image condition at
the bound type of that frame and the condition on its wrappers. -/
def readyConsPath {p : Path s} (hγ : GStoreTy γ G Δ) (o : GTy G Δ (.path p) T)
    (du : GTy (G.cons T) Δ.lift u W.weaken) (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ U)
    (hD : tmOK ((Frames.cons du w rest).plug o)) (hI : imgOK T o) (hw : IsPath u → w.dcl) :
    Ready hγ ((Frames.cons du w rest).plug o) hD :=
  readyLetPath hγ _ hD (split_cons_path o du w rest) hI hw

/-- Every witness for it has those two conditions. -/
theorem ready_cons_path {p : Path s} (o : GTy G Δ (.path p) T)
    (du : GTy (G.cons T) Δ.lift u W.weaken) (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ U)
    (hD : tmOK ((Frames.cons du w rest).plug o)) :
    Ready hγ ((Frames.cons du w rest).plug o) hD → imgOK T o ∧ (IsPath u → w.dcl) :=
  ready_let_path _ hD (split_cons_path o du w rest)

/-- **A returned typing of a function value under a first frame**: the witness from the three
located conditions. -/
def readyConsFn {S : Ty s} {b : Tm (s,x)} (hγ : GStoreTy γ G Δ)
    (o : GTy G Δ (.val (.lam S b)) T) (du : GTy (G.cons T) Δ.lift u W.weaken)
    (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ U)
    (hD : tmOK ((Frames.cons du w rest).plug o)) (hn : need T = .plain)
    (hc : (lamParts o).wraps.dcl)
    (hw : IsPath u → (weakWraps (.all S (lamParts o).cod) (fun _ _ => none) w).dcl) :
    Ready hγ ((Frames.cons du w rest).plug o) hD :=
  readyLetFn hγ _ hD (split_cons_val o du w rest) hn hc hw

/-- Every witness for it has those three conditions. -/
theorem ready_cons_fn {S : Ty s} {b : Tm (s,x)} (o : GTy G Δ (.val (.lam S b)) T)
    (du : GTy (G.cons T) Δ.lift u W.weaken) (w : Wraps G Δ W T₁) (rest : Frames G Δ T₁ U)
    (hD : tmOK ((Frames.cons du w rest).plug o)) :
    Ready hγ ((Frames.cons du w rest).plug o) hD →
      need T = .plain ∧ (lamParts o).wraps.dcl
        ∧ (IsPath u → (weakWraps (.all S (lamParts o).cod) (fun _ _ => none) w).dcl) :=
  ready_let_fn _ hD (split_cons_val o du w rest)

/-- A returned path typing under the empty stack: the terminal case. -/
def readyNilPath {p : Path s} (hγ : GStoreTy γ G Δ) (o : GTy G Δ (.path p) T)
    (ho : tmOK ((Frames.nil : Frames G Δ T T).plug o)) :
    Ready hγ ((Frames.nil : Frames G Δ T T).plug o) ho :=
  .path (congrArg Split.base (split_nil_path o))

/-- A returned typing of a function value under the empty stack: the terminal case. -/
def readyNilFn {S : Ty s} {b : Tm (s,x)} (hγ : GStoreTy γ G Δ)
    (o : GTy G Δ (.val (.lam S b)) T)
    (ho : tmOK ((Frames.nil : Frames G Δ T T).plug o)) :
    Ready hγ ((Frames.nil : Frames G Δ T T).plug o) ho :=
  .fn (congrArg Split.base (split_nil_val o))

/-! ## For an arbitrary stack, by its view -/

/-- **The conditions of a witness for a path typing plugged into a stack**, from the view of
the stack: none under the empty stack; under a first frame, the image condition at its bound
type and the condition on its wrappers. -/
def pathCond {p : Path s} {T : Ty s} (o : GTy G Δ (.path p) T) :
    {U : Ty s} → {fs : Frames G Δ T U} → View fs → Prop
  | _, _, .nil => True
  | _, _, .cons (u := u) _ w _ => imgOK T o ∧ (IsPath u → w.dcl)

/-- **The conditions of a witness for a typing of a function value plugged into a stack.** -/
def fnCond {S : Ty s} {b : Tm (s,x)} {T : Ty s} (o : GTy G Δ (.val (.lam S b)) T) :
    {U : Ty s} → {fs : Frames G Δ T U} → View fs → Prop
  | _, _, .nil => True
  | _, _, .cons (u := u) _ w _ =>
      need T = .plain ∧ (lamParts o).wraps.dcl
        ∧ (IsPath u → (weakWraps (.all S (lamParts o).cod) (fun _ _ => none) w).dcl)

/-- **Every witness for a path typing plugged into a stack has the conditions that the view
of the stack locates.** -/
theorem ready_path_view {p : Path s} {T : Ty s} (o : GTy G Δ (.path p) T) :
    {U : Ty s} → {fs : Frames G Δ T U} → (v : View fs) → (hD : tmOK (fs.plug o)) →
      Ready hγ (fs.plug o) hD → pathCond o v
  | _, _, .nil, _, _ => trivial
  | _, _, .cons du w rest, hD, r => ready_cons_path o du w rest hD r

/-- **The witness, from those conditions.** -/
def readyPathView {p : Path s} {T : Ty s} (hγ : GStoreTy γ G Δ) (o : GTy G Δ (.path p) T) :
    {U : Ty s} → {fs : Frames G Δ T U} → (v : View fs) → (hD : tmOK (fs.plug o)) →
      pathCond o v → Ready hγ (fs.plug o) hD
  | _, _, .nil, hD, _ => readyNilPath hγ o hD
  | _, _, .cons du w rest, hD, hc => readyConsPath hγ o du w rest hD hc.1 hc.2

/-- **Every witness for a typing of a function value plugged into a stack has the conditions
that the view of the stack locates.** -/
theorem ready_fn_view {S : Ty s} {b : Tm (s,x)} {T : Ty s} (o : GTy G Δ (.val (.lam S b)) T) :
    {U : Ty s} → {fs : Frames G Δ T U} → (v : View fs) → (hD : tmOK (fs.plug o)) →
      Ready hγ (fs.plug o) hD → fnCond o v
  | _, _, .nil, _, _ => trivial
  | _, _, .cons du w rest, hD, r => ready_cons_fn o du w rest hD r

/-- **The witness, from those conditions.** -/
def readyFnView {S : Ty s} {b : Tm (s,x)} {T : Ty s} (hγ : GStoreTy γ G Δ)
    (o : GTy G Δ (.val (.lam S b)) T) :
    {U : Ty s} → {fs : Frames G Δ T U} → (v : View fs) → (hD : tmOK (fs.plug o)) →
      fnCond o v → Ready hγ (fs.plug o) hD
  | _, _, .nil, hD, _ => readyNilFn hγ o hD
  | _, _, .cons du w rest, hD, hc => readyConsFn hγ o du w rest hD hc.1 hc.2.1 hc.2.2

end

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-! ## A followed result -/

/-- Data over a hole type, a base term and a base typing, moved along their equalities. -/
def tripleMove {F : (T : Ty s) → (b : Tm s) → GTy G Δ b T → Type} {T T' : Ty s}
    {b b' : Tm s} {db : GTy G Δ b T} {db' : GTy G Δ b' T'} (hT : T' = T) (hB : b' = b)
    (hTy : HEq db' db) (x : F T' b' db') : F T b db := by
  subst hT
  subst hB
  cases eq_of_heq hTy
  exact x

/-- **A witness depends only on the computed base**: from a witness for `d`, one for any
certified `d'` whose computed decomposition has the same hole type, base term and base
typing.  The frames are not read. -/
def _root_.ConditionalStep.Ready.move {hγ : GStoreTy γ G Δ} {t t' : Tm s} {U U' : Ty s}
    {d : GTy G Δ t U} {hd : tmOK d} {d' : GTy G Δ t' U'} {hd' : tmOK d'}
    (hT : (split d').T = (split d).T) (hB : (split d').base = (split d).base)
    (hTy : HEq (split d').typing (split d).typing) : Ready hγ d hd → Ready hγ d' hd'
  | .path hb => .path (hB.trans hb)
  | .fn hb => .fn (hB.trans hb)
  | .decl (x := x) (p := p) hb hx hw =>
      tripleMove
        (F := fun _ b db => (hb : b = .app (.var x) p) →
          (hx : G.lookup x
            = .all (appParts (gtm_cast hb rfl db)).dom (appParts (gtm_cast hb rfl db)).res) →
          (IsPath (fnBody hγ x hx).body → (appParts (gtm_cast hb rfl db)).wraps.dcl) →
          Ready hγ d' hd')
        hT hB hTy (fun hb hx hw => .decl hb hx hw) hb hx hw
  | .cmp (x := x) (T₂ := T₂) (p := p) hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw =>
      tripleMove
        (F := fun T b db => (hb : b = .app (.var x) p) →
          (wIn : Wraps G Δ (T₂.substPath p) T) →
          gtm_cast hb rfl db = wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂) →
          (IsPath (fnBody hγ x hx).body → wIn.dcl) → Ready hγ d' hd')
        hT hB hTy (fun hb wIn he hw => .cmp hb hx df₀ c₁ c₂ d₂ wIn he hn h₁ h₂ hw) hb wIn he hw
  | .letPath (p := p) (u₀ := u₀) hb hI hw =>
      tripleMove
        (F := fun _ b db => (hc : tmOK db) → (hb : b = .lett (.path p) u₀) →
          imgOK (partsAt db hc hb).T (partsAt db hc hb).init →
          (IsPath u₀ → (partsAt db hc hb).wraps.dcl) → Ready hγ d' hd')
        hT hB hTy (fun _ hb hI hw => .letPath hb hI hw) ((split_tm_iff d).mp hd).1 hb hI hw
  | .letFn (S := S) (b := b₀) (u₀ := u₀) hb hn hc hw =>
      tripleMove
        (F := fun _ b db => (hc : tmOK db) → (hb : b = .lett (.val (.lam S b₀)) u₀) →
          need (partsAt db hc hb).T = .plain →
          (lamParts (partsAt db hc hb).init).wraps.dcl →
          (IsPath u₀
            → (weakWraps (.all S (lamParts (partsAt db hc hb).init).cod) (fun _ _ => none)
                (partsAt db hc hb).wraps).dcl) →
          Ready hγ d' hd')
        hT hB hTy (fun _ hb hn hc hw => .letFn hb hn hc hw) ((split_tm_iff d).mp hd).1 hb hn
        hc hw

variable {hγ : GStoreTy γ G Δ} {t' : Tm s} {T U : Ty s}

/-- **A witness for a followed result is a witness for it under any stack.** -/
def readyUnder (hf : Follow t') (o : GTy G Δ t' T) (ho : tmOK o) (fs : Frames G Δ T U)
    (hD : tmOK (fs.plug o)) : Ready hγ o ho → Ready hγ (fs.plug o) hD :=
  Ready.move (plug_follow_T hf o fs) (plug_follow_base hf o fs) (plug_follow_typing hf o fs)

/-- **A witness for a followed result under a stack is a witness for the result.** -/
def readyOf (hf : Follow t') (o : GTy G Δ t' T) (ho : tmOK o) (fs : Frames G Δ T U)
    (hD : tmOK (fs.plug o)) : Ready hγ (fs.plug o) hD → Ready hγ o ho :=
  Ready.move (plug_follow_T hf o fs).symm (plug_follow_base hf o fs).symm
    (plug_follow_typing hf o fs).symm

end

end ReturnedDecomp

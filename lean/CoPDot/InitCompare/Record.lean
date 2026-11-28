import StoppedBase.Boundary

/-!
# The store extension at a function value typed under comparisons (GDOT-58, new)

```text
db   : b : B                    under y : S
wv   : Wraps (∀(S) B) T₁        around the introduction rule of the function value
du   : u : V↑                   under h : T₁
w    : Wraps V T                around the let
base = w.app (ty_let (wv.app (ty_all_intro db)) du)
```

The accepted `letVal` is defined at `base` for every `wv` and `w`.  This module states what it
returns.  The operation, the input derivation and its comparisons are not changed.

**The composed comparison** (`compose wv`): the faithful fold of a list of comparisons,

```text
compose nil        = subtyp_refl
compose (snoc w c) = subtyp_trans (compose w) c
```

* It starts at `subtyp_refl`; each comparison is appended by `subtyp_trans` with the composite
  so far on the left.  The initial reflexivity, the association and the order are kept, also
  for a comparison that is itself a reflexivity (`compose_one`).  It is not replaced by
  another comparison between the same types.
* `valInv_init`: **the accepted inversion `valInv` at the initializer is the extracted body
  with that composite.**
* `compose_dcl`: the composite is in the spine class exactly when every comparison of the
  list is.

**The record** (`initAlloc hγ db wv du w`):

```text
W     = ∀(S) B                                the precise function type
N     = no claims
store = GStoreTy.lam hγ db                    the body premise as the entry
cont  = (weakWraps W N w).app (gnarrow (compose wv) du)
```

* `letVal_init`: **the accepted `letVal` at `base` is that record**, as an equation of
  records.  `letVal_init_W`, `letVal_init_N` (equations), `letVal_init_store`,
  `letVal_init_cont` (heterogeneous: their types depend on the declaration and the claims).
* `letVal_recOf`: at the ordinary rule the record is a function of `valInv` of the initializer
  typing (`recOf`), by the definitions of `letVal` and `GStoreTy.allocLam`.
* `initAlloc_nil`: with no comparison around the introduction rule it is the accepted
  `wrapAlloc` of GDOT-51.

**The certificates.**

* `init_base_tm`: the certificate of `base` is exactly those of `db` and of `du`.
* **The store** (`init_fn`): `fnOK` of the new store from `fnOK` of the old one and the
  certificate of `base`, **for every `wv` and `w`**.  No condition on any comparison, no row,
  no restriction on `wv`.
* **The exact certificate of the continuation** (`init_cont_exact`):

  ```text
  tmOK cont  ↔  tmOK (gnarrow (compose wv) du)  ∧  (IsPath u → (weakWraps W N w).dcl)
  ```

* **A sufficient condition for the narrowed premise** (`narrow_suff`): `tmOK du`, the bound
  type `T₁` in the row `plain`, and every comparison of `wv` in the spine class; by the
  accepted `tmOK_gnarrow` at the actual composite.  **Sufficient, not shown necessary**: a
  continuation need not use the new variable.
* Under those premises the weakened condition on `w` is exact (`init_cont_suff_iff`);
  `init_cont_suff_tm`; with the original comparisons of `w`, one way
  (`init_cont_suff_tm_orig`); store and continuation together (`init_suff_certified`).
* `init_nil_iff`: with no comparison around the introduction rule the two sufficient premises
  hold by themselves: the precise function type is in the row `plain` and the composite is
  `subtyp_refl`.  This is the statement of GDOT-51.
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
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-! ## The composed comparison -/

/-- **The comparison composed from a list of comparisons**, as the accepted inversion of a
value typing composes it: from `subtyp_refl`, each comparison appended by `subtyp_trans` with
the composite so far on the left. -/
def compose {T : Ty s} : {U : Ty s} → Wraps G Δ T U → GSub G Δ T U
  | _, .nil => .subtyp_refl
  | _, .snoc w c => .subtyp_trans (compose w) c

theorem compose_nil {T : Ty s} : compose (.nil : Wraps G Δ T T) = .subtyp_refl := rfl

theorem compose_snoc {T U V : Ty s} (w : Wraps G Δ T U) (c : GSub G Δ U V) :
    compose (.snoc w c) = .subtyp_trans (compose w) c := rfl

/-- One comparison: the initial reflexivity stays on the left. -/
theorem compose_one {T U : Ty s} (c : GSub G Δ T U) :
    compose (.snoc .nil c) = .subtyp_trans .subtyp_refl c := rfl

/-- **The composite is in the spine class exactly when every comparison of the list is.** -/
theorem compose_dcl {T : Ty s} : {U : Ty s} → (w : Wraps G Δ T U) → (dclSub (compose w) ↔ w.dcl)
  | _, .nil => Iff.rfl
  | _, .snoc w _ =>
      ⟨fun h => ⟨(compose_dcl w).mp h.1, h.2⟩, fun h => ⟨(compose_dcl w).mpr h.1, h.2⟩⟩

variable {S : Ty s} {b : Tm (s,x)} {B : Ty (s,x)}

/-- **The accepted inversion at the initializer**: the extracted body and the composed
comparison. -/
theorem valInv_init (db : GTy (G.cons S) Δ.lift b B) :
    {T₁ : Ty s} → (wv : Wraps G Δ (.all S B) T₁) →
      valInv (wv.app (.ty_all_intro db))
        = (⟨B, db, compose wv⟩ :
            Σ U₀ : Ty (s,x), GTy (G.cons S) Δ.lift b U₀ × GSub G Δ (.all S U₀) T₁)
  | _, .nil => rfl
  | _, .snoc wv c => by
      show ValInv.sub (e := .val (.lam S b)) (valInv (wv.app (.ty_all_intro db))) c = _
      rw [valInv_init db wv]
      rfl

/-! ## The record -/

/-- The record of the extension at the ordinary rule, as a function of the inversion of the
initializer typing. -/
def recOf (hγ : GStoreTy γ G Δ) {T₁ : Ty s}
    (r : Σ U₀ : Ty (s,x), GTy (G.cons S) Δ.lift b U₀ × GSub G Δ (.all S U₀) T₁) {u : Tm (s,x)}
    {V : Ty s} (du : GTy (G.cons T₁) Δ.lift u V.weaken) : LetVal γ G Δ (.lam S b) u V :=
  { W := .all S r.1
    N := fun _ _ => none
    store := .lam hγ r.2.1
    cont := gnarrow r.2.2 du }

/-- **The accepted `letVal` at the ordinary rule** is that function of `valInv`. -/
theorem letVal_recOf (hγ : GStoreTy γ G Δ) {T₁ : Ty s} (d₁ : GTy G Δ (.val (.lam S b)) T₁)
    {u : Tm (s,x)} {V : Ty s} (du : GTy (G.cons T₁) Δ.lift u V.weaken) :
    letVal hγ (.ty_let d₁ du) = recOf hγ (valInv d₁) du := rfl

/-- **The record at a function value under comparisons**: the precise function declaration,
no claim, the store with the body premise as entry, and the continuation premise narrowed by
the composed comparison, under the weakened comparisons of the `let`. -/
def initAlloc (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B) {T₁ : Ty s}
    (wv : Wraps G Δ (.all S B) T₁) {u : Tm (s,x)} {V : Ty s}
    (du : GTy (G.cons T₁) Δ.lift u V.weaken) {T : Ty s} (w : Wraps G Δ V T) :
    LetVal γ G Δ (.lam S b) u T :=
  { W := .all S B
    N := fun _ _ => none
    store := .lam hγ db
    cont := (weakWraps (.all S B) (fun _ _ => none) w).app (gnarrow (compose wv) du) }

/-- With no comparison around the introduction rule: the accepted record of GDOT-51. -/
theorem initAlloc_nil (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B) {u : Tm (s,x)}
    {V : Ty s} (du : GTy (G.cons (.all S B)) Δ.lift u V.weaken) {T : Ty s}
    (w : Wraps G Δ V T) : initAlloc hγ db .nil du w = wrapAlloc hγ db du w := rfl

/-- The accepted `letVal` at the ordinary rule, with no comparison around the `let`. -/
theorem letVal_init_nil (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B) {T₁ : Ty s}
    (wv : Wraps G Δ (.all S B) T₁) {u : Tm (s,x)} {V : Ty s}
    (du : GTy (G.cons T₁) Δ.lift u V.weaken) :
    letVal hγ (.ty_let (wv.app (.ty_all_intro db)) du) = initAlloc hγ db wv du .nil :=
  (letVal_recOf hγ (wv.app (.ty_all_intro db)) du).trans
    (congrArg (fun r => recOf hγ r du) (valInv_init db wv))

/-- **The accepted `letVal` at the base is the record.** -/
theorem letVal_init (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B) {T₁ : Ty s}
    (wv : Wraps G Δ (.all S B) T₁) {u : Tm (s,x)} {V : Ty s}
    (du : GTy (G.cons T₁) Δ.lift u V.weaken) :
    {T : Ty s} → (w : Wraps G Δ V T) →
      letVal hγ (w.app (.ty_let (wv.app (.ty_all_intro db)) du)) = initAlloc hγ db wv du w
  | _, .nil => letVal_init_nil hγ db wv du
  | _, .snoc w c => by
      show LetInv.sub (e := .lett (.val (.lam S b)) u)
        (letVal hγ (w.app (.ty_let (wv.app (.ty_all_intro db)) du))) c = _
      rw [letVal_init hγ db wv du w]
      rfl

variable {T₁ : Ty s} {u : Tm (s,x)} {V T : Ty s}

/-- The declaration of the new variable is the precise function type. -/
theorem letVal_init_W (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (wv : Wraps G Δ (.all S B) T₁) (du : GTy (G.cons T₁) Δ.lift u V.weaken)
    (w : Wraps G Δ V T) :
    (letVal hγ (w.app (.ty_let (wv.app (.ty_all_intro db)) du))).W = .all S B :=
  congrArg LetVal.W (letVal_init hγ db wv du w)

/-- The new variable has no claim. -/
theorem letVal_init_N (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (wv : Wraps G Δ (.all S B) T₁) (du : GTy (G.cons T₁) Δ.lift u V.weaken)
    (w : Wraps G Δ V T) :
    (letVal hγ (w.app (.ty_let (wv.app (.ty_all_intro db)) du))).N = fun _ _ => none :=
  congrArg LetVal.N (letVal_init hγ db wv du w)

/-- The store: the entry of the new function is the body premise. -/
theorem letVal_init_store (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (wv : Wraps G Δ (.all S B) T₁) (du : GTy (G.cons T₁) Δ.lift u V.weaken)
    (w : Wraps G Δ V T) :
    HEq (letVal hγ (w.app (.ty_let (wv.app (.ty_all_intro db)) du))).store
      (GStoreTy.lam hγ db) := by
  rw [letVal_init hγ db wv du w]
  exact HEq.rfl

/-- **The continuation**: the continuation premise narrowed by the composed comparison, under
the weakened comparisons of the `let`. -/
theorem letVal_init_cont (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (wv : Wraps G Δ (.all S B) T₁) (du : GTy (G.cons T₁) Δ.lift u V.weaken)
    (w : Wraps G Δ V T) :
    HEq (letVal hγ (w.app (.ty_let (wv.app (.ty_all_intro db)) du))).cont
      ((weakWraps (.all S B) (fun _ _ => none) w).app (gnarrow (compose wv) du)) := by
  rw [letVal_init hγ db wv du w]
  exact HEq.rfl

/-! ## The certificates -/

/-- **The certificate of the base**: those of the body premise and of the continuation
premise. -/
theorem init_base_tm (db : GTy (G.cons S) Δ.lift b B) (wv : Wraps G Δ (.all S B) T₁)
    (du : GTy (G.cons T₁) Δ.lift u V.weaken) (w : Wraps G Δ V T) :
    tmOK (w.app (.ty_let (wv.app (.ty_all_intro db)) du)) ↔ tmOK db ∧ tmOK du :=
  (let_init_input (wv.app (.ty_all_intro db)) du w).trans
    ⟨fun h => ⟨(tmOK_wraps_val wv (.ty_all_intro db)).mp h.1, h.2⟩,
      fun h => ⟨(tmOK_wraps_val wv (.ty_all_intro db)).mpr h.1, h.2⟩⟩

/-- **The function entries of the new store are certified, for every list of comparisons**:
from the old store and the certificate of the base alone. -/
theorem init_fn {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) (db : GTy (G.cons S) Δ.lift b B)
    (wv : Wraps G Δ (.all S B) T₁) (du : GTy (G.cons T₁) Δ.lift u V.weaken)
    (w : Wraps G Δ V T) (hd : tmOK (w.app (.ty_let (wv.app (.ty_all_intro db)) du))) :
    fnOK (letVal hγ (w.app (.ty_let (wv.app (.ty_all_intro db)) du))).store := by
  rw [letVal_init hγ db wv du w]
  exact (fnOK_lam hγ db).mpr ⟨hf, ((init_base_tm db wv du w).mp hd).1⟩

/-- **The exact certificate of the continuation**: that of the narrowed continuation premise,
and the weakened comparisons of the `let` in the spine class when the continuation term is a
path. -/
theorem init_cont_exact (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (wv : Wraps G Δ (.all S B) T₁) (du : GTy (G.cons T₁) Δ.lift u V.weaken)
    (w : Wraps G Δ V T) :
    tmOK (letVal hγ (w.app (.ty_let (wv.app (.ty_all_intro db)) du))).cont
      ↔ tmOK (gnarrow (compose wv) du)
        ∧ (IsPath u → (weakWraps (.all S B) (fun _ _ => none) w).dcl) := by
  rw [letVal_init hγ db wv du w]
  exact tmOK_wraps_iff (weakWraps (.all S B) (fun _ _ => none) w) (gnarrow (compose wv) du)

/-- **A sufficient condition for the narrowed continuation premise**: the bound type in the
row `plain` and every comparison around the introduction rule in the spine class.  Not shown
necessary. -/
theorem narrow_suff (wv : Wraps G Δ (.all S B) T₁) (du : GTy (G.cons T₁) Δ.lift u V.weaken)
    (hu : tmOK du) (hn : need T₁ = .plain) (hc : wv.dcl) : tmOK (gnarrow (compose wv) du) :=
  tmOK_gnarrow (compose wv) hn ((compose_dcl wv).mpr hc) du hu

/-- **Under the sufficient premises, the weakened condition on the comparisons of the `let` is
exact.** -/
theorem init_cont_suff_iff (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (wv : Wraps G Δ (.all S B) T₁) (du : GTy (G.cons T₁) Δ.lift u V.weaken)
    (w : Wraps G Δ V T) (hd : tmOK (w.app (.ty_let (wv.app (.ty_all_intro db)) du)))
    (hn : need T₁ = .plain) (hc : wv.dcl) :
    tmOK (letVal hγ (w.app (.ty_let (wv.app (.ty_all_intro db)) du))).cont
      ↔ (IsPath u → (weakWraps (.all S B) (fun _ _ => none) w).dcl) :=
  (init_cont_exact hγ db wv du w).trans
    ⟨fun h => h.2,
      fun h => ⟨narrow_suff wv du ((init_base_tm db wv du w).mp hd).2 hn hc, h⟩⟩

/-- The continuation is certified, from the sufficient premises and the weakened condition. -/
theorem init_cont_suff_tm (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (wv : Wraps G Δ (.all S B) T₁) (du : GTy (G.cons T₁) Δ.lift u V.weaken)
    (w : Wraps G Δ V T) (hd : tmOK (w.app (.ty_let (wv.app (.ty_all_intro db)) du)))
    (hn : need T₁ = .plain) (hc : wv.dcl)
    (hw : IsPath u → (weakWraps (.all S B) (fun _ _ => none) w).dcl) :
    tmOK (letVal hγ (w.app (.ty_let (wv.app (.ty_all_intro db)) du))).cont :=
  (init_cont_suff_iff hγ db wv du w hd hn hc).mpr hw

/-- The same from the original comparisons of the `let`.  One direction only. -/
theorem init_cont_suff_tm_orig (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (wv : Wraps G Δ (.all S B) T₁) (du : GTy (G.cons T₁) Δ.lift u V.weaken)
    (w : Wraps G Δ V T) (hd : tmOK (w.app (.ty_let (wv.app (.ty_all_intro db)) du)))
    (hn : need T₁ = .plain) (hc : wv.dcl) (hw : IsPath u → w.dcl) :
    tmOK (letVal hγ (w.app (.ty_let (wv.app (.ty_all_intro db)) du))).cont :=
  init_cont_suff_tm hγ db wv du w hd hn hc (fun hp => weak_dcl _ _ w (hw hp))

/-- **The store and the continuation, together**, under the sufficient premises. -/
theorem init_suff_certified {hγ : GStoreTy γ G Δ} (hf : fnOK hγ)
    (db : GTy (G.cons S) Δ.lift b B) (wv : Wraps G Δ (.all S B) T₁)
    (du : GTy (G.cons T₁) Δ.lift u V.weaken) (w : Wraps G Δ V T)
    (hd : tmOK (w.app (.ty_let (wv.app (.ty_all_intro db)) du))) (hn : need T₁ = .plain)
    (hc : wv.dcl) (hw : IsPath u → (weakWraps (.all S B) (fun _ _ => none) w).dcl) :
    fnOK (letVal hγ (w.app (.ty_let (wv.app (.ty_all_intro db)) du))).store
      ∧ tmOK (letVal hγ (w.app (.ty_let (wv.app (.ty_all_intro db)) du))).cont :=
  ⟨init_fn hf db wv du w hd, init_cont_suff_tm hγ db wv du w hd hn hc hw⟩

/-- **With no comparison around the introduction rule the sufficient premises hold**: the
statement of GDOT-51. -/
theorem init_nil_iff (hγ : GStoreTy γ G Δ) (db : GTy (G.cons S) Δ.lift b B)
    (du : GTy (G.cons (.all S B)) Δ.lift u V.weaken) (w : Wraps G Δ V T)
    (hd : tmOK (w.app (.ty_let (.ty_all_intro db) du))) :
    tmOK (letVal hγ (w.app (.ty_let (.ty_all_intro db) du))).cont
      ↔ (IsPath u → (weakWraps (.all S B) (fun _ _ => none) w).dcl) :=
  init_cont_suff_iff hγ db .nil du w hd rfl trivial

end

end InitCompare

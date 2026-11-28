import PathLet.Boundary

/-!
# An accepted inner step under an ordinary `let` (GDOT-53, new)

**The input**: an ordinary `let` under zero or more subsumptions around it,

```text
d₀   : t₀ : T
du   : u : V↑                  under z : T
wOut : Wraps V U               (GDOT-50)
d    = wOut.app (ty_let d₀ du) : let z = t₀ in u : U
```

where the initializer `t₀` takes a step that keeps the store, the context and the claims, and
an accepted theorem gives a typing `out₀ : t₀' : T` of its reduct.

**The output** (`letInitOut`): `wOut.app (ty_let out₀ du)`, a typing of `let z = t₀' in u` at
`U`.  The continuation premise `du` and the wrappers `wOut` are those of the input, unchanged:
nothing is narrowed, weakened, composed or removed.  Wrappers of the inner step are inside
`out₀`; `wOut` is around the outer `let`.  No wrapper (`letInitOut_nil`), one
(`letInitOut_one`), one more (`letInitOut_snoc`).

**The certificate** (`let_init_input`, `letInitOut_iff`): the input is certified exactly when
`d₀` and `du` are, and the output exactly when `out₀` and `du` are; by `tmOK_wraps_let`
(GDOT-51) and `tmOK_let` (GDOT-45).  The output is a `let`, so **no condition on the
comparisons of `wOut` is asked for this step**.  The conditions of the inner theorem stay.
`letInitOut_tm` is the helper that takes a certified `out₀`; the exported results below get
that certificate from the accepted inner theorem at the actual `d₀`.

**The renaming** (`rename_lift_id`, `red_let_tgt_id`, `let_tgt_det`).  The pinned rule for a
step inside the initializer renames the continuation by the lifted renaming of the inner step:

```text
Red (γ, t₀) (γ', t₀') ρ  →  Red (γ, let z = t₀ in u) (γ', let z = t₀' in u.rename ρ.lift) ρ
```

* `rename_lift_id`: `u.rename Rename.id.lift = u`, by `Rename.lift_id` and `Tm.rename_id`.
* `red_let_tgt_id`: from an inner step whose renaming is the identity, the outer step to
  `let z = t₀' in u`, with the identity renaming.  The term of the target is moved along
  `rename_lift_id`; that is the one cast, and it is on the target configuration of the step,
  not on a typing.
* `let_tgt_det`: given such an inner step, **any** step of the outer `let` has that target
  **and the identity renaming**, by the accepted `Red.det`.  The renaming is identified as a
  heterogeneous equality, since its type mentions the target.  It is not read off an equality
  of stores.

**The three families.**  Each takes the actual inner derivation and all premises of its
accepted theorem.  The family is an explicit choice; no agreement between families is stated.

* **A wrapped call at the declared function type** (GDOT-50): `letDeclOut` with `declWrapOut`
  at explicit parts, `letPartsOut` with `declPartsOut` on an actual inner derivation.
  `let_decl_tm`, `let_parts_tm`, `let_parts_of_eq`; premises `GStoreTy`, `fnOK`, the
  certificate of the input, the inner wrapper condition.
* **A wrapped call through one comparison of function types** (GDOT-50 over GDOT-49):
  `letCmpOut` with `cmpWrapOut`; `let_cmp_tm`; premises as before and the three conditions of
  GDOT-49.
* **A wrapped `let` of a path** (GDOT-52): `letPathInOut` with `letPathWrapOut`;
  `let_pathin_tm` with the image row and the inner wrapper condition; `let_pathin_tm_plain` at
  a bound type in the row `plain`.  No store typing; `red_let_pathin_store` carries a given
  store derivation and its `fnOK`.

**The pinned steps.**  For each family, the constructed outer step (`let_decl_step`,
`let_cmp_step`, `let_pathin_step`) and the result for an arbitrary step of the outer `let`
(`red_let_decl`, `red_let_parts`, `red_let_cmp`, `red_let_pathin`): its target, its renaming,
and the certificate of the output at `U`.  The inner steps are `Red.red_app` at the lookup of
the entry (`entry_lookups`) and `Red.red_let_path`; their renaming is the identity by the
constructors.

Not covered: an inner step that allocates, which extends the store and renames the
continuation by a weakening; any other step that keeps the store.
-/

namespace LetInit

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

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-! ## The output and its certificate -/

/-- **The outer output**: the `let` rule with the typing of the reduct of the initializer and
the continuation premise of the input, under the wrappers of the input. -/
def letInitOut {t₀' : Tm s} {T : Ty s} {u : Tm (s,x)} {V U : Ty s} (out₀ : GTy G Δ t₀' T)
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U) :
    GTy G Δ (.lett t₀' u) U :=
  wOut.app (.ty_let out₀ du)

/-- No wrapper: the `let` rule. -/
theorem letInitOut_nil {t₀' : Tm s} {T : Ty s} {u : Tm (s,x)} {V : Ty s}
    (out₀ : GTy G Δ t₀' T) (du : GTy (G.cons T) Δ.lift u V.weaken) :
    letInitOut out₀ du .nil = .ty_let out₀ du := rfl

/-- **One wrapper**: the subsumption rule with that comparison around the `let` rule. -/
theorem letInitOut_one {t₀' : Tm s} {T : Ty s} {u : Tm (s,x)} {V U : Ty s}
    (out₀ : GTy G Δ t₀' T) (du : GTy (G.cons T) Δ.lift u V.weaken) (c : GSub G Δ V U) :
    letInitOut out₀ du (.snoc .nil c) = .ty_sub (.ty_let out₀ du) c := rfl

/-- One more wrapper. -/
theorem letInitOut_snoc {t₀' : Tm s} {T : Ty s} {u : Tm (s,x)} {V U U' : Ty s}
    (out₀ : GTy G Δ t₀' T) (du : GTy (G.cons T) Δ.lift u V.weaken) (w : Wraps G Δ V U)
    (c : GSub G Δ U U') :
    letInitOut out₀ du (.snoc w c) = .ty_sub (letInitOut out₀ du w) c := rfl

/-- **The certificate of a wrapped `let`**: that of its initializer typing and that of its
continuation premise. -/
theorem let_init_input {t₀ : Tm s} {T : Ty s} {u : Tm (s,x)} {V U : Ty s}
    (d₀ : GTy G Δ t₀ T) (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U) :
    tmOK (wOut.app (.ty_let d₀ du)) ↔ tmOK d₀ ∧ tmOK du :=
  ⟨fun h => (tmOK_let d₀ du).mp ((tmOK_wraps_let wOut (.ty_let d₀ du)).mp h),
    fun h => (tmOK_wraps_let wOut (.ty_let d₀ du)).mpr ((tmOK_let d₀ du).mpr h)⟩

/-- **The certificate of the outer output**, exactly: no condition on the wrappers. -/
theorem letInitOut_iff {t₀' : Tm s} {T : Ty s} {u : Tm (s,x)} {V U : Ty s}
    (out₀ : GTy G Δ t₀' T) (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U) :
    tmOK (letInitOut out₀ du wOut) ↔ tmOK out₀ ∧ tmOK du :=
  let_init_input out₀ du wOut

/-- The helper: a certified typing of the reduct of the initializer, and the certificate of
the input. -/
theorem letInitOut_tm {t₀ t₀' : Tm s} {T : Ty s} {u : Tm (s,x)} {V U : Ty s}
    (d₀ : GTy G Δ t₀ T) (out₀ : GTy G Δ t₀' T) (du : GTy (G.cons T) Δ.lift u V.weaken)
    (wOut : Wraps G Δ V U) (hd : tmOK (wOut.app (.ty_let d₀ du))) (h₀ : tmOK out₀) :
    tmOK (letInitOut out₀ du wOut) :=
  (letInitOut_iff out₀ du wOut).mpr ⟨h₀, ((let_init_input d₀ du wOut).mp hd).2⟩

/-! ## The renaming -/

/-- **The continuation under the lifted identity renaming is the continuation.** -/
theorem rename_lift_id (u : Tm (s,x)) : u.rename (Rename.id : Rename s s).lift = u := by
  rw [Rename.lift_id, Tm.rename_id]

/-- **The outer step from an inner step with the identity renaming**: the continuation is
unchanged, and the renaming of the outer step is the identity. -/
theorem red_let_tgt_id {γ : Store s} {t₀ t₀' : Tm s} {u : Tm (s,x)}
    (h : PDot.Source.Red ⟨s, γ, t₀⟩ ⟨s, γ, t₀'⟩ Rename.id) :
    PDot.Source.Red ⟨s, γ, .lett t₀ u⟩ ⟨s, γ, .lett t₀' u⟩ Rename.id := by
  have h' := PDot.Source.Red.red_let_tgt (t := u) h
  rw [rename_lift_id] at h'
  exact h'

/-- **Any step of the outer `let` has that target and the identity renaming**, by the
determinism of the pinned reduction. -/
theorem let_tgt_det {γ : Store s} {t₀ t₀' : Tm s} {u : Tm (s,x)}
    (h : PDot.Source.Red ⟨s, γ, t₀⟩ ⟨s, γ, t₀'⟩ Rename.id) {c' : PDot.Source.Conf}
    {ρ : Rename s c'.s} (hr : PDot.Source.Red ⟨s, γ, .lett t₀ u⟩ c' ρ) :
    c' = ⟨s, γ, .lett t₀' u⟩ ∧ HEq ρ (Rename.id : Rename s s) :=
  PDot.Source.Red.det hr (red_let_tgt_id h)

end

section
variable {s : Sig} {γ : Store s} {G : Ctx s} {Δ : SCl s}

/-- **The lookup of a function variable in a typed store**: the function value with the body
of the entry. -/
theorem entry_lookups (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (hx : G.lookup x = .all S T) :
    Lookups γ (.defp (.var x)) (.defv (.lam S (fnBody hγ x hx).body)) := by
  have h : Lookups γ (.defp (.var x)) (.defv (γ.get x)) := Lookups.single .lookup_var
  rw [(fnBody hγ x hx).get] at h
  exact h

/-- **The pinned step of a call of a function variable in a typed store**, with the identity
renaming. -/
theorem entry_step (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T : Ty (s,x)}
    (hx : G.lookup x = .all S T) (p : Path s) :
    PDot.Source.Red ⟨s, γ, .app (.var x) p⟩ ⟨s, γ, (fnBody hγ x hx).body.substPath p⟩
      Rename.id :=
  .red_app (entry_lookups hγ hx)

/-! ## A wrapped call at the declared function type -/

/-- **The outer output at a wrapped call at the declared function type**: the output of
GDOT-50 as the new initializer typing. -/
def letDeclOut (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T' : Ty (s,x)}
    (df : GTy G Δ (.path (.var x)) (.all S T')) (hx : G.lookup x = .all S T') {p : Path s}
    (d₂ : GTy G Δ (.path p) S) {T : Ty s} (wIn : Wraps G Δ (T'.substPath p) T) {u : Tm (s,x)}
    {V U : Ty s} (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U) :
    GTy G Δ (.lett ((fnBody hγ x hx).body.substPath p) u) U :=
  letInitOut (declWrapOut hγ df hx d₂ wIn) du wOut

/-- **It is certified**, from the certificate of the input and the premises of GDOT-50. -/
theorem let_decl_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T' : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T')) (hx : G.lookup x = .all S T')
    {p : Path s} (d₂ : GTy G Δ (.path p) S) {T : Ty s} (wIn : Wraps G Δ (T'.substPath p) T)
    {u : Tm (s,x)} {V U : Ty s} (du : GTy (G.cons T) Δ.lift u V.weaken)
    (wOut : Wraps G Δ V U)
    (hd : tmOK (wOut.app (.ty_let (wIn.app (.ty_all_elim df d₂)) du)))
    (hw : IsPath (fnBody hγ x hx).body → wIn.dcl) :
    tmOK (letDeclOut hγ df hx d₂ wIn du wOut) :=
  letInitOut_tm (wIn.app (.ty_all_elim df d₂)) (declWrapOut hγ df hx d₂ wIn) du wOut hd
    (decl_wrap_tm hf df hx d₂ wIn
      ((let_init_input (wIn.app (.ty_all_elim df d₂)) du wOut).mp hd).1 hw)

/-- The constructed outer step. -/
theorem let_decl_step (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S : Ty s} {T' : Ty (s,x)}
    (hx : G.lookup x = .all S T') (p : Path s) (u : Tm (s,x)) :
    PDot.Source.Red ⟨s, γ, .lett (.app (.var x) p) u⟩
      ⟨s, γ, .lett ((fnBody hγ x hx).body.substPath p) u⟩ Rename.id :=
  red_let_tgt_id (entry_step hγ hx p)

/-- **Any step of the outer `let`**, at a wrapped call at the declared function type: its
target, its renaming, and the certificate of the output. -/
theorem red_let_decl (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {x : BVar s .var} {S : Ty s}
    {T' : Ty (s,x)} (df : GTy G Δ (.path (.var x)) (.all S T')) (hx : G.lookup x = .all S T')
    {p : Path s} (d₂ : GTy G Δ (.path p) S) {T : Ty s} (wIn : Wraps G Δ (T'.substPath p) T)
    {u : Tm (s,x)} {V U : Ty s} (du : GTy (G.cons T) Δ.lift u V.weaken)
    (wOut : Wraps G Δ V U)
    (hd : tmOK (wOut.app (.ty_let (wIn.app (.ty_all_elim df d₂)) du)))
    (hw : IsPath (fnBody hγ x hx).body → wIn.dcl)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, .lett (.app (.var x) p) u⟩ c' ρ) :
    c' = ⟨s, γ, .lett ((fnBody hγ x hx).body.substPath p) u⟩ ∧ HEq ρ (Rename.id : Rename s s)
      ∧ tmOK (letDeclOut hγ df hx d₂ wIn du wOut) :=
  ⟨(let_tgt_det (entry_step hγ hx p) hr).1, (let_tgt_det (entry_step hγ hx p) hr).2,
    let_decl_tm hf df hx d₂ wIn du wOut hd hw⟩

/-! ## The same on an actual inner derivation -/

/-- **The outer output computed from an actual typing of the inner call** whose application
rule is at the declared function type. -/
def letPartsOut (hγ : GStoreTy γ G Δ) {x : BVar s .var} {p : Path s} {T : Ty s}
    (d₀ : GTy G Δ (.app (.var x) p) T)
    (hx : G.lookup x = .all (appParts d₀).dom (appParts d₀).res) {u : Tm (s,x)} {V U : Ty s}
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U) :
    GTy G Δ (.lett ((fnBody hγ x hx).body.substPath p) u) U :=
  letInitOut (declPartsOut hγ d₀ hx) du wOut

/-- **It is certified.** -/
theorem let_parts_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {p : Path s}
    {T : Ty s} (d₀ : GTy G Δ (.app (.var x) p) T)
    (hx : G.lookup x = .all (appParts d₀).dom (appParts d₀).res) {u : Tm (s,x)} {V U : Ty s}
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U)
    (hd : tmOK (wOut.app (.ty_let d₀ du)))
    (hw : IsPath (fnBody hγ x hx).body → (appParts d₀).wraps.dcl) :
    tmOK (letPartsOut hγ d₀ hx du wOut) :=
  letInitOut_tm d₀ (declPartsOut hγ d₀ hx) du wOut hd
    (declParts_tm hf d₀ hx ((let_init_input d₀ du wOut).mp hd).1 hw)

/-- **For a derivation equal to a wrapped `let` around that call.**  The conclusion is about
the output computed from the given inner derivation, continuation premise and wrappers. -/
theorem let_parts_of_eq {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {p : Path s}
    {T : Ty s} {u : Tm (s,x)} {V U : Ty s} (d : GTy G Δ (.lett (.app (.var x) p) u) U)
    (d₀ : GTy G Δ (.app (.var x) p) T)
    (hx : G.lookup x = .all (appParts d₀).dom (appParts d₀).res)
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U)
    (he : d = wOut.app (.ty_let d₀ du)) (hd : tmOK d)
    (hw : IsPath (fnBody hγ x hx).body → (appParts d₀).wraps.dcl) :
    tmOK (letPartsOut hγ d₀ hx du wOut) := by
  subst he
  exact let_parts_tm hf d₀ hx du wOut hd hw

/-- **Any step of the outer `let`**, on an actual typing of the inner call. -/
theorem red_let_parts (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {x : BVar s .var} {p : Path s}
    {T : Ty s} (d₀ : GTy G Δ (.app (.var x) p) T)
    (hx : G.lookup x = .all (appParts d₀).dom (appParts d₀).res) {u : Tm (s,x)} {V U : Ty s}
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U)
    (hd : tmOK (wOut.app (.ty_let d₀ du)))
    (hw : IsPath (fnBody hγ x hx).body → (appParts d₀).wraps.dcl)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, .lett (.app (.var x) p) u⟩ c' ρ) :
    c' = ⟨s, γ, .lett ((fnBody hγ x hx).body.substPath p) u⟩ ∧ HEq ρ (Rename.id : Rename s s)
      ∧ tmOK (letPartsOut hγ d₀ hx du wOut) :=
  ⟨(let_tgt_det (entry_step hγ hx p) hr).1, (let_tgt_det (entry_step hγ hx p) hr).2,
    let_parts_tm hf d₀ hx du wOut hd hw⟩

/-! ## A wrapped call through one comparison of function types -/

/-- **The outer output at a wrapped call through one comparison of function types**: the
output of GDOT-50 over GDOT-49 as the new initializer typing. -/
def letCmpOut (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S₁ S₂ : Ty s} {T₁ T₂ : Ty (s,x)}
    (hx : G.lookup x = .all S₁ T₁) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) {T : Ty s}
    (wIn : Wraps G Δ (T₂.substPath p) T) {u : Tm (s,x)} {V U : Ty s}
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U) :
    GTy G Δ (.lett ((fnBody hγ x hx).body.substPath p) u) U :=
  letInitOut (cmpWrapOut hγ hx c₁ c₂ d₂ wIn) du wOut

/-- **It is certified**, from the certificate of the input and the premises of GDOT-49 and
GDOT-50. -/
theorem let_cmp_tm {hγ : GStoreTy γ G Δ} (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) {T : Ty s}
    (wIn : Wraps G Δ (T₂.substPath p) T) {u : Tm (s,x)} {V U : Ty s}
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U)
    (hd : tmOK (wOut.app
      (.ty_let (wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂)) du)))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁)
    (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    (hw : IsPath (fnBody hγ x hx).body → wIn.dcl) :
    tmOK (letCmpOut hγ hx c₁ c₂ d₂ wIn du wOut) :=
  letInitOut_tm (wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂))
    (cmpWrapOut hγ hx c₁ c₂ d₂ wIn) du wOut hd
    (cmp_wrap_tm hf hx df₀ c₁ c₂ d₂ wIn
      ((let_init_input (wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂)) du
        wOut).mp hd).1 hn h₁ h₂ hw)

/-- The constructed outer step.  The looked-up function is the one of the declared type. -/
theorem let_cmp_step (hγ : GStoreTy γ G Δ) {x : BVar s .var} {S₁ : Ty s} {T₁ : Ty (s,x)}
    (hx : G.lookup x = .all S₁ T₁) (p : Path s) (u : Tm (s,x)) :
    PDot.Source.Red ⟨s, γ, .lett (.app (.var x) p) u⟩
      ⟨s, γ, .lett ((fnBody hγ x hx).body.substPath p) u⟩ Rename.id :=
  red_let_tgt_id (entry_step hγ hx p)

/-- **Any step of the outer `let`**, at a wrapped call through one comparison of function
types. -/
theorem red_let_cmp (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {x : BVar s .var} {S₁ S₂ : Ty s}
    {T₁ T₂ : Ty (s,x)} (hx : G.lookup x = .all S₁ T₁)
    (df₀ : GTy G Δ (.path (.var x)) (.all S₁ T₁)) (c₁ : GSub G Δ S₂ S₁)
    (c₂ : GSub (G.cons S₂) Δ.lift T₁ T₂) {p : Path s} (d₂ : GTy G Δ (.path p) S₂) {T : Ty s}
    (wIn : Wraps G Δ (T₂.substPath p) T) {u : Tm (s,x)} {V U : Ty s}
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U)
    (hd : tmOK (wOut.app
      (.ty_let (wIn.app (.ty_all_elim (.ty_sub df₀ (.subtyp_all c₁ c₂)) d₂)) du)))
    (hn : need S₁ = .plain) (h₁ : dclSub c₁)
    (h₂ : IsPath (fnBody hγ x hx).body → dclSub c₂)
    (hw : IsPath (fnBody hγ x hx).body → wIn.dcl)
    {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, .lett (.app (.var x) p) u⟩ c' ρ) :
    c' = ⟨s, γ, .lett ((fnBody hγ x hx).body.substPath p) u⟩ ∧ HEq ρ (Rename.id : Rename s s)
      ∧ tmOK (letCmpOut hγ hx c₁ c₂ d₂ wIn du wOut) :=
  ⟨(let_tgt_det (entry_step hγ hx p) hr).1, (let_tgt_det (entry_step hγ hx p) hr).2,
    let_cmp_tm hf hx df₀ c₁ c₂ d₂ wIn du wOut hd hn h₁ h₂ hw⟩

end

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-! ## A wrapped `let` of a path -/

/-- **The outer output at a wrapped `let` of a path**: the output of GDOT-52 as the new
initializer typing. -/
def letPathInOut {p : Path s} {T₀ : Ty s} {u₀ : Tm (s,x)} {V₀ T : Ty s}
    (dp : GTy G Δ (.path p) T₀) (du₀ : GTy (G.cons T₀) Δ.lift u₀ V₀.weaken)
    (wIn : Wraps G Δ V₀ T) {u : Tm (s,x)} {V U : Ty s}
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U) :
    GTy G Δ (.lett (u₀.substPath p) u) U :=
  letInitOut (letPathWrapOut dp du₀ wIn) du wOut

/-- **It is certified**, from the certificate of the input, the image row of the inner bound
type and the inner wrapper condition. -/
theorem let_pathin_tm {p : Path s} {T₀ : Ty s} {u₀ : Tm (s,x)} {V₀ T : Ty s}
    (dp : GTy G Δ (.path p) T₀) (du₀ : GTy (G.cons T₀) Δ.lift u₀ V₀.weaken)
    (wIn : Wraps G Δ V₀ T) {u : Tm (s,x)} {V U : Ty s}
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U)
    (hd : tmOK (wOut.app (.ty_let (wIn.app (.ty_let dp du₀)) du))) (hI : imgOK T₀ dp)
    (hw : IsPath u₀ → wIn.dcl) : tmOK (letPathInOut dp du₀ wIn du wOut) :=
  letInitOut_tm (wIn.app (.ty_let dp du₀)) (letPathWrapOut dp du₀ wIn) du wOut hd
    (let_path_wrap_tm dp du₀ wIn ((let_init_input (wIn.app (.ty_let dp du₀)) du wOut).mp hd).1
      hI hw)

/-- **At an inner bound type in the row `plain`** the image row follows from the certificate
of the input. -/
theorem let_pathin_tm_plain {p : Path s} {T₀ : Ty s} {u₀ : Tm (s,x)} {V₀ T : Ty s}
    (dp : GTy G Δ (.path p) T₀) (du₀ : GTy (G.cons T₀) Δ.lift u₀ V₀.weaken)
    (wIn : Wraps G Δ V₀ T) {u : Tm (s,x)} {V U : Ty s}
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U)
    (hd : tmOK (wOut.app (.ty_let (wIn.app (.ty_let dp du₀)) du))) (hn : need T₀ = .plain)
    (hw : IsPath u₀ → wIn.dcl) : tmOK (letPathInOut dp du₀ wIn du wOut) :=
  letInitOut_tm (wIn.app (.ty_let dp du₀)) (letPathWrapOut dp du₀ wIn) du wOut hd
    (let_path_wrap_tm_plain dp du₀ wIn
      ((let_init_input (wIn.app (.ty_let dp du₀)) du wOut).mp hd).1 hn hw)

/-- The constructed outer step, in any store. -/
theorem let_pathin_step (γ : Store s) (p : Path s) (u₀ u : Tm (s,x)) :
    PDot.Source.Red ⟨s, γ, .lett (.lett (.path p) u₀) u⟩ ⟨s, γ, .lett (u₀.substPath p) u⟩
      Rename.id :=
  red_let_tgt_id .red_let_path

/-- **Any step of the outer `let`**, at a wrapped `let` of a path, in any store. -/
theorem red_let_pathin {γ : Store s} {p : Path s} {T₀ : Ty s} {u₀ : Tm (s,x)} {V₀ T : Ty s}
    (dp : GTy G Δ (.path p) T₀) (du₀ : GTy (G.cons T₀) Δ.lift u₀ V₀.weaken)
    (wIn : Wraps G Δ V₀ T) {u : Tm (s,x)} {V U : Ty s}
    (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U)
    (hd : tmOK (wOut.app (.ty_let (wIn.app (.ty_let dp du₀)) du))) (hI : imgOK T₀ dp)
    (hw : IsPath u₀ → wIn.dcl) {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, .lett (.lett (.path p) u₀) u⟩ c' ρ) :
    c' = ⟨s, γ, .lett (u₀.substPath p) u⟩ ∧ HEq ρ (Rename.id : Rename s s)
      ∧ tmOK (letPathInOut dp du₀ wIn du wOut) :=
  ⟨(let_tgt_det .red_let_path hr).1, (let_tgt_det .red_let_path hr).2,
    let_pathin_tm dp du₀ wIn du wOut hd hI hw⟩

/-- **With a typed store**: the same store derivation and its certificate of function entries
stand after the step. -/
theorem red_let_pathin_store {γ : Store s} (hγ : GStoreTy γ G Δ) (hf : fnOK hγ) {p : Path s}
    {T₀ : Ty s} {u₀ : Tm (s,x)} {V₀ T : Ty s} (dp : GTy G Δ (.path p) T₀)
    (du₀ : GTy (G.cons T₀) Δ.lift u₀ V₀.weaken) (wIn : Wraps G Δ V₀ T) {u : Tm (s,x)}
    {V U : Ty s} (du : GTy (G.cons T) Δ.lift u V.weaken) (wOut : Wraps G Δ V U)
    (hd : tmOK (wOut.app (.ty_let (wIn.app (.ty_let dp du₀)) du))) (hI : imgOK T₀ dp)
    (hw : IsPath u₀ → wIn.dcl) {c' : PDot.Source.Conf} {ρ : Rename s c'.s}
    (hr : PDot.Source.Red ⟨s, γ, .lett (.lett (.path p) u₀) u⟩ c' ρ) :
    c' = ⟨s, γ, .lett (u₀.substPath p) u⟩ ∧ HEq ρ (Rename.id : Rename s s) ∧ fnOK hγ
      ∧ tmOK (letPathInOut dp du₀ wIn du wOut) :=
  ⟨(red_let_pathin dp du₀ wIn du wOut hd hI hw hr).1,
    (red_let_pathin dp du₀ wIn du wOut hd hI hw hr).2.1, hf,
    (red_let_pathin dp du₀ wIn du wOut hd hI hw hr).2.2⟩

end

end LetInit

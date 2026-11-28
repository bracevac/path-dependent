import CovOpen.Inv

/-!
# The marked fragment with opened objects: `F1o` (GDOT-73, new)

**Definitions and the structural forgetting maps.  No contract is stated or proved here.**

The accepted fragments `F1` and F1∧ are not changed.

| accepted | here | change |
|---|---|---|
| `CovAnd.OPa`, `OSa`, `OSpa` | the same, **reused** | none |
| classes N, N⁺, J | the same, reused | none |
| `CovAnd.F1a` | `CovOpen.F1o` | none, but its members are in `Memso` |
| `CovAnd.Memsa` | `CovOpen.Memso` | **one constructor added: `opened`** |
| `CovAnd.F1atop` | `CovOpen.F1otop` | none |
| — | `IP`, `IS`, `ISp`, `IF`, `IMems` | new: the inside of an opened object |

**How the outer families were made.**  The mutual block of `F1o` and `Memso` is the text of
`CovAnd/Marked.lean` (lines 108-191) with the two names replaced, and the constructor `opened`
added at its end.

**The inner families** have one more index, the opening environment `Ω : Op s`.  Their rules
are copies of rules of F1∧ with `Ω` passed through and lifted under a binder, except:

* `IP` (from `OPa`): the variable rule has the premise `Ω x = none`; the raw premise of a leaf
  is in the extended transcription; **added** `odecl` and `oself`.
* `IS` (from `OSa`): **without `muMu`**; **added** `oreplL` and `oreplR`.
* `ISp` (from `OSpa`): **without `muMu`**.
* `IF` (from `F1a`): **without `obj` and `letobj`**.
* `IMems` (from `Memsa`): **without `sealed` and `stored`**; one anchor environment, no
  sealing; **added** the nested `opened`, whose child is not empty.

The four added rules of the inner path typing and subtyping are the marked uses of the
singleton of an opened self `w` whose entry is `D ∧ q.type`:

```text
odecl   w : D                                 at index 0, if w is readable
oself   w : T  from  q : T                    at any index       (iP_Sngl_Trans)
oreplL  T₁ <: T₂  if T₁ ~[w := q]* T₂          at any index       (iSngl_pq_Stp)
oreplR  T₁ <: T₂  if T₁ ~[q := w]* T₂          at any index       (iSngl_pq_Stp at the symmetric singleton)
```

No inner rule gives the opened self its whole entry or its singleton as a type.

**Forgetting.**  `IP.forget`, `IS.forget`, `ISp.forget`, `IF.forget`, `IMems.forget`,
`F1o.forget`, `Memso.forget`: every derivation of the seven new families gives a derivation of
the extended transcription of `CovOpen/Raw.lean`, of the same sequent, at the same indices.
The accepted families `OPa`, `OSa`, `OSpa` and class J keep their accepted forgetting maps,
which are composed with the raw inclusion.
-/

namespace CovOpen

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovAnd

/-! ## The inside of an opened object: path typing and subtyping -/

mutual
/-- Inner path typing, with `u` unreadable and the opened selves `Ω`. -/
inductive IP : {s : Sig} → GCtx s → Av s → GCl s → Op s → Path s → GTy s → Nat → Type where
  /-- (O-var): an **ordinary** variable is read only if it is readable. -/
  | var : Ω x = none → u x = false → Γ.lookup x = T → IP Γ u Θ Ω (.var x) T 0
  /-- A leaf (mark m3): an anchor of `Θ`, with any transcribed derivation above it. -/
  | leaf : Θ p A = some (L, U) → GPatho Γ p (.rcd (.typ A L U)) i →
      IP Γ u Θ Ω p (.rcd (.typ A L U)) i
  | fldE : IP Γ u Θ Ω p (.rcd (.trm l T)) i → IP Γ u Θ Ω (p.sel l) T i
  | fldI : IP Γ u Θ Ω (p.sel l) T i → IP Γ u Θ Ω p (.rcd (.trm l T)) i
  | later : IP Γ u Θ Ω p (.later T) i → IP Γ u Θ Ω p T (i + 1)
  | muI : IP Γ u Θ Ω p (T.substPath p) i → IP Γ u Θ Ω p (.mu T) i
  | muE : IP Γ u Θ Ω p (.mu T) i → IP Γ u Θ Ω p (T.substPath p) i
  | snglTrans : IP Γ u Θ Ω p (.sngl q) i → IP Γ u Θ Ω q T i → IP Γ u Θ Ω p T i
  | snglE : IP Γ u Θ Ω p (.sngl q) i → IP Γ u Θ Ω (q.sel l) T i →
      IP Γ u Θ Ω (p.sel l) (.sngl (q.sel l)) i
  /-- `iP_ISub`, its subtyping premise in `ISp`. -/
  | isub : ISp Γ u Θ Ω i T₁ T₂ → IP Γ u Θ Ω p T₁ i → IP Γ u Θ Ω p T₂ i
  /-- **Added**: a readable opened self at the **declared part** of its entry.
  `iP_ISub` with `iAnd1_Stp`, over `iP_Var`. -/
  | odecl : Ω w = some q → u w = false → Γ.lookup w = .and D S → IP Γ u Θ Ω (.var w) D 0
  /-- **Added**: an opened self has every type of its path.  `iP_Sngl_Trans` at the singleton
  of the entry.  There is no readability premise. -/
  | oself : Ω w = some q → Γ.lookup w = .and D (.sngl q) → IP Γ u Θ Ω q T i →
      IP Γ u Θ Ω (.var w) T i
/-- Inner subtyping. -/
inductive IS : {s : Sig} → GCtx s → Av s → GCl s → Op s → Nat → GTy s → GTy s → Type where
  | refl : IS Γ u Θ Ω i T T
  | trans : IS Γ u Θ Ω i T₁ T₂ → IS Γ u Θ Ω i T₂ T₃ → IS Γ u Θ Ω i T₁ T₃
  | laterIdx : IS Γ u Θ Ω (i + 1) T₁ T₂ → IS Γ u Θ Ω i (.later T₁) (.later T₂)
  | idxLater : IS Γ u Θ Ω i (.later T₁) (.later T₂) → IS Γ u Θ Ω (i + 1) T₁ T₂
  | addLater : IS Γ u Θ Ω i T (.later T)
  | top : IS Γ u Θ Ω i T .top
  | bot : IS Γ u Θ Ω i .bot T
  | and1 : IS Γ u Θ Ω i (.and T₁ T₂) T₁
  | and2 : IS Γ u Θ Ω i (.and T₁ T₂) T₂
  | and : IS Γ u Θ Ω i T U₁ → IS Γ u Θ Ω i T U₂ → IS Γ u Θ Ω i T (.and U₁ U₂)
  | selStp : IP Γ u Θ Ω p (.rcd (.typ l L U)) i → IS Γ u Θ Ω i (.sel p l) U
  | stpSel : IP Γ u Θ Ω p (.rcd (.typ l L U)) i → IS Γ u Θ Ω i L (.sel p l)
  /-- `iAll_Stp_All`: the parameter is readable and is not an opened self. -/
  | all : IS Γ u Θ Ω i (.later T₂) (.later T₁) →
      IS (Γ.cons (GTy.laterN (i + 1) T₂)) u.lift Θ.lift Ω.lift i (.later U₁) (.later U₂) →
      IS Γ u Θ Ω i (.all T₁ U₁) (.all T₂ U₂)
  | fld : IS Γ u Θ Ω i T₁ T₂ → IS Γ u Θ Ω i (.rcd (.trm l T₁)) (.rcd (.trm l T₂))
  | typ : IS Γ u Θ Ω i L₂ L₁ → IS Γ u Θ Ω i U₁ U₂ →
      IS Γ u Θ Ω i (.rcd (.typ l L₁ U₁)) (.rcd (.typ l L₂ U₂))
  | eq : GEq T₁ T₂ → IS Γ u Θ Ω i T₁ T₂
  /-- **Added**: an opened self replaced by its path, in a type.  `iSngl_pq_Stp`. -/
  | oreplL : Ω w = some q → Γ.lookup w = .and D (.sngl q) → ReplStar (.var w) q T₁ T₂ →
      IS Γ u Θ Ω i T₁ T₂
  /-- **Added**: the path of an opened self replaced by the self, in a type.  `iSngl_pq_Stp`
  at the symmetric singleton. -/
  | oreplR : Ω w = some q → Γ.lookup w = .and D (.sngl q) → ReplStar q (.var w) T₁ T₂ →
      IS Γ u Θ Ω i T₁ T₂
/-- Inner class O⁺: a subsumption at a path or at a member. -/
inductive ISp : {s : Sig} → GCtx s → Av s → GCl s → Op s → Nat → GTy s → GTy s → Type where
  | ofO : IS Γ u Θ Ω i T₁ T₂ → ISp Γ u Θ Ω i T₁ T₂
  | trans : ISp Γ u Θ Ω i T₁ T₂ → ISp Γ u Θ Ω i T₂ T₃ → ISp Γ u Θ Ω i T₁ T₃
  | muStp : ISp Γ u Θ Ω i (.mu T.weaken) T
  | stpMu : ISp Γ u Θ Ω i T (.mu T.weaken)
  | and : ISp Γ u Θ Ω i T U₁ → ISp Γ u Θ Ω i T U₂ → ISp Γ u Θ Ω i T (.and U₁ U₂)
end

/-! ## The inside of an opened object: terms and members -/

/-- Inner terms: no object. -/
inductive IF : {s : Sig} → GCtx s → Av s → GCl s → Op s → GTm s → GTy s → Type where
  /-- `iT_Path`. -/
  | path : IP Γ u Θ Ω p T 0 → IF Γ u Θ Ω (path2tm p) T
  /-- `iT_All_E_p`. -/
  | appP : IF Γ u Θ Ω e₁ (.all T₁ T₂) → IP Γ u Θ Ω p₂ T₁ 0 →
      IF Γ u Θ Ω (.app e₁ (path2tm p₂)) (T₂.substPath p₂)
  /-- `iT_All_E`. -/
  | app : IF Γ u Θ Ω e₁ (.all T₁ T₂.weaken) → IF Γ u Θ Ω e₂ T₁ → IF Γ u Θ Ω (.app e₁ e₂) T₂
  /-- `iT_Obj_E`. -/
  | proj : IF Γ u Θ Ω e (.rcd (.trm l T)) → IF Γ u Θ Ω (.proj e l) T
  /-- `iT_All_I_Strong`. -/
  | lam : CtxStrip Γ Γ' → IF (Γ'.cons T₁) u.lift Θ.lift Ω.lift e T₂ →
      IF Γ u Θ Ω (.tv (.abs e)) (.all T₁ T₂)
  /-- `iT_ISub`. -/
  | sub : IS Γ u Θ Ω 0 T₁ T₂ → IF Γ u Θ Ω e T₁ → IF Γ u Θ Ω e T₂
  /-- `iT_Skip`. -/
  | skip : IF Γ u Θ Ω e (.later T) → IF Γ u Θ Ω (.skip e) T
  /-- Mark (m2), **let**: `iT_All_E` over `iT_All_I_Strong`. -/
  | lett : CtxStrip Γ Γ' → IF (Γ'.cons T₁) u.lift Θ.lift Ω.lift b T₂.weaken →
      IF Γ u Θ Ω e₂ T₁ → IF Γ u Θ Ω (.app (.tv (.abs b)) e₂) T₂

/-- **The definitions of an opened object**, in the scope of its self.  `ud`, `ub` are
unreadable in the definitions and in the function bodies; `Θ` are the anchors. -/
inductive IMems : {t : Sig} → GCtx t → Av t → Av t → GCl t → Op t → GDms t → GTy t → Type where
  /-- `iD_Nil`: the empty tail. -/
  | nil : IMems Γ ud ub Θ Ω .nil .top
  /-- `iD_Cons` over `iD_Typ_Abs`: a type member, both premises in the inner class O. -/
  | plain : IS Γ ud Θ Ω 0 L (.later V) → IS Γ ud Θ Ω 0 (.later V) U →
      IMems Γ ud ub Θ Ω ds T → ds.hasnt A →
      IMems Γ ud ub Θ Ω (.cons A (.tysyn V) ds) (.and (.rcd (.typ A L U)) T)
  /-- A function member: `iD_Val`, `iT_ISub`, `iT_All_I_Strong`.  The body is at `ub`. -/
  | fn : CtxStrip Γ Γ' → IF (Γ'.cons T₁) ub.lift Θ.lift Ω.lift e T₂ →
      IS Γ ud Θ Ω 0 (.all T₁ T₂) F →
      IMems Γ ud ub Θ Ω ds T → ds.hasnt a →
      IMems Γ ud ub Θ Ω (.cons a (.fn e) ds) (.and (.rcd (.trm a F)) T)
  /-- A path member: `iD_Path`, `iD_Path_Sub`. -/
  | pathm : IP Γ ud Θ Ω p T₀ 0 → IS Γ ud Θ Ω 0 T₀ Tx →
      IMems Γ ud ub Θ Ω ds T → ds.hasnt a →
      IMems Γ ud ub Θ Ω (.cons a (.pt p) ds) (.and (.rcd (.trm a Tx)) T)
  /-- **An opened object inside an opened object**: `iD_Cons` over `iD_Path_Sub` over
  `iD_Val_New`.  The newest variable `w` of the scope is the self of the enclosing object; the
  new self is declared at `▷T'` and at the singleton of `w.b`, and is opened at `w.b`.  **The
  child is not empty.** -/
  | opened {t : Sig} {Γ : GCtx (t,x)} {ud ub : Av (t,x)} {Θ : GCl (t,x)} {Ω : Op (t,x)}
      {l' : Label} {d' : GDm ((t,x),x)} {ds' : GDms ((t,x),x)} {T' : GTy ((t,x),x)}
      {T'' : GTy (t,x)} {ds : GDms (t,x)} {T : GTy (t,x)} {b : Label} :
      IMems (Γ.consSelf (.and (.later T') (.sngl ((Path.var (.there .here)).sel b))))
        ud.self ub.lift Θ.lift (Ω.opened ((Path.var .here).sel b)) (.cons l' d' ds') T' →
      ISp Γ ud Θ Ω 0 (.mu T') T'' →
      IMems Γ ud ub Θ Ω ds T → ds.hasnt b →
      IMems Γ ud ub Θ Ω (.cons b (.ob (.cons l' d' ds')) ds) (.and (.rcd (.trm b T'')) T)

/-! ## Terms and objects, with the opened member -/

mutual
/-- **The marked term judgment `F1o`**, at `(Γ, u, Θ)`. -/
inductive F1o : {s : Sig} → GCtx s → Av s → GCl s → GTm s → GTy s → Type where
  /-- `iT_Path`. -/
  | path : OPa Γ u Θ p T 0 → F1o Γ u Θ (path2tm p) T
  /-- `iT_All_E_p`. -/
  | appP : F1o Γ u Θ e₁ (.all T₁ T₂) → OPa Γ u Θ p₂ T₁ 0 →
      F1o Γ u Θ (.app e₁ (path2tm p₂)) (T₂.substPath p₂)
  /-- `iT_All_E`. -/
  | app : F1o Γ u Θ e₁ (.all T₁ T₂.weaken) → F1o Γ u Θ e₂ T₁ → F1o Γ u Θ (.app e₁ e₂) T₂
  /-- `iT_Obj_E`. -/
  | proj : F1o Γ u Θ e (.rcd (.trm l T)) → F1o Γ u Θ (.proj e l) T
  /-- `iT_All_I_Strong`. -/
  | lam : CtxStrip Γ Γ' → F1o (Γ'.cons T₁) u.lift Θ.lift e T₂ →
      F1o Γ u Θ (.tv (.abs e)) (.all T₁ T₂)
  /-- `iT_ISub`. -/
  | sub : OSa Γ u Θ 0 T₁ T₂ → F1o Γ u Θ e T₁ → F1o Γ u Θ e T₂
  /-- `iT_Skip`. -/
  | skip : F1o Γ u Θ e (.later T) → F1o Γ u Θ (.skip e) T
  /-- A **root object**: `iT_Obj_I`, then `iT_ISub` with a subsumption in O⁺.  In its
  definitions its self is unreadable (`u.self`); in the bodies of its functions it is readable
  (`u.lift`); the anchors of its tree are added for both kinds of premise. -/
  | obj {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {l : Label} {d : GDm (s,x)}
      {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)}
      {V : GTy s} :
      Memso s.length (Γ.consSelf (.later T)) u.self u.lift
        (Θ.cons (GTree.anch (.node I ks))) (Θ.cons (GTree.anch (.node I ks)))
        (.cons l d ds) T I ks →
      OSpa Γ u Θ 0 (.mu T) V → F1o Γ u Θ (.tv (.obj (.cons l d ds))) V
  /-- Mark (m2), **let**: `iT_All_E` over `iT_All_I_Strong`. -/
  | lett : CtxStrip Γ Γ' → F1o (Γ'.cons T₁) u.lift Θ.lift b T₂.weaken → F1o Γ u Θ e₂ T₁ →
      F1o Γ u Θ (.app (.tv (.abs b)) e₂) T₂
  /-- Mark (m2), **let of a root object**: `iT_All_E` over `iT_All_I_Strong` and `iT_Obj_I`.
  The body has the anchors of the object at the bound variable. -/
  | letobj {s : Sig} {Γ Γ' : GCtx s} {u : Av s} {Θ : GCl s} {l : Label} {d : GDm (s,x)}
      {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)}
      {b : GTm (s,x)} {T₂ : GTy s} :
      Memso s.length (Γ.consSelf (.later T)) u.self u.lift
        (Θ.cons (GTree.anch (.node I ks))) (Θ.cons (GTree.anch (.node I ks)))
        (.cons l d ds) T I ks →
      CtxStrip Γ Γ' →
      F1o (Γ'.cons (.mu T)) u.lift (Θ.cons (GTree.anch (.node I ks))) b T₂.weaken →
      F1o Γ u Θ (.app (.tv (.abs b)) (.tv (.obj (.cons l d ds)))) T₂
/-- **The object discipline**: the definitions of an object, in the scope `t` of its self.
`n` is the level of the root self; `ud`, `ub` are unreadable in the definitions and in the
function bodies; `ΘO` are the anchors of ordinary premises and `ΘJ` those of the bounds of
sealed members.  `I` and `ks` are generated: the sealed members of this list and the sealings
of the objects stored by it. -/
inductive Memso : {t : Sig} → Nat → GCtx t → Av t → Av t → GCl t → GCl t → GDms t → GTy t →
    List (GDecl t) → GTrees t → Type where
  /-- `iD_Nil`: the empty tail. -/
  | nil : Memso n Γ ud ub ΘO ΘJ .nil .top [] .nil
  /-- `iD_Cons` over `iD_Typ_Abs`, the member **sealed** (mark m1): both premises in J. -/
  | sealed : JS n ΘJ Γ 0 L (.later V) → JS n ΘJ Γ 0 (.later V) U →
      Memso n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt A →
      Memso n Γ ud ub ΘO ΘJ (.cons A (.tysyn V) ds) (.and (.rcd (.typ A L U)) T)
        (⟨A, V, L, U⟩ :: I) ks
  /-- `iD_Cons` over `iD_Typ_Abs`, the member **plain** (mark m1): both premises in O. -/
  | plain : OSa Γ ud ΘO 0 L (.later V) → OSa Γ ud ΘO 0 (.later V) U →
      Memso n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt A →
      Memso n Γ ud ub ΘO ΘJ (.cons A (.tysyn V) ds) (.and (.rcd (.typ A L U)) T) I ks
  /-- A function member: `iD_Val`, `iT_ISub`, `iT_All_I_Strong`.  The body is at `ub`. -/
  | fn : CtxStrip Γ Γ' → F1o (Γ'.cons T₁) ub.lift ΘO.lift e T₂ → OSa Γ ud ΘO 0 (.all T₁ T₂) F →
      Memso n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt a →
      Memso n Γ ud ub ΘO ΘJ (.cons a (.fn e) ds) (.and (.rcd (.trm a F)) T) I ks
  /-- A **stored object**: `iD_Val`, `iT_ISub` with a subsumption in O⁺, `iT_Obj_I`.  In its
  own definitions its self is unreadable; in its function bodies it is unreadable when its
  subtree has a sealed member (`keep`); ordinary premises get no anchor at its self; the
  bounds of its sealed members get the anchors of its subtree at its self. -/
  | stored {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {l' : Label}
      {d' : GDm (t,x)} {ds' : GDms (t,x)} {T' : GTy (t,x)} {I' : List (GDecl (t,x))}
      {ks' : GTrees (t,x)} {T'' : GTy t} {ds : GDms t} {T : GTy t} {I : List (GDecl t)}
      {ks : GTrees t} {b : Label} :
      Memso n (Γ.consSelf (.later T')) ud.self (keep (GTree.sealed (.node I' ks')) ub) ΘO.lift
        (ΘJ.cons (GTree.anch (.node I' ks'))) (.cons l' d' ds') T' I' ks' →
      OSpa Γ ud ΘO 0 (.mu T') T'' →
      Memso n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt b →
      Memso n Γ ud ub ΘO ΘJ (.cons b (.ob (.cons l' d' ds')) ds) (.and (.rcd (.trm b T'')) T) I
        (ks.cons b (.node I' ks'))
  /-- A path member: `iD_Path`, `iD_Path_Sub`. -/
  | pathm : OPa Γ ud ΘO p T₀ 0 → OSa Γ ud ΘO 0 T₀ Tx →
      Memso n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt a →
      Memso n Γ ud ub ΘO ΘJ (.cons a (.pt p) ds) (.and (.rcd (.trm a Tx)) T) I ks
  /-- **The added rule** (GDOT-73): **an opened object**, `iD_Cons` over `iD_Path_Sub` over
  `iD_Val_New`.  The scope is not empty and `z`, its newest variable, is the self of the
  enclosing object.  The self `w` of the stored object is declared at `▷T'` **and at the
  singleton of `z.b`**.  Its definitions are in the inner family `IMems`, with `w` opened at
  `z.b`; `w` is unreadable in the definitions and readable in the function bodies.  **The
  child is not empty.**  The subsumption is in the frozen class O⁺.  No node is added to the
  sealing: `I` and `ks` are those of the tail. -/
  | opened {t : Sig} {n : Nat} {Γ : GCtx (t,x)} {ud ub : Av (t,x)} {ΘO ΘJ : GCl (t,x)}
      {l' : Label} {d' : GDm ((t,x),x)} {ds' : GDms ((t,x),x)} {T' : GTy ((t,x),x)}
      {T'' : GTy (t,x)} {ds : GDms (t,x)} {T : GTy (t,x)} {I : List (GDecl (t,x))}
      {ks : GTrees (t,x)} {b : Label} :
      IMems (Γ.consSelf (.and (.later T') (.sngl ((Path.var (.there .here)).sel b))))
        ud.self ub.lift ΘO.lift (Op.none.opened ((Path.var .here).sel b))
        (.cons l' d' ds') T' →
      OSpa Γ ud ΘO 0 (.mu T') T'' →
      Memso n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt b →
      Memso n Γ ud ub ΘO ΘJ (.cons b (.ob (.cons l' d' ds')) ds) (.and (.rcd (.trm b T'')) T)
        I ks
end

/-- A **top-level** `F1o` derivation: every variable readable, no anchor. -/
abbrev F1otop {s : Sig} (Γ : GCtx s) (e : GTm s) (T : GTy s) : Type := F1o Γ Av.none GCl.empty e T

/-! ## Forgetting the marks -/

/-- The singleton of an opened self, at any index: `iP_Var`, `iP_ISub` with `iAnd2_Stp`, and the
index raised. -/
def selfSngl {s : Sig} {Γ : GCtx s} {w : BVar s .var} {D : GTy s} {q : Path s}
    (h : Γ.lookup w = .and D (.sngl q)) (i : Nat) : GPatho Γ (.var w) (.sngl q) i :=
  (GPatho.iP_ISub .iAnd2_Stp (.iP_Var h)).upTo i

mutual
/-- **Every inner path typing is a transcribed derivation of the same sequent.** -/
def IP.forget {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {Ω : Op s} {p : Path s} {T : GTy s}
    {i : Nat} : IP Γ u Θ Ω p T i → GPatho Γ p T i
  | .var _ _ h => .iP_Var h
  | .leaf _ d => d
  | .fldE d => .iP_Fld_E d.forget
  | .fldI d => .iP_Fld_I d.forget
  | .later d => .iP_Later d.forget
  | .muI d => .iP_Mu_I d.forget
  | .muE d => .iP_Mu_E d.forget
  | .snglTrans d₁ d₂ => .iP_Sngl_Trans d₁.forget d₂.forget
  | .snglE d₁ d₂ => .iP_Sngl_E d₁.forget d₂.forget
  | .isub c d => .iP_ISub c.forget d.forget
  | .odecl _ _ h => .iP_ISub .iAnd1_Stp (.iP_Var h)
  | .oself (i := i) _ h d => .iP_Sngl_Trans (selfSngl h i) d.forget
def IS.forget {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {Ω : Op s} {i : Nat}
    {T₁ T₂ : GTy s} : IS Γ u Θ Ω i T₁ T₂ → GSubo Γ i T₁ T₂
  | .refl => .iStp_Refl
  | .trans c₁ c₂ => .iStp_Trans c₁.forget c₂.forget
  | .laterIdx c => .iLater_Idx_Stp c.forget
  | .idxLater c => .iIdx_Later_Stp c.forget
  | .addLater => .iStp_Add_Later
  | .top => .iStp_Top
  | .bot => .iBot_Stp
  | .and1 => .iAnd1_Stp
  | .and2 => .iAnd2_Stp
  | .and c₁ c₂ => .iStp_And c₁.forget c₂.forget
  | .selStp d => .iSel_Stp d.forget
  | .stpSel d => .iStp_Sel d.forget
  | .all c₁ c₂ => .iAll_Stp_All c₁.forget c₂.forget
  | .fld c => .iFld_Stp_Fld c.forget
  | .typ c₁ c₂ => .iTyp_Stp_Typ c₁.forget c₂.forget
  | .eq h => .iStp_Eq h
  | .oreplL (i := i) _ h r => .iSngl_pq_Stp r (selfSngl h i)
  | .oreplR (i := i) _ h r => .iSngl_pq_Stp r (selfSngl h i).sym
def ISp.forget {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {Ω : Op s} {i : Nat}
    {T₁ T₂ : GTy s} : ISp Γ u Θ Ω i T₁ T₂ → GSubo Γ i T₁ T₂
  | .ofO c => c.forget
  | .trans c₁ c₂ => .iStp_Trans c₁.forget c₂.forget
  | .muStp => .iMu_Stp
  | .stpMu => .iStp_Mu
  | .and c₁ c₂ => .iStp_And c₁.forget c₂.forget
end

/-- **Every inner term derivation is a transcribed derivation of the same sequent.** -/
def IF.forget {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {Ω : Op s} {e : GTm s} {T : GTy s} :
    IF Γ u Θ Ω e T → GTypo Γ e T
  | .path d => .iT_Path d.forget
  | .appP d₁ d₂ => .iT_All_E_p d₁.forget d₂.forget
  | .app d₁ d₂ => .iT_All_E d₁.forget d₂.forget
  | .proj d => .iT_Obj_E d.forget
  | .lam h d => .iT_All_I_Strong h d.forget
  | .sub c d => .iT_ISub c.forget d.forget
  | .skip d => .iT_Skip d.forget
  | .lett h db d₂ => .iT_All_E (.iT_All_I_Strong h db.forget) d₂.forget

/-- **Every inner member derivation is a transcribed derivation of the same sequent.**  An opened
member forgets to `iD_Path_Sub` over the artifact's `iD_Val_New`. -/
def IMems.forget {t : Sig} {Γ : GCtx t} {ud ub : Av t} {Θ : GCl t} {Ω : Op t} {ds : GDms t}
    {T : GTy t} : IMems Γ ud ub Θ Ω ds T → GDmsTyo Γ ds T
  | .nil => .iD_Nil
  | .plain c₁ c₂ m h => .iD_Cons (.iD_Typ_Abs c₁.forget c₂.forget) m.forget h
  | .fn hs db c m h =>
      .iD_Cons (.iD_Val_fn (.iT_ISub c.forget (.iT_All_I_Strong hs db.forget))) m.forget h
  | .pathm d c m h => .iD_Cons (.iD_Path_Sub c.forget (.iD_Path d.forget)) m.forget h
  | .opened m' c m h => .iD_Cons (.iD_Path_Sub c.forget (.iD_Val_New m'.forget)) m.forget h

mutual
/-- **Every `F1o` derivation is a transcribed derivation of the same sequent**, in the extended
transcription.  The cases are those of the accepted `F1a.forget`, with the accepted forgetting
maps of the reused families composed with the raw inclusion. -/
def F1o.forget {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    F1o Γ u Θ e T → GTypo Γ e T
  | .path d => .iT_Path (rawPath d.forget)
  | .appP d₁ d₂ => .iT_All_E_p d₁.forget (rawPath d₂.forget)
  | .app d₁ d₂ => .iT_All_E d₁.forget d₂.forget
  | .proj d => .iT_Obj_E d.forget
  | .lam h d => .iT_All_I_Strong h d.forget
  | .sub c d => .iT_ISub (rawSub c.forget) d.forget
  | .skip d => .iT_Skip d.forget
  | .obj m c => .iT_ISub (rawSub c.forget) (.iT_Obj_I m.forget)
  | .lett h db d₂ => .iT_All_E (.iT_All_I_Strong h db.forget) d₂.forget
  | .letobj m h db => .iT_All_E (.iT_All_I_Strong h db.forget) (.iT_Obj_I m.forget)
def Memso.forget {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    Memso n Γ ud ub ΘO ΘJ ds T I ks → GDmsTyo Γ ds T
  | .nil => .iD_Nil
  | .sealed c₁ c₂ m h =>
      .iD_Cons (.iD_Typ_Abs (rawSub c₁.forget) (rawSub c₂.forget)) m.forget h
  | .plain c₁ c₂ m h =>
      .iD_Cons (.iD_Typ_Abs (rawSub c₁.forget) (rawSub c₂.forget)) m.forget h
  | .fn hs db c m h =>
      .iD_Cons (.iD_Val_fn (.iT_ISub (rawSub c.forget) (.iT_All_I_Strong hs db.forget)))
        m.forget h
  | .stored m' c m h =>
      .iD_Cons (.iD_Val_ob (.iT_ISub (rawSub c.forget) (.iT_Obj_I m'.forget))) m.forget h
  | .pathm d c m h =>
      .iD_Cons (.iD_Path_Sub (rawSub c.forget) (.iD_Path (rawPath d.forget))) m.forget h
  | .opened m' c m h =>
      .iD_Cons (.iD_Path_Sub (rawSub c.forget) (.iD_Val_New m'.forget)) m.forget h
end

end CovOpen

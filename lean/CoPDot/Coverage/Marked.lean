import Coverage.Rules

/-!
# The marked fragment `F1` and its forgetting map (GDOT-67, new)

Definitions, and the structural maps that forget the marks.  `coverage-contract.md` 2.4 to 2.6.
Nothing here mentions the target judgment `STy`, a claim environment, an interface tree of the
target or an image.

**Parameters.**  `u : Av s`, the unreadable variables; `a : Av s`, the avoided ones; `Θ : GCl s`,
an anchor environment (the contract's `Σ`).

**Classes of path typing and subtyping** (contract 2.5).

* `NP`, `NS`: class N, avoiding `a`.  `NSp`: N⁺.
* `OP`, `OS`: class O.  `OSp`: O⁺.  The premise of `OS.muMu` is in N at `Av.none.self`.
* `JS`: class J, at the level `n` of the root self.  Subtyping only.

A constructor has the name of the artifact's rule it stands for, shortened: `var` (`iP_Var`),
`fldE`, `fldI`, `later` (`iP_Later`), `muI`, `muE`, `snglTrans`, `snglE`, `isub` (`iP_ISub`);
`refl`, `trans`, `laterIdx` (`iLater_Idx_Stp`), `idxLater` (`iIdx_Later_Stp`), `addLater`,
`top`, `bot`, `and1`, `and2`, `and` (`iStp_And`), `selStp` (`iSel_Stp`), `stpSel`
(`iStp_Sel`), `muMu` (`iMu_Stp_Mu`), `all`, `fld`, `typ`, `eq` (`iStp_Eq`); in the plus
classes `muStp` (`iMu_Stp`), `stpMu` (`iStp_Mu`) and `muMu` with the self readable (mark m4).
`leaf` is mark (m3): a path-typing node whose conclusion is an anchor of `Θ`, with **any
transcribed derivation** of it.  In J, `low` is `iStp_Sel` at a leaf (J2) and `up` is
`iSel_Stp` at a leaf rooted below the level `n` (J3).

**Terms and objects** (contract 2.6).  `F1 Γ u Θ e T`, and `Mems n Γ ud ub ΘO ΘJ ds T I ks`: the
definition list `ds` of an object, in the scope of its self, at the type `T`, with the
parameters of the object discipline, **generating** the list `I` of its sealed members and the
sealings `ks` of the objects stored in it.  The object rules (`F1.obj`, `F1.letobj`,
`Mems.stored`) tie the generated `I`, `ks` to the tree whose anchors their premises use; so the
anchors are determined by the marks of the derivation and by nothing else.  The mark (m1) is
the choice between `Mems.sealed` and `Mems.plain`; (m2) the choice of `F1.lett` or
`F1.letobj` instead of `F1.app`.  An object is non-empty by the form `.cons l d ds` of its
list; `Mems.nil` types the empty tail.

**Forgetting.**  `NP.forget`, …, `F1.forget`, `Mems.forget`: every marked derivation gives a
transcribed derivation of the same sequent.
-/

namespace Coverage

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit

/-! ## Class N and N⁺ -/

mutual
/-- Path typing in class N: avoiding `a`, with `u` unreadable. -/
inductive NP : {s : Sig} → GCtx s → Av s → Av s → GCl s → Path s → GTy s → Nat → Type where
  /-- (N-var): a variable is read only if it is readable and not avoided. -/
  | var : u x = false → a x = false → Γ.lookup x = T → NP Γ u a Θ (.var x) T 0
  /-- A leaf (mark m3): an anchor of `Θ`, with any transcribed derivation above it. -/
  | leaf : Θ p A = some (L, U) → GPath Γ p (.rcd (.typ A L U)) i →
      NP Γ u a Θ p (.rcd (.typ A L U)) i
  | fldE : NP Γ u a Θ p (.rcd (.trm l T)) i → NP Γ u a Θ (p.sel l) T i
  | fldI : NP Γ u a Θ (p.sel l) T i → NP Γ u a Θ p (.rcd (.trm l T)) i
  | later : NP Γ u a Θ p (.later T) i → NP Γ u a Θ p T (i + 1)
  | muI : NP Γ u a Θ p (T.substPath p) i → NP Γ u a Θ p (.mu T) i
  | muE : NP Γ u a Θ p (.mu T) i → NP Γ u a Θ p (T.substPath p) i
  | snglTrans : NP Γ u a Θ p (.sngl q) i → NP Γ u a Θ q T i → NP Γ u a Θ p T i
  | snglE : NP Γ u a Θ p (.sngl q) i → NP Γ u a Θ (q.sel l) T i →
      NP Γ u a Θ (p.sel l) (.sngl (q.sel l)) i
  /-- `iP_ISub`, its subtyping premise in N⁺. -/
  | isub : NSp Γ u a Θ i T₁ T₂ → NP Γ u a Θ p T₁ i → NP Γ u a Θ p T₂ i
/-- Subtyping in class N. -/
inductive NS : {s : Sig} → GCtx s → Av s → Av s → GCl s → Nat → GTy s → GTy s → Type where
  | refl : NS Γ u a Θ i T T
  | trans : NS Γ u a Θ i T₁ T₂ → NS Γ u a Θ i T₂ T₃ → NS Γ u a Θ i T₁ T₃
  | laterIdx : NS Γ u a Θ (i + 1) T₁ T₂ → NS Γ u a Θ i (.later T₁) (.later T₂)
  | idxLater : NS Γ u a Θ i (.later T₁) (.later T₂) → NS Γ u a Θ (i + 1) T₁ T₂
  | addLater : NS Γ u a Θ i T (.later T)
  | top : NS Γ u a Θ i T .top
  | bot : NS Γ u a Θ i .bot T
  | and1 : NS Γ u a Θ i (.and T₁ T₂) T₁
  | and2 : NS Γ u a Θ i (.and T₁ T₂) T₂
  | and : NS Γ u a Θ i T U₁ → NS Γ u a Θ i T U₂ → NS Γ u a Θ i T (.and U₁ U₂)
  | selStp : NP Γ u a Θ p (.rcd (.typ l L U)) i → NS Γ u a Θ i (.sel p l) U
  | stpSel : NP Γ u a Θ p (.rcd (.typ l L U)) i → NS Γ u a Θ i L (.sel p l)
  /-- `iMu_Stp_Mu`: the new self is avoided. -/
  | muMu : NS (Γ.consSelf (GTy.laterN i T₁)) u.lift a.self Θ.lift i T₁ T₂ →
      NS Γ u a Θ i (.mu T₁) (.mu T₂)
  /-- `iAll_Stp_All`: the parameter is readable. -/
  | all : NS Γ u a Θ i (.later T₂) (.later T₁) →
      NS (Γ.cons (GTy.laterN (i + 1) T₂)) u.lift a.lift Θ.lift i (.later U₁) (.later U₂) →
      NS Γ u a Θ i (.all T₁ U₁) (.all T₂ U₂)
  | fld : NS Γ u a Θ i T₁ T₂ → NS Γ u a Θ i (.rcd (.trm l T₁)) (.rcd (.trm l T₂))
  | typ : NS Γ u a Θ i L₂ L₁ → NS Γ u a Θ i U₁ U₂ →
      NS Γ u a Θ i (.rcd (.typ l L₁ U₁)) (.rcd (.typ l L₂ U₂))
  | eq : GEq T₁ T₂ → NS Γ u a Θ i T₁ T₂
/-- Class N⁺: a subsumption at a path. -/
inductive NSp : {s : Sig} → GCtx s → Av s → Av s → GCl s → Nat → GTy s → GTy s → Type where
  | ofN : NS Γ u a Θ i T₁ T₂ → NSp Γ u a Θ i T₁ T₂
  | trans : NSp Γ u a Θ i T₁ T₂ → NSp Γ u a Θ i T₂ T₃ → NSp Γ u a Θ i T₁ T₃
  | muStp : NSp Γ u a Θ i (.mu T.weaken) T
  | stpMu : NSp Γ u a Θ i T (.mu T.weaken)
  /-- `iMu_Stp_Mu` marked (m4): **the self is readable**. -/
  | muMu : NS (Γ.consSelf (GTy.laterN i T₁)) u.lift a.lift Θ.lift i T₁ T₂ →
      NSp Γ u a Θ i (.mu T₁) (.mu T₂)
end

/-! ## Class O and O⁺ -/

mutual
/-- Path typing in class O, with `u` unreadable. -/
inductive OP : {s : Sig} → GCtx s → Av s → GCl s → Path s → GTy s → Nat → Type where
  /-- (O-var): a variable is read only if it is readable. -/
  | var : u x = false → Γ.lookup x = T → OP Γ u Θ (.var x) T 0
  /-- A leaf (mark m3): an anchor of `Θ`, with any transcribed derivation above it. -/
  | leaf : Θ p A = some (L, U) → GPath Γ p (.rcd (.typ A L U)) i →
      OP Γ u Θ p (.rcd (.typ A L U)) i
  | fldE : OP Γ u Θ p (.rcd (.trm l T)) i → OP Γ u Θ (p.sel l) T i
  | fldI : OP Γ u Θ (p.sel l) T i → OP Γ u Θ p (.rcd (.trm l T)) i
  | later : OP Γ u Θ p (.later T) i → OP Γ u Θ p T (i + 1)
  | muI : OP Γ u Θ p (T.substPath p) i → OP Γ u Θ p (.mu T) i
  | muE : OP Γ u Θ p (.mu T) i → OP Γ u Θ p (T.substPath p) i
  | snglTrans : OP Γ u Θ p (.sngl q) i → OP Γ u Θ q T i → OP Γ u Θ p T i
  | snglE : OP Γ u Θ p (.sngl q) i → OP Γ u Θ (q.sel l) T i →
      OP Γ u Θ (p.sel l) (.sngl (q.sel l)) i
  /-- `iP_ISub`, its subtyping premise in O⁺. -/
  | isub : OSp Γ u Θ i T₁ T₂ → OP Γ u Θ p T₁ i → OP Γ u Θ p T₂ i
/-- Subtyping in class O. -/
inductive OS : {s : Sig} → GCtx s → Av s → GCl s → Nat → GTy s → GTy s → Type where
  | refl : OS Γ u Θ i T T
  | trans : OS Γ u Θ i T₁ T₂ → OS Γ u Θ i T₂ T₃ → OS Γ u Θ i T₁ T₃
  | laterIdx : OS Γ u Θ (i + 1) T₁ T₂ → OS Γ u Θ i (.later T₁) (.later T₂)
  | idxLater : OS Γ u Θ i (.later T₁) (.later T₂) → OS Γ u Θ (i + 1) T₁ T₂
  | addLater : OS Γ u Θ i T (.later T)
  | top : OS Γ u Θ i T .top
  | bot : OS Γ u Θ i .bot T
  | and1 : OS Γ u Θ i (.and T₁ T₂) T₁
  | and2 : OS Γ u Θ i (.and T₁ T₂) T₂
  | and : OS Γ u Θ i T U₁ → OS Γ u Θ i T U₂ → OS Γ u Θ i T (.and U₁ U₂)
  | selStp : OP Γ u Θ p (.rcd (.typ l L U)) i → OS Γ u Θ i (.sel p l) U
  | stpSel : OP Γ u Θ p (.rcd (.typ l L U)) i → OS Γ u Θ i L (.sel p l)
  /-- `iMu_Stp_Mu`: the premise is in **N**, avoiding the new self. -/
  | muMu : NS (Γ.consSelf (GTy.laterN i T₁)) u.lift Av.none.self Θ.lift i T₁ T₂ →
      OS Γ u Θ i (.mu T₁) (.mu T₂)
  /-- `iAll_Stp_All`: the parameter is readable. -/
  | all : OS Γ u Θ i (.later T₂) (.later T₁) →
      OS (Γ.cons (GTy.laterN (i + 1) T₂)) u.lift Θ.lift i (.later U₁) (.later U₂) →
      OS Γ u Θ i (.all T₁ U₁) (.all T₂ U₂)
  | fld : OS Γ u Θ i T₁ T₂ → OS Γ u Θ i (.rcd (.trm l T₁)) (.rcd (.trm l T₂))
  | typ : OS Γ u Θ i L₂ L₁ → OS Γ u Θ i U₁ U₂ →
      OS Γ u Θ i (.rcd (.typ l L₁ U₁)) (.rcd (.typ l L₂ U₂))
  | eq : GEq T₁ T₂ → OS Γ u Θ i T₁ T₂
/-- Class O⁺: a subsumption at a path or at an object. -/
inductive OSp : {s : Sig} → GCtx s → Av s → GCl s → Nat → GTy s → GTy s → Type where
  | ofO : OS Γ u Θ i T₁ T₂ → OSp Γ u Θ i T₁ T₂
  | trans : OSp Γ u Θ i T₁ T₂ → OSp Γ u Θ i T₂ T₃ → OSp Γ u Θ i T₁ T₃
  | muStp : OSp Γ u Θ i (.mu T.weaken) T
  | stpMu : OSp Γ u Θ i T (.mu T.weaken)
  /-- `iMu_Stp_Mu` marked (m4): **the self is readable**. -/
  | muMu : OS (Γ.consSelf (GTy.laterN i T₁)) u.lift Θ.lift i T₁ T₂ →
      OSp Γ u Θ i (.mu T₁) (.mu T₂)
end

/-! ## Class J -/

/-- Subtyping in class J: the bounds of a sealed member, at the level `n` of the root self, with
the anchors `Θ` (the contract's `Σ_J`).  No variable is read. -/
inductive JS : {s : Sig} → Nat → GCl s → GCtx s → Nat → GTy s → GTy s → Type where
  | refl : JS n Θ Γ i T T
  | trans : JS n Θ Γ i T₁ T₂ → JS n Θ Γ i T₂ T₃ → JS n Θ Γ i T₁ T₃
  | top : JS n Θ Γ i T .top
  | bot : JS n Θ Γ i .bot T
  | and1 : JS n Θ Γ i (.and T₁ T₂) T₁
  | and2 : JS n Θ Γ i (.and T₁ T₂) T₂
  | and : JS n Θ Γ i T U₁ → JS n Θ Γ i T U₂ → JS n Θ Γ i T (.and U₁ U₂)
  | fld : JS n Θ Γ i T₁ T₂ → JS n Θ Γ i (.rcd (.trm l T₁)) (.rcd (.trm l T₂))
  | typ : JS n Θ Γ i L₂ L₁ → JS n Θ Γ i U₁ U₂ →
      JS n Θ Γ i (.rcd (.typ l L₁ U₁)) (.rcd (.typ l L₂ U₂))
  | laterIdx : JS n Θ Γ (i + 1) T₁ T₂ → JS n Θ Γ i (.later T₁) (.later T₂)
  | idxLater : JS n Θ Γ i (.later T₁) (.later T₂) → JS n Θ Γ (i + 1) T₁ T₂
  | addLater : JS n Θ Γ i T (.later T)
  | eq : GEq T₁ T₂ → JS n Θ Γ i T₁ T₂
  /-- (J2): `iStp_Sel`, a **lower** bound, at a leaf for `Θ`, at any anchor. -/
  | low : Θ p A = some (L, U) → GPath Γ p (.rcd (.typ A L U)) i → JS n Θ Γ i L (.sel p A)
  /-- (J3): `iSel_Stp`, an **upper** bound, at a leaf rooted below the level of the root self. -/
  | up : Θ p A = some (L, U) → level p.root < n → GPath Γ p (.rcd (.typ A L U)) i →
      JS n Θ Γ i (.sel p A) U

/-! ## Terms and objects -/

/-- The unreadable variables of the bodies of a stored object: its self is unreadable when its
subtree has a sealed member, (S) of the contract. -/
def keep (sealed : Bool) (ub : Av t) : Av (t,x) := if sealed then ub.self else ub.lift

mutual
/-- **The marked term judgment `F1`**, at `(Γ, u, Θ)`. -/
inductive F1 : {s : Sig} → GCtx s → Av s → GCl s → GTm s → GTy s → Type where
  /-- `iT_Path`. -/
  | path : OP Γ u Θ p T 0 → F1 Γ u Θ (path2tm p) T
  /-- `iT_All_E_p`. -/
  | appP : F1 Γ u Θ e₁ (.all T₁ T₂) → OP Γ u Θ p₂ T₁ 0 →
      F1 Γ u Θ (.app e₁ (path2tm p₂)) (T₂.substPath p₂)
  /-- `iT_All_E`. -/
  | app : F1 Γ u Θ e₁ (.all T₁ T₂.weaken) → F1 Γ u Θ e₂ T₁ → F1 Γ u Θ (.app e₁ e₂) T₂
  /-- `iT_Obj_E`. -/
  | proj : F1 Γ u Θ e (.rcd (.trm l T)) → F1 Γ u Θ (.proj e l) T
  /-- `iT_All_I_Strong`. -/
  | lam : CtxStrip Γ Γ' → F1 (Γ'.cons T₁) u.lift Θ.lift e T₂ →
      F1 Γ u Θ (.tv (.abs e)) (.all T₁ T₂)
  /-- `iT_ISub`. -/
  | sub : OS Γ u Θ 0 T₁ T₂ → F1 Γ u Θ e T₁ → F1 Γ u Θ e T₂
  /-- `iT_Skip`. -/
  | skip : F1 Γ u Θ e (.later T) → F1 Γ u Θ (.skip e) T
  /-- A **root object**: `iT_Obj_I`, then `iT_ISub` with a subsumption in O⁺.  In its
  definitions its self is unreadable (`u.self`); in the bodies of its functions it is readable
  (`u.lift`); the anchors of its tree are added for both kinds of premise. -/
  | obj {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {l : Label} {d : GDm (s,x)}
      {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)}
      {V : GTy s} :
      Mems s.length (Γ.consSelf (.later T)) u.self u.lift
        (Θ.cons (GTree.anch (.node I ks))) (Θ.cons (GTree.anch (.node I ks)))
        (.cons l d ds) T I ks →
      OSp Γ u Θ 0 (.mu T) V → F1 Γ u Θ (.tv (.obj (.cons l d ds))) V
  /-- Mark (m2), **let**: `iT_All_E` over `iT_All_I_Strong`. -/
  | lett : CtxStrip Γ Γ' → F1 (Γ'.cons T₁) u.lift Θ.lift b T₂.weaken → F1 Γ u Θ e₂ T₁ →
      F1 Γ u Θ (.app (.tv (.abs b)) e₂) T₂
  /-- Mark (m2), **let of a root object**: `iT_All_E` over `iT_All_I_Strong` and `iT_Obj_I`.
  The body has the anchors of the object at the bound variable. -/
  | letobj {s : Sig} {Γ Γ' : GCtx s} {u : Av s} {Θ : GCl s} {l : Label} {d : GDm (s,x)}
      {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)}
      {b : GTm (s,x)} {T₂ : GTy s} :
      Mems s.length (Γ.consSelf (.later T)) u.self u.lift
        (Θ.cons (GTree.anch (.node I ks))) (Θ.cons (GTree.anch (.node I ks)))
        (.cons l d ds) T I ks →
      CtxStrip Γ Γ' →
      F1 (Γ'.cons (.mu T)) u.lift (Θ.cons (GTree.anch (.node I ks))) b T₂.weaken →
      F1 Γ u Θ (.app (.tv (.abs b)) (.tv (.obj (.cons l d ds)))) T₂
/-- **The object discipline**: the definitions of an object, in the scope `t` of its self.
`n` is the level of the root self; `ud`, `ub` are unreadable in the definitions and in the
function bodies; `ΘO` are the anchors of ordinary premises and `ΘJ` those of the bounds of
sealed members.  `I` and `ks` are generated: the sealed members of this list and the sealings
of the objects stored by it. -/
inductive Mems : {t : Sig} → Nat → GCtx t → Av t → Av t → GCl t → GCl t → GDms t → GTy t →
    List (GDecl t) → GTrees t → Type where
  /-- `iD_Nil`: the empty tail. -/
  | nil : Mems n Γ ud ub ΘO ΘJ .nil .top [] .nil
  /-- `iD_Cons` over `iD_Typ_Abs`, the member **sealed** (mark m1): both premises in J. -/
  | sealed : JS n ΘJ Γ 0 L (.later V) → JS n ΘJ Γ 0 (.later V) U →
      Mems n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt A →
      Mems n Γ ud ub ΘO ΘJ (.cons A (.tysyn V) ds) (.and (.rcd (.typ A L U)) T)
        (⟨A, V, L, U⟩ :: I) ks
  /-- `iD_Cons` over `iD_Typ_Abs`, the member **plain** (mark m1): both premises in O. -/
  | plain : OS Γ ud ΘO 0 L (.later V) → OS Γ ud ΘO 0 (.later V) U →
      Mems n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt A →
      Mems n Γ ud ub ΘO ΘJ (.cons A (.tysyn V) ds) (.and (.rcd (.typ A L U)) T) I ks
  /-- A function member: `iD_Val`, `iT_ISub`, `iT_All_I_Strong`.  The body is at `ub`. -/
  | fn : CtxStrip Γ Γ' → F1 (Γ'.cons T₁) ub.lift ΘO.lift e T₂ → OS Γ ud ΘO 0 (.all T₁ T₂) F →
      Mems n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt a →
      Mems n Γ ud ub ΘO ΘJ (.cons a (.fn e) ds) (.and (.rcd (.trm a F)) T) I ks
  /-- A **stored object**: `iD_Val`, `iT_ISub` with a subsumption in O⁺, `iT_Obj_I`.  In its
  own definitions its self is unreadable; in its function bodies it is unreadable when its
  subtree has a sealed member (`keep`); ordinary premises get no anchor at its self; the
  bounds of its sealed members get the anchors of its subtree at its self. -/
  | stored {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {l' : Label}
      {d' : GDm (t,x)} {ds' : GDms (t,x)} {T' : GTy (t,x)} {I' : List (GDecl (t,x))}
      {ks' : GTrees (t,x)} {T'' : GTy t} {ds : GDms t} {T : GTy t} {I : List (GDecl t)}
      {ks : GTrees t} {b : Label} :
      Mems n (Γ.consSelf (.later T')) ud.self (keep (GTree.sealed (.node I' ks')) ub) ΘO.lift
        (ΘJ.cons (GTree.anch (.node I' ks'))) (.cons l' d' ds') T' I' ks' →
      OSp Γ ud ΘO 0 (.mu T') T'' →
      Mems n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt b →
      Mems n Γ ud ub ΘO ΘJ (.cons b (.ob (.cons l' d' ds')) ds) (.and (.rcd (.trm b T'')) T) I
        (ks.cons b (.node I' ks'))
  /-- A path member: `iD_Path`, `iD_Path_Sub`. -/
  | pathm : OP Γ ud ΘO p T₀ 0 → OS Γ ud ΘO 0 T₀ Tx →
      Mems n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt a →
      Mems n Γ ud ub ΘO ΘJ (.cons a (.pt p) ds) (.and (.rcd (.trm a Tx)) T) I ks
end

/-- A **top-level** `F1` derivation: every variable readable, no anchor. -/
abbrev F1top {s : Sig} (Γ : GCtx s) (e : GTm s) (T : GTy s) : Type := F1 Γ Av.none GCl.empty e T

/-! ## Forgetting the marks -/

mutual
def NP.forget {s : Sig} {Γ : GCtx s} {u a : Av s} {Θ : GCl s} {p : Path s} {T : GTy s}
    {i : Nat} : NP Γ u a Θ p T i → GPath Γ p T i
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
def NS.forget {s : Sig} {Γ : GCtx s} {u a : Av s} {Θ : GCl s} {i : Nat} {T₁ T₂ : GTy s} :
    NS Γ u a Θ i T₁ T₂ → GSub Γ i T₁ T₂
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
  | .muMu c => .iMu_Stp_Mu c.forget
  | .all c₁ c₂ => .iAll_Stp_All c₁.forget c₂.forget
  | .fld c => .iFld_Stp_Fld c.forget
  | .typ c₁ c₂ => .iTyp_Stp_Typ c₁.forget c₂.forget
  | .eq h => .iStp_Eq h
def NSp.forget {s : Sig} {Γ : GCtx s} {u a : Av s} {Θ : GCl s} {i : Nat} {T₁ T₂ : GTy s} :
    NSp Γ u a Θ i T₁ T₂ → GSub Γ i T₁ T₂
  | .ofN c => c.forget
  | .trans c₁ c₂ => .iStp_Trans c₁.forget c₂.forget
  | .muStp => .iMu_Stp
  | .stpMu => .iStp_Mu
  | .muMu c => .iMu_Stp_Mu c.forget
end

mutual
def OP.forget {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {p : Path s} {T : GTy s}
    {i : Nat} : OP Γ u Θ p T i → GPath Γ p T i
  | .var _ h => .iP_Var h
  | .leaf _ d => d
  | .fldE d => .iP_Fld_E d.forget
  | .fldI d => .iP_Fld_I d.forget
  | .later d => .iP_Later d.forget
  | .muI d => .iP_Mu_I d.forget
  | .muE d => .iP_Mu_E d.forget
  | .snglTrans d₁ d₂ => .iP_Sngl_Trans d₁.forget d₂.forget
  | .snglE d₁ d₂ => .iP_Sngl_E d₁.forget d₂.forget
  | .isub c d => .iP_ISub c.forget d.forget
def OS.forget {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {i : Nat} {T₁ T₂ : GTy s} :
    OS Γ u Θ i T₁ T₂ → GSub Γ i T₁ T₂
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
  | .muMu c => .iMu_Stp_Mu c.forget
  | .all c₁ c₂ => .iAll_Stp_All c₁.forget c₂.forget
  | .fld c => .iFld_Stp_Fld c.forget
  | .typ c₁ c₂ => .iTyp_Stp_Typ c₁.forget c₂.forget
  | .eq h => .iStp_Eq h
def OSp.forget {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {i : Nat} {T₁ T₂ : GTy s} :
    OSp Γ u Θ i T₁ T₂ → GSub Γ i T₁ T₂
  | .ofO c => c.forget
  | .trans c₁ c₂ => .iStp_Trans c₁.forget c₂.forget
  | .muStp => .iMu_Stp
  | .stpMu => .iStp_Mu
  | .muMu c => .iMu_Stp_Mu c.forget
end

def JS.forget {s : Sig} {n : Nat} {Θ : GCl s} {Γ : GCtx s} {i : Nat} {T₁ T₂ : GTy s} :
    JS n Θ Γ i T₁ T₂ → GSub Γ i T₁ T₂
  | .refl => .iStp_Refl
  | .trans c₁ c₂ => .iStp_Trans c₁.forget c₂.forget
  | .top => .iStp_Top
  | .bot => .iBot_Stp
  | .and1 => .iAnd1_Stp
  | .and2 => .iAnd2_Stp
  | .and c₁ c₂ => .iStp_And c₁.forget c₂.forget
  | .fld c => .iFld_Stp_Fld c.forget
  | .typ c₁ c₂ => .iTyp_Stp_Typ c₁.forget c₂.forget
  | .laterIdx c => .iLater_Idx_Stp c.forget
  | .idxLater c => .iIdx_Later_Stp c.forget
  | .addLater => .iStp_Add_Later
  | .eq h => .iStp_Eq h
  | .low _ d => .iStp_Sel d
  | .up _ _ d => .iSel_Stp d

mutual
/-- **Every `F1` derivation is a transcribed derivation of the same sequent.** -/
def F1.forget {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    F1 Γ u Θ e T → GTyp Γ e T
  | .path d => .iT_Path d.forget
  | .appP d₁ d₂ => .iT_All_E_p d₁.forget d₂.forget
  | .app d₁ d₂ => .iT_All_E d₁.forget d₂.forget
  | .proj d => .iT_Obj_E d.forget
  | .lam h d => .iT_All_I_Strong h d.forget
  | .sub c d => .iT_ISub c.forget d.forget
  | .skip d => .iT_Skip d.forget
  | .obj m c => .iT_ISub c.forget (.iT_Obj_I m.forget)
  | .lett h db d₂ => .iT_All_E (.iT_All_I_Strong h db.forget) d₂.forget
  | .letobj m h db => .iT_All_E (.iT_All_I_Strong h db.forget) (.iT_Obj_I m.forget)
def Mems.forget {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    Mems n Γ ud ub ΘO ΘJ ds T I ks → GDmsTy Γ ds T
  | .nil => .iD_Nil
  | .sealed c₁ c₂ m h => .iD_Cons (.iD_Typ_Abs c₁.forget c₂.forget) m.forget h
  | .plain c₁ c₂ m h => .iD_Cons (.iD_Typ_Abs c₁.forget c₂.forget) m.forget h
  | .fn hs db c m h =>
      .iD_Cons (.iD_Val_fn (.iT_ISub c.forget (.iT_All_I_Strong hs db.forget))) m.forget h
  | .stored m' c m h =>
      .iD_Cons (.iD_Val_ob (.iT_ISub c.forget (.iT_Obj_I m'.forget))) m.forget h
  | .pathm d c m h => .iD_Cons (.iD_Path_Sub c.forget (.iD_Path d.forget)) m.forget h
end

end Coverage

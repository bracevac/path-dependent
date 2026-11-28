import Coverage.Marked

/-!
# The marked fragment with an intersection in class O⁺: `F1a` (GDOT-70, new)

**Definitions and the structural forgetting maps.  No contract is stated or proved here.**

The frozen fragment `F1` of `Coverage/Marked.lean` is not changed.  This module defines a second
family of marked judgments, in the namespace `CovAnd`, called F1∧ in prose:

| frozen | here | change |
|---|---|---|
| `Coverage.OP` | `CovAnd.OPa` | none, but `isub` takes `OSpa` |
| `Coverage.OS` | `CovAnd.OSa` | none, but `selStp`, `stpSel` take `OPa`; the premise of `muMu` is the frozen `Coverage.NS` |
| `Coverage.OSp` | `CovAnd.OSpa` | **one constructor added: `and`**; `ofO`, `muMu` take `OSa` |
| `Coverage.F1` | `CovAnd.F1a` | none, but the premises are in the new families |
| `Coverage.Mems` | `CovAnd.Memsa` | none, but the premises are in the new families |
| `Coverage.F1top` | `CovAnd.F1atop` | none |

The classes N, N⁺ and J (`Coverage.NP`, `NS`, `NSp`, `JS`), `Coverage.keep`, the anchor
environments `GCl`, the sealings `GTree`, the gDOT syntax and the transcribed judgments
`GPath`, `GSub`, `GTyp`, `GDmsTy`, `GDmTy` are the frozen ones: they are used, not redefined.
Class N⁺ has no intersection rule.

**How this file was made.**  The five inductive definitions and their forgetting maps are the
text of `Coverage/Marked.lean` (lines 108-160, 193-279, 324-363, 383-408) with the six names
replaced, and two lines added: the constructor `OSpa.and` and its case in `OSpa.forget`,

```lean
| and : OSpa Γ u Θ i T U₁ → OSpa Γ u Θ i T U₂ → OSpa Γ u Θ i T (.and U₁ U₂)
| .and c₁ c₂ => .iStp_And c₁.forget c₂.forget
```

**Forgetting.**  `OPa.forget`, `OSa.forget`, `OSpa.forget`, `F1a.forget`, `Memsa.forget`: every
derivation of the new families gives a transcribed derivation of the same sequent, at the same
indices.  The added rule forgets to the artifact's `iStp_And`, which is transcribed.
-/

namespace CovAnd

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage

/-! ## Class O and O⁺, with the added rule -/

mutual
/-- Path typing in class O, with `u` unreadable. -/
inductive OPa : {s : Sig} → GCtx s → Av s → GCl s → Path s → GTy s → Nat → Type where
  /-- (O-var): a variable is read only if it is readable. -/
  | var : u x = false → Γ.lookup x = T → OPa Γ u Θ (.var x) T 0
  /-- A leaf (mark m3): an anchor of `Θ`, with any transcribed derivation above it. -/
  | leaf : Θ p A = some (L, U) → GPath Γ p (.rcd (.typ A L U)) i →
      OPa Γ u Θ p (.rcd (.typ A L U)) i
  | fldE : OPa Γ u Θ p (.rcd (.trm l T)) i → OPa Γ u Θ (p.sel l) T i
  | fldI : OPa Γ u Θ (p.sel l) T i → OPa Γ u Θ p (.rcd (.trm l T)) i
  | later : OPa Γ u Θ p (.later T) i → OPa Γ u Θ p T (i + 1)
  | muI : OPa Γ u Θ p (T.substPath p) i → OPa Γ u Θ p (.mu T) i
  | muE : OPa Γ u Θ p (.mu T) i → OPa Γ u Θ p (T.substPath p) i
  | snglTrans : OPa Γ u Θ p (.sngl q) i → OPa Γ u Θ q T i → OPa Γ u Θ p T i
  | snglE : OPa Γ u Θ p (.sngl q) i → OPa Γ u Θ (q.sel l) T i →
      OPa Γ u Θ (p.sel l) (.sngl (q.sel l)) i
  /-- `iP_ISub`, its subtyping premise in O⁺. -/
  | isub : OSpa Γ u Θ i T₁ T₂ → OPa Γ u Θ p T₁ i → OPa Γ u Θ p T₂ i
/-- Subtyping in class O. -/
inductive OSa : {s : Sig} → GCtx s → Av s → GCl s → Nat → GTy s → GTy s → Type where
  | refl : OSa Γ u Θ i T T
  | trans : OSa Γ u Θ i T₁ T₂ → OSa Γ u Θ i T₂ T₃ → OSa Γ u Θ i T₁ T₃
  | laterIdx : OSa Γ u Θ (i + 1) T₁ T₂ → OSa Γ u Θ i (.later T₁) (.later T₂)
  | idxLater : OSa Γ u Θ i (.later T₁) (.later T₂) → OSa Γ u Θ (i + 1) T₁ T₂
  | addLater : OSa Γ u Θ i T (.later T)
  | top : OSa Γ u Θ i T .top
  | bot : OSa Γ u Θ i .bot T
  | and1 : OSa Γ u Θ i (.and T₁ T₂) T₁
  | and2 : OSa Γ u Θ i (.and T₁ T₂) T₂
  | and : OSa Γ u Θ i T U₁ → OSa Γ u Θ i T U₂ → OSa Γ u Θ i T (.and U₁ U₂)
  | selStp : OPa Γ u Θ p (.rcd (.typ l L U)) i → OSa Γ u Θ i (.sel p l) U
  | stpSel : OPa Γ u Θ p (.rcd (.typ l L U)) i → OSa Γ u Θ i L (.sel p l)
  /-- `iMu_Stp_Mu`: the premise is in **N**, avoiding the new self. -/
  | muMu : NS (Γ.consSelf (GTy.laterN i T₁)) u.lift Av.none.self Θ.lift i T₁ T₂ →
      OSa Γ u Θ i (.mu T₁) (.mu T₂)
  /-- `iAll_Stp_All`: the parameter is readable. -/
  | all : OSa Γ u Θ i (.later T₂) (.later T₁) →
      OSa (Γ.cons (GTy.laterN (i + 1) T₂)) u.lift Θ.lift i (.later U₁) (.later U₂) →
      OSa Γ u Θ i (.all T₁ U₁) (.all T₂ U₂)
  | fld : OSa Γ u Θ i T₁ T₂ → OSa Γ u Θ i (.rcd (.trm l T₁)) (.rcd (.trm l T₂))
  | typ : OSa Γ u Θ i L₂ L₁ → OSa Γ u Θ i U₁ U₂ →
      OSa Γ u Θ i (.rcd (.typ l L₁ U₁)) (.rcd (.typ l L₂ U₂))
  | eq : GEq T₁ T₂ → OSa Γ u Θ i T₁ T₂
/-- Class O⁺: a subsumption at a path or at an object. -/
inductive OSpa : {s : Sig} → GCtx s → Av s → GCl s → Nat → GTy s → GTy s → Type where
  | ofO : OSa Γ u Θ i T₁ T₂ → OSpa Γ u Θ i T₁ T₂
  | trans : OSpa Γ u Θ i T₁ T₂ → OSpa Γ u Θ i T₂ T₃ → OSpa Γ u Θ i T₁ T₃
  | muStp : OSpa Γ u Θ i (.mu T.weaken) T
  | stpMu : OSpa Γ u Θ i T (.mu T.weaken)
  /-- `iMu_Stp_Mu` marked (m4): **the self is readable**. -/
  | muMu : OSa (Γ.consSelf (GTy.laterN i T₁)) u.lift Θ.lift i T₁ T₂ →
      OSpa Γ u Θ i (.mu T₁) (.mu T₂)
  /-- **The added rule** (GDOT-70): `iStp_And` in class O⁺.  The two premises have the same
  context, unreadable set, anchors, index and source type. -/
  | and : OSpa Γ u Θ i T U₁ → OSpa Γ u Θ i T U₂ → OSpa Γ u Θ i T (.and U₁ U₂)
end

/-! ## Terms and objects -/

mutual
/-- **The marked term judgment `F1a`**, at `(Γ, u, Θ)`. -/
inductive F1a : {s : Sig} → GCtx s → Av s → GCl s → GTm s → GTy s → Type where
  /-- `iT_Path`. -/
  | path : OPa Γ u Θ p T 0 → F1a Γ u Θ (path2tm p) T
  /-- `iT_All_E_p`. -/
  | appP : F1a Γ u Θ e₁ (.all T₁ T₂) → OPa Γ u Θ p₂ T₁ 0 →
      F1a Γ u Θ (.app e₁ (path2tm p₂)) (T₂.substPath p₂)
  /-- `iT_All_E`. -/
  | app : F1a Γ u Θ e₁ (.all T₁ T₂.weaken) → F1a Γ u Θ e₂ T₁ → F1a Γ u Θ (.app e₁ e₂) T₂
  /-- `iT_Obj_E`. -/
  | proj : F1a Γ u Θ e (.rcd (.trm l T)) → F1a Γ u Θ (.proj e l) T
  /-- `iT_All_I_Strong`. -/
  | lam : CtxStrip Γ Γ' → F1a (Γ'.cons T₁) u.lift Θ.lift e T₂ →
      F1a Γ u Θ (.tv (.abs e)) (.all T₁ T₂)
  /-- `iT_ISub`. -/
  | sub : OSa Γ u Θ 0 T₁ T₂ → F1a Γ u Θ e T₁ → F1a Γ u Θ e T₂
  /-- `iT_Skip`. -/
  | skip : F1a Γ u Θ e (.later T) → F1a Γ u Θ (.skip e) T
  /-- A **root object**: `iT_Obj_I`, then `iT_ISub` with a subsumption in O⁺.  In its
  definitions its self is unreadable (`u.self`); in the bodies of its functions it is readable
  (`u.lift`); the anchors of its tree are added for both kinds of premise. -/
  | obj {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {l : Label} {d : GDm (s,x)}
      {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)}
      {V : GTy s} :
      Memsa s.length (Γ.consSelf (.later T)) u.self u.lift
        (Θ.cons (GTree.anch (.node I ks))) (Θ.cons (GTree.anch (.node I ks)))
        (.cons l d ds) T I ks →
      OSpa Γ u Θ 0 (.mu T) V → F1a Γ u Θ (.tv (.obj (.cons l d ds))) V
  /-- Mark (m2), **let**: `iT_All_E` over `iT_All_I_Strong`. -/
  | lett : CtxStrip Γ Γ' → F1a (Γ'.cons T₁) u.lift Θ.lift b T₂.weaken → F1a Γ u Θ e₂ T₁ →
      F1a Γ u Θ (.app (.tv (.abs b)) e₂) T₂
  /-- Mark (m2), **let of a root object**: `iT_All_E` over `iT_All_I_Strong` and `iT_Obj_I`.
  The body has the anchors of the object at the bound variable. -/
  | letobj {s : Sig} {Γ Γ' : GCtx s} {u : Av s} {Θ : GCl s} {l : Label} {d : GDm (s,x)}
      {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))} {ks : GTrees (s,x)}
      {b : GTm (s,x)} {T₂ : GTy s} :
      Memsa s.length (Γ.consSelf (.later T)) u.self u.lift
        (Θ.cons (GTree.anch (.node I ks))) (Θ.cons (GTree.anch (.node I ks)))
        (.cons l d ds) T I ks →
      CtxStrip Γ Γ' →
      F1a (Γ'.cons (.mu T)) u.lift (Θ.cons (GTree.anch (.node I ks))) b T₂.weaken →
      F1a Γ u Θ (.app (.tv (.abs b)) (.tv (.obj (.cons l d ds)))) T₂
/-- **The object discipline**: the definitions of an object, in the scope `t` of its self.
`n` is the level of the root self; `ud`, `ub` are unreadable in the definitions and in the
function bodies; `ΘO` are the anchors of ordinary premises and `ΘJ` those of the bounds of
sealed members.  `I` and `ks` are generated: the sealed members of this list and the sealings
of the objects stored by it. -/
inductive Memsa : {t : Sig} → Nat → GCtx t → Av t → Av t → GCl t → GCl t → GDms t → GTy t →
    List (GDecl t) → GTrees t → Type where
  /-- `iD_Nil`: the empty tail. -/
  | nil : Memsa n Γ ud ub ΘO ΘJ .nil .top [] .nil
  /-- `iD_Cons` over `iD_Typ_Abs`, the member **sealed** (mark m1): both premises in J. -/
  | sealed : JS n ΘJ Γ 0 L (.later V) → JS n ΘJ Γ 0 (.later V) U →
      Memsa n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt A →
      Memsa n Γ ud ub ΘO ΘJ (.cons A (.tysyn V) ds) (.and (.rcd (.typ A L U)) T)
        (⟨A, V, L, U⟩ :: I) ks
  /-- `iD_Cons` over `iD_Typ_Abs`, the member **plain** (mark m1): both premises in O. -/
  | plain : OSa Γ ud ΘO 0 L (.later V) → OSa Γ ud ΘO 0 (.later V) U →
      Memsa n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt A →
      Memsa n Γ ud ub ΘO ΘJ (.cons A (.tysyn V) ds) (.and (.rcd (.typ A L U)) T) I ks
  /-- A function member: `iD_Val`, `iT_ISub`, `iT_All_I_Strong`.  The body is at `ub`. -/
  | fn : CtxStrip Γ Γ' → F1a (Γ'.cons T₁) ub.lift ΘO.lift e T₂ → OSa Γ ud ΘO 0 (.all T₁ T₂) F →
      Memsa n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt a →
      Memsa n Γ ud ub ΘO ΘJ (.cons a (.fn e) ds) (.and (.rcd (.trm a F)) T) I ks
  /-- A **stored object**: `iD_Val`, `iT_ISub` with a subsumption in O⁺, `iT_Obj_I`.  In its
  own definitions its self is unreadable; in its function bodies it is unreadable when its
  subtree has a sealed member (`keep`); ordinary premises get no anchor at its self; the
  bounds of its sealed members get the anchors of its subtree at its self. -/
  | stored {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {l' : Label}
      {d' : GDm (t,x)} {ds' : GDms (t,x)} {T' : GTy (t,x)} {I' : List (GDecl (t,x))}
      {ks' : GTrees (t,x)} {T'' : GTy t} {ds : GDms t} {T : GTy t} {I : List (GDecl t)}
      {ks : GTrees t} {b : Label} :
      Memsa n (Γ.consSelf (.later T')) ud.self (keep (GTree.sealed (.node I' ks')) ub) ΘO.lift
        (ΘJ.cons (GTree.anch (.node I' ks'))) (.cons l' d' ds') T' I' ks' →
      OSpa Γ ud ΘO 0 (.mu T') T'' →
      Memsa n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt b →
      Memsa n Γ ud ub ΘO ΘJ (.cons b (.ob (.cons l' d' ds')) ds) (.and (.rcd (.trm b T'')) T) I
        (ks.cons b (.node I' ks'))
  /-- A path member: `iD_Path`, `iD_Path_Sub`. -/
  | pathm : OPa Γ ud ΘO p T₀ 0 → OSa Γ ud ΘO 0 T₀ Tx →
      Memsa n Γ ud ub ΘO ΘJ ds T I ks → ds.hasnt a →
      Memsa n Γ ud ub ΘO ΘJ (.cons a (.pt p) ds) (.and (.rcd (.trm a Tx)) T) I ks
end

/-- A **top-level** `F1a` derivation: every variable readable, no anchor. -/
abbrev F1atop {s : Sig} (Γ : GCtx s) (e : GTm s) (T : GTy s) : Type := F1a Γ Av.none GCl.empty e T

/-! ## Forgetting the marks -/

mutual
def OPa.forget {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {p : Path s} {T : GTy s}
    {i : Nat} : OPa Γ u Θ p T i → GPath Γ p T i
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
def OSa.forget {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {i : Nat} {T₁ T₂ : GTy s} :
    OSa Γ u Θ i T₁ T₂ → GSub Γ i T₁ T₂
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
def OSpa.forget {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {i : Nat} {T₁ T₂ : GTy s} :
    OSpa Γ u Θ i T₁ T₂ → GSub Γ i T₁ T₂
  | .ofO c => c.forget
  | .trans c₁ c₂ => .iStp_Trans c₁.forget c₂.forget
  | .muStp => .iMu_Stp
  | .stpMu => .iStp_Mu
  | .muMu c => .iMu_Stp_Mu c.forget
  | .and c₁ c₂ => .iStp_And c₁.forget c₂.forget
end

mutual
/-- **Every `F1a` derivation is a transcribed derivation of the same sequent.** -/
def F1a.forget {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    F1a Γ u Θ e T → GTyp Γ e T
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
def Memsa.forget {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    Memsa n Γ ud ub ΘO ΘJ ds T I ks → GDmsTy Γ ds T
  | .nil => .iD_Nil
  | .sealed c₁ c₂ m h => .iD_Cons (.iD_Typ_Abs c₁.forget c₂.forget) m.forget h
  | .plain c₁ c₂ m h => .iD_Cons (.iD_Typ_Abs c₁.forget c₂.forget) m.forget h
  | .fn hs db c m h =>
      .iD_Cons (.iD_Val_fn (.iT_ISub c.forget (.iT_All_I_Strong hs db.forget))) m.forget h
  | .stored m' c m h =>
      .iD_Cons (.iD_Val_ob (.iT_ISub c.forget (.iT_Obj_I m'.forget))) m.forget h
  | .pathm d c m h => .iD_Cons (.iD_Path_Sub c.forget (.iD_Path d.forget)) m.forget h
end

end CovAnd

import Coverage.Syntax

/-!
# The transcribed gDOT judgments (GDOT-67, new)

Definitions only.  The 42 rules of `coverage-contract.md` 2.3, each from the constructor of the
same name of the pinned artifact (`theories/Dot/typing/subtyping.v`, `typing.v`, revision
`203d45ea4be590e9dfca84ed83374494af0a3db4`), on the syntax of `Coverage/Syntax.lean`.  The
judgments are `Type`-valued: a derivation is data.  The artifact's are in `Prop`.

| judgment | artifact | rules here |
|---|---|---|
| `GPath Γ p T i` | `path_typed`, `Γ t⊢ₚ p : T, i` | 9 of 13 |
| `GSub Γ i T₁ T₂` | `subtype`, `Γ t⊢ₜ T1 <:[i] T2` | 19 of 32 |
| `GTyp Γ e T` | `typed`, `Γ t⊢ₜ e : T` | 8 of 11 |
| `GDmsTy Γ ds T` | `dms_typed`, `Γ t⊢ds ds : T` | 2 of 2 |
| `GDmTy Γ l d T` | `dm_typed`, `Γ t⊢{ l := d } : T` | 4 of 5 |

**The dictionary** (contract 2.2).  `shift T` is `T.weaken`; `T .Tp[ p /]` is `T.substPath p`;
`iterate TLater i T` is `GTy.laterN i T`; `shift T :: Γ` is `Γ.cons T` and `T :: Γ` is
`Γ.consSelf T`, so `Γ |L T` is `Γ.consSelf (.later T)`; `⊢G Γ >>▷* Γ'` is the accepted
`RuleAudit.CtxStrip`; `|- T1 == T2` is `GEq`; the side conditions `is_unstamped_ty'` and
`nclosed` are scoping and have no premise.  A raw type member is `.rcd (.typ l L U)`; the
paper's `{l >: L <: U}` is `GDec.typL`, the same constructor at `.later L`, `.later U`.

**Split constructors.**  The artifact's `iD_Val` (`typing.v:91-93`) is stated for `dpt (pv v)`.
Here it is three constructors, one for each form of the value: `iD_Val_fn`, `iD_Val_ob`,
`iD_Val_var`.  `iD_Path_Sub` (`typing.v:100-103`) is stated for `dpt p` with any `p`; here it
is one constructor for any definition at a value-member type, which a type definition does not
have.  Not transcribed (21 constructors): `iP_Nat_I`, `iP_Bool_I`, `iP_Sngl_Refl`,
`iP_Sngl_Inv`; `iStp_Or1`, `iStp_Or2`, `iOr_Stp`, `iSngl_pq_Stp`, `iSngl_Stp_Sym`,
`iSngl_Stp_Self`, `iAnd_All_1_Stp_Distr`, `iAnd_All_2_Stp_Distr`, `iAnd_Fld_Stp_Distr`,
`iAnd_Typ_Stp_Distr`, `iOr_Fld_Stp_Distr`, `iDistr_And_Or_Stp`, `iStp_Skolem_P`; `iT_Un`,
`iT_Bin`, `iT_If`; `iD_Val_New`.
-/

namespace Coverage

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit

mutual
/-- `Γ t⊢ₚ p : T, i` (`subtyping.v:15-63`). -/
inductive GPath : {s : Sig} → GCtx s → Path s → GTy s → Nat → Type where
  /-- `subtyping.v:16-19`. -/
  | iP_Var {s : Sig} {Γ : GCtx s} {x : BVar s .var} {T : GTy s} :
      Γ.lookup x = T → GPath Γ (.var x) T 0
  /-- `subtyping.v:24-26`. -/
  | iP_Fld_E {s : Sig} {Γ : GCtx s} {p : Path s} {T : GTy s} {i : Nat} {l : Label} :
      GPath Γ p (.rcd (.trm l T)) i → GPath Γ (p.sel l) T i
  /-- `subtyping.v:27-31`. -/
  | iP_ISub {s : Sig} {Γ : GCtx s} {p : Path s} {T₁ T₂ : GTy s} {i : Nat} :
      GSub Γ i T₁ T₂ → GPath Γ p T₁ i → GPath Γ p T₂ i
  /-- `subtyping.v:32-35`. -/
  | iP_Later {s : Sig} {Γ : GCtx s} {p : Path s} {T : GTy s} {i : Nat} :
      GPath Γ p (.later T) i → GPath Γ p T (i + 1)
  /-- `subtyping.v:36-39`. -/
  | iP_Mu_I {s : Sig} {Γ : GCtx s} {p : Path s} {T : GTy (s,x)} {i : Nat} :
      GPath Γ p (T.substPath p) i → GPath Γ p (.mu T) i
  /-- `subtyping.v:40-43`. -/
  | iP_Mu_E {s : Sig} {Γ : GCtx s} {p : Path s} {T : GTy (s,x)} {i : Nat} :
      GPath Γ p (.mu T) i → GPath Γ p (T.substPath p) i
  /-- `subtyping.v:44-47`. -/
  | iP_Fld_I {s : Sig} {Γ : GCtx s} {p : Path s} {T : GTy s} {i : Nat} {l : Label} :
      GPath Γ (p.sel l) T i → GPath Γ p (.rcd (.trm l T)) i
  /-- `subtyping.v:55-58`. -/
  | iP_Sngl_Trans {s : Sig} {Γ : GCtx s} {p q : Path s} {T : GTy s} {i : Nat} :
      GPath Γ p (.sngl q) i → GPath Γ q T i → GPath Γ p T i
  /-- `subtyping.v:59-62`. -/
  | iP_Sngl_E {s : Sig} {Γ : GCtx s} {p q : Path s} {T : GTy s} {l : Label} {i : Nat} :
      GPath Γ p (.sngl q) i → GPath Γ (q.sel l) T i → GPath Γ (p.sel l) (.sngl (q.sel l)) i
/-- `Γ t⊢ₜ T1 <:[i] T2` (`subtyping.v:64-189`). -/
inductive GSub : {s : Sig} → GCtx s → Nat → GTy s → GTy s → Type where
  /-- `subtyping.v:65-66`. -/
  | iStp_Refl {s : Sig} {Γ : GCtx s} {i : Nat} {T : GTy s} : GSub Γ i T T
  /-- `subtyping.v:67-70`. -/
  | iStp_Trans {s : Sig} {Γ : GCtx s} {i : Nat} {T₁ T₂ T₃ : GTy s} :
      GSub Γ i T₁ T₂ → GSub Γ i T₂ T₃ → GSub Γ i T₁ T₃
  /-- `subtyping.v:71-73`. -/
  | iLater_Idx_Stp {s : Sig} {Γ : GCtx s} {i : Nat} {T₁ T₂ : GTy s} :
      GSub Γ (i + 1) T₁ T₂ → GSub Γ i (.later T₁) (.later T₂)
  /-- `subtyping.v:74-76`. -/
  | iIdx_Later_Stp {s : Sig} {Γ : GCtx s} {i : Nat} {T₁ T₂ : GTy s} :
      GSub Γ i (.later T₁) (.later T₂) → GSub Γ (i + 1) T₁ T₂
  /-- `subtyping.v:79-80`. -/
  | iStp_Add_Later {s : Sig} {Γ : GCtx s} {i : Nat} {T : GTy s} : GSub Γ i T (.later T)
  /-- `subtyping.v:83-84`. -/
  | iStp_Top {s : Sig} {Γ : GCtx s} {i : Nat} {T : GTy s} : GSub Γ i T .top
  /-- `subtyping.v:85-86`. -/
  | iBot_Stp {s : Sig} {Γ : GCtx s} {i : Nat} {T : GTy s} : GSub Γ i .bot T
  /-- `subtyping.v:87-88`. -/
  | iAnd1_Stp {s : Sig} {Γ : GCtx s} {i : Nat} {T₁ T₂ : GTy s} : GSub Γ i (.and T₁ T₂) T₁
  /-- `subtyping.v:89-90`. -/
  | iAnd2_Stp {s : Sig} {Γ : GCtx s} {i : Nat} {T₁ T₂ : GTy s} : GSub Γ i (.and T₁ T₂) T₂
  /-- `subtyping.v:91-94`. -/
  | iStp_And {s : Sig} {Γ : GCtx s} {i : Nat} {T U₁ U₂ : GTy s} :
      GSub Γ i T U₁ → GSub Γ i T U₂ → GSub Γ i T (.and U₁ U₂)
  /-- `subtyping.v:105-107`. -/
  | iSel_Stp {s : Sig} {Γ : GCtx s} {i : Nat} {p : Path s} {l : Label} {L U : GTy s} :
      GPath Γ p (.rcd (.typ l L U)) i → GSub Γ i (.sel p l) U
  /-- `subtyping.v:108-110`. -/
  | iStp_Sel {s : Sig} {Γ : GCtx s} {i : Nat} {p : Path s} {l : Label} {L U : GTy s} :
      GPath Γ p (.rcd (.typ l L U)) i → GSub Γ i L (.sel p l)
  /-- `subtyping.v:125-127`.  The self of the recursive type enters at `▷ⁱ T₁`. -/
  | iMu_Stp_Mu {s : Sig} {Γ : GCtx s} {i : Nat} {T₁ T₂ : GTy (s,x)} :
      GSub (Γ.consSelf (GTy.laterN i T₁)) i T₁ T₂ → GSub Γ i (.mu T₁) (.mu T₂)
  /-- `subtyping.v:128-129`. -/
  | iMu_Stp {s : Sig} {Γ : GCtx s} {i : Nat} {T : GTy s} : GSub Γ i (.mu T.weaken) T
  /-- `subtyping.v:130-131`. -/
  | iStp_Mu {s : Sig} {Γ : GCtx s} {i : Nat} {T : GTy s} : GSub Γ i T (.mu T.weaken)
  /-- `subtyping.v:134-137`.  The parameter enters at `▷ⁱ⁺¹ T₂`. -/
  | iAll_Stp_All {s : Sig} {Γ : GCtx s} {i : Nat} {T₁ T₂ : GTy s} {U₁ U₂ : GTy (s,x)} :
      GSub Γ i (.later T₂) (.later T₁) →
      GSub (Γ.cons (GTy.laterN (i + 1) T₂)) i (.later U₁) (.later U₂) →
      GSub Γ i (.all T₁ U₁) (.all T₂ U₂)
  /-- `subtyping.v:138-140`. -/
  | iFld_Stp_Fld {s : Sig} {Γ : GCtx s} {i : Nat} {l : Label} {T₁ T₂ : GTy s} :
      GSub Γ i T₁ T₂ → GSub Γ i (.rcd (.trm l T₁)) (.rcd (.trm l T₂))
  /-- `subtyping.v:141-144`. -/
  | iTyp_Stp_Typ {s : Sig} {Γ : GCtx s} {i : Nat} {l : Label} {L₁ L₂ U₁ U₂ : GTy s} :
      GSub Γ i L₂ L₁ → GSub Γ i U₁ U₂ →
      GSub Γ i (.rcd (.typ l L₁ U₁)) (.rcd (.typ l L₂ U₂))
  /-- `subtyping.v:177-179`. -/
  | iStp_Eq {s : Sig} {Γ : GCtx s} {i : Nat} {T₁ T₂ : GTy s} : GEq T₁ T₂ → GSub Γ i T₁ T₂
end

mutual
/-- `Γ t⊢ₜ e : T` (`typing.v:17-74`). -/
inductive GTyp : {s : Sig} → GCtx s → GTm s → GTy s → Type where
  /-- `typing.v:20-25`. -/
  | iT_All_E_p {s : Sig} {Γ : GCtx s} {e₁ : GTm s} {p₂ : Path s} {T₁ : GTy s}
      {T₂ : GTy (s,x)} :
      GTyp Γ e₁ (.all T₁ T₂) → GPath Γ p₂ T₁ 0 →
      GTyp Γ (.app e₁ (path2tm p₂)) (T₂.substPath p₂)
  /-- `typing.v:27-30`. -/
  | iT_All_E {s : Sig} {Γ : GCtx s} {e₁ e₂ : GTm s} {T₁ T₂ : GTy s} :
      GTyp Γ e₁ (.all T₁ T₂.weaken) → GTyp Γ e₂ T₁ → GTyp Γ (.app e₁ e₂) T₂
  /-- `typing.v:31-34`. -/
  | iT_Obj_E {s : Sig} {Γ : GCtx s} {e : GTm s} {T : GTy s} {l : Label} :
      GTyp Γ e (.rcd (.trm l T)) → GTyp Γ (.proj e l) T
  /-- `typing.v:36-41`. -/
  | iT_All_I_Strong {s : Sig} {Γ Γ' : GCtx s} {e : GTm (s,x)} {T₁ : GTy s} {T₂ : GTy (s,x)} :
      CtxStrip Γ Γ' → GTyp (Γ'.cons T₁) e T₂ → GTyp Γ (.tv (.abs e)) (.all T₁ T₂)
  /-- `typing.v:42-45`. -/
  | iT_Obj_I {s : Sig} {Γ : GCtx s} {ds : GDms (s,x)} {T : GTy (s,x)} :
      GDmsTy (Γ.consSelf (.later T)) ds T → GTyp Γ (.tv (.obj ds)) (.mu T)
  /-- `typing.v:48-51`. -/
  | iT_ISub {s : Sig} {Γ : GCtx s} {e : GTm s} {T₁ T₂ : GTy s} :
      GSub Γ 0 T₁ T₂ → GTyp Γ e T₁ → GTyp Γ e T₂
  /-- `typing.v:52-55`. -/
  | iT_Skip {s : Sig} {Γ : GCtx s} {e : GTm s} {T : GTy s} :
      GTyp Γ e (.later T) → GTyp Γ (.skip e) T
  /-- `typing.v:56-59`. -/
  | iT_Path {s : Sig} {Γ : GCtx s} {p : Path s} {T : GTy s} :
      GPath Γ p T 0 → GTyp Γ (path2tm p) T
/-- `Γ t⊢ds ds : T` (`typing.v:75-84`). -/
inductive GDmsTy : {s : Sig} → GCtx s → GDms s → GTy s → Type where
  /-- `typing.v:76`. -/
  | iD_Nil {s : Sig} {Γ : GCtx s} : GDmsTy Γ .nil .top
  /-- `typing.v:78-83`. -/
  | iD_Cons {s : Sig} {Γ : GCtx s} {l : Label} {d : GDm s} {ds : GDms s} {T₁ T₂ : GTy s} :
      GDmTy Γ l d T₁ → GDmsTy Γ ds T₂ → ds.hasnt l → GDmsTy Γ (.cons l d ds) (.and T₁ T₂)
/-- `Γ t⊢{ l := d } : T` (`typing.v:85-104`). -/
inductive GDmTy : {s : Sig} → GCtx s → Label → GDm s → GTy s → Type where
  /-- `typing.v:86-90`. -/
  | iD_Typ_Abs {s : Sig} {Γ : GCtx s} {l : Label} {T L U : GTy s} :
      GSub Γ 0 L (.later T) → GSub Γ 0 (.later T) U → GDmTy Γ l (.tysyn T) (.rcd (.typ l L U))
  /-- `typing.v:91-93`, at a function. -/
  | iD_Val_fn {s : Sig} {Γ : GCtx s} {l : Label} {e : GTm (s,x)} {T : GTy s} :
      GTyp Γ (.tv (.abs e)) T → GDmTy Γ l (.fn e) (.rcd (.trm l T))
  /-- `typing.v:91-93`, at an object. -/
  | iD_Val_ob {s : Sig} {Γ : GCtx s} {l : Label} {ds : GDms (s,x)} {T : GTy s} :
      GTyp Γ (.tv (.obj ds)) T → GDmTy Γ l (.ob ds) (.rcd (.trm l T))
  /-- `typing.v:91-93`, at a variable. -/
  | iD_Val_var {s : Sig} {Γ : GCtx s} {l : Label} {x : BVar s .var} {T : GTy s} :
      GTyp Γ (.tv (.var x)) T → GDmTy Γ l (.pt (.var x)) (.rcd (.trm l T))
  /-- `typing.v:94-96`. -/
  | iD_Path {s : Sig} {Γ : GCtx s} {l : Label} {p : Path s} {T : GTy s} :
      GPath Γ p T 0 → GDmTy Γ l (.pt p) (.rcd (.trm l T))
  /-- `typing.v:100-103`. -/
  | iD_Path_Sub {s : Sig} {Γ : GCtx s} {l : Label} {d : GDm s} {T₁ T₂ : GTy s} :
      GSub Γ 0 T₁ T₂ → GDmTy Γ l d (.rcd (.trm l T₁)) → GDmTy Γ l d (.rcd (.trm l T₂))
end

end Coverage

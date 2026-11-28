import CovAnd.Image

/-!
# The frozen fragment in the extended one (GDOT-70, new)

Structural maps, complete.  **No general coverage contract is proved here.**

* `incOP`, `incOS`, `incOSp`, `incF1`, `incMems`: every derivation of a frozen marked family is
  a derivation of the new family **at the same indices**: the same context, unreadable sets,
  anchors, term or definition list, type, generated sealed members and sealings.  Constructor by
  constructor; a premise in class N or J is kept as it is.  No premise is added.
* `incF1_img`: **the image of the transported derivation is the image of the given one**,
  exactly.  `incMems_img`: the same for the precise declarations and the definitions of an
  object, hence for its precise type and its literal (`incMems_prec`, `incMems_lit`).
* `incOP_forget`, `incOS_forget`, `incOSp_forget`, `incF1_forget`, `incMems_forget`: **the
  transported derivation forgets to the same transcribed derivation** as the given one.
-/

namespace CovAnd

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage

/-! ## The transport -/

mutual
def incOP {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {p : Path s} {T : GTy s} {i : Nat} :
    OP Γ u Θ p T i → OPa Γ u Θ p T i
  | .var hu h => .var hu h
  | .leaf hΘ d => .leaf hΘ d
  | .fldE d => .fldE (incOP d)
  | .fldI d => .fldI (incOP d)
  | .later d => .later (incOP d)
  | .muI d => .muI (incOP d)
  | .muE d => .muE (incOP d)
  | .snglTrans d₁ d₂ => .snglTrans (incOP d₁) (incOP d₂)
  | .snglE d₁ d₂ => .snglE (incOP d₁) (incOP d₂)
  | .isub c d => .isub (incOSp c) (incOP d)
def incOS {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {i : Nat} {T₁ T₂ : GTy s} :
    OS Γ u Θ i T₁ T₂ → OSa Γ u Θ i T₁ T₂
  | .refl => .refl
  | .trans c₁ c₂ => .trans (incOS c₁) (incOS c₂)
  | .laterIdx c => .laterIdx (incOS c)
  | .idxLater c => .idxLater (incOS c)
  | .addLater => .addLater
  | .top => .top
  | .bot => .bot
  | .and1 => .and1
  | .and2 => .and2
  | .and c₁ c₂ => .and (incOS c₁) (incOS c₂)
  | .selStp d => .selStp (incOP d)
  | .stpSel d => .stpSel (incOP d)
  | .muMu c => .muMu c
  | .all c₁ c₂ => .all (incOS c₁) (incOS c₂)
  | .fld c => .fld (incOS c)
  | .typ c₁ c₂ => .typ (incOS c₁) (incOS c₂)
  | .eq h => .eq h
def incOSp {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {i : Nat} {T₁ T₂ : GTy s} :
    OSp Γ u Θ i T₁ T₂ → OSpa Γ u Θ i T₁ T₂
  | .ofO c => .ofO (incOS c)
  | .trans c₁ c₂ => .trans (incOSp c₁) (incOSp c₂)
  | .muStp => .muStp
  | .stpMu => .stpMu
  | .muMu c => .muMu (incOS c)
end

mutual
def incF1 {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    F1 Γ u Θ e T → F1a Γ u Θ e T
  | .path d => .path (incOP d)
  | .appP d₁ d₂ => .appP (incF1 d₁) (incOP d₂)
  | .app d₁ d₂ => .app (incF1 d₁) (incF1 d₂)
  | .proj d => .proj (incF1 d)
  | .lam h d => .lam h (incF1 d)
  | .sub c d => .sub (incOS c) (incF1 d)
  | .skip d => .skip (incF1 d)
  | .obj m c => .obj (incMems m) (incOSp c)
  | .lett h db d₂ => .lett h (incF1 db) (incF1 d₂)
  | .letobj m h db => .letobj (incMems m) h (incF1 db)
def incMems {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    Mems n Γ ud ub ΘO ΘJ ds T I ks → Memsa n Γ ud ub ΘO ΘJ ds T I ks
  | .nil => .nil
  | .sealed c₁ c₂ m h => .sealed c₁ c₂ (incMems m) h
  | .plain c₁ c₂ m h => .plain (incOS c₁) (incOS c₂) (incMems m) h
  | .fn hs db c m h => .fn hs (incF1 db) (incOS c) (incMems m) h
  | .stored m' c m h => .stored (incMems m') (incOSp c) (incMems m) h
  | .pathm d c m h => .pathm (incOP d) (incOS c) (incMems m) h
end

/-! ## The image is kept -/

mutual
/-- **The image of the transported derivation is the image of the given one.** -/
theorem incF1_img {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    (D : F1 Γ u Θ e T) → (incF1 D).img = D.img
  | .path _ => rfl
  | .appP (p₂ := p₂) d₁ _ => congrArg (fun t => App t (.path p₂)) (incF1_img d₁)
  | .app d₁ d₂ => by
      show App (incF1 d₁).img (incF1 d₂).img = App d₁.img d₂.img
      rw [incF1_img d₁, incF1_img d₂]
  | .proj (l := l) d => congrArg (fun t => Proj t l) (incF1_img d)
  | .lam (T₁ := T₁) _ d => congrArg (fun t => Tm.val (.lam T₁.erase t)) (incF1_img d)
  | .sub _ d => incF1_img d
  | .skip d => incF1_img d
  | .obj m _ => by
      show Tm.val (.new (andL (incMems m).decs) (toDefs (incMems m).defs))
        = Tm.val (.new (andL m.decs) (toDefs m.defs))
      rw [(incMems_img m).1, (incMems_img m).2]
  | .lett _ db d₂ => by
      show Tm.lett (incF1 d₂).img (incF1 db).img = Tm.lett d₂.img db.img
      rw [incF1_img d₂, incF1_img db]
  | .letobj m _ db => by
      show Tm.lett (.val (.new (andL (incMems m).decs) (toDefs (incMems m).defs))) (incF1 db).img
        = Tm.lett (.val (.new (andL m.decs) (toDefs m.defs))) db.img
      rw [(incMems_img m).1, (incMems_img m).2, incF1_img db]
/-- The precise declarations and the definitions of the transported object are those of the
given one. -/
theorem incMems_img {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) →
      (incMems m).decs = m.decs ∧ (incMems m).defs = m.defs
  | .nil => ⟨rfl, rfl⟩
  | .sealed (A := A) (V := V) _ _ m _ =>
      ⟨congrArg (List.cons (Dec.typ A V.erase V.erase)) (incMems_img m).1,
        congrArg (List.cons (Def.typ A V.erase)) (incMems_img m).2⟩
  | .plain (A := A) (V := V) _ _ m _ =>
      ⟨congrArg (List.cons (Dec.typ A V.erase V.erase)) (incMems_img m).1,
        congrArg (List.cons (Def.typ A V.erase)) (incMems_img m).2⟩
  | .fn (a := a) (T₁ := T₁) (T₂ := T₂) _ db _ m _ =>
      ⟨congrArg (List.cons (Dec.trm a (.all T₁.erase T₂.erase))) (incMems_img m).1, by
        show Def.trm a (.defv (.lam T₁.erase (incF1 db).img)) :: (incMems m).defs
          = Def.trm a (.defv (.lam T₁.erase db.img)) :: m.defs
        rw [incF1_img db, (incMems_img m).2]⟩
  | .stored (b := b) m' _ m _ =>
      ⟨by
        show Dec.trm b (.mu (andL (incMems m').decs)) :: (incMems m).decs
          = Dec.trm b (.mu (andL m'.decs)) :: m.decs
        rw [(incMems_img m').1, (incMems_img m).1], by
        show Def.trm b (.defv (.new (andL (incMems m').decs) (toDefs (incMems m').defs)))
            :: (incMems m).defs
          = Def.trm b (.defv (.new (andL m'.decs) (toDefs m'.defs))) :: m.defs
        rw [(incMems_img m').1, (incMems_img m').2, (incMems_img m).2]⟩
  | .pathm (a := a) (p := p) _ _ m _ =>
      ⟨congrArg (List.cons (Dec.trm a (.sngl p))) (incMems_img m).1,
        congrArg (List.cons (Def.trm a (.defp p))) (incMems_img m).2⟩
end

section
variable {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
  {T : GTy t} {I : List (GDecl t)} {ks : GTrees t}

theorem incMems_decs (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) : (incMems m).decs = m.decs :=
  (incMems_img m).1

theorem incMems_defs (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) : (incMems m).defs = m.defs :=
  (incMems_img m).2

/-- The precise type of the transported object. -/
theorem incMems_prec (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) : (incMems m).prec = m.prec :=
  congrArg andL (incMems_decs m)

end

/-- The literal of the transported object. -/
theorem incMems_lit {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)}
    {ΘO ΘJ : GCl (s,x)} {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))}
    {ks : GTrees (s,x)} (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) : (incMems m).lit = m.lit := by
  show Val.new (andL (incMems m).decs) (toDefs (incMems m).defs)
    = Val.new (andL m.decs) (toDefs m.defs)
  rw [incMems_decs m, incMems_defs m]

/-- The sealing of the transported object. -/
theorem incMems_tree {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)}
    {ΘO ΘJ : GCl (s,x)} {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))}
    {ks : GTrees (s,x)} (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) : (incMems m).tree = m.tree :=
  rfl

/-! ## The transcribed derivation is kept -/

mutual
theorem incOP_forget {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {p : Path s} {T : GTy s}
    {i : Nat} : (d : OP Γ u Θ p T i) → (incOP d).forget = d.forget
  | .var _ _ => rfl
  | .leaf _ _ => rfl
  | .fldE d => by
      show GPath.iP_Fld_E (incOP d).forget = _
      rw [incOP_forget d]; rfl
  | .fldI d => by
      show GPath.iP_Fld_I (incOP d).forget = _
      rw [incOP_forget d]; rfl
  | .later d => by
      show GPath.iP_Later (incOP d).forget = _
      rw [incOP_forget d]; rfl
  | .muI d => by
      show GPath.iP_Mu_I (incOP d).forget = _
      rw [incOP_forget d]; rfl
  | .muE d => by
      show GPath.iP_Mu_E (incOP d).forget = _
      rw [incOP_forget d]; rfl
  | .snglTrans d₁ d₂ => by
      show GPath.iP_Sngl_Trans (incOP d₁).forget (incOP d₂).forget = _
      rw [incOP_forget d₁, incOP_forget d₂]; rfl
  | .snglE d₁ d₂ => by
      show GPath.iP_Sngl_E (incOP d₁).forget (incOP d₂).forget = _
      rw [incOP_forget d₁, incOP_forget d₂]; rfl
  | .isub c d => by
      show GPath.iP_ISub (incOSp c).forget (incOP d).forget = _
      rw [incOSp_forget c, incOP_forget d]; rfl
theorem incOS_forget {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {i : Nat} {T₁ T₂ : GTy s} :
    (c : OS Γ u Θ i T₁ T₂) → (incOS c).forget = c.forget
  | .refl => rfl
  | .trans c₁ c₂ => by
      show GSub.iStp_Trans (incOS c₁).forget (incOS c₂).forget = _
      rw [incOS_forget c₁, incOS_forget c₂]; rfl
  | .laterIdx c => by
      show GSub.iLater_Idx_Stp (incOS c).forget = _
      rw [incOS_forget c]; rfl
  | .idxLater c => by
      show GSub.iIdx_Later_Stp (incOS c).forget = _
      rw [incOS_forget c]; rfl
  | .addLater => rfl
  | .top => rfl
  | .bot => rfl
  | .and1 => rfl
  | .and2 => rfl
  | .and c₁ c₂ => by
      show GSub.iStp_And (incOS c₁).forget (incOS c₂).forget = _
      rw [incOS_forget c₁, incOS_forget c₂]; rfl
  | .selStp d => by
      show GSub.iSel_Stp (incOP d).forget = _
      rw [incOP_forget d]; rfl
  | .stpSel d => by
      show GSub.iStp_Sel (incOP d).forget = _
      rw [incOP_forget d]; rfl
  | .muMu _ => rfl
  | .all c₁ c₂ => by
      show GSub.iAll_Stp_All (incOS c₁).forget (incOS c₂).forget = _
      rw [incOS_forget c₁, incOS_forget c₂]; rfl
  | .fld c => by
      show GSub.iFld_Stp_Fld (incOS c).forget = _
      rw [incOS_forget c]; rfl
  | .typ c₁ c₂ => by
      show GSub.iTyp_Stp_Typ (incOS c₁).forget (incOS c₂).forget = _
      rw [incOS_forget c₁, incOS_forget c₂]; rfl
  | .eq _ => rfl
theorem incOSp_forget {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {i : Nat}
    {T₁ T₂ : GTy s} : (c : OSp Γ u Θ i T₁ T₂) → (incOSp c).forget = c.forget
  | .ofO c => incOS_forget c
  | .trans c₁ c₂ => by
      show GSub.iStp_Trans (incOSp c₁).forget (incOSp c₂).forget = _
      rw [incOSp_forget c₁, incOSp_forget c₂]; rfl
  | .muStp => rfl
  | .stpMu => rfl
  | .muMu c => by
      show GSub.iMu_Stp_Mu (incOS c).forget = _
      rw [incOS_forget c]; rfl
end

mutual
theorem incF1_forget {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    (D : F1 Γ u Θ e T) → (incF1 D).forget = D.forget
  | .path d => by
      show GTyp.iT_Path (incOP d).forget = _
      rw [incOP_forget d]; rfl
  | .appP d₁ d₂ => by
      show GTyp.iT_All_E_p (incF1 d₁).forget (incOP d₂).forget = _
      rw [incF1_forget d₁, incOP_forget d₂]; rfl
  | .app d₁ d₂ => by
      show GTyp.iT_All_E (incF1 d₁).forget (incF1 d₂).forget = _
      rw [incF1_forget d₁, incF1_forget d₂]; rfl
  | .proj d => by
      show GTyp.iT_Obj_E (incF1 d).forget = _
      rw [incF1_forget d]; rfl
  | .lam h d => by
      show GTyp.iT_All_I_Strong h (incF1 d).forget = _
      rw [incF1_forget d]; rfl
  | .sub c d => by
      show GTyp.iT_ISub (incOS c).forget (incF1 d).forget = _
      rw [incOS_forget c, incF1_forget d]; rfl
  | .skip d => by
      show GTyp.iT_Skip (incF1 d).forget = _
      rw [incF1_forget d]; rfl
  | .obj m c => by
      show GTyp.iT_ISub (incOSp c).forget (.iT_Obj_I (incMems m).forget) = _
      rw [incOSp_forget c, incMems_forget m]; rfl
  | .lett h db d₂ => by
      show GTyp.iT_All_E (.iT_All_I_Strong h (incF1 db).forget) (incF1 d₂).forget = _
      rw [incF1_forget db, incF1_forget d₂]; rfl
  | .letobj m h db => by
      show GTyp.iT_All_E (.iT_All_I_Strong h (incF1 db).forget) (.iT_Obj_I (incMems m).forget) = _
      rw [incF1_forget db, incMems_forget m]; rfl
theorem incMems_forget {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Mems n Γ ud ub ΘO ΘJ ds T I ks) → (incMems m).forget = m.forget
  | .nil => rfl
  | .sealed c₁ c₂ m h => by
      show GDmsTy.iD_Cons (.iD_Typ_Abs c₁.forget c₂.forget) (incMems m).forget h = _
      rw [incMems_forget m]; rfl
  | .plain c₁ c₂ m h => by
      show GDmsTy.iD_Cons (.iD_Typ_Abs (incOS c₁).forget (incOS c₂).forget) (incMems m).forget h
        = _
      rw [incOS_forget c₁, incOS_forget c₂, incMems_forget m]; rfl
  | .fn hs db c m h => by
      show GDmsTy.iD_Cons
        (.iD_Val_fn (.iT_ISub (incOS c).forget (.iT_All_I_Strong hs (incF1 db).forget)))
        (incMems m).forget h = _
      rw [incOS_forget c, incF1_forget db, incMems_forget m]; rfl
  | .stored m' c m h => by
      show GDmsTy.iD_Cons
        (.iD_Val_ob (.iT_ISub (incOSp c).forget (.iT_Obj_I (incMems m').forget)))
        (incMems m).forget h = _
      rw [incOSp_forget c, incMems_forget m', incMems_forget m]; rfl
  | .pathm d c m h => by
      show GDmsTy.iD_Cons (.iD_Path_Sub (incOS c).forget (.iD_Path (incOP d).forget))
        (incMems m).forget h = _
      rw [incOS_forget c, incOP_forget d, incMems_forget m]; rfl
end

end CovAnd

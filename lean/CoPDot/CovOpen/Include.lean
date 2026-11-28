import CovOpen.Image

/-!
# The accepted fragment F1∧ is included, with the same images (GDOT-73, new)

Structural maps and their equations.  No coverage statement.

* `inclF1`, `inclMems`: every derivation of the accepted `CovAnd.F1a` and `CovAnd.Memsa` is a
  derivation of `F1o` and `Memso`, **at the same indices**: context, unreadable sets, anchors,
  term or definition list, type, generated declarations and trees.  Each constructor goes to
  the constructor of the same name; the premises in the reused families `OPa`, `OSa`, `OSpa`
  and in classes N and J are passed as they are.  The rule `opened` is not used.
  `inclTop`: the same for a top-level derivation.
* `inclF1_img`, `inclMems_img` and the corollaries `inclMems_decs`, `inclMems_defs`,
  `inclMems_prec`, `inclMems_lit`, `inclMems_tree`, `inclMems_itree`, `inclTop_img`: **the image
  of the transported derivation is the image of the given one**, with its precise declarations,
  its definitions, its literal and its sealing.
* `inclF1_forget`, `inclMems_forget`: **forgetting agrees with the raw inclusion**: the
  transported derivation forgets to the raw inclusion of what the given one forgets to.
-/

namespace CovOpen

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open CovAnd

/-! ## The inclusion -/

mutual
/-- **S-incl**, terms. -/
def inclF1 {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    F1a Γ u Θ e T → F1o Γ u Θ e T
  | .path d => .path d
  | .appP d₁ d₂ => .appP (inclF1 d₁) d₂
  | .app d₁ d₂ => .app (inclF1 d₁) (inclF1 d₂)
  | .proj d => .proj (inclF1 d)
  | .lam h d => .lam h (inclF1 d)
  | .sub c d => .sub c (inclF1 d)
  | .skip d => .skip (inclF1 d)
  | .obj m c => .obj (inclMems m) c
  | .lett h db d₂ => .lett h (inclF1 db) (inclF1 d₂)
  | .letobj m h db => .letobj (inclMems m) h (inclF1 db)
/-- **S-incl**, members. -/
def inclMems {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
    {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    Memsa n Γ ud ub ΘO ΘJ ds T I ks → Memso n Γ ud ub ΘO ΘJ ds T I ks
  | .nil => .nil
  | .sealed c₁ c₂ m h => .sealed c₁ c₂ (inclMems m) h
  | .plain c₁ c₂ m h => .plain c₁ c₂ (inclMems m) h
  | .fn hs db c m h => .fn hs (inclF1 db) c (inclMems m) h
  | .stored m' c m h => .stored (inclMems m') c (inclMems m) h
  | .pathm d c m h => .pathm d c (inclMems m) h
end

/-- **S-incl**, top level. -/
def inclTop {s : Sig} {Γ : GCtx s} {e : GTm s} {T : GTy s} (D : F1atop Γ e T) : F1otop Γ e T :=
  inclF1 D

/-! ## The image is kept -/

mutual
/-- **The image of the transported derivation is the image of the given one.** -/
theorem inclF1_img {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    (D : F1a Γ u Θ e T) → (inclF1 D).img = D.img
  | .path _ => rfl
  | .appP (p₂ := p₂) d₁ _ => congrArg (fun t => App t (.path p₂)) (inclF1_img d₁)
  | .app d₁ d₂ => by
      show App (inclF1 d₁).img (inclF1 d₂).img = App d₁.img d₂.img
      rw [inclF1_img d₁, inclF1_img d₂]
  | .proj (l := l) d => congrArg (fun t => Proj t l) (inclF1_img d)
  | .lam (T₁ := T₁) _ d => congrArg (fun t => Tm.val (.lam T₁.erase t)) (inclF1_img d)
  | .sub _ d => inclF1_img d
  | .skip d => inclF1_img d
  | .obj m _ => by
      show Tm.val (.new (andL (inclMems m).decs) (toDefs (inclMems m).defs))
        = Tm.val (.new (andL m.decs) (toDefs m.defs))
      rw [(inclMems_img m).1, (inclMems_img m).2]
  | .lett _ db d₂ => by
      show Tm.lett (inclF1 d₂).img (inclF1 db).img = Tm.lett d₂.img db.img
      rw [inclF1_img d₂, inclF1_img db]
  | .letobj m _ db => by
      show Tm.lett (.val (.new (andL (inclMems m).decs) (toDefs (inclMems m).defs)))
          (inclF1 db).img
        = Tm.lett (.val (.new (andL m.decs) (toDefs m.defs))) db.img
      rw [(inclMems_img m).1, (inclMems_img m).2, inclF1_img db]
/-- The precise declarations and the definitions of the transported object are those of the
given one. -/
theorem inclMems_img {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) →
      (inclMems m).decs = m.decs ∧ (inclMems m).defs = m.defs
  | .nil => ⟨rfl, rfl⟩
  | .sealed (A := A) (V := V) _ _ m _ =>
      ⟨congrArg (List.cons (Dec.typ A V.erase V.erase)) (inclMems_img m).1,
        congrArg (List.cons (Def.typ A V.erase)) (inclMems_img m).2⟩
  | .plain (A := A) (V := V) _ _ m _ =>
      ⟨congrArg (List.cons (Dec.typ A V.erase V.erase)) (inclMems_img m).1,
        congrArg (List.cons (Def.typ A V.erase)) (inclMems_img m).2⟩
  | .fn (a := a) (T₁ := T₁) (T₂ := T₂) _ db _ m _ =>
      ⟨congrArg (List.cons (Dec.trm a (.all T₁.erase T₂.erase))) (inclMems_img m).1, by
        show Def.trm a (.defv (.lam T₁.erase (inclF1 db).img)) :: (inclMems m).defs
          = Def.trm a (.defv (.lam T₁.erase db.img)) :: m.defs
        rw [inclF1_img db, (inclMems_img m).2]⟩
  | .stored (b := b) m' _ m _ =>
      ⟨by
        show Dec.trm b (.mu (andL (inclMems m').decs)) :: (inclMems m).decs
          = Dec.trm b (.mu (andL m'.decs)) :: m.decs
        rw [(inclMems_img m').1, (inclMems_img m).1], by
        show Def.trm b (.defv (.new (andL (inclMems m').decs) (toDefs (inclMems m').defs)))
            :: (inclMems m).defs
          = Def.trm b (.defv (.new (andL m'.decs) (toDefs m'.defs))) :: m.defs
        rw [(inclMems_img m').1, (inclMems_img m').2, (inclMems_img m).2]⟩
  | .pathm (a := a) (p := p) _ _ m _ =>
      ⟨congrArg (List.cons (Dec.trm a (.sngl p))) (inclMems_img m).1,
        congrArg (List.cons (Def.trm a (.defp p))) (inclMems_img m).2⟩
end

section
variable {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t} {ds : GDms t}
  {T : GTy t} {I : List (GDecl t)} {ks : GTrees t}

theorem inclMems_decs (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) : (inclMems m).decs = m.decs :=
  (inclMems_img m).1

theorem inclMems_defs (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) : (inclMems m).defs = m.defs :=
  (inclMems_img m).2

/-- The precise type of the transported object. -/
theorem inclMems_prec (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) : (inclMems m).prec = m.prec :=
  congrArg andL (inclMems_decs m)

end

/-- The literal of the transported object. -/
theorem inclMems_lit {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)}
    {ΘO ΘJ : GCl (s,x)} {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))}
    {ks : GTrees (s,x)} (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) : (inclMems m).lit = m.lit := by
  show Val.new (andL (inclMems m).decs) (toDefs (inclMems m).defs)
    = Val.new (andL m.decs) (toDefs m.defs)
  rw [inclMems_decs m, inclMems_defs m]

/-- The sealing of the transported object. -/
theorem inclMems_tree {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)}
    {ΘO ΘJ : GCl (s,x)} {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))}
    {ks : GTrees (s,x)} (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) : (inclMems m).tree = m.tree :=
  rfl

/-- The interface tree of the transported object. -/
theorem inclMems_itree {s : Sig} {n : Nat} {Γ : GCtx (s,x)} {ud ub : Av (s,x)}
    {ΘO ΘJ : GCl (s,x)} {ds : GDms (s,x)} {T : GTy (s,x)} {I : List (GDecl (s,x))}
    {ks : GTrees (s,x)} (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) :
    (inclMems m).itree = m.itree := rfl

/-- The image of a transported top-level derivation. -/
theorem inclTop_img {s : Sig} {Γ : GCtx s} {e : GTm s} {T : GTy s} (D : F1atop Γ e T) :
    (inclTop D).img = D.img := inclF1_img D

/-! ## Forgetting agrees with the raw inclusion -/

mutual
/-- **The transported derivation forgets to the raw inclusion of what the given one forgets
to.** -/
theorem inclF1_forget {s : Sig} {Γ : GCtx s} {u : Av s} {Θ : GCl s} {e : GTm s} {T : GTy s} :
    (D : F1a Γ u Θ e T) → (inclF1 D).forget = rawTyp D.forget
  | .path _ => rfl
  | .appP d₁ d₂ => by
      show GTypo.iT_All_E_p (inclF1 d₁).forget (rawPath d₂.forget) = _
      rw [inclF1_forget d₁]; rfl
  | .app d₁ d₂ => by
      show GTypo.iT_All_E (inclF1 d₁).forget (inclF1 d₂).forget = _
      rw [inclF1_forget d₁, inclF1_forget d₂]; rfl
  | .proj d => by
      show GTypo.iT_Obj_E (inclF1 d).forget = _
      rw [inclF1_forget d]; rfl
  | .lam h d => by
      show GTypo.iT_All_I_Strong h (inclF1 d).forget = _
      rw [inclF1_forget d]; rfl
  | .sub c d => by
      show GTypo.iT_ISub (rawSub c.forget) (inclF1 d).forget = _
      rw [inclF1_forget d]; rfl
  | .skip d => by
      show GTypo.iT_Skip (inclF1 d).forget = _
      rw [inclF1_forget d]; rfl
  | .obj m c => by
      show GTypo.iT_ISub (rawSub c.forget) (.iT_Obj_I (inclMems m).forget) = _
      rw [inclMems_forget m]; rfl
  | .lett h db d₂ => by
      show GTypo.iT_All_E (.iT_All_I_Strong h (inclF1 db).forget) (inclF1 d₂).forget = _
      rw [inclF1_forget db, inclF1_forget d₂]; rfl
  | .letobj m h db => by
      show GTypo.iT_All_E (.iT_All_I_Strong h (inclF1 db).forget)
        (.iT_Obj_I (inclMems m).forget) = _
      rw [inclF1_forget db, inclMems_forget m]; rfl
theorem inclMems_forget {t : Sig} {n : Nat} {Γ : GCtx t} {ud ub : Av t} {ΘO ΘJ : GCl t}
    {ds : GDms t} {T : GTy t} {I : List (GDecl t)} {ks : GTrees t} :
    (m : Memsa n Γ ud ub ΘO ΘJ ds T I ks) → (inclMems m).forget = rawDms m.forget
  | .nil => rfl
  | .sealed c₁ c₂ m h => by
      show GDmsTyo.iD_Cons (.iD_Typ_Abs (rawSub c₁.forget) (rawSub c₂.forget))
        (inclMems m).forget h = _
      rw [inclMems_forget m]; rfl
  | .plain c₁ c₂ m h => by
      show GDmsTyo.iD_Cons (.iD_Typ_Abs (rawSub c₁.forget) (rawSub c₂.forget))
        (inclMems m).forget h = _
      rw [inclMems_forget m]; rfl
  | .fn hs db c m h => by
      show GDmsTyo.iD_Cons
        (.iD_Val_fn (.iT_ISub (rawSub c.forget) (.iT_All_I_Strong hs (inclF1 db).forget)))
        (inclMems m).forget h = _
      rw [inclF1_forget db, inclMems_forget m]; rfl
  | .stored m' c m h => by
      show GDmsTyo.iD_Cons
        (.iD_Val_ob (.iT_ISub (rawSub c.forget) (.iT_Obj_I (inclMems m').forget)))
        (inclMems m).forget h = _
      rw [inclMems_forget m', inclMems_forget m]; rfl
  | .pathm d c m h => by
      show GDmsTyo.iD_Cons (.iD_Path_Sub (rawSub c.forget) (.iD_Path (rawPath d.forget)))
        (inclMems m).forget h = _
      rw [inclMems_forget m]; rfl
end

end CovOpen

import OptPrimary

/-!
# Query for GDOT-79: the independently fixed later-free target programs, in pDOT∨

Not a module of a project.  Written by hand.

**The target programs** are written in pDOT∨ (`OptPDot.lean`) with the conventions of the
accepted image `F1e.img`: every type in a program is the erasure of the source type (`GTyU.erase`
deletes the laters); a literal carries its **precise** body (`andLU` of its declarations, as
`Memse.prec`): a type member at equal bounds, a function at the type of its lambda, a stored
object at `μ` of its precise body, a path member at the singleton of its path; definitions in the
order of the list (`toDefsU`, as `toDefs`); applications and projections in A-normal form by the
ported `AppU` and `ProjU` (`Coverage.App`, `Coverage.Proj`), which let-bind what is not a path;
a `tskip` has no image.  They are fixed here, before any rule: no marked derivation is given for
them, and so they are not images of a proof.

* `modP`: the module `hoptionModV`.  The type of `Option` is the erasure of the union.  `none`
  is stored at `μ` of its precise body; `mkSome` at the erasure of `hmkSomeTSing`.  The concrete
  Booleans keep their singleton results (`hIFTTrueT`, `hIFTFalseT`), the `get` member of the
  returned object its singleton `content.type`.
* `progOptP`: the linking variant `gProgOpt`: `let o = modP in innerPaperS`, where
  `innerPaperS` is the frozen pinned target of GDOT-78 under `o`, embedded unchanged.
* `clientNoneP`, `clientSomeP`: the two clients.

**The operational obligations** `OptRunNone`, `OptRunSome`: the pDOT∨ reduction runs the none
client to a path whose lookup is the value passed for the `none` branch (`markE`, the empty
object), and the some client to a path whose lookup is the stored payload (`markM`,
`ν{Mark = ⊤}`).  The two values differ (`markE_ne_markM`), so each statement names the branch.
**Closed safety** `SafeU`: the first half of the accepted `SafeImage`, over pDOT∨: every reached
configuration is normal or steps, and a path in focus has safe lookup.  (The second half of
`SafeImage`, execution lifting into the annotated machine, is a statement about the annotated
calculus of the variant; `option-design.md` gives it.)  None of these is proved here.
-/

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

namespace OptQ

open PDotU (Ty Dec Tm Val Def Defs Rhs Conf Store Reds NormForm Step PathSafe Lookups)
open Fig2Q.Module (LOption LA So)

/-! ## The accepted image helpers, over pDOT∨ -/

/-- `Coverage.andL`. -/
def andLU {t : Sig} : List (Dec t) → Ty t
  | [] => .top
  | D :: Ds => Ds.foldl (fun T D => .and T (.rcd D)) (.rcd D)

/-- `Coverage.toDefs`. -/
def toDefsU {t : Sig} (L : List (Def t)) : Defs t := L.foldl (fun ds d => .cons ds d) .nil

/-- `Coverage.App`. -/
def AppU {s : Sig} : Tm s → Tm s → Tm s
  | .path p, .path q => .app p q
  | .path p, t₂ => .lett t₂ (.app p.weaken (.var .here))
  | t₁, .path q => .lett t₁ (.app (.var .here) q.weaken)
  | t₁, t₂ => .lett t₁ (.lett t₂.weaken (.app (.var (.there .here)) (.var .here)))

/-- `Coverage.Proj`. -/
def ProjU {s : Sig} : Tm s → Label → Tm s
  | .path p, a => .path (p.sel a)
  | t, a => .lett t (.path ((Path.var .here).sel a))

/-- The erasure of a source type. -/
abbrev E {s : Sig} (T : GTyU s) : Ty s := T.erase

/-! ## The Booleans and `pmatch` -/

abbrev iftTrueP {s : Sig} : Val s :=
  .lam (E (tparam LA)) (.val (.lam (.sel v0 LA) (.val (.lam (.sel v1 LA) (.path v1)))))
abbrev iftFalseP {s : Sig} : Val s :=
  .lam (E (tparam LA)) (.val (.lam (.sel v0 LA) (.val (.lam (.sel v1 LA) (.path v0)))))

/-- `λ x none some. none`, in the scope of the object's self (`.here`). -/
abbrev pmatchNoneP {t : Sig} : Val (t,x) :=
  .lam (E (tparam LU)) (.val (.lam (.sel v0 LU)
    (.val (.lam (E (arr (.sel v2 LT) (.sel v1 LU))) (.path v1)))))

/-- `λ x none some. some (skip self.get)`: the image of the application, with no skip. -/
abbrev pmatchSomeP {t : Sig} : Val (t,x) :=
  .lam (E (tparam LU)) (.val (.lam (.sel v0 LU)
    (.val (.lam (E (arr (.sel v2 LT) (.sel v1 LU))) (AppU (.path v0) (ProjU (.path v3) lget))))))

/-! ## The constructors and the module -/

/-- The precise body of `none`, under its self. -/
abbrev nonePrecP {t : Sig} : Ty (t,x) :=
  andLU [.typ LT .bot .bot, .trm lisEmpty (E hIFTTrueT), .trm lpmatch (E (hpmatchT v0))]
abbrev noneDefsP {t : Sig} : Defs (t,x) :=
  toDefsU [.typ LT .bot, .trm lisEmpty (.defv iftTrueP), .trm lpmatch (.defv pmatchNoneP)]

/-- The precise body of the object of `mkSome`, under `x`, `content` and its self. -/
abbrev somePrecP {t : Sig} : Ty (((t,x),x),x) :=
  andLU [.typ LT (.sel v2 LA) (.sel v2 LA), .trm lisEmpty (E hIFTFalseT),
    .trm lpmatch (E (hpmatchT v0)), .trm lget (.sngl v1)]
abbrev someDefsP {t : Sig} : Defs (((t,x),x),x) :=
  toDefsU [.typ LT (.sel v2 LA), .trm lisEmpty (.defv iftFalseP), .trm lpmatch (.defv pmatchSomeP),
    .trm lget (.defp v1)]

/-- `mkSome`: `λ(x : {A : ⊥..⊤}) λ(content : x.A) ν(self : somePrec) someDefs`. -/
abbrev mkSomeP {t : Sig} : Val t :=
  .lam (E (tparam LA)) (.val (.lam (.sel v0 LA) (.val (.new somePrecP someDefsP))))

/-- The precise body of the module, under its self. -/
abbrev modPrecP {t : Sig} : Ty (t,x) :=
  andLU [.typ LOption (E hoptionTSing) (E hoptionTSing), .trm lnone (.mu nonePrecP),
    .trm lmkSome (E hmkSomeTSing)]
abbrev modDefsP {t : Sig} : Defs (t,x) :=
  toDefsU [.typ LOption (E hoptionTSing), .trm lnone (.defv (.new nonePrecP noneDefsP)),
    .trm lmkSome (.defv mkSomeP)]

/-- **The target of the module** `hoptionModV`. -/
abbrev modP {t : Sig} : Val t := .new modPrecP modDefsP

/-- The target of the module has the union, in its type definition and its precise body. -/
theorem modP_or : (E (hoptionTSing : GTyU ([],x))).noOr = false := rfl

/-! ## The linking variant and the clients -/

/-- **The linking variant**: the module, then the frozen pinned target of GDOT-78 under `o`. -/
abbrev progOptP : Tm [] := .lett (.val modP) (PDotU.ofTm EmptyQ.innerPaperS)

/-- `ν{U = ⊤}`, `ν{A = ⊤}`: type arguments. -/
abbrev packP {t : Sig} (l : Label) : Val t := .new (andLU [.typ l .top .top]) (toDefsU [.typ l .top])
/-- The two markers: the empty object, and `ν{Mark = ⊤}`. -/
abbrev markE {t : Sig} : Val t := .new .top .nil
abbrev markM {t : Sig} : Val t := .new (.rcd (.typ LMark .top .top)) (.cons .nil (.typ LMark .top))

/-- `markM` is the literal `ν{Mark = ⊤}` with the image conventions. -/
theorem markM_eq {t : Sig} : (markM : Val t) = packP LMark := rfl

theorem markE_ne_markM {t : Sig} : (markE : Val t) ≠ markM := by
  intro h; cases h

/-- **The none client.** -/
abbrev noneBodyP : Tm So :=
  .lett (ProjU (.path v0) lnone)
  (.lett (.val (packP LU))
  (.lett (.val markE)
  (.lett (.val markM)
  (AppU (AppU (AppU (ProjU (.path v3) lpmatch) (.path v2)) (.path v1))
    (.val (.lam (.sel v3 LT) (.path v1)))))))
abbrev clientNoneP : Tm [] := .lett (.val modP) noneBodyP

/-- **The some client.** -/
abbrev someBodyP : Tm So :=
  .lett (.val (packP LA))
  (.lett (.val markM)
  (.lett (AppU (AppU (ProjU (.path v2) lmkSome) (.path v1)) (.path v0))
  (.lett (.val (packP LU))
  (.lett (.val markE)
  (AppU (AppU (AppU (ProjU (.path v2) lpmatch) (.path v1)) (.path v0))
    (.val (.lam (.sel v2 LT) (.path v0))))))))
abbrev clientSomeP : Tm [] := .lett (.val modP) someBodyP

/-! ## The fixed targets are not pinned terms -/

/-- **The target of the module is not a pinned pDOT value**: a pinned value embeds with
union-free types, and the precise body of `modP` has the union.  So no accepted image, which is
a pinned term, is this program. -/
theorem modP_not_pinned : ¬ ∃ v : PDot.Source.Val [], PDotU.ofVal v = modP := by
  rintro ⟨v, hv⟩
  cases v with
  | new T ds =>
      have hT : PDotU.ofTy T = modPrecP := (PDotU.Val.new.inj hv).1
      have h1 := PDotU.noOr_ofTy T
      rw [hT] at h1
      exact Bool.false_ne_true h1
  | lam _ _ => cases hv

/-- The same for the three programs that allocate the module first. -/
theorem progs_not_pinned :
    (¬ ∃ t : PDot.Source.Tm [], PDotU.ofTm t = progOptP) ∧
    (¬ ∃ t : PDot.Source.Tm [], PDotU.ofTm t = clientNoneP) ∧
    (¬ ∃ t : PDot.Source.Tm [], PDotU.ofTm t = clientSomeP) := by
  have key : ∀ (t : PDot.Source.Tm []) (u : Tm ([],x)),
      PDotU.ofTm t = .lett (.val modP) u → False := by
    intro t u h
    cases t with
    | lett t₁ t₂ =>
        have h₁ : PDotU.ofTm t₁ = .val modP := (PDotU.Tm.lett.inj h).1
        cases t₁ with
        | val v => exact modP_not_pinned ⟨v, PDotU.Tm.val.inj h₁⟩
        | app _ _ => cases h₁
        | lett _ _ => cases h₁
        | path _ => cases h₁
    | val _ => cases h
    | app _ _ => cases h
    | path _ => cases h
  exact ⟨fun ⟨t, h⟩ => key t _ h, fun ⟨t, h⟩ => key t _ h, fun ⟨t, h⟩ => key t _ h⟩

/-! ## The operational and safety obligations -/

/-- A closed program runs to a path whose lookup is the value `w`. -/
def RunsTo (t : Tm []) (w : (s : Sig) → Val s) : Prop :=
  ∃ (c : Conf) (p : Path c.s), Reds ⟨[], .nil, t⟩ c ∧ c.tm = .path p ∧
    Lookups c.store (.defp p) (.defv (w c.s))

/-- **The none client returns the value of its `none` branch.** -/
def OptRunNone : Prop := RunsTo clientNoneP (fun _ => markE)

/-- **The some client returns the stored payload.** -/
def OptRunSome : Prop := RunsTo clientSomeP (fun _ => markM)

/-- **Closed safety over pDOT∨**: the first half of the accepted `SafeImage`. -/
def SafeU (t : Tm []) : Prop :=
  ∀ {c : Conf}, Reds ⟨[], .nil, t⟩ c →
    (NormForm c.tm ∨ ∃ c', Step c c') ∧ (∀ p, c.tm = .path p → PathSafe c.store p)

/-- The safety obligations of the fixed target programs. -/
def OptSafeP : Prop :=
  SafeU (.val modP) ∧ SafeU progOptP ∧ SafeU clientNoneP ∧ SafeU clientSomeP

end OptQ

#print axioms OptQ.modP_not_pinned
#print axioms OptQ.progs_not_pinned

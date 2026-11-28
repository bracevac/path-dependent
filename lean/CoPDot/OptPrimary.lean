import OptEmbed
import EmptyObj.Source

/-!
# Query for GDOT-79: the actual Option library, its linking and its clients, in gDOT∨

Not a module of a project.  Written by hand from the pinned artifact, revision
`203d45ea4be590e9dfca84ed83374494af0a3db4`:
`theories/Dot/examples/syn/scala_lib.v` (sha256
`5d6684b7e51c47fcde66fe7961897bab93d1d95d408b8501cc7d4c84b4b0f1c0`) and
`theories/Dot/examples/syn/from_pdot_mutual_rec.v` (sha256
`2baff4bf867331e2f9b56a79b0607708b59da3db961d958469b9410042ed1b3d`).  Each definition names
the artifact's definition and its lines.  The artifact writes binders in HOAS; here they are
de Bruijn binders of the scoped syntax, newest `.here`.  The artifact's notations, from
`examples/ex_utils.v` and `examples/hoas.v`: `{@ T₁; …; Tₙ}` is `T₁ ∧ (… ∧ (Tₙ ∧ ⊤))`;
`type l >: L <: U` is `{l : ▷L..▷U}` (`syn.v:102`); `typeEq l T` is `type l >: T <: T`;
`tparam A` is `type A >: ⊥ <: ⊤`; `S →: T` is `∀(_ : S) T` with `T` shifted; `val l : T` is the
field `{l : T}`; `{@ d₁; …; dₙ}` on definitions is the list, first definition first.

**Labels.**  The artifact's labels are strings.  The fixed module of GDOT-78 already maps
`"Option"` to `LOption` and `"A"` to `LA`; the library adds `"T"`, `"U"`, `"isEmpty"`,
`"pmatch"`, `"get"`, `"none"`, `"mkSome"`, each to a new label.

**Results.**  `noOr` of every definition by `rfl`; with `OptQ.rep_iff`:

* **not in the accepted syntax** (they contain the union): `hoptionTSing`,
  `hoptionModTConcrBody`, `hoptionModTInvBody`, the module `hoptionModV`, the linking variant
  `gProgOpt` and the two clients;
* **in the accepted syntax**: everything else of the library, among it the exported interface
  `hoptionModT`, the constructors `hnoneV`, `hmkSome`, the Booleans and the bodies of the two
  clients under `o`.
-/

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

namespace OptQ

open Fig2Q.Module (LOption LA So)

/-! ## Labels and variables -/

abbrev LT : Label := .typ 7
abbrev LU : Label := .typ 8
abbrev lisEmpty : Label := .trm 10
abbrev lpmatch : Label := .trm 11
abbrev lget : Label := .trm 12
abbrev lnone : Label := .trm 13
abbrev lmkSome : Label := .trm 14
/-- The member of the marker object of the clients; not a label of the artifact. -/
abbrev LMark : Label := .typ 9

abbrev v0 {s : Sig} : Path (s,x) := .var .here
abbrev v1 {s : Sig} : Path ((s,x),x) := .var (.there .here)
abbrev v2 {s : Sig} : Path (((s,x),x),x) := .var (.there (.there .here))
abbrev v3 {s : Sig} : Path ((((s,x),x),x),x) := .var (.there (.there (.there .here)))
abbrev v4 {s : Sig} : Path (((((s,x),x),x),x),x) := .var (.there (.there (.there (.there .here))))

/-- A path as a term. -/
abbrev tp {s : Sig} (p : Path s) : GTmU s := path2tmU p

/-- `S →: T`: `TAll S (shift T)` (`ex_utils.v:85`). -/
abbrev arr {s : Sig} (S T : GTyU s) : GTyU s := .all S T.weaken

/-- `tparam A`: `type A >: ⊥ <: ⊤` (`hoas.v:321`). -/
abbrev tparam {s : Sig} (A : Label) : GTyU s := .rcd (.typ A (.later .bot) (.later .top))

/-- `typeEq l T`: `type l >: T <: T` (`hoas.v:322`). -/
abbrev typeEq {s : Sig} (l : Label) (T : GTyU s) : GTyU s := .rcd (.typ l (.later T) (.later T))

/-- `type l >: L <: U`. -/
abbrev typeB {s : Sig} (l : Label) (L U : GTyU s) : GTyU s := .rcd (.typ l (.later L) (.later U))

/-- `val l : T`. -/
abbrev valT {s : Sig} (l : Label) (T : GTyU s) : GTyU s := .rcd (.trm l T)

/-- `let x = e in b`: `lett e b = tapp (vabs b) e` (`ex_utils.v:133`). -/
abbrev letU {s : Sig} (e : GTmU s) (b : GTmU (s,x)) : GTmU s := .app (.tv (.abs b)) e

/-! ## Booleans (`scala_lib.v:126-152`) -/

/-- `hIFT := ∀: x : tparam "A", x.A →: x.A →: x.A` (`scala_lib.v:50-54`). -/
abbrev hIFT {s : Sig} : GTyU s := .all (tparam LA) (arr (.sel v0 LA) (arr (.sel v0 LA) (.sel v0 LA)))

/-- `hIFTGenT hres := ∀: x : tparam "A", ∀: t : x.A, ∀: f : x.A, hres t f`
(`scala_lib.v:128-129`), at the two results. -/
abbrev hIFTTrueT {s : Sig} : GTyU s :=
  .all (tparam LA) (.all (.sel v0 LA) (.all (.sel v1 LA) (.sngl v1)))
abbrev hIFTFalseT {s : Sig} : GTyU s :=
  .all (tparam LA) (.all (.sel v0 LA) (.all (.sel v1 LA) (.sngl v0)))

/-- `hiftTrue := λ: x t f, t`, `hiftFalse := λ: x t f, f` (`scala_lib.v:56-57`), as the bodies
under the first binder (the definition `dpt (pv (vabs e))` is `GDmU.fn e`). -/
abbrev hiftTrueBody {s : Sig} : GTmU (s,x) := .tv (.abs (.tv (.abs (.tv (.var (.there .here))))))
abbrev hiftFalseBody {s : Sig} : GTmU (s,x) := .tv (.abs (.tv (.abs (.tv (.var .here)))))

/-! ## The Option types (`scala_lib.v:298-304`, `314-319`, `349-358`) -/

/-- `hpmatchT self := ∀: x : tparam "U", x.U →: (self.T →: x.U) →: x.U` (`scala_lib.v:299`). -/
abbrev hpmatchT {s : Sig} (self : Path s) : GTyU s :=
  .all (tparam LU) (arr (.sel v0 LU) (arr (arr (.sel (self.rename Rename.succ) LT) (.sel v0 LU)) (.sel v0 LU)))

/-- `hoptionTGen L U := μ: self, {@ type "T" >: L <: U; val "isEmpty" : hIFT;
val "pmatch" : hpmatchT self}` (`scala_lib.v:300-304`). -/
abbrev hoptionTGen {s : Sig} (L U : GTyU s) : GTyU s :=
  .mu (.and (typeB LT L.weaken U.weaken)
    (.and (valT lisEmpty hIFT) (.and (valT lpmatch (hpmatchT v0)) .top)))

/-- `hnoneSingTBody self := {@ typeEq "T" ⊥; val "isEmpty" : hIFTTrueT;
val "pmatch" : hpmatchT self}`, `hnoneSingT := μ: self, …` (`scala_lib.v:314-319`). -/
abbrev hnoneSingTBody {s : Sig} (self : Path s) : GTyU s :=
  .and (typeEq LT .bot) (.and (valT lisEmpty hIFTTrueT) (.and (valT lpmatch (hpmatchT self)) .top))
abbrev hnoneSingT {s : Sig} : GTyU s := .mu (hnoneSingTBody v0)

/-- `hsomeSingT hL hU := μ: self, {@ type "T" >: hL <: hU; val "isEmpty" : hIFTFalseT;
val "pmatch" : hpmatchT self; val "get" : ▶: self.T}` (`scala_lib.v:349-354`). -/
abbrev hsomeSingT {s : Sig} (L U : GTyU s) : GTyU s :=
  .mu (.and (typeB LT L.weaken U.weaken)
    (.and (valT lisEmpty hIFTFalseT)
    (.and (valT lpmatch (hpmatchT v0)) (.and (valT lget (.later (.sel v0 LT))) .top))))

/-- `hmkSomeTGen res := ∀: x : tparam "A", x.A →: res x.A x.A` (`scala_lib.v:356`). -/
abbrev hmkSomeTGen {s : Sig} (res : GTyU (s,x) → GTyU (s,x) → GTyU (s,x)) : GTyU s :=
  .all (tparam LA) (arr (.sel v0 LA) (res (.sel v0 LA) (.sel v0 LA)))
/-- `hmkSomeTSing := hmkSomeTGen hsomeSingT` (`scala_lib.v:358`). -/
abbrev hmkSomeTSing {s : Sig} : GTyU s := hmkSomeTGen hsomeSingT

/-- **The concrete union** `hoptionTSing := hTOr hnoneSingT (hsomeSingT ⊥ ⊤)`
(`scala_lib.v:383`). -/
abbrev hoptionTSing {s : Sig} : GTyU s := .or hnoneSingT (hsomeSingT .bot .top)

/-! ## The constructors and the module (`scala_lib.v:321-325`, `360-365`, `385-395`) -/

/-- `hnoneV := ν: _, {@ type "T" = ⊥; val "isEmpty" = hiftTrue;
val "pmatch" = λ: x none some, none}` (`scala_lib.v:321-325`): its definitions. -/
abbrev hnoneDefs {s : Sig} : GDmsU (s,x) :=
  .cons LT (.tysyn .bot) (.cons lisEmpty (.fn hiftTrueBody)
    (.cons lpmatch (.fn (.tv (.abs (.tv (.abs (.tv (.var (.there .here)))))))) .nil))
abbrev hnoneV {s : Sig} : GVlU s := .obj hnoneDefs

/-- `hmkSome := λ: x content, ν: self, {@ type "T" = x.A; val "isEmpty" = hiftFalse;
val "pmatch" = λ: x none some, some $: htskip (self @: "get"); val "get" = content}`
(`scala_lib.v:360-365`).  The definitions are under `x`, `content`, `self`; the body of `pmatch`
is under its three parameters, so `self` is `v3` there and `some` is `.here`. -/
abbrev hsomeDefs {s : Sig} : GDmsU (((s,x),x),x) :=
  .cons LT (.tysyn (.sel v2 LA))
  (.cons lisEmpty (.fn hiftFalseBody)
  (.cons lpmatch (.fn (.tv (.abs (.tv (.abs
      (.app (.tv (.var .here)) (.skip (.proj (tp v3) lget))))))))
  (.cons lget (.pt v1) .nil)))
/-- `hmkSome`, as the body under its first binder `x`. -/
abbrev hmkSomeBody {s : Sig} : GTmU (s,x) := .tv (.abs (.tv (.obj hsomeDefs)))
abbrev hmkSome {s : Sig} : GVlU s := .abs hmkSomeBody

/-- `hoptionModV := ν: self, {@ type "Option" = hoptionTSing; val "none" = hnoneV;
val "mkSome" = hmkSome}` (`scala_lib.v:391-395`): its definitions. -/
abbrev hoptionModDefs {s : Sig} : GDmsU (s,x) :=
  .cons LOption (.tysyn hoptionTSing)
  (.cons lnone (.ob hnoneDefs) (.cons lmkSome (.fn hmkSomeBody) .nil))
abbrev hoptionModV {s : Sig} : GVlU s := .obj hoptionModDefs

/-- `hoptionModTConcrBody := {@ typeEq "Option" hoptionTSing; val "none" : hnoneSingT;
val "mkSome" : hmkSomeTSing}` (`scala_lib.v:385-389`). -/
abbrev hoptionModTConcrBody {s : Sig} : GTyU s :=
  .and (typeEq LOption hoptionTSing)
  (.and (valT lnone hnoneSingT) (.and (valT lmkSome hmkSomeTSing) .top))

/-! ## The interfaces (`scala_lib.v:409-440`) -/

/-- `hoptionT := hoptionTGen ⊥ ⊤` (`scala_lib.v:409`). -/
abbrev hoptionT {s : Sig} : GTyU s := hoptionTGen .bot .top

/-- `hnoneT self := hTAnd (self.Option) {@ typeEq "T" ⊥}` (`scala_lib.v:411`). -/
abbrev hnoneT {s : Sig} (self : Path s) : GTyU s := .and (.sel self LOption) (.and (typeEq LT .bot) .top)

/-- `hsomeT self hL hU := hTAnd (hTAnd (self.Option) (μ: self', val "get" : ▶: self'.T))
(type "T" >: hL <: hU)` (`scala_lib.v:414-416`). -/
abbrev hsomeT {s : Sig} (self : Path s) (L U : GTyU s) : GTyU s :=
  .and (.and (.sel self LOption) (.mu (valT lget (.later (.sel v0 LT))))) (typeB LT L U)

/-- `hmkSomeT self := hmkSomeTGen (hsomeT self)` (`scala_lib.v:417`). -/
abbrev hmkSomeT {s : Sig} (self : Path s) : GTyU s :=
  hmkSomeTGen (hsomeT (self.rename Rename.succ))

/-- `hoptionModTInvBody self := {@ type "Option" >: ⊥ <: hoptionTSing; val "none" : hnoneT self;
val "mkSome" : hmkSomeT self}` (`scala_lib.v:419-423`): the intermediate interface, which still
shows the union as the upper bound. -/
abbrev hoptionModTInvBody {s : Sig} (self : Path s) : GTyU s :=
  .and (typeB LOption .bot hoptionTSing)
  (.and (valT lnone (hnoneT self)) (.and (valT lmkSome (hmkSomeT self)) .top))

/-- **The exported interface** `hoptionModT := μ: self, {@ type "Option" >: ⊥ <: hoptionT;
val "none" : hnoneT self; val "mkSome" : hmkSomeT self}` (`scala_lib.v:436-440`).  It hides
the union: the upper bound of `Option` is `hoptionT`. -/
abbrev hoptionModT {s : Sig} : GTyU s :=
  .mu (.and (typeB LOption .bot hoptionT)
    (.and (valT lnone (hnoneT v0)) (.and (valT lmkSome (hmkSomeT v0)) .top)))

/-! ## The linking variant and the clients -/

/-- **The linking variant** of the fixed module of GDOT-78: the frozen source
`Fig2C.gProgPaper` is `letE ν{Option = ⊤} gInnerPaper` (`EmptyQ.gProgPaper_split`); here the
stand-in object is replaced by the actual module, and nothing else.  The artifact's linking
example is `pCoreTyp : [] ⊢ lett hoptionModV (fromPDotPaper x0) : ⊤`
(`from_pdot_mutual_rec.v:154`). -/
abbrev gProgOpt : GTmU [] := letU (.tv hoptionModV) (ofGTm EmptyQ.gInnerPaper)

/-- A type argument `ν{U = ⊤}`, the artifact's `hpackTV "U" ⊤` (`hoas.v:343`), as definitions. -/
abbrev packU {s : Sig} (l : Label) : GDmsU (s,x) := .cons l (.tysyn .top) .nil

/-- **The none client**, under `o`: `let n = o.none; let u = ν{U = ⊤}; let a = ν{};
let b = ν{Mark = ⊤}; n.pmatch u a (λ y. b)`.  It returns `a`, the value passed for the `none`
branch; `b`, which the other branch would return, is a different value. -/
abbrev gNoneBody : GTmU So :=
  letU (.proj (tp v0) lnone)
  (letU (.tv (.obj (packU LU)))
  (letU (.tv (.obj .nil))
  (letU (.tv (.obj (packU LMark)))
  (.app (.app (.app (.proj (tp v3) lpmatch) (tp v2)) (tp v1)) (.tv (.abs (tp v1)))))))

/-- **The some client**, under `o`: `let w = ν{A = ⊤}; let c = ν{Mark = ⊤}; let m = o.mkSome w c;
let u = ν{U = ⊤}; let a = ν{}; m.pmatch u a (λ y. y)`.  It returns the payload: the `some`
branch is applied to `m.get`, whose definition is the path `c`; `a`, which the other branch
would return, is a different value. -/
abbrev gSomeBody : GTmU So :=
  letU (.tv (.obj (packU LA)))
  (letU (.tv (.obj (packU LMark)))
  (letU (.app (.app (.proj (tp v2) lmkSome) (tp v1)) (tp v0))
  (letU (.tv (.obj (packU LU)))
  (letU (.tv (.obj .nil))
  (.app (.app (.app (.proj (tp v2) lpmatch) (tp v1)) (tp v0)) (.tv (.abs (tp v0))))))))

abbrev gClientNone : GTmU [] := letU (.tv hoptionModV) gNoneBody
abbrev gClientSome : GTmU [] := letU (.tv hoptionModV) gSomeBody

/-! ## Which parts are in the accepted syntax -/

theorem hoptionTSing_or : (hoptionTSing : GTyU []).noOr = false := rfl
theorem concr_or : (hoptionModTConcrBody : GTyU []).noOr = false := rfl
theorem inv_or : (hoptionModTInvBody (.var .here) : GTyU ([],x)).noOr = false := rfl
theorem mod_or : (GTmU.tv hoptionModV : GTmU []).noOr = false := rfl
theorem prog_or : gProgOpt.noOr = false := rfl
theorem clients_or : gClientNone.noOr = false ∧ gClientSome.noOr = false := ⟨rfl, rfl⟩

/-- **The union and the module are not in the accepted syntax**: no accepted type is the
concrete union, no accepted term is the module, its linking or a client.  A statement about the
literal syntax. -/
theorem outside :
    (¬ ∃ G : RuleAudit.GTy [], ofG G = hoptionTSing) ∧
    (¬ ∃ g : Coverage.GTm [], ofGTm g = .tv hoptionModV) ∧
    (¬ ∃ g : Coverage.GTm [], ofGTm g = gProgOpt) ∧
    (¬ ∃ g : Coverage.GTm [], ofGTm g = gClientNone) ∧
    (¬ ∃ g : Coverage.GTm [], ofGTm g = gClientSome) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (rep_iff _).1 h; exact nomatch this
  · have := (repTm_iff _).1 h; exact nomatch this
  · have := (repTm_iff _).1 h; exact nomatch this
  · have := (repTm_iff _).1 h; exact nomatch this
  · have := (repTm_iff _).1 h; exact nomatch this

/-- **The exported interface and the union-free parts are in the accepted syntax.** -/
theorem inside :
    (∃ G : RuleAudit.GTy [], ofG G = hoptionModT) ∧
    (∃ G : RuleAudit.GTy [], ofG G = hoptionT) ∧
    (∃ G : RuleAudit.GTy [], ofG G = hnoneSingT) ∧
    (∃ G : RuleAudit.GTy [], ofG G = hsomeSingT .bot .top) ∧
    (∃ G : RuleAudit.GTy [], ofG G = hmkSomeTSing) ∧
    (∃ G : RuleAudit.GTy [], ofG G = hIFT) ∧
    (∃ G : RuleAudit.GTy [], ofG G = hIFTTrueT) ∧
    (∃ g : Coverage.GTm [], ofGTm g = .tv hnoneV) ∧
    (∃ g : Coverage.GTm [], ofGTm g = .tv hmkSome) ∧
    (∃ g : Coverage.GTm So, ofGTm g = gNoneBody) ∧
    (∃ g : Coverage.GTm So, ofGTm g = gSomeBody) :=
  ⟨(rep_iff _).2 rfl, (rep_iff _).2 rfl, (rep_iff _).2 rfl, (rep_iff _).2 rfl, (rep_iff _).2 rfl,
   (rep_iff _).2 rfl, (rep_iff _).2 rfl, (repTm_iff _).2 rfl, (repTm_iff _).2 rfl,
   (repTm_iff _).2 rfl, (repTm_iff _).2 rfl⟩

/-- The linking variant keeps the accepted inner module: its body under `o` is the image of the
frozen `gInnerPaper`. -/
theorem gProgOpt_split : gProgOpt = letU (.tv hoptionModV) (ofGTm EmptyQ.gInnerPaper) := rfl

end OptQ

#print axioms OptQ.outside
#print axioms OptQ.inside

import Coercions.Direct.Archive.CoPDotFix.SourceFix

/-!
# A flat Version-2 covariant List in SourceFix

The module implements `nil` and `cons` with precise recursive objects. Its public `nil`
returns `sci.List ∧ {A : elem.A..elem.A}`, and `cons` accepts and returns
`sci.List ∧ {A : ⊥..elem.A}`. The client widens an empty list, prepends a function,
and recovers that function through the head's dependent type.
-/

namespace CoPDotFix.SourceFix.FlatList

open Paths.FCdot (Sig BVar Label Rename)
open FlatOption (LA lisEmpty IFT F0 boolVal boolVal_typed idTop sel tT tF amapSF
  x0 x1 x2 x3 x4 x7)

abbrev LList : Label := .typ 4
abbrev lnil : Label := .trm 5
abbrev lcons : Label := .trm 6
abbrev lhead : Label := .trm 7
abbrev ltail : Label := .trm 8

abbrev listOf {s : Sig} (sci : BVar s .var) (lo hi : Ty s) : Ty s :=
  .and (sel sci LList) (tT LA lo hi)

/-- A cell's head returns its own element type. Its tail may have a narrower element type. -/
abbrev listBody {s : Sig} (sci self : BVar s .var) (lo hi : Ty s) : Ty s :=
  .and (.and (.and (tT LA lo hi) (tF lisEmpty (.all .top IFT)))
    (tF lhead (.all .top (sel (.there self) LA))))
    (tF ltail (.all .top (listOf (.there sci) .bot (sel (.there self) LA))))

abbrev listTy {s : Sig} (sci : BVar s .var) : Ty s :=
  .mu (listBody (.there sci) .here .bot .top)

abbrev nodeBody {s : Sig} (sci elem : BVar s .var) : Ty (s,x) :=
  listBody (.there sci) .here (sel (.there elem) LA) (sel (.there elem) LA)

abbrev elemArg {s : Sig} : Ty s := tT LA .bot .top

abbrev nilPreciseT {s : Sig} (sci : BVar s .var) : Ty s :=
  .all elemArg (.mu (nodeBody (.there sci) x0))

abbrev consPreciseT {s : Sig} (sci : BVar s .var) : Ty s :=
  .all elemArg (.all (sel x0 LA) (.all (listOf (.there (.there sci)) .bot (sel x1 LA))
    (.mu (nodeBody (.there (.there (.there sci))) x2))))

abbrev Sci2At {s : Sig} : Ty (s,x) :=
  .and (.and (tT LList (listTy x0) (listTy x0)) (tF lnil (nilPreciseT x0)))
    (tF lcons (consPreciseT x0))

abbrev nilT {s : Sig} (sci : BVar s .var) : Ty s :=
  .all elemArg (listOf (.there sci) (sel x0 LA) (sel x0 LA))

abbrev consT {s : Sig} (sci : BVar s .var) : Ty s :=
  .all elemArg (.all (sel x0 LA) (.all (listOf (.there (.there sci)) .bot (sel x1 LA))
    (listOf (.there (.there (.there sci))) .bot (sel x2 LA))))

abbrev publicBody {s : Sig} (sci : BVar s .var) : Ty s :=
  .and (.and (tT LList .bot (listTy sci)) (tF lnil (nilT sci))) (tF lcons (consT sci))

abbrev SciPubAt {s : Sig} : Ty (s,x) := publicBody x0

/-- Widen the element bound while retaining the same abstract `sci.List` member. -/
theorem list_covariant {Γ : Ctx s} {sci : BVar s .var} {L S T : Ty s} (h : SubS Γ S T) :
    SubS Γ (listOf sci L S) (listOf sci .bot T) :=
  .subtyp_and2 .subtyp_and11 (.subtyp_trans .subtyp_and12 (.subtyp_typ .subtyp_bot h))

/-! ## Source literals -/

private def isEmptyVal {s : Sig} (b : Bool) : PDot.Source.Val s := .lam .top (.val (boolVal b))

/-- Calling `head` or `tail` on the empty list repeats the same call. -/
def nilDefs {s : Sig} : PDot.Source.Defs (s,x,x,x) :=
  .cons (.cons (.cons (.cons .nil (.typ LA (sel x1 LA).eraseToPDot))
    (.trm lisEmpty (.defv (isEmptyVal true))))
    (.trm lhead (.defv (.lam .top (.app (.sel (.var x1) lhead) (.var x0))))))
    (.trm ltail (.defv (.lam .top (.app (.sel (.var x1) ltail) (.var x0)))))

private theorem nilDefs_typed {Γ : Ctx (s,x,x)} :
    DefsTyFix (Γ.consSelf (nodeBody x1 x0) true) (.var x0) nilDefs (nodeBody x1 x0) := by
  refine .ty_defs_cons (.ty_defs_cons (.ty_defs_cons (.ty_defs_one .ty_def_typ)
    (.ty_def_all (.ty_all_intro (S := .top) (boolVal_typed true))) rfl) ?_ rfl) ?_ rfl
  · exact .ty_def_all (.ty_all_intro (S := .top) (.ty_all_elim (S := .top) (T := sel x2 LA)
      (.ty_new_elim (.ty_sub (.ty_var rfl) (.subtyp_trans .subtyp_and11 .subtyp_and12))) (.ty_var rfl)))
  · exact .ty_def_all (.ty_all_intro (S := .top) (.ty_all_elim (S := .top) (T := listOf x4 .bot (sel x2 LA))
      (.ty_new_elim (.ty_sub (.ty_var rfl) .subtyp_and12)) (.ty_var rfl)))

/-- A nonempty cell closes over the supplied head and tail. -/
def consDefs {s : Sig} : PDot.Source.Defs (s,x,x,x,x,x) :=
  .cons (.cons (.cons (.cons .nil (.typ LA (sel x3 LA).eraseToPDot))
    (.trm lisEmpty (.defv (isEmptyVal false))))
    (.trm lhead (.defv (.lam .top (.path (.var x3))))))
    (.trm ltail (.defv (.lam .top (.path (.var x2)))))

abbrev consArgs (Γ : Ctx (s,x)) : Ctx (s,x,x,x,x) :=
  ((Γ.cons elemArg false).cons (sel x0 LA) false).cons (listOf x2 .bot (sel x1 LA)) false

private theorem consDefs_typed {Γ : Ctx (s,x)} :
    DefsTyFix ((consArgs Γ).consSelf (nodeBody x3 x2) true) (.var x0) consDefs (nodeBody x3 x2) := by
  let Γself := (consArgs Γ).consSelf (nodeBody x3 x2) true
  have elem_self : SubS (Γself.cons .top false) (sel x4 LA) (sel x1 LA) :=
    .subtyp_sel2 (.ty_sub (.ty_var (x := x1) rfl)
      (.subtyp_trans .subtyp_and11 (.subtyp_trans .subtyp_and11 .subtyp_and11)))
  exact .ty_defs_cons (.ty_defs_cons (.ty_defs_cons (.ty_defs_one .ty_def_typ)
    (.ty_def_all (.ty_all_intro (S := .top) (boolVal_typed false))) rfl)
    (.ty_def_all (.ty_all_intro (S := .top) (.ty_sub (.ty_var rfl) elem_self))) rfl)
    (.ty_def_all (.ty_all_intro (S := .top) (.ty_sub (.ty_var rfl) (list_covariant elem_self)))) rfl

def sciDefs : PDot.Source.Defs ([],x) :=
  .cons (.cons (.cons .nil (.typ LList (listTy x0).eraseToPDot))
    (.trm lnil (.defv (.lam elemArg.eraseToPDot (.val (.new (nodeBody x1 x0).eraseToPDot nilDefs))))))
    (.trm lcons (.defv (.lam elemArg.eraseToPDot
      (.val (.lam (sel x0 LA).eraseToPDot
        (.val (.lam (listOf x2 .bot (sel x1 LA)).eraseToPDot
          (.val (.new (nodeBody x3 x2).eraseToPDot consDefs)))))))))

def sciVal : PDot.Source.Val [] := .new Sci2At.eraseToPDot sciDefs

private theorem sciDefs_typed : DefsTyFix (Ctx.empty.consSelf Sci2At true) (.var x0) sciDefs Sci2At :=
  .ty_defs_cons (.ty_defs_cons (.ty_defs_one .ty_def_typ)
    (.ty_def_all (.ty_all_intro (.ty_new_intro nilDefs_typed))) rfl)
    (.ty_def_all (.ty_all_intro (.ty_all_intro (.ty_all_intro (.ty_new_intro consDefs_typed))))) rfl

/-! ## Export at the flat interface -/

abbrev Γsci : Ctx ([],x) := Ctx.empty.cons (.mu Sci2At) true
abbrev Γnil : Ctx ([],x,x) := Γsci.cons elemArg false
abbrev Γcons : Ctx ([],x,x,x,x) := consArgs Γsci

private theorem sciMember {Γ : Ctx s} {Φ : CoEnv s n} {sci : BVar s .var}
    (h : Γ.lookup sci = .mu Sci2At) :
    PathCoTy Γ Φ (.cast (.var sci) (.seq .unfold (.andL (.andL .id))))
      (tT LList (listTy sci) (listTy sci)) := by
  refine .cast (S := Γ.lookup sci) .var ?_
  rw [h]
  exact .seq .unfold (.andL (.andL .id))

/-- Both constructors publish the same nominal component through the module's precise type member. -/
private def subList {Γ : Ctx s} {Φ : CoEnv s n} {sci elem : BVar s .var}
    (h : Γ.lookup sci = .mu Sci2At) :
    SubFix .free Γ Φ none (.mu (nodeBody sci elem)) (sel sci LList) :=
  .seq (SubFix.ofMu (amapSF (amapSF (amapSF (.typ .bot .top) .id) .id) .id) rfl)
    (.downFree (sciMember h))

/-- Under the `nil` argument binder, project the exact member under μ and unfold it freely. -/
def subNilFlat {Φ : CoEnv ([],x,x) 0} :
    SubFix .free Γnil Φ none (.mu (nodeBody x1 x0)) (listOf x1 (sel x0 LA) (sel x0 LA)) :=
  .pair (subList rfl)
    (.seq (SubFix.ofMu (.andL (.andL (.andL .id))) rfl)
      (.unfoldFree (T := tT LA (sel x0 LA) (sel x0 LA))))

/-- Under the three `cons` binders, also weaken the lower bound of the projected member. -/
def subConsFlat {Φ : CoEnv ([],x,x,x,x) 0} :
    SubFix .free Γcons Φ none (.mu (nodeBody x3 x2)) (listOf x3 .bot (sel x2 LA)) :=
  .pair (subList rfl)
    (.seq (SubFix.ofMu (.andL (.andL (.andL (.typ .bot .id)))) rfl)
      (.unfoldFree (T := tT LA .bot (sel x2 LA))))

def mod_pub_flat : SubFix .free Γsci CoEnv.empty (some (.var x0))
    (Ty.mu Sci2At).weaken (Ty.mu SciPubAt).weaken :=
  .seq .unfold (.seq (amapSF
    (amapSF (.typ .bot .id) (.fld (.all .id subNilFlat)))
    (.fld (.all .id (.all .id (.all .id subConsFlat)))))
    (.fold (T := SciPubAt.rename Rename.succ.lift)))

theorem moduleFlat_typed : HasTyFix Ctx.empty (.val sciVal) (.mu SciPubAt) :=
  .ty_new_pub sciDefs_typed mod_pub_flat

/-! ## A client of the abstract module -/

/-- A type argument object with a manifest member `A = T`. -/
private def typeArg {s : Sig} (T : Ty s) : PDot.Source.Val s :=
  .new (tT LA T.weaken T.weaken).eraseToPDot (.cons .nil (.typ LA T.weaken.eraseToPDot))

private theorem typeArg_typed {Γ : Ctx s} (T : Ty s) :
    HasTyFix Γ (.val (typeArg T)) (tT LA T T) :=
  .ty_sub (.ty_new_intro (.ty_defs_one .ty_def_typ)) (.subtyp_unfoldFree (T := tT LA T T))

private theorem openModule {Γ : Ctx s} {sci : BVar s .var} (h : Γ.lookup sci = .mu SciPubAt) :
    HasTyFix Γ (.path (.var sci)) (publicBody sci) :=
  .ty_rec_elim (T := SciPubAt) (.ty_var h)

/-- Through the abstract upper bound of `sci.List`, `xs.head` returns `xs.A`. -/
private theorem head_typed {Γ : Ctx s} {sci xs : BVar s .var} (hm : Γ.lookup sci = .mu SciPubAt)
    (hl : HasTyFix Γ (.path (.var xs)) (sel sci LList)) :
    HasTyFix Γ (.path (.sel (.var xs) lhead)) (.all .top (sel (.there xs) LA)) := by
  have hList : HasTyFix Γ (.path (.var xs)) (listTy sci) :=
    .ty_sub hl (.subtyp_sel1 (.ty_sub (openModule hm) (.subtyp_trans .subtyp_and11 .subtyp_and11)))
  have hBody : HasTyFix Γ (.path (.var xs)) (listBody sci xs .bot .top) :=
    .ty_rec_elim (T := listBody (.there sci) .here .bot .top) hList
  exact .ty_new_elim (.ty_sub hBody (.subtyp_trans .subtyp_and11 .subtyp_and12))

/-- Build `xs = sci.cons[⊤ → ⊤](id)(sci.nil[⊥])` and return `xs.head(xs)`. -/
def prog : PDot.Source.Tm [] :=
  .lett (.val sciVal)
  (.lett (.val (typeArg F0))
  (.lett (.val (typeArg .bot))
  (.lett (.app (.sel (.var x2) lnil) (.var x0))
  (.lett (.val idTop)
  (.lett (.app (.sel (.var x4) lcons) (.var x3))
  (.lett (.app (.var x0) (.var x1))
  (.lett (.app (.var x0) (.var x3))
  (.lett (.app (.sel (.var x0) lhead) (.var x0))
    (.path (.var x0))))))))))

theorem prog_typed : HasTyFix Ctx.empty prog F0 := by
  refine .ty_let moduleFlat_typed ?_
  refine .ty_let (typeArg_typed F0) ?_
  refine .ty_let (typeArg_typed .bot) ?_
  -- Instantiate nil at the bottom type witness.
  refine .ty_let (.ty_all_elim
    (.ty_new_elim (.ty_sub (openModule (sci := x2) rfl) (.subtyp_trans .subtyp_and11 .subtyp_and12)))
    (.ty_sub (.ty_var (x := x0) rfl) (.subtyp_typ .subtyp_bot .subtyp_top))) ?_
  refine .ty_let (T := sel x2 LA) (.ty_sub (T := F0) (.ty_all_intro (S := .top) (.ty_var rfl))
    (.subtyp_sel2 (.ty_var (x := x2) rfl))) ?_
  -- Instantiate cons at the function type witness and supply the head.
  refine .ty_let (.ty_all_elim (.ty_new_elim (.ty_sub (openModule (sci := x4) rfl) .subtyp_and12))
    (.ty_sub (.ty_var (x := x3) rfl) (.subtyp_typ .subtyp_bot .subtyp_top))) ?_
  refine .ty_let (.ty_all_elim (.ty_var (x := x0) rfl) (.ty_var (x := x1) rfl)) ?_
  -- The tail's upper bound widens from bottom.A to the function witness's A.
  refine .ty_let (.ty_all_elim (.ty_var (x := x0) rfl) (.ty_sub (.ty_var (x := x3) rfl)
    (list_covariant (.subtyp_trans (.subtyp_sel1 (.ty_var (x := x4) rfl)) .subtyp_bot)))) ?_
  refine .ty_let (.ty_all_elim (head_typed (sci := x7) rfl (.ty_sub (.ty_var (x := x0) rfl) .subtyp_and11))
    (.ty_sub (.ty_var (x := x0) rfl) .subtyp_top)) ?_
  -- The flat refinement bounds xs.A directly by the function witness's A.
  exact .ty_sub (.ty_var (x := x0) rfl) (.subtyp_trans
    (.subtyp_sel1 (.ty_sub (.ty_var (x := x1) rfl) .subtyp_and12))
    (.subtyp_sel1 (.ty_var (x := x7) rfl)))

theorem prog_safe {c' : PDot.Source.Conf} (hreds : PDot.Source.Reds ⟨[], .nil, prog⟩ c') :
    (∃ c'', PDot.Source.Step c' c'') ∨ (∃ v, c'.tm = .val v) ∨
    (∃ p, c'.tm = .path p ∧ PDot.Source.PathSafe c'.store p) :=
  pdotfix_source_safety prog_typed hreds

theorem prog_ext_safe {c' : PDot.Source.Conf} (hreds : PDot.Source.Reds ⟨[], .nil, prog⟩ c') :
    (∃ v, c'.tm = .val v) ∨ ∃ c'', PDot.Source.ExtRed c' c'' :=
  pdotfix_source_ext_safety prog_typed hreds

end CoPDotFix.SourceFix.FlatList

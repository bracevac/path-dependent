import OptWWitness

/-!
# Query for GDOT-80-R1: the Option module in the variant, at its four interfaces

Not a module of a project.  The derivations up to `modConcr_ty` are those of the accepted
GDOT-80 package (`probes/option-target-proof/OptProof/Apps.lean`), copied with the judgment names
of the variant (`STyv` to `STyw`, `SealSourceU` to `SealSourceW`, and so on): every rule they use
is a rule of the variant.  Written by hand after them: **the module at the intermediate and at
the exported interface**, `modInv_w` and `modExport_w`, the two typings that are open in the
GDOT-80 candidate.  They use the new rule once, through `mkSome_export`.

These are typings in the variant.  They are not typings in the GDOT-80 candidate, and not a proof
of `OptV.TargetStepV`.
-/

namespace OptW

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Tm Val Def Defs Rhs Ctx)

open OptQ
open Fig2Q.Module (LA LOption)

/-! ## The Booleans -/

def iftTrue_ty {s : Sig} (G : Ctx s) (Δ : SealSourceW.SCl s) :
    STyw G Δ (.val iftTrueP) (E hIFTTrueT) :=
  .ty_all_intro (.ty_all_intro (.ty_all_intro (.ty_sngl_refl (.ty_var rfl))))

def iftFalse_ty {s : Sig} (G : Ctx s) (Δ : SealSourceW.SCl s) :
    STyw G Δ (.val iftFalseP) (E hIFTFalseT) :=
  .ty_all_intro (.ty_all_intro (.ty_all_intro (.ty_sngl_refl (.ty_var rfl))))

/-! ## The `none` object -/

def pmatchNone_ty {s : Sig} (G : Ctx (s,x)) (Δ : SealSourceW.SCl (s,x)) :
    STyw G Δ (.val pmatchNoneP) (E (hpmatchT v0)) :=
  .ty_all_intro (.ty_all_intro (.ty_all_intro (.ty_var rfl)))

/-- The definitions of `none`, under its self, at its precise body. -/
def noneDefs_ty {s : Sig} (G : Ctx s) (Δ : SealSourceW.SCl (s,x)) :
    SDefsw (G.consSelf nonePrecP) Δ (.var .here) noneDefsP nonePrecP :=
  .ty_defs_cons (.ty_defs_cons (.ty_defs_one .ty_def_typ)
      (.ty_def_all (iftTrue_ty _ _)) rfl)
    (.ty_def_all (pmatchNone_ty _ _)) rfl

/-! ## The object of `mkSome` -/

abbrev w5 {s : Sig} : Path ((((((s,x),x),x),x),x),x) :=
  .var (.there (.there (.there (.there (.there .here)))))

/-- The context of the body of `pmatch` of the object of `mkSome`: the argument `x`, the content,
the self, and the three parameters of `pmatch`. -/
abbrev someG {s : Sig} (G : Ctx s) : Ctx ((((((s,x),x),x),x),x),x) :=
  ((((((G.cons (E (tparam LA))).cons (.sel v0 LA)).consSelf somePrecP).cons (E (tparam LU))).cons
    (.sel v0 LU)).cons (E (arr (.sel v2 LT) (.sel v1 LU))))

/-- `pmatch` of the object of `mkSome`: the handler applied to `self.get`, whose singleton is
moved to `self.T` through the type of the content and the lower bound of `self.T`. -/
def pmatchSome_ty {s : Sig} (G : Ctx s) (Δ : SealSourceW.SCl _) :
    STyw ((((G.cons (E (tparam LA))).cons (.sel v0 LA)).consSelf somePrecP)) Δ
      (.val pmatchSomeP) (E (hpmatchT v0)) := by
  refine .ty_all_intro (.ty_all_intro (.ty_all_intro ?_))
  -- the self at its member `T`, with both bounds the argument's `A`
  have hT : STyw (someG G) Δ.lift.lift.lift (.path v3) (.rcd (.typ LT (.sel w5 LA) (.sel w5 LA))) :=
    .ty_sub (.ty_var rfl) (.subtyp_trans .subtyp_and11 (.subtyp_trans .subtyp_and11 .subtyp_and11))
  -- the content at `self.T`
  have hc : STyw (someG G) Δ.lift.lift.lift (.path v4) (.sel v3 LT) :=
    .ty_sub (.ty_var rfl) (.subtyp_sel2 hT)
  -- `self.get` at the singleton of the content, then at `self.T`
  have hs : STyw (someG G) Δ.lift.lift.lift (.path v3) (.rcd (.trm lget (.sngl v4))) :=
    .ty_sub (.ty_var rfl) .subtyp_and12
  have hg : STyw (someG G) Δ.lift.lift.lift (.path (v3.sel lget)) (.sel v3 LT) :=
    .ty_sngl (.ty_new_elim hs) hc
  have hf : STyw (someG G) Δ.lift.lift.lift (.path v0) (.all (.sel v3 LT) (.sel v3 LU)) :=
    .ty_var rfl
  exact STyw.ty_all_elim hf hg

/-- The definitions of the object of `mkSome`, under its self, at its precise body. -/
def someDefs_ty {s : Sig} (G : Ctx s) (Δ : SealSourceW.SCl _) :
    SDefsw ((((G.cons (E (tparam LA))).cons (.sel v0 LA)).consSelf somePrecP)) Δ (.var .here)
      someDefsP somePrecP :=
  .ty_defs_cons (.ty_defs_cons (.ty_defs_cons (.ty_defs_one .ty_def_typ)
      (.ty_def_all (iftFalse_ty _ _)) rfl) (.ty_def_all (pmatchSome_ty G Δ)) rfl)
    (.ty_def_path (.ty_var rfl)) rfl

/-- The empty interface tree. -/
abbrev emptyTree {s : Sig} : SealSourceW.STree s := .node [] .nil

/-- The empty tree fits every literal. -/
def emptyTree_ty {n : Nat} {s : Sig} (G : Ctx s) (Δ : SealSourceW.SCl s) (T : Ty (s,x))
    (ds : Defs (s,x)) : SealSourceW.TreeTy n G Δ T ds emptyTree :=
  .node (fun _ h => nomatch h) List.nodup_nil (fun _ h => nomatch h) (fun _ h => nomatch h) .nil

/-- **The body of `mkSome`**: the object at the codomain of `hmkSomeTSing`, `hsomeSingT x.A x.A`,
by its allocation variable.  Its member `get` is at `content.type` and is moved to `self.T`
through the type of the content and the lower bound of `self.T`. -/
def mkSomeBody_ty {s : Sig} (G : Ctx s) (Δ : SealSourceW.SCl _) :
    STyw ((G.cons (E (tparam LA))).cons (.sel v0 LA)) Δ (.val (.new somePrecP someDefsP))
      (E (hsomeSingT (.sel v0 LA) (.sel v0 LA))).weaken := by
  refine .ty_new_pub emptyTree (someDefs_ty G _) (emptyTree_ty _ _ _ _) ?_
  refine .ty_rec_intro ?_
  have h0 := STyw.ty_rec_elim (STyw.ty_var (G := (((G.cons (E (tparam LA))).cons (.sel v0 LA)).cons
      (.mu somePrecP))) (Δ := Δ.cons (SealSourceW.claims (SealSourceW.STree.flat emptyTree)))
      (x := .here) rfl)
  -- the member `T`, with both bounds the argument's `A`
  have hT := STyw.ty_sub h0 (.subtyp_trans .subtyp_and11 (.subtyp_trans .subtyp_and11 .subtyp_and11))
  refine .ty_and_intro hT (.ty_and_intro ?_ (.ty_and_intro ?_ (.ty_and_intro ?_ ?_)))
  · exact .ty_sub h0 (.subtyp_trans .subtyp_and11 (.subtyp_trans .subtyp_and11 .subtyp_and12))
  · exact .ty_sub h0 (.subtyp_trans .subtyp_and11 .subtyp_and12)
  · -- `get`: the singleton of the content, at `y.T`
    exact .ty_rcd_intro (.ty_sngl (.ty_new_elim (.ty_sub h0 .subtyp_and12))
      (.ty_sub (.ty_var rfl) (.subtyp_sel2 hT)))
  · exact .ty_sub h0 .subtyp_top

/-- `mkSome` at its precise type `hmkSomeTSing`. -/
def mkSome_ty {s : Sig} (G : Ctx s) (Δ : SealSourceW.SCl s) :
    STyw G Δ (.val mkSomeP) (E hmkSomeTSing) :=
  .ty_all_intro (.ty_all_intro (mkSomeBody_ty G _))

/-! ## The module -/

/-- The definitions of the module, under its self, at its precise body. -/
def modDefs_ty {s : Sig} (G : Ctx s) (Δ : SealSourceW.SCl (s,x)) :
    SDefsw (G.consSelf modPrecP) Δ (.var .here) modDefsP modPrecP :=
  .ty_defs_cons (.ty_defs_cons (.ty_defs_one .ty_def_typ)
      (.ty_def_new_fresh rfl (noneDefs_ty _ _)) rfl)
    (.ty_def_all (mkSome_ty _ _)) rfl

/-- **The module at its precise body.** -/
def modPrecise_ty (Δ : SealSourceW.SCl []) : STyw .nil Δ (.val modP) (.mu modPrecP) :=
  .ty_new_intro (modDefs_ty .nil _)

/-- **The module at the artifact's concrete interface**, by its allocation variable: `Option` at
the union, `none` moved from its precise type to `hnoneSingT` along its path, `mkSome` at its
precise type. -/
def modConcr_ty (Δ : SealSourceW.SCl []) :
    STyw .nil Δ (.val modP) (.mu (E hoptionModTConcrBody)) := by
  refine .ty_new_pub emptyTree (modDefs_ty .nil _) (emptyTree_ty _ _ _ _) ?_
  refine .ty_rec_intro ?_
  have h0 := STyw.ty_rec_elim (STyw.ty_var (G := (Ctx.nil.cons (.mu modPrecP)))
      (Δ := Δ.cons (SealSourceW.claims (SealSourceW.STree.flat emptyTree))) (x := .here) rfl)
  refine .ty_and_intro (.ty_sub h0 (.subtyp_trans .subtyp_and11 .subtyp_and11))
    (.ty_and_intro ?_ (.ty_and_intro (.ty_sub h0 .subtyp_and12) (.ty_sub h0 .subtyp_top)))
  -- `none`, along its path: unfolded, rearranged, folded at the body of `hnoneSingT`
  have hn := STyw.ty_rec_elim (STyw.ty_new_elim (STyw.ty_sub h0 (.subtyp_trans .subtyp_and11 .subtyp_and12)))
  refine .ty_rcd_intro (.ty_rec_intro ?_)
  exact .ty_and_intro (.ty_sub hn (.subtyp_trans .subtyp_and11 .subtyp_and11))
    (.ty_and_intro (.ty_sub hn (.subtyp_trans .subtyp_and11 .subtyp_and12))
      (.ty_and_intro (.ty_sub hn .subtyp_and12) (.ty_sub hn .subtyp_top)))

/-! ## The intermediate and the exported interface -/

/-- `none`, at the allocation variable: below `y.Option` through `hnoneSingT` and the union, and
at `{T : ⊥..⊥}` along its path. -/
def yNone (Δ : SealSourceW.SCl _) :
    STyw (Ctx.nil.cons (.mu modPrecP)) Δ (.path (v0.sel lnone)) (E (hnoneT v0)) := by
  have h0 := STyw.ty_rec_elim (STyw.ty_var (G := Ctx.nil.cons (.mu modPrecP)) (Δ := Δ) (x := .here) rfl)
  have hO : STyw (Ctx.nil.cons (.mu modPrecP)) Δ (.path v0)
      (.rcd (.typ LOption (E hoptionTSing) (E hoptionTSing))) :=
    .ty_sub h0 (.subtyp_trans .subtyp_and11 .subtyp_and11)
  have hn := STyw.ty_new_elim (STyw.ty_sub h0 (.subtyp_trans .subtyp_and11 .subtyp_and12))
  have hn2 := STyw.ty_rec_elim hn
  exact .ty_and_intro
    (.ty_sub hn (.subtyp_trans
      (.subtyp_mu (.and2 (.trans .and11 .and11) (.and2 (.trans .and11 .and12) (.and2 .and12 .top))))
      (.subtyp_trans .subtyp_or1 (.subtyp_sel2 hO))))
    (.ty_and_intro (.ty_sub hn2 (.subtyp_trans .subtyp_and11 .subtyp_and11)) (.ty_sub hn .subtyp_top))

/-- `mkSome`, at the allocation variable, at its type in the two interfaces: by
`mkSome_export`, which uses the new rule. -/
def yMkSome (Δ : SealSourceW.SCl _) :
    STyw (Ctx.nil.cons (.mu modPrecP)) Δ (.path (v0.sel lmkSome)) (E (hmkSomeT v0)) := by
  have h0 := STyw.ty_rec_elim (STyw.ty_var (G := Ctx.nil.cons (.mu modPrecP)) (Δ := Δ) (x := .here) rfl)
  exact .ty_sub (.ty_new_elim (.ty_sub h0 .subtyp_and12)) (mkSome_export Δ)

/-- **The module at the intermediate interface**, in the variant. -/
def modInv_w (Δ : SealSourceW.SCl []) :
    STyw .nil Δ (.val modP) (.mu (E (hoptionModTInvBody v0))) := by
  refine .ty_new_pub emptyTree (modDefs_ty .nil _) (emptyTree_ty _ _ _ _) ?_
  refine .ty_rec_intro ?_
  have h0 := STyw.ty_rec_elim (STyw.ty_var (G := (Ctx.nil.cons (.mu modPrecP)))
      (Δ := Δ.cons (SealSourceW.claims (SealSourceW.STree.flat emptyTree))) (x := .here) rfl)
  exact .ty_and_intro
    (.ty_sub h0 (.subtyp_trans .subtyp_and11 (.subtyp_trans .subtyp_and11 (.subtyp_typ .subtyp_bot .subtyp_refl))))
    (.ty_and_intro (.ty_rcd_intro (yNone _)) (.ty_and_intro (.ty_rcd_intro (yMkSome _))
      (.ty_sub h0 .subtyp_top)))

/-- `hIFTTrueT <: hIFT` in avoiding mode: the result `t.type` below `x.A` by the type of `t`. -/
def trueSubN {s : Sig} (G : Ctx s) (Δ : SealSourceW.SCl s) (a : SealSourceW.Av s) :
    SealSourceW.NSub G Δ a (E hIFTTrueT) (E hIFT) :=
  .all .refl (.all .refl (.all .refl (.sngl_self (.var rfl rfl))))

/-- `hIFTFalseT <: hIFT` in avoiding mode. -/
def falseSubN {s : Sig} (G : Ctx s) (Δ : SealSourceW.SCl s) (a : SealSourceW.Av s) :
    SealSourceW.NSub G Δ a (E hIFTFalseT) (E hIFT) :=
  .all .refl (.all .refl (.all .refl (.sngl_self (.var rfl rfl))))

/-- **The union below `hoptionT`**: each side by `μ`–`μ` subtyping in avoiding mode. -/
def unionSub {s : Sig} (G : Ctx s) (Δ : SealSourceW.SCl s) :
    SSubw G Δ (E hoptionTSing) (E hoptionT) :=
  .subtyp_or_elim
    (.subtyp_mu (.and2 (.trans .and11 (.typ .refl .top))
      (.and2 (.trans .and12 (.trans .and11 (.fld (trueSubN _ _ _))))
        (.and2 (.trans .and12 (.trans .and12 .and11)) .top))))
    (.subtyp_mu (.and2 .and11
      (.and2 (.trans .and12 (.trans .and11 (.fld (falseSubN _ _ _))))
        (.and2 (.trans .and12 (.trans .and12 .and11)) .top))))

/-- **The module at the exported interface**, in the variant. -/
def modExport_w (Δ : SealSourceW.SCl []) : STyw .nil Δ (.val modP) (E hoptionModT) := by
  refine .ty_new_pub emptyTree (modDefs_ty .nil _) (emptyTree_ty _ _ _ _) ?_
  refine .ty_rec_intro ?_
  have h0 := STyw.ty_rec_elim (STyw.ty_var (G := (Ctx.nil.cons (.mu modPrecP)))
      (Δ := Δ.cons (SealSourceW.claims (SealSourceW.STree.flat emptyTree))) (x := .here) rfl)
  exact .ty_and_intro
    (.ty_sub h0 (.subtyp_trans .subtyp_and11 (.subtyp_trans .subtyp_and11
      (.subtyp_typ .subtyp_bot (unionSub _ _)))))
    (.ty_and_intro (.ty_rcd_intro (yNone _)) (.ty_and_intro (.ty_rcd_intro (yMkSome _))
      (.ty_sub h0 .subtyp_top)))

end OptW

#print axioms OptW.mkSome_codomain_record
#print axioms OptW.mkSome_codomain
#print axioms OptW.mkSome_export
#print axioms OptW.modInv_w
#print axioms OptW.modExport_w
#print axioms OptW.unionSub
